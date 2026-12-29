--!strict
-- The shell grammar (POSIX 2.10), as a recursive descent parser.

local Editions = require("./editions")
local Lexer = require("./lexer")
local Source = require("./source")
local types = require("./types")

type Source = Source.Source
type Token = Lexer.Token
type Word = types.Word
type AndOr = types.AndOr

export type Parser = {
	src: Source,
	lx: Lexer.Lexer,
	options: types.Options,
	rules: Editions.Rules,
	token: Token?, -- the token after the cursor, once it has been read
	previousStop: number, -- end of the last consumed token
}

-- Reserved words that can't start a command, and so end the commands before
-- them.
local CLOSING_WORDS: { [string]: boolean } = {
	["then"] = true,
	["elif"] = true,
	["else"] = true,
	["fi"] = true,
	["do"] = true,
	["done"] = true,
	["esac"] = true,
	["}"] = true,
}

local OPENING_WORDS: { [string]: boolean } = {
	["{"] = true,
	["if"] = true,
	["while"] = true,
	["until"] = true,
	["for"] = true,
	["case"] = true,
}

-- Whether a word is recognized as reserved at the start of a command. This
-- includes `in`, although no command can start with it.
local function isReserved(value: string): boolean
	return CLOSING_WORDS[value] or OPENING_WORDS[value] or value == "!" or value == "in"
end

local Parser = {}

local parseCommand: (p: Parser) -> types.Command

local function parseProgram(p: Parser, opening: number?): types.Program
	local start = p.src.pos
	local body: { AndOr } = {}
	local stop = start
	while true do
		local command = Parser.nextCommand(p, opening)
		if not command then
			break
		end
		table.move(command, 1, #command, #body + 1, body)
		stop = p.previousStop
	end
	return { kind = "Program", body = body, span = Source.span(p.src, start, stop) }
end

function Parser.new(src: Source, options: types.Options, rules: Editions.Rules): Parser
	local function parse(nested: Source, opening: number?): types.Program
		return parseProgram(Parser.new(nested, options, rules), opening)
	end
	return {
		src = src,
		lx = Lexer.new(src, options.ioLocations == true, rules, parse),
		options = options,
		rules = rules,
		token = nil,
		previousStop = src.pos,
	}
end

-- Tokens --------------------------------------------------------------------

-- Replaces the token if it is an alias. Returns whether it did.
local function substituteAlias(p: Parser, token: Token): boolean
	local aliases = p.options.aliases
	local value = if aliases and token.kind == "word" and token.value ~= "" then aliases[token.value] else nil
	if not value or Source.isInsideAlias(p.src, token.value, token.start) then
		return false
	end
	Source.splice(p.src, token.value, value, token.start, token.stop)
	p.token = nil
	return true
end

local function peek(p: Parser): Token
	if p.token then
		return p.token
	end
	local token = Lexer.next(p.lx)
	p.token = token
	-- After an alias that ends in a blank, the next word can be an alias too.
	if p.options.aliases and Source.followsBlankAlias(p.src, p.previousStop, token.start) then
		while substituteAlias(p, token) do
			token = Lexer.next(p.lx)
			p.token = token
		end
	end
	return token
end

-- Peeks where a command name can be, so aliases apply. Reserved words take
-- precedence over aliases, if they would be recognized here.
local function peekCommandWord(p: Parser, allowReserved: boolean): Token
	local token = peek(p)
	while not (allowReserved and isReserved(token.value)) and substituteAlias(p, token) do
		token = peek(p)
	end
	return token
end

local function advance(p: Parser): Token
	local token = peek(p)
	p.token = nil
	p.previousStop = token.stop
	return token
end

local function isOperator(token: Token, operator: string): boolean
	return token.kind == "operator" and token.value == operator
end

local function isWord(token: Token, value: string): boolean
	return token.kind == "word" and token.value == value
end

local function describe(p: Parser, token: Token): string
	if token.kind == "end" then
		return "end of input"
	elseif token.kind == "newline" then
		return "newline"
	end
	return `'{string.sub(p.src.text, token.start, token.stop - 1)}'`
end

local function unexpected(p: Parser, token: Token, expected: string?): never
	local message = if expected
		then `expected {expected} but found {describe(p, token)}`
		else `unexpected {describe(p, token)}`
	return Source.fail(p.src, message, token.start, token.kind == "end")
end

local function skipNewlines(p: Parser): boolean
	local skipped = false
	while peek(p).kind == "newline" do
		advance(p)
		skipped = true
	end
	return skipped
end

-- Skips newlines before a command. Returns its first token, after replacing
-- aliases, which can add more newlines or be empty.
local function skipToCommand(p: Parser): Token
	repeat
		skipNewlines(p)
	until peekCommandWord(p, true).kind ~= "newline"
	return peek(p)
end

-- Consumes the reserved word `value`, which belongs to the construct opened by
-- `opening`.
local function expectReserved(p: Parser, value: string, opening: Token)
	local token = peek(p)
	if not isWord(token, value) then
		local line = Source.position(p.src, opening.start).line
		unexpected(p, token, `'{value}' for the '{opening.value}' on line {line}`)
	end
	advance(p)
end

local function spanFrom(p: Parser, start: Token): types.Span
	return Source.span(p.src, start.start, p.previousStop)
end

-- Words ---------------------------------------------------------------------

local function toWord(p: Parser, token: Token): Word
	return {
		kind = "Word",
		parts = Lexer.splitTildes(p.src, token.parts, token.starts, false),
		span = Source.span(p.src, token.start, token.stop),
	}
end

local function expectWord(p: Parser, expected: string): Word
	local token = peek(p)
	if token.kind ~= "word" then
		unexpected(p, token, expected)
	end
	advance(p)
	return toWord(p, token)
end

-- The value of a word that starts with `name=`.
local function assignmentValue(p: Parser, token: Token): Word
	local src = p.src
	local prefix = #(token.name :: string) + 1
	local literal = token.parts[1] :: types.Literal
	local start = Source.skip(src, token.starts[literal], prefix)

	local parts = table.clone(token.parts)
	local starts = table.clone(token.starts)
	if #literal.value > prefix then
		local literalStop = Source.skip(src, token.starts[literal], #literal.value)
		local rest: types.Literal = {
			kind = "Literal",
			value = string.sub(literal.value, prefix + 1),
			span = Source.span(src, start, literalStop),
		}
		parts[1] = rest
		starts[rest] = start
	else
		table.remove(parts, 1)
		-- What follows is quoted or an expansion, so it can't start with a tilde.
	end
	return {
		kind = "Word",
		parts = Lexer.splitTildes(src, parts, starts, true),
		span = Source.span(src, start, token.stop),
	}
end

-- An operand of `export` or `readonly` in the form `name=value`.
local function declarationOperand(p: Parser, token: Token): Word
	local literal = token.parts[1] :: types.Literal
	local prefix = #(token.name :: string) + 1
	local value = assignmentValue(p, token)
	local start = token.starts[literal]
	local name: types.Literal = {
		kind = "Literal",
		value = string.sub(literal.value, 1, prefix),
		span = Source.span(p.src, start, Source.skip(p.src, start, prefix)),
	}
	local parts: { types.WordPart } = { name }
	table.move(value.parts, 1, #value.parts, 2, parts)
	return {
		kind = "Word",
		parts = parts,
		assignment = true,
		span = Source.span(p.src, token.start, token.stop),
	}
end

-- Redirections --------------------------------------------------------------

local function startsRedirect(token: Token): boolean
	return token.kind == "number"
		or token.kind == "location"
		or (token.kind == "operator" and string.find(token.value, "^[<>]") ~= nil)
end

local function parseRedirect(p: Parser): types.Redirect
	local first = peek(p)
	local fd: number? = nil
	local location: string? = nil
	if first.kind == "number" then
		fd = tonumber(advance(p).value)
	elseif first.kind == "location" then
		location = advance(p).value
	end

	local operator = advance(p).value
	local token = peek(p)
	if token.kind ~= "word" then
		unexpected(p, token, `a word after '{operator}'`)
	end
	advance(p)

	if operator == "<<" or operator == "<<-" then
		local delimiter, quoted = Lexer.readDelimiter(p.lx, token)
		local span = spanFrom(p, first)
		local document: types.HereDocument = {
			kind = "HereDocument",
			fd = fd,
			location = location,
			delimiter = delimiter,
			quoted = quoted,
			stripTabs = operator == "<<-",
			body = { kind = "Word", parts = {}, span = span }, -- set at the next newline
			span = span,
		}
		table.insert(p.lx.pending, document)
		return document
	end
	return {
		kind = "FileRedirect",
		operator = operator :: any,
		fd = fd,
		location = location,
		target = toWord(p, token),
		span = spanFrom(p, first),
	}
end

local function parseRedirects(p: Parser): { types.Redirect }
	local redirects = {}
	while startsRedirect(peek(p)) do
		table.insert(redirects, parseRedirect(p))
	end
	return redirects
end

-- Lists ---------------------------------------------------------------------

local function parsePipeline(p: Parser): types.Pipeline
	local first = peekCommandWord(p, true)
	local negated = isWord(first, "!")
	if negated then
		advance(p)
	end
	local commands = { parseCommand(p) }
	while isOperator(peek(p), "|") do
		advance(p)
		skipToCommand(p)
		table.insert(commands, parseCommand(p))
	end
	return { kind = "Pipeline", negated = negated, commands = commands, span = spanFrom(p, first) }
end

local function parseAndOr(p: Parser): AndOr
	local first = peekCommandWord(p, true)
	local pipelines = { parsePipeline(p) }
	local operators: { "&&" | "||" } = {}
	while isOperator(peek(p), "&&") or isOperator(peek(p), "||") do
		table.insert(operators, advance(p).value :: any)
		skipToCommand(p)
		table.insert(pipelines, parsePipeline(p))
	end
	return {
		kind = "AndOr",
		pipelines = pipelines,
		operators = operators,
		background = false,
		span = spanFrom(p, first),
	}
end

-- Consumes a `;` or `&` after a command.
local function parseSeparator(p: Parser, command: AndOr): boolean
	local token = peek(p)
	if isOperator(token, "&") then
		command.background = true
	elseif not isOperator(token, ";") then
		return false
	end
	advance(p)
	return true
end

local function endsList(token: Token): boolean
	return token.kind == "end"
		or (token.kind == "word" and CLOSING_WORDS[token.value] == true)
		or isOperator(token, ")")
		or isOperator(token, ";;")
		or isOperator(token, ";&")
end

-- Parses the commands within a compound command, up to something that can only
-- close it.
local function parseList(p: Parser): { AndOr }
	local list = {}
	skipToCommand(p)
	repeat
		local command = parseAndOr(p)
		table.insert(list, command)
		local separated = parseSeparator(p, command) or peek(p).kind == "newline"
	until not separated or endsList(skipToCommand(p))
	return list
end

-- Parses the next complete command: the commands up to a newline that is not
-- inside one of them. Returns nil at the end, which is the end of the source, or
-- if `opening` is given, the `)` that closes the substitution opened there.
function Parser.nextCommand(p: Parser, opening: number?): { AndOr }?
	local function atEnd(token: Token): boolean
		return token.kind == "end" or (opening ~= nil and isOperator(token, ")"))
	end

	local first = skipToCommand(p)
	if atEnd(first) then
		if opening then
			if first.kind == "end" then
				Source.fail(p.src, "unterminated '$('", opening, true)
			end
			p.token = nil -- the cursor is now after the `)`
		end
		return nil
	end

	local list = {}
	repeat
		local command = parseAndOr(p)
		table.insert(list, command)
		local separated = parseSeparator(p, command)
	until not separated or peekCommandWord(p, true).kind == "newline" or atEnd(peek(p))

	local token = peek(p)
	if token.kind ~= "newline" and not atEnd(token) then
		unexpected(p, token)
	end
	local document = p.lx.pending[1]
	if document then
		Source.fail(p.src, `here-document '{document.delimiter}' has no body before the closing ')'`, token.start)
	end
	return list
end

-- Compound commands ---------------------------------------------------------

local function parseSubshell(p: Parser): types.CompoundCommand
	local opening = advance(p)
	local body = parseList(p)
	local token = peek(p)
	if not isOperator(token, ")") then
		local line = Source.position(p.src, opening.start).line
		unexpected(p, token, `')' for the '(' on line {line}`)
	end
	advance(p)
	return { kind = "Subshell", body = body, redirects = parseRedirects(p), span = spanFrom(p, opening) }
end

local function parseBraceGroup(p: Parser): types.CompoundCommand
	local opening = advance(p)
	local body = parseList(p)
	expectReserved(p, "}", opening)
	return { kind = "BraceGroup", body = body, redirects = parseRedirects(p), span = spanFrom(p, opening) }
end

local function parseIf(p: Parser): types.CompoundCommand
	local opening = advance(p)
	local branches: { types.IfBranch } = {}
	local otherwise: { AndOr }? = nil
	repeat
		local condition = parseList(p)
		expectReserved(p, "then", opening)
		table.insert(branches, { condition = condition, body = parseList(p) })
		local isElif = isWord(peek(p), "elif")
		if isElif then
			advance(p)
		end
	until not isElif
	if isWord(peek(p), "else") then
		advance(p)
		otherwise = parseList(p)
	end
	expectReserved(p, "fi", opening)
	return {
		kind = "IfClause",
		branches = branches,
		otherwise = otherwise,
		redirects = parseRedirects(p),
		span = spanFrom(p, opening),
	}
end

local function parseDoGroup(p: Parser, opening: Token): { AndOr }
	expectReserved(p, "do", opening)
	local body = parseList(p)
	expectReserved(p, "done", opening)
	return body
end

local function parseLoop(p: Parser): types.CompoundCommand
	local opening = advance(p)
	local condition = parseList(p)
	local body = parseDoGroup(p, opening)
	return {
		kind = if opening.value == "while" then "WhileClause" else "UntilClause",
		condition = condition,
		body = body,
		redirects = parseRedirects(p),
		span = spanFrom(p, opening),
	} :: types.LoopClause
end

local function parseFor(p: Parser): types.CompoundCommand
	local opening = advance(p)
	local nameToken = peek(p)
	if nameToken.kind ~= "word" or not string.find(nameToken.value, "^[%a_][%w_]*$") then
		unexpected(p, nameToken, "a variable name after 'for'")
	end
	advance(p)

	local words: { Word }? = nil
	if p.rules.forSemicolon and isOperator(peek(p), ";") then
		advance(p)
		skipNewlines(p)
	else
		skipNewlines(p)
		if isWord(peek(p), "in") then
			advance(p)
			local list = {}
			while peek(p).kind == "word" do
				table.insert(list, toWord(p, advance(p)))
			end
			if #list == 0 and not p.rules.forEmptyList then
				unexpected(p, peek(p), "a word after 'in'")
			end
			words = list
			local separated = isOperator(peek(p), ";")
			if separated then
				advance(p)
			end
			if not skipNewlines(p) and not separated then
				unexpected(p, peek(p), "';' or a newline after the words of 'for'")
			end
		end
	end

	local body = parseDoGroup(p, opening)
	return {
		kind = "ForClause",
		name = nameToken.value,
		words = words,
		body = body,
		redirects = parseRedirects(p),
		span = spanFrom(p, opening),
	}
end

local function parseCaseItem(p: Parser): types.CaseItem
	local first = peek(p)
	if isOperator(first, "(") then
		advance(p)
		if not p.rules.parenthesizedEsac and isWord(peek(p), "esac") then
			unexpected(p, peek(p), "a pattern")
		end
	end
	local patterns = { expectWord(p, "a pattern") }
	while isOperator(peek(p), "|") do
		advance(p)
		table.insert(patterns, expectWord(p, "a pattern after '|'"))
	end
	if not isOperator(peek(p), ")") then
		unexpected(p, peek(p), "')' after the pattern")
	end
	advance(p)

	local body = if endsList(skipToCommand(p)) then {} else parseList(p)
	local fallthrough = isOperator(peek(p), ";&")
	if fallthrough or isOperator(peek(p), ";;") then
		advance(p)
	elseif not p.rules.optionalLastTerminator then
		unexpected(p, peek(p), "';;'")
	elseif not isWord(peek(p), "esac") then
		unexpected(p, peek(p), "';;' or 'esac'")
	end
	return { patterns = patterns, body = body, fallthrough = fallthrough, span = spanFrom(p, first) }
end

local function parseCase(p: Parser): types.CompoundCommand
	local opening = advance(p)
	local word = expectWord(p, "a word after 'case'")
	skipNewlines(p)
	expectReserved(p, "in", opening)
	skipNewlines(p)
	local items = {}
	while not isWord(peek(p), "esac") do
		if peek(p).kind == "end" then
			expectReserved(p, "esac", opening)
		end
		table.insert(items, parseCaseItem(p))
		skipNewlines(p)
	end
	advance(p)
	return {
		kind = "CaseClause",
		word = word,
		items = items,
		redirects = parseRedirects(p),
		span = spanFrom(p, opening),
	}
end

local COMPOUND: { [string]: (p: Parser) -> types.CompoundCommand } = {
	["("] = parseSubshell,
	["{"] = parseBraceGroup,
	["if"] = parseIf,
	["while"] = parseLoop,
	["until"] = parseLoop,
	["for"] = parseFor,
	["case"] = parseCase,
}

-- Returns nil if the next token doesn't start a compound command.
local function parseCompound(p: Parser): types.CompoundCommand?
	local token = peekCommandWord(p, true)
	local parse = COMPOUND[token.value]
	if not parse or token.kind == "location" then -- the value of `{if}>` is `if`
		return nil
	end
	Source.enter(p.src, token.start)
	local command = parse(p)
	Source.leave(p.src)
	return command
end

-- Simple commands and functions ---------------------------------------------

-- Parses a function definition with the cursor after its name.
local function parseFunction(p: Parser, nameToken: Token): types.Command
	if not string.find(nameToken.value, "^[%a_][%w_]*$") then
		Source.fail(p.src, `{describe(p, nameToken)} is not a valid function name`, nameToken.start)
	end
	advance(p)
	if not isOperator(peek(p), ")") then
		unexpected(p, peek(p), "')'")
	end
	advance(p)
	skipNewlines(p)
	local body = parseCompound(p)
	if not body then
		return unexpected(p, peek(p), "a compound command as the function body")
	end
	return { kind = "FunctionDefinition", name = nameToken.value, body = body, span = spanFrom(p, nameToken) }
end

local function parseSimple(p: Parser): types.Command
	local first = peek(p)
	local assignments: { types.Assignment } = {}
	local words: { Word } = {}
	local redirects: { types.Redirect } = {}
	-- Whether the operands are those of `export` or `readonly`. `command` passes
	-- this on to the utility it runs (2.9.1.1).
	local isDeclaration = false
	local expectsUtility = true

	while true do
		local token = if #words == 0 then peekCommandWord(p, false) else peek(p)
		if startsRedirect(token) then
			table.insert(redirects, parseRedirect(p))
		elseif token.kind ~= "word" then
			break
		elseif #words == 0 and token.name then
			advance(p)
			local assignment: types.Assignment = {
				kind = "Assignment",
				name = token.name,
				value = assignmentValue(p, token),
				span = spanFrom(p, token),
			}
			table.insert(assignments, assignment)
		else
			advance(p)
			if isDeclaration and token.name then
				table.insert(words, declarationOperand(p, token))
			else
				table.insert(words, toWord(p, token))
			end
			if expectsUtility and token.value ~= "command" then
				expectsUtility = false
				isDeclaration = p.rules.declarationUtilities
					and (token.value == "export" or token.value == "readonly")
			end
			if #words == 1 and #assignments == 0 and #redirects == 0 and isOperator(peek(p), "(") then
				return parseFunction(p, token)
			end
		end
	end
	return {
		kind = "SimpleCommand",
		assignments = assignments,
		words = words,
		redirects = redirects,
		span = spanFrom(p, first),
	}
end

function parseCommand(p: Parser): types.Command
	local compound = parseCompound(p)
	if compound then
		return compound
	end
	local token = peek(p)
	if not startsRedirect(token) and (token.kind ~= "word" or isReserved(token.value)) then
		unexpected(p, token, if token.kind == "end" then "a command" else nil)
	end
	return parseSimple(p)
end

Parser.parseProgram = parseProgram

return Parser
