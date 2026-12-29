--!strict
-- Token recognition (POSIX 2.3) and the structure of words: quoting (2.2) and
-- expansions (2.6). Command substitutions are parsed by calling back into the
-- parser, which is what makes their closing parenthesis unambiguous.

local Editions = require("./editions")
local Source = require("./source")
local types = require("./types")

type Source = Source.Source
type Word = types.Word
type WordPart = types.WordPart
type Program = types.Program

export type Token = {
	kind: "word" | "operator" | "newline" | "number" | "location" | "end",
	-- The operator, the fd digits, the location name, or for a word made of only
	-- unquoted text, that text. Empty for any other word.
	value: string,
	start: number,
	stop: number,
	parts: { WordPart },
	-- Source positions of the literal parts.
	starts: { [WordPart]: number },
	-- For a word that starts with `name=`, that name.
	name: string?,
}

export type Lexer = {
	src: Source,
	ioLocations: boolean,
	rules: Editions.Rules,
	-- Here-documents whose bodies start after the next newline.
	pending: { types.HereDocument },
	-- Parses commands up to the end of the source, or up to and including a `)`.
	parseProgram: (src: Source, closing: number?) -> Program,
}

-- What surrounds the text being read:
--   word         an ordinary token
--   double       "..."
--   document     the body of a here-document
--   brace        the word in ${x-word}, with quoting as usual
--   doubleBrace  the word in ${x-word} within double quotes
--   arithmetic   $((...))
type Mode = "word" | "double" | "document" | "brace" | "doubleBrace" | "arithmetic"

local BACKSLASH, NEWLINE, DOLLAR, BACKQUOTE = 92, 10, 36, 96
local SINGLE, DOUBLE, OPEN, CLOSE = 39, 34, 40, 41
local OPEN_BRACE, CLOSE_BRACE, HASH, EQUALS = 123, 125, 35, 61
local SPACE, TAB, COLON, LESS, GREATER, AMPERSAND = 32, 9, 58, 60, 62, 38

local function set(characters: string): { [number]: boolean }
	local result = {}
	for _, byte in { string.byte(characters, 1, -1) } do
		result[byte] = true
	end
	return result
end

local DELIMITERS = set(" \t\n|&;<>()")
local SPECIAL_PARAMETERS = set("@*#?-$!")

-- Every prefix of an operator is an operator, so matching can be greedy.
local OPERATORS: { [string]: boolean } = {}
for _, operator in
	{ "|", "&", ";", "<", ">", "(", ")", "||", "&&", ";;", ";&", "<<", "<<-", "<&", "<>", ">>", ">&", ">|" }
do
	OPERATORS[operator] = true
end

-- The characters that a backslash quotes, for the modes where it is limited.
local ESCAPABLE: { [Mode]: { [number]: boolean } } = {
	double = set('$`"\\'),
	document = set("$`\\"),
	doubleBrace = set('$`"\\}'),
	arithmetic = set("$`\\"),
}

-- The same for `doubleBrace` in editions with `escapedOpeningBrace`.
local ESCAPABLE_WITH_BRACES = set('$`"\\{}')

local SIMPLE_ESCAPES: { [string]: string } = {
	['"'] = '"',
	["'"] = "'",
	["\\"] = "\\",
	a = "\a",
	b = "\b",
	e = "\27",
	f = "\f",
	n = "\n",
	r = "\r",
	t = "\t",
	v = "\v",
}

local Lexer = {}

local readParts: (lx: Lexer, mode: Mode) -> ({ WordPart }, { [WordPart]: number }, number, string?)

function Lexer.new(
	src: Source,
	ioLocations: boolean,
	rules: Editions.Rules,
	parseProgram: (Source, number?) -> Program
): Lexer
	return { src = src, ioLocations = ioLocations, rules = rules, pending = {}, parseProgram = parseProgram }
end

-- Quoting -------------------------------------------------------------------

-- Reads `'...'` with the cursor on the opening quote.
local function readSingleQuoted(src: Source): WordPart
	local start = src.pos
	local close = string.find(src.text, "'", start + 1, true)
	if not close then
		return Source.fail(src, "unterminated single quote", start, true)
	end
	src.pos = close + 1
	return {
		kind = "SingleQuoted",
		value = string.sub(src.text, start + 1, close - 1),
		span = Source.span(src, start, src.pos),
	}
end

-- Decodes the escape sequence after the backslash at `pos`. Returns the result
-- and the position after the sequence.
local function decodeEscape(text: string, pos: number): (string, number)
	local character = string.sub(text, pos + 1, pos + 1)
	local simple = SIMPLE_ESCAPES[character]
	if simple then
		return simple, pos + 2
	end
	if character == "x" then
		local digits = string.match(text, "^%x%x?", pos + 2)
		if digits then
			return string.char(tonumber(digits, 16) :: number), pos + 2 + #digits
		end
	elseif character == "c" then
		local control = string.byte(text, pos + 2)
		if control and control ~= SINGLE then
			local width = if string.sub(text, pos + 2, pos + 3) == "\\\\" then 2 else 1
			local value = if control == 63 then 127 else bit32.band(control, 31)
			return string.char(value), pos + 2 + width
		end
	else
		local digits = string.match(text, "^[0-7][0-7]?[0-7]?", pos + 1)
		if digits then
			return string.char(bit32.band(tonumber(digits, 8) :: number, 255)), pos + 1 + #digits
		end
	end
	-- Unspecified by POSIX. Keep the backslash, as other shells do.
	return "\\" .. character, pos + 2
end

-- Decodes the text after `$'`. Returns nil if there is no closing quote.
local function decodeDollarSingle(text: string, pos: number): (string?, number)
	local pieces: { string } = {}
	while true do
		local special = string.find(text, "['\\]", pos)
		if not special then
			return nil, pos
		end
		table.insert(pieces, string.sub(text, pos, special - 1))
		if string.byte(text, special) == SINGLE then
			return table.concat(pieces), special + 1
		end
		local value: string
		value, pos = decodeEscape(text, special)
		table.insert(pieces, value)
	end
end

-- Removes quoting from a here-document delimiter, which is never expanded.
local function removeQuotes(raw: string, rules: Editions.Rules): (string, boolean)
	local pieces: { string } = {}
	local quoted = false
	local pos = 1
	local inDouble = false
	while pos <= #raw do
		local character = string.sub(raw, pos, pos)
		local following = string.sub(raw, pos + 1, pos + 1)
		if character == "\\" and following == "\n" then
			pos += 2
		elseif character == "\\" and (not inDouble or string.find('$`"\\', following, 1, true)) then
			quoted = true
			table.insert(pieces, following)
			pos += 2
		elseif character == '"' then
			quoted = true
			inDouble = not inDouble
			pos += 1
		elseif character == "'" and not inDouble then
			quoted = true
			local close = string.find(raw, "'", pos + 1, true) or #raw + 1
			table.insert(pieces, string.sub(raw, pos + 1, close - 1))
			pos = close + 1
		elseif character == "$" and following == "'" and not inDouble and rules.dollarSingleQuotes then
			quoted = true
			local value, after = decodeDollarSingle(raw, pos + 2)
			table.insert(pieces, value or "")
			pos = after
		else
			table.insert(pieces, character)
			pos += 1
		end
	end
	return table.concat(pieces), quoted
end

-- Expansions ----------------------------------------------------------------

-- Reads a variable name, positional number or special parameter, if there is
-- one. Without braces, a positional parameter has a single digit.
local function readParameterName(src: Source, braced: boolean): string?
	local byte = Source.peek(src)
	if not byte then
		return nil
	end
	if SPECIAL_PARAMETERS[byte] then
		src.pos += 1
		return string.char(byte)
	end

	local pattern = "[%a_]"
	if string.find(string.char(byte), "%d") then
		if not braced then
			src.pos += 1
			return string.char(byte)
		end
		pattern = "%d"
	end
	local characters = {}
	while byte and string.find(string.char(byte), pattern) do
		table.insert(characters, string.char(byte))
		src.pos += 1
		byte = Source.peek(src)
		if pattern == "[%a_]" then
			pattern = "[%w_]"
		end
	end
	return if #characters > 0 then table.concat(characters) else nil
end

-- Reads the operator in `${name<operator>word}`.
local function readParameterOperator(src: Source): types.ParameterOperator?
	local byte = Source.peek(src)
	local operator = ""
	if byte == COLON then
		src.pos += 1
		operator = ":"
		byte = Source.peek(src)
	end
	local character: string = if byte then string.char(byte) else ""
	if character ~= "" and string.find("-=?+", character, 1, true) then
		src.pos += 1
		return (operator .. character) :: any
	elseif operator == "" and (character == "%" or character == "#") then
		src.pos += 1
		if Source.peek(src) == byte then
			src.pos += 1
			return (character .. character) :: any
		end
		return character :: any
	end
	return nil
end

-- Reads `${...}` with the cursor after the opening brace.
local function readBraced(lx: Lexer, start: number, quoted: boolean): WordPart
	local src = lx.src

	local function closes(): boolean
		if Source.peek(src) == CLOSE_BRACE then
			src.pos += 1
			return true
		end
		return false
	end

	-- `#` is both the length operator and a parameter. It is the operator only
	-- if a parameter and then the closing brace follow.
	if Source.peek(src) == HASH then
		local afterHash = src.pos + 1
		src.pos = afterHash
		local name = readParameterName(src, true)
		if name and closes() then
			return { kind = "Parameter", name = name, operator = "length", span = Source.span(src, start, src.pos) }
		end
		src.pos = afterHash - 1
	end

	local name = readParameterName(src, true)
	if name and closes() then
		return { kind = "Parameter", name = name, span = Source.span(src, start, src.pos) }
	end
	local operator = if name then readParameterOperator(src) else nil
	if not name or not operator then
		if Source.peek(src) == nil then
			return Source.fail(src, "unterminated '${'", start, true)
		end
		return Source.fail(src, "bad parameter expansion", start)
	end

	-- The pattern in ${x#pattern} has its own quoting, even in double quotes.
	local isPattern = string.find(operator, "^[%%#]") ~= nil
	local wordStart = src.pos
	local parts, starts, wordStop = readParts(lx, if quoted and not isPattern then "doubleBrace" else "brace")
	if not closes() then
		return Source.fail(src, "unterminated '${'", start, true)
	end
	local word: Word = {
		kind = "Word",
		parts = if quoted then parts else Lexer.splitTildes(src, parts, starts, false),
		span = Source.span(src, wordStart, wordStop),
	}
	return {
		kind = "Parameter",
		name = name,
		operator = operator,
		word = word,
		span = Source.span(src, start, src.pos),
	}
end

-- Reads `$((...))` with the cursor after the second parenthesis. Returns nil if
-- the parentheses don't pair up as they must in an arithmetic expansion.
local function readArithmetic(lx: Lexer, start: number): WordPart?
	local src = lx.src
	local parts = readParts(lx, "arithmetic")
	if Source.peek(src) == nil then
		return Source.fail(src, "unterminated '$(('", start, true)
	end
	src.pos += 1
	if Source.peek(src) ~= CLOSE then
		return nil
	end
	src.pos += 1
	return { kind = "Arithmetic", parts = parts, span = Source.span(src, start, src.pos) }
end

local function readCommandSubstitution(lx: Lexer, start: number): WordPart
	local src = lx.src
	local body = lx.parseProgram(src, start)
	return {
		kind = "CommandSubstitution",
		backquoted = false,
		body = body,
		span = Source.span(src, start, src.pos),
	}
end

-- Reads `$(...)` or `$((...))` with the cursor after the first parenthesis.
-- `$((` is arithmetic if it can be, and otherwise a substitution that starts
-- with a subshell (2.6.3).
local function readParenthesized(lx: Lexer, start: number): WordPart
	local src = lx.src
	if Source.peek(src) ~= OPEN or src.notArithmetic[src.pos] then
		return readCommandSubstitution(lx, start)
	end

	local key = src.pos
	local depth = src.depth
	local snapshot = Source.save(src)
	src.pos += 1
	local ok, result = pcall(readArithmetic, lx, start)
	if ok and result then
		return result
	elseif not ok and Source.isTooDeep(result) then
		return error(result, 0)
	end

	if src.text ~= snapshot.text then
		-- An alias was replaced, so the positions found since are not valid.
		table.clear(src.notArithmetic)
	end
	src.depth = depth
	Source.restore(src, snapshot)
	src.notArithmetic[key] = true
	if ok then
		return readCommandSubstitution(lx, start)
	end
	local substitutionOk, substitution = pcall(readCommandSubstitution, lx, start)
	if substitutionOk then
		return substitution
	end
	return error(if Source.isTooDeep(substitution) then substitution else result, 0)
end

-- Reads an expansion with the cursor on `$`. Returns nil, with the cursor after
-- the `$`, if it doesn't start one.
local function readDollar(lx: Lexer, quoted: boolean): WordPart?
	local src = lx.src
	local start = src.pos
	src.pos += 1
	local byte = Source.peek(src)

	if byte == OPEN or byte == OPEN_BRACE then
		src.pos += 1
		Source.enter(src, start)
		local part = if byte == OPEN then readParenthesized(lx, start) else readBraced(lx, start, quoted)
		Source.leave(src)
		return part
	elseif byte == SINGLE and not quoted and lx.rules.dollarSingleQuotes then
		local value, after = decodeDollarSingle(src.text, src.pos + 1)
		if not value then
			return Source.fail(src, "unterminated single quote", start, true)
		end
		src.pos = after
		return { kind = "DollarSingleQuoted", value = value, span = Source.span(src, start, after) }
	end

	local name = readParameterName(src, false)
	if name then
		return { kind = "Parameter", name = name, span = Source.span(src, start, src.pos) }
	end
	return nil
end

-- Reads `` `...` `` with the cursor on the opening backquote. One level of
-- backslashes is removed, and the result is parsed as a source of its own.
local function readBackquoted(lx: Lexer, mode: Mode): WordPart
	local src = lx.src
	local start = src.pos
	local pieces: { string } = {}
	local map: { number } = {}
	local pos = start + 1
	while true do
		local character: string = string.sub(src.text, pos, pos)
		if character == "" then
			return Source.fail(src, "unterminated backquote", start, true)
		elseif character == "`" then
			break
		elseif character == "\\" then
			local following = string.sub(src.text, pos + 1, pos + 1)
			local inDouble = mode == "double" or mode == "doubleBrace"
			if following == "$" or following == "`" or following == "\\" or (inDouble and following == '"') then
				pos += 1
				character = following
			elseif following ~= "" then
				table.insert(pieces, character)
				table.insert(map, Source.origin(src, pos))
				pos += 1
				character = following
			end
		end
		table.insert(pieces, character)
		table.insert(map, Source.origin(src, pos))
		pos += 1
	end
	table.insert(map, Source.origin(src, pos))
	src.pos = pos + 1

	Source.enter(src, start)
	local body = lx.parseProgram(Source.derive(src, table.concat(pieces), map))
	Source.leave(src)
	return {
		kind = "CommandSubstitution",
		backquoted = true,
		body = body,
		span = Source.span(src, start, src.pos),
	}
end

-- Words ---------------------------------------------------------------------

local function readDoubleQuoted(lx: Lexer): WordPart
	local src = lx.src
	local start = src.pos
	src.pos += 1
	local parts = readParts(lx, "double")
	if Source.peek(src) == nil then
		return Source.fail(src, "unterminated double quote", start, true)
	end
	src.pos += 1
	return { kind = "DoubleQuoted", parts = parts, span = Source.span(src, start, src.pos) }
end

-- Reads word parts up to the end of the text that `mode` describes, leaving the
-- cursor on what ended it. Returns the parts, the positions of the literal
-- ones, the end of the last part, and the name if the text starts with `name=`.
function readParts(lx: Lexer, mode: Mode): ({ WordPart }, { [WordPart]: number }, number, string?)
	local src = lx.src
	local unquoted = mode == "word" or mode == "brace"
	local escapable = if mode == "doubleBrace" and lx.rules.escapedOpeningBrace
		then ESCAPABLE_WITH_BRACES
		else ESCAPABLE[mode]
	local parts: { WordPart } = {}
	local starts: { [WordPart]: number } = {}
	local stop = src.pos
	local parentheses = 0
	local assignmentName: string? = nil

	local text: { string } = {}
	local textStart = 0

	local function addText(value: string, start: number)
		if #text == 0 then
			textStart = start
		end
		table.insert(text, value)
	end

	local function flush()
		if #text > 0 then
			local literal: WordPart =
				{ kind = "Literal", value = table.concat(text), span = Source.span(src, textStart, stop) }
			table.insert(parts, literal)
			starts[literal] = textStart
			table.clear(text)
		end
	end

	local function add(part: WordPart)
		flush()
		table.insert(parts, part)
	end

	while true do
		local byte = Source.peek(src)
		local start = src.pos
		if byte == nil then
			break
		elseif mode == "word" and DELIMITERS[byte] then
			break
		elseif mode == "double" and byte == DOUBLE then
			break
		elseif (mode == "brace" or mode == "doubleBrace") and byte == CLOSE_BRACE then
			break
		elseif mode == "arithmetic" and byte == CLOSE and parentheses == 0 then
			break
		elseif byte == BACKSLASH then
			local following = string.byte(src.text, start + 1)
			if following == nil or (escapable and not escapable[following]) then
				src.pos += 1
				addText("\\", start)
			elseif escapable then
				src.pos += 2
				addText(string.char(following), start)
			else
				-- Take a whole UTF-8 character, so that the value is valid text.
				local character = string.match(src.text, "^[\xC2-\xF4][\x80-\xBF]+", start + 1)
					or string.char(following)
				src.pos += 1 + #character
				add({ kind = "Escaped", value = character, span = Source.span(src, start, src.pos) })
			end
		elseif byte == DOUBLE and mode ~= "document" and mode ~= "arithmetic" then
			add(readDoubleQuoted(lx))
		elseif byte == SINGLE and unquoted then
			add(readSingleQuoted(src))
		elseif byte == BACKQUOTE then
			add(readBackquoted(lx, mode))
		elseif byte == DOLLAR then
			local part = readDollar(lx, not unquoted)
			if part then
				add(part)
			else
				src.pos = start + 1
				addText("$", start)
			end
		else
			if byte == EQUALS and mode == "word" and #parts == 0 and not assignmentName then
				assignmentName = string.match(table.concat(text), "^[%a_][%w_]*$")
			elseif byte == OPEN then
				parentheses += 1
			elseif byte == CLOSE then
				parentheses -= 1
			end
			-- Read ordinary characters in bulk.
			local run = string.match(src.text, "^[^%s\\\"'`$|&;<>()}=]+", start) or string.char(byte)
			src.pos += #run
			addText(run, start)
		end
		stop = src.pos
	end
	flush()
	return parts, starts, stop, assignmentName
end

-- Separates tilde-prefixes (2.6.1) from the literals that contain them. In an
-- assignment they can also follow a colon.
function Lexer.splitTildes(
	src: Source,
	parts: { WordPart },
	starts: { [WordPart]: number },
	inAssignment: boolean
): { WordPart }
	local result: { WordPart } = {}
	local pattern = if inAssignment then "^~([^/:]*)()" else "^~([^/]*)()"

	for index, part in parts do
		local start = starts[part]
		if part.kind ~= "Literal" or not start then
			table.insert(result, part)
			continue
		end

		local value = part.value
		local from = 1 -- start of the text not yet in the result
		-- Source positions are only asked for in increasing order.
		local cursor, cursorIndex = start, 1
		local function positionOf(at: number): number
			cursor = Source.skip(src, cursor, at - cursorIndex)
			cursorIndex = at
			return cursor
		end
		local function spanOf(first: number, stop: number): types.Span
			local firstPosition = positionOf(first)
			return Source.span(src, firstPosition, positionOf(stop))
		end
		local function addLiteral(stop: number)
			if stop > from then
				table.insert(result, {
					kind = "Literal",
					value = string.sub(value, from, stop - 1),
					span = spanOf(from, stop),
				} :: WordPart)
			end
		end

		local candidate: number? = if index == 1 then 1 else nil
		if not candidate and inAssignment then
			local colon = string.find(value, ":~", 1, true)
			candidate = if colon then colon + 1 else nil
		end
		while candidate do
			local user, after = string.match(value, pattern, candidate)
			-- The prefix must be entirely unquoted text, so if it runs to the end
			-- of this literal there can't be another part after it.
			if user and ((after :: any) <= #value or index == #parts) then
				local stop = (after :: any) :: number
				addLiteral(candidate)
				table.insert(result, {
					kind = "Tilde",
					user = user,
					span = spanOf(candidate, stop),
				} :: WordPart)
				from = stop
			end
			local colon = if inAssignment then string.find(value, ":~", candidate, true) else nil
			candidate = if colon then colon + 1 else nil
		end
		addLiteral(#value + 1)
	end
	return result
end

-- Here-documents ------------------------------------------------------------

function Lexer.readDelimiter(lx: Lexer, token: Token): (string, boolean)
	return removeQuotes(string.sub(lx.src.text, token.start, token.stop - 1), lx.rules)
end

-- Reads one body with the cursor at the start of its first line.
local function readHereDocument(lx: Lexer, document: types.HereDocument)
	local src = lx.src
	local text = src.text
	local bodyStart = src.pos
	-- Pieces of the body, as ranges of the source.
	local ranges: { { number } } = {}
	local pos = bodyStart

	while true do
		local lineStart = pos
		if pos > #text then
			Source.fail(src, `here-document is missing its closing '{document.delimiter}'`, bodyStart, true)
		end

		-- A line, which continues past escaped newlines unless quoted.
		local line: { { number } } = {}
		while true do
			local newline = string.find(text, "\n", pos, true) or #text + 1
			local backslashes = string.match(string.sub(text, pos, newline - 1), "\\*$") :: string
			if document.quoted or #backslashes % 2 == 0 or newline > #text then
				table.insert(line, { pos, newline - 1 })
				pos = newline + 1
				break
			end
			table.insert(line, { pos, newline - 2 })
			pos = newline + 1
		end

		if document.stripTabs then
			for _, range in line do
				local after = string.find(text, "[^\t]", range[1]) or #text + 1
				range[1] = math.min(after, range[2] + 1)
				if range[1] <= range[2] then
					break
				end
			end
		end

		local pieces = {}
		for _, range in line do
			table.insert(pieces, string.sub(text, range[1], range[2]))
		end
		if table.concat(pieces) == document.delimiter then
			src.pos = math.min(pos, #text + 1)
			pos = lineStart
			break
		end
		line[#line][2] += 1 -- the newline
		table.move(line, 1, #line, #ranges + 1, ranges)
	end

	local pieces = {}
	for _, range in ranges do
		table.insert(pieces, string.sub(text, range[1], range[2]))
	end
	local content = table.concat(pieces)
	local span = Source.span(src, bodyStart, pos)
	local parts: { WordPart }
	if content == "" then
		parts = {}
	elseif document.quoted or not string.find(content, "[$`\\]") then
		local literal: types.Literal = { kind = "Literal", value = content, span = span }
		parts = { literal } :: { WordPart }
	else
		local map = {}
		for _, range in ranges do
			for i = range[1], math.min(range[2], #text) do
				table.insert(map, Source.origin(src, i))
			end
		end
		table.insert(map, Source.origin(src, pos))
		local derived = Source.derive(src, content, map)
		parts = readParts(Lexer.new(derived, lx.ioLocations, lx.rules, lx.parseProgram), "document")
	end
	document.body = { kind = "Word", parts = parts, span = span }
end

-- Tokens --------------------------------------------------------------------

function Lexer.next(lx: Lexer): Token
	local src = lx.src
	local byte = Source.peek(src)
	while byte == SPACE or byte == TAB or byte == HASH do
		if byte == HASH then
			src.pos = string.find(src.text, "\n", src.pos, true) or #src.text + 1
			byte = string.byte(src.text, src.pos)
		else
			src.pos += 1
			byte = Source.peek(src)
		end
	end

	local start = src.pos
	local function token(kind: any, value: string): Token
		return { kind = kind, value = value, start = start, stop = src.pos, parts = {}, starts = {} }
	end

	if byte == nil then
		local document = lx.pending[1]
		if document then
			Source.fail(src, `here-document is missing its closing '{document.delimiter}'`, start, true)
		end
		return token("end", "")
	elseif byte == NEWLINE then
		src.pos += 1
		local result = token("newline", "\n")
		local pending = lx.pending
		lx.pending = {}
		for _, document in pending do
			readHereDocument(lx, document)
		end
		return result
	elseif DELIMITERS[byte] then
		local operator = ""
		local stop = start
		while byte and OPERATORS[operator .. string.char(byte)] do
			if operator == ";" and byte == AMPERSAND and not lx.rules.caseFallthrough then
				break
			end
			operator ..= string.char(byte)
			src.pos += 1
			stop = src.pos
			byte = Source.peek(src)
		end
		local result = token("operator", operator)
		result.stop = stop
		return result
	end

	local parts, starts, stop, name = readParts(lx, "word")
	local first = parts[1]
	local value = if #parts == 1 and first.kind == "Literal" then first.value else ""
	local kind = "word"
	local following = Source.peek(src)
	if following == LESS or following == GREATER then
		if string.find(value, "^%d+$") then
			kind = "number"
		elseif lx.ioLocations and string.find(value, "^{.+}$") then
			kind = "location"
			value = string.sub(value, 2, -2)
		end
	end
	return {
		kind = kind :: any,
		value = value,
		start = start,
		stop = stop,
		parts = parts,
		starts = starts,
		name = name,
	}
end

return Lexer
