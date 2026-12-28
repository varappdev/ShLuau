--!strict
-- Writes syntax trees as compact S-expressions, to keep expected results in
-- tests readable.

local shluau = require("../src")

local dumpList: (list: { shluau.AndOr }) -> string

local function quote(value: string): string
	return (string.gsub(string.format("%q", value), "\\\n", "\\n"))
end

local function dumpParts(parts: { shluau.WordPart }): string
	local pieces = {}
	for _, part in parts do
		local piece: string
		if part.kind == "Literal" then
			piece = quote(part.value)
		elseif part.kind == "Escaped" then
			piece = `(esc {quote(part.value)})`
		elseif part.kind == "SingleQuoted" then
			piece = `(sq {quote(part.value)})`
		elseif part.kind == "DollarSingleQuoted" then
			piece = `(dsq {quote(part.value)})`
		elseif part.kind == "DoubleQuoted" then
			piece = `(dq {dumpParts(part.parts)})`
		elseif part.kind == "Tilde" then
			piece = `(tilde {quote(part.user)})`
		elseif part.kind == "Arithmetic" then
			piece = `(arith {dumpParts(part.parts)})`
		elseif part.kind == "CommandSubstitution" then
			piece = `({if part.backquoted then "bq" else "cmd"} {dumpList(part.body.body)})`
		elseif part.word then
			piece = `(param {part.name} {part.operator} {dumpParts(part.word.parts)})`
		elseif part.operator then
			piece = `(param {part.name} {part.operator})`
		else
			piece = `(param {part.name})`
		end
		table.insert(pieces, piece)
	end
	return table.concat(pieces, "+")
end

-- A word made of only unquoted text is written bare.
local function dumpWord(word: shluau.Word): string
	local first = word.parts[1]
	local text = if #word.parts == 1 and first.kind == "Literal" and string.find(first.value, "^[%w%p]+$")
		then first.value
		else `[{dumpParts(word.parts)}]`
	return (if word.assignment then "decl:" else "") .. text
end

local function dumpWords(words: { shluau.Word }): string
	local pieces = {}
	for _, word in words do
		table.insert(pieces, dumpWord(word))
	end
	return table.concat(pieces, " ")
end

local function dumpRedirect(redirect: shluau.Redirect): string
	local prefix = if redirect.location
		then `\{{redirect.location}}`
		elseif redirect.fd then tostring(redirect.fd)
		else ""
	if redirect.kind == "HereDocument" then
		local operator = if redirect.stripTabs then "<<-" else "<<"
		local quoted = if redirect.quoted then "quoted " else ""
		return `({prefix}{operator} {quoted}{quote(redirect.delimiter)} [{dumpParts(redirect.body.parts)}])`
	end
	return `({prefix}{redirect.operator} {dumpWord(redirect.target)})`
end

local function dumpCommand(command: shluau.Command): string
	if command.kind == "FunctionDefinition" then
		return `(function {command.name} {dumpCommand(command.body)})`
	end

	local result: string
	if command.kind == "SimpleCommand" then
		local pieces = {}
		for _, assignment in command.assignments do
			table.insert(pieces, `(= {assignment.name} {dumpWord(assignment.value)})`)
		end
		if #command.words > 0 then
			table.insert(pieces, dumpWords(command.words))
		end
		result = table.concat(pieces, " ")
	elseif command.kind == "Subshell" then
		result = `(subshell {dumpList(command.body)})`
	elseif command.kind == "BraceGroup" then
		result = `(group {dumpList(command.body)})`
	elseif command.kind == "IfClause" then
		local pieces = {}
		for _, branch in command.branches do
			table.insert(pieces, `({dumpList(branch.condition)} => {dumpList(branch.body)})`)
		end
		if command.otherwise then
			table.insert(pieces, `(else {dumpList(command.otherwise)})`)
		end
		result = `(if {table.concat(pieces, " ")})`
	elseif command.kind == "WhileClause" or command.kind == "UntilClause" then
		local name = if command.kind == "WhileClause" then "while" else "until"
		result = `({name} {dumpList(command.condition)} => {dumpList(command.body)})`
	elseif command.kind == "ForClause" then
		local words = if command.words then ` in ({dumpWords(command.words)})` else ""
		result = `(for {command.name}{words} {dumpList(command.body)})`
	else
		local pieces = {}
		for _, item in command.items do
			local ending = if item.fallthrough then " ;&" else ""
			table.insert(pieces, `(({dumpWords(item.patterns)}) {dumpList(item.body)}{ending})`)
		end
		result = `(case {dumpWord(command.word)} {table.concat(pieces, " ")})`
	end

	for _, redirect in command.redirects do
		result ..= (if result == "" then "" else " ") .. dumpRedirect(redirect)
	end
	return result
end

local function dumpPipeline(pipeline: shluau.Pipeline): string
	local pieces = {}
	for _, command in pipeline.commands do
		table.insert(pieces, dumpCommand(command))
	end
	return (if pipeline.negated then "! " else "") .. table.concat(pieces, " | ")
end

function dumpList(list: { shluau.AndOr }): string
	local pieces = {}
	for _, andOr in list do
		local piece = dumpPipeline(andOr.pipelines[1])
		for i, operator in andOr.operators do
			piece ..= ` {operator} {dumpPipeline(andOr.pipelines[i + 1])}`
		end
		table.insert(pieces, piece .. (if andOr.background then " &" else ""))
	end
	return table.concat(pieces, "; ")
end

return dumpList
