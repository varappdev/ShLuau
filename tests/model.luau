--!strict
-- Writes random sources with what the parser says about them, for the Lean
-- model to be compared with. See `lean/README.md`.

local shluau = require("../src")

local FRAGMENTS = {
	"a", "b", "x", "é", "E", "1", "2", "10", "=", "a=", "a=1 ", ":", "~", "/", "-", "#", "%", "+", "?", "@", "*", ",",
	" ", " ", " ", " ", "\t", "\n", "\n", "\n", "\\\n", "\\", "'", '"', "`", "$", "'a b'", '"a b"', "\\'", "\0", "\xff",
	"$x", "${", "}", "${x}", "${#x}", "${x-", "${x:=", "${x##", "${#", "$(", "$(a)", "$((", "$((1+", "))", "$'", "$'\\'a'", "\\x4", "\\c", "\\c\\\\", "\\101", "\\`", "\\$",
	"(", ")", "|", "&", ";", ";;", ";&", "&&", "||", "<", ">", "<<", "<<-", ">&", "<&", "<>", ">>", ">|", "{fd}", "{if}",
	"<<E\n", "<<'E'\n", "<<-E\n", "\nE\n", "\n\tE\n",
	"if ", "then ", "elif ", "else ", "fi", "while ", "until ", "do ", "done", "for ", "in ", "case ", "esac", "{ ", "}", "!", "! ",
	"; then ", "; do ", "; done", "; fi", "; esac", "; }", "for x in a; do ", "for x\n", "case x in ", "a) b;; ", "(a|b) ", "f() { a; }", "f()", "()", "a\n",
}

-- Valid commands to start from, so that much of what is generated is valid.
local COMMANDS = {
	"a", "a b", "x=1 a", ">f", "a >f 2>&1", "(C)", "{ C; }", "if C; then C; fi", "if C\nthen C\nelse C\nfi",
	"if C; then C; elif C; then C; fi", "while C; do C; done", "until C\ndo C\ndone", "for x in a b; do C; done",
	"for x\ndo C; done", "for x; do C; done", "for x\n in\n do C; done", "case x in a) C;; b|c) C ;& (esac) esac", "case x in a) C\n esac",
	"case x in esac", "f() { C; }", "f()\n(C) >f", "! C", "C | C", "C && C", "C ||\n C", "C; C", "C & C", "C\nC", "a $(C)", "a `a`",
	"a $((1 + $(C)))", 'a "$(C)"', "a ${x-$(C)}", 'a "${x:-"$(C)"}"', "a <<E\n$(C)\nE\n", "a <<-'E'; C\n\tb\n\tE\n", "$((a); C)", "a <<E <<F\nE\nF\n",
	"{ C; } >f", "a \\\n b", "a # c\n", "$(C\n)", "a $'\\'' b",
}

local function command(depth: number): string
	local source: string
	repeat
		source = COMMANDS[math.random(#COMMANDS)]
	until depth > 0 or not string.find(source, "C")
	return (string.gsub(source, "C", function()
		return command(depth - 1)
	end))
end

local function fragments(): string
	local pieces = {}
	for i = 1, math.random(10) do
		pieces[i] = FRAGMENTS[math.random(#FRAGMENTS)]
	end
	return table.concat(pieces)
end

local EDITIONS: { shluau.Edition } = { "1992", "2001", "2002", "2004", "2008", "2013", "2016", "2017", "2024" }

-- Replaces a random part of the source with fragments.
local function mutate(source: string): string
	local start = math.random(#source + 1)
	local stop = math.min(#source + 1, start + math.random(0, 3))
	return string.sub(source, 1, start - 1) .. FRAGMENTS[math.random(#FRAGMENTS)] .. string.sub(source, stop)
end

-- Nests about as deep as the limit. Only in groups, because the model reads the
-- same tokens many times, and takes too long if they nest.
local function nested(): string
	local depth = math.random(148, 152)
	return string.rep("{ ", depth) .. "a" .. string.rep("; }", depth)
end

local count = tonumber((...)) or 10000
math.randomseed(tonumber((select(2, ...))) or 1)
for i = 1, count do
	local source = if i % 500 == 0
		then nested()
		elseif i % 4 == 0 then fragments()
		elseif i % 4 == 1 then command(3)
		else mutate(command(3))
	local ioLocations = math.random(2) == 1
	-- Half of the time the latest, since its syntax has the most to get wrong.
	local edition: shluau.Edition = if math.random(2) == 1 then "2024" else EDITIONS[math.random(#EDITIONS)]
	local program, err = shluau.parse(source, { edition = edition, ioLocations = ioLocations })
	local result = if program
		then "ok"
		elseif err and err.message == "nesting is too deep" then "too-deep"
		else "syntax-error"
	local hex = string.gsub(source, ".", function(character)
		return string.format("%02x", string.byte(character))
	end)
	print(`{edition} {if ioLocations then 1 else 0} {result} {hex}`)
end
