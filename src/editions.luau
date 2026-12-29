--!strict
-- What the syntax of each edition of POSIX has. The README lists the
-- editions.

local types = require("./types")

export type Rules = {
	-- `$'...'`
	dollarSingleQuotes: boolean,
	-- `;&` after a `case` item
	caseFallthrough: boolean,
	-- `(esac)` as a `case` pattern
	parenthesizedEsac: boolean,
	-- The `name=value` operands of `export` and `readonly` are read as assignments.
	declarationUtilities: boolean,
	-- `\{` stands for `{` in `"${x-\{}"`, as `\}` does for `}`.
	escapedOpeningBrace: boolean,
	-- `for name; do`
	forSemicolon: boolean,
	-- `for name in; do`
	forEmptyList: boolean,
	-- The last `case` item can end without `;;`.
	optionalLastTerminator: boolean,
}

local ISSUE_8: Rules = {
	dollarSingleQuotes = true,
	caseFallthrough = true,
	parenthesizedEsac = true,
	declarationUtilities = true,
	escapedOpeningBrace = false,
	forSemicolon = true,
	forEmptyList = true,
	optionalLastTerminator = true,
}

local ISSUE_7_TC2 = table.clone(ISSUE_8)
ISSUE_7_TC2.dollarSingleQuotes = false
ISSUE_7_TC2.caseFallthrough = false
ISSUE_7_TC2.parenthesizedEsac = false
ISSUE_7_TC2.declarationUtilities = false
ISSUE_7_TC2.escapedOpeningBrace = true

local ISSUE_6 = table.clone(ISSUE_7_TC2)
ISSUE_6.forSemicolon = false

local POSIX_2 = table.clone(ISSUE_6)
POSIX_2.forEmptyList = false
POSIX_2.optionalLastTerminator = false

local RULES: { [string]: Rules } = {
	["1992"] = POSIX_2,
	["2001"] = ISSUE_6,
	["2002"] = ISSUE_6,
	["2004"] = ISSUE_6,
	["2008"] = ISSUE_6,
	["2013"] = ISSUE_6,
	["2016"] = ISSUE_7_TC2,
	["2017"] = ISSUE_7_TC2,
	["2024"] = ISSUE_8,
}

local Editions = {}

-- The rules of an edition, or of the latest one.
function Editions.rules(edition: types.Edition?): Rules
	local rules = if edition then RULES[edition] else ISSUE_8
	if not rules then
		error(`'{edition}' is not an edition of POSIX that specifies the shell`, 0)
	end
	return rules
end

return Editions
