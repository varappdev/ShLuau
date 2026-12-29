--!strict
-- shluau: a parser for the POSIX shell command language.

local Editions = require("@self/editions")
local Parser = require("@self/parser")
local Source = require("@self/source")
local types = require("@self/types")

export type Position = types.Position
export type Span = types.Span
export type ParseError = types.ParseError
export type Edition = types.Edition
export type Options = types.Options
export type Literal = types.Literal
export type Escaped = types.Escaped
export type SingleQuoted = types.SingleQuoted
export type DollarSingleQuoted = types.DollarSingleQuoted
export type DoubleQuoted = types.DoubleQuoted
export type Tilde = types.Tilde
export type ParameterOperator = types.ParameterOperator
export type Parameter = types.Parameter
export type CommandSubstitution = types.CommandSubstitution
export type Arithmetic = types.Arithmetic
export type WordPart = types.WordPart
export type Word = types.Word
export type Assignment = types.Assignment
export type RedirectOperator = types.RedirectOperator
export type FileRedirect = types.FileRedirect
export type HereDocument = types.HereDocument
export type Redirect = types.Redirect
export type SimpleCommand = types.SimpleCommand
export type Subshell = types.Subshell
export type BraceGroup = types.BraceGroup
export type IfBranch = types.IfBranch
export type IfClause = types.IfClause
export type LoopClause = types.LoopClause
export type ForClause = types.ForClause
export type CaseItem = types.CaseItem
export type CaseClause = types.CaseClause
export type CompoundCommand = types.CompoundCommand
export type FunctionDefinition = types.FunctionDefinition
export type Command = types.Command
export type Pipeline = types.Pipeline
export type AndOr = types.AndOr
export type Program = types.Program

export type Reader = {
	-- Returns the next complete command. Returns nil at the end of the source,
	-- and nil with an error if the source is invalid, after which the reader
	-- can't be used.
	next: () -> ({ AndOr }?, ParseError?),
}

local shluau = {}

local function catch(ok: boolean, result: any?): (any, ParseError?)
	if ok then
		return result, nil
	elseif type(result) == "table" and result.position then
		return nil, result
	end
	return error(result, 0) -- a bug, not a syntax error
end

-- An unknown edition is a mistake of the caller, so it is raised, not returned.
local function rulesOf(options: Options?): Editions.Rules
	return Editions.rules(if options then options.edition else nil)
end

-- Parses a whole script. Returns the program, or nil and an error.
function shluau.parse(source: string, options: Options?): (Program?, ParseError?)
	local parser = Parser.new(Source.new(source), options or {}, rulesOf(options))
	return catch(pcall(Parser.parseProgram, parser, nil))
end

-- Parses a script one complete command at a time, as a shell does when it runs
-- one: nothing after a command is looked at until the next one is asked for.
function shluau.reader(source: string, options: Options?): Reader
	local parser = Parser.new(Source.new(source), options or {}, rulesOf(options))
	return {
		next = function()
			return catch(pcall(Parser.nextCommand, parser, nil))
		end,
	}
end

-- The text of a word after quote removal, or nil if it has any expansions.
function shluau.staticText(word: Word): string?
	local pieces = {}
	local function add(parts: { WordPart }): boolean
		for _, part in parts do
			if part.kind == "DoubleQuoted" then
				if not add(part.parts) then
					return false
				end
			elseif
				part.kind == "Literal"
				or part.kind == "Escaped"
				or part.kind == "SingleQuoted"
				or part.kind == "DollarSingleQuoted"
			then
				table.insert(pieces, part.value)
			else
				return false
			end
		end
		return true
	end
	return if add(word.parts) then table.concat(pieces) else nil
end

return shluau
