--!strict
-- The syntax tree. Every node has a `kind` to switch on and a `span` that
-- locates it in the original source.

export type Position = {
	offset: number, -- 1-based byte offset
	line: number, -- 1-based
	column: number, -- 1-based, in bytes
}

-- `stop` is exclusive. Text produced by an alias is located at the alias name.
export type Span = { start: Position, stop: Position }

export type ParseError = {
	message: string,
	position: Position,
	-- True when the source ended too early, so more input could complete it.
	incomplete: boolean,
}

-- The editions of POSIX that specify the shell, by the year of the IEEE standard or
-- corrigendum.
export type Edition = "1992" | "2001" | "2002" | "2004" | "2008" | "2013" | "2016" | "2017" | "2024"

export type Options = {
	-- The edition whose syntax to follow. The default is the latest.
	edition: Edition?,
	-- Alias names and values, substituted as described in POSIX 2.3.1. The table
	-- is read during parsing, so a `Reader` sees changes made between commands.
	aliases: { [string]: string }?,
	-- Recognize the `{name}>file` form as a redirection. It is optional in the 2024
	-- edition, and an extension in the others.
	ioLocations: boolean?,
}

-- Words ---------------------------------------------------------------------

-- Text. Pattern characters such as `*` are active in it, unless the literal is
-- inside a DoubleQuoted part or a here-document.
export type Literal = { kind: "Literal", value: string, span: Span }

-- One character quoted by a backslash outside of double quotes.
export type Escaped = { kind: "Escaped", value: string, span: Span }

export type SingleQuoted = { kind: "SingleQuoted", value: string, span: Span }

-- `$'...'`, since the 2024 edition. The value has its escape sequences decoded.
export type DollarSingleQuoted = { kind: "DollarSingleQuoted", value: string, span: Span }

export type DoubleQuoted = { kind: "DoubleQuoted", parts: { WordPart }, span: Span }

-- `~` or `~user`; `user` is empty for a plain `~`.
export type Tilde = { kind: "Tilde", user: string, span: Span }

export type ParameterOperator =
	"length"
	| "-"
	| ":-"
	| "="
	| ":="
	| "?"
	| ":?"
	| "+"
	| ":+"
	| "%"
	| "%%"
	| "#"
	| "##"

export type Parameter = {
	kind: "Parameter",
	name: string, -- a variable name, a positional number, or one of @*#?-$!
	operator: ParameterOperator?,
	word: Word?, -- present for every operator except "length"
	span: Span,
}

export type CommandSubstitution = {
	kind: "CommandSubstitution",
	backquoted: boolean,
	body: Program,
	span: Span,
}

-- The expression is kept as word parts, because POSIX expands it before it is
-- evaluated and so its operators are not known until run time.
export type Arithmetic = { kind: "Arithmetic", parts: { WordPart }, span: Span }

export type WordPart =
	Literal
	| Escaped
	| SingleQuoted
	| DollarSingleQuoted
	| DoubleQuoted
	| Tilde
	| Parameter
	| CommandSubstitution
	| Arithmetic

export type Word = {
	kind: "Word",
	parts: { WordPart },
	-- True for the `name=value` operands of `export` and `readonly`, which are
	-- expanded like assignments since the 2024 edition.
	assignment: boolean?,
	span: Span,
}

-- Commands ------------------------------------------------------------------

export type Assignment = { kind: "Assignment", name: string, value: Word, span: Span }

export type RedirectOperator = "<" | ">" | ">|" | ">>" | "<&" | ">&" | "<>"

export type FileRedirect = {
	kind: "FileRedirect",
	operator: RedirectOperator,
	fd: number?, -- as written; nil means the operator's default
	location: string?, -- the name in `{name}>file`
	target: Word,
	span: Span,
}

export type HereDocument = {
	kind: "HereDocument",
	fd: number?,
	location: string?,
	delimiter: string,
	quoted: boolean, -- the delimiter was quoted, so the body is not expanded
	stripTabs: boolean, -- `<<-`; the tabs are already removed from the body
	body: Word,
	span: Span, -- of the operator and delimiter
}

export type Redirect = FileRedirect | HereDocument

export type SimpleCommand = {
	kind: "SimpleCommand",
	assignments: { Assignment },
	words: { Word }, -- command name and arguments; may be empty
	redirects: { Redirect },
	span: Span,
}

export type Subshell = { kind: "Subshell", body: { AndOr }, redirects: { Redirect }, span: Span }

export type BraceGroup = { kind: "BraceGroup", body: { AndOr }, redirects: { Redirect }, span: Span }

export type IfBranch = { condition: { AndOr }, body: { AndOr } }

export type IfClause = {
	kind: "IfClause",
	branches: { IfBranch }, -- `if`, then each `elif`
	otherwise: { AndOr }?,
	redirects: { Redirect },
	span: Span,
}

export type LoopClause = {
	kind: "WhileClause" | "UntilClause",
	condition: { AndOr },
	body: { AndOr },
	redirects: { Redirect },
	span: Span,
}

export type ForClause = {
	kind: "ForClause",
	name: string,
	words: { Word }?, -- nil without an `in`, which means "$@"
	body: { AndOr },
	redirects: { Redirect },
	span: Span,
}

export type CaseItem = {
	patterns: { Word },
	body: { AndOr }, -- may be empty
	fallthrough: boolean, -- ended by `;&`, since the 2024 edition
	span: Span,
}

export type CaseClause = {
	kind: "CaseClause",
	word: Word,
	items: { CaseItem },
	redirects: { Redirect },
	span: Span,
}

export type CompoundCommand = Subshell | BraceGroup | IfClause | LoopClause | ForClause | CaseClause

export type FunctionDefinition = {
	kind: "FunctionDefinition",
	name: string,
	body: CompoundCommand,
	span: Span,
}

export type Command = SimpleCommand | CompoundCommand | FunctionDefinition

export type Pipeline = { kind: "Pipeline", negated: boolean, commands: { Command }, span: Span }

-- `operators[i]` joins `pipelines[i]` and `pipelines[i + 1]`.
export type AndOr = {
	kind: "AndOr",
	pipelines: { Pipeline },
	operators: { "&&" | "||" },
	background: boolean, -- ended by `&`
	span: Span,
}

export type Program = { kind: "Program", body: { AndOr }, span: Span }

return nil
