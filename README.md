# shluau

A parser for the POSIX shell command language, written in [Luau](https://luau.org).
It turns shell source text into a typed syntax tree. It does not run commands or
perform expansions.

It has no dependencies and uses only the standard library.

```luau
local shluau = require("./shluau/src")

local program, err = shluau.parse('grep -i "$pattern" < log.txt | sort && echo done')
if err then
	print(`{err.position.line}:{err.position.column}: {err.message}`)
	return
end
assert(program)

local pipeline = program.body[1].pipelines[1]
local grep = pipeline.commands[1]
if grep.kind == "SimpleCommand" then
	print(shluau.staticText(grep.words[1])) --> grep
	print(grep.redirects[1].kind) --> FileRedirect
end
```

## API

**`shluau.parse(source, options?)`** parses a whole script. It returns a
`Program`, or `nil` and a `ParseError`.

**`shluau.reader(source, options?)`** parses one complete command at a time, as a
shell does. Each call to `next()` returns a list of commands, `nil` at the end, or
`nil` and a `ParseError`.

**`shluau.staticText(word)`** returns the text of a word with its quotes removed,
or `nil` if the word has an expansion in it.

A `ParseError` has a `message`, a `position`, and `incomplete`, which is true if
the source ended too early. An interactive prompt can use that to ask for another
line.

The options are:

- `aliases`: a table of alias names and values to substitute. A reader sees
  changes made to it between commands.
- `ioLocations`: recognize `{name}>file`, which POSIX makes optional. The default
  is `false`.

## Syntax tree

Every node type is defined and described in [`src/types.luau`](src/types.luau).
In outline:

- `Program.body` is a list of `AndOr` nodes. Each holds pipelines joined by `&&`
  and `||`, and whether it runs in the background.
- A `Pipeline` holds commands: `SimpleCommand`, `Subshell`, `BraceGroup`,
  `IfClause`, `WhileClause`, `UntilClause`, `ForClause`, `CaseClause` or
  `FunctionDefinition`.
- A `Word` is a list of parts: `Literal`, `Escaped`, `SingleQuoted`,
  `DollarSingleQuoted`, `DoubleQuoted`, `Tilde`, `Parameter`,
  `CommandSubstitution` or `Arithmetic`. Quoting is kept, since it decides what
  field splitting and pathname expansion do later.

Nodes have a `span` with their position in the source.

## Conformance

The parser follows the Shell Command Language chapter of
[POSIX.1-2024](https://pubs.opengroup.org/onlinepubs/9799919799/utilities/V3_chap02.html),
including alias substitution, here-documents, `$'...'`, `;&`, and line
continuations anywhere in a token.

Where POSIX leaves a choice, or shells differ from it:

- Extensions such as `[[`, `((`, arrays, `function`, `&>` and `${x/a/b}` are not
  supported. Some of them are errors, and some parse as the ordinary words and
  operators they are in POSIX.
- Function names must be valid variable names, and function bodies must be
  compound commands.
- A bad parameter expansion is a syntax error, although many shells report it only
  when they run it.
- The contents of `$((...))` are kept as word parts. POSIX expands them before
  evaluating them, so the expression is only known at run time.
- Nesting is limited to 150 levels.

## Tests

```sh
luau-analyze src tests
luau tests/run.luau
```

## License

Licensed under either the [Apache License, Version 2.0](LICENSE-APACHE) or the
[MIT license](LICENSE-MIT), at your option (`MIT OR Apache-2.0`).

Unless you explicitly state otherwise, any contribution intentionally submitted
for inclusion in this project by you, as defined in the Apache-2.0 license, shall
be dual licensed as above, without any additional terms or conditions.
