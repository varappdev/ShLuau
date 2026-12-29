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

- `edition`: the [edition of POSIX](#editions) to follow, such as `"1992"`. The
  default is `"2024"`.
- `aliases`: a table of alias names and values to substitute. A reader sees
  changes made to it between commands.
- `ioLocations`: recognize `{name}>file`, which is optional in the 2024 edition and
  an extension in the others. The default is `false`.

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

## Editions

There is a mode for every edition of POSIX that specifies the shell. The first was
POSIX.2 in 1992. The editions of 1988, 1990 and 1996 only specify the C interface,
so asking for one of them raises an error.

| `edition` | Standard | Syntax |
| --- | --- | --- |
| `"1992"` | IEEE Std 1003.2-1992, also ISO/IEC 9945-2:1993 | |
| `"2001"` | IEEE Std 1003.1-2001 (Issue 6) | `for x in; do` with no words; no `;;` needed after the last `case` item |
| `"2002"` | 1003.1-2001 with Corrigendum 1 | as 2001 |
| `"2004"` | 1003.1-2001 with Corrigendum 2 | as 2001 |
| `"2008"` | IEEE Std 1003.1-2008 (Issue 7) | as 2001 |
| `"2013"` | 1003.1-2008 with Corrigendum 1 | as 2001 |
| `"2016"` | 1003.1-2008 with Corrigendum 2 | `for x; do` |
| `"2017"` | IEEE Std 1003.1-2017, also called the 2018 edition | as 2016 |
| `"2024"` | IEEE Std 1003.1-2024 (Issue 8) | `$'...'`, `;&`, `(esac)` as a pattern, and operands of `export` and `readonly` read as assignments; `\{` no longer stands for `{` in `"${x-\{}"` |

Each edition also has the syntax of the ones before it. The parser rejects what the
grammar of an edition doesn't have, even where shells of the time accepted it. For
example, the text of 1992 calls the last `;;` optional, but its grammar requires it,
and the standard says that the grammar takes precedence. The IEEE confirmed this
reading in interpretation 46 of IEEE Std 1003.2-1992/INT (December 1994).

There are three exceptions:

- Before 2013, the grammar allows no commands after `elif ...; then`, which is a
  misprint. `elif` works in every mode.
- Before 2024, quotes inside `"${...}"` must come in pairs. The parser doesn't check
  this.
- Before 2024, `$'a'` is unspecified. It is parsed as a `$` followed by a quoted `a`.

The modes were compared with the published text of the 2004, 2008, 2013, 2016, 2018
and 2024 editions. The editions of 2001 and 2002 are only online as part of the one of
2004, which names no change to the syntax since 2001. The standard of 1992 is not
online, so its mode follows two other documents: the
[Single UNIX Specification of 1997](https://pubs.opengroup.org/onlinepubs/7908799/xcu/chap2.html),
which contains its grammar, and a
[draft of its amendment](https://www.open-std.org/jtc1/sc22/open/n2972.pdf), which
quotes what it changes.

## Conformance

By default, the parser follows the Shell Command Language chapter of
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
- In `{ (a) >f }`, the `}` closes the group, by rule 1 of the POSIX grammar. `dash`
  and `bash` need a `;` before it.

## Verification

[`lean`](lean) has a model of the parser in Lean 4, with proofs that for any input
it finishes, that it accepts only programs of the grammar of the chosen edition,
and that it rejects none of them except for nesting too deeply. The proofs are
about the model, not the Luau code. A test compares the two on random scripts. Alias
substitution and the contents of the syntax tree are not verified.

## Tests

```sh
luau-analyze src tests
luau tests/run.luau
(cd lean && lake build) && tests/model.sh # needs Lean 4
```

## License

Licensed under either the [Apache License, Version 2.0](LICENSE-APACHE) or the
[MIT license](LICENSE-MIT), at your option (`MIT OR Apache-2.0`).

Unless you explicitly state otherwise, any contribution intentionally submitted
for inclusion in this project by you, as defined in the Apache-2.0 license, shall
be dual licensed as above, without any additional terms or conditions.
