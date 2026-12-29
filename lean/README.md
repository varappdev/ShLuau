# Verification of shluau in Lean 4

`lake build` checks the proofs. `tests/model.sh`, run from the root of the
repository, then compares the model with the Luau parser.

## What is proved

The theorems are in [`Shluau/Theorems.lean`](Shluau/Theorems.lean). They hold for
every sequence of bytes, in every edition of POSIX that the parser has a mode for,
and use only Lean's three standard axioms.

| Theorem | Meaning |
| --- | --- |
| `parse_total` | The parser always finishes, with a program, a syntax error or "nesting is too deep". |
| `parse_sound` | If it accepts a script, the POSIX grammar derives the script. |
| `parse_complete` | If the POSIX grammar derives a script, it accepts it or says "nesting is too deep". |
| `parse_depth_irrelevant` | A higher nesting limit changes no other answer. |
| `substitution_correct` | The same as the first three, for the commands inside `$(...)`. |

## What the proofs rest on

**The model is the Luau parser.** `Parser.lean` and `Bytes.lean` are written by hand
to follow `parser.luau` and `lexer.luau` function by function. Luau has no formal
semantics to prove this against, so it is tested instead: `tests/model.sh` checks
that both give the same answer on random scripts, valid and invalid.

**`Grammar.lean` says what POSIX says.** The standard is written in English, with a
grammar and rules for reading tokens. No proof can show that a formal version of it
is right, so it was compared with section 2.10 of the published
[2024 edition](https://pubs.opengroup.org/onlinepubs/9799919799/utilities/V3_chap02.html),
production by production and rule by rule.

Where the editions differ, a production has a condition on the rules of the edition,
which are in `Edition.rules`. They come from comparing the published grammars of 2004,
2008, 2013, 2016, 2018 and 2024 with each other. For 1992, 2001 and 2002, whose text is
not online, the main README says what was used instead.

One difference is left out on purpose. Before 2013, `else_part` has
`Elif compound_list Then else_part`, with no commands after `Then`. That is a misprint,
and `Grammar.lean` has the corrected production for every edition.

`Grammar.lean` states one thing that is only in the rules. By rule 1, a reserved word
is recognized where a command starts or where no other word can come next. So in
`echo fi` the `fi` is an argument, and in `{ (a) >f }` the `}` closes the group.

**The lexer is the definition of a token.** The standard describes tokens, quoting and
expansions only in prose. The proofs show that the lexer finishes on every input and
that its answers don't depend on the nesting limit, but not that it splits text into
the tokens the prose asks for. That is covered by tests.

## What is not covered

- Alias substitution.
- What only changes the syntax tree between editions: the operands of `export` and
  `readonly`, and `\{` in `"${x-\{}"`.
- The syntax tree: that its nodes, values and spans are right. The theorems are about
  whether a script is accepted.
- Errors raised by Luau itself. The model has no type errors, `nil` indexing, stack
  overflow or lack of memory. `luau-analyze` in strict mode rules out many of the
  first two, but isn't proven to. Random testing found none.
- Time. The parser caches tokens and failed readings of `$((`. The model does not,
  so it gives the same answers but is much slower on deep nesting.

## Files

In `Shluau`, except for the last:

- `Basic.lean`: outcomes, tokens, and what the proofs need from a lexer.
- `Grammar.lean`: the specification.
- `Parser.lean`, `Bytes.lean`: the model.
- `Examples.lean`: what the lexer makes of some words.
- `Sound.lean`, `Complete.lean`, `Agree.lean`, `BytesLawful.lean`: the proofs.
- `Check.lean`: the program that `tests/model.sh` runs.
