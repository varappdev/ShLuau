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
is right, so it was compared with two copies of section 2.10, production by
production and rule by rule:

- [Morbig](https://github.com/colis-anr/morbig), a parser whose grammar is by its own
  account almost a verbatim copy of the 2018 edition. Everything matches except the
  changes made in 2024: `;&`, the `(` before a pattern, and IO_LOCATION.
- The [reference](https://docs.rs/crate/yosh/0.2.2/source/docs/posix-shell-reference.md)
  of the yosh shell, which copies the grammar of the 2024 edition and sums up its
  rules. Everything matches.

Those three changes rest on the second copy alone.

Where the editions differ, a production has a condition on the rules of the edition,
which are in `Edition.rules`. They come from:

- 1992: the grammar in the Single UNIX Specification of 1997, and a draft of the
  amendment P1003.2b, which says what it changes. The standard of 1992 itself is not
  published online.
- 2001 to 2004: the `for` and `case` productions of the 2004 edition. The rationale
  names no change to the grammar in either corrigendum.
- 2008 and 2013: the change of 2016 is defect 581, which was reported against 2008,
  and the rationale lists it under Corrigendum 2. The grammar of these two editions
  was not read.
- 2016 and 2017: the `for` and `case` productions of the 2018 edition.

These were read through a tool that summarizes web pages, not in full.

`Grammar.lean` states one thing that is only in the rules. By rule 1, a reserved word
is recognized where a command starts or where no other word can come next. So in
`echo fi` the `fi` is an argument, and in `{ (a) >f }` the `}` closes the group.

**The lexer is the definition of a token.** The standard describes tokens, quoting and
expansions only in prose. The proofs show that the lexer finishes on every input and
that its answers don't depend on the nesting limit, but not that it splits text into
the tokens the prose asks for. That is covered by tests.

## What is not covered

- Alias substitution.
- The operands of `export` and `readonly`, which only differ in the syntax tree.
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
