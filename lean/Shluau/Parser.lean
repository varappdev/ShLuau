import Shluau.Basic
/-!
# A model of `src/parser.luau`

Each function has the name and control flow of the Luau function it models. It
returns the state after what it parsed instead of a syntax tree, and leaves out
alias substitution. `p.token` is a cache of the next token, so peeking here just
reads it again.

`d` is the number of nesting levels left, and `C` models the call to
`parseCompound` once its first token is known to start one. A loop takes a
bound `n` on its iterations and faults if it exceeds it; the proofs show that it
never does.
-/

namespace Shluau

variable {σ : Type} (L : Lexer σ)

namespace Parser

def peek (d : Nat) (s : σ) : Res Tok := do
  let (t, _) ← L.next d s
  return t

/-- Reads a token that must satisfy `p`. -/
def expect (p : Tok → Bool) (d : Nat) (s : σ) : Res σ := do
  let (t, s') ← L.next d s
  if p t then return s' else .syntaxError

/-- `skipNewlines`; also `skipToCommand`, which only differs for aliases.
Returns whether it skipped any. -/
def skipNewlines (d : Nat) : Nat → σ → Res (Bool × σ)
  | 0, _ => .fault
  | n + 1, s => do
    let (t, s') ← L.next d s
    if t = .newline then
      let (_, r) ← skipNewlines d n s'
      return (true, r)
    else return (false, s)

def skipNL (d : Nat) (s : σ) : Res (Bool × σ) := skipNewlines L d (L.size s + 1) s

/-- `parseRedirect`, with the cursor on a token that starts one. -/
def parseRedirect (d : Nat) (s : σ) : Res σ := do
  let (first, s1) ← L.next d s
  let (o, s2) ← (if first = .io then L.next d s1 else pure (first, s1) : Res (Tok × σ))
  let (w, s3) ← L.next d s2
  if w.isWord then
    return if o = .op .dless ∨ o = .op .dlessDash then L.note o w s3 else s3
  else .syntaxError

def parseRedirects (d : Nat) : Nat → σ → Res σ
  | 0, _ => .fault
  | n + 1, s => do
    let t ← peek L d s
    if t.startsRedirect then
      let s' ← parseRedirect L d s
      parseRedirects d n s'
    else return s

/-- The rest of the loop in `parseSimple`, once a function definition is ruled
out: assignments, words and redirections are all consumed. -/
def parseSimple (d : Nat) : Nat → σ → Res σ
  | 0, _ => .fault
  | n + 1, s => do
    let (t, s') ← L.next d s
    if t.startsRedirect then
      let s'' ← parseRedirect L d s
      parseSimple d n s''
    else if t.isWord then parseSimple d n s'
    else return s

variable (C : σ → Res σ)

/-- `parseFunction`, with the cursor on the `(` after the name. -/
def parseFunction (d : Nat) (name : Tok) (s : σ) : Res σ := do
  if ¬ name.isNameTok then .syntaxError else
  let s ← expect L (· = .op .lparen) d s
  let s ← expect L (· = .op .rparen) d s
  let (_, s) ← skipNL L d s
  let t ← peek L d s
  if t.opensCompound then C s else .syntaxError

def parseCommand (d : Nat) (s : σ) : Res σ := do
  let (t, s') ← L.next d s
  if t.opensCompound then C s
  else if ¬ t.startsRedirect ∧ (¬ t.isWord ∨ t.isReserved) then .syntaxError
  else if t.isWord ∧ ¬ t.isAssign then
    let u ← peek L d s'
    if u = .op .lparen then parseFunction L C d t s'
    else parseSimple L d (L.size s' + 1) s'
  else parseSimple L d (L.size s + 1) s

def pipeLoop (d : Nat) : Nat → σ → Res σ
  | 0, _ => .fault
  | n + 1, s => do
    let (t, s') ← L.next d s
    if t = .op .pipe then
      let (_, s') ← skipNL L d s'
      let s' ← parseCommand L C d s'
      pipeLoop d n s'
    else return s

def parsePipeline (d : Nat) (s : σ) : Res σ := do
  let (t, s') ← L.next d s
  let s ← parseCommand L C d (if t = .lit "!" then s' else s)
  pipeLoop L C d (L.size s + 1) s

def andOrLoop (d : Nat) : Nat → σ → Res σ
  | 0, _ => .fault
  | n + 1, s => do
    let (t, s') ← L.next d s
    if t = .op .andIf ∨ t = .op .orIf then
      let (_, s') ← skipNL L d s'
      let s' ← parsePipeline L C d s'
      andOrLoop d n s'
    else return s

def parseAndOr (d : Nat) (s : σ) : Res σ := do
  let s ← parsePipeline L C d s
  andOrLoop L C d (L.size s + 1) s

/-- `parseSeparator`: consumes a `;` or `&`, if there is one. -/
def parseSeparator (d : Nat) (s : σ) : Res (Bool × σ) := do
  let (t, s') ← L.next d s
  return if t = .op .amp ∨ t = .op .semi then (true, s') else (false, s)

/-- The loop of `parseList`. -/
def listLoop (d : Nat) : Nat → σ → Res σ
  | 0, _ => .fault
  | n + 1, s => do
    let s ← parseAndOr L C d s
    let (separated, s) ← parseSeparator L d s
    let t ← peek L d s
    if separated ∨ t = .newline then
      let (_, s) ← skipNL L d s
      let t ← peek L d s
      if t.endsList then return s else listLoop d n s
    else return s

def parseList (d : Nat) (s : σ) : Res σ := do
  let (_, s) ← skipNL L d s
  listLoop L C d (L.size s + 1) s

/-! ## Compound commands, with the cursor after the first token -/

def parseSubshell (d : Nat) (s : σ) : Res σ := do
  let s ← parseList L C d s
  expect L (· = .op .rparen) d s

def parseBraceGroup (d : Nat) (s : σ) : Res σ := do
  let s ← parseList L C d s
  expect L (· = .lit "}") d s

/-- The loop of `parseIf` over `if` and `elif` branches, and what follows it. -/
def parseIf (d : Nat) : Nat → σ → Res σ
  | 0, _ => .fault
  | n + 1, s => do
    let s ← parseList L C d s
    let s ← expect L (· = .lit "then") d s
    let s ← parseList L C d s
    let (t, s') ← L.next d s
    if t = .lit "elif" then parseIf d n s'
    else if t = .lit "else" then
      let s ← parseList L C d s'
      expect L (· = .lit "fi") d s
    else if t = .lit "fi" then return s'
    else .syntaxError

def parseDoGroup (d : Nat) (s : σ) : Res σ := do
  let s ← expect L (· = .lit "do") d s
  let s ← parseList L C d s
  expect L (· = .lit "done") d s

def parseLoop (d : Nat) (s : σ) : Res σ := do
  let s ← parseList L C d s
  parseDoGroup L C d s

/-- The words after `in`. -/
def wordsLoop (d : Nat) : Nat → σ → Res σ
  | 0, _ => .fault
  | n + 1, s => do
    let (t, s') ← L.next d s
    if t.isWord then wordsLoop d n s' else return s

def parseFor (d : Nat) (s : σ) : Res σ := do
  let s ← expect L (·.isNameTok) d s
  let (t, s1) ← L.next d s
  if L.rules.forSemicolon ∧ t = .op .semi then
    let (_, s) ← skipNL L d s1
    parseDoGroup L C d s
  else
    let (_, s) ← skipNL L d s
    let (t, s1) ← L.next d s
    if t = .lit "in" then
      let w ← peek L d s1
      if ¬ w.isWord ∧ ¬ L.rules.forEmptyList then .syntaxError else
      let s ← wordsLoop L d (L.size s1 + 1) s1
      let (t, s1) ← L.next d s
      let s := if t = .op .semi then s1 else s
      let (skipped, s) ← skipNL L d s
      if ¬ skipped ∧ t ≠ .op .semi then .syntaxError else
      parseDoGroup L C d s
    else parseDoGroup L C d s

def patternLoop (d : Nat) : Nat → σ → Res σ
  | 0, _ => .fault
  | n + 1, s => do
    let (t, s') ← L.next d s
    if t = .op .pipe then
      let s' ← expect L (·.isWord) d s'
      patternLoop d n s'
    else return s

/-- `parseCaseItem`, and the newlines that `parseCase` skips after it. -/
def parseCaseItem (d : Nat) (s : σ) : Res σ := do
  let (first, s1) ← L.next d s
  let s ← (if first = .op .lparen then
      expect L (fun t => t.isWord && (t != .lit "esac" || L.rules.parenthesizedEsac)) d s1
    else expect L (·.isWord) d s : Res σ)
  let s ← patternLoop L d (L.size s + 1) s
  let s ← expect L (· = .op .rparen) d s
  let (_, s) ← skipNL L d s
  let t ← peek L d s
  let s ← (if t.endsList then pure s else parseList L C d s : Res σ)
  let (t, s') ← L.next d s
  if t = .op .semiAnd ∨ t = .op .dsemi then
    let (_, s) ← skipNL L d s'
    return s
  else if L.rules.optionalLastTerminator ∧ t = .lit "esac" then
    let (_, s) ← skipNL L d s
    return s
  else .syntaxError

/-- The loop of `parseCase`. -/
def caseLoop (d : Nat) : Nat → σ → Res σ
  | 0, _ => .fault
  | n + 1, s => do
    let (t, s') ← L.next d s
    if t = .lit "esac" then return s'
    else if t = .eof then .syntaxError
    else
      let s ← parseCaseItem L C d s
      caseLoop d n s

def parseCase (d : Nat) (s : σ) : Res σ := do
  let s ← expect L (·.isWord) d s
  let (_, s) ← skipNL L d s
  let s ← expect L (· = .lit "in") d s
  let (_, s) ← skipNL L d s
  caseLoop L C d (L.size s + 1) s

/-- The table `COMPOUND`. -/
def compoundBody (d : Nat) (t : Tok) (s : σ) : Res σ :=
  if t = .op .lparen then parseSubshell L C d s
  else if t = .lit "{" then parseBraceGroup L C d s
  else if t = .lit "if" then parseIf L C d (L.size s + 1) s
  else if t = .lit "while" ∨ t = .lit "until" then parseLoop L C d s
  else if t = .lit "for" then parseFor L C d s
  else if t = .lit "case" then parseCase L C d s
  else .syntaxError

/-- `parseCompound`, once the next token is known to start one. `Source.enter`
uses up one nesting level. -/
def parseCompound : Nat → σ → Res σ
  | 0, _ => .tooDeep
  | d + 1, s => do
    let (t, s) ← L.next (d + 1) s
    let s ← compoundBody L (parseCompound d) d t s
    parseRedirects L d (L.size s + 1) s

/-! ## Programs -/

/-- `atEnd` in `nextCommand`: `closing` is whether this is a substitution. -/
def atEnd (closing : Bool) (t : Tok) : Bool := t = .eof || (closing && t = .op .rparen)

/-- The loop of `nextCommand`, and the checks after it. -/
def lineLoop (closing : Bool) (d : Nat) : Nat → σ → Res σ
  | 0, _ => .fault
  | n + 1, s => do
    let s ← parseAndOr L C d s
    let (separated, s) ← parseSeparator L d s
    let t ← peek L d s
    if ¬ separated ∨ t = .newline ∨ atEnd closing t then
      if t ≠ .newline ∧ ¬ atEnd closing t then .syntaxError
      else if t ≠ .newline ∧ ¬ L.clear s then .syntaxError
      else return s
    else lineLoop closing d n s

/-- `parseProgram`, which calls `nextCommand` until there is none. -/
def programLoop (closing : Bool) (d : Nat) : Nat → σ → Res σ
  | 0, _ => .fault
  | n + 1, s => do
    let (_, s) ← skipNL L d s
    let (t, s') ← L.next d s
    if atEnd closing t then
      if closing ∧ t = .eof then .syntaxError else return s'
    else
      let s ← lineLoop L C closing d (L.size s + 1) s
      programLoop closing d n s

def parseProgram (closing : Bool) (d : Nat) (s : σ) : Res σ :=
  programLoop L (parseCompound L d) closing d (L.size s + 1) s

end Parser
end Shluau
