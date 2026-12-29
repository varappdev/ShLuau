import Shluau.Parser
/-!
# A model of `src/lexer.luau`

The state is the text after the cursor, and the here-documents waiting for
their bodies. Spans, the values of words and alias substitution are left out;
the only part of a word that matters here is what kind of token it makes.

`Sub` holds the calls that go one nesting level down. Functions that Lean
accepts without a bound `n` are shown to terminate by their definition.
-/

namespace Shluau

abbrev Text := List UInt8

structure Pending where
  delimiter : Text
  quoted : Bool
  stripTabs : Bool
  deriving Repr, DecidableEq

structure St where
  text : Text
  pending : List Pending
  deriving Repr, DecidableEq

/-- What `shluau.parse` is asked for. -/
structure Options where
  edition : Edition := .y2024
  ioLocations : Bool := false

namespace Bytes

inductive Mode where
  | word | double | document | brace | doubleBrace | arithmetic
  deriving DecidableEq, Repr

def Mode.unquoted : Mode → Bool
  | .word | .brace => true
  | _ => false

def ch (c : Char) : UInt8 := c.toNat.toUInt8

def isDelimiter (c : UInt8) : Bool := " \t\n|&;<>()".toList.any fun d => ch d == c
def isSpecialParameter (c : UInt8) : Bool := "@*#?-$!".toList.any fun d => ch d == c
def alpha (c : UInt8) : Bool := isAlpha (Char.ofNat c.toNat)
def digit (c : UInt8) : Bool := isDigit (Char.ofNat c.toNat)

/-- `ESCAPABLE`: what a backslash quotes, where that is limited. -/
def escapable : Mode → Option (List Char)
  | .double => some ['$', '`', '"', '\\']
  | .document | .arithmetic => some ['$', '`', '\\']
  | .doubleBrace => some ['$', '`', '"', '\\', '}']
  | .word | .brace => none

/-- `Source.peek`: removes line continuations at the cursor. -/
def skipContinuations : Text → Text
  | 92 :: 10 :: r => skipContinuations r
  | t => t

theorem skipContinuations_le (t : Text) : (skipContinuations t).length ≤ t.length := by
  induction t using skipContinuations.induct with
  | case1 r ih => simp only [skipContinuations, List.length_cons]; omega
  | case2 t h => rw [skipContinuations]; exact Nat.le_refl _; exact h

/-! ## Quoting -/

/-- The text after the next `'`. -/
def afterQuote : Text → Option Text
  | [] => none
  | c :: r => if c = ch '\'' then some r else afterQuote r

def octalWidth (t : Text) : Nat :=
  (t.take 3).takeWhile (fun c => ch '0' ≤ c ∧ c ≤ ch '7') |>.length

def hexDigit (c : UInt8) : Bool :=
  digit c || (ch 'a' ≤ c && c ≤ ch 'f') || (ch 'A' ≤ c && c ≤ ch 'F')

def hexWidth (t : Text) : Nat := (t.take 2).takeWhile hexDigit |>.length

/-- `decodeEscape`, on the text after the backslash: how many bytes the escape
sequence takes there. At the end of the text, Luau moves past the end, which
ends the search for the quote in the same way. -/
def escapeWidth (t : Text) : Nat :=
  match t with
  | [] => 1
  | c :: r =>
    if "\"'\\abefnrtv".toList.any (fun d => ch d == c) then 1
    else if c = ch 'x' then
      if hexWidth r = 0 then 1 else 1 + hexWidth r
    else if c = ch 'c' then
      match r with
      | [] => 1
      | x :: r' => if x = ch '\'' then 1 else if x = 92 ∧ r'.head? = some 92 then 3 else 2
    else if octalWidth t = 0 then 1 else octalWidth t

theorem escapeWidth_pos (t : Text) : 0 < escapeWidth t := by
  unfold escapeWidth; (repeat' split) <;> omega

/-- `decodeDollarSingle`: the text after the closing quote of `$'...'`. -/
def afterDollarSingle (t : Text) : Option Text :=
  match t with
  | [] => none
  | c :: r =>
    if c = ch '\'' then some r
    else if c = 92 then afterDollarSingle (r.drop (escapeWidth r))
    else afterDollarSingle r
termination_by t.length
decreasing_by all_goals (simp_wf; try simp only [List.length_drop]); all_goals omega

/-- The number a run of digits stands for. -/
def digitsValue (base : Nat) (t : Text) : Nat :=
  t.foldl (fun n c =>
    n * base + (if digit c then c.toNat - 48 else if c.toNat ≥ 97 then c.toNat - 87 else c.toNat - 55)) 0

def escapeValue (t : Text) : Text :=
  match t with
  | [] => [92]
  | c :: r =>
    match "\"'\\abefnrtv".toList.zip [34, 39, 92, 7, 8, 27, 12, 10, 13, 9, 11]
        |>.find? (fun p => ch p.1 == c) with
    | some p => [p.2]
    | none =>
      if c = ch 'x' then
        if hexWidth r = 0 then [92, c] else [(digitsValue 16 (r.take (hexWidth r))).toUInt8]
      else if c = ch 'c' then
        match r with
        | [] => [92, c]
        | x :: _ => if x = ch '\'' then [92, c] else if x = 63 then [127] else [x &&& 31]
      else if octalWidth t = 0 then [92, c]
      else [(digitsValue 8 (t.take (octalWidth t))).toUInt8]

/-- `decodeDollarSingle`: the value and the text after the closing quote. -/
def decodeDollarSingle (t : Text) : Text × Text :=
  match t with
  | [] => ([], [])
  | c :: r =>
    if c = ch '\'' then ([], r)
    else if c = 92 then
      let p := decodeDollarSingle (r.drop (escapeWidth r))
      (escapeValue r ++ p.1, p.2)
    else
      let p := decodeDollarSingle r
      (c :: p.1, p.2)
termination_by t.length
decreasing_by all_goals (simp_wf; try simp only [List.length_drop]); all_goals omega

theorem decodeDollarSingle_le (t : Text) : (decodeDollarSingle t).2.length ≤ t.length := by
  induction t using decodeDollarSingle.induct with
  | case1 => simp [decodeDollarSingle]
  | case2 r => rw [decodeDollarSingle]; simp
  | case3 r h ih =>
    rw [decodeDollarSingle, ite_eq_right (by decide), ite_eq_left rfl]
    simp only [List.length_drop, List.length_cons] at *; omega
  | case4 c r h h' ih =>
    rw [decodeDollarSingle, ite_eq_right h, ite_eq_right h']
    simp only [List.length_cons] at *; omega

/-- `removeQuotes`: the delimiter and whether it was quoted. -/
def removeQuotes (R : Rules) (inDouble : Bool) (t : Text) : Text × Bool :=
  match t with
  | [] => ([], false)
  | c :: r =>
    if c = 92 ∧ r.head? = some 10 then removeQuotes R inDouble (r.drop 1)
    else if c = 92 ∧ (¬ inDouble ∨ r.head?.all fun f => "$`\"\\".toList.any fun d => ch d == f) then
      (r.take 1 ++ (removeQuotes R inDouble (r.drop 1)).1, true)
    else if c = ch '"' then ((removeQuotes R (!inDouble) r).1, true)
    else if c = ch '\'' ∧ ¬ inDouble then
      (r.takeWhile (· ≠ ch '\'') ++
        (removeQuotes R inDouble (r.drop ((r.takeWhile (· ≠ ch '\'')).length + 1))).1, true)
    else if c = ch '$' ∧ r.head? = some (ch '\'') ∧ ¬ inDouble ∧ R.dollarSingleQuotes then
      have := decodeDollarSingle_le (r.drop 1)
      ((decodeDollarSingle (r.drop 1)).1 ++
        (removeQuotes R inDouble (decodeDollarSingle (r.drop 1)).2).1, true)
    else
      let p := removeQuotes R inDouble r
      (c :: p.1, p.2)
termination_by t.length
decreasing_by
  all_goals simp_wf
  all_goals try simp only [List.drop_one, List.length_tail] at *
  all_goals omega

/-! ## Expansions -/

/-- The rest of a run of name characters, across line continuations. -/
def nameRun (p : UInt8 → Bool) (t : Text) : Text :=
  match _h : skipContinuations t with
  | [] => []
  | c :: r => if p c then nameRun p r else c :: r
termination_by t.length
decreasing_by
  have := skipContinuations_le t
  simp only [_h, List.length_cons] at this; omega

theorem nameRun_le (p : UInt8 → Bool) (t : Text) : (nameRun p t).length ≤ t.length := by
  induction t using nameRun.induct p with
  | case1 t h => rw [nameRun]; split <;> simp_all
  | case2 t c r h hp ih =>
    have := skipContinuations_le t
    rw [nameRun]; split
    · simp
    · next c' r' h' =>
      rw [h] at h'; cases h'
      rw [ite_eq_left hp]; simp only [h, List.length_cons] at this; omega
  | case3 t c r h hp =>
    have := skipContinuations_le t
    rw [nameRun]; split
    · simp
    · next c' r' h' =>
      rw [h] at h'; cases h'
      rw [ite_eq_right hp]; rw [h] at this; exact this

/-- `readParameterName`: the text after a name, if there is one. -/
def afterParameterName (braced : Bool) (t : Text) : Option Text :=
  match skipContinuations t with
  | [] => none
  | c :: r =>
    if isSpecialParameter c then some r
    else if digit c then some (if braced then nameRun digit r else r)
    else if alpha c then some (nameRun (fun c => alpha c || digit c) r)
    else none

/-- `readParameterOperator`: whether it starts a pattern, and the text after. -/
def afterParameterOperator (t : Text) : Option (Bool × Text) :=
  match skipContinuations t with
  | [] => none
  | c :: r =>
    let simple (c : UInt8) : Bool := "-=?+".toList.any fun d => ch d == c
    if c = ch ':' then
      match skipContinuations r with
      | [] => none
      | c' :: r' => if simple c' then some (false, r') else none
    else if simple c then some (false, r)
    else if c = ch '%' ∨ c = ch '#' then
      match skipContinuations r with
      | [] => some (true, [])
      | c' :: r' => if c' = c then some (true, r') else some (true, c' :: r')
    else none

/-- `closes` in `readBraced`. -/
def afterCloseBrace (t : Text) : Option Text :=
  match skipContinuations t with
  | c :: r => if c = ch '}' then some r else none
  | [] => none

/-- The content of a backquoted substitution, with one level of backslashes
removed, and the text after it. -/
def unbackquote (inDouble : Bool) : Text → Option (Text × Text)
  | [] => none
  | [c] => if c = ch '`' then some ([], []) else none
  | c :: f :: r =>
    if c = ch '`' then some ([], f :: r)
    else if c = 92 then
      (unbackquote inDouble r).map fun p =>
        (if f = ch '$' ∨ f = ch '`' ∨ f = 92 ∨ (inDouble ∧ f = ch '"') then f :: p.1
          else c :: f :: p.1, p.2)
    else (unbackquote inDouble (f :: r)).map fun p => (c :: p.1, p.2)

/-! ## Words -/

/-- What is known about the parts read so far. -/
structure Parts where
  /-- The text, while all of it is unquoted. -/
  lit : Option Text
  /-- `assignmentName` is set. -/
  assign : Bool
  rest : Text
  deriving Repr

/-- The calls that go one nesting level down. -/
structure Sub where
  /-- `parseProgram`, up to a `)` if the argument is true. -/
  program : Bool → Text → Res Text
  parts : Mode → Text → Res Parts

variable (R : Rules) (sub : Option Sub)

/-- `readArithmetic`, after the second parenthesis. `none` means that the
parentheses don't pair up. -/
def readArithmetic (sb : Sub) (t : Text) : Res (Option Text) := do
  let p ← sb.parts .arithmetic t
  match skipContinuations p.rest with
  | [] => .syntaxError
  | _ :: r =>
    match skipContinuations r with
    | c :: r' => return if c = ch ')' then some r' else none
    | [] => return none

/-- `readParenthesized`, after the first parenthesis. The `pcall` is the match on
the result of `readArithmetic`. -/
def readParenthesized (sb : Sub) (t : Text) : Res Text :=
  match skipContinuations t with
  | c :: r =>
    if c = ch '(' then
      match readArithmetic sb r with
      | .ok (some r') => .ok r'
      | .ok none | .syntaxError => sb.program true (c :: r)
      | .tooDeep => .tooDeep
      | .fault => .fault
    else sb.program true (c :: r)
  | [] => sb.program true []

/-- `readBraced`, after the brace. -/
def readBraced (sb : Sub) (quoted : Bool) (t : Text) : Res Text := do
  let length := match skipContinuations t with
    | c :: r => if c = ch '#' then (afterParameterName true r).bind afterCloseBrace else none
    | [] => none
  match length with
  | some r => return r
  | none =>
  match afterParameterName true t with
  | none => .syntaxError
  | some r =>
  match afterCloseBrace r with
  | some r => return r
  | none =>
  match afterParameterOperator r with
  | none => .syntaxError
  | some (isPattern, r) =>
    let p ← sb.parts (if quoted ∧ ¬ isPattern then .doubleBrace else .brace) r
    match afterCloseBrace p.rest with
    | some r => return r
    | none => .syntaxError

/-- `readDollar`, after the `$`. `none` means that it doesn't start anything. -/
def readDollar (quoted : Bool) (t : Text) : Res (Option Text) :=
  match skipContinuations t with
  | [] => .ok none
  | c :: r =>
    if c = ch '(' ∨ c = ch '{' then
      match sub with
      | none => .tooDeep
      | some sb => do
        let r ← (if c = ch '(' then readParenthesized sb r else readBraced sb quoted r : Res Text)
        return some r
    else if c = ch '\'' ∧ ¬ quoted ∧ R.dollarSingleQuotes then
      match afterDollarSingle r with
      | none => .syntaxError
      | some r => .ok (some r)
    else .ok (afterParameterName false (c :: r))

/-- `readBackquoted`, after the backquote. -/
def readBackquoted (mode : Mode) (t : Text) : Res Text :=
  match unbackquote (mode = .double ∨ mode = .doubleBrace) t with
  | none => .syntaxError
  | some (content, r) =>
    match sub with
    | none => .tooDeep
    | some sb => do
      let _ ← sb.program false content
      return r

/-- The length of the character that a backslash quotes. -/
def characterWidth : Text → Nat
  | [] => 0
  | c :: r =>
    if 0xC2 ≤ c ∧ c ≤ 0xF4 then 1 + (r.takeWhile fun c => 0x80 ≤ c ∧ c ≤ 0xBF).length else 1

/-- Whether an unescaped `c` ends the text that `mode` describes. -/
def ends (mode : Mode) (parentheses : Nat) (c : UInt8) : Bool :=
  match mode with
  | .word => isDelimiter c
  | .double => c = ch '"'
  | .brace | .doubleBrace => c = ch '}'
  | .arithmetic => c = ch ')' && parentheses = 0
  | .document => false

/-- The text of a word as a string, one character for each byte. -/
def str (t : Text) : String := String.ofList (t.map fun c => Char.ofNat c.toNat)

/-- The loop of `readParts`. `double` is `readDoubleQuoted`, after the quote. -/
def readParts (double : Text → Res Text) (mode : Mode) :
    Nat → (parentheses : Nat) → (lit : Option Text) → (assign : Bool) → Text → Res Parts
  | 0, _, _, _, _ => .fault
  | n + 1, parens, lit, assign, t => do
    let done := .ok { lit, assign, rest := skipContinuations t }
    match skipContinuations t with
    | [] => done
    | c :: r =>
    -- Continue after another part, or after adding `text` to the literal.
    let add (r : Text) := readParts double mode n parens none assign r
    let addText (text r : Text) := readParts double mode n parens (lit.map (· ++ text)) assign r
    if ends mode parens c then done
    else if c = 92 then
      match r, escapable mode with
      | [], _ => addText [c] []
      | f :: r', some set =>
        if set.any (fun d => ch d == f) then addText [f] r' else addText [c] (f :: r')
      | f :: r', none => add ((f :: r').drop (characterWidth (f :: r')))
    else if c = ch '"' ∧ mode ≠ .document ∧ mode ≠ .arithmetic then
      let r ← double r
      add r
    else if c = ch '\'' ∧ mode.unquoted then
      match afterQuote r with
      | none => .syntaxError
      | some r => add r
    else if c = ch '`' then
      let r ← readBackquoted sub mode r
      add r
    else if c = ch '$' then
      match ← readDollar R sub (¬ mode.unquoted) r with
      | some r => add r
      | none => addText [c] r
    else
      let isName := match lit with
        | some l => nameChars (str l).toList
        | none => false
      let assign := assign || (c = ch '=' && mode = .word && isName)
      let parens := if c = ch '(' then parens + 1 else if c = ch ')' then parens - 1 else parens
      readParts double mode n parens (lit.map (· ++ [c])) assign r

/-- `readDoubleQuoted`, after the quote. Another quote ends it, so the call for
a nested one is never made. -/
def readDoubleQuoted (t : Text) : Res Text := do
  let p ← readParts R sub (fun _ => .fault) .double (t.length + 1) 0 (some []) false t
  match skipContinuations p.rest with
  | [] => .syntaxError
  | _ :: r => return r

def parts (mode : Mode) (t : Text) : Res Parts :=
  readParts R sub (readDoubleQuoted R sub) mode (t.length + 1) 0 (some []) false t

/-! ## Here-documents -/

/-- A line without its newline, and the text after it. -/
def splitLine : Text → Text × Option Text
  | [] => ([], none)
  | c :: r => if c = 10 then ([], some r) else ((c :: (splitLine r).1), (splitLine r).2)

theorem splitLine_lt (t : Text) : ∀ r, (splitLine t).2 = some r → r.length < t.length := by
  induction t with
  | nil => simp [splitLine]
  | cons c r ih =>
    intro r' h
    unfold splitLine at h
    split at h
    · cases h; simp
    · have := ih r' h; simp only [List.length_cons]; omega

/-- A line, which continues past escaped newlines unless `quoted`. -/
def logicalLine (quoted : Bool) (t : Text) : Text × Option Text :=
  match h : splitLine t with
  | (line, none) => (line, none)
  | (line, some r) =>
    if quoted ∨ (line.reverse.takeWhile (· = 92)).length % 2 = 0 then (line, some r)
    else
      have := splitLine_lt t r (by rw [h])
      let p := logicalLine quoted r
      (line.dropLast ++ p.1, p.2)
termination_by t.length

theorem logicalLine_lt (quoted : Bool) (t : Text) :
    ∀ r, (logicalLine quoted t).2 = some r → r.length < t.length := by
  induction t using logicalLine.induct quoted with
  | case1 t line h => rw [logicalLine]; split <;> simp_all
  | case2 t line r h hq =>
    intro r'
    have := splitLine_lt t r (by rw [h])
    rw [logicalLine]; split
    · simp
    · next l2 r2 h2 =>
      rw [h] at h2; cases h2
      rw [ite_eq_left hq]; intro h; cases h; exact this
  | case3 t line r h hq hlt ih =>
    intro r'
    rw [logicalLine]; split
    · simp
    · next l2 r2 h2 =>
      rw [h] at h2; cases h2
      rw [ite_eq_right hq]; intro h; have := ih r' h; omega

/-- A line of a here-document as compared to the delimiter. -/
def bodyLine (doc : Pending) (t : Text) : Text × Option Text :=
  let p := logicalLine doc.quoted t
  (if doc.stripTabs then p.1.dropWhile (· = 9) else p.1, p.2)

/-- `readHereDocument`: the body, and the text after the line that ends it. -/
def hereDocument (doc : Pending) (t : Text) : Option (Text × Text) :=
  if t = [] then none
  else if (bodyLine doc t).1 = doc.delimiter then some ([], (bodyLine doc t).2.getD [])
  else
    match h : (bodyLine doc t).2 with
    | none => none
    | some r =>
      have := logicalLine_lt doc.quoted t r h
      (hereDocument doc r).map fun q => ((bodyLine doc t).1 ++ 10 :: q.1, q.2)
termination_by t.length

def readHereDocuments : List Pending → Text → Res Text
  | [], t => .ok t
  | doc :: docs, t =>
    match hereDocument doc t with
    | none => .syntaxError
    | some (body, r) => do
      if ¬ doc.quoted then
        let _ ← parts R sub .document body
      readHereDocuments docs r

/-! ## Tokens -/

/-- Skips blanks and comments before a token. -/
def skipBlanks (t : Text) : Text :=
  match h : skipContinuations t with
  | [] => []
  | c :: r =>
    have : r.length < t.length := by
      have := skipContinuations_le t
      simp only [h, List.length_cons] at this; omega
    if c = 32 ∨ c = 9 then skipBlanks r
    else if c = ch '#' then r.dropWhile (· ≠ 10)
    else c :: r
termination_by t.length

/-- Adds the next character to an operator, if that makes an operator. -/
def extendOp (R : Rules) : Op → UInt8 → Option Op
  | .pipe, c => if c = ch '|' then some .orIf else none
  | .amp, c => if c = ch '&' then some .andIf else none
  | .semi, c => if c = ch ';' then some .dsemi
      else if c = ch '&' ∧ R.caseFallthrough then some .semiAnd else none
  | .less, c => if c = ch '<' then some .dless else if c = ch '&' then some .lessAnd
      else if c = ch '>' then some .lessGreat else none
  | .great, c => if c = ch '>' then some .dgreat else if c = ch '&' then some .greatAnd
      else if c = ch '|' then some .clobber else none
  | .dless, c => if c = ch '-' then some .dlessDash else none
  | _, _ => none

/-- The operator that a character is. -/
def firstOp (c : UInt8) : Option Op :=
  if c = ch '|' then some .pipe else if c = ch '&' then some .amp
  else if c = ch ';' then some .semi else if c = ch '<' then some .less
  else if c = ch '>' then some .great else if c = ch '(' then some .lparen
  else if c = ch ')' then some .rparen else none

def munch (R : Rules) (o : Op) (t : Text) : Op × Text :=
  match h : skipContinuations t with
  | [] => (o, [])
  | c :: r =>
    have : r.length < t.length := by
      have := skipContinuations_le t
      simp only [h, List.length_cons] at this; omega
    match extendOp R o c with
    | some o' => munch R o' r
    | none => (o, c :: r)
termination_by t.length

def wordToken (o : Options) (t : Text) (p : Parts) : Tok :=
  let beforeRedirect := match skipContinuations p.rest with
    | c :: _ => c = ch '<' || c = ch '>'
    | [] => false
  let raw := t.take (t.length - p.rest.length)
  match p.lit with
  | none => .rich p.assign raw
  | some l =>
    if beforeRedirect && (l ≠ [] && l.all digit
        || o.ioLocations && l.head? = some (ch '{') && l.getLast? = some (ch '}') && l.length > 2)
    then .io
    else .lit (str l)

/-- `Lexer.next`. -/
def next (o : Options) (s : St) : Res (Tok × St) :=
  match skipBlanks s.text with
  | [] => if s.pending = [] then .ok (.eof, ⟨[], []⟩) else .syntaxError
  | c :: r =>
    if c = 10 then do
      let r ← readHereDocuments o.edition.rules sub s.pending r
      return (.newline, ⟨r, []⟩)
    else
      match firstOp c with
      | some op =>
        let p := munch o.edition.rules op r
        .ok (.op p.1, ⟨p.2, s.pending⟩)
      | none => do
        let p ← parts o.edition.rules sub .word (c :: r)
        return (wordToken o (c :: r) p, ⟨p.rest, s.pending⟩)

/-- `table.insert(p.lx.pending, document)` in `parseRedirect`. -/
def note (R : Rules) (o w : Tok) (s : St) : St :=
  let q : Text × Bool := match w with
    | .lit l => (l.toList.map ch, false)
    | .rich _ raw => removeQuotes R false raw
    | _ => ([], false)
  ⟨s.text, s.pending ++ [⟨q.1, q.2, o = .op .dlessDash⟩]⟩

def lexerOf (R : Rules) (next : Nat → St → Res (Tok × St)) : Lexer St where
  rules := R
  next
  note := note R
  clear s := s.pending = []
  size s := s.text.length

/-- The lexer and parser with `d` nesting levels, built from those with fewer. -/
structure Level where
  next : Nat → St → Res (Tok × St)
  sub : Option Sub

def Level.down (R : Rules) (l : Level) (d : Nat) : Sub where
  program closing t := do
    let s ← Parser.parseProgram (lexerOf R l.next) closing d ⟨t, []⟩
    return s.text
  parts := parts R l.sub

def level (o : Options) : Nat → Level
  | 0 => ⟨fun _ => next none o, none⟩
  | d + 1 =>
    let l := level o d
    let sub := some (l.down o.edition.rules d)
    ⟨fun k => if k ≤ d then l.next k else next sub o, sub⟩

def lexer (o : Options) : Lexer St := lexerOf o.edition.rules fun d => (level o d).next d

end Bytes

open Bytes in
/-- `shluau.parse`: `ok` if there is a program, or how it failed. -/
def parse (o : Options) (maxDepth : Nat) (text : Text) : Res Unit := do
  let _ ← Parser.parseProgram (lexer o) false maxDepth ⟨text, []⟩
  return ()

end Shluau
