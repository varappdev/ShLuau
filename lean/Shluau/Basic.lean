/-!
# Results and tokens

`Res` is the outcome of running a piece of the Luau parser. A syntax error and
the nesting limit are `ParseError`s in Luau. `fault` is everything that must
never happen: a loop that does not finish.
-/

namespace Shluau

inductive Res (α : Type) where
  | ok (a : α)
  | syntaxError
  | tooDeep
  | fault
  deriving Repr, DecidableEq

namespace Res

def bind {α β} (x : Res α) (f : α → Res β) : Res β :=
  match x with
  | ok a => f a
  | syntaxError => syntaxError
  | tooDeep => tooDeep
  | fault => fault

instance : Monad Res where
  pure := ok
  bind := bind

/-- `x.wp E P`: running `x` never faults, a result satisfies `P`, and a syntax
error is only possible if `E` holds. Reaching the nesting limit is allowed. -/
def wp {α} (E : Prop) (P : α → Prop) : Res α → Prop
  | ok a => P a
  | syntaxError => E
  | tooDeep => True
  | fault => False

variable {α β : Type} {E : Prop} {P Q : α → Prop}

@[simp] theorem wp_ok {a : α} : (ok a).wp E P ↔ P a := Iff.rfl
@[simp] theorem wp_pure {a : α} : (pure a : Res α).wp E P ↔ P a := Iff.rfl
@[simp] theorem wp_syntaxError : (syntaxError : Res α).wp E P ↔ E := Iff.rfl
@[simp] theorem wp_tooDeep : (tooDeep : Res α).wp E P ↔ True := Iff.rfl

@[simp] theorem wp_bind {x : Res α} {f : α → Res β} {P : β → Prop} :
    (x >>= f).wp E P ↔ x.wp E (fun a => (f a).wp E P) := by
  cases x <;> exact Iff.rfl

theorem wp_mono {x : Res α} (h : x.wp E P) (hPQ : ∀ a, P a → Q a) : x.wp E Q := by
  cases x <;> first | exact hPQ _ h | exact h

/-- The same outcome, unless one of them reached the nesting limit. -/
def Agree (r r' : Res α) : Prop := r = tooDeep ∨ r' = tooDeep ∨ r = r'

theorem Agree.refl (r : Res α) : r.Agree r := .inr (.inr rfl)

theorem Agree.symm {r r' : Res α} : r.Agree r' → r'.Agree r
  | .inl h => .inr (.inl h)
  | .inr (.inl h) => .inl h
  | .inr (.inr h) => .inr (.inr h.symm)

theorem Agree.bind {x x' : Res α} {f f' : α → Res β} (h : x.Agree x')
    (hf : ∀ a, (f a).Agree (f' a)) : (x >>= f).Agree (x' >>= f') := by
  rcases h with rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · cases x
    · exact hf _
    all_goals exact .refl _

end Res

/-- The operators of POSIX 2.10.2. -/
inductive Op where
  | pipe | amp | semi | less | great | lparen | rparen
  | orIf | andIf | dsemi | semiAnd
  | dless | dlessDash | lessAnd | lessGreat | dgreat | greatAnd | clobber
  deriving Repr, DecidableEq

/-- A token, before the grammar has given a word its role.

`lit` is a word made only of unquoted text, the only kind that can be a reserved
word or a name. Any other word is `rich`, with whether it starts with `name=`. -/
inductive Tok where
  | lit (text : String)
  | rich (assign : Bool) (raw : List UInt8)
  | op (o : Op)
  | newline
  | io               -- IO_NUMBER or IO_LOCATION
  | eof
  deriving Repr, DecidableEq

def isAlpha (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || c == '_'
def isDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

/-- `^[%a_][%w_]*$` -/
def nameChars : List Char → Bool
  | [] => false
  | c :: cs => isAlpha c && cs.all fun c => isAlpha c || isDigit c

def isName (s : String) : Bool := nameChars s.toList

/-- The text starts with `name=`. -/
def startsAssign (s : String) : Bool :=
  s.toList.contains '=' && nameChars (s.toList.takeWhile (· != '='))

def closingWords : List String := ["then", "elif", "else", "fi", "do", "done", "esac", "}"]
def openingWords : List String := ["{", "if", "while", "until", "for", "case"]
/-- The reserved words of POSIX 2.4. -/
def reservedWords : List String := closingWords ++ openingWords ++ ["!", "in"]

namespace Tok

def isWord : Tok → Bool
  | lit _ | rich _ _ => true
  | _ => false

/-- An ASSIGNMENT_WORD, where rule 7 allows one. -/
def isAssign : Tok → Bool
  | lit s => startsAssign s
  | rich a _ => a
  | _ => false

def isReserved : Tok → Bool
  | lit s => reservedWords.contains s
  | _ => false

def isNameTok : Tok → Bool
  | lit s => isName s
  | _ => false

def redirectOps : List Op :=
  [.less, .great, .dless, .dlessDash, .lessAnd, .lessGreat, .dgreat, .greatAnd, .clobber]

def isRedirectOp : Tok → Bool
  | op o => redirectOps.contains o
  | _ => false

/-- `startsRedirect` in parser.luau. -/
def startsRedirect (t : Tok) : Bool := t == io || t.isRedirectOp

/-- `endsList` in parser.luau. -/
def endsList : Tok → Bool
  | eof => true
  | lit s => closingWords.contains s
  | op o => o == .rparen || o == .dsemi || o == .semiAnd
  | _ => false

/-- The keys of `COMPOUND` in parser.luau. -/
def opensCompound : Tok → Bool
  | lit s => openingWords.contains s
  | op o => o == .lparen
  | _ => false

end Tok

/-- `Rules` in editions.luau: what the syntax of an edition of POSIX has. Without
`declarationUtilities` and `escapedOpeningBrace`, which only change the syntax tree. -/
structure Rules where
  /-- `$'...'` -/
  dollarSingleQuotes : Bool
  /-- `;&` -/
  caseFallthrough : Bool
  /-- `(esac)` as a `case` pattern -/
  parenthesizedEsac : Bool
  /-- `for name; do` -/
  forSemicolon : Bool
  /-- `for name in; do` -/
  forEmptyList : Bool
  /-- The last `case` item can end without `;;`. -/
  optionalLastTerminator : Bool
  deriving Repr, DecidableEq

/-- The editions of POSIX that specify the shell. -/
inductive Edition where
  | y1992 | y2001 | y2002 | y2004 | y2008 | y2013 | y2016 | y2017 | y2024
  deriving Repr, DecidableEq

def Edition.rules : Edition → Rules
  | .y1992 => ⟨false, false, false, false, false, false⟩
  | .y2001 | .y2002 | .y2004 | .y2008 | .y2013 => ⟨false, false, false, false, true, true⟩
  | .y2016 | .y2017 => ⟨false, false, false, true, true, true⟩
  | .y2024 => ⟨true, true, true, true, true, true⟩

/-- What the grammar needs from a lexer, over a type `σ` of input states. It also
holds the rules of the edition, for the grammar and the parser.

`next d s` reads a token with `d` levels of nesting left; it depends on `d`
because words contain command substitutions. `note` records that a here-document
was requested, and `clear` says that none is waiting for its body. -/
structure Lexer (σ : Type) where
  rules : Rules
  next : Nat → σ → Res (Tok × σ)
  note : Tok → Tok → σ → σ
  clear : σ → Bool
  size : σ → Nat

/-- What a lexer must satisfy for the theorems about the parser to hold. -/
structure Lexer.Lawful {σ} (L : Lexer σ) : Prop where
  /-- Lexing finishes and moves forward. -/
  noFault : ∀ d s, L.next d s ≠ .fault
  size_le : ∀ {d s t s'}, L.next d s = .ok (t, s') → L.size s' ≤ L.size s
  size_lt : ∀ {d s t s'}, L.next d s = .ok (t, s') → t ≠ .eof → L.size s' < L.size s
  size_note : ∀ o w s, L.size (L.note o w s) ≤ L.size s
  /-- The nesting budget can only turn a result into `tooDeep`. -/
  agrees : ∀ d d' s, (L.next d s).Agree (L.next d' s)
  /-- An IO_NUMBER or IO_LOCATION is only read before a redirection operator. -/
  io_next : ∀ {d s s'}, L.next d s = .ok (.io, s') → ∀ {d' t s''},
    L.next d' s' = .ok (t, s'') → t.isRedirectOp
  /-- Reading a newline reads the bodies of all here-documents. -/
  clear_newline : ∀ {d s s'}, L.next d s = .ok (.newline, s') → L.clear s'

theorem Lexer.Lawful.agree {σ} {L : Lexer σ} (hL : L.Lawful) {d s r} (d' : Nat)
    (h : L.next d s = .ok r) : L.next d' s = .ok r ∨ L.next d' s = .tooDeep := by
  rcases hL.agrees d d' s with h' | h' | h'
  · simp [h] at h'
  · exact .inr h'
  · exact .inl (h' ▸ h)

end Shluau
