import Shluau.Basic
/-!
# The shell grammar of every edition of POSIX, section 2.10.2

This file is the specification, so it is the part to check by eye against the
standard. Every relation has the name of the production it transcribes, and
recursive productions recurse on the same side as in the standard.

It is the grammar of POSIX.1-2024. Where an older edition differs, a production has
a condition on `L.rules`; see `Edition.rules` for what each edition has. The misprint in
`else_part` before 2013 is not reproduced; see the README.

`X s s'` means that an `X` can be read from state `s`, leaving state `s'`. The
parameter `C` stands for `compound_command` in the productions below it, and is
tied to the real one in `CompoundCommand`.

Alias substitution (2.3.1) is not part of this specification.
-/

namespace Shluau

variable {σ : Type} (L : Lexer σ) (C : σ → σ → Prop)

namespace Grammar

-- Keeps `s` an index, which the recursion in `CompoundCommand` needs.
set_option inductive.autoPromoteIndices false

/-- The next token is `t`. -/
def T (s : σ) (t : Tok) (s' : σ) : Prop := ∃ d, L.next d s = .ok (t, s')

/-- The next token satisfies `p`. -/
def Is (p : Tok → Prop) (s s' : σ) : Prop := ∃ t, T L s t s' ∧ p t

/-- An operator. -/
def O (o : Op) : σ → σ → Prop := Is L (· = .op o)
/-- A reserved word, recognized by rule 1 or 6. -/
def Reserved (w : String) : σ → σ → Prop := Is L (· = .lit w)
def Word : σ → σ → Prop := Is L (·.isWord)
/-- NAME by rule 5, after `for`, where a reserved word is allowed. Rule 8 doesn't
allow one; see `FunctionDefinition`. -/
def Name : σ → σ → Prop := Is L (·.isNameTok)

inductive NewlineList : σ → σ → Prop
  | one {a b} : Is L (· = .newline) a b → NewlineList a b
  | more {a b c} : NewlineList a b → Is L (· = .newline) b c → NewlineList a c

inductive Linebreak : σ → σ → Prop
  | some {a b} : NewlineList L a b → Linebreak a b
  | none {a} : Linebreak a a

inductive SeparatorOp : σ → σ → Prop
  | amp {a b} : O L .amp a b → SeparatorOp a b
  | semi {a b} : O L .semi a b → SeparatorOp a b

inductive Separator : σ → σ → Prop
  | op {a b c} : SeparatorOp L a b → Linebreak L b c → Separator a c
  | newlines {a b} : NewlineList L a b → Separator a b

inductive SequentialSep : σ → σ → Prop
  | semi {a b c} : O L .semi a b → Linebreak L b c → SequentialSep a c
  | newlines {a b} : NewlineList L a b → SequentialSep a b

/-! ## Redirections -/

/-- `io_file` and `io_here`. A here-document's body is read by the lexer, from
the line after the next newline. -/
inductive IoFileOrHere : σ → σ → Prop
  | mk {a b c o w} : T L a o b → o.isRedirectOp → T L b w c → w.isWord →
      IoFileOrHere a (if o = .op .dless ∨ o = .op .dlessDash then L.note o w c else c)

inductive IoRedirect : σ → σ → Prop
  | plain {a b} : IoFileOrHere L a b → IoRedirect a b
  | io {a b c} : Is L (· = .io) a b → IoFileOrHere L b c → IoRedirect a c

inductive RedirectList : σ → σ → Prop
  | one {a b} : IoRedirect L a b → RedirectList a b
  | more {a b c} : RedirectList a b → IoRedirect L b c → RedirectList a c

/-! ## Simple commands -/

/-- Rule 7a: the first word, so neither reserved nor an assignment. -/
def CmdName : σ → σ → Prop := Is L fun t => t.isWord ∧ ¬ t.isReserved ∧ ¬ t.isAssign
/-- Rule 7b: a word after a prefix, where reserved words are not recognized. -/
def CmdWord : σ → σ → Prop := Is L fun t => t.isWord ∧ ¬ t.isAssign
def AssignmentWord : σ → σ → Prop := Is L (·.isAssign)

inductive CmdPrefix : σ → σ → Prop
  | redirect {a b} : IoRedirect L a b → CmdPrefix a b
  | assign {a b} : AssignmentWord L a b → CmdPrefix a b
  | moreRedirect {a b c} : CmdPrefix a b → IoRedirect L b c → CmdPrefix a c
  | moreAssign {a b c} : CmdPrefix a b → AssignmentWord L b c → CmdPrefix a c

inductive CmdSuffix : σ → σ → Prop
  | redirect {a b} : IoRedirect L a b → CmdSuffix a b
  | word {a b} : Word L a b → CmdSuffix a b
  | moreRedirect {a b c} : CmdSuffix a b → IoRedirect L b c → CmdSuffix a c
  | moreWord {a b c} : CmdSuffix a b → Word L b c → CmdSuffix a c

inductive SimpleCommand : σ → σ → Prop
  | prefixWordSuffix {a b c d} :
      CmdPrefix L a b → CmdWord L b c → CmdSuffix L c d → SimpleCommand a d
  | prefixWord {a b c} : CmdPrefix L a b → CmdWord L b c → SimpleCommand a c
  | prefix {a b} : CmdPrefix L a b → SimpleCommand a b
  | nameSuffix {a b c} : CmdName L a b → CmdSuffix L b c → SimpleCommand a c
  | name {a b} : CmdName L a b → SimpleCommand a b

/-! ## Commands and lists -/

/-- `compound_command` or `compound_command redirect_list`. -/
inductive CompoundRedirected : σ → σ → Prop
  | bare {a b} : C a b → CompoundRedirected a b
  | redirected {a b c} : C a b → RedirectList L b c → CompoundRedirected a c

/-- Rule 8 makes `fname` a NAME that is not a reserved word. -/
inductive FunctionDefinition : σ → σ → Prop
  | mk {a b c d e f} :
      Is L (fun t => t.isNameTok ∧ ¬ t.isReserved) a b → O L .lparen b c → O L .rparen c d →
      Linebreak L d e → CompoundRedirected L C e f → FunctionDefinition a f

/-- The side condition on `simple` is the part of the token rules that the BNF
does not show. Rule 1 recognizes a reserved word at the start of a command, or where
no other word can come next. After a simple command has begun, a WORD can always
come next, so it belongs to the command: `echo fi` has an
argument `fi`, and never ends an `if`. (There is always a next token: at least
`eof`.) -/
inductive Command : σ → σ → Prop
  | simple {a b c} : SimpleCommand L a b → Is L (¬ ·.isWord) b c → Command a b
  | compound {a b} : CompoundRedirected L C a b → Command a b
  | function {a b} : FunctionDefinition L C a b → Command a b

inductive PipeSequence : σ → σ → Prop
  | one {a b} : Command L C a b → PipeSequence a b
  | more {a b c d e} : PipeSequence a b → O L .pipe b c → Linebreak L c d →
      Command L C d e → PipeSequence a e

inductive Pipeline : σ → σ → Prop
  | plain {a b} : PipeSequence L C a b → Pipeline a b
  | bang {a b c} : Reserved L "!" a b → PipeSequence L C b c → Pipeline a c

inductive AndOr : σ → σ → Prop
  | one {a b} : Pipeline L C a b → AndOr a b
  | and {a b c d e} : AndOr a b → O L .andIf b c → Linebreak L c d → Pipeline L C d e → AndOr a e
  | or {a b c d e} : AndOr a b → O L .orIf b c → Linebreak L c d → Pipeline L C d e → AndOr a e

inductive Term : σ → σ → Prop
  | one {a b} : AndOr L C a b → Term a b
  | more {a b c d} : Term a b → Separator L b c → AndOr L C c d → Term a d

inductive CompoundList : σ → σ → Prop
  | plain {a b c} : Linebreak L a b → Term L C b c → CompoundList a c
  | separated {a b c d} : Linebreak L a b → Term L C b c → Separator L c d → CompoundList a d

/-! ## Compound commands -/

inductive DoGroup : σ → σ → Prop
  | mk {a b c d} : Reserved L "do" a b → CompoundList L C b c → Reserved L "done" c d → DoGroup a d

inductive Subshell : σ → σ → Prop
  | mk {a b c d} : O L .lparen a b → CompoundList L C b c → O L .rparen c d → Subshell a d

inductive BraceGroup : σ → σ → Prop
  | mk {a b c d} : Reserved L "{" a b → CompoundList L C b c → Reserved L "}" c d → BraceGroup a d

inductive ElsePart : σ → σ → Prop
  | elif {a b c d e} : Reserved L "elif" a b → CompoundList L C b c → Reserved L "then" c d →
      CompoundList L C d e → ElsePart a e
  | elifMore {a b c d e f} : Reserved L "elif" a b → CompoundList L C b c →
      Reserved L "then" c d → CompoundList L C d e → ElsePart e f → ElsePart a f
  | else {a b c} : Reserved L "else" a b → CompoundList L C b c → ElsePart a c

inductive IfClause : σ → σ → Prop
  | withElse {a b c d e f g} : Reserved L "if" a b → CompoundList L C b c →
      Reserved L "then" c d → CompoundList L C d e → ElsePart L C e f → Reserved L "fi" f g →
      IfClause a g
  | plain {a b c d e f} : Reserved L "if" a b → CompoundList L C b c →
      Reserved L "then" c d → CompoundList L C d e → Reserved L "fi" e f → IfClause a f

inductive WhileClause : σ → σ → Prop
  | mk {a b c d} : Reserved L "while" a b → CompoundList L C b c → DoGroup L C c d → WhileClause a d

inductive UntilClause : σ → σ → Prop
  | mk {a b c d} : Reserved L "until" a b → CompoundList L C b c → DoGroup L C c d → UntilClause a d

inductive Wordlist : σ → σ → Prop
  | one {a b} : Word L a b → Wordlist a b
  | more {a b c} : Wordlist a b → Word L b c → Wordlist a c

inductive ForClause : σ → σ → Prop
  | bare {a b c d} : Reserved L "for" a b → Name L b c → DoGroup L C c d → ForClause a d
  | linebreak {a b c d e} : L.rules.forSemicolon = false → Reserved L "for" a b →
      Name L b c → Linebreak L c d → DoGroup L C d e → ForClause a e
  | sep {a b c d e} : L.rules.forSemicolon → Reserved L "for" a b → Name L b c →
      SequentialSep L c d → DoGroup L C d e → ForClause a e
  | inEmpty {a b c d e f g} : L.rules.forEmptyList → Reserved L "for" a b → Name L b c →
      Linebreak L c d → Reserved L "in" d e → SequentialSep L e f → DoGroup L C f g →
      ForClause a g
  | inWords {a b c d e f g h} : Reserved L "for" a b → Name L b c → Linebreak L c d →
      Reserved L "in" d e → Wordlist L e f → SequentialSep L f g → DoGroup L C g h → ForClause a h

/-- Rule 4: `esac` is reserved as a first pattern. Since 2024, it is not after a
parenthesis. -/
inductive PatternList : σ → σ → Prop
  | one {a b} : Is L (fun t => t.isWord ∧ t ≠ .lit "esac") a b → PatternList a b
  | paren {a b c} : O L .lparen a b →
      Is L (fun t => t.isWord ∧ (t = .lit "esac" → L.rules.parenthesizedEsac)) b c →
      PatternList a c
  | more {a b c d} : PatternList a b → O L .pipe b c → Word L c d → PatternList a d

inductive CaseItemNs : σ → σ → Prop
  | empty {a b c d} : PatternList L a b → O L .rparen b c → Linebreak L c d → CaseItemNs a d
  | body {a b c d} : PatternList L a b → O L .rparen b c → CompoundList L C c d → CaseItemNs a d

/-- `DSEMI linebreak` or `SEMI_AND linebreak`. The lexer only has a token SEMI_AND
since 2024. -/
inductive CaseEnd : σ → σ → Prop
  | dsemi {a b c} : O L .dsemi a b → Linebreak L b c → CaseEnd a c
  | semiAnd {a b c} : O L .semiAnd a b → Linebreak L b c → CaseEnd a c

inductive CaseItem : σ → σ → Prop
  | empty {a b c d e} : PatternList L a b → O L .rparen b c → Linebreak L c d →
      CaseEnd L d e → CaseItem a e
  | body {a b c d e} : PatternList L a b → O L .rparen b c → CompoundList L C c d →
      CaseEnd L d e → CaseItem a e

inductive CaseList : σ → σ → Prop
  | one {a b} : CaseItem L C a b → CaseList a b
  | more {a b c} : CaseList a b → CaseItem L C b c → CaseList a c

inductive CaseListNs : σ → σ → Prop
  | one {a b} : CaseItemNs L C a b → CaseListNs a b
  | more {a b c} : CaseList L C a b → CaseItemNs L C b c → CaseListNs a c

inductive CaseClause : σ → σ → Prop
  | list {a b c d e f g h} : Reserved L "case" a b → Word L b c → Linebreak L c d →
      Reserved L "in" d e → Linebreak L e f → CaseList L C f g → Reserved L "esac" g h →
      CaseClause a h
  | listNs {a b c d e f g h} : L.rules.optionalLastTerminator → Reserved L "case" a b →
      Word L b c → Linebreak L c d → Reserved L "in" d e → Linebreak L e f →
      CaseListNs L C f g → Reserved L "esac" g h → CaseClause a h
  | empty {a b c d e f g} : Reserved L "case" a b → Word L b c → Linebreak L c d →
      Reserved L "in" d e → Linebreak L e f → Reserved L "esac" f g → CaseClause a g

inductive CompoundCommand : σ → σ → Prop
  | brace {a b} : BraceGroup L CompoundCommand a b → CompoundCommand a b
  | subshell {a b} : Subshell L CompoundCommand a b → CompoundCommand a b
  | for {a b} : ForClause L CompoundCommand a b → CompoundCommand a b
  | case {a b} : CaseClause L CompoundCommand a b → CompoundCommand a b
  | if {a b} : IfClause L CompoundCommand a b → CompoundCommand a b
  | while {a b} : WhileClause L CompoundCommand a b → CompoundCommand a b
  | until {a b} : UntilClause L CompoundCommand a b → CompoundCommand a b

/-! ## Programs -/

inductive List_ : σ → σ → Prop
  | one {a b} : AndOr L C a b → List_ a b
  | more {a b c d} : List_ a b → SeparatorOp L b c → AndOr L C c d → List_ a d

inductive CompleteCommand : σ → σ → Prop
  | separated {a b c} : List_ L C a b → SeparatorOp L b c → CompleteCommand a c
  | plain {a b} : List_ L C a b → CompleteCommand a b

inductive CompleteCommands : σ → σ → Prop
  | one {a b} : CompleteCommand L C a b → CompleteCommands a b
  | more {a b c d} : CompleteCommands a b → NewlineList L b c → CompleteCommand L C c d →
      CompleteCommands a d

/-- The body of `program`, before the end of the input. -/
inductive ProgramBody : σ → σ → Prop
  | commands {a b c d} : Linebreak L a b → CompleteCommands L C b c → Linebreak L c d →
      ProgramBody a d
  | empty {a b} : Linebreak L a b → ProgramBody a b

/-- A whole script. Every here-document must have its body before the end. -/
def Program (a : σ) : Prop :=
  ∃ b c, ProgramBody L (CompoundCommand L) a b ∧ Is L (· = .eof) b c ∧ L.clear b

/-- The commands of `$(...)` with the closing parenthesis. A here-document must
have its body before the parenthesis. -/
def Substitution (a c : σ) : Prop :=
  ∃ b, ProgramBody L (CompoundCommand L) a b ∧ O L .rparen b c ∧ L.clear b

end Grammar
end Shluau
