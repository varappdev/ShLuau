import Shluau.BytesLawful
import Shluau.Complete
/-!
# The theorems

These are about the Lean model of the parser, `Parser.lean` and `Bytes.lean`,
and about the reading of the standard in `Grammar.lean`. See the README for what
connects the model to the Luau code, and for what is not covered.
-/

namespace Shluau
open Grammar Parser

section
variable {σ : Type} {L : Lexer σ} (hL : L.Lawful)
include hL

theorem accepts_iff_program (s : σ) : (∃ s', Accepts L false s s') ↔ Program L s := by
  constructor
  · rintro ⟨c, b, h, _, he⟩; exact ⟨b, c, h, he⟩
  · rintro ⟨b, c, h, t, ⟨d, ht⟩, rfl⟩
    exact ⟨c, b, h, hL.clear_eof ht, _, ⟨d, ht⟩, rfl⟩

/-- With any lawful lexer, the parser decides the POSIX grammar: it never
faults, accepts only programs, and calls only non-programs syntax errors. -/
theorem parser_correct (d : Nat) (s : σ) (hs : L.clear s) :
    match parseProgram L false d s with
    | .ok _ => Program L s
    | .syntaxError => ¬ Program L s
    | .tooDeep => True
    | .fault => False := by
  have h := parseProgram_sound (closing := false) hL d s hs
  cases hp : parseProgram L false d s with
  | ok c => rw [hp] at h; exact (accepts_iff_program hL s).mp ⟨c, h.1⟩
  | syntaxError =>
    intro hprog
    obtain ⟨c, hc⟩ := (accepts_iff_program hL s).mpr hprog
    have := parseProgram_complete hL d hc
    rw [hp] at this; exact this
  | tooDeep => trivial
  | fault => rw [hp] at h; exact h

/-- The same for the commands in `$(...)`, up to its closing parenthesis. -/
theorem substitution_correct (d : Nat) (s : σ) (hs : L.clear s) :
    match parseProgram L true d s with
    | .ok s' => Substitution L s s'
    | .syntaxError => ¬ ∃ s', Substitution L s s'
    | .tooDeep => True
    | .fault => False := by
  have e : ∀ s', Accepts L true s s' ↔ Substitution L s s' := fun s' =>
    ⟨fun ⟨b, h, hc, he⟩ => ⟨b, h, he, hc⟩, fun ⟨b, h, he, hc⟩ => ⟨b, h, hc, he⟩⟩
  have h := parseProgram_sound (closing := true) hL d s hs
  cases hp : parseProgram L true d s with
  | ok c => rw [hp] at h; exact (e c).mp h.1
  | syntaxError =>
    rintro ⟨c, hc⟩
    have := parseProgram_complete hL d ((e c).mpr hc)
    rw [hp] at this; exact this
  | tooDeep => trivial
  | fault => rw [hp] at h; exact h

end

/-- **Termination and absence of faults.** For every sequence of bytes, the
parser finishes with a program, a syntax error, or "nesting is too deep". -/
theorem parse_total (ioLocations : Bool) (maxDepth : Nat) (text : Text) :
    parse ioLocations maxDepth text ≠ .fault := by
  have h := parser_correct (Bytes.lexer_lawful ioLocations) maxDepth ⟨text, []⟩ (by
    simp [Bytes.lexer, Bytes.lexerOf])
  unfold parse
  cases hp : parseProgram (Bytes.lexer ioLocations) false maxDepth ⟨text, []⟩ <;>
    rw [hp] at h <;> simp_all [bind, Res.bind, pure]

/-- **Soundness.** What the parser accepts is a program of the POSIX grammar. -/
theorem parse_sound {ioLocations : Bool} {maxDepth : Nat} {text : Text}
    (h : parse ioLocations maxDepth text = .ok ()) :
    Program (Bytes.lexer ioLocations) ⟨text, []⟩ := by
  have h' := parser_correct (Bytes.lexer_lawful ioLocations) maxDepth ⟨text, []⟩ (by
    simp [Bytes.lexer, Bytes.lexerOf])
  unfold parse at h
  cases hp : parseProgram (Bytes.lexer ioLocations) false maxDepth ⟨text, []⟩ <;>
    rw [hp] at h h' <;> simp_all [bind, Res.bind, pure]

/-- **Completeness.** A program of the POSIX grammar is never called a syntax
error: the parser accepts it, or says that it nests too deeply. -/
theorem parse_complete (ioLocations : Bool) (maxDepth : Nat) {text : Text}
    (h : Program (Bytes.lexer ioLocations) ⟨text, []⟩) :
    parse ioLocations maxDepth text = .ok () ∨ parse ioLocations maxDepth text = .tooDeep := by
  have h' := parser_correct (Bytes.lexer_lawful ioLocations) maxDepth ⟨text, []⟩ (by
    simp [Bytes.lexer, Bytes.lexerOf])
  unfold parse
  cases hp : parseProgram (Bytes.lexer ioLocations) false maxDepth ⟨text, []⟩ <;>
    rw [hp] at h' <;> simp_all [bind, Res.bind, pure]

/-- **The nesting limit is only a limit.** Raising it never changes an answer
other than "nesting is too deep". -/
theorem parse_depth_irrelevant (ioLocations : Bool) (d d' : Nat) (text : Text) :
    (parse ioLocations d text).Agree (parse ioLocations d' text) :=
  .bind (parseProgram_agree rfl rfl rfl (Bytes.lexer_lawful ioLocations).agrees _ _ _ _)
    fun _ => .refl _

/-! None of them depends on anything but Lean's standard axioms. -/

/-- info: 'Shluau.parse_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms parse_total

/-- info: 'Shluau.parse_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms parse_sound

/-- info: 'Shluau.parse_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms parse_complete

/-- info: 'Shluau.parse_depth_irrelevant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms parse_depth_irrelevant

/-- info: 'Shluau.substitution_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms substitution_correct

end Shluau
