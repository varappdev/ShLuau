import Shluau.Parser
/-!
# The nesting limit only ever adds "too deep"

Two lexers that agree up to the nesting limit give parsers that do, with any
two nesting budgets.
-/

namespace Shluau
open Parser

/-- Splits a goal `Agree (f …) (f' …)` along the control flow of `f`. -/
macro "agree" : tactic => `(tactic| repeat' first
  | assumption
  | exact Res.Agree.refl _
  | apply Res.Agree.bind
  | intro _
  | split)

variable {σ : Type} {L L' : Lexer σ} (hrules : L.rules = L'.rules) (hsize : L.size = L'.size) (hnote : L.note = L'.note)
  (hclear : L.clear = L'.clear) (hN : ∀ d d' s, (L.next d s).Agree (L'.next d' s))

section
include hN

theorem peek_agree (d d' : Nat) (s : σ) : (peek L d s).Agree (peek L' d' s) := by
  unfold peek; have := hN d d'; apply Res.Agree.bind (this s); agree

theorem expect_agree (p : Tok → Bool) (d d' : Nat) (s : σ) :
    (expect L p d s).Agree (expect L' p d' s) := by
  unfold expect; apply Res.Agree.bind (hN d d' s); agree

theorem skipNewlines_agree (d d' n : Nat) (s : σ) :
    (skipNewlines L d n s).Agree (skipNewlines L' d' n s) := by
  induction n generalizing s with
  | zero => exact .refl _
  | succ n ih =>
    unfold skipNewlines; apply Res.Agree.bind (hN d d' s); intro ⟨t, s'⟩
    dsimp only; split
    · exact .bind (ih s') fun _ => .refl _
    · exact .refl _

include hsize in
theorem skipNL_agree (d d' : Nat) (s : σ) : (skipNL L d s).Agree (skipNL L' d' s) := by
  unfold skipNL; rw [hsize]; exact skipNewlines_agree hN ..

include hnote in
theorem parseRedirect_agree (d d' : Nat) (s : σ) :
    (parseRedirect L d s).Agree (parseRedirect L' d' s) := by
  unfold parseRedirect; rw [hnote]
  refine .bind (hN d d' s) fun ⟨t, s1⟩ => ?_
  refine .bind ?_ fun ⟨o, s2⟩ => .bind (hN d d' s2) fun _ => .refl _
  split
  · exact hN ..
  · exact .refl _

include hnote in
theorem parseRedirects_agree (d d' n : Nat) (s : σ) :
    (parseRedirects L d n s).Agree (parseRedirects L' d' n s) := by
  induction n generalizing s with
  | zero => exact .refl _
  | succ n ih =>
    unfold parseRedirects
    refine .bind (peek_agree hN d d' s) fun t => ?_
    split
    · exact .bind (parseRedirect_agree hnote hN d d' s) ih
    · exact .refl _

include hnote in
theorem parseSimple_agree (d d' n : Nat) (s : σ) :
    (parseSimple L d n s).Agree (parseSimple L' d' n s) := by
  induction n generalizing s with
  | zero => exact .refl _
  | succ n ih =>
    unfold parseSimple
    refine .bind (hN d d' s) fun ⟨t, s'⟩ => ?_
    dsimp only; split
    · exact .bind (parseRedirect_agree hnote hN d d' s) ih
    split
    · exact ih _
    · exact .refl _

variable {C C' : σ → Res σ} (hC : ∀ s, (C s).Agree (C' s))
include hC hsize

theorem parseFunction_agree (d d' : Nat) (t : Tok) (s : σ) :
    (parseFunction L C d t s).Agree (parseFunction L' C' d' t s) := by
  unfold parseFunction
  split
  · exact .refl _
  refine .bind (expect_agree hN _ d d' _) fun s => ?_
  refine .bind (expect_agree hN _ d d' _) fun s => ?_
  refine .bind (skipNL_agree hsize hN d d' _) fun ⟨_, s⟩ => ?_
  refine .bind (peek_agree hN d d' _) fun t => ?_
  split
  · exact hC _
  · exact .refl _

include hnote

theorem parseCommand_agree (d d' : Nat) (s : σ) :
    (parseCommand L C d s).Agree (parseCommand L' C' d' s) := by
  unfold parseCommand
  rw [← hsize]
  refine .bind (hN d d' s) fun ⟨t, s'⟩ => ?_
  dsimp only
  split
  · exact hC _
  split
  · exact .refl _
  split
  · refine .bind (peek_agree hN d d' _) fun u => ?_
    split
    · exact parseFunction_agree hsize hN hC ..
    · exact parseSimple_agree hnote hN ..
  · exact parseSimple_agree hnote hN ..

theorem pipeLoop_agree (d d' n : Nat) (s : σ) :
    (pipeLoop L C d n s).Agree (pipeLoop L' C' d' n s) := by
  induction n generalizing s with
  | zero => exact .refl _
  | succ n ih =>
    unfold pipeLoop
    refine .bind (hN d d' s) fun ⟨t, s'⟩ => ?_
    dsimp only
    split
    · refine .bind (skipNL_agree hsize hN d d' _) fun ⟨_, s⟩ => ?_
      exact .bind (parseCommand_agree hsize hnote hN hC d d' _) ih
    · exact .refl _

theorem parsePipeline_agree (d d' : Nat) (s : σ) :
    (parsePipeline L C d s).Agree (parsePipeline L' C' d' s) := by
  unfold parsePipeline
  rw [← hsize]
  refine .bind (hN d d' s) fun ⟨t, s'⟩ => ?_
  exact .bind (parseCommand_agree hsize hnote hN hC d d' _) fun _ =>
    pipeLoop_agree hsize hnote hN hC ..

theorem andOrLoop_agree (d d' n : Nat) (s : σ) :
    (andOrLoop L C d n s).Agree (andOrLoop L' C' d' n s) := by
  induction n generalizing s with
  | zero => exact .refl _
  | succ n ih =>
    unfold andOrLoop
    refine .bind (hN d d' s) fun ⟨t, s'⟩ => ?_
    dsimp only
    split
    · refine .bind (skipNL_agree hsize hN d d' _) fun ⟨_, s⟩ => ?_
      exact .bind (parsePipeline_agree hsize hnote hN hC d d' _) ih
    · exact .refl _

theorem parseAndOr_agree (d d' : Nat) (s : σ) :
    (parseAndOr L C d s).Agree (parseAndOr L' C' d' s) := by
  unfold parseAndOr
  rw [← hsize]
  exact .bind (parsePipeline_agree hsize hnote hN hC d d' _) fun _ =>
    andOrLoop_agree hsize hnote hN hC ..

omit hsize hnote hC in
theorem parseSeparator_agree (d d' : Nat) (s : σ) :
    (parseSeparator L d s).Agree (parseSeparator L' d' s) := by
  unfold parseSeparator
  exact .bind (hN d d' s) fun _ => .refl _

theorem listLoop_agree (d d' n : Nat) (s : σ) :
    (listLoop L C d n s).Agree (listLoop L' C' d' n s) := by
  induction n generalizing s with
  | zero => exact .refl _
  | succ n ih =>
    unfold listLoop
    refine .bind (parseAndOr_agree hsize hnote hN hC d d' _) fun s => ?_
    refine .bind (parseSeparator_agree hN d d' _) fun ⟨_, s⟩ => ?_
    refine .bind (peek_agree hN d d' _) fun t => ?_
    split
    · refine .bind (skipNL_agree hsize hN d d' _) fun ⟨_, s⟩ => ?_
      refine .bind (peek_agree hN d d' _) fun t => ?_
      split
      · exact .refl _
      · exact ih _
    · exact .refl _

theorem parseList_agree (d d' : Nat) (s : σ) :
    (parseList L C d s).Agree (parseList L' C' d' s) := by
  unfold parseList
  rw [← hsize]
  exact .bind (skipNL_agree hsize hN d d' _) fun _ => listLoop_agree hsize hnote hN hC ..

theorem parseDoGroup_agree (d d' : Nat) (s : σ) :
    (parseDoGroup L C d s).Agree (parseDoGroup L' C' d' s) := by
  unfold parseDoGroup
  refine .bind (expect_agree hN _ d d' _) fun s => ?_
  refine .bind (parseList_agree hsize hnote hN hC d d' _) fun s => ?_
  exact expect_agree hN ..

theorem parseIf_agree (d d' n : Nat) (s : σ) :
    (parseIf L C d n s).Agree (parseIf L' C' d' n s) := by
  induction n generalizing s with
  | zero => exact .refl _
  | succ n ih =>
    unfold parseIf
    refine .bind (parseList_agree hsize hnote hN hC d d' _) fun s => ?_
    refine .bind (expect_agree hN _ d d' _) fun s => ?_
    refine .bind (parseList_agree hsize hnote hN hC d d' _) fun s => ?_
    refine .bind (hN d d' s) fun ⟨t, s'⟩ => ?_
    dsimp only
    split
    · exact ih _
    split
    · refine .bind (parseList_agree hsize hnote hN hC d d' _) fun s => ?_
      exact expect_agree hN ..
    · exact .refl _

omit hsize hnote hC in
theorem wordsLoop_agree (d d' n : Nat) (s : σ) :
    (wordsLoop L d n s).Agree (wordsLoop L' d' n s) := by
  induction n generalizing s with
  | zero => exact .refl _
  | succ n ih =>
    unfold wordsLoop
    refine .bind (hN d d' s) fun ⟨t, s'⟩ => ?_
    dsimp only
    split
    · exact ih _
    · exact .refl _

include hrules in
theorem parseFor_agree (d d' : Nat) (s : σ) :
    (parseFor L C d s).Agree (parseFor L' C' d' s) := by
  unfold parseFor
  rw [← hsize, ← hrules]
  have dg := parseDoGroup_agree hsize hnote hN hC d d'
  refine .bind (expect_agree hN _ d d' _) fun s => ?_
  refine .bind (hN d d' s) fun ⟨t, s1⟩ => ?_
  dsimp only
  split
  · exact .bind (skipNL_agree hsize hN d d' _) fun ⟨_, s⟩ => dg _
  refine .bind (skipNL_agree hsize hN d d' _) fun ⟨_, s⟩ => ?_
  refine .bind (hN d d' s) fun ⟨t, s1⟩ => ?_
  dsimp only
  split
  · refine .bind (peek_agree hN d d' _) fun w => ?_
    split
    · exact .refl _
    refine .bind (wordsLoop_agree hN d d' _ _) fun s => ?_
    refine .bind (hN d d' s) fun ⟨t, s1⟩ => ?_
    refine .bind (skipNL_agree hsize hN d d' _) fun ⟨_, s⟩ => ?_
    dsimp only
    split
    · exact .refl _
    · exact dg _
  · exact dg _

omit hsize hnote hC in
theorem patternLoop_agree (d d' n : Nat) (s : σ) :
    (patternLoop L d n s).Agree (patternLoop L' d' n s) := by
  induction n generalizing s with
  | zero => exact .refl _
  | succ n ih =>
    unfold patternLoop
    refine .bind (hN d d' s) fun ⟨t, s'⟩ => ?_
    dsimp only
    split
    · exact .bind (expect_agree hN _ d d' _) ih
    · exact .refl _

include hrules in
theorem parseCaseItem_agree (d d' : Nat) (s : σ) :
    (parseCaseItem L C d s).Agree (parseCaseItem L' C' d' s) := by
  unfold parseCaseItem
  rw [← hsize, ← hrules]
  refine .bind (hN d d' s) fun ⟨t, s1⟩ => ?_
  refine .bind (by split <;> exact expect_agree hN _ d d' _) fun s => ?_
  refine .bind (patternLoop_agree hN d d' _ _) fun s => ?_
  refine .bind (expect_agree hN _ d d' _) fun s => ?_
  refine .bind (skipNL_agree hsize hN d d' _) fun ⟨_, s⟩ => ?_
  refine .bind (peek_agree hN d d' _) fun t => ?_
  refine .bind ?_ fun s => ?_
  · split
    · exact .refl _
    · exact parseList_agree hsize hnote hN hC ..
  refine .bind (hN d d' s) fun ⟨t, s1⟩ => ?_
  dsimp only
  split
  · exact .bind (skipNL_agree hsize hN d d' _) fun _ => .refl _
  split
  · exact .bind (skipNL_agree hsize hN d d' _) fun _ => .refl _
  · exact .refl _

include hrules in
theorem caseLoop_agree (d d' n : Nat) (s : σ) :
    (caseLoop L C d n s).Agree (caseLoop L' C' d' n s) := by
  induction n generalizing s with
  | zero => exact .refl _
  | succ n ih =>
    unfold caseLoop
    refine .bind (hN d d' s) fun ⟨t, s'⟩ => ?_
    dsimp only
    split
    · exact .refl _
    split
    · exact .refl _
    · exact .bind (parseCaseItem_agree hrules hsize hnote hN hC d d' _) ih

include hrules in
theorem parseCase_agree (d d' : Nat) (s : σ) :
    (parseCase L C d s).Agree (parseCase L' C' d' s) := by
  unfold parseCase
  rw [← hsize]
  refine .bind (expect_agree hN _ d d' _) fun s => ?_
  refine .bind (skipNL_agree hsize hN d d' _) fun ⟨_, s⟩ => ?_
  refine .bind (expect_agree hN _ d d' _) fun s => ?_
  refine .bind (skipNL_agree hsize hN d d' _) fun ⟨_, s⟩ => ?_
  exact caseLoop_agree hrules hsize hnote hN hC ..

include hrules in
theorem compoundBody_agree (d d' : Nat) (t : Tok) (s : σ) :
    (compoundBody L C d t s).Agree (compoundBody L' C' d' t s) := by
  unfold compoundBody
  rw [← hsize]
  have pl := parseList_agree hsize hnote hN hC d d'
  split
  · exact .bind (pl _) fun _ => expect_agree hN ..
  split
  · exact .bind (pl _) fun _ => expect_agree hN ..
  split
  · exact parseIf_agree hsize hnote hN hC ..
  split
  · exact .bind (pl _) fun _ => parseDoGroup_agree hsize hnote hN hC ..
  split
  · exact parseFor_agree hrules hsize hnote hN hC ..
  split
  · exact parseCase_agree hrules hsize hnote hN hC ..
  · exact .refl _

include hclear in
theorem lineLoop_agree (closing : Bool) (d d' n : Nat) (s : σ) :
    (lineLoop L C closing d n s).Agree (lineLoop L' C' closing d' n s) := by
  induction n generalizing s with
  | zero => exact .refl _
  | succ n ih =>
    unfold lineLoop
    rw [← hclear]
    refine .bind (parseAndOr_agree hsize hnote hN hC d d' _) fun s => ?_
    refine .bind (parseSeparator_agree hN d d' _) fun ⟨_, s⟩ => ?_
    refine .bind (peek_agree hN d d' _) fun t => ?_
    split
    · exact .refl _
    · exact ih _

include hclear in
theorem programLoop_agree (closing : Bool) (d d' n : Nat) (s : σ) :
    (programLoop L C closing d n s).Agree (programLoop L' C' closing d' n s) := by
  induction n generalizing s with
  | zero => exact .refl _
  | succ n ih =>
    unfold programLoop
    rw [← hsize]
    refine .bind (skipNL_agree hsize hN d d' _) fun ⟨_, s⟩ => ?_
    refine .bind (hN d d' s) fun ⟨t, s'⟩ => ?_
    dsimp only
    split
    · exact .refl _
    · exact .bind (lineLoop_agree hsize hnote hclear hN hC closing d d' _ _) ih

end

include hrules hsize hnote hN in
theorem parseCompound_agree (d d' : Nat) (s : σ) :
    (parseCompound L d s).Agree (parseCompound L' d' s) := by
  induction d generalizing d' s with
  | zero => exact .inl rfl
  | succ d ih =>
    cases d' with
    | zero => exact .inr (.inl rfl)
    | succ d' =>
      unfold parseCompound
      rw [← hsize]
      refine .bind (hN _ _ s) fun ⟨t, s⟩ => ?_
      refine .bind (compoundBody_agree hrules hsize hnote hN (ih d') d d' t s) fun s => ?_
      exact parseRedirects_agree hnote hN ..

include hrules hsize hnote hclear hN in
theorem parseProgram_agree (closing : Bool) (d d' : Nat) (s : σ) :
    (parseProgram L closing d s).Agree (parseProgram L' closing d' s) := by
  unfold parseProgram
  rw [← hsize]
  exact programLoop_agree hsize hnote hclear hN (parseCompound_agree hrules hsize hnote hN d d') ..

end Shluau
