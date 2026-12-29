import Shluau.Bytes
import Shluau.Sound
import Shluau.Agree
/-!
# The byte-level lexer is lawful

It always finishes, moves forward, and gives the same answer at any nesting
budget that is large enough, so the theorems about the parser apply to it.
-/

namespace Shluau
namespace Bytes

/-! ## Every step stays within the text -/

theorem afterQuote_lt {t r : Text} (h : afterQuote t = some r) : r.length < t.length := by
  induction t with
  | nil => simp [afterQuote] at h
  | cons c t ih =>
    unfold afterQuote at h
    split at h
    · cases h; simp
    · have := ih h; simp only [List.length_cons]; omega

theorem afterDollarSingle_lt {t r : Text} (h : afterDollarSingle t = some r) :
    r.length < t.length := by
  induction t using afterDollarSingle.induct with
  | case1 => simp [afterDollarSingle] at h
  | case2 t => rw [afterDollarSingle] at h; simp at h; subst h; simp
  | case3 t _ ih =>
    rw [afterDollarSingle, ite_eq_right (by decide), ite_eq_left rfl] at h
    have := ih h; simp only [List.length_drop, List.length_cons] at *; omega
  | case4 c t h1 h2 ih =>
    rw [afterDollarSingle, ite_eq_right h1, ite_eq_right h2] at h
    have := ih h; simp only [List.length_cons]; omega

theorem cont_cons {t r : Text} {c : UInt8} (h : skipContinuations t = c :: r) :
    r.length < t.length := by
  have := skipContinuations_le t
  simp only [h, List.length_cons] at this; omega

theorem afterParameterName_lt {b : Bool} {t r : Text} (h : afterParameterName b t = some r) :
    r.length < t.length := by
  unfold afterParameterName at h
  split at h
  · simp at h
  next c r' hc =>
  have := cont_cons hc
  have h1 := nameRun_le digit r'
  have h2 := nameRun_le (fun c => alpha c || digit c) r'
  repeat' split at h
  all_goals simp at h
  all_goals subst h
  all_goals omega

theorem afterParameterOperator_lt {p : Bool} {t r : Text}
    (h : afterParameterOperator t = some (p, r)) : r.length < t.length := by
  unfold afterParameterOperator at h
  split at h
  · simp at h
  next c r' hc =>
  have := cont_cons hc
  dsimp only at h
  split at h
  · split at h
    · simp at h
    next hc' =>
    have := cont_cons hc'
    split at h <;> simp at h
    obtain ⟨_, rfl⟩ := h; omega
  split at h
  · simp at h; obtain ⟨_, rfl⟩ := h; omega
  split at h
  · split at h
    · simp at h; obtain ⟨_, rfl⟩ := h; simp only [List.length_nil]; omega
    next hc' =>
    have := cont_cons hc'
    split at h <;> simp at h <;> obtain ⟨_, rfl⟩ := h
    · omega
    · simp only [List.length_cons]; omega
  · simp at h

theorem afterCloseBrace_lt {t r : Text} (h : afterCloseBrace t = some r) :
    r.length < t.length := by
  unfold afterCloseBrace at h
  split at h
  · next hc =>
    have := cont_cons hc
    split at h <;> simp at h
    subst h; exact this
  · simp at h

theorem unbackquote_lt {b : Bool} : ∀ {t : Text} {p}, unbackquote b t = some p →
    p.2.length < t.length
  | [], _, h => by simp [unbackquote] at h
  | [c], _, h => by
    unfold unbackquote at h
    split at h <;> simp at h
    subst h; simp
  | c :: f :: r, _, h => by
    unfold unbackquote at h
    split at h
    · simp at h; subst h; simp
    split at h
    · rw [Option.map_eq_some_iff] at h
      obtain ⟨q, hq, rfl⟩ := h
      have := unbackquote_lt hq; simp only [List.length_cons]; omega
    · rw [Option.map_eq_some_iff] at h
      obtain ⟨q, hq, rfl⟩ := h
      have := unbackquote_lt hq; simp only [List.length_cons] at *; omega

theorem hereDocument_le {doc : Pending} : ∀ {t : Text} {p}, hereDocument doc t = some p →
    p.2.length ≤ t.length := by
  suffices ∀ n t, t.length ≤ n → ∀ p, hereDocument doc t = some p → p.2.length ≤ t.length from
    fun {t p} h => this _ t (Nat.le_refl _) p h
  intro n
  induction n with
  | zero =>
    intro t ht p h
    rw [hereDocument, ite_eq_left (List.eq_nil_of_length_eq_zero (by omega))] at h
    simp at h
  | succ n ih =>
    intro t ht p h
    rw [hereDocument] at h
    split at h
    · simp at h
    split at h
    · cases h
      cases hq : (bodyLine doc t).2 with
      | none => simp
      | some r => have := logicalLine_lt _ _ r hq; simp only [Option.getD_some]; omega
    split at h
    · simp at h
    next r hq =>
    have hlt := logicalLine_lt _ _ r hq
    rw [Option.map_eq_some_iff] at h
    obtain ⟨k, hk, rfl⟩ := h
    have := ih r (by omega) k hk; dsimp only; omega

theorem skipBlanks_le (t : Text) : (skipBlanks t).length ≤ t.length := by
  induction t using skipBlanks.induct with
  | case1 t h => rw [skipBlanks]; split <;> simp_all
  | case2 t c r h hlt hc ih =>
    rw [skipBlanks]; split
    · simp
    next h' => rw [h] at h'; cases h'; rw [ite_eq_left hc]; omega
  | case3 t r h hlt hc =>
    rw [skipBlanks]; split
    · simp
    next h' =>
    rw [h] at h'; cases h'; rw [ite_eq_right hc, ite_eq_left rfl]
    have := (List.dropWhile_sublist (· ≠ (10 : UInt8)) (l := r)).length_le
    omega
  | case4 t c r h hlt hc hc' =>
    rw [skipBlanks]; split
    · simp
    next h' =>
    rw [h] at h'; cases h'; rw [ite_eq_right hc, ite_eq_right hc']
    simp only [List.length_cons]; omega

/-- A token doesn't start with a blank or a continuation. -/
theorem skipBlanks_head (t : Text) : ∀ {c r}, skipBlanks t = c :: r →
    c ≠ 32 ∧ c ≠ 9 ∧ skipContinuations (c :: r) = c :: r := by
  have cont : ∀ t, ∀ c r, skipContinuations t = c :: r → skipContinuations (c :: r) = c :: r := by
    intro t
    induction t using skipContinuations.induct with
    | case1 r ih => intro c r'; rw [skipContinuations]; exact ih c r'
    | case2 t h => intro c r h'; rw [skipContinuations] at h'; rw [← h', skipContinuations]
                   all_goals exact h
  induction t using skipBlanks.induct with
  | case1 t h => rw [skipBlanks]; split <;> simp_all
  | case2 t c r h hlt hc ih =>
    rw [skipBlanks]; split
    · simp
    next h' => rw [h] at h'; cases h'; rw [ite_eq_left hc]; intro c' r' h2; exact ih h2
  | case3 t r h hlt hc =>
    rw [skipBlanks]; split
    · simp
    next h' =>
    rw [h] at h'; cases h'; rw [ite_eq_right hc, ite_eq_left rfl]
    intro c' r' h2
    have h10 : c' = 10 := by
      have := List.head?_dropWhile_not (· ≠ (10 : UInt8)) r
      rw [h2] at this; simpa using this
    subst h10
    refine ⟨by decide, by decide, ?_⟩
    rw [skipContinuations]; intro r h; simp at h
  | case4 t c r h hlt hc hc' =>
    rw [skipBlanks]; split
    · simp
    next h' =>
    rw [h] at h'; cases h'; rw [ite_eq_right hc, ite_eq_right hc']
    intro c' r' h2; cases h2
    exact ⟨fun h => hc (.inl h), fun h => hc (.inr h), cont _ _ _ h⟩

theorem munch_le (o : Op) (t : Text) : (munch o t).2.length ≤ t.length := by
  induction o, t using munch.induct with
  | case1 o t h => rw [munch]; split <;> simp_all
  | case2 o t c r h hlt o' ho ih =>
    rw [munch]; split
    · simp
    next h' => rw [h] at h'; cases h'; simp only [ho]; omega
  | case3 o t c r h hlt ho =>
    rw [munch]; split
    · simp
    next h' => rw [h] at h'; cases h'; simp only [ho, List.length_cons]; omega

theorem munch_redirect (o : Op) (t : Text) (ho : Tok.redirectOps.contains o) :
    Tok.redirectOps.contains (munch o t).1 := by
  have ext : ∀ {o o' c}, Tok.redirectOps.contains o → extendOp o c = some o' →
      Tok.redirectOps.contains o' := by
    intro o o' c h h'
    cases o <;> simp only [extendOp] at h' <;> (repeat' split at h') <;>
      simp at h' <;> subst h' <;> first | decide | (revert h; decide)
  induction o, t using munch.induct with
  | case1 o t h => rw [munch]; split <;> simp_all
  | case2 o t c r h hlt o' ho' ih =>
    rw [munch]; split
    · exact ho
    next h' => rw [h] at h'; cases h'; simp only [ho']; exact ih (ext ho ho')
  | case3 o t c r h hlt ho' =>
    rw [munch]; split
    · exact ho
    next h' => rw [h] at h'; cases h'; simp only [ho']; exact ho

/-! ## Words -/

/-- The calls one level down finish and stay within the text. -/
structure Sub.Good (sb : Sub) : Prop where
  program : ∀ c t, (sb.program c t).wp True fun r => r.length ≤ t.length
  parts : ∀ m t, (sb.parts m t).wp True fun p => p.rest.length ≤ t.length

def GoodOpt (sub : Option Sub) : Prop := ∀ sb, sub = some sb → sb.Good

theorem readParenthesized_wp {sb : Sub} (hs : sb.Good) (t : Text) :
    (readParenthesized sb t).wp True fun r => r.length ≤ t.length := by
  unfold readParenthesized
  split
  · next c r hc =>
    have hlt := cont_cons hc
    have hle := skipContinuations_le t
    rw [hc] at hle
    have prog : (sb.program true (c :: r)).wp True fun r => r.length ≤ t.length :=
      Res.wp_mono (hs.program ..) fun _ h => by omega
    split
    · have ha : (readArithmetic sb r).wp True fun o => ∀ r', o = some r' →
          r'.length ≤ r.length := by
        unfold readArithmetic
        simp only [Res.wp_bind]
        refine Res.wp_mono (hs.parts ..) fun p hp => ?_
        split
        · trivial
        next h1 =>
        have := cont_cons h1
        split
        · next h2 =>
          have := cont_cons h2
          intro r' h; split at h <;> simp at h; subst h; omega
        · intro r' h; simp at h
      cases h : readArithmetic sb r with
      | ok o =>
        rw [h] at ha
        cases o with
        | some r' => have := ha r' rfl; simp only [Res.wp_ok]; omega
        | none => exact prog
      | syntaxError => exact prog
      | tooDeep => trivial
      | fault => rw [h] at ha; exact ha
    · exact prog
  · exact Res.wp_mono (hs.program ..) fun _ h => by simp only [List.length_nil] at h; omega

theorem readBraced_wp {sb : Sub} (hs : sb.Good) (q : Bool) (t : Text) :
    (readBraced sb q t).wp True fun r => r.length ≤ t.length := by
  unfold readBraced
  dsimp only
  split
  · next r h =>
    split at h
    · next hc =>
      have := cont_cons hc
      split at h
      · rw [Option.bind_eq_some_iff] at h
        obtain ⟨x, h1, h2⟩ := h
        have := afterParameterName_lt h1
        have := afterCloseBrace_lt h2
        simp only [Res.wp_pure]; omega
      · simp at h
    · simp at h
  split
  · trivial
  next h1 =>
  have := afterParameterName_lt h1
  split
  · next h2 => have := afterCloseBrace_lt h2; simp only [Res.wp_pure]; omega
  split
  · trivial
  next h3 =>
  have := afterParameterOperator_lt h3
  simp only [Res.wp_bind]
  refine Res.wp_mono (hs.parts ..) fun p hp => ?_
  split
  · next h4 => have := afterCloseBrace_lt h4; simp only [Res.wp_pure]; omega
  · trivial

variable {sub : Option Sub} (hs : GoodOpt sub)
include hs

theorem readDollar_wp (q : Bool) (t : Text) :
    (readDollar sub q t).wp True fun o => ∀ r, o = some r → r.length ≤ t.length := by
  unfold readDollar
  split
  · simp
  next c r hc =>
  have := cont_cons hc
  have hle := skipContinuations_le t
  rw [hc] at hle
  split
  · split
    · trivial
    next sb =>
    simp only [Res.wp_bind]
    refine Res.wp_mono (P := fun x : Text => x.length ≤ r.length) ?_ fun x hx y hy => ?_
    · split
      · exact readParenthesized_wp (hs _ rfl) _
      · exact readBraced_wp (hs _ rfl) _ _
    · cases hy; omega
  split
  · split
    · trivial
    · next h => have := afterDollarSingle_lt h; intro x hx; cases hx; omega
  · intro x hx; have := afterParameterName_lt hx; omega

theorem readBackquoted_wp (m : Mode) (t : Text) :
    (readBackquoted sub m t).wp True fun r => r.length ≤ t.length := by
  unfold readBackquoted
  split
  · trivial
  next h =>
  have := unbackquote_lt h
  split
  · trivial
  next sb =>
  simp only [Res.wp_bind]
  refine Res.wp_mono ((hs _ rfl).program ..) fun _ _ => ?_
  simp only [Res.wp_pure]; dsimp only at this; omega

theorem readParts_wp {double : Text → Res Text} {mode : Mode}
    (hd : mode = .double ∨ ∀ t, (double t).wp True fun r => r.length ≤ t.length)
    (n parens : Nat) (lit : Option Text) (assign : Bool) (t : Text) (hn : t.length < n) :
    (readParts sub double mode n parens lit assign t).wp True fun p =>
      p.rest.length ≤ t.length ∧
      ∀ c r, skipContinuations t = c :: r → ends mode parens c = false →
        p.rest.length < t.length := by
  induction n generalizing parens lit assign t with
  | zero => omega
  | succ n ih =>
    have hle := skipContinuations_le t
    unfold readParts
    dsimp only
    split
    · next h => exact ⟨hle, by simp [h]⟩
    next c r hc =>
    have hlt := cont_cons hc
    have go : ∀ (x : Text) parens' lit assign, x.length ≤ r.length →
        (readParts sub double mode n parens' lit assign x).wp True fun p =>
          p.rest.length ≤ t.length ∧ ∀ c r, skipContinuations t = c :: r →
            ends mode parens c = false → p.rest.length < t.length := by
      intro x p l a hx
      exact Res.wp_mono (ih p l a x (by omega)) fun _ h => ⟨by omega, fun _ _ _ _ => by omega⟩
    split
    · next he =>
      refine ⟨hle, fun c' r' h' he' => ?_⟩
      rw [hc] at h'; cases h'; rw [he] at he'; simp at he'
    next he =>
    split
    · split
      · exact go _ _ _ _ (by simp)
      · split
        · exact go _ _ _ _ (by simp)
        · exact go _ _ _ _ (Nat.le_refl _)
      · exact go _ _ _ _ (by simp only [List.length_drop]; omega)
    split
    · next hq =>
      rcases hd with rfl | hd
      · simp [ends, hq.1] at he
      · simp only [Res.wp_bind]
        exact Res.wp_mono (hd r) fun x hx => go _ _ _ _ hx
    split
    · split
      · trivial
      · next h => have := afterQuote_lt h; exact go _ _ _ _ (by omega)
    split
    · simp only [Res.wp_bind]
      exact Res.wp_mono (readBackquoted_wp hs mode r) fun x hx => go _ _ _ _ hx
    split
    · simp only [Res.wp_bind]
      refine Res.wp_mono (readDollar_wp hs _ r) fun o ho => ?_
      split
      · exact go _ _ _ _ (ho _ rfl)
      · exact go _ _ _ _ (Nat.le_refl _)
    · exact go _ _ _ _ (Nat.le_refl _)

theorem readDoubleQuoted_wp (t : Text) :
    (readDoubleQuoted sub t).wp True fun r => r.length ≤ t.length := by
  unfold readDoubleQuoted
  simp only [Res.wp_bind]
  refine Res.wp_mono (readParts_wp hs (.inl rfl) _ _ _ _ _ (Nat.lt_succ_self _)) fun p hp => ?_
  split
  · trivial
  · next h => have := cont_cons h; have := hp.1; simp only [Res.wp_pure]; omega

theorem parts_wp (m : Mode) (t : Text) : (parts sub m t).wp True fun p =>
    p.rest.length ≤ t.length ∧
      ∀ c r, skipContinuations t = c :: r → ends m 0 c = false → p.rest.length < t.length :=
  readParts_wp hs (.inr (readDoubleQuoted_wp hs)) _ _ _ _ _ (Nat.lt_succ_self _)

theorem readHereDocuments_wp (docs : List Pending) (t : Text) :
    (readHereDocuments sub docs t).wp True fun r => r.length ≤ t.length := by
  induction docs generalizing t with
  | nil => exact Nat.le_refl _
  | cons doc docs ih =>
    unfold readHereDocuments
    split
    · trivial
    next body r h =>
    have := hereDocument_le h
    have k : (readHereDocuments sub docs r).wp True fun r' => r'.length ≤ t.length :=
      Res.wp_mono (ih r) fun _ h => by dsimp only at this; omega
    split
    · simp only [Res.wp_bind]
      exact Res.wp_mono (parts_wp hs _ _) fun _ _ => k
    · exact k

/-! ## Tokens -/

omit hs in
theorem firstOp_of_delimiter : ∀ c : UInt8, isDelimiter c → c ≠ 32 → c ≠ 9 → c ≠ 10 →
    firstOp c ≠ none := by
  intro c h h1 h2 h3 h4
  simp only [isDelimiter, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨x, hx, rfl⟩ := h
  revert x; decide

theorem next_wp (io : Bool) (s : St) : (next sub io s).wp True fun r =>
    r.2.text.length ≤ s.text.length ∧ (r.1 ≠ .eof → r.2.text.length < s.text.length) := by
  have hb := skipBlanks_le s.text
  unfold next
  split
  · split
    · simp
    · trivial
  next c r h =>
  obtain ⟨h1, h2, h3⟩ := skipBlanks_head s.text h
  rw [h, List.length_cons] at hb
  split
  · simp only [Res.wp_bind]
    refine Res.wp_mono (readHereDocuments_wp hs _ _) fun x hx => ?_
    simp only [Res.wp_pure]; exact ⟨by omega, fun _ => by omega⟩
  next h10 =>
  split
  · next o ho =>
    have := munch_le o r
    simp only [Res.wp_ok]; exact ⟨by omega, fun _ => by omega⟩
  · next ho =>
    simp only [Res.wp_bind]
    refine Res.wp_mono (parts_wp hs _ _) fun p hp => ?_
    have := hp.2 c r h3 (by
      cases hd : isDelimiter c
      · simp [ends, hd]
      · exact absurd ho (firstOp_of_delimiter c hd h1 h2 h10))
    simp only [List.length_cons] at this
    simp only [Res.wp_pure]; exact ⟨by omega, fun _ => by omega⟩

/-! ## Agreement at any nesting budget -/

omit hs
variable {sub' : Option Sub}

/-- Two versions of the calls one level down agree up to the nesting limit. -/
def SubAgree (sub sub' : Option Sub) : Prop := ∀ sb sb', sub = some sb → sub' = some sb' →
  (∀ c t, (sb.program c t).Agree (sb'.program c t)) ∧ ∀ m t, (sb.parts m t).Agree (sb'.parts m t)

theorem readParenthesized_agree {sb sb' : Sub} (h : SubAgree (some sb) (some sb')) (t : Text) :
    (readParenthesized sb t).Agree (readParenthesized sb' t) := by
  obtain ⟨h1, h2⟩ := h _ _ rfl rfl
  unfold readParenthesized
  split
  · next c r _ =>
    split
    · have ha : (readArithmetic sb r).Agree (readArithmetic sb' r) := by
        unfold readArithmetic
        exact .bind (h2 _ _) fun _ => .refl _
      rcases ha with ha | ha | ha
      · rw [ha]; exact .inl rfl
      · rw [ha]; exact .inr (.inl rfl)
      · rw [ha]
        split <;> first | exact h1 _ _ | exact .refl _
    · exact h1 _ _
  · exact h1 _ _

theorem readBraced_agree {sb sb' : Sub} (h : SubAgree (some sb) (some sb')) (q : Bool) (t : Text) :
    (readBraced sb q t).Agree (readBraced sb' q t) := by
  obtain ⟨_, h2⟩ := h _ _ rfl rfl
  unfold readBraced
  dsimp only
  split
  · exact .refl _
  split
  · exact .refl _
  split
  · exact .refl _
  split
  · exact .refl _
  · exact .bind (h2 _ _) fun _ => .refl _

variable (ha : SubAgree sub sub')
include ha

theorem readDollar_agree (q : Bool) (t : Text) :
    (readDollar sub q t).Agree (readDollar sub' q t) := by
  unfold readDollar
  split
  · exact .refl _
  split
  · cases sub with
    | none => exact .inl rfl
    | some sb =>
      cases sub' with
      | none => exact .inr (.inl rfl)
      | some sb' =>
        refine .bind ?_ fun _ => .refl _
        split
        · exact readParenthesized_agree ha _
        · exact readBraced_agree ha _ _
  · exact .refl _

theorem readBackquoted_agree (m : Mode) (t : Text) :
    (readBackquoted sub m t).Agree (readBackquoted sub' m t) := by
  unfold readBackquoted
  split
  · exact .refl _
  · cases sub with
    | none => exact .inl rfl
    | some sb =>
      cases sub' with
      | none => exact .inr (.inl rfl)
      | some sb' => exact .bind ((ha _ _ rfl rfl).1 _ _) fun _ => .refl _

theorem readParts_agree {double double' : Text → Res Text}
    (hd : ∀ t, (double t).Agree (double' t)) (m : Mode) (n parens : Nat) (lit : Option Text)
    (assign : Bool) (t : Text) :
    (readParts sub double m n parens lit assign t).Agree
      (readParts sub' double' m n parens lit assign t) := by
  induction n generalizing parens lit assign t with
  | zero => exact .refl _
  | succ n ih =>
    unfold readParts
    dsimp only
    split
    · exact .refl _
    split
    · exact .refl _
    split
    · split
      · exact ih ..
      · split <;> exact ih ..
      · exact ih ..
    split
    · exact .bind (hd _) fun _ => ih ..
    split
    · split
      · exact .refl _
      · exact ih ..
    split
    · exact .bind (readBackquoted_agree ha _ _) fun _ => ih ..
    split
    · refine .bind (readDollar_agree ha _ _) fun o => ?_
      split <;> exact ih ..
    · exact ih ..

theorem parts_agree (m : Mode) (t : Text) : (parts sub m t).Agree (parts sub' m t) := by
  refine readParts_agree ha (fun t => ?_) ..
  unfold readDoubleQuoted
  exact .bind (readParts_agree ha (fun _ => .refl _) ..) fun _ => .refl _

theorem next_agree (io : Bool) (s : St) : (next sub io s).Agree (next sub' io s) := by
  have hdocs : ∀ docs t,
      (readHereDocuments sub docs t).Agree (readHereDocuments sub' docs t) := by
    intro docs
    induction docs with
    | nil => intro t; exact .refl _
    | cons doc docs ih =>
      intro t
      unfold readHereDocuments
      split
      · exact .refl _
      split
      · exact .bind (parts_agree ha _ _) fun _ => ih _
      · exact ih _
  unfold next
  split
  · exact .refl _
  split
  · exact .bind (hdocs _ _) fun _ => .refl _
  split
  · exact .refl _
  · exact .bind (parts_agree ha _ _) fun _ => .refl _

/-! ## Levels -/

omit ha

theorem level_next (io : Bool) (d k : Nat) :
    (level io d).next k = next (level io (min k d)).sub io := by
  induction d with
  | zero => simp [level]
  | succ d ih =>
    by_cases h : k ≤ d
    · rw [show min k (d + 1) = min k d by omega, ← ih]
      simp [level, h]
    · rw [show min k (d + 1) = d + 1 by omega]
      simp [level, h]

theorem level_agree (io : Bool) (d d' : Nat) : SubAgree (level io d).sub (level io d').sub := by
  suffices ∀ n d d', d ≤ n → SubAgree (level io d).sub (level io d').sub from this d d d' (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro d d' h sb sb' h1
    obtain rfl : d = 0 := by omega
    simp [level] at h1
  | succ n ih =>
    intro d d' h sb sb' h1 h2
    cases d with
    | zero => simp [level] at h1
    | succ d =>
      cases d' with
      | zero => simp [level] at h2
      | succ d' =>
        simp only [level, Option.some.injEq] at h1 h2
        subst h1 h2
        refine ⟨fun c t => ?_, fun m t => parts_agree (ih d d' (by omega)) m t⟩
        refine .bind (parseProgram_agree (L := lexerOf (level io d).next)
          (L' := lexerOf (level io d').next) rfl rfl rfl (fun k k' s => ?_) c d d' _) fun _ => .refl _
        change ((level io d).next k s).Agree ((level io d').next k' s)
        rw [level_next, level_next]
        exact next_agree (ih _ _ (by omega)) io s

theorem io_token {io : Bool} {t : Text} {p : Parts} (h : wordToken io t p = .io) :
    ∃ c r, skipContinuations p.rest = c :: r ∧ (c = ch '<' ∨ c = ch '>') := by
  unfold wordToken at h
  dsimp only at h
  split at h
  · simp at h
  split at h
  · next hb =>
    split at h
    · next hc => simp at hc; exact ⟨_, _, hb, hc.1⟩
    · simp at h
  · simp at h

theorem word_not_io {io : Bool} {t : Text} {p : Parts} :
    wordToken io t p ≠ .newline ∧ wordToken io t p ≠ .eof := by
  unfold wordToken
  dsimp only
  split
  · simp
  · split <;> split <;> simp

theorem next_io (io : Bool) {s s' : St} (h : next sub io s = .ok (.io, s')) :
    ∀ {t s''}, next sub' io s' = .ok (t, s'') → t.isRedirectOp := by
  intro t s'' h2
  unfold next at h
  split at h
  · split at h <;> simp at h
  split at h
  · cases hx : readHereDocuments sub s.pending _ <;> rw [hx] at h <;>
      simp [bind, Res.bind, pure] at h
  split at h
  · simp at h
  next c r _ _ _ _ =>
  cases hx : parts sub .word (c :: r) with
  | ok p =>
    rw [hx] at h
    simp only [bind, Res.bind, pure, Res.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    obtain ⟨c', r', hc, hlt⟩ := io_token h1
    have hb : skipBlanks p.rest = c' :: r' := by
      rw [skipBlanks]
      split
      · next h' => rw [hc] at h'; simp at h'
      next h' =>
      rw [hc] at h'; cases h'
      rw [ite_eq_right (by rcases hlt with rfl | rfl <;> decide),
        ite_eq_right (by rcases hlt with rfl | rfl <;> decide)]
    unfold next at h2
    dsimp only at h2
    rw [hb] at h2
    dsimp only at h2
    rw [ite_eq_right (by rcases hlt with rfl | rfl <;> decide)] at h2
    rcases hlt with rfl | rfl
    · rw [show firstOp (ch '<') = some .less by decide] at h2
      simp only [Res.ok.injEq, Prod.mk.injEq] at h2
      obtain ⟨rfl, _⟩ := h2
      exact munch_redirect .less r' (by decide)
    · rw [show firstOp (ch '>') = some .great by decide] at h2
      simp only [Res.ok.injEq, Prod.mk.injEq] at h2
      obtain ⟨rfl, _⟩ := h2
      exact munch_redirect .great r' (by decide)
  | _ => rw [hx] at h; simp [bind, Res.bind] at h

theorem next_newline (io : Bool) {s s' : St} (h : next sub io s = .ok (.newline, s')) :
    s'.pending = [] := by
  unfold next at h
  split at h
  · split at h <;> simp at h
  split at h
  · cases hx : readHereDocuments sub s.pending _ <;> rw [hx] at h <;>
      simp [bind, Res.bind, pure] at h
    rw [← h]
  split at h
  · simp at h
  next c r _ _ _ _ =>
  cases hx : parts sub .word (c :: r) <;> rw [hx] at h <;> simp [bind, Res.bind, pure] at h
  exact absurd h.1 word_not_io.1

theorem next_eof (io : Bool) {s s' : St} (h : next sub io s = .ok (.eof, s')) :
    s.pending = [] := by
  unfold next at h
  split at h
  · split at h
    · assumption
    · simp at h
  split at h
  · cases hx : readHereDocuments sub s.pending _ <;> rw [hx] at h <;>
      simp [bind, Res.bind, pure] at h
  split at h
  · simp at h
  next c r _ _ _ _ =>
  cases hx : parts sub .word (c :: r) <;> rw [hx] at h <;> simp [bind, Res.bind, pure] at h
  exact absurd h.1 word_not_io.2

theorem lawful_of (io : Bool) (f : Nat → Nat) (hs : ∀ d, GoodOpt (level io (f d)).sub) :
    (lexerOf fun d => next (level io (f d)).sub io).Lawful where
  noFault d s h := by have := next_wp (hs d) io s; rw [show next _ io s = .fault from h] at this; exact this
  size_le {d s t s'} h := by
    have := next_wp (hs d) io s; rw [show next _ io s = .ok (t, s') from h] at this; exact this.1
  size_lt {d s t s'} h ht := by
    have := next_wp (hs d) io s; rw [show next _ io s = .ok (t, s') from h] at this
    exact this.2 ht
  size_note _ _ _ := Nat.le_refl _
  agrees d d' s := next_agree (level_agree io _ _) io s
  io_next h _ _ _ h2 := next_io io h h2
  clear_eof h := by simpa [lexerOf] using next_eof io h
  clear_newline h := by simpa [lexerOf] using next_newline io h

theorem level_good (io : Bool) (d : Nat) : GoodOpt (level io d).sub := by
  suffices ∀ n d, d ≤ n → GoodOpt (level io d).sub from this d d (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro d h sb h1
    obtain rfl : d = 0 := by omega
    simp [level] at h1
  | succ n ih =>
    intro d h sb h1
    cases d with
    | zero => simp [level] at h1
    | succ d =>
      simp only [level, Option.some.injEq] at h1
      subst h1
      constructor
      · intro c t
        have hl := lawful_of io (min · d) fun k => ih _ (by omega)
        rw [← funext (level_next io d)] at hl
        simp only [Level.down, Res.wp_bind]
        exact Res.wp_mono (parseProgram_sound hl d ⟨t, []⟩ (by simp [lexerOf])) fun _ h => h.2
      · intro m t
        exact Res.wp_mono (parts_wp (ih d (by omega)) m t) fun _ h => h.1

theorem lexer_lawful (io : Bool) : (lexer io).Lawful := by
  have h := lawful_of io id fun d => level_good io d
  have e : (fun d => (level io d).next d) = fun d => next (level io (id d)).sub io := by
    funext d; rw [level_next]; simp
  unfold lexer; rw [e]; exact h

end Bytes
end Shluau
