import Shluau.Grammar
import Shluau.Parser
/-!
# Soundness and termination

Every function of the parser model finishes without a fault, and what it
accepts is derivable in the grammar.
-/

namespace Shluau
open Grammar Parser

variable {σ : Type} {L : Lexer σ} {G : σ → σ → Prop} {C : σ → Res σ} {d : Nat}

/-- The parser accepts only an `X`, and reads something. -/
abbrev Snd (L : Lexer σ) (X : σ → σ → Prop) (s : σ) (r : Res σ) : Prop :=
  r.wp True fun s' => X s s' ∧ L.size s' < L.size s

section
variable (hL : L.Lawful)
include hL

theorem next_sound (d : Nat) (s : σ) : (L.next d s).wp True fun r =>
    T L s r.1 r.2 ∧ L.size r.2 ≤ L.size s ∧ (r.1 ≠ .eof → L.size r.2 < L.size s) := by
  have h0 := hL.noFault d s
  cases h : L.next d s with
  | ok r =>
    obtain ⟨t, s'⟩ := r
    exact ⟨⟨d, h⟩, hL.size_le h, hL.size_lt h⟩
  | fault => exact absurd h h0
  | _ => trivial

theorem peek_sound (d : Nat) (s : σ) : (peek L d s).wp True fun t => ∃ s', T L s t s' := by
  simp only [peek, Res.wp_bind]
  exact Res.wp_mono (next_sound hL d s) fun r h => ⟨r.2, h.1⟩

theorem expect_sound {p : Tok → Bool} (hp : p .eof = false) (d : Nat) (s : σ) :
    Snd L (Is L fun t => p t = true) s (expect L p d s) := by
  simp only [Snd, expect, Res.wp_bind]
  refine Res.wp_mono (next_sound hL d s) fun ⟨t, s'⟩ ⟨h, _, hlt⟩ => ?_
  dsimp only at *
  split
  · next hpt => exact ⟨⟨t, h, hpt⟩, hlt (by rintro rfl; simp [hp] at hpt)⟩
  · trivial

theorem expect_eq_sound {t : Tok} (ht : t ≠ .eof) (d : Nat) (s : σ) :
    Snd L (Is L (· = t)) s (expect L (· = t) d s) := by
  have := expect_sound hL (p := (· = t)) (by simp [Ne.symm ht]) d s
  simpa [Snd] using this

theorem skipNewlines_sound (d n : Nat) (s : σ) (hn : L.size s < n) :
    (skipNewlines L d n s).wp True fun r =>
      (if r.1 then NewlineList L s r.2 else r.2 = s) ∧ L.size r.2 ≤ L.size s ∧
      ∃ t s', T L r.2 t s' ∧ t ≠ .newline := by
  suffices h : ∀ n s, L.size s < n → (skipNewlines L d n s).wp True fun r =>
      (r.1 = false → r.2 = s) ∧ (r.1 = true → ∀ a, (∀ b, Is L (· = .newline) s b →
        NewlineList L a b) → NewlineList L a r.2) ∧ L.size r.2 ≤ L.size s ∧
      ∃ t s', T L r.2 t s' ∧ t ≠ .newline by
    refine Res.wp_mono (h n s hn) fun r ⟨h1, h2, h3, h4⟩ => ⟨?_, h3, h4⟩
    cases hr : r.1
    · simpa using h1 hr
    · simpa using h2 hr s fun b hb => .one hb
  clear hn s n
  intro n
  induction n with
  | zero => intro s h; omega
  | succ n ih =>
    intro s hn
    simp only [skipNewlines, Res.wp_bind]
    refine Res.wp_mono (next_sound hL d s) fun ⟨t, s'⟩ ⟨h, _, hlt⟩ => ?_
    dsimp only at *
    split
    · next ht =>
      subst ht
      have hlt := hlt (by simp)
      simp only [Res.wp_bind]
      refine Res.wp_mono (ih s' (by omega)) fun ⟨b, r⟩ ⟨h1, h2, h3, h4⟩ => ?_
      dsimp only at *
      refine ⟨by simp, fun _ a ha => ?_, by dsimp only; omega, h4⟩
      have h0 := ha s' ⟨_, h, rfl⟩
      cases b
      · rw [h1 rfl]; exact h0
      · exact h2 rfl a fun b hb => .more h0 hb
    · next ht => exact ⟨fun _ => rfl, by simp, Nat.le_refl _, t, s', h, ht⟩

theorem skipNL_sound (d : Nat) (s : σ) : (skipNL L d s).wp True fun r =>
    (if r.1 then NewlineList L s r.2 else r.2 = s) ∧ L.size r.2 ≤ L.size s ∧
    ∃ t s', T L r.2 t s' ∧ t ≠ .newline :=
  skipNewlines_sound hL d _ s (Nat.lt_succ_self _)

theorem skipNL_linebreak (d : Nat) (s : σ) : (skipNL L d s).wp True fun r =>
    Linebreak L s r.2 ∧ L.size r.2 ≤ L.size s := by
  refine Res.wp_mono (skipNL_sound hL d s) fun ⟨b, r⟩ ⟨h1, h2, _⟩ => ⟨?_, h2⟩
  dsimp only at *
  cases b
  · simp at h1; subst h1; exact .none
  · exact .some (by simpa using h1)

/-! ## Redirections -/

theorem parseRedirect_sound (d : Nat) (s : σ) {t s0} (ht : T L s t s0) (hr : t.startsRedirect) :
    Snd L (IoRedirect L) s (parseRedirect L d s) := by
  simp only [Snd, parseRedirect, Res.wp_bind]
  have hdet : ∀ {t' s'}, L.next d s = .ok (t', s') → t' = t := by
    intro t' s' h
    obtain ⟨d', h'⟩ := ht
    rcases hL.agree d h' with h2 | h2 <;> simp_all
  have h0 := next_sound hL d s
  cases h1 : L.next d s with
  | ok r =>
    obtain ⟨first, s1⟩ := r
    rw [h1] at h0
    obtain ⟨hT, hle, hlt⟩ := h0
    dsimp only at *
    obtain rfl := hdet h1
    simp only [Res.wp_ok]
    split
    · next hio =>
      subst hio
      have hlt := hlt (by simp)
      refine Res.wp_mono (P := fun r : Tok × σ => T L s1 r.1 r.2 ∧ L.size r.2 ≤ L.size s1 ∧
        r.1.isRedirectOp) ?_ ?_
      · have h2 := next_sound hL d s1
        cases h3 : L.next d s1 with
        | ok r => rw [h3] at h2; exact ⟨h2.1, h2.2.1, hL.io_next h1 h3⟩
        | fault => exact absurd h3 (hL.noFault _ _)
        | _ => trivial
      · intro ⟨o, s2⟩ ⟨ho, hle2, hop⟩
        refine Res.wp_mono (next_sound hL d s2) fun ⟨w, s3⟩ ⟨hw, hle3, _⟩ => ?_
        dsimp only at *
        split
        · next hww =>
          refine ⟨.io ⟨_, hT, rfl⟩ (.mk ho hop hw hww), ?_⟩
          have := hL.size_note o w s3
          split <;> omega
        · trivial
    · next hio =>
      have hop : first.isRedirectOp := by
        simpa [Tok.startsRedirect, hio] using hr
      simp only [Res.wp_pure]
      refine Res.wp_mono (next_sound hL d s1) fun ⟨w, s3⟩ ⟨hw, hle3, _⟩ => ?_
      have hlt := hlt (by rintro rfl; simp [Tok.isRedirectOp] at hop)
      dsimp only at *
      split
      · next hww =>
        refine ⟨.plain (.mk hT hop hw hww), ?_⟩
        have := hL.size_note first w s3
        split <;> omega
      · trivial
  | fault => exact absurd h1 (hL.noFault _ _)
  | _ => trivial

theorem parseRedirects_sound (d n : Nat) (s : σ) (hn : L.size s < n) :
    (parseRedirects L d n s).wp True fun s' =>
      (s' = s ∨ RedirectList L s s') ∧ L.size s' ≤ L.size s := by
  suffices h : ∀ n s, L.size s < n → (parseRedirects L d n s).wp True fun s' =>
      (s' = s ∨ ∀ a, (∀ b, IoRedirect L s b → RedirectList L a b) → RedirectList L a s') ∧
      L.size s' ≤ L.size s by
    refine Res.wp_mono (h n s hn) fun r ⟨h1, h2⟩ => ⟨?_, h2⟩
    exact h1.imp_right fun h => h s fun b hb => .one hb
  clear hn s n
  intro n
  induction n with
  | zero => intro s h; omega
  | succ n ih =>
    intro s hn
    simp only [parseRedirects, Res.wp_bind]
    refine Res.wp_mono (peek_sound hL d s) fun t ⟨s0, ht⟩ => ?_
    split
    · next hr =>
      simp only [Res.wp_bind]
      refine Res.wp_mono (parseRedirect_sound hL d s ht hr) fun s1 ⟨h1, h2⟩ => ?_
      refine Res.wp_mono (ih s1 (by omega)) fun s2 ⟨h3, h4⟩ => ⟨.inr fun a ha => ?_, by omega⟩
      rcases h3 with rfl | h3
      · exact ha _ h1
      · exact h3 a fun b hb => .more (ha _ h1) hb
    · exact ⟨.inl rfl, Nat.le_refl _⟩

/-! ## Simple commands -/

omit hL in
theorem prefix_or_word {a b : σ} (h : CmdPrefix L a b ∨ SimpleCommand L a b) :
    SimpleCommand L a b := h.elim .prefix id

/-- A simple command that already has its command word. -/
inductive Worded (L : Lexer σ) : σ → σ → Prop
  | prefixWordSuffix {a b c d} :
      CmdPrefix L a b → CmdWord L b c → CmdSuffix L c d → Worded L a d
  | prefixWord {a b c} : CmdPrefix L a b → CmdWord L b c → Worded L a c
  | nameSuffix {a b c} : CmdName L a b → CmdSuffix L b c → Worded L a c
  | name {a b} : CmdName L a b → Worded L a b

omit hL in
theorem Worded.simple {a b : σ} : Worded L a b → SimpleCommand L a b
  | .prefixWordSuffix h1 h2 h3 => .prefixWordSuffix h1 h2 h3
  | .prefixWord h1 h2 => .prefixWord h1 h2
  | .nameSuffix h1 h2 => .nameSuffix h1 h2
  | .name h1 => .name h1

omit hL in
theorem Worded.redirect {a b c : σ} (h : IoRedirect L b c) : Worded L a b → Worded L a c
  | .prefixWordSuffix h1 h2 h3 => .prefixWordSuffix h1 h2 (.moreRedirect h3 h)
  | .prefixWord h1 h2 => .prefixWordSuffix h1 h2 (.redirect h)
  | .nameSuffix h1 h2 => .nameSuffix h1 (.moreRedirect h2 h)
  | .name h1 => .nameSuffix h1 (.redirect h)

omit hL in
theorem Worded.word {a b c : σ} (h : Word L b c) : Worded L a b → Worded L a c
  | .prefixWordSuffix h1 h2 h3 => .prefixWordSuffix h1 h2 (.moreWord h3 h)
  | .prefixWord h1 h2 => .prefixWordSuffix h1 h2 (.word h)
  | .nameSuffix h1 h2 => .nameSuffix h1 (.moreWord h2 h)
  | .name h1 => .nameSuffix h1 (.word h)

theorem T_det {s s1 s2 : σ} {t1 t2 : Tok} (h1 : T L s t1 s1) (h2 : T L s t2 s2) :
    t1 = t2 ∧ s1 = s2 := by
  obtain ⟨d1, h1⟩ := h1
  obtain ⟨d2, h2⟩ := h2
  rcases hL.agree (Nat.max d1 d2) h1 with h | h
  all_goals rcases hL.agree d2 h1 with h' | h' <;> simp_all

omit hL in
theorem word_ne_eof {t : Tok} (h : t.isWord) : t ≠ .eof := by rintro rfl; simp [Tok.isWord] at h

theorem parseSimple_sound (d n : Nat) (a s : σ) (hn : L.size s < n)
    (hi : CmdPrefix L a s ∨ Worded L a s) :
    (parseSimple L d n s).wp True fun s' => SimpleCommand L a s' ∧
      (∃ c, Is L (¬ ·.isWord) s' c) ∧ L.size s' ≤ L.size s := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    simp only [parseSimple, Res.wp_bind]
    refine Res.wp_mono (next_sound hL d s) fun ⟨t, s'⟩ ⟨ht, _, hlt⟩ => ?_
    dsimp only at *
    split
    · next hr =>
      simp only [Res.wp_bind]
      refine Res.wp_mono (parseRedirect_sound hL d s ht hr) fun s1 ⟨h1, h2⟩ => ?_
      refine Res.wp_mono (ih s1 (by omega) ?_) fun _ ⟨h3, h4, h5⟩ => ⟨h3, h4, by omega⟩
      exact hi.imp (.moreRedirect · h1) (.redirect h1)
    · split
      · next hw =>
        have hlt := hlt (word_ne_eof hw)
        refine Res.wp_mono (ih s' (by omega) ?_) fun _ ⟨h3, h4, h5⟩ => ⟨h3, h4, by omega⟩
        rcases hi with h | h
        · by_cases ha : t.isAssign
          · exact .inl (.moreAssign h ⟨t, ht, ha⟩)
          · exact .inr (.prefixWord h ⟨t, ht, hw, ha⟩)
        · exact .inr (.word ⟨t, ht, hw⟩ h)
      · next hw =>
        exact ⟨hi.elim .prefix (·.simple), ⟨s', t, ht, hw⟩, Nat.le_refl _⟩

/-! ## Commands and lists -/

variable (hC : ∀ s, Snd L (CompoundRedirected L G) s (C s))
include hC

theorem parseFunction_sound {name : Tok} {a s : σ}
    (hname : Is L (fun t => t.isNameTok ∧ ¬ t.isReserved) a s ∨ ¬ name.isNameTok) :
    (parseFunction L C d name s).wp True fun s' =>
      FunctionDefinition L G a s' ∧ L.size s' < L.size s := by
  unfold parseFunction
  split
  · trivial
  next hn =>
  replace hname := hname.resolve_right hn
  simp only [Res.wp_bind]
  refine Res.wp_mono (expect_eq_sound hL (by simp) d s) fun s1 ⟨h1, z1⟩ => ?_
  refine Res.wp_mono (expect_eq_sound hL (by simp) d s1) fun s2 ⟨h2, z2⟩ => ?_
  refine Res.wp_mono (skipNL_linebreak hL d s2) fun ⟨_, s3⟩ ⟨h3, z3⟩ => ?_
  dsimp only at *
  refine Res.wp_mono (peek_sound hL d s3) fun t _ => ?_
  split
  · exact Res.wp_mono (hC s3) fun s4 ⟨h4, z4⟩ => ⟨.mk hname h1 h2 h3 h4, by omega⟩
  · trivial

theorem parseCommand_sound (s : σ) : Snd L (Command L G) s (parseCommand L C d s) := by
  simp only [Snd, parseCommand, Res.wp_bind]
  refine Res.wp_mono (next_sound hL d s) fun ⟨t, s'⟩ ⟨ht, _, hlt⟩ => ?_
  dsimp only at *
  split
  · exact Res.wp_mono (hC s) fun s1 ⟨h1, z1⟩ => ⟨.compound h1, z1⟩
  split
  · trivial
  next hbad =>
  split
  · next hw =>
    have hlt := hlt (word_ne_eof hw.1)
    have hres : ¬ t.isReserved := by
      intro h; apply hbad; refine ⟨?_, .inr h⟩
      cases t <;> simp_all [Tok.isWord, Tok.startsRedirect, Tok.isRedirectOp]
    simp only [Res.wp_bind]
    refine Res.wp_mono (peek_sound hL d s') fun u _ => ?_
    split
    · refine Res.wp_mono (parseFunction_sound hL hC (a := s) ?_) fun s1 ⟨h1, z1⟩ =>
        ⟨.function h1, by omega⟩
      by_cases hn : t.isNameTok
      · exact .inl ⟨t, ht, hn, hres⟩
      · exact .inr hn
    · refine Res.wp_mono (parseSimple_sound hL d _ s s' (Nat.lt_succ_self _)
        (.inr (.name ⟨t, ht, hw.1, hres, hw.2⟩))) fun s1 ⟨h1, ⟨_, h2⟩, z1⟩ => ⟨.simple h1 h2, by omega⟩
  · next hw =>
    -- The first token is a redirection or an assignment.
    simp only [parseSimple, Res.wp_bind]
    refine Res.wp_mono (next_sound hL d s) fun ⟨t', s1⟩ ⟨ht', _, hlt'⟩ => ?_
    obtain ⟨rfl, rfl⟩ := T_det hL ht ht'
    dsimp only at *
    split
    · next hr =>
      simp only [Res.wp_bind]
      refine Res.wp_mono (parseRedirect_sound hL d s ht hr) fun s1 ⟨h1, z1⟩ => ?_
      exact Res.wp_mono (parseSimple_sound hL d _ s s1 z1 (.inl (.redirect h1)))
        fun s2 ⟨h1, ⟨_, h2⟩, z2⟩ => ⟨.simple h1 h2, by omega⟩
    · next hr =>
      have hword : t.isWord := by simp_all
      have hassign : t.isAssign := by simp_all
      have hlt := hlt (word_ne_eof hword)
      rw [ite_eq_left hword]
      exact Res.wp_mono (parseSimple_sound hL d _ s s' hlt (.inl (.assign ⟨t, ht, hassign⟩)))
        fun s2 ⟨h1, ⟨_, h2⟩, z2⟩ => ⟨.simple h1 h2, by omega⟩

theorem pipeLoop_sound (n : Nat) (a s : σ) (hn : L.size s < n) (hi : PipeSequence L G a s) :
    (pipeLoop L C d n s).wp True fun s' => PipeSequence L G a s' ∧ L.size s' ≤ L.size s := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    simp only [pipeLoop, Res.wp_bind]
    refine Res.wp_mono (next_sound hL d s) fun ⟨t, s'⟩ ⟨ht, _, hlt⟩ => ?_
    dsimp only at *
    split
    · next hp =>
      have hlt := hlt (by simp [hp])
      simp only [Res.wp_bind]
      refine Res.wp_mono (skipNL_linebreak hL d s') fun ⟨_, s1⟩ ⟨h1, z1⟩ => ?_
      dsimp only at *
      refine Res.wp_mono (parseCommand_sound hL hC s1) fun s2 ⟨h2, z2⟩ => ?_
      exact Res.wp_mono (ih s2 (by omega) (.more hi ⟨t, ht, hp⟩ h1 h2))
        fun _ ⟨h, z⟩ => ⟨h, by omega⟩
    · exact ⟨hi, Nat.le_refl _⟩

theorem parsePipeline_sound (s : σ) : Snd L (Pipeline L G) s (parsePipeline L C d s) := by
  simp only [Snd, parsePipeline, Res.wp_bind]
  refine Res.wp_mono (next_sound hL d s) fun ⟨t, s'⟩ ⟨ht, _, hlt⟩ => ?_
  dsimp only at *
  split
  · next hb =>
    have hlt := hlt (by simp [hb])
    refine Res.wp_mono (parseCommand_sound hL hC s') fun s1 ⟨h1, z1⟩ => ?_
    exact Res.wp_mono (pipeLoop_sound hL hC _ s' s1 (Nat.lt_succ_self _) (.one h1))
      fun _ ⟨h, z⟩ => ⟨.bang ⟨t, ht, hb⟩ h, by omega⟩
  · refine Res.wp_mono (parseCommand_sound hL hC s) fun s1 ⟨h1, z1⟩ => ?_
    exact Res.wp_mono (pipeLoop_sound hL hC _ s s1 (Nat.lt_succ_self _) (.one h1))
      fun _ ⟨h, z⟩ => ⟨.plain h, by omega⟩

theorem andOrLoop_sound (n : Nat) (a s : σ) (hn : L.size s < n) (hi : AndOr L G a s) :
    (andOrLoop L C d n s).wp True fun s' => AndOr L G a s' ∧ L.size s' ≤ L.size s := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    simp only [andOrLoop, Res.wp_bind]
    refine Res.wp_mono (next_sound hL d s) fun ⟨t, s'⟩ ⟨ht, _, hlt⟩ => ?_
    dsimp only at *
    split
    · next hp =>
      have hlt := hlt (by rcases hp with h | h <;> simp [h])
      simp only [Res.wp_bind]
      refine Res.wp_mono (skipNL_linebreak hL d s') fun ⟨_, s1⟩ ⟨h1, z1⟩ => ?_
      dsimp only at *
      refine Res.wp_mono (parsePipeline_sound hL hC s1) fun s2 ⟨h2, z2⟩ => ?_
      have hi' : AndOr L G a s2 := by
        rcases hp with hp | hp
        · exact .and hi ⟨t, ht, hp⟩ h1 h2
        · exact .or hi ⟨t, ht, hp⟩ h1 h2
      exact Res.wp_mono (ih s2 (by omega) hi') fun _ ⟨h, z⟩ => ⟨h, by omega⟩
    · exact ⟨hi, Nat.le_refl _⟩

theorem parseAndOr_sound (s : σ) : Snd L (AndOr L G) s (parseAndOr L C d s) := by
  simp only [Snd, parseAndOr, Res.wp_bind]
  refine Res.wp_mono (parsePipeline_sound hL hC s) fun s1 ⟨h1, z1⟩ => ?_
  exact Res.wp_mono (andOrLoop_sound hL hC _ s s1 (Nat.lt_succ_self _) (.one h1))
    fun _ ⟨h, z⟩ => ⟨h, by omega⟩

omit hC in
theorem parseSeparator_sound (d : Nat) (s : σ) : (parseSeparator L d s).wp True fun r =>
    (if r.1 then SeparatorOp L s r.2 else r.2 = s) ∧ L.size r.2 ≤ L.size s := by
  simp only [parseSeparator, Res.wp_bind]
  refine Res.wp_mono (next_sound hL d s) fun ⟨t, s'⟩ ⟨ht, hle, _⟩ => ?_
  dsimp only at *
  simp only [Res.wp_pure]
  split
  · next h =>
    refine ⟨?_, hle⟩
    rcases h with h | h
    · simpa using SeparatorOp.amp ⟨t, ht, h⟩
    · simpa using SeparatorOp.semi ⟨t, ht, h⟩
  · simp

theorem listLoop_sound (n : Nat) (a a' s : σ) (hn : L.size s < n) (hl : Linebreak L a a')
    (hi : s = a' ∨ ∃ m, Term L G a' m ∧ Separator L m s) :
    (listLoop L C d n s).wp True fun s' => CompoundList L G a s' ∧ L.size s' < L.size s := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    simp only [listLoop, Res.wp_bind]
    refine Res.wp_mono (parseAndOr_sound hL hC s) fun s1 ⟨h1, z1⟩ => ?_
    have hterm : Term L G a' s1 := by
      rcases hi with rfl | ⟨m, hm, hs⟩
      · exact .one h1
      · exact .more hm hs h1
    refine Res.wp_mono (parseSeparator_sound hL d s1) fun ⟨sep, s2⟩ ⟨h2, z2⟩ => ?_
    dsimp only at *
    refine Res.wp_mono (peek_sound hL d s2) fun t ⟨s2', ht⟩ => ?_
    split
    · next hsep =>
      simp only [Res.wp_bind]
      refine Res.wp_mono (skipNL_sound hL d s2) fun ⟨nl, s3⟩ ⟨h3, z3, t3, s3', ht3, hne⟩ => ?_
      dsimp only at *
      have hS : Separator L s1 s3 := by
        cases sep
        · simp at h2 hsep
          subst h2; subst hsep
          cases nl
          · simp at h3; subst h3
            exact absurd (T_det hL ht ht3).1.symm hne
          · exact .newlines (by simpa using h3)
        · refine .op (by simpa using h2) ?_
          cases nl
          · simp at h3; subst h3; exact .none
          · exact .some (by simpa using h3)
      refine Res.wp_mono (peek_sound hL d s3) fun t4 _ => ?_
      split
      · exact ⟨.separated hl hterm hS, by omega⟩
      · exact Res.wp_mono (ih s3 (by omega) (.inr ⟨s1, hterm, hS⟩)) fun _ ⟨h, z⟩ => ⟨h, by omega⟩
    · next hsep =>
      cases sep
      · simp at h2; subst h2
        exact ⟨.plain hl hterm, by omega⟩
      · simp at hsep

theorem parseList_sound (s : σ) : Snd L (CompoundList L G) s (parseList L C d s) := by
  simp only [Snd, parseList, Res.wp_bind]
  refine Res.wp_mono (skipNL_linebreak hL d s) fun ⟨_, s1⟩ ⟨h1, z1⟩ => ?_
  exact Res.wp_mono (listLoop_sound hL hC _ s s1 s1 (Nat.lt_succ_self _) h1 (.inl rfl))
    fun _ ⟨h, z⟩ => ⟨h, by dsimp only at *; omega⟩

/-! ## Compound commands -/

theorem parseDoGroup_sound (s : σ) : Snd L (DoGroup L G) s (parseDoGroup L C d s) := by
  simp only [Snd, parseDoGroup, Res.wp_bind]
  refine Res.wp_mono (expect_eq_sound hL (by simp) d s) fun s1 ⟨h1, z1⟩ => ?_
  refine Res.wp_mono (parseList_sound hL hC s1) fun s2 ⟨h2, z2⟩ => ?_
  exact Res.wp_mono (expect_eq_sound hL (by simp) d s2) fun s3 ⟨h3, z3⟩ =>
    ⟨.mk h1 h2 h3, by omega⟩

/-- The rest of an `if` or `elif`: condition, body and what follows, up to `fi`. -/
inductive IfRest (L : Lexer σ) (G : σ → σ → Prop) : σ → σ → Prop
  | withElse {b c d e f g} : CompoundList L G b c → Reserved L "then" c d →
      CompoundList L G d e → ElsePart L G e f → Reserved L "fi" f g → IfRest L G b g
  | plain {b c d e f} : CompoundList L G b c → Reserved L "then" c d →
      CompoundList L G d e → Reserved L "fi" e f → IfRest L G b f

omit hL hC in
theorem IfRest.clause {a b c : σ} (h : Reserved L "if" a b) : IfRest L G b c → IfClause L G a c
  | .withElse h1 h2 h3 h4 h5 => .withElse h h1 h2 h3 h4 h5
  | .plain h1 h2 h3 h4 => .plain h h1 h2 h3 h4

theorem parseIf_sound (n : Nat) (s : σ) (hn : L.size s < n) :
    Snd L (IfRest L G) s (parseIf L C d n s) := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    simp only [Snd, parseIf, Res.wp_bind]
    refine Res.wp_mono (parseList_sound hL hC s) fun s1 ⟨h1, z1⟩ => ?_
    refine Res.wp_mono (expect_eq_sound hL (by simp) d s1) fun s2 ⟨h2, z2⟩ => ?_
    refine Res.wp_mono (parseList_sound hL hC s2) fun s3 ⟨h3, z3⟩ => ?_
    refine Res.wp_mono (next_sound hL d s3) fun ⟨t, s4⟩ ⟨ht, z4, _⟩ => ?_
    dsimp only at *
    split
    · next he =>
      refine Res.wp_mono (ih s4 (by omega)) fun s5 ⟨h5, z5⟩ => ⟨?_, by omega⟩
      have he : Reserved L "elif" s3 s4 := ⟨t, ht, he⟩
      cases h5 with
      | withElse k1 k2 k3 k4 k5 => exact .withElse h1 h2 h3 (.elifMore he k1 k2 k3 k4) k5
      | plain k1 k2 k3 k4 => exact .withElse h1 h2 h3 (.elif he k1 k2 k3) k4
    split
    · next he =>
      simp only [Res.wp_bind]
      refine Res.wp_mono (parseList_sound hL hC s4) fun s5 ⟨h5, z5⟩ => ?_
      exact Res.wp_mono (expect_eq_sound hL (by simp) d s5) fun s6 ⟨h6, z6⟩ =>
        ⟨.withElse h1 h2 h3 (.else ⟨t, ht, he⟩ h5) h6, by omega⟩
    split
    · next he => exact ⟨.plain h1 h2 h3 ⟨t, ht, he⟩, by omega⟩
    · trivial

omit hC in
theorem wordsLoop_sound (d n : Nat) (a s : σ) (hn : L.size s < n)
    (hi : s = a ∨ Wordlist L a s) :
    (wordsLoop L d n s).wp True fun s' => (s' = a ∨ Wordlist L a s') ∧ L.size s' ≤ L.size s := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    simp only [wordsLoop, Res.wp_bind]
    refine Res.wp_mono (next_sound hL d s) fun ⟨t, s'⟩ ⟨ht, _, hlt⟩ => ?_
    dsimp only at *
    split
    · next hw =>
      have hlt := hlt (word_ne_eof hw)
      refine Res.wp_mono (ih s' (by omega) (.inr ?_)) fun _ ⟨h, z⟩ => ⟨h, by omega⟩
      rcases hi with rfl | hi
      · exact .one ⟨t, ht, hw⟩
      · exact .more hi ⟨t, ht, hw⟩
    · exact ⟨hi, Nat.le_refl _⟩

omit hL hC in
theorem _root_.Shluau.Grammar.NewlineList.first {a b : σ} (h : NewlineList L a b) :
    ∃ c, Is L (· = .newline) a c := by
  induction h with
  | one h => exact ⟨_, h⟩
  | more _ _ ih => exact ih

theorem parseFor_sound (a s : σ) (ha : Reserved L "for" a s) :
    (parseFor L C d s).wp True fun s' => ForClause L G a s' ∧ L.size s' < L.size s := by
  simp only [parseFor, Res.wp_bind]
  refine Res.wp_mono (expect_sound hL (by rfl) d s) fun s1 ⟨h1, z1⟩ => ?_
  refine Res.wp_mono (next_sound hL d s1) fun ⟨t, s2⟩ ⟨ht, z2, _⟩ => ?_
  dsimp only at *
  split
  · next hs =>
    obtain ⟨hr, hs⟩ := hs
    simp only [Res.wp_bind]
    refine Res.wp_mono (skipNL_linebreak hL d s2) fun ⟨_, s3⟩ ⟨h3, z3⟩ => ?_
    exact Res.wp_mono (parseDoGroup_sound hL hC s3) fun s4 ⟨h4, z4⟩ =>
      ⟨.sep hr ha h1 (.semi ⟨t, ht, hs⟩ h3) h4, by dsimp only at *; omega⟩
  · simp only [Res.wp_bind]
    refine Res.wp_mono (skipNL_sound hL d s1) fun ⟨nl, s3⟩ ⟨h3, z3, _⟩ => ?_
    dsimp only at *
    have hlb : Linebreak L s1 s3 := by
      cases nl
      · simp at h3; subst h3; exact .none
      · exact .some (by simpa using h3)
    refine Res.wp_mono (next_sound hL d s3) fun ⟨u, s4⟩ ⟨hu, z4, _⟩ => ?_
    dsimp only at *
    split
    · next hin =>
      have hin : Reserved L "in" s3 s4 := ⟨u, hu, hin⟩
      simp only [Res.wp_bind]
      refine Res.wp_mono (peek_sound hL d s4) fun w ⟨_, hw⟩ => ?_
      split
      · trivial
      next hempty =>
      simp only [Res.wp_bind]
      refine Res.wp_mono (wordsLoop_sound hL d _ s4 s4 (Nat.lt_succ_self _) (.inl rfl))
        fun s5 ⟨h5, z5⟩ => ?_
      refine Res.wp_mono (next_sound hL d s5) fun ⟨v, s6⟩ ⟨hv, z6, _⟩ => ?_
      dsimp only at *
      refine Res.wp_mono (skipNL_sound hL d _) fun ⟨nl2, s7⟩ ⟨h7, z7, _⟩ => ?_
      dsimp only at *
      split
      · trivial
      next hsep =>
      have hseq : SequentialSep L s5 s7 := by
        by_cases hsemi : v = .op .semi
        · rw [ite_eq_left hsemi] at h7
          refine .semi ⟨v, hv, hsemi⟩ ?_
          cases nl2
          · simp at h7; subst h7; exact .none
          · exact .some (by simpa using h7)
        · rw [ite_eq_right hsemi] at h7
          cases nl2
          · simp [hsemi] at hsep
          · exact .newlines (by simpa using h7)
      have z7' : L.size s7 ≤ L.size s5 := by split at z7 <;> omega
      refine Res.wp_mono (parseDoGroup_sound hL hC s7) fun s8 ⟨h8, z8⟩ => ⟨?_, by omega⟩
      rcases h5 with rfl | h5
      · refine .inEmpty ?_ ha h1 hlb hin hseq h8
        by_cases hr : L.rules.forEmptyList
        · exact hr
        have hword : ¬ w.isWord := by
          rcases hseq with ⟨⟨x, hx, rfl⟩, _⟩ | hn
          · rw [(T_det hL hw hx).1]; decide
          · obtain ⟨_, x, hx, rfl⟩ := hn.first
            rw [(T_det hL hw hx).1]; decide
        exact absurd ⟨hword, hr⟩ hempty
      · exact .inWords ha h1 hlb hin h5 hseq h8
    · refine Res.wp_mono (parseDoGroup_sound hL hC s3) fun s5 ⟨h5, z5⟩ => ⟨?_, by omega⟩
      cases nl
      · simp at h3; subst h3; exact .bare ha h1 h5
      · cases hr : L.rules.forSemicolon
        · exact .linebreak hr ha h1 hlb h5
        · exact .sep hr ha h1 (.newlines (by simpa using h3)) h5

omit hC in
theorem patternLoop_sound (d n : Nat) (a s : σ) (hn : L.size s < n) (hi : PatternList L a s) :
    (patternLoop L d n s).wp True fun s' => PatternList L a s' ∧ L.size s' ≤ L.size s := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    simp only [patternLoop, Res.wp_bind]
    refine Res.wp_mono (next_sound hL d s) fun ⟨t, s'⟩ ⟨ht, z, _⟩ => ?_
    dsimp only at *
    split
    · next hp =>
      simp only [Res.wp_bind]
      refine Res.wp_mono (expect_sound hL (by rfl) d s') fun s1 ⟨h1, z1⟩ => ?_
      exact Res.wp_mono (ih s1 (by omega) (.more hi ⟨t, ht, hp⟩ h1)) fun _ ⟨h, z⟩ => ⟨h, by omega⟩
    · exact ⟨hi, Nat.le_refl _⟩

omit hL hC in
theorem _root_.Shluau.Grammar.Linebreak.trans {a b c : σ} (h1 : Linebreak L a b)
    (h2 : Linebreak L b c) : Linebreak L a c := by
  cases h1 with
  | none => exact h2
  | some h1 =>
    cases h2 with
    | none => exact .some h1
    | some h2 =>
      refine .some ?_
      induction h2 with
      | one h => exact .more h1 h
      | more _ h ih => exact .more (ih h1) h

omit hL hC in
theorem _root_.Shluau.Grammar.CompoundList.after {a b c : σ} (h : CompoundList L G b c)
    (h0 : Linebreak L a b) : CompoundList L G a c := by
  cases h with
  | plain h1 h2 => exact .plain (h0.trans h1) h2
  | separated h1 h2 h3 => exact .separated (h0.trans h1) h2 h3

/-- An item, and whether `esac` comes next because it had no terminator. -/
theorem parseCaseItem_sound (s : σ) {t0 s0} (h0 : T L s t0 s0) (hne : t0 ≠ .lit "esac") :
    (parseCaseItem L C d s).wp True fun s' =>
      (CaseItem L G s s' ∨ (CaseItemNs L G s s' ∧ L.rules.optionalLastTerminator ∧
        ∃ z, Reserved L "esac" s' z)) ∧
      L.size s' < L.size s := by
  simp only [parseCaseItem, Res.wp_bind]
  refine Res.wp_mono (next_sound hL d s) fun ⟨t, s1⟩ ⟨ht, z1, _⟩ => ?_
  obtain ⟨rfl, rfl⟩ := T_det hL h0 ht
  dsimp only at *
  refine Res.wp_mono (P := fun s2 => PatternList L s s2 ∧ L.size s2 < L.size s) ?_ ?_
  · split
    · next hp =>
      refine Res.wp_mono (expect_sound hL (by rfl) d s0) fun s2 ⟨⟨u, hu, hw⟩, z2⟩ =>
        ⟨.paren ⟨t0, ht, hp⟩ ⟨u, hu, ?_⟩, by omega⟩
      simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne] at hw
      exact ⟨hw.1, fun he => hw.2.resolve_left (· he)⟩
    · refine Res.wp_mono (expect_sound hL (by rfl) d s) fun s2 ⟨⟨u, hu, hw⟩, z2⟩ => ⟨?_, z2⟩
      obtain ⟨rfl, rfl⟩ := T_det hL h0 hu
      exact .one ⟨t0, ht, hw, hne⟩
  intro s2 ⟨h2, z2⟩
  refine Res.wp_mono (patternLoop_sound hL d _ s s2 (Nat.lt_succ_self _) h2) fun s3 ⟨h3, z3⟩ => ?_
  refine Res.wp_mono (expect_eq_sound hL (by simp) d s3) fun s4 ⟨h4, z4⟩ => ?_
  refine Res.wp_mono (skipNL_linebreak hL d s4) fun ⟨_, s5⟩ ⟨h5, z5⟩ => ?_
  dsimp only at *
  refine Res.wp_mono (peek_sound hL d s5) fun u _ => ?_
  refine Res.wp_mono (P := fun s6 => (s6 = s5 ∨ CompoundList L G s4 s6) ∧ L.size s6 ≤ L.size s5)
    ?_ ?_
  · split
    · exact ⟨.inl rfl, Nat.le_refl _⟩
    · refine Res.wp_mono (parseList_sound hL hC s5) fun s6 ⟨h6, z6⟩ => ⟨.inr ?_, by omega⟩
      exact h6.after h5
  intro s6 ⟨h6, z6⟩
  refine Res.wp_mono (next_sound hL d s6) fun ⟨v, s7⟩ ⟨hv, z7, _⟩ => ?_
  dsimp only at *
  split
  · next he =>
    simp only [Res.wp_bind]
    refine Res.wp_mono (skipNL_linebreak hL d s7) fun ⟨_, s8⟩ ⟨h8, z8⟩ =>
      ⟨.inl ?_, by omega⟩
    have hend : CaseEnd L s6 s8 := by
      rcases he with he | he
      · exact .semiAnd ⟨v, hv, he⟩ h8
      · exact .dsemi ⟨v, hv, he⟩ h8
    rcases h6 with rfl | h6
    · exact .empty h3 h4 h5 hend
    · exact .body h3 h4 h6 hend
  split
  · next he =>
    obtain ⟨hr, he⟩ := he
    simp only [Res.wp_bind]
    refine Res.wp_mono (skipNL_sound hL d s6) fun ⟨nl, s8⟩ ⟨h8, z8, _⟩ => ?_
    dsimp only at *
    have : s8 = s6 := by
      cases nl
      · simpa using h8
      · obtain ⟨b, x, hx, rfl⟩ := NewlineList.first (by simpa using h8)
        have := (T_det hL hv hx).1
        simp [he] at this
    subst this
    refine ⟨.inr ⟨?_, hr, s7, v, hv, he⟩, by omega⟩
    rcases h6 with rfl | h6
    · exact .empty h3 h4 h5
    · exact .body h3 h4 h6
  · trivial

/-- The items read so far: none, or a list with or without a final terminator. -/
theorem caseLoop_sound (n : Nat) (a s : σ) (hn : L.size s < n)
    (hi : s = a ∨ CaseList L G a s ∨
      (CaseListNs L G a s ∧ L.rules.optionalLastTerminator ∧ ∃ z, Reserved L "esac" s z)) :
    (caseLoop L C d n s).wp True fun s' => L.size s' ≤ L.size s ∧
      ∃ m, (m = a ∨ CaseList L G a m ∨ (CaseListNs L G a m ∧ L.rules.optionalLastTerminator)) ∧
        Reserved L "esac" m s' := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    simp only [caseLoop, Res.wp_bind]
    refine Res.wp_mono (next_sound hL d s) fun ⟨t, s'⟩ ⟨ht, z, _⟩ => ?_
    dsimp only at *
    split
    · next he => exact ⟨z, s, hi.imp_right (·.imp_right fun h => ⟨h.1, h.2.1⟩), t, ht, he⟩
    split
    · trivial
    next hne _ =>
    simp only [Res.wp_bind]
    refine Res.wp_mono (parseCaseItem_sound hL hC s ht hne) fun s1 ⟨h1, z1⟩ => ?_
    refine Res.wp_mono (ih s1 (by omega) (.inr ?_)) fun _ ⟨z, h⟩ => ⟨by omega, h⟩
    have hi' : s = a ∨ CaseList L G a s := by
      rcases hi with h | h | ⟨_, _, z, u, hu, he⟩
      · exact .inl h
      · exact .inr h
      · exact absurd ((T_det hL ht hu).1.trans he) hne
    rcases h1 with h1 | ⟨h1, he⟩ <;> rcases hi' with rfl | hi'
    · exact .inl (.one h1)
    · exact .inl (.more hi' h1)
    · exact .inr ⟨.one h1, he⟩
    · exact .inr ⟨.more hi' h1, he⟩

theorem parseCase_sound (a s : σ) (ha : Reserved L "case" a s) :
    (parseCase L C d s).wp True fun s' => CaseClause L G a s' ∧ L.size s' < L.size s := by
  simp only [parseCase, Res.wp_bind]
  refine Res.wp_mono (expect_sound hL (by rfl) d s) fun s1 ⟨h1, z1⟩ => ?_
  refine Res.wp_mono (skipNL_linebreak hL d s1) fun ⟨_, s2⟩ ⟨h2, z2⟩ => ?_
  dsimp only at *
  refine Res.wp_mono (expect_eq_sound hL (by simp) d s2) fun s3 ⟨h3, z3⟩ => ?_
  refine Res.wp_mono (skipNL_linebreak hL d s3) fun ⟨_, s4⟩ ⟨h4, z4⟩ => ?_
  dsimp only at *
  refine Res.wp_mono (caseLoop_sound hL hC _ s4 s4 (Nat.lt_succ_self _) (.inl rfl))
    fun s5 ⟨z5, m, hm, he⟩ => ⟨?_, by omega⟩
  rcases hm with rfl | hm | ⟨hm, hr⟩
  · exact .empty ha h1 h2 h3 h4 he
  · exact .list ha h1 h2 h3 h4 hm he
  · exact .listNs hr ha h1 h2 h3 h4 hm he

end

theorem parseCompound_sound (hL : L.Lawful) (d : Nat) (s : σ) :
    Snd L (CompoundRedirected L (CompoundCommand L)) s (parseCompound L d s) := by
  induction d generalizing s with
  | zero => trivial
  | succ d ih =>
    simp only [Snd, parseCompound, Res.wp_bind]
    refine Res.wp_mono (next_sound hL _ s) fun ⟨t, s1⟩ ⟨ht, z1, _⟩ => ?_
    dsimp only at *
    refine Res.wp_mono (P := fun s2 => CompoundCommand L s s2 ∧ L.size s2 < L.size s1) ?_ ?_
    · unfold compoundBody
      split
      · next h =>
        simp only [parseSubshell, Res.wp_bind]
        refine Res.wp_mono (parseList_sound hL ih s1) fun s2 ⟨h2, z2⟩ => ?_
        exact Res.wp_mono (expect_eq_sound hL (by simp) d s2) fun s3 ⟨h3, z3⟩ =>
          ⟨.subshell (.mk ⟨t, ht, h⟩ h2 h3), by omega⟩
      split
      · next h =>
        simp only [parseBraceGroup, Res.wp_bind]
        refine Res.wp_mono (parseList_sound hL ih s1) fun s2 ⟨h2, z2⟩ => ?_
        exact Res.wp_mono (expect_eq_sound hL (by simp) d s2) fun s3 ⟨h3, z3⟩ =>
          ⟨.brace (.mk ⟨t, ht, h⟩ h2 h3), by omega⟩
      split
      · next h =>
        exact Res.wp_mono (parseIf_sound hL ih _ s1 (Nat.lt_succ_self _))
          fun s2 ⟨h2, z2⟩ => ⟨.if (h2.clause ⟨t, ht, h⟩), z2⟩
      split
      · next h =>
        simp only [parseLoop, Res.wp_bind]
        refine Res.wp_mono (parseList_sound hL ih s1) fun s2 ⟨h2, z2⟩ => ?_
        refine Res.wp_mono (parseDoGroup_sound hL ih s2) fun s3 ⟨h3, z3⟩ => ⟨?_, by omega⟩
        rcases h with h | h
        · exact .while (.mk ⟨t, ht, h⟩ h2 h3)
        · exact .until (.mk ⟨t, ht, h⟩ h2 h3)
      split
      · next h =>
        exact Res.wp_mono (parseFor_sound hL ih s s1 ⟨t, ht, h⟩)
          fun s2 ⟨h2, z2⟩ => ⟨.for h2, z2⟩
      split
      · next h =>
        exact Res.wp_mono (parseCase_sound hL ih s s1 ⟨t, ht, h⟩)
          fun s2 ⟨h2, z2⟩ => ⟨.case h2, z2⟩
      · trivial
    intro s2 ⟨h2, z2⟩
    refine Res.wp_mono (parseRedirects_sound hL d _ s2 (Nat.lt_succ_self _))
      fun s3 ⟨h3, z3⟩ => ⟨?_, by omega⟩
    rcases h3 with rfl | h3
    · exact .bare h2
    · exact .redirected h2 h3

/-! ## Programs -/

section
variable (hL : L.Lawful) {closing : Bool}
include hL

theorem lineLoop_sound (hC : ∀ s, Snd L (CompoundRedirected L G) s (C s))
    (n : Nat) (a s : σ) (hn : L.size s < n)
    (hi : s = a ∨ ∃ m, List_ L G a m ∧ SeparatorOp L m s) :
    (lineLoop L C closing d n s).wp True fun s' => CompleteCommand L G a s' ∧
      L.size s' < L.size s ∧ ∃ t s'', T L s' t s'' ∧
        (t = .newline ∨ (atEnd closing t = true ∧ L.clear s' = true)) := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    simp only [lineLoop, Res.wp_bind]
    refine Res.wp_mono (parseAndOr_sound hL hC s) fun s1 ⟨h1, z1⟩ => ?_
    have hlist : List_ L G a s1 := by
      rcases hi with rfl | ⟨m, hm, hs⟩
      · exact .one h1
      · exact .more hm hs h1
    refine Res.wp_mono (parseSeparator_sound hL d s1) fun ⟨sep, s2⟩ ⟨h2, z2⟩ => ?_
    dsimp only at *
    refine Res.wp_mono (peek_sound hL d s2) fun t ⟨s2', ht⟩ => ?_
    split
    · split
      · trivial
      split
      · trivial
      next hx hy =>
      refine ⟨?_, by omega, t, s2', ht, ?_⟩
      · cases sep
        · simp at h2; subst h2; exact .plain hlist
        · exact .separated hlist (by simpa using h2)
      · by_cases hnl : t = .newline
        · exact .inl hnl
        · right; constructor
          · cases h : atEnd closing t
            · exact absurd ⟨hnl, by simp [h]⟩ hx
            · rfl
          · cases h : L.clear s2
            · exact absurd ⟨hnl, by simp [h]⟩ hy
            · rfl
    · next hsep =>
      cases sep
      · simp at hsep
      · exact Res.wp_mono (ih s2 (by omega) (.inr ⟨s1, hlist, by simpa using h2⟩))
          fun _ ⟨h, z, h'⟩ => ⟨h, by omega, h'⟩

/-- What `parseProgram` accepts: the program, and the token that ends it. -/
def Accepts (L : Lexer σ) (closing : Bool) (a c : σ) : Prop :=
  ∃ b, ProgramBody L (CompoundCommand L) a b ∧ L.clear b ∧
    Is L (· = if closing then .op .rparen else .eof) b c

theorem clear_of_newlines {a b : σ} (h : NewlineList L a b) : L.clear b := by
  cases h with
  | one h => obtain ⟨_, ⟨_, h⟩, rfl⟩ := h; exact hL.clear_newline h
  | more _ h => obtain ⟨_, ⟨_, h⟩, rfl⟩ := h; exact hL.clear_newline h

theorem programLoop_sound (n : Nat) (a s : σ) (hn : L.size s < n)
    (hi : (s = a ∧ L.clear a) ∨ ∃ b, Linebreak L a b ∧
      CompleteCommands L (CompoundCommand L) b s ∧ ∃ t s', T L s t s' ∧
        (t = .newline ∨ (atEnd closing t ∧ L.clear s))) :
    (programLoop L (parseCompound L d) closing d n s).wp True fun c =>
      Accepts L closing a c ∧ L.size c ≤ L.size s := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    simp only [programLoop, Res.wp_bind]
    refine Res.wp_mono (skipNL_sound hL d s) fun ⟨nl, s1⟩ ⟨h1, z1, t1, _, ht1, hne⟩ => ?_
    dsimp only at *
    refine Res.wp_mono (next_sound hL d s1) fun ⟨t, s2⟩ ⟨ht, z2, _⟩ => ?_
    dsimp only at *
    have hnl : NewlineList L s s1 ∨ s1 = s := by
      cases nl
      · exact .inr (by simpa using h1)
      · exact .inl (by simpa using h1)
    have hlb : Linebreak L s s1 := by
      rcases hnl with h | rfl
      · exact .some h
      · exact .none
    split
    · next hend =>
      split
      · trivial
      next hc =>
      refine ⟨⟨s1, ?_, ?_, t, ht, ?_⟩, by omega⟩
      · rcases hi with ⟨rfl, _⟩ | ⟨b, hb, hcc, _⟩
        · exact .empty hlb
        · exact .commands hb hcc hlb
      · rcases hnl with h | rfl
        · exact clear_of_newlines hL h
        · rcases hi with ⟨rfl, h⟩ | ⟨_, _, _, u, _, hu, hu' | hu'⟩
          · exact h
          · exact absurd ((T_det hL ht1 hu).1.trans hu') hne
          · exact hu'.2
      · cases closing <;> simp_all [atEnd]
    · next hend =>
      simp only [Res.wp_bind]
      refine Res.wp_mono (lineLoop_sound hL (parseCompound_sound hL d) _ s1 s1
        (Nat.lt_succ_self _) (.inl rfl)) fun s3 ⟨h3, z3, h4⟩ => ?_
      refine Res.wp_mono (ih s3 (by omega) (.inr ?_)) fun _ ⟨h, z⟩ => ⟨h, by omega⟩
      rcases hi with ⟨rfl, _⟩ | ⟨b, hb, hcc, u, _, hu, hu'⟩
      · exact ⟨s1, hlb, .one h3, h4⟩
      · refine ⟨b, hb, .more hcc ?_ h3, h4⟩
        rcases hnl with h | rfl
        · exact h
        · rcases hu' with hu' | hu'
          · exact absurd ((T_det hL ht1 hu).1.trans hu') hne
          · rw [(T_det hL ht hu).1] at hend; exact absurd hu'.1 hend

/-- The parser never faults, and what it accepts is a program. -/
theorem parseProgram_sound (d : Nat) (s : σ) (hs : L.clear s) :
    (parseProgram L closing d s).wp True fun s' => Accepts L closing s s' ∧
      L.size s' ≤ L.size s :=
  programLoop_sound hL _ s s (Nat.lt_succ_self _) (.inl ⟨rfl, hs⟩)

end
end Shluau
