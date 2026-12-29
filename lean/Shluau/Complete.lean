import Shluau.Sound
/-!
# Completeness

The parser never reports a syntax error for something that the grammar derives.
It is a predictive parser, so each lemma has a hypothesis about the token that
follows the construct: `Fol p s` says that the next token at `s` satisfies `p`.
-/

namespace Shluau
open Grammar Parser

variable {σ : Type} {L : Lexer σ} {G : σ → σ → Prop} {C : σ → Res σ} {d : Nat}

/-- The result is `a`, unless the nesting limit was reached. -/
abbrev Cpl {α} (r : Res α) (a : α) : Prop := r.wp False (· = a)

theorem Cpl.bind {α β} {x : Res α} {f : α → Res β} {a : α} {P : β → Prop}
    (h : Cpl x a) (h2 : (f a).wp False P) : (x >>= f).wp False P := by
  simp only [Res.wp_bind]
  exact Res.wp_mono h fun _ e => e ▸ h2

theorem Res.wp_and {α} {E : Prop} {P Q : α → Prop} {x : Res α} (h : x.wp E P)
    (h2 : x.wp True Q) : x.wp E fun a => P a ∧ Q a := by
  cases x <;> first | exact ⟨h, h2⟩ | exact h

/-- Bind, also keeping what soundness says about the intermediate result. -/
theorem Cpl.bindS {α β} {x : Res α} {f : α → Res β} {a : α} {P : β → Prop} {Q : α → Prop}
    (h : Cpl x a) (hs : x.wp True Q) (h2 : Q a → (f a).wp False P) :
    (x >>= f).wp False P := by
  simp only [Res.wp_bind]
  exact Res.wp_mono (Res.wp_and h hs) fun _ ⟨e, q⟩ => by subst e; exact h2 q

def Fol (L : Lexer σ) (p : Tok → Prop) (s : σ) : Prop := ∃ t s', T L s t s' ∧ p t

theorem Fol.imp {p q : Tok → Prop} {s : σ} (h : Fol L p s) (hpq : ∀ t, p t → q t) : Fol L q s :=
  let ⟨t, s', ht, hp⟩ := h; ⟨t, s', ht, hpq t hp⟩

theorem _root_.Shluau.Grammar.Is.fol {p : Tok → Prop} {a b : σ} (h : Is L p a b) : Fol L p a :=
  let ⟨t, ht, hp⟩ := h; ⟨t, b, ht, hp⟩

/-- Right-recursive repetition, the order in which the parser's loops run. -/
inductive Star (R : σ → σ → Prop) : σ → σ → Prop
  | nil {a} : Star R a a
  | cons {a b c} : R a b → Star R b c → Star R a c

theorem Star.snoc {R : σ → σ → Prop} {a b c : σ} (h : Star R a b) (h2 : R b c) : Star R a c := by
  induction h with
  | nil => exact .cons h2 .nil
  | cons h _ ih => exact .cons h (ih h2)

/-! ## Facts about tokens -/

theorem not_assign_of_reserved {t : Tok} (h : t.isReserved) : ¬ t.isAssign := by
  cases t with
  | lit s =>
    have : ∀ s ∈ reservedWords, startsAssign s = false := by decide
    simp only [Tok.isReserved, List.contains_iff_mem] at h
    simp [Tok.isAssign, this s h]
  | _ => simp [Tok.isReserved] at h

theorem reserved_of_opens {t : Tok} (h : t.opensCompound) : t = .op .lparen ∨ t.isReserved := by
  cases t with
  | lit s =>
    have : ∀ s ∈ openingWords, reservedWords.contains s := by decide
    simp only [Tok.opensCompound, List.contains_iff_mem] at h
    exact .inr (this s h)
  | op o => exact .inl (by simpa [Tok.opensCompound] using h)
  | _ => simp [Tok.opensCompound] at h

theorem reserved_of_closing {s : String} (h : closingWords.contains s) :
    (Tok.lit s).isReserved := by
  have : ∀ s ∈ closingWords, reservedWords.contains s := by decide
  exact this s (by simpa using h)

theorem not_ends_of_opens {t : Tok} (h : t.opensCompound) : ¬ t.endsList := by
  cases t with
  | lit s =>
    have : ∀ s ∈ openingWords, closingWords.contains s = false := by decide
    simp only [Tok.opensCompound, List.contains_iff_mem] at h
    simp only [Tok.endsList, this s h]; simp
  | op o => cases o <;> simp_all [Tok.opensCompound, Tok.endsList]
  | _ => simp [Tok.opensCompound] at h

theorem not_assign_of_name {t : Tok} (h : t.isNameTok) : ¬ t.isAssign := by
  cases t with
  | lit s =>
    have key : ∀ l : List Char, (l.all fun c => isAlpha c || isDigit c) → '=' ∉ l := by
      intro l hl hm
      have := List.all_eq_true.mp hl _ hm
      revert this; decide
    simp only [Tok.isNameTok, isName] at h
    simp only [Tok.isAssign, startsAssign]
    cases hs : s.toList with
    | nil => simp
    | cons c cs =>
      rw [hs] at h
      simp only [nameChars, Bool.and_eq_true] at h
      have h1 : '=' ∉ c :: cs := key _ (by simp [h.1, h.2])
      simp only [List.contains_iff_mem, h1, Bool.and_eq_true, false_and, not_false_eq_true]
  | _ => simp [Tok.isNameTok] at h

theorem word_of_name {t : Tok} (h : t.isNameTok) : t.isWord := by
  cases t <;> simp_all [Tok.isNameTok, Tok.isWord]

theorem word_of_assign {t : Tok} (h : t.isAssign) : t.isWord := by
  cases t <;> simp_all [Tok.isAssign, Tok.isWord]

theorem not_redirect_of_word {t : Tok} (h : t.isWord) : ¬ t.startsRedirect := by
  cases t <;> simp_all [Tok.isWord, Tok.startsRedirect, Tok.isRedirectOp]

theorem not_opens_of_word {t : Tok} (h : t.isWord) (hr : ¬ t.isReserved) : ¬ t.opensCompound :=
  fun ho => by
    rcases reserved_of_opens ho with rfl | h'
    · simp [Tok.isWord] at h
    · exact hr h'

theorem not_opens_of_redirect {t : Tok} (h : t.startsRedirect) : ¬ t.opensCompound := by
  cases t with
  | op o => cases o <;> simp_all [Tok.opensCompound, Tok.startsRedirect, Tok.isRedirectOp,
      Tok.redirectOps]
  | _ => simp_all [Tok.opensCompound, Tok.startsRedirect, Tok.isRedirectOp]

/-- Can follow a command. -/
def endCmd (t : Tok) : Prop := ¬ t.startsRedirect ∧ t ≠ .op .lparen
def endPipe (t : Tok) : Prop := endCmd t ∧ t ≠ .op .pipe
def endAndOr (t : Tok) : Prop := endPipe t ∧ t ≠ .op .andIf ∧ t ≠ .op .orIf
/-- Starts a command, and so doesn't end a list. -/
def startsCmd (t : Tok) : Prop := ¬ t.endsList ∧ t ≠ .newline

theorem endAndOr_of_ends {t : Tok} (h : t.endsList) :
    endAndOr t ∧ t ≠ .newline ∧ t ≠ .op .amp ∧ t ≠ .op .semi := by
  cases t with
  | op o => cases o <;> simp_all [Tok.endsList, endAndOr, endPipe, endCmd, Tok.startsRedirect,
      Tok.isRedirectOp, Tok.redirectOps]
  | _ => simp_all [Tok.endsList, endAndOr, endPipe, endCmd, Tok.startsRedirect, Tok.isRedirectOp]

theorem endAndOr_of_sep {t : Tok} (h : t = .newline ∨ t = .op .amp ∨ t = .op .semi) :
    endAndOr t := by
  rcases h with rfl | rfl | rfl <;>
    simp [endAndOr, endPipe, endCmd, Tok.startsRedirect, Tok.isRedirectOp, Tok.redirectOps]

theorem endCmd_of {t : Tok} (h : t = .op .pipe ∨ t = .op .andIf ∨ t = .op .orIf) : endCmd t := by
  rcases h with rfl | rfl | rfl <;>
    simp [endCmd, Tok.startsRedirect, Tok.isRedirectOp, Tok.redirectOps]

theorem startsCmd_of_opens {t : Tok} (h : t.opensCompound) : startsCmd t :=
  ⟨not_ends_of_opens h, by rintro rfl; simp [Tok.opensCompound] at h⟩

theorem startsCmd_of_redirect {t : Tok} (h : t.startsRedirect) : startsCmd t := by
  cases t with
  | op o => cases o <;> simp_all [startsCmd, Tok.endsList, Tok.startsRedirect, Tok.isRedirectOp,
      Tok.redirectOps]
  | _ => simp_all [startsCmd, Tok.endsList, Tok.startsRedirect, Tok.isRedirectOp]

theorem startsCmd_of_word {t : Tok} (h : t.isWord) (hr : ¬ t.isReserved) : startsCmd t := by
  refine ⟨fun he => ?_, by rintro rfl; simp [Tok.isWord] at h⟩
  cases t with
  | lit s => exact hr (reserved_of_closing he)
  | _ => simp_all [Tok.endsList, Tok.isWord]

section
variable (hL : L.Lawful)
include hL

theorem read {s s' : σ} {t : Tok} (h : T L s t s') (d : Nat) : Cpl (L.next d s) (t, s') := by
  obtain ⟨d', h⟩ := h
  rcases hL.agree d h with h | h <;> rw [h] <;> trivial

theorem readPeek {s s' : σ} {t : Tok} (h : T L s t s') (d : Nat) : Cpl (peek L d s) t :=
  (read hL h d).bind rfl

theorem readExpect {p : Tok → Bool} {s s' : σ} (h : Is L (fun t => p t = true) s s') (d : Nat) :
    Cpl (expect L p d s) s' := by
  obtain ⟨t, ht, hp⟩ := h
  exact (read hL ht d).bind (by simp [hp])

theorem readExpectEq {t : Tok} {s s' : σ} (h : Is L (· = t) s s') (d : Nat) :
    Cpl (expect L (· = t) d s) s' :=
  readExpect hL (by simpa using h) d

theorem size_lt_of {s s' : σ} {t : Tok} (h : T L s t s') (ht : t ≠ .eof) :
    L.size s' < L.size s := by
  obtain ⟨d, h⟩ := h
  exact hL.size_lt h ht

omit hL in
theorem star_of_newlines {a b : σ} (h : NewlineList L a b) : Star (Is L (· = .newline)) a b := by
  induction h with
  | one h => exact .cons h .nil
  | more _ h ih => exact ih.snoc h

omit hL in
theorem star_of_linebreak {a b : σ} (h : Linebreak L a b) : Star (Is L (· = .newline)) a b := by
  cases h with
  | none => exact .nil
  | some h => exact star_of_newlines h

theorem skipNL_complete {a b : σ} (h : Linebreak L a b) (hf : Fol L (· ≠ .newline) b) (d : Nat) :
    (skipNL L d a).wp False fun r => r.2 = b ∧ (Fol L (· = .newline) a → r.1 = true) := by
  replace h := star_of_linebreak h
  unfold skipNL
  suffices ∀ n, L.size a < n → (skipNewlines L d n a).wp False fun r =>
      r.2 = b ∧ (Fol L (· = .newline) a → r.1 = true) from this _ (Nat.lt_succ_self _)
  induction h with
  | nil =>
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨t, s', ht, hne⟩ := hf
    refine (read hL ht d).bind ?_
    simp only [hne, ite_false]
    exact ⟨rfl, fun ⟨u, _, hu, h⟩ => absurd ((T_det hL ht hu).1.trans h) hne⟩
  | cons h _ ih =>
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨t, ht, rfl⟩ := h
    have := size_lt_of hL ht (by simp)
    refine (read hL ht d).bind ?_
    simp only [ite_true, Res.wp_bind]
    exact Res.wp_mono (ih hf n (by omega)) fun r h => ⟨h.1, fun _ => rfl⟩

theorem skipNL_bind {β} {a b : σ} {f : Bool × σ → Res β} {P : β → Prop} (h : Linebreak L a b)
    (hf : Fol L (· ≠ .newline) b) (h2 : ∀ x, (f (x, b)).wp False P) :
    (skipNL L d a >>= f).wp False P := by
  simp only [Res.wp_bind]
  exact Res.wp_mono (skipNL_complete hL h hf d) fun ⟨x, r⟩ ⟨h, _⟩ => by
    dsimp only at h; subst h; exact h2 x

/-! ## Redirections and simple commands -/

omit hL in
theorem ioRedirect_first {a b : σ} (h : IoRedirect L a b) : Fol L (·.startsRedirect) a := by
  cases h with
  | plain h => cases h with | mk h ho _ _ => exact ⟨_, _, h, by simp [Tok.startsRedirect, ho]⟩
  | io h _ => obtain ⟨t, h, rfl⟩ := h; exact ⟨_, _, h, by simp [Tok.startsRedirect]⟩

theorem parseRedirect_complete {a b : σ} (h : IoRedirect L a b) (d : Nat) :
    Cpl (parseRedirect L d a) b := by
  unfold parseRedirect
  have ne_io : ∀ {o : Tok}, o.isRedirectOp → o ≠ .io := by
    rintro _ h rfl; simp [Tok.isRedirectOp] at h
  cases h with
  | plain h =>
    cases h with
    | mk h1 ho h2 hw =>
      refine (read hL h1 d).bind ?_
      simp only [ne_io ho, ite_false]
      refine Cpl.bind (a := (_, _)) (by exact rfl) ?_
      refine (read hL h2 d).bind ?_
      simp [hw]
  | io h0 h =>
    obtain ⟨_, h0, rfl⟩ := h0
    cases h with
    | mk h1 ho h2 hw =>
      refine (read hL h0 d).bind ?_
      simp only [ite_true]
      refine (read hL h1 d).bind ?_
      refine (read hL h2 d).bind ?_
      simp [hw]

omit hL in
theorem star_of_redirects {a b : σ} (h : RedirectList L a b) : Star (IoRedirect L) a b := by
  induction h with
  | one h => exact .cons h .nil
  | more _ h ih => exact ih.snoc h

theorem parseRedirects_complete {a b : σ} (h : Star (IoRedirect L) a b)
    (hf : Fol L (¬ ·.startsRedirect) b) (n : Nat) (hn : L.size a < n) :
    Cpl (parseRedirects L d n a) b := by
  induction h generalizing n with
  | nil =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨t, s', ht, hne⟩ := hf
    exact (readPeek hL ht d).bind (by simp [hne])
  | cons h _ ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨t, _, ht, hr⟩ := ioRedirect_first h
    refine (readPeek hL ht d).bind ?_
    rw [ite_eq_left hr]
    exact (parseRedirect_complete hL h d).bindS (parseRedirect_sound hL d _ ht hr)
      fun ⟨_, z⟩ => ih hf n (by omega)

/-- What the loop of `parseSimple` consumes. -/
def Item (L : Lexer σ) (a b : σ) : Prop := IoRedirect L a b ∨ Word L a b

theorem parseSimple_complete {a b : σ} (h : Star (Item L) a b)
    (hf : Fol L (fun t => ¬ t.startsRedirect ∧ ¬ t.isWord) b) (n : Nat) (hn : L.size a < n) :
    Cpl (parseSimple L d n a) b := by
  induction h generalizing n with
  | nil =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨t, s', ht, h1, h2⟩ := hf
    exact (read hL ht d).bind (by simp [h1, h2])
  | cons h _ ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rcases h with h | ⟨t, ht, hw⟩
    · obtain ⟨t, _, ht, hr⟩ := ioRedirect_first h
      refine (read hL ht d).bind ?_
      dsimp only
      rw [ite_eq_left hr]
      exact (parseRedirect_complete hL h d).bindS (parseRedirect_sound hL d _ ht hr)
        fun ⟨_, z⟩ => ih hf n (by omega)
    · have := size_lt_of hL ht (word_ne_eof hw)
      refine (read hL ht d).bind ?_
      dsimp only
      rw [ite_eq_right (not_redirect_of_word hw), ite_eq_left hw]
      exact ih hf n (by omega)

omit hL in
theorem items_of_prefix {a b : σ} (h : CmdPrefix L a b) : Star (Item L) a b := by
  induction h with
  | redirect h => exact .cons (.inl h) .nil
  | assign h => exact .cons (.inr (let ⟨t, ht, h⟩ := h; ⟨t, ht, word_of_assign h⟩)) .nil
  | moreRedirect _ h ih => exact ih.snoc (.inl h)
  | moreAssign _ h ih => exact ih.snoc (.inr (let ⟨t, ht, h⟩ := h; ⟨t, ht, word_of_assign h⟩))

omit hL in
theorem Star.trans {R : σ → σ → Prop} {a b c : σ} (h : Star R a b) (h2 : Star R b c) :
    Star R a c := by
  induction h with
  | nil => exact h2
  | cons h _ ih => exact .cons h (ih h2)

omit hL in
theorem items_of_suffix {a b : σ} (h : CmdSuffix L a b) : Star (Item L) a b := by
  induction h with
  | redirect h => exact .cons (.inl h) .nil
  | word h => exact .cons (.inr h) .nil
  | moreRedirect _ h ih => exact ih.snoc (.inl h)
  | moreWord _ h ih => exact ih.snoc (.inr h)

omit hL in
theorem prefix_first {a b : σ} (h : CmdPrefix L a b) :
    Fol L (fun t => t.startsRedirect ∨ t.isAssign) a := by
  induction h with
  | redirect h => exact (ioRedirect_first h).imp fun _ => .inl
  | assign h => exact h.fol.imp fun _ => .inr
  | moreRedirect _ _ ih => exact ih
  | moreAssign _ _ ih => exact ih

omit hL in
theorem simple_split {a b : σ} (h : SimpleCommand L a b) :
    (∃ m, CmdName L a m ∧ Star (Item L) m b) ∨
    (Fol L (fun t => t.startsRedirect ∨ t.isAssign) a ∧ Star (Item L) a b) := by
  have w : ∀ {x y}, CmdWord L x y → Item L x y := fun ⟨t, ht, h⟩ => .inr ⟨t, ht, h.1⟩
  cases h with
  | prefixWordSuffix h1 h2 h3 =>
    exact .inr ⟨prefix_first h1, ((items_of_prefix h1).snoc (w h2)).trans (items_of_suffix h3)⟩
  | prefixWord h1 h2 => exact .inr ⟨prefix_first h1, (items_of_prefix h1).snoc (w h2)⟩
  | «prefix» h1 => exact .inr ⟨prefix_first h1, items_of_prefix h1⟩
  | nameSuffix h1 h2 => exact .inl ⟨_, h1, items_of_suffix h2⟩
  | name h1 => exact .inl ⟨_, h1, .nil⟩

omit hL in
theorem items_first {a b : σ} (h : Star (Item L) a b) (hf : Fol L endCmd b) :
    Fol L (· ≠ .op .lparen) a := by
  cases h with
  | nil => exact hf.imp fun _ h => h.2
  | cons h _ =>
    rcases h with h | h
    · exact (ioRedirect_first h).imp fun t h e => by
        subst e; simp [Tok.startsRedirect, Tok.isRedirectOp, Tok.redirectOps] at h
    · exact h.fol.imp fun t h e => by subst e; simp [Tok.isWord] at h

/-! ## Commands and lists -/

variable (hG : ∀ {a b}, G a b → Fol L (·.opensCompound) a)
  (hC : ∀ {a b}, CompoundRedirected L G a b → Fol L endCmd b → Cpl (C a) b)
  (hS : ∀ s, Snd L (CompoundRedirected L G) s (C s))

omit hL in
include hG in
theorem redirected_first {a b : σ} (h : CompoundRedirected L G a b) :
    Fol L (·.opensCompound) a := by
  cases h <;> exact hG ‹_›

omit hL in
include hG in
theorem command_first {a b : σ} (h : Command L G a b) : Fol L startsCmd a := by
  cases h with
  | simple h _ =>
    rcases simple_split h with ⟨_, h, _⟩ | ⟨h, _⟩
    · exact h.fol.imp fun t h => startsCmd_of_word h.1 h.2.1
    · refine h.imp fun t h => ?_
      rcases h with h | h
      · exact startsCmd_of_redirect h
      · exact startsCmd_of_word (word_of_assign h) fun hr => not_assign_of_reserved hr h
  | compound h => exact (redirected_first hG h).imp fun _ => startsCmd_of_opens
  | function h =>
    cases h with
    | mk h _ _ _ _ => exact h.fol.imp fun t h => startsCmd_of_word (word_of_name h.1) h.2

include hG hC

theorem parseCommand_complete {a b : σ} (h : Command L G a b) (hf : Fol L endCmd b) :
    Cpl (parseCommand L C d a) b := by
  unfold parseCommand
  cases h with
  | compound h =>
    obtain ⟨t, s', ht, ho⟩ := redirected_first hG h
    refine (read hL ht d).bind ?_
    dsimp only
    rw [ite_eq_left ho]
    exact hC h hf
  | function h =>
    cases h with
    | mk h1 h2 h3 h4 h5 =>
      obtain ⟨t, ht, hn, hr⟩ := h1
      have hw := word_of_name hn
      refine (read hL ht d).bind ?_
      dsimp only
      rw [ite_eq_right (not_opens_of_word hw hr), ite_eq_right (by simp [hw, hr]),
        ite_eq_left ⟨hw, not_assign_of_name hn⟩]
      obtain ⟨u, hu, hu'⟩ := h2
      refine (readPeek hL hu d).bind ?_
      rw [ite_eq_left hu']
      unfold parseFunction
      rw [ite_eq_right (by simp [hn])]
      refine (readExpectEq hL ⟨u, hu, hu'⟩ d).bind ?_
      refine (readExpectEq hL h3 d).bind ?_
      have hfirst := redirected_first hG h5
      refine skipNL_bind hL h4 (hfirst.imp fun _ h => (startsCmd_of_opens h).2) fun _ => ?_
      obtain ⟨v, _, hv, ho⟩ := hfirst
      refine (readPeek hL hv d).bind ?_
      rw [ite_eq_left ho]
      exact hC h5 hf
  | simple h hnw =>
    have hf' : Fol L (fun t => ¬ t.startsRedirect ∧ ¬ t.isWord) b :=
      let ⟨t, s', ht, h⟩ := hf
      let ⟨u, hu, hnw⟩ := hnw
      ⟨t, s', ht, h.1, by rwa [(T_det hL ht hu).1]⟩
    rcases simple_split h with ⟨m, ⟨t, ht, hw, hr, ha⟩, h2⟩ | ⟨⟨t, _, ht, h1⟩, h2⟩
    · refine (read hL ht d).bind ?_
      dsimp only
      rw [ite_eq_right (not_opens_of_word hw hr), ite_eq_right (by simp [hw, hr]),
        ite_eq_left ⟨hw, ha⟩]
      obtain ⟨u, _, hu, hu'⟩ := items_first h2 hf
      refine (readPeek hL hu d).bind ?_
      rw [ite_eq_right hu']
      exact parseSimple_complete hL h2 hf' _ (Nat.lt_succ_self _)
    · refine (read hL ht d).bind ?_
      dsimp only
      have h3 : ¬ t.opensCompound := by
        rcases h1 with h | h
        · exact not_opens_of_redirect h
        · exact not_opens_of_word (word_of_assign h) fun hr => not_assign_of_reserved hr h
      have h4 : ¬ (¬ t.startsRedirect ∧ (¬ t.isWord ∨ t.isReserved)) := by
        rintro ⟨h5, h6⟩
        have h := h1.resolve_left h5
        rcases h6 with h6 | h6
        · exact h6 (word_of_assign h)
        · exact not_assign_of_reserved h6 h
      have h5 : ¬ (t.isWord ∧ ¬ t.isAssign) := by
        rintro ⟨h5, h6⟩
        exact not_redirect_of_word h5 (h1.resolve_right h6)
      rw [ite_eq_right h3, ite_eq_right h4, ite_eq_right h5]
      exact parseSimple_complete hL h2 hf' _ (Nat.lt_succ_self _)

def PipeStep (L : Lexer σ) (G : σ → σ → Prop) (a e : σ) : Prop :=
  ∃ b c, O L .pipe a b ∧ Linebreak L b c ∧ Command L G c e

omit hL hG hC in
theorem pipe_split {a b : σ} (h : PipeSequence L G a b) :
    ∃ m, Command L G a m ∧ Star (PipeStep L G) m b := by
  induction h with
  | one h => exact ⟨_, h, .nil⟩
  | more _ h1 h2 h3 ih => obtain ⟨m, h, hs⟩ := ih; exact ⟨m, h, hs.snoc ⟨_, _, h1, h2, h3⟩⟩

omit hL hG hC in
theorem pipe_mid {a b : σ} (h : Star (PipeStep L G) a b) (hf : Fol L endPipe b) :
    Fol L endCmd a := by
  cases h with
  | nil => exact hf.imp fun _ h => h.1
  | cons h _ =>
    obtain ⟨_, _, h, _⟩ := h
    exact h.fol.imp fun _ h => endCmd_of (.inl h)

include hS

theorem pipeLoop_complete {a b : σ} (h : Star (PipeStep L G) a b) (hf : Fol L endPipe b)
    (n : Nat) (hn : L.size a < n) : Cpl (pipeLoop L C d n a) b := by
  induction h generalizing n with
  | nil =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨t, s', ht, h1⟩ := hf
    exact (read hL ht d).bind (by simp [h1.2])
  | cons h hrest ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨s1, s2, ⟨t, ht, rfl⟩, h2, h3⟩ := h
    have z1 := size_lt_of hL ht (by simp)
    refine (read hL ht d).bind ?_
    simp only [ite_true]
    simp only [Res.wp_bind]
    refine Res.wp_mono (Res.wp_and (skipNL_complete hL h2
      ((command_first hG h3).imp fun _ h => h.2) d) (skipNL_linebreak hL d s1))
      fun ⟨_, r⟩ ⟨⟨h, _⟩, _, z2⟩ => ?_
    dsimp only at *
    subst h
    exact Res.wp_mono (Res.wp_and (parseCommand_complete hL hG hC (d := d) h3 (pipe_mid hrest hf))
      (parseCommand_sound hL hS r)) fun _ ⟨h, _, z3⟩ => by
        subst h; exact ih hf n (by omega)

omit hL hC hS in
theorem pipeline_first {a b : σ} (h : Pipeline L G a b) : Fol L startsCmd a := by
  cases h with
  | plain h => obtain ⟨_, h, _⟩ := pipe_split h; exact command_first hG h
  | bang h _ =>
    exact h.fol.imp fun t h => by
      subst h; exact ⟨by decide, by simp⟩

theorem parsePipeline_complete {a b : σ} (h : Pipeline L G a b) (hf : Fol L endPipe b) :
    Cpl (parsePipeline L C d a) b := by
  unfold parsePipeline
  cases h with
  | plain h =>
    obtain ⟨m, h1, h2⟩ := pipe_split h
    have hnb : Fol L (· ≠ .lit "!") a := by
      cases h1 with
      | simple h _ =>
        rcases simple_split h with ⟨_, h, _⟩ | ⟨h, _⟩
        · exact h.fol.imp fun t h e => by subst e; exact h.2.1 (by decide)
        · exact h.imp fun t h e => by subst e; revert h; decide
      | compound h =>
        exact (redirected_first hG h).imp fun t h e => by
          subst e; revert h; decide
      | function h =>
        cases h with
        | mk h _ _ _ _ => exact h.fol.imp fun t h e => by subst e; exact h.2 (by decide)
    obtain ⟨t, s', ht, hne⟩ := hnb
    refine (read hL ht d).bind ?_
    simp only [hne, ite_false]
    exact (parseCommand_complete hL hG hC h1 (pipe_mid h2 hf)).bind
      (pipeLoop_complete hL hG hC hS h2 hf _ (Nat.lt_succ_self _))
  | bang h0 h =>
    obtain ⟨m, h1, h2⟩ := pipe_split h
    obtain ⟨t, ht, rfl⟩ := h0
    refine (read hL ht d).bind ?_
    simp only [ite_true]
    exact (parseCommand_complete hL hG hC h1 (pipe_mid h2 hf)).bind
      (pipeLoop_complete hL hG hC hS h2 hf _ (Nat.lt_succ_self _))

def AndOrStep (L : Lexer σ) (G : σ → σ → Prop) (a e : σ) : Prop :=
  ∃ b c, Is L (fun t => t = .op .andIf ∨ t = .op .orIf) a b ∧ Linebreak L b c ∧ Pipeline L G c e

omit hL hG hC hS in
theorem andOr_split {a b : σ} (h : AndOr L G a b) :
    ∃ m, Pipeline L G a m ∧ Star (AndOrStep L G) m b := by
  induction h with
  | one h => exact ⟨_, h, .nil⟩
  | and _ h1 h2 h3 ih =>
    obtain ⟨m, h, hs⟩ := ih
    exact ⟨m, h, hs.snoc ⟨_, _, (let ⟨t, ht, h⟩ := h1; ⟨t, ht, .inl h⟩), h2, h3⟩⟩
  | or _ h1 h2 h3 ih =>
    obtain ⟨m, h, hs⟩ := ih
    exact ⟨m, h, hs.snoc ⟨_, _, (let ⟨t, ht, h⟩ := h1; ⟨t, ht, .inr h⟩), h2, h3⟩⟩

omit hL hG hC hS in
theorem andOr_mid {a b : σ} (h : Star (AndOrStep L G) a b) (hf : Fol L endAndOr b) :
    Fol L endPipe a := by
  cases h with
  | nil => exact hf.imp fun _ h => h.1
  | cons h _ =>
    obtain ⟨_, _, h, _⟩ := h
    exact h.fol.imp fun t h => ⟨endCmd_of (.inr h), by rintro rfl; simp at h⟩

theorem andOrLoop_complete {a b : σ} (h : Star (AndOrStep L G) a b) (hf : Fol L endAndOr b)
    (n : Nat) (hn : L.size a < n) : Cpl (andOrLoop L C d n a) b := by
  induction h generalizing n with
  | nil =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨t, s', ht, h1⟩ := hf
    exact (read hL ht d).bind (by simp [h1.2])
  | cons h hrest ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨s1, s2, ⟨t, ht, htt⟩, h2, h3⟩ := h
    have z1 := size_lt_of hL ht (by rintro rfl; simp at htt)
    refine (read hL ht d).bind ?_
    dsimp only
    rw [ite_eq_left htt]
    simp only [Res.wp_bind]
    refine Res.wp_mono (Res.wp_and (skipNL_complete hL h2
      ((pipeline_first hG h3).imp fun _ h => h.2) d) (skipNL_linebreak hL d s1))
      fun ⟨_, r⟩ ⟨⟨h, _⟩, _, z2⟩ => ?_
    dsimp only at *
    subst h
    exact Res.wp_mono (Res.wp_and
      (parsePipeline_complete hL hG hC hS (d := d) h3 (andOr_mid hrest hf))
      (parsePipeline_sound hL hS r)) fun _ ⟨h, _, z3⟩ => by
        subst h; exact ih hf n (by omega)

theorem parseAndOr_complete {a b : σ} (h : AndOr L G a b) (hf : Fol L endAndOr b) :
    Cpl (parseAndOr L C d a) b := by
  obtain ⟨m, h1, h2⟩ := andOr_split h
  exact (parsePipeline_complete hL hG hC hS h1 (andOr_mid h2 hf)).bind
    (andOrLoop_complete hL hG hC hS h2 hf _ (Nat.lt_succ_self _))

omit hL hC hS in
theorem andOr_first {a b : σ} (h : AndOr L G a b) : Fol L startsCmd a := by
  obtain ⟨_, h, _⟩ := andOr_split h
  exact pipeline_first hG h

omit hG hC hS in
theorem parseSeparator_none {a : σ} (hf : Fol L (fun t => t ≠ .op .amp ∧ t ≠ .op .semi) a)
    (d : Nat) : Cpl (parseSeparator L d a) (false, a) := by
  obtain ⟨t, _, ht, h⟩ := hf
  exact (read hL ht d).bind (by simp [h])

omit hG hC hS in
theorem parseSeparator_op {a b : σ} (h : SeparatorOp L a b) (d : Nat) :
    Cpl (parseSeparator L d a) (true, b) := by
  cases h <;> next h =>
    obtain ⟨t, ht, rfl⟩ := h
    exact (read hL ht d).bind (by simp)

omit hL hG hC hS in
theorem linebreak_peek {a b : σ} {p : Tok → Prop} (h : Linebreak L a b) (hf : Fol L p b) :
    Fol L (fun t => t = .newline ∨ p t) a := by
  cases h with
  | none => exact hf.imp fun _ => .inr
  | some h => obtain ⟨c, h⟩ := h.first; exact h.fol.imp fun _ => .inl

omit hG hC hS in
theorem separator_complete {a b : σ} (h : Separator L a b) (hf : Fol L (· ≠ .newline) b)
    (d : Nat) : ∃ sep c, Cpl (parseSeparator L d a) (sep, c) ∧
      Fol L (fun t => sep = true ∨ t = .newline) c ∧ Linebreak L c b := by
  cases h with
  | op h1 h2 =>
    exact ⟨true, _, parseSeparator_op hL h1 d, (linebreak_peek h2 hf).imp fun _ _ => .inl rfl, h2⟩
  | newlines h =>
    obtain ⟨c, h1⟩ := h.first
    exact ⟨false, _, parseSeparator_none hL (h1.fol.imp fun t h => by subst h; simp) d,
      h1.fol.imp fun _ => .inr, .some h⟩

omit hL hG hC hS in
theorem separator_first {a b : σ} (h : Separator L a b) : Fol L endAndOr a := by
  cases h with
  | op h _ =>
    cases h with
    | amp h => exact h.fol.imp fun _ h => endAndOr_of_sep (.inr (.inl h))
    | semi h => exact h.fol.imp fun _ h => endAndOr_of_sep (.inr (.inr h))
  | newlines h => obtain ⟨c, h⟩ := h.first; exact h.fol.imp fun _ h => endAndOr_of_sep (.inl h)

def TermStep (L : Lexer σ) (G : σ → σ → Prop) (a c : σ) : Prop :=
  ∃ b, Separator L a b ∧ AndOr L G b c

omit hL hG hC hS in
theorem term_split {a b : σ} (h : Term L G a b) :
    ∃ m, AndOr L G a m ∧ Star (TermStep L G) m b := by
  induction h with
  | one h => exact ⟨_, h, .nil⟩
  | more _ h1 h2 ih => obtain ⟨m, h, hs⟩ := ih; exact ⟨m, h, hs.snoc ⟨_, h1, h2⟩⟩

theorem listLoop_complete {a m m' b : σ} (h1 : AndOr L G a m) (h2 : Star (TermStep L G) m m')
    (h3 : m' = b ∨ Separator L m' b) (hf : Fol L (·.endsList) b) (n : Nat) (hn : L.size a < n) :
    Cpl (listLoop L C d n a) b := by
  induction h2 generalizing a n with
  | nil =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨t, _, ht, he⟩ := hf
    obtain ⟨e1, e2, e3, e4⟩ := endAndOr_of_ends he
    rcases h3 with rfl | h3
    · refine (parseAndOr_complete hL hG hC hS h1 ⟨t, _, ht, e1⟩).bind ?_
      refine (parseSeparator_none hL ⟨t, _, ht, e3, e4⟩ d).bind ?_
      refine (readPeek hL ht d).bind ?_
      simp [e2]
    · refine (parseAndOr_complete hL hG hC hS h1 (separator_first h3)).bind ?_
      obtain ⟨sep, c, k1, ⟨u, _, hu, k2⟩, k3⟩ := separator_complete hL h3 ⟨t, _, ht, e2⟩ d
      refine k1.bind ?_
      refine (readPeek hL hu d).bind ?_
      rw [ite_eq_left k2]
      refine skipNL_bind hL k3 ⟨t, _, ht, e2⟩ fun _ => ?_
      refine (readPeek hL ht d).bind ?_
      rw [ite_eq_left he]; rfl
  | cons h hrest ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨z, hz, h⟩ := h
    obtain ⟨t, _, ht, e1, e2⟩ := andOr_first hG h
    refine (parseAndOr_complete hL hG hC hS h1 (separator_first hz)).bindS
      (parseAndOr_sound hL hS a) fun ⟨_, z1⟩ => ?_
    obtain ⟨sep, c, k1, ⟨u, _, hu, k2⟩, k3⟩ := separator_complete hL hz ⟨t, _, ht, e2⟩ d
    refine k1.bindS (parseSeparator_sound hL d _) fun ⟨_, z2⟩ => ?_
    refine (readPeek hL hu d).bind ?_
    rw [ite_eq_left k2]
    simp only [Res.wp_bind]
    refine Res.wp_mono (Res.wp_and (skipNL_complete hL k3 ⟨t, _, ht, e2⟩ d)
      (skipNL_linebreak hL d c)) fun ⟨_, r⟩ ⟨⟨h, _⟩, _, z3⟩ => ?_
    dsimp only at *
    subst h
    refine Res.wp_mono (readPeek hL ht d) fun _ e => ?_
    subst e
    rw [ite_eq_right e1]
    exact ih h h3 n (by omega)

omit hL hG hC hS in
theorem list_split {a b : σ} (h : CompoundList L G a b) :
    ∃ a' m m', Linebreak L a a' ∧ AndOr L G a' m ∧ Star (TermStep L G) m m' ∧
      (m' = b ∨ Separator L m' b) := by
  cases h with
  | plain h1 h2 => obtain ⟨m, h, hs⟩ := term_split h2; exact ⟨_, m, _, h1, h, hs, .inl rfl⟩
  | separated h1 h2 h3 =>
    obtain ⟨m, h, hs⟩ := term_split h2; exact ⟨_, m, _, h1, h, hs, .inr h3⟩

theorem parseList_complete {a b : σ} (h : CompoundList L G a b) (hf : Fol L (·.endsList) b) :
    Cpl (parseList L C d a) b := by
  obtain ⟨a', m, m', h1, h2, h3, h4⟩ := list_split h
  refine skipNL_bind hL h1 ((andOr_first hG h2).imp fun _ h => h.2) fun _ => ?_
  exact listLoop_complete hL hG hC hS h2 h3 h4 hf _ (Nat.lt_succ_self _)

/-- A list followed by a token `t` that closes it. -/
theorem list_then {a b c : σ} {t : Tok} (h : CompoundList L G a b) (ht : t.endsList)
    (h2 : Is L (· = t) b c) : Cpl (parseList L C d a) b :=
  parseList_complete hL hG hC hS h (h2.fol.imp fun _ e => e ▸ ht)

/-! ## Compound commands -/

theorem parseDoGroup_complete {a b : σ} (h : DoGroup L G a b) :
    Cpl (parseDoGroup L C d a) b := by
  cases h with
  | mk h1 h2 h3 =>
    exact (readExpectEq hL h1 d).bind <| (list_then hL hG hC hS h2 (by decide) h3).bind
      (readExpectEq hL h3 d)

theorem parseIf_complete {b c e f g s : σ} (h1 : CompoundList L G b c)
    (h2 : Reserved L "then" c s) (h3 : CompoundList L G s e) (h4 : e = f ∨ ElsePart L G e f)
    (h5 : Reserved L "fi" f g) (n : Nat) (hn : L.size b < n) :
    Cpl (parseIf L C d n b) g := by
  have start : ∀ {b c s e : σ} {n P}, CompoundList L G b c → Reserved L "then" c s →
      CompoundList L G s e → Fol L (·.endsList) e → (∀ {x : σ}, L.size e < L.size b →
        (do let (t, s') ← L.next d e
            if t = .lit "elif" then parseIf L C d n s'
            else if t = .lit "else" then
              let s ← parseList L C d s'
              expect L (· = .lit "fi") d s
            else if t = .lit "fi" then return s'
            else .syntaxError : Res σ).wp False P) → (parseIf L C d (n + 1) b).wp False P := by
    intro b c s e n P h1 h2 h3 hf hk
    simp only [parseIf]
    refine (list_then hL hG hC hS h1 (by decide) h2).bindS (parseList_sound hL hS b)
      fun ⟨_, z1⟩ => ?_
    refine (readExpectEq hL h2 d).bindS (expect_eq_sound hL (by simp) d c) fun ⟨_, z2⟩ => ?_
    refine (parseList_complete hL hG hC hS h3 hf).bindS (parseList_sound hL hS s)
      fun ⟨_, z3⟩ => ?_
    exact hk (x := b) (by omega)
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rcases h4 with rfl | h4
  · refine start h1 h2 h3 (h5.fol.imp fun _ e => by subst e; decide) fun _ => ?_
    obtain ⟨t, ht, rfl⟩ := h5
    exact (read hL ht d).bind (by simp)
  induction h4 generalizing b c s n with
  | elif k1 k2 k3 k4 =>
    refine start h1 h2 h3 (k1.fol.imp fun _ e => by subst e; decide) fun z => ?_
    obtain ⟨t, ht, rfl⟩ := k1
    have z2 := size_lt_of hL ht (by simp)
    refine (read hL ht d).bind ?_
    simp only [ite_true]
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine start k2 k3 k4 (h5.fol.imp fun _ e => by subst e; decide) fun _ => ?_
    obtain ⟨t, ht, rfl⟩ := h5
    exact (read hL ht d).bind (by simp)
  | elifMore k1 k2 k3 k4 hrest ih =>
    have hf : Fol L (·.endsList) _ := k1.fol.imp fun _ e => by subst e; decide
    refine start h1 h2 h3 hf fun z => ?_
    obtain ⟨t, ht, rfl⟩ := k1
    have z2 := size_lt_of hL ht (by simp)
    refine (read hL ht d).bind ?_
    simp only [ite_true]
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact ih k2 k3 k4 h5 n (by omega)
  | «else» k1 k2 =>
    refine start h1 h2 h3 (k1.fol.imp fun _ e => by subst e; decide) fun _ => ?_
    obtain ⟨t, ht, rfl⟩ := k1
    refine (read hL ht d).bind ?_
    simp only [ite_true, Tok.lit.injEq, String.reduceEq, ite_false]
    exact (list_then hL hG hC hS k2 (by decide) h5).bind (readExpectEq hL h5 d)

omit hL hG hC hS in
theorem star_of_words {a b : σ} (h : Wordlist L a b) : Star (Word L) a b := by
  induction h with
  | one h => exact .cons h .nil
  | more _ h ih => exact ih.snoc h

omit hG hC hS in
theorem wordsLoop_complete {a b : σ} (h : Star (Word L) a b) (hf : Fol L (¬ ·.isWord) b)
    (n : Nat) (hn : L.size a < n) : Cpl (wordsLoop L d n a) b := by
  induction h generalizing n with
  | nil =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨t, s', ht, h1⟩ := hf
    exact (read hL ht d).bind (by simp [h1])
  | cons h _ ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨t, ht, hw⟩ := h
    have := size_lt_of hL ht (word_ne_eof hw)
    refine (read hL ht d).bind ?_
    simp only [hw, ite_true]
    exact ih hf n (by omega)

omit hL hG hC hS in
theorem seq_peek {a b : σ} (h : SequentialSep L a b) : ∃ t s, T L a t s := by
  cases h with
  | semi h _ => obtain ⟨t, h, _⟩ := h; exact ⟨t, _, h⟩
  | newlines h => obtain ⟨_, t, h, _⟩ := h.first; exact ⟨t, _, h⟩

omit hL hG hC hS in
theorem words_peek {a b : σ} (h : Wordlist L a b) : ∃ t s, T L a t s ∧ t.isWord := by
  induction h with
  | one h => obtain ⟨t, h, hw⟩ := h; exact ⟨t, _, h, hw⟩
  | more _ _ ih => exact ih

theorem parseFor_complete {a z b : σ} (h : ForClause L G z b) (h0 : Reserved L "for" z a) :
    Cpl (parseFor L C d a) b := by
  have go : ∀ {z b : σ}, DoGroup L G z b → Fol L (· = .lit "do") z := by
    intro z b h; cases h with | mk h _ _ => exact h.fol
  have afterIn : ∀ {a b c e : σ}, Star (Word L) a b → SequentialSep L b c → DoGroup L G c e →
      (do let s ← wordsLoop L d (L.size a + 1) a
          let (t, s1) ← L.next d s
          let s := if t = .op .semi then s1 else s
          let (skipped, s) ← skipNL L d s
          if ¬ skipped ∧ t ≠ .op .semi then .syntaxError else
          parseDoGroup L C d s : Res σ).wp False (· = e) := by
    intro a b c e h1 h2 h3
    have hne : Fol L (· ≠ .newline) c := (go h3).imp fun _ e => by subst e; simp
    cases h2 with
    | semi h2 h4 =>
      refine (wordsLoop_complete hL h1 (h2.fol.imp fun _ e => by subst e; decide) _
        (Nat.lt_succ_self _)).bind ?_
      obtain ⟨t, ht, rfl⟩ := h2
      refine (read hL ht d).bind ?_
      simp only [ite_true]
      refine skipNL_bind hL h4 hne fun _ => ?_
      simp only [ne_eq, not_true, and_false, ite_false]
      exact parseDoGroup_complete hL hG hC hS h3
    | newlines h2 =>
      obtain ⟨c', t, ht, rfl⟩ := h2.first
      refine (wordsLoop_complete hL h1 ⟨_, _, ht, by decide⟩ _ (Nat.lt_succ_self _)).bind ?_
      refine (read hL ht d).bind ?_
      simp only [reduceCtorEq, ite_false, Res.wp_bind]
      refine Res.wp_mono (skipNL_complete hL (.some h2) hne d) fun ⟨x, r⟩ ⟨h5, h6⟩ => ?_
      dsimp only at *
      subst h5
      simp only [h6 ⟨_, _, ht, rfl⟩, not_true, false_and, ite_false]
      exact parseDoGroup_complete hL hG hC hS h3
  have hdet : ∀ {x y : σ}, Reserved L "for" x y → Reserved L "for" x a → y = a :=
    fun ⟨_, h, _⟩ ⟨_, h', _⟩ => (T_det hL h h').2
  unfold parseFor
  cases h with
  | bare k0 k1 k2 =>
    obtain rfl := hdet k0 h0
    refine (readExpect hL k1 d).bind ?_
    obtain ⟨t, _, ht, rfl⟩ := go k2
    refine (read hL ht d).bind ?_
    simp only [reduceCtorEq, and_false, ite_false]
    refine skipNL_bind hL .none ⟨_, _, ht, by simp⟩ fun _ => ?_
    refine (read hL ht d).bind ?_
    simp only [Tok.lit.injEq, String.reduceEq, ite_false]
    exact parseDoGroup_complete hL hG hC hS k2
  | linebreak hr k0 k1 k2 k3 =>
    obtain rfl := hdet k0 h0
    refine (readExpect hL k1 d).bind ?_
    obtain ⟨t, _, ht, _⟩ := linebreak_peek k2 (go k3)
    refine (read hL ht d).bind ?_
    simp only [hr, Bool.false_eq_true, false_and, ite_false]
    obtain ⟨u, _, hu, rfl⟩ := go k3
    refine skipNL_bind hL k2 ⟨_, _, hu, by simp⟩ fun _ => ?_
    refine (read hL hu d).bind ?_
    simp only [Tok.lit.injEq, String.reduceEq, ite_false]
    exact parseDoGroup_complete hL hG hC hS k3
  | sep hr k0 k1 k2 k3 =>
    obtain rfl := hdet k0 h0
    refine (readExpect hL k1 d).bind ?_
    obtain ⟨u, _, hu, rfl⟩ := go k3
    cases k2 with
    | semi k2 k4 =>
      obtain ⟨t, ht, rfl⟩ := k2
      refine (read hL ht d).bind ?_
      simp only [hr, true_and, ite_true]
      exact skipNL_bind hL k4 ⟨_, _, hu, by simp⟩ fun _ =>
        parseDoGroup_complete hL hG hC hS k3
    | newlines k2 =>
      obtain ⟨_, t, ht, rfl⟩ := k2.first
      refine (read hL ht d).bind ?_
      simp only [reduceCtorEq, and_false, ite_false]
      refine skipNL_bind hL (.some k2) ⟨_, _, hu, by simp⟩ fun _ => ?_
      refine (read hL hu d).bind ?_
      simp only [Tok.lit.injEq, String.reduceEq, ite_false]
      exact parseDoGroup_complete hL hG hC hS k3
  | inEmpty hr k0 k1 k2 k3 k4 k5 =>
    obtain rfl := hdet k0 h0
    refine (readExpect hL k1 d).bind ?_
    obtain ⟨t, _, ht, h⟩ := linebreak_peek k2 k3.fol
    refine (read hL ht d).bind ?_
    dsimp only
    rw [ite_eq_right (by rintro ⟨_, rfl⟩; simp at h)]
    refine skipNL_bind hL k2 (k3.fol.imp fun _ e => by subst e; simp) fun _ => ?_
    obtain ⟨u, hu, rfl⟩ := k3
    refine (read hL hu d).bind ?_
    simp only [ite_true]
    obtain ⟨w, _, hw⟩ := seq_peek k4
    refine (readPeek hL hw d).bind ?_
    simp only [hr, not_true, and_false, ite_false]
    exact afterIn .nil k4 k5
  | inWords k0 k1 k2 k3 kw k4 k5 =>
    obtain rfl := hdet k0 h0
    refine (readExpect hL k1 d).bind ?_
    obtain ⟨t, _, ht, h⟩ := linebreak_peek k2 k3.fol
    refine (read hL ht d).bind ?_
    dsimp only
    rw [ite_eq_right (by rintro ⟨_, rfl⟩; simp at h)]
    refine skipNL_bind hL k2 (k3.fol.imp fun _ e => by subst e; simp) fun _ => ?_
    obtain ⟨u, hu, rfl⟩ := k3
    refine (read hL hu d).bind ?_
    simp only [ite_true]
    have hs := star_of_words kw
    obtain ⟨w, _, hw, hword⟩ := words_peek kw
    refine (readPeek hL hw d).bind ?_
    simp only [hword, not_true, false_and, ite_false]
    exact afterIn hs k4 k5

def PatStep (L : Lexer σ) (a c : σ) : Prop := ∃ b, O L .pipe a b ∧ Word L b c

omit hL hG hC hS in
theorem pattern_split {a b : σ} (h : PatternList L a b) :
    ∃ m, (Is L (fun t => t.isWord ∧ t ≠ .lit "esac") a m ∨
      ∃ k, O L .lparen a k ∧
        Is L (fun t => t.isWord ∧ (t = .lit "esac" → L.rules.parenthesizedEsac)) k m) ∧ Star (PatStep L) m b := by
  induction h with
  | one h => exact ⟨_, .inl h, .nil⟩
  | paren h1 h2 => exact ⟨_, .inr ⟨_, h1, h2⟩, .nil⟩
  | more _ h1 h2 ih => obtain ⟨m, h, hs⟩ := ih; exact ⟨m, h, hs.snoc ⟨_, h1, h2⟩⟩

omit hL hG hC hS in
theorem pattern_first {a b : σ} (h : PatternList L a b) :
    Fol L (fun t => t ≠ .lit "esac" ∧ t ≠ .eof ∧ t ≠ .newline) a := by
  obtain ⟨_, h | ⟨_, h, _⟩, _⟩ := pattern_split h
  · exact h.fol.imp fun t h =>
      ⟨h.2, word_ne_eof h.1, by rintro rfl; simp [Tok.isWord] at h⟩
  · exact h.fol.imp fun t h => by subst h; simp

omit hG hC hS in
theorem patternLoop_complete {a b : σ} (h : Star (PatStep L) a b) (hf : Fol L (· ≠ .op .pipe) b)
    (n : Nat) (hn : L.size a < n) : Cpl (patternLoop L d n a) b := by
  induction h generalizing n with
  | nil =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨t, s', ht, h1⟩ := hf
    exact (read hL ht d).bind (by simp [h1])
  | cons h _ ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨_, ⟨t, ht, rfl⟩, h2⟩ := h
    have := size_lt_of hL ht (by simp)
    refine (read hL ht d).bind ?_
    simp only [ite_true]
    exact (readExpect hL h2 d).bindS (expect_sound hL (by rfl) d _) fun ⟨_, z⟩ =>
      ih hf n (by omega)

/-- The common part of the four forms of a case item. -/
theorem caseItem_core {a b c m e : σ} (h1 : PatternList L a b) (h2 : O L .rparen b c)
    (h3 : Linebreak L c m ∨ CompoundList L G c m) (hm : Fol L (·.endsList) m)
    (h4 : ∀ x, (do let (t, s') ← L.next d m
                   if t = .op .semiAnd ∨ t = .op .dsemi then
                     let (_, s) ← skipNL L d s'
                     return s
                   else if L.rules.optionalLastTerminator ∧ t = .lit "esac" then
                     let (_, s) ← skipNL L d x
                     return s
                   else .syntaxError : Res σ).wp False (· = e) ∨ x ≠ m) :
    Cpl (parseCaseItem L C d a) e := by
  unfold parseCaseItem
  obtain ⟨p, hp, hs⟩ := pattern_split h1
  have rest : (do let s ← patternLoop L d (L.size p + 1) p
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
                  else .syntaxError : Res σ).wp False (· = e) := by
    refine (patternLoop_complete hL hs (h2.fol.imp fun _ h => by subst h; simp) _
      (Nat.lt_succ_self _)).bind ?_
    refine (readExpectEq hL h2 d).bind ?_
    have h4 := (h4 m).resolve_right (by simp)
    rcases h3 with h3 | h3
    · refine skipNL_bind hL h3 (hm.imp fun _ h => (endAndOr_of_ends h).2.1) fun _ => ?_
      obtain ⟨t, _, ht, he⟩ := hm
      refine (readPeek hL ht d).bind ?_
      rw [ite_eq_left he]
      exact Cpl.bind (a := m) (by exact rfl) h4
    · obtain ⟨c', x, y, k1, k2, k3, k4⟩ := list_split h3
      have hfirst := andOr_first hG k2
      refine skipNL_bind hL k1 (hfirst.imp fun _ h => h.2) fun _ => ?_
      obtain ⟨t, _, ht, he, hne⟩ := hfirst
      refine (readPeek hL ht d).bind ?_
      rw [ite_eq_right he]
      refine Cpl.bind (a := m) ?_ h4
      refine skipNL_bind hL .none ⟨t, _, ht, hne⟩ fun _ => ?_
      exact listLoop_complete hL hG hC hS k2 k3 k4 hm _ (Nat.lt_succ_self _)
  rcases hp with ⟨t, ht, hw, hne⟩ | ⟨k, ⟨t, ht, rfl⟩, u, hu, hw, he⟩
  · refine (read hL ht d).bind ?_
    dsimp only
    rw [ite_eq_right (by rintro rfl; simp [Tok.isWord] at hw)]
    exact (readExpect hL ⟨t, ht, hw⟩ d).bind rest
  · refine (read hL ht d).bind ?_
    simp only [ite_true]
    refine (readExpect hL ⟨u, hu, ?_⟩ d).bind rest
    simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne]
    refine ⟨hw, ?_⟩
    by_cases h : u = .lit "esac"
    · exact .inr (he h)
    · exact .inl h

theorem caseItem_complete {a b : σ} (h : CaseItem L G a b) (hf : Fol L (· ≠ .newline) b) :
    Cpl (parseCaseItem L C d a) b := by
  have fin : ∀ {m : σ}, CaseEnd L m b → Fol L (·.endsList) m ∧ ∀ x,
      (do let (t, s') ← L.next d m
          if t = .op .semiAnd ∨ t = .op .dsemi then
            let (_, s) ← skipNL L d s'
            return s
          else if L.rules.optionalLastTerminator ∧ t = .lit "esac" then
            let (_, s) ← skipNL L d x
            return s
          else .syntaxError : Res σ).wp False (· = b) ∨ x ≠ m := by
    intro m h
    cases h <;> next h1 h2 =>
      obtain ⟨t, ht, rfl⟩ := h1
      refine ⟨⟨_, _, ht, by decide⟩, fun x => .inl ?_⟩
      refine (read hL ht d).bind ?_
      simp only [true_or, or_true, ite_true]
      exact skipNL_bind hL h2 hf fun _ => rfl
  cases h with
  | empty h1 h2 h3 h4 =>
    exact caseItem_core hL hG hC hS h1 h2 (.inl h3) (fin h4).1 (fin h4).2
  | body h1 h2 h3 h4 =>
    exact caseItem_core hL hG hC hS h1 h2 (.inr h3) (fin h4).1 (fin h4).2

theorem caseItemNs_complete {a b c : σ} (h : CaseItemNs L G a b)
    (hr : L.rules.optionalLastTerminator) (he : Reserved L "esac" b c) :
    Cpl (parseCaseItem L C d a) b := by
  have hm : Fol L (·.endsList) b := he.fol.imp fun _ e => by subst e; decide
  have fin : ∀ x, (do let (t, s') ← L.next d b
                      if t = .op .semiAnd ∨ t = .op .dsemi then
                        let (_, s) ← skipNL L d s'
                        return s
                      else if L.rules.optionalLastTerminator ∧ t = .lit "esac" then
                        let (_, s) ← skipNL L d x
                        return s
                      else .syntaxError : Res σ).wp False (· = b) ∨ x ≠ b := by
    intro x
    by_cases hx : x = b
    · subst hx
      left
      obtain ⟨t, ht, rfl⟩ := he
      refine (read hL ht d).bind ?_
      simp only [reduceCtorEq, or_self, ite_false, hr, true_and, ite_true]
      exact skipNL_bind hL .none ⟨_, _, ht, by simp⟩ fun _ => rfl
    · exact .inr hx
  cases h with
  | empty h1 h2 h3 => exact caseItem_core hL hG hC hS h1 h2 (.inl h3) hm fin
  | body h1 h2 h3 => exact caseItem_core hL hG hC hS h1 h2 (.inr h3) hm fin

omit hL hG hC hS in
theorem caseItem_first {a b : σ} (h : CaseItem L G a b) :
    Fol L (fun t => t ≠ .lit "esac" ∧ t ≠ .eof ∧ t ≠ .newline) a := by
  cases h <;> exact pattern_first ‹_›

omit hL hG hC hS in
theorem caseItemNs_first {a b : σ} (h : CaseItemNs L G a b) :
    Fol L (fun t => t ≠ .lit "esac" ∧ t ≠ .eof ∧ t ≠ .newline) a := by
  cases h <;> exact pattern_first ‹_›

omit hL hG hC hS in
theorem star_of_cases {a b : σ} (h : CaseList L G a b) : Star (CaseItem L G) a b := by
  induction h with
  | one h => exact .cons h .nil
  | more _ h ih => exact ih.snoc h

omit hL hG hC hS in
theorem cases_first {a b c d : σ} (h : Star (CaseItem L G) a b)
    (h2 : b = c ∨ CaseItemNs L G b c) (h3 : Reserved L "esac" c d) : Fol L (· ≠ .newline) a := by
  cases h with
  | nil =>
    rcases h2 with rfl | h2
    · exact h3.fol.imp fun _ e => by subst e; simp
    · exact (caseItemNs_first h2).imp fun _ h => h.2.2
  | cons h _ => exact (caseItem_first h).imp fun _ h => h.2.2

theorem caseLoop_complete {a b c e : σ} (h : Star (CaseItem L G) a b)
    (h2 : b = c ∨ (CaseItemNs L G b c ∧ L.rules.optionalLastTerminator))
    (h3 : Reserved L "esac" c e) (n : Nat)
    (hn : L.size a < n) : Cpl (caseLoop L C d n a) e := by
  have last : ∀ {c n}, Reserved L "esac" c e → L.size c < n → Cpl (caseLoop L C d n c) e := by
    intro c n h hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨t, ht, rfl⟩ := h
    exact (read hL ht d).bind (by simp)
  induction h generalizing n with
  | nil =>
    rcases h2 with rfl | ⟨h2, hr⟩
    · exact last h3 hn
    · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      obtain ⟨t, _, ht, e1, e2, _⟩ := caseItemNs_first h2
      refine (read hL ht d).bind ?_
      simp only [e1, e2, ite_false]
      exact (caseItemNs_complete hL hG hC hS h2 hr h3).bindS (parseCaseItem_sound hL hS _ ht e1)
        fun ⟨_, z⟩ => last h3 (by omega)
  | cons h hrest ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨t, _, ht, e1, e2, _⟩ := caseItem_first h
    refine (read hL ht d).bind ?_
    simp only [e1, e2, ite_false]
    exact (caseItem_complete hL hG hC hS h (cases_first hrest (h2.imp_right (·.1)) h3)).bindS
      (parseCaseItem_sound hL hS _ ht e1) fun ⟨_, z⟩ => ih h2 n (by omega)

theorem parseCase_complete {a z b : σ} (h : CaseClause L G z b) (h0 : Reserved L "case" z a) :
    Cpl (parseCase L C d a) b := by
  have hdet : ∀ {x y : σ}, Reserved L "case" x y → Reserved L "case" x a → y = a :=
    fun ⟨_, h, _⟩ ⟨_, h', _⟩ => (T_det hL h h').2
  have core : ∀ {a b c e f g h i : σ}, Word L a b → Linebreak L b c → Reserved L "in" c e →
      Linebreak L e f → Star (CaseItem L G) f g → (g = h ∨ (CaseItemNs L G g h ∧ L.rules.optionalLastTerminator)) →
      Reserved L "esac" h i → Cpl (parseCase L C d a) i := by
    intro a b c e f g h i k1 k2 k3 k4 k5 k6 k7
    refine (readExpect hL k1 d).bind ?_
    refine skipNL_bind hL k2 (k3.fol.imp fun _ e => by subst e; simp) fun _ => ?_
    refine (readExpectEq hL k3 d).bind ?_
    refine skipNL_bind hL k4 (cases_first k5 (k6.imp_right (·.1)) k7) fun _ => ?_
    exact caseLoop_complete hL hG hC hS k5 k6 k7 _ (Nat.lt_succ_self _)
  cases h with
  | list k0 k1 k2 k3 k4 k5 k6 =>
    obtain rfl := hdet k0 h0
    exact core k1 k2 k3 k4 (star_of_cases k5) (.inl rfl) k6
  | listNs hr k0 k1 k2 k3 k4 k5 k6 =>
    obtain rfl := hdet k0 h0
    cases k5 with
    | one k5 => exact core k1 k2 k3 k4 .nil (.inr ⟨k5, hr⟩) k6
    | more k5 k5' => exact core k1 k2 k3 k4 (star_of_cases k5) (.inr ⟨k5', hr⟩) k6
  | empty k0 k1 k2 k3 k4 k6 =>
    obtain rfl := hdet k0 h0
    exact core k1 k2 k3 k4 .nil (.inl rfl) k6

end

theorem compound_first {a b : σ} (h : CompoundCommand L a b) : Fol L (·.opensCompound) a := by
  have r : ∀ {w : String} {a b : σ}, openingWords.contains w → Reserved L w a b →
      Fol L (·.opensCompound) a := fun hw h => h.fol.imp fun _ e => by subst e; exact hw
  cases h with
  | brace h => cases h with | mk h _ _ => exact r (by decide) h
  | subshell h => cases h with | mk h _ _ => exact h.fol.imp fun _ e => by subst e; decide
  | «for» h => cases h <;> exact r (by decide) ‹Reserved L "for" _ _›
  | case h => cases h <;> exact r (by decide) ‹Reserved L "case" _ _›
  | «if» h => cases h <;> exact r (by decide) ‹Reserved L "if" _ _›
  | «while» h => cases h with | mk h _ _ => exact r (by decide) h
  | «until» h => cases h with | mk h _ _ => exact r (by decide) h

theorem parseCompound_complete (hL : L.Lawful) (d : Nat) {a b : σ}
    (h : CompoundRedirected L (CompoundCommand L) a b) (hf : Fol L endCmd b) :
    Cpl (parseCompound L d a) b := by
  induction d generalizing a b with
  | zero => trivial
  | succ d ih =>
    have hS := parseCompound_sound hL d
    obtain ⟨m, h1, h2⟩ : ∃ m, CompoundCommand L a m ∧ Star (IoRedirect L) m b := by
      cases h with
      | bare h => exact ⟨_, h, .nil⟩
      | redirected h h2 => exact ⟨_, h, star_of_redirects h2⟩
    have fin : Cpl (parseRedirects L d (L.size m + 1) m) b :=
      parseRedirects_complete hL h2 (hf.imp fun _ h => h.1) _ (Nat.lt_succ_self _)
    unfold parseCompound
    have hG : ∀ {a b}, CompoundCommand L a b → Fol L (·.opensCompound) a := compound_first
    cases h1 with
    | subshell h =>
      cases h with
      | mk k1 k2 k3 =>
        obtain ⟨t, ht, rfl⟩ := k1
        refine (read hL ht _).bind (Cpl.bind ?_ fin)
        simp only [compoundBody, ite_true]
        exact (list_then hL hG ih hS k2 (by decide) k3).bind (readExpectEq hL k3 d)
    | brace h =>
      cases h with
      | mk k1 k2 k3 =>
        obtain ⟨t, ht, rfl⟩ := k1
        refine (read hL ht _).bind (Cpl.bind ?_ fin)
        simp only [compoundBody, reduceCtorEq, ite_true, ite_false]
        exact (list_then hL hG ih hS k2 (by decide) k3).bind (readExpectEq hL k3 d)
    | «if» h =>
      cases h with
      | withElse k1 k2 k3 k4 k5 k6 =>
        obtain ⟨t, ht, rfl⟩ := k1
        refine (read hL ht _).bind (Cpl.bind ?_ fin)
        simp only [compoundBody, reduceCtorEq, Tok.lit.injEq, String.reduceEq, ite_true, ite_false]
        exact parseIf_complete hL hG ih hS k2 k3 k4 (.inr k5) k6 _ (Nat.lt_succ_self _)
      | plain k1 k2 k3 k4 k6 =>
        obtain ⟨t, ht, rfl⟩ := k1
        refine (read hL ht _).bind (Cpl.bind ?_ fin)
        simp only [compoundBody, reduceCtorEq, Tok.lit.injEq, String.reduceEq, ite_true, ite_false]
        exact parseIf_complete hL hG ih hS k2 k3 k4 (.inl rfl) k6 _ (Nat.lt_succ_self _)
    | «while» h =>
      cases h with
      | mk k1 k2 k3 =>
        obtain ⟨t, ht, rfl⟩ := k1
        refine (read hL ht _).bind (Cpl.bind ?_ fin)
        simp only [compoundBody, reduceCtorEq, Tok.lit.injEq, String.reduceEq, ite_true, ite_false,
          true_or]
        have k3' := k3
        cases k3' with
        | mk k4 _ _ =>
          exact (list_then hL hG ih hS k2 (by decide) k4).bind
            (parseDoGroup_complete hL hG ih hS k3)
    | «until» h =>
      cases h with
      | mk k1 k2 k3 =>
        obtain ⟨t, ht, rfl⟩ := k1
        refine (read hL ht _).bind (Cpl.bind ?_ fin)
        simp only [compoundBody, reduceCtorEq, Tok.lit.injEq, String.reduceEq, ite_true, ite_false,
          or_true]
        have k3' := k3
        cases k3' with
        | mk k4 _ _ =>
          exact (list_then hL hG ih hS k2 (by decide) k4).bind
            (parseDoGroup_complete hL hG ih hS k3)
    | «for» h =>
      have k1 : ∃ s, Reserved L "for" a s := by cases h <;> exact ⟨_, ‹Reserved L "for" _ _›⟩
      obtain ⟨s, k1⟩ := k1
      have k := k1
      obtain ⟨t, ht, rfl⟩ := k1
      refine (read hL ht _).bind (Cpl.bind ?_ fin)
      simp only [compoundBody, reduceCtorEq, Tok.lit.injEq, String.reduceEq, ite_true, ite_false,
        or_self]
      exact parseFor_complete hL hG ih hS h k
    | case h =>
      have k1 : ∃ s, Reserved L "case" a s := by cases h <;> exact ⟨_, ‹Reserved L "case" _ _›⟩
      obtain ⟨s, k1⟩ := k1
      have k := k1
      obtain ⟨t, ht, rfl⟩ := k1
      refine (read hL ht _).bind (Cpl.bind ?_ fin)
      simp only [compoundBody, reduceCtorEq, Tok.lit.injEq, String.reduceEq, ite_true, ite_false,
        or_self]
      exact parseCase_complete hL hG ih hS h k

/-! ## Programs -/

section
variable (hL : L.Lawful) {closing : Bool}
  (hG : ∀ {a b}, G a b → Fol L (·.opensCompound) a)
  (hC : ∀ {a b}, CompoundRedirected L G a b → Fol L endCmd b → Cpl (C a) b)
  (hS : ∀ s, Snd L (CompoundRedirected L G) s (C s))
include hL

def LineStep (L : Lexer σ) (G : σ → σ → Prop) (a c : σ) : Prop :=
  ∃ b, SeparatorOp L a b ∧ AndOr L G b c

omit hL in
theorem line_split {a b : σ} (h : List_ L G a b) :
    ∃ m, AndOr L G a m ∧ Star (LineStep L G) m b := by
  induction h with
  | one h => exact ⟨_, h, .nil⟩
  | more _ h1 h2 ih => obtain ⟨m, h, hs⟩ := ih; exact ⟨m, h, hs.snoc ⟨_, h1, h2⟩⟩

omit hL in
theorem separatorOp_first {a b : σ} (h : SeparatorOp L a b) : Fol L endAndOr a :=
  separator_first (.op h .none)

/-- The token after a complete command. -/
def lineEnd (L : Lexer σ) (closing : Bool) (s : σ) : Prop :=
  Fol L (fun t => t = .newline ∨ (atEnd closing t ∧ L.clear s)) s

omit hL in
theorem atEnd_ends {t : Tok} (h : atEnd closing t) : t.endsList := by
  cases closing <;> simp [atEnd] at h
  · subst h; rfl
  · rcases h with rfl | rfl <;> rfl

include hG hC hS in
theorem lineLoop_complete {a m m' b : σ} (h1 : AndOr L G a m) (h2 : Star (LineStep L G) m m')
    (h3 : m' = b ∨ SeparatorOp L m' b) (hf : lineEnd L closing b) (n : Nat)
    (hn : L.size a < n) : Cpl (lineLoop L C closing d n a) b := by
  induction h2 generalizing a n with
  | nil =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨t, _, ht, he⟩ := hf
    have e : endAndOr t ∧ t ≠ .op .amp ∧ t ≠ .op .semi := by
      rcases he with rfl | ⟨he, _⟩
      · exact ⟨endAndOr_of_sep (.inl rfl), by simp⟩
      · have := endAndOr_of_ends (atEnd_ends he); exact ⟨this.1, this.2.2⟩
    have last : ∀ sep : Bool, ((if ¬ sep ∨ t = .newline ∨ atEnd closing t then
        if t ≠ .newline ∧ ¬ atEnd closing t then .syntaxError
        else if t ≠ .newline ∧ ¬ L.clear b then .syntaxError
        else return b
      else lineLoop L C closing d n b : Res σ)).wp False (· = b) := by
      intro sep
      rcases he with rfl | ⟨he, hc⟩
      · simp
      · simp [he, hc]
    rcases h3 with rfl | h3
    · refine (parseAndOr_complete hL hG hC hS h1 ⟨t, _, ht, e.1⟩).bind ?_
      refine (parseSeparator_none hL ⟨t, _, ht, e.2⟩ d).bind ?_
      exact (readPeek hL ht d).bind (last _)
    · refine (parseAndOr_complete hL hG hC hS h1 (separatorOp_first h3)).bind ?_
      refine (parseSeparator_op hL h3 d).bind ?_
      exact (readPeek hL ht d).bind (last _)
  | cons h hrest ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨z, hz, h⟩ := h
    obtain ⟨t, _, ht, e1, e2⟩ := andOr_first hG h
    refine (parseAndOr_complete hL hG hC hS h1 (separatorOp_first hz)).bindS
      (parseAndOr_sound hL hS a) fun ⟨_, z1⟩ => ?_
    refine (parseSeparator_op hL hz d).bindS (parseSeparator_sound hL d _) fun ⟨_, z2⟩ => ?_
    refine (readPeek hL ht d).bind ?_
    rw [ite_eq_right (by
      rintro (h | h | h)
      · simp at h
      · exact e2 h
      · exact e1 (atEnd_ends h))]
    exact ih h h3 n (by dsimp only at z2; omega)

def ProgramStep (L : Lexer σ) (G : σ → σ → Prop) (a c : σ) : Prop :=
  ∃ b, NewlineList L a b ∧ CompleteCommand L G b c

omit hL in
theorem commands_split {a b : σ} (h : CompleteCommands L G a b) :
    ∃ m, CompleteCommand L G a m ∧ Star (ProgramStep L G) m b := by
  induction h with
  | one h => exact ⟨_, h, .nil⟩
  | more _ h1 h2 ih => obtain ⟨m, h, hs⟩ := ih; exact ⟨m, h, hs.snoc ⟨_, h1, h2⟩⟩

omit hL in
theorem complete_split {a b : σ} (h : CompleteCommand L G a b) :
    ∃ m m', AndOr L G a m ∧ Star (LineStep L G) m m' ∧ (m' = b ∨ SeparatorOp L m' b) := by
  cases h with
  | separated h h2 => obtain ⟨m, k1, k2⟩ := line_split h; exact ⟨m, _, k1, k2, .inr h2⟩
  | plain h => obtain ⟨m, k1, k2⟩ := line_split h; exact ⟨m, _, k1, k2, .inl rfl⟩

/-- The end of a program, reached at `b`. -/
theorem programLoop_end {a b c : σ} (h : Linebreak L a b)
    (hf : Is L (· = if closing then .op .rparen else .eof) b c) (n : Nat) (hn : 0 < n) :
    Cpl (programLoop L C closing d n a) c := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨t, ht, rfl⟩ := hf
  refine skipNL_bind hL h ⟨_, _, ht, by cases closing <;> simp⟩ fun _ => ?_
  refine (read hL ht d).bind ?_
  cases closing <;> simp [atEnd]

theorem programLoop_complete (d : Nat) {a a' m b b' c : σ} (h0 : Linebreak L a a')
    (h1 : CompleteCommand L (CompoundCommand L) a' m)
    (h2 : Star (ProgramStep L (CompoundCommand L)) m b) (h3 : Linebreak L b b')
    (hc : L.clear b')
    (hf : Is L (· = if closing then .op .rparen else .eof) b' c) (n : Nat) (hn : L.size a < n) :
    Cpl (programLoop L (parseCompound L d) closing d n a) c := by
  have hG : ∀ {a b}, CompoundCommand L a b → Fol L (·.opensCompound) a := compound_first
  have hC := @parseCompound_complete _ _ hL d
  have hS := parseCompound_sound hL d
  -- One command, given what follows it.
  have step : ∀ {a a' m n}, Linebreak L a a' → CompleteCommand L (CompoundCommand L) a' m →
      lineEnd L closing m → (L.size m < L.size a →
        Cpl (programLoop L (parseCompound L d) closing d n m) c) →
      Cpl (programLoop L (parseCompound L d) closing d (n + 1) a) c := by
    intro a a' m n h0 h1 hend hk
    obtain ⟨x, y, k1, k2, k3⟩ := complete_split h1
    obtain ⟨t, _, ht, e1, e2⟩ := andOr_first hG k1
    simp only [programLoop, Res.wp_bind]
    refine Res.wp_mono (Res.wp_and (skipNL_complete hL h0 ⟨t, _, ht, e2⟩ d)
      (skipNL_linebreak hL d a)) fun ⟨_, r⟩ ⟨⟨h, _⟩, _, z⟩ => ?_
    dsimp only at *
    subst h
    refine Res.wp_mono (read hL ht d) fun _ e => ?_
    subst e
    dsimp only
    rw [ite_eq_right (fun h => e1 (atEnd_ends h))]
    exact (lineLoop_complete hL hG hC hS k1 k2 k3 hend _ (Nat.lt_succ_self _)).bindS
      (lineLoop_sound hL hS _ r r (Nat.lt_succ_self _) (.inl rfl)) fun ⟨_, z2, _⟩ => hk (by omega)
  induction h2 generalizing a a' n with
  | nil =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine step h0 h1 ?_ fun z => programLoop_end hL h3 hf n (by omega)
    cases h3 with
    | none =>
      exact hf.fol.imp fun t e => .inr ⟨by subst e; cases closing <;> simp [atEnd], hc⟩
    | some h => obtain ⟨_, h⟩ := h.first; exact h.fol.imp fun _ => .inl
  | cons h _ ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨z, hz, h⟩ := h
    refine step h0 h1 ?_ fun z => ih (.some hz) h h3 n (by omega)
    obtain ⟨_, h⟩ := hz.first
    exact h.fol.imp fun _ => .inl

/-- The parser accepts every program, unless it reaches the nesting limit. -/
theorem parseProgram_complete (d : Nat) {a c : σ} (h : Accepts L closing a c) :
    Cpl (parseProgram L closing d a) c := by
  obtain ⟨b, h, hc, hf⟩ := h
  cases h with
  | commands h1 h2 h3 =>
    obtain ⟨m, k1, k2⟩ := commands_split h2
    exact programLoop_complete hL d h1 k1 k2 h3 hc hf _ (Nat.lt_succ_self _)
  | empty h1 => exact programLoop_end hL h1 hf _ (Nat.succ_pos _)

end
end Shluau
