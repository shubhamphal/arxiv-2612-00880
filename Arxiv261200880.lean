module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pattern Recurrence Indices of Double Occurrence Words and Ternary-Signed Block Factorization

We prove Conjecture 6.1 of Tristan Cohen-Rider, Manda Riehl, and Kaelin Wang Hu
(*Pattern Recurrence Indices of Double Occurrence Words*, arXiv:2612.00880, December 1, 2026)
and resolve their Section 7 question on fixed-index enumeration for every pattern recurrence
index `r ≥ 1`.

A *double occurrence word* (DOW) of size `n` is a word `w : List (Fin n)` in which every symbol
`a : Fin n` occurs exactly twice; it is *leximin* if `w ≤ w.map σ` in lexicographic order for
every symbol permutation `σ : Equiv.Perm (Fin n)`. A single reduction deletes the two blocks of
a nonempty repeat pattern (`u ++ p ++ v ++ p ++ z ↦ u ++ v ++ z`) or return pattern
(`u ++ p ++ v ++ p.reverse ++ z ↦ u ++ v ++ z`), and `patternRecurrenceIndex w` is the minimum
number of reductions reducing `w` to the empty word `[]`.

## Main Results

1. `leximin_factorization_equiv` and `patternRecurrenceIndex_inflateFin`: Every leximin DOW of
   size `n ≥ 1` factors uniquely as the oriented block inflation of a bond-free ternary-signed
   leximin template `(S, ε) ∈ LexDOW_k × {0, +, -}^k` (`1 ≤ k ≤ n`) with block lengths
   `ℓ : Fin k → ℕ` summing to `n` (`ℓ a = 1` if `ε a = 0`, `ℓ a ≥ 2` if `ε a ∈ {+, -}`), and
   `patternRecurrenceIndex` depends only on `(S, ε)` via oriented twin-cloning invariance.
2. `template_size_le`: Every bond-free ternary-signed template of pattern recurrence index
   `r ≥ 1` has size `k ≤ 3 * r - 2`, proved via a two-cut boundary injection controlling newly
   created bonds after a single block deletion.
3. `arxiv_2612_00880` (Conjecture 6.1) and `countLeximinWithPI_two_small`: Explicit structural
   classification of the `19 = 3 + 10 + 6` skeletons and `275 = 19 + 120 + 136` bond-free
   ternary-signed templates of pattern recurrence index `2` proves that for every `n ≥ 3`,
   `a_{n, 2} = (7 / 3) * n ^ 3 - 6 * n ^ 2 - (7 / 3) * n + 10`, with `a_{0, 2} = a_{1, 2} = 0`,
   `a_{2, 2} = 1`, and rational generating function identity `countLeximinWithPI_two_genfun`.
4. `eventually_polynomial_countLeximinWithPI`: For every fixed `r ≥ 1`, there exists a unique
   polynomial `P ∈ ℚ[X]` such that `(a_{n, r} : ℚ) = P.eval (n : ℚ)` for all `n ≥ 3 * r - 1`;
   moreover `P.natDegree = 3 * r - 3` and `P.leadingCoeff > 0` (with explicit lower bound
   `2 ^ (r - 1) / (3 * r - 3)!` from a `(3 * r - 2)`-block separated-chord template family).
-/

@[expose] public section

namespace Arxiv261200880

open scoped BigOperators
open Polynomial

/-! ## Core definitions -/

/-- A word `w : List (Fin n)` is a double occurrence word (DOW) of size `n` if every symbol in
`Fin n` occurs in `w` exactly twice. -/
def IsDOW (n : ℕ) (w : List (Fin n)) : Prop :=
  ∀ a : Fin n, w.count a = 2

/-- A size-`n` DOW `w` is leximin if it is lexicographically least in its symbol-relabeling
orbit under `Equiv.Perm (Fin n)`. -/
def IsLeximin {n : ℕ} (w : List (Fin n)) : Prop :=
  IsDOW n w ∧ ∀ σ : Equiv.Perm (Fin n), w ≤ w.map σ

/-- A single repeat or return reduction deletes the two occurrences of a nonempty block `p`
(either `p` and `p`, or `p` and `p.reverse`) and concatenates the remaining factors. -/
def Reduces {α : Type*} (w w' : List α) : Prop :=
  ∃ u p v z : List α, p ≠ [] ∧
    (w = u ++ p ++ v ++ p ++ z ∨ w = u ++ p ++ v ++ p.reverse ++ z) ∧
    w' = u ++ v ++ z

/-- `ReducesIn t w w'` asserts that `w` reduces to `w'` in `t` single repeat/return steps. -/
inductive ReducesIn {α : Type*} : ℕ → List α → List α → Prop
  | zero (w : List α) : ReducesIn 0 w w
  | succ {t : ℕ} {w₁ w₂ w₃ : List α} :
      Reduces w₁ w₂ → ReducesIn t w₂ w₃ → ReducesIn (t + 1) w₁ w₃

/-- The pattern recurrence index `PI(w)` is the minimum length of a reduction sequence from `w`
to the empty word `[]`. -/
noncomputable def patternRecurrenceIndex {α : Type*} (w : List α) : ℕ :=
  sInf {t : ℕ | ReducesIn t w []}

/-- The number `a_{n, r}` of leximin DOWs of size `n` with pattern recurrence index `r`. -/
noncomputable def countLeximinWithPI (n r : ℕ) : ℕ :=
  {w : List (Fin n) | IsLeximin w ∧ patternRecurrenceIndex w = r}.ncard

/-- Ternary orientation of a maximal bonded block: `zero` for singleton blocks (`ℓ = 1`),
`pos` for co-oriented blocks (`ℓ ≥ 2`), and `neg` for anti-oriented blocks (`ℓ ≥ 2`). -/
inductive BlockSign : Type
  | zero : BlockSign
  | pos : BlockSign
  | neg : BlockSign
  deriving DecidableEq

instance : Fintype BlockSign where
  elems := {.zero, .pos, .neg}
  complete x := by cases x <;> simp

/-! ## General DOWs, lengths, finiteness, and leximin characterization -/

/-- A word over a decidable alphabet is a general DOW if each symbol occurs `0` or `2` times. -/
def IsGenDOW {α : Type*} [DecidableEq α] (w : List α) : Prop :=
  ∀ a : α, w.count a = 0 ∨ w.count a = 2

lemma IsDOW.isGenDOW {n : ℕ} {w : List (Fin n)} (hw : IsDOW n w) : IsGenDOW w :=
  fun a => Or.inr (hw a)

private lemma length_eq_sum_count_finset {α : Type*} [DecidableEq α] (s : Finset α)
    (w : List α) (hw : ∀ x ∈ w, x ∈ s) :
    w.length = ∑ a ∈ s, w.count a := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    have hx : x ∈ s := hw x List.mem_cons_self
    have hxs : ∀ y ∈ xs, y ∈ s := fun y hy => hw y (List.mem_cons_of_mem x hy)
    rw [List.length_cons, ih hxs]
    have hsum : ∑ a ∈ s, (x :: xs).count a = (∑ a ∈ s, xs.count a) + 1 := by
      have hpoint : ∀ a ∈ s, (x :: xs).count a = xs.count a + if a = x then 1 else 0 := by
        intro a _
        by_cases hax : a = x
        · subst hax; simp
        · simp [hax, Ne.symm hax]
      rw [Finset.sum_congr rfl hpoint, Finset.sum_add_distrib]
      simp [hx]
    omega

lemma IsDOW.length_eq {n : ℕ} {w : List (Fin n)} (hw : IsDOW n w) :
    w.length = 2 * n := by
  rw [length_eq_sum_count_finset Finset.univ w (fun _ _ => Finset.mem_univ _)]
  have h : ∀ a : Fin n, w.count a = 2 := hw
  simp [h, mul_comm]

lemma IsDOW.mem {n : ℕ} {w : List (Fin n)} (hw : IsDOW n w) (a : Fin n) : a ∈ w :=
  List.count_pos_iff.mp (by rw [hw a]; omega)

lemma finite_setOf_isDOW (n : ℕ) : {w : List (Fin n) | IsDOW n w}.Finite := by
  refine (Set.finite_range (List.ofFn : (Fin (2 * n) → Fin n) → List (Fin n))).subset ?_
  intro w hw
  have hlen : w.length = 2 * n := hw.length_eq
  refine ⟨fun i => w[i.1]'(by omega), ?_⟩
  apply List.ext_getElem (by simp [hlen])
  intro i hi1 hi2
  simp

lemma finite_setOf_isLeximin_pi (n r : ℕ) :
    {w : List (Fin n) | IsLeximin w ∧ patternRecurrenceIndex w = r}.Finite :=
  (finite_setOf_isDOW n).subset (fun _ h => h.1.1)

private lemma list_lt_of_prefix_eq {α : Type*} [LinearOrder α] {l₁ l₂ : List α}
    (k : ℕ) (hk₁ : k < l₁.length) (hk₂ : k < l₂.length)
    (hpre : ∀ i (hi : i < k), l₁[i]'(Nat.lt_trans hi hk₁) = l₂[i]'(Nat.lt_trans hi hk₂))
    (hlt : l₁[k] < l₂[k]) : l₁ < l₂ := by
  induction k generalizing l₁ l₂ with
  | zero =>
    cases l₁ with
    | nil => simp at hk₁
    | cons a as =>
      cases l₂ with
      | nil => simp at hk₂
      | cons b bs =>
        exact List.Lex.rel (by simpa using hlt)
  | succ k ih =>
    cases l₁ with
    | nil => simp at hk₁
    | cons a as =>
      cases l₂ with
      | nil => simp at hk₂
      | cons b bs =>
        have hab : a = b := by simpa using hpre 0 (Nat.zero_lt_succ k)
        subst hab
        exact List.Lex.cons <|
        ih (Nat.lt_of_succ_lt_succ hk₁) (Nat.lt_of_succ_lt_succ hk₂)
          (fun i hi => by simpa using hpre (i + 1) (Nat.succ_lt_succ hi))
          (by simpa using hlt)

private lemma idxOf_le_of_getElem_eq {α : Type*} [DecidableEq α] (w : List α) (a : α) :
    ∀ (i : ℕ) (hi : i < w.length), w[i] = a → w.idxOf a ≤ i := by
  induction w with
  | nil => intro i hi; simp at hi
  | cons x xs ih =>
    intro i hi hget
    cases i with
    | zero => simp only [List.getElem_cons_zero] at hget; subst hget; simp
    | succ j =>
      by_cases hx : x = a
      · subst hx; simp
      · rw [List.idxOf_cons_ne _ hx]
        exact Nat.succ_le_succ (ih j (Nat.lt_of_succ_lt_succ hi) (by simpa using hget))

private lemma idxOf_le_of_getElem {α : Type*} [DecidableEq α] (w : List α) (i : ℕ)
    (hi : i < w.length) : w.idxOf w[i] ≤ i :=
  idxOf_le_of_getElem_eq w w[i] i hi rfl

private lemma idxOf_eq_of_getElem {α : Type*} [DecidableEq α] {w : List α} {a : α} {i : ℕ}
    (hi : i < w.length) (hget : w[i] = a)
    (hmin : ∀ j (hj : j < i), w[j]'(Nat.lt_trans hj hi) ≠ a) : w.idxOf a = i := by
  have hle : w.idxOf a ≤ i := idxOf_le_of_getElem_eq w a i hi hget
  by_contra hne
  have hlt : w.idxOf a < i := lt_of_le_of_ne hle hne
  exact hmin (w.idxOf a) hlt (List.getElem_idxOf (Nat.lt_trans hlt hi))

private lemma getElem_ne_of_lt_idxOf {α : Type*} [DecidableEq α] {w : List α} {a : α}
    {i : ℕ} (hi : i < w.length) (hlt : i < w.idxOf a) : w[i] ≠ a := by
  intro heq
  have hle : w.idxOf a ≤ i := by
    rw [← heq]
    exact idxOf_le_of_getElem w i hi
  omega

/-- A DOW is leximin if and only if first occurrences appear in strictly increasing order. -/
theorem isLeximin_iff_idxOf {n : ℕ} {w : List (Fin n)} :
    IsLeximin w ↔ IsDOW n w ∧ ∀ a b : Fin n, a < b → w.idxOf a < w.idxOf b := by
  constructor
  · rintro ⟨hw, hmin⟩
    refine ⟨hw, fun a b hab => ?_⟩
    by_contra hge
    have hne : w.idxOf a ≠ w.idxOf b := by
      intro heq
      have ha : w.idxOf a < w.length := List.idxOf_lt_length_iff.mpr (hw.mem a)
      have hb : w.idxOf b < w.length := List.idxOf_lt_length_iff.mpr (hw.mem b)
      have h1 : w[w.idxOf a] = a := List.getElem_idxOf ha
      have h2 : w[w.idxOf b] = b := List.getElem_idxOf hb
      have : a = b := by rw [← h1, ← h2]; simp [heq]
      exact ne_of_lt hab this
    have hlt : w.idxOf b < w.idxOf a := by omega
    have hkb : w.idxOf b < w.length := List.idxOf_lt_length_iff.mpr (hw.mem b)
    let σ : Equiv.Perm (Fin n) := Equiv.swap a b
    have hmap_lt : w.map σ < w := by
      refine list_lt_of_prefix_eq (w.idxOf b) (by simpa using hkb) hkb ?_ ?_
      · intro i hi
        have hna : w[i]'(Nat.lt_trans hi hkb) ≠ a :=
          getElem_ne_of_lt_idxOf (Nat.lt_trans hi hkb) (Nat.lt_trans hi hlt)
        have hnb : w[i]'(Nat.lt_trans hi hkb) ≠ b :=
          getElem_ne_of_lt_idxOf (Nat.lt_trans hi hkb) hi
        simp [σ, Equiv.swap_apply_of_ne_of_ne hna hnb]
      · have hwb : w[w.idxOf b] = b := List.getElem_idxOf hkb
        simp [σ, hwb, Equiv.swap_apply_right, hab]
    exact not_lt_of_ge (hmin σ) hmap_lt
  · rintro ⟨hw, hord⟩
    refine ⟨hw, fun σ => ?_⟩
    by_cases heq : w = w.map σ
    · exact le_of_eq heq
    · apply le_of_lt
      have hex : ∃ k : ℕ, ∃ hk : k < w.length, w[k] ≠ σ w[k] := by
        by_contra hall
        push Not at hall
        apply heq
        apply List.ext_getElem (by simp)
        intro i hi _
        simpa using hall i hi
      let k := Nat.find hex
      have hspec : ∃ hk : k < w.length, w[k] ≠ σ w[k] := Nat.find_spec hex
      obtain ⟨hk, hkne⟩ := hspec
      have hpre : ∀ i (hi : i < k), w[i]'(Nat.lt_trans hi hk) = σ (w[i]'(Nat.lt_trans hi hk)) := by
        intro i hi
        by_contra hni
        exact Nat.find_min hex hi ⟨Nat.lt_trans hi hk, hni⟩
      have hfix : ∀ c : Fin n, c < w[k] → σ c = c := by
        intro c hc
        have hck : w.idxOf c < k :=
          Nat.lt_of_lt_of_le (hord c w[k] hc) (idxOf_le_of_getElem w k hk)
        have hcl : w.idxOf c < w.length := Nat.lt_trans hck hk
        have h1 := hpre (w.idxOf c) hck
        rw [List.getElem_idxOf hcl] at h1
        exact h1.symm
      have hlt : w[k] < σ w[k] := by
        rcases lt_trichotomy w[k] (σ w[k]) with h | h | h
        · exact h
        · exact absurd h hkne
        · have := hfix (σ w[k]) h
          exact absurd (σ.injective this).symm hkne
      exact list_lt_of_prefix_eq k hk (by simpa using hk)
        (fun i hi => by simpa using hpre i hi) (by simpa using hlt)

/-! ## Basic properties of reductions and pattern recurrence index -/

lemma reduces_count_and_nodup {α : Type*} [DecidableEq α] {w w' : List α}
    (hw : IsGenDOW w) (hr : Reduces w w') :
    IsGenDOW w' ∧ w'.length < w.length ∧
      ∃ u p v q z : List α, p ≠ [] ∧ p.Nodup ∧ (q = p ∨ q = p.reverse) ∧
        w = u ++ p ++ v ++ q ++ z ∧ w' = u ++ v ++ z ∧
        (∀ a ∈ p, w.count a = 2 ∧ w'.count a = 0) ∧
        (∀ a, a ∉ p → w'.count a = w.count a) := by
  obtain ⟨u, p, v, z, hp, hsplit, rfl⟩ := hr
  have hqex : ∃ q, (q = p ∨ q = p.reverse) ∧ w = u ++ p ++ v ++ q ++ z := by
    rcases hsplit with h | h
    · exact ⟨p, Or.inl rfl, h⟩
    · exact ⟨p.reverse, Or.inr rfl, h⟩
  obtain ⟨q, hq, hwq⟩ := hqex
  have hqcount : ∀ a, q.count a = p.count a := by
    intro a; rcases hq with rfl | rfl <;> simp
  have hqlen : q.length = p.length := by rcases hq with rfl | rfl <;> simp
  have hwc : ∀ a, w.count a = (u ++ v ++ z).count a + 2 * p.count a := by
    intro a
    rw [hwq]
    simp only [List.count_append, hqcount]
    ring
  have hp_le : ∀ a, p.count a ≤ 1 := by
    intro a
    have h1 := hwc a
    rcases hw a with h0 | h2 <;> omega
  have hnodup : p.Nodup := List.nodup_iff_count_le_one.mpr hp_le
  have hmem : ∀ a ∈ p, w.count a = 2 ∧ (u ++ v ++ z).count a = 0 := by
    intro a ha
    have hpos : 0 < p.count a := List.count_pos_iff.mpr ha
    have h1 := hwc a
    rcases hw a with h0 | h2 <;> omega
  have hnmem : ∀ a, a ∉ p → (u ++ v ++ z).count a = w.count a := by
    intro a ha
    have h0 : p.count a = 0 := List.count_eq_zero.mpr ha
    have h1 := hwc a
    omega
  have hgw' : IsGenDOW (u ++ v ++ z) := by
    intro a
    by_cases ha : a ∈ p
    · exact Or.inl (hmem a ha).2
    · rw [hnmem a ha]; exact hw a
  have hlen : (u ++ v ++ z).length < w.length := by
    have hpl : 0 < p.length := List.length_pos_iff.mpr hp
    rw [hwq]
    simp only [List.length_append, hqlen]
    omega
  exact ⟨hgw', hlen, u, p, v, q, z, hp, hnodup, hq, hwq, rfl, hmem, hnmem⟩

lemma exists_reducesIn_of_isGenDOW {α : Type*} [DecidableEq α] :
    ∀ w : List α, IsGenDOW w → ∃ t : ℕ, ReducesIn t w []
  | [], _ => ⟨0, ReducesIn.zero []⟩
  | a :: xs, hw => by
    have ha : (a :: xs).count a = 2 := by
      rcases hw a with h0 | h2
      · simp at h0
      · exact h2
    have hxs : xs.count a = 1 := by simp at ha; omega
    have hmem : a ∈ xs := List.count_pos_iff.mp (by omega)
    obtain ⟨v, z, rfl⟩ := List.append_of_mem hmem
    have hr : Reduces (a :: (v ++ a :: z)) (v ++ z) := by
      refine ⟨[], [a], v, z, List.cons_ne_nil a [], Or.inl ?_, by simp⟩
      simp
    obtain ⟨hgw', hlen, _⟩ := reduces_count_and_nodup hw hr
    obtain ⟨t, ht⟩ := exists_reducesIn_of_isGenDOW (v ++ z) hgw'
    exact ⟨t + 1, ReducesIn.succ hr ht⟩
termination_by w => w.length

lemma reducesIn_self_pi {α : Type*} [DecidableEq α] {w : List α} (hw : IsGenDOW w) :
    ReducesIn (patternRecurrenceIndex w) w [] :=
  Nat.sInf_mem (exists_reducesIn_of_isGenDOW w hw)

lemma pi_le_of_reducesIn {α : Type*} {w : List α} {t : ℕ} (ht : ReducesIn t w []) :
    patternRecurrenceIndex w ≤ t :=
  Nat.sInf_le ht

lemma pi_eq_iff {α : Type*} [DecidableEq α] {w : List α} (hw : IsGenDOW w) (r : ℕ) :
    patternRecurrenceIndex w = r ↔ ReducesIn r w [] ∧ ∀ t < r, ¬ ReducesIn t w [] := by
  constructor
  · rintro rfl
    exact ⟨reducesIn_self_pi hw, fun t ht h => not_lt_of_ge (pi_le_of_reducesIn h) ht⟩
  · rintro ⟨hr, hmin⟩
    have hle := pi_le_of_reducesIn hr
    have hself := reducesIn_self_pi hw
    by_contra hne
    exact hmin _ (lt_of_le_of_ne hle hne) hself

@[simp] lemma pi_nil {α : Type*} : patternRecurrenceIndex ([] : List α) = 0 :=
  Nat.eq_zero_of_le_zero (pi_le_of_reducesIn (ReducesIn.zero []))

lemma pi_pos_of_ne_nil {α : Type*} [DecidableEq α] {w : List α} (hw : IsGenDOW w)
    (hne : w ≠ []) : 0 < patternRecurrenceIndex w := by
  have h := reducesIn_self_pi hw
  generalize he : patternRecurrenceIndex w = t at h
  cases h with
  | zero => exact absurd rfl hne
  | succ _ _ => omega

lemma pi_eq_one_iff {α : Type*} [DecidableEq α] {w : List α} (hw : IsGenDOW w) :
    patternRecurrenceIndex w = 1 ↔
      ∃ p : List α, p ≠ [] ∧ (w = p ++ p ∨ w = p ++ p.reverse) := by
  rw [pi_eq_iff hw 1]
  constructor
  · rintro ⟨h1, _⟩
    cases h1 with
    | succ hr h0 =>
      cases h0 with
      | zero =>
        obtain ⟨u, p, v, z, hp, hsplit, hemp⟩ := hr
        obtain ⟨⟨hu, hv⟩, hz⟩ : (u = [] ∧ v = []) ∧ z = [] := by
          simpa only [List.append_eq_nil_iff] using hemp.symm
        subst hu hv hz
        exact ⟨p, hp, by simpa using hsplit⟩
  · rintro ⟨p, hp, hsplit⟩
    have hne : w ≠ [] := by
      rcases hsplit with rfl | rfl <;> simp [hp]
    refine ⟨ReducesIn.succ ⟨[], p, [], [], hp, by simpa using hsplit, rfl⟩ (ReducesIn.zero []), ?_⟩
    intro t ht h0
    have : t = 0 := by omega
    subst this
    cases h0
    exact hne rfl

lemma reduces_map_injective {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {w : List α} {w' : List β} :
    Reduces (w.map f) w' ↔ ∃ w₁ : List α, w' = w₁.map f ∧ Reduces w w₁ := by
  constructor
  · rintro ⟨u, p, v, z, hp, hsplit, rfl⟩
    let k₁ := u.length
    let k₂ := p.length
    let k₃ := v.length
    let u₀ := w.take k₁
    let p₀ := (w.drop k₁).take k₂
    let v₀ := (w.drop (k₁ + k₂)).take k₃
    let q₀ := (w.drop (k₁ + k₂ + k₃)).take k₂
    let z₀ := w.drop (k₁ + k₂ + k₃ + k₂)
    have hqex : ∃ q, (q = p ∨ q = p.reverse) ∧ w.map f = u ++ p ++ v ++ q ++ z := by
      rcases hsplit with h | h
      · exact ⟨p, Or.inl rfl, h⟩
      · exact ⟨p.reverse, Or.inr rfl, h⟩
    obtain ⟨q, hq, hwmap⟩ := hqex
    have hqlen : q.length = k₂ := by rcases hq with rfl | rfl <;> simp [k₂]
    have hdecomp : w = u₀ ++ p₀ ++ v₀ ++ q₀ ++ z₀ := by
      simp only [u₀, p₀, v₀, q₀, z₀, List.append_assoc]
      have h1 : (w.drop k₁).take k₂ ++ ((w.drop (k₁ + k₂)).take k₃ ++
          ((w.drop (k₁ + k₂ + k₃)).take k₂ ++ w.drop (k₁ + k₂ + k₃ + k₂))) = w.drop k₁ := by
        have ha : (w.drop (k₁ + k₂ + k₃)).take k₂ ++ w.drop (k₁ + k₂ + k₃ + k₂) =
            w.drop (k₁ + k₂ + k₃) := by
          rw [show w.drop (k₁ + k₂ + k₃ + k₂) = (w.drop (k₁ + k₂ + k₃)).drop k₂ by
            rw [List.drop_drop], List.take_append_drop]
        have hb : (w.drop (k₁ + k₂)).take k₃ ++ w.drop (k₁ + k₂ + k₃) = w.drop (k₁ + k₂) := by
          rw [show w.drop (k₁ + k₂ + k₃) = (w.drop (k₁ + k₂)).drop k₃ by
            rw [List.drop_drop], List.take_append_drop]
        have hc : (w.drop k₁).take k₂ ++ w.drop (k₁ + k₂) = w.drop k₁ := by
          rw [show w.drop (k₁ + k₂) = (w.drop k₁).drop k₂ by
            rw [List.drop_drop], List.take_append_drop]
        rw [ha, hb, hc]
      rw [h1, List.take_append_drop]
    have hwl : k₁ + k₂ + k₃ + k₂ ≤ w.length := by
      have := congrArg List.length hwmap
      simp only [List.length_map, List.length_append, hqlen] at this
      omega
    have hu : u₀.map f = u := by
      dsimp only [u₀]; rw [List.map_take, hwmap]; simp [k₁, List.append_assoc]
    have hp' : p₀.map f = p := by
      dsimp only [p₀]; rw [List.map_take, List.map_drop, hwmap]
      have : u ++ p ++ v ++ q ++ z = u ++ (p ++ (v ++ q ++ z)) := by simp [List.append_assoc]
      rw [this, List.drop_left' rfl, List.take_left' rfl]
    have hv : v₀.map f = v := by
      dsimp only [v₀]; rw [List.map_take, List.map_drop, hwmap]
      have : u ++ p ++ v ++ q ++ z = (u ++ p) ++ (v ++ (q ++ z)) := by simp [List.append_assoc]
      rw [this, List.drop_left' (by simp [k₁, k₂]), List.take_left' rfl]
    have hq' : q₀.map f = q := by
      dsimp only [q₀]; rw [List.map_take, List.map_drop, hwmap]
      have : u ++ p ++ v ++ q ++ z = (u ++ p ++ v) ++ (q ++ z) := by simp [List.append_assoc]
      rw [this, List.drop_left' (by simp [k₁, k₂, k₃]; omega), List.take_left' hqlen]
    have hz : z₀.map f = z := by
      dsimp only [z₀]; rw [List.map_drop, hwmap]
      have : u ++ p ++ v ++ q ++ z = (u ++ p ++ v ++ q) ++ z := by simp [List.append_assoc]
      rw [this, List.drop_left' (by simp [k₁, k₂, k₃, hqlen]; omega)]
    have hp₀ : p₀ ≠ [] := by intro h; apply hp; rw [← hp', h]; rfl
    have hsplit₀ : w = u₀ ++ p₀ ++ v₀ ++ p₀ ++ z₀ ∨ w = u₀ ++ p₀ ++ v₀ ++ p₀.reverse ++ z₀ := by
      rcases hq with hq_p | hq_r
      · left
        cases hq_p
        have hqp : q₀ = p₀ := List.map_injective_iff.mpr hf (hq'.trans hp'.symm)
        rwa [hqp] at hdecomp
      · right
        have hqp : q₀ = p₀.reverse :=
          List.map_injective_iff.mpr hf (hq'.trans (by rw [hq_r, ← hp', List.map_reverse]))
        rwa [hqp] at hdecomp
    refine ⟨u₀ ++ v₀ ++ z₀, ?_, u₀, p₀, v₀, z₀, hp₀, hsplit₀, rfl⟩
    simp [← hu, ← hv, ← hz]
  · rintro ⟨w₁, rfl, u, p, v, z, hp, hsplit, rfl⟩
    refine ⟨u.map f, p.map f, v.map f, z.map f, by simp [hp], ?_, by simp⟩
    rcases hsplit with rfl | rfl
    · left; simp
    · right; simp

lemma reducesIn_map_injective {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {t : ℕ} {w : List α} :
    ReducesIn t (w.map f) [] ↔ ReducesIn t w [] := by
  induction t generalizing w with
  | zero =>
    constructor <;> intro h
    · generalize hm : w.map f = u at h
      generalize hn : ([] : List β) = v at h
      cases h
      have hw0 : w = [] := List.map_eq_nil_iff.mp (hm.trans hn.symm)
      subst hw0; exact ReducesIn.zero []
    · cases h; exact ReducesIn.zero []
  | succ t ih =>
    constructor <;> intro h
    · cases h with
      | succ hr hrest =>
        obtain ⟨w₁, rfl, hr₁⟩ := (reduces_map_injective hf).mp hr
        exact ReducesIn.succ hr₁ ((ih).mp hrest)
    · cases h with
      | succ hr hrest =>
        exact ReducesIn.succ ((reduces_map_injective hf).mpr ⟨_, rfl, hr⟩) (ih.mpr hrest)

lemma pi_map_injective {α β : Type*} {f : α → β} (hf : Function.Injective f) (w : List α) :
    patternRecurrenceIndex (w.map f) = patternRecurrenceIndex w := by
  simp only [patternRecurrenceIndex, reducesIn_map_injective hf]

/-! ## Filter/deletion monotonicity, maximal reductions, and twin-cloning invariance -/

lemma reduces_filter {α : Type*} (P : α → Bool) {w w' : List α} (hr : Reduces w w') :
    w.filter P = w'.filter P ∨ Reduces (w.filter P) (w'.filter P) := by
  obtain ⟨u, p, v, z, _, hsplit, rfl⟩ := hr
  by_cases hpf : p.filter P = []
  · left
    rcases hsplit with rfl | rfl <;> simp [List.filter_append, List.filter_reverse, hpf]
  · right
    refine ⟨u.filter P, p.filter P, v.filter P, z.filter P, hpf, ?_, by simp⟩
    rcases hsplit with rfl | rfl
    · left; simp [List.append_assoc]
    · right; simp [List.append_assoc, List.filter_reverse]

lemma reducesIn_filter {α : Type*} (P : α → Bool) {t : ℕ} {w : List α}
    (ht : ReducesIn t w []) : ∃ t' ≤ t, ReducesIn t' (w.filter P) [] := by
  have hgen : ∀ {w₁ w₂ : List α}, ReducesIn t w₁ w₂ →
      ∃ t' ≤ t, ReducesIn t' (w₁.filter P) (w₂.filter P) := by
    clear ht w
    induction t with
    | zero =>
      intro w₁ w₂ h; cases h; exact ⟨0, le_rfl, ReducesIn.zero _⟩
    | succ t ih =>
      intro w₁ w₂ h
      cases h with
      | succ hr hrest =>
        obtain ⟨t', hle, ht'⟩ := ih hrest
        rcases reduces_filter P hr with heq | hr'
        · exact ⟨t', Nat.le_succ_of_le hle, heq ▸ ht'⟩
        · exact ⟨t' + 1, Nat.succ_le_succ hle, ReducesIn.succ hr' ht'⟩
  exact hgen ht

lemma isGenDOW_filter {α : Type*} [DecidableEq α] (P : α → Bool) {w : List α}
    (hw : IsGenDOW w) : IsGenDOW (w.filter P) := by
  intro a
  by_cases h : P a
  · rw [List.count_filter h]; exact hw a
  · left
    rw [List.count_eq_zero]
    intro hm
    exact h (List.mem_filter.mp hm).2

/-- Deleting every symbol failing a predicate `P` (in particular deleting both occurrences of any
symbol or set of symbols) never increases the pattern recurrence index. -/
theorem pi_filter_le {α : Type*} [DecidableEq α] (P : α → Bool) {w : List α}
    (hw : IsGenDOW w) : patternRecurrenceIndex (w.filter P) ≤ patternRecurrenceIndex w := by
  obtain ⟨t', hle, ht'⟩ := reducesIn_filter P (reducesIn_self_pi hw)
  exact le_trans (pi_le_of_reducesIn ht') hle

/-- A pattern occurrence `(i₁, i₂, len, isReturn)` in `w` specifies two disjoint subwords of
positive length `len` forming a repeat (`isReturn = false`) or return (`isReturn = true`). -/
def IsPatternOcc {α : Type*} (w : List α) (i₁ i₂ len : ℕ) (isReturn : Bool) : Prop :=
  0 < len ∧ i₁ + len ≤ i₂ ∧ i₂ + len ≤ w.length ∧
    let p := (w.drop i₁).take len
    let q := (w.drop i₂).take len
    if isReturn then q = p.reverse else q = p

/-- A pattern occurrence is maximal if its two blocks are not simultaneously contained in the two
blocks of a strictly longer pattern occurrence. -/
def IsMaximalOcc {α : Type*} (w : List α) (i₁ i₂ len : ℕ) (isReturn : Bool) : Prop :=
  IsPatternOcc w i₁ i₂ len isReturn ∧
    ∀ j₁ j₂ len' ret', IsPatternOcc w j₁ j₂ len' ret' →
      j₁ ≤ i₁ → i₁ + len ≤ j₁ + len' → j₂ ≤ i₂ → i₂ + len ≤ j₂ + len' → len' ≤ len

/-- A reduction `w → w'` is maximal if it deletes the two blocks of a maximal occurrence. -/
def MaximalReduces {α : Type*} (w w' : List α) : Prop :=
  ∃ i₁ i₂ len ret, IsMaximalOcc w i₁ i₂ len ret ∧
    w' = w.take i₁ ++ (w.drop (i₁ + len)).take (i₂ - (i₁ + len)) ++ w.drop (i₂ + len)

/-- Reduction sequences using only maximal reductions. -/
inductive MaximalReducesIn {α : Type*} : ℕ → List α → List α → Prop
  | zero (w : List α) : MaximalReducesIn 0 w w
  | succ {t : ℕ} {w₁ w₂ w₃ : List α} :
      MaximalReduces w₁ w₂ → MaximalReducesIn t w₂ w₃ → MaximalReducesIn (t + 1) w₁ w₃

private lemma slice_decomp {α : Type*} (w : List α) {i₁ i₂ len : ℕ}
    (h12 : i₁ + len ≤ i₂) (_ : i₂ + len ≤ w.length) :
    w = w.take i₁ ++ (w.drop i₁).take len ++ (w.drop (i₁ + len)).take (i₂ - (i₁ + len)) ++
        (w.drop i₂).take len ++ w.drop (i₂ + len) := by
  have h4 : (w.drop i₂).take len ++ w.drop (i₂ + len) = w.drop i₂ := by
    rw [show w.drop (i₂ + len) = (w.drop i₂).drop len by rw [List.drop_drop],
      List.take_append_drop]
  have h3 : (w.drop (i₁ + len)).take (i₂ - (i₁ + len)) ++ w.drop i₂ = w.drop (i₁ + len) := by
    rw [show w.drop i₂ = (w.drop (i₁ + len)).drop (i₂ - (i₁ + len)) by
      rw [List.drop_drop]; congr 1; omega, List.take_append_drop]
  have h2' : (w.drop i₁).take len ++ w.drop (i₁ + len) = w.drop i₁ := by
    rw [show w.drop (i₁ + len) = (w.drop i₁).drop len by rw [List.drop_drop],
      List.take_append_drop]
  simp only [List.append_assoc]
  rw [h4, h3, h2', List.take_append_drop]

private lemma reduces_of_occ {α : Type*} {w : List α} {i₁ i₂ len : ℕ} {ret : Bool}
    (ho : IsPatternOcc w i₁ i₂ len ret) :
    Reduces w (w.take i₁ ++ (w.drop (i₁ + len)).take (i₂ - (i₁ + len)) ++ w.drop (i₂ + len)) := by
  obtain ⟨hlen, h12, h2, hmatch⟩ := ho
  have hpne : (w.drop i₁).take len ≠ [] := by
    intro h
    have := congrArg List.length h
    simp at this; omega
  refine ⟨w.take i₁, (w.drop i₁).take len, (w.drop (i₁ + len)).take (i₂ - (i₁ + len)),
    w.drop (i₂ + len), hpne, ?_, rfl⟩
  have hd := slice_decomp w h12 h2
  cases ret
  · left; simp only [Bool.false_eq_true, ↓reduceIte] at hmatch; rwa [hmatch] at hd
  · right; simp only [↓reduceIte] at hmatch; rwa [hmatch] at hd

/-- Theorem 3.3 of Cohen-Rider, Riehl, and Wang Hu: every DOW admits an optimal reduction sequence
consisting exclusively of maximal reductions. -/
private lemma reducesIn_zero_eq {α : Type*} {u v : List α} (h : ReducesIn 0 u v) : u = v := by
  cases h; rfl

theorem maximal_reduction_optimal {α : Type*} [DecidableEq α] :
    ∀ w : List α, IsGenDOW w → MaximalReducesIn (patternRecurrenceIndex w) w []
  | [], _ => by simpa using MaximalReducesIn.zero []
  | a :: xs, hw => by
    set w := a :: xs
    have hself := reducesIn_self_pi hw
    generalize heqw_pi : patternRecurrenceIndex w = tw at hself
    cases htw : tw with
    | zero =>
      rw [htw] at hself
      have : w = [] := reducesIn_zero_eq hself
      simp [w] at this
    | succ t =>
      rw [htw] at hself heqw_pi
      obtain ⟨w₁, hr, hrest⟩ : ∃ w₁, Reduces w w₁ ∧ ReducesIn t w₁ [] := by
        cases hself with | succ hr hrest => exact ⟨_, hr, hrest⟩
      obtain ⟨u, p, v, z, hp, hsplit, hw₁⟩ := hr
      have hoccex : ∃ i₁ i₂ len ret, IsPatternOcc w i₁ i₂ len ret ∧
          w₁ = w.take i₁ ++ (w.drop (i₁ + len)).take (i₂ - (i₁ + len)) ++ w.drop (i₂ + len) := by
        let i₁ := u.length
        let len := p.length
        let i₂ := u.length + p.length + v.length
        have hpl : 0 < len := List.length_pos_iff.mpr hp
        rcases hsplit with heq | heq
        · refine ⟨i₁, i₂, len, false, ⟨hpl, by omega, ?_, ?_⟩, ?_⟩
          · rw [heq]; simp only [List.length_append]; omega
          · have hp1 : (w.drop i₁).take len = p := by
              rw [heq]; simp [i₁, len, List.append_assoc]
            have hp2 : (w.drop i₂).take len = p := by
              rw [heq]
              have : u ++ p ++ v ++ p ++ z = (u ++ p ++ v) ++ (p ++ z) := by
                simp [List.append_assoc]
              rw [this, List.drop_left' (by simp [i₂]; omega), List.take_left' (by simp [len])]
            simp [hp1, hp2]
          · rw [hw₁, heq]
            have ht1 : (u ++ p ++ v ++ p ++ z).take i₁ = u := by
              simp [i₁, List.append_assoc]
            have ht2 : ((u ++ p ++ v ++ p ++ z).drop (i₁ + len)).take (i₂ - (i₁ + len)) = v := by
              have : u ++ p ++ v ++ p ++ z = (u ++ p) ++ (v ++ (p ++ z)) := by
                simp [List.append_assoc]
              rw [this, List.drop_left' (by simp [i₁, len]),
                List.take_left' (by simp [i₁, i₂, len])]
            have ht3 : (u ++ p ++ v ++ p ++ z).drop (i₂ + len) = z := by
              have : u ++ p ++ v ++ p ++ z = (u ++ p ++ v ++ p) ++ z := by
                simp [List.append_assoc]
              rw [this, List.drop_left' (by simp [i₂, len]; omega)]
            rw [ht1, ht2, ht3]
        · refine ⟨i₁, i₂, len, true, ⟨hpl, by omega, ?_, ?_⟩, ?_⟩
          · rw [heq]; simp only [List.length_append, List.length_reverse]; omega
          · have hp1 : (w.drop i₁).take len = p := by
              rw [heq]; simp [i₁, len, List.append_assoc]
            have hp2 : (w.drop i₂).take len = p.reverse := by
              rw [heq]
              have : u ++ p ++ v ++ p.reverse ++ z = (u ++ p ++ v) ++ (p.reverse ++ z) := by
                simp [List.append_assoc]
              rw [this, List.drop_left' (by simp [i₂]; omega), List.take_left' (by simp [len])]
            simp [hp1, hp2]
          · rw [hw₁, heq]
            have ht1 : (u ++ p ++ v ++ p.reverse ++ z).take i₁ = u := by
              simp [i₁, List.append_assoc]
            have ht2 : ((u ++ p ++ v ++ p.reverse ++ z).drop (i₁ + len)).take
                (i₂ - (i₁ + len)) = v := by
              have : u ++ p ++ v ++ p.reverse ++ z = (u ++ p) ++ (v ++ (p.reverse ++ z)) := by
                simp [List.append_assoc]
              rw [this, List.drop_left' (by simp [i₁, len]),
                List.take_left' (by simp [i₁, i₂, len])]
            have ht3 : (u ++ p ++ v ++ p.reverse ++ z).drop (i₂ + len) = z := by
              have : u ++ p ++ v ++ p.reverse ++ z = (u ++ p ++ v ++ p.reverse) ++ z := by
                simp [List.append_assoc]
              rw [this, List.drop_left' (by simp [i₂, len]; omega)]
            rw [ht1, ht2, ht3]
      obtain ⟨i₁, i₂, len, ret, hocc, hw₁eq⟩ := hoccex
      -- Choose a maximal-length occurrence containing `(i₁, i₂, len)` by minimizing `w.length -
      -- len'`.
      have hmax : ∃ j₁ j₂ len' ret', IsMaximalOcc w j₁ j₂ len' ret' ∧
          j₁ ≤ i₁ ∧ i₁ + len ≤ j₁ + len' ∧ j₂ ≤ i₂ ∧ i₂ + len ≤ j₂ + len' := by
        let P : ℕ → Prop := fun d => ∃ j₁ j₂ len' ret',
          d = w.length - len' ∧ IsPatternOcc w j₁ j₂ len' ret' ∧
          j₁ ≤ i₁ ∧ i₁ + len ≤ j₁ + len' ∧ j₂ ≤ i₂ ∧ i₂ + len ≤ j₂ + len'
        have hP : ∃ d, P d := ⟨w.length - len, i₁, i₂, len, ret, rfl, hocc,
          le_rfl, le_rfl, le_rfl, le_rfl⟩
        classical
        obtain ⟨j₁, j₂, len', ret', hd, hocc', ha1, ha2, hb1, hb2⟩ := Nat.find_spec hP
        refine ⟨j₁, j₂, len', ret', ⟨hocc', ?_⟩, ha1, ha2, hb1, hb2⟩
        intro k₁ k₂ len'' ret'' hocc'' hc1 hc2 hd1 hd2
        have hbd : len'' ≤ w.length := by have := hocc''.2.2.1; omega
        have hmin : Nat.find hP ≤ w.length - len'' :=
          Nat.find_le ⟨k₁, k₂, len'', ret'', rfl, hocc'',
            le_trans hc1 ha1, le_trans ha2 hc2, le_trans hd1 hb1, le_trans hb2 hd2⟩
        omega
      obtain ⟨j₁, j₂, len', ret', hmo, ha1, ha2, hb1, hb2⟩ := hmax
      set w₂ := w.take j₁ ++ (w.drop (j₁ + len')).take (j₂ - (j₁ + len')) ++ w.drop (j₂ + len')
      have hr₂ : Reduces w w₂ := reduces_of_occ hmo.1
      obtain ⟨hgw₂, hlen₂, _⟩ := reduces_count_and_nodup hw hr₂
      -- `w₂` equals `w₁.filter (· ∉ p')`, where `p' = (w.drop j₁).take len'`.
      let p' := (w.drop j₁).take len'
      have hfilt : w₂ = w₁.filter (fun x => !decide (x ∈ p')) := by
        obtain ⟨_, _, _, _, _, _, _, _, _, hwq', hw₂', hm', hnm'⟩ :=
          reduces_count_and_nodup hw hr₂
        have hp'eq : ∀ x, x ∈ p' ↔ w₂.count x = 0 ∧ w.count x = 2 := by
          intro x
          have hslice := slice_decomp w hmo.1.2.1 hmo.1.2.2.1
          have hqc : ((w.drop j₂).take len').count x = p'.count x := by
            have hm := hmo.1.2.2.2
            cases ret' <;> simp only [Bool.false_eq_true, ↓reduceIte] at hm <;>
              simp [hm, p']
          have hcnt : w.count x = w₂.count x + 2 * p'.count x := by
            conv_lhs => rw [hslice]
            simp only [w₂, p', List.count_append, hqc]
            ring
          constructor
          · intro hx
            have hpos : 0 < p'.count x := List.count_pos_iff.mpr hx
            rcases hw x with h0 | h2 <;> omega
          · rintro ⟨h0, h2⟩
            exact List.count_pos_iff.mp (by omega)
        have hsub : ∀ x ∈ (w.drop i₁).take len, x ∈ p' := by
          intro x hx
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
          simp only [List.getElem_take, List.getElem_drop]
          have hlt : i₁ - j₁ + idx < ((w.drop j₁).take len').length := by
            have := hmo.1.2.2.1
            simp only [List.length_take, List.length_drop] at hidx ⊢
            omega
          have hge : ((w.drop j₁).take len')[i₁ - j₁ + idx]'hlt = w[i₁ + idx]'(by
              have := hmo.1.2.2.1; have := hmo.1.2.1
              simp only [List.length_take, List.length_drop] at hlt; omega) := by
            simp only [List.getElem_take, List.getElem_drop]
            congr 1; omega
          rw [← hge]
          exact List.getElem_mem hlt
        -- Split `w₁` around `(i₁, i₂, len)` using `(j₁, j₂, len')`.
        have hkeep : ∀ s : List α, (∀ x ∈ s, x ∉ p') →
            s.filter (fun x => !decide (x ∈ p')) = s := fun s hs =>
          List.filter_eq_self.mpr (fun x hx => by simp [hs x hx])
        have hdrop : ∀ s : List α, (∀ x ∈ s, x ∈ p') →
            s.filter (fun x => !decide (x ∈ p')) = [] := fun s hs =>
          List.filter_eq_nil_iff.mpr (fun x hx => by simp [hs x hx])
        have hdisj : ∀ x ∈ w₂, x ∉ p' := by
          intro x hx hxp
          have := (hp'eq x).mp hxp
          exact absurd (List.count_pos_iff.mpr hx) (by omega)
        have h1 : w.take i₁ = w.take j₁ ++ (w.drop j₁).take (i₁ - j₁) := by
          have : i₁ = j₁ + (i₁ - j₁) := by omega
          conv_lhs => rw [this, List.take_add]
        have h2 : (w.drop (i₁ + len)).take (i₂ - (i₁ + len)) =
            (w.drop (i₁ + len)).take (j₁ + len' - (i₁ + len)) ++
            (w.drop (j₁ + len')).take (j₂ - (j₁ + len')) ++
            (w.drop j₂).take (i₂ - j₂) := by
          have h12' := hmo.1.2.1
          have ha : i₂ - (i₁ + len) = (j₁ + len' - (i₁ + len)) +
              ((j₂ - (j₁ + len')) + (i₂ - j₂)) := by omega
          rw [ha, List.take_add, List.drop_drop,
            show i₁ + len + (j₁ + len' - (i₁ + len)) = j₁ + len' by omega,
            List.take_add, List.drop_drop,
            show j₁ + len' + (j₂ - (j₁ + len')) = j₂ by omega, List.append_assoc]
        have h3 : w.drop (i₂ + len) =
            (w.drop (i₂ + len)).take (j₂ + len' - (i₂ + len)) ++ w.drop (j₂ + len') := by
          conv_lhs => rw [← List.take_append_drop (j₂ + len' - (i₂ + len)) (w.drop (i₂ + len))]
          rw [List.drop_drop, show i₂ + len + (j₂ + len' - (i₂ + len)) = j₂ + len' by omega]
        have hsub1 : ∀ x ∈ (w.drop j₁).take (i₁ - j₁), x ∈ p' := by
          intro x hx
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
          simp only [List.length_take, List.length_drop] at hidx
          have hlt : idx < p'.length := by simp [p']; omega
          have hge : p'[idx]'hlt = ((w.drop j₁).take (i₁ - j₁))[idx] := by simp [p']
          rw [← hge]; exact List.getElem_mem hlt
        have hsub2 : ∀ x ∈ (w.drop (i₁ + len)).take (j₁ + len' - (i₁ + len)), x ∈ p' := by
          intro x hx
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
          simp only [List.length_take, List.length_drop] at hidx
          have hlt : i₁ + len - j₁ + idx < p'.length := by
            simp only [p', List.length_take, List.length_drop]; omega
          have hge : p'[i₁ + len - j₁ + idx]'hlt = w[i₁ + len + idx] := by
            simp only [p', List.getElem_take, List.getElem_drop]; congr 1; omega
          simp only [List.getElem_take, List.getElem_drop]
          rw [← hge]; exact List.getElem_mem hlt
        have hqsub : ∀ x ∈ (w.drop j₂).take len', x ∈ p' := by
          intro x hx
          have hm := hmo.1.2.2.2
          cases ret' <;> simp only [Bool.false_eq_true, ↓reduceIte] at hm <;>
            rw [hm] at hx <;> simpa [p'] using hx
        have hsub3 : ∀ x ∈ (w.drop j₂).take (i₂ - j₂), x ∈ p' := fun x hx =>
          hqsub x (List.take_subset_take_left _ (by omega) hx)
        have hsub4 : ∀ x ∈ (w.drop (i₂ + len)).take (j₂ + len' - (i₂ + len)), x ∈ p' := by
          intro x hx
          apply hqsub
          obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
          simp only [List.length_take, List.length_drop] at hidx
          have hlt : i₂ + len - j₂ + idx < ((w.drop j₂).take len').length := by
            simp only [List.length_take, List.length_drop]; omega
          have hge : ((w.drop j₂).take len')[i₂ + len - j₂ + idx]'hlt = w[i₂ + len + idx] := by
            simp only [List.getElem_take, List.getElem_drop]; congr 1; omega
          simp only [List.getElem_take, List.getElem_drop]
          rw [← hge]; exact List.getElem_mem hlt
        rw [hw₁eq, h1, h2, h3]
        simp only [List.filter_append, hdrop _ hsub1, hdrop _ hsub2, hdrop _ hsub3, hdrop _ hsub4,
          hkeep (w.take j₁) (fun x hx => hdisj x (by simp [w₂, hx])),
          hkeep ((w.drop (j₁ + len')).take (j₂ - (j₁ + len')))
            (fun x hx => hdisj x (by simp [w₂, hx])),
          hkeep (w.drop (j₂ + len')) (fun x hx => hdisj x (by simp [w₂, hx])),
          List.nil_append, w₂, List.append_assoc]
      have hgw₁ : IsGenDOW w₁ :=
        (reduces_count_and_nodup hw (hw₁ ▸ ⟨u, p, v, z, hp, hsplit, rfl⟩)).1
      have hle₂ : patternRecurrenceIndex w₂ ≤ t := by
        rw [hfilt]
        exact le_trans (pi_filter_le _ hgw₁) (pi_le_of_reducesIn hrest)
      have hge₂ : t ≤ patternRecurrenceIndex w₂ := by
        have htot : patternRecurrenceIndex w ≤ patternRecurrenceIndex w₂ + 1 :=
          pi_le_of_reducesIn (ReducesIn.succ hr₂ (reducesIn_self_pi hgw₂))
        have heqw : patternRecurrenceIndex w = t + 1 := by omega
        omega
      have heq₂ : patternRecurrenceIndex w₂ = t := le_antisymm hle₂ hge₂
      have hih : MaximalReducesIn t w₂ [] := heq₂ ▸ maximal_reduction_optimal w₂ hgw₂
      exact MaximalReducesIn.succ ⟨j₁, j₂, len', ret', hmo, rfl⟩ hih
termination_by w => w.length
decreasing_by exact hlen₂

/-! ### Oriented twin-cloning invariance -/

/-- Unified oriented twin-cloning (`isNeg = false` for `[a, b] ... [a, b]`,
`isNeg = true` for `[a, b] ... [b, a]`). -/
def cloneTwin {α : Type*} (isNeg : Bool) (x y z : List α) (a b : α) : List (Option α) :=
  x.map some ++ [some a, some b, none] ++ y.map some ++
    (if isNeg then [none, some b, some a] else [some a, some b, none]) ++ z.map some

/-- Co-oriented twin cloning `[a, b] ... [a, b] ↦ [some a, some b, none] ...`. -/
abbrev clonePlus {α : Type*} (x y z : List α) (a b : α) : List (Option α) :=
  cloneTwin false x y z a b

/-- Anti-oriented twin cloning `[a, b] ... [b, a]` with fresh `none` twins. -/
abbrev cloneMinus {α : Type*} (x y z : List α) (a b : α) : List (Option α) :=
  cloneTwin true x y z a b

/-- Twin word `x ++ [a, b] ++ y ++ (if isNeg then [b, a] else [a, b]) ++ z`. -/
private def twinWord {α : Type*} (isNeg : Bool) (x y z : List α) (a b : α) : List α :=
  x ++ [a, b] ++ y ++ (if isNeg then [b, a] else [a, b]) ++ z

private lemma isPatternOcc_iff_getElem {α : Type*} (w : List α) (i₁ i₂ len : ℕ) (ret : Bool) :
    IsPatternOcc w i₁ i₂ len ret ↔
      0 < len ∧ ∃ (h12 : i₁ + len ≤ i₂) (h2 : i₂ + len ≤ w.length),
        ∀ m (hm : m < len),
          w[i₂ + m]'(by omega) =
            w[i₁ + (if ret then len - 1 - m else m)]'(by split_ifs <;> omega) := by
  have haux : ∀ (h12 : i₁ + len ≤ i₂) (h2 : i₂ + len ≤ w.length),
      (if ret = true then (w.drop i₂).take len = ((w.drop i₁).take len).reverse
        else (w.drop i₂).take len = (w.drop i₁).take len) ↔
      ∀ m (hm : m < len), w[i₂ + m]'(by omega) =
        w[i₁ + (if ret then len - 1 - m else m)]'(by split_ifs <;> omega) := fun h12 h2 => by
    cases ret <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · refine ⟨fun he m hm => ?_, fun h => ?_⟩
      · have h := congrArg (fun l => l[m]?) he
        rw [List.getElem?_eq_getElem (by simp; omega),
          List.getElem?_eq_getElem (by simp; omega)] at h
        simpa using Option.some.inj h
      · apply List.ext_getElem (by simp; omega)
        intro m hm1 _; simp only [List.length_take, List.length_drop] at hm1
        simpa using h m (by omega)
    · refine ⟨fun he m hm => ?_, fun h => ?_⟩
      · have h := congrArg (fun l => l[m]?) he
        rw [List.getElem?_eq_getElem (by simp; omega),
          List.getElem?_eq_getElem (by simp; omega)] at h
        simpa [Nat.min_eq_left (by omega : len ≤ w.length - i₁)] using Option.some.inj h
      · apply List.ext_getElem (by simp; omega)
        intro m hm1 _; simp only [List.length_take, List.length_drop] at hm1
        simpa [Nat.min_eq_left (by omega : len ≤ w.length - i₁)] using h m (by omega)
  simp only [IsPatternOcc]
  exact and_congr_right fun _ =>
    ⟨fun ⟨h12, h2, h⟩ => ⟨h12, h2, (haux h12 h2).mp h⟩,
     fun ⟨h12, h2, h⟩ => ⟨h12, h2, (haux h12 h2).mpr h⟩⟩

private lemma twinWord_pos_iff {α : Type*} [DecidableEq α] (isNeg : Bool) (x y z : List α)
    {a b : α} (hab : a ≠ b) (hw : IsGenDOW (twinWord isNeg x y z a b)) :
    let w := twinWord isNeg x y z a b
    let s₁ := x.length
    let s₂ := x.length + 2 + y.length
    w.length = s₂ + 2 + z.length ∧
    (∀ i (hi : i < w.length), w[i] = a ↔ i = s₁ ∨ i = (if isNeg then s₂ + 1 else s₂)) ∧
    (∀ i (hi : i < w.length), w[i] = b ↔ i = s₁ + 1 ∨ i = (if isNeg then s₂ else s₂ + 1)) := by
  intro w s₁ s₂
  have hwl : w.length = s₂ + 2 + z.length := by
    cases isNeg <;> simp [w, twinWord, s₂] <;> omega
  have hwa : w[s₁]'(by omega) = a := by
    simp only [w, twinWord, List.append_assoc]
    rw [List.getElem_append_right (le_refl s₁)]; simp [s₁]
  have hwb : w[s₁ + 1]'(by omega) = b := by
    simp only [w, twinWord, List.append_assoc]
    rw [List.getElem_append_right (Nat.le_succ s₁)]
    simp [s₁]
  have hw2 : w[s₂]'(by omega) = (if isNeg then b else a) ∧
      w[s₂ + 1]'(by omega) = (if isNeg then a else b) := by
    have hpre : w = (x ++ [a, b] ++ y) ++ ((if isNeg then [b, a] else [a, b]) ++ z) := by
      simp [w, twinWord, List.append_assoc]
    have hpl : (x ++ [a, b] ++ y).length = s₂ := by simp [s₂]; omega
    constructor
    · conv_lhs => simp only [hpre]
      rw [List.getElem_append_right (by omega)]
      have hsub : s₂ - (x ++ [a, b] ++ y).length = 0 := by omega
      simp only [hsub]; cases isNeg <;> rfl
    · conv_lhs => simp only [hpre]
      rw [List.getElem_append_right (by omega)]
      have hsub : s₂ + 1 - (x ++ [a, b] ++ y).length = 1 := by omega
      simp only [hsub]; cases isNeg <;> rfl
  have habs : a ∉ x ∧ a ∉ y ∧ a ∉ z ∧ b ∉ x ∧ b ∉ y ∧ b ∉ z := by
    have hpair : ∀ u v : α, u ≠ v → ([u, v] : List α).count u = 1 := fun u v huv => by
      rw [List.count_cons_self, List.count_cons_of_ne huv.symm, List.count_nil]
    have hpair2 : ∀ u v : α, u ≠ v → ([u, v] : List α).count v = 1 := fun u v huv => by
      rw [List.count_cons_of_ne huv, List.count_cons_self, List.count_nil]
    have h1 : ([a, b] : List α).count a = 1 := hpair a b hab
    have h2 : ([b, a] : List α).count a = 1 := hpair2 b a hab.symm
    have h3 : ([a, b] : List α).count b = 1 := hpair2 a b hab
    have h4 : ([b, a] : List α).count b = 1 := hpair b a hab.symm
    have ha : w.count a = 2 := (hw a).resolve_left
      (by simp only [twinWord, List.count_append, h1]; omega)
    have hb : w.count b = 2 := (hw b).resolve_left
      (by simp only [twinWord, List.count_append, h3]; omega)
    cases isNeg <;> simp only [w, twinWord, Bool.false_eq_true, ↓reduceIte,
      List.count_append, h1, h2, h3, h4] at ha hb <;>
      exact ⟨List.count_eq_zero.mp (by omega), List.count_eq_zero.mp (by omega),
        List.count_eq_zero.mp (by omega), List.count_eq_zero.mp (by omega),
        List.count_eq_zero.mp (by omega), List.count_eq_zero.mp (by omega)⟩
  have hother : ∀ i (hi : i < w.length),
      i ≠ s₁ → i ≠ s₁ + 1 → i ≠ s₂ → i ≠ s₂ + 1 → w[i] ≠ a ∧ w[i] ≠ b := by
    intro i hi h1 h2 h3 h4
    by_cases hx : i < s₁
    · have hg : w[i] = x[i]'(hx) := by
        simp only [w, twinWord, List.append_assoc]; exact List.getElem_append_left hx
      exact ⟨fun h => habs.1 ((hg.symm.trans h) ▸ List.getElem_mem hx),
        fun h => habs.2.2.2.1 ((hg.symm.trans h) ▸ List.getElem_mem hx)⟩
    · by_cases hy : i < s₂
      · have hiy : i - (s₁ + 2) < y.length := by omega
        have hg : w[i] = y[i - (s₁ + 2)] := by
          have hpre : w = (x ++ [a, b]) ++ (y ++ ((if isNeg then [b, a] else [a, b]) ++ z)) := by
            simp [w, twinWord, List.append_assoc]
          have hpl : (x ++ [a, b]).length = s₁ + 2 := by simp [s₁]
          conv_lhs => simp only [hpre]
          rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
          simp [hpl]
        exact ⟨fun h => habs.2.1 ((hg.symm.trans h) ▸ List.getElem_mem hiy),
          fun h => habs.2.2.2.2.1 ((hg.symm.trans h) ▸ List.getElem_mem hiy)⟩
      · have hiz : i - (s₂ + 2) < z.length := by omega
        have hg : w[i] = z[i - (s₂ + 2)] := by
          have hpl : (x ++ [a, b] ++ y ++ (if isNeg then [b, a] else [a, b])).length = s₂ + 2 := by
            cases isNeg <;> simp [s₂] <;> omega
          simp only [w, twinWord]
          rw [List.getElem_append_right (by omega)]; simp only [hpl]
        exact ⟨fun h => habs.2.2.1 ((hg.symm.trans h) ▸ List.getElem_mem hiz),
          fun h => habs.2.2.2.2.2 ((hg.symm.trans h) ▸ List.getElem_mem hiz)⟩
  refine ⟨hwl, fun i hi => ⟨fun h => ?_, fun h => ?_⟩, fun i hi => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_cases c1 : i = s₁; · exact Or.inl c1
    by_cases c2 : i = s₁ + 1; · subst c2; exact absurd (hwb.symm.trans h) hab.symm
    by_cases c3 : i = s₂
    · subst c3; cases isNeg
      · exact Or.inr rfl
      · exact absurd (hw2.1.symm.trans h) hab.symm
    by_cases c4 : i = s₂ + 1
    · subst c4; cases isNeg
      · exact absurd (hw2.2.symm.trans h) hab.symm
      · exact Or.inr rfl
    exact absurd h (hother i hi c1 c2 c3 c4).1
  · rcases h with rfl | rfl
    · exact hwa
    · cases isNeg <;> [exact hw2.1; exact hw2.2]
  · by_cases c1 : i = s₁; · subst c1; exact absurd (hwa.symm.trans h) hab
    by_cases c2 : i = s₁ + 1; · exact Or.inl c2
    by_cases c3 : i = s₂
    · subst c3; cases isNeg
      · exact absurd (hw2.1.symm.trans h) hab
      · exact Or.inr rfl
    by_cases c4 : i = s₂ + 1
    · subst c4; cases isNeg
      · exact Or.inr rfl
      · exact absurd (hw2.2.symm.trans h) hab
    exact absurd h (hother i hi c1 c2 c3 c4).2
  · rcases h with rfl | rfl
    · exact hwb
    · cases isNeg <;> [exact hw2.2; exact hw2.1]

private lemma cloneTwin_getElem {α : Type*} (isNeg : Bool) (x y z : List α) (a b : α) :
    let w := twinWord isNeg x y z a b
    let cw := cloneTwin isNeg x y z a b
    let s₁ := x.length
    let s₂ := x.length + 2 + y.length
    let q₂ := if isNeg then s₂ + 1 else s₂ + 3
    cw.length = w.length + 2 ∧
    (∀ k (hk : k < cw.length),
      cw[k] = if k = s₁ + 2 ∨ k = q₂ then none
        else some (w[if k < s₁ + 2 then k else if k < q₂ then k - 1 else k - 2]'(by
          have : w.length = s₂ + 2 + z.length := by
            cases isNeg <;> simp [w, twinWord, s₂] <;> omega
          have : cw.length = s₂ + 4 + z.length := by
            cases isNeg <;> simp [cw, cloneTwin, s₂] <;> omega
          dsimp [q₂]; split_ifs <;> omega))) := by
  intro w cw s₁ s₂ q₂
  have hwl : w.length = s₂ + 2 + z.length := by cases isNeg <;> simp [w, twinWord, s₂] <;> omega
  have hcwl : cw.length = s₂ + 4 + z.length := by cases isNeg <;> simp [cw, cloneTwin, s₂] <;> omega
  refine ⟨by omega, fun k hk => ?_⟩
  -- Compare region by region across the 5 concatenated segments!
  by_cases h1 : k < s₁
  · have hcw : cw[k] = some (x[k]'h1) := by
      simp only [cw, cloneTwin, List.append_assoc]
      rw [List.getElem_append_left (by simp [s₁, h1])]; simp
    have hw : w[k]'(by omega) = x[k]'h1 := by
      simp only [w, twinWord, List.append_assoc]; exact List.getElem_append_left h1
    have hn : ¬ (k = s₁ + 2 ∨ k = q₂) := by dsimp [q₂]; split_ifs <;> omega
    have hlt : k < s₁ + 2 := by omega
    simp only [hn, hlt, ↓reduceIte, hcw, hw]
  · by_cases h2 : k < s₁ + 3
    · have hcw : cw[k] = ([some a, some b, none] : List (Option α))[k - s₁]'(by simp; omega) := by
        simp only [cw, cloneTwin, List.append_assoc]
        rw [List.getElem_append_right (by simp; omega),
          List.getElem_append_left (by simp; omega)]
        simp [s₁]
      rcases (show k = s₁ ∨ k = s₁ + 1 ∨ k = s₁ + 2 by omega) with rfl | rfl | rfl
      · have hn : ¬ (s₁ = s₁ + 2 ∨ s₁ = q₂) := by dsimp [q₂]; split_ifs <;> omega
        have hw : w[s₁]'(by omega) = a := by
          simp only [w, twinWord, List.append_assoc]
          rw [List.getElem_append_right (le_refl s₁)]; simp [s₁]
        rw [if_neg hn, hcw]; simp [← hw]
      · have hn : ¬ (s₁ + 1 = s₁ + 2 ∨ s₁ + 1 = q₂) := by dsimp [q₂]; split_ifs <;> omega
        have hw : w[s₁ + 1]'(by omega) = b := by
          simp only [w, twinWord, List.append_assoc]
          rw [List.getElem_append_right (Nat.le_succ s₁)]; simp [s₁]
        rw [if_neg hn, hcw]; simp [← hw]
      · simp [hcw]
    · by_cases h3 : k < s₂ + 1
      · have hcw : cw[k] = some (y[k - (s₁ + 3)]'(by omega)) := by
          have hp : cw = (x.map some ++ [some a, some b, none]) ++
              (y.map some ++ ((if isNeg then [none, some b, some a]
                else [some a, some b, none]) ++ z.map some)) := by
            simp [cw, cloneTwin, List.append_assoc]
          have hpl : (x.map some ++ [some a, some b, none]).length = s₁ + 3 := by simp [s₁]
          conv_lhs => simp only [hp]
          rw [List.getElem_append_right (by omega), List.getElem_append_left (by simp [hpl]; omega)]
          simp [hpl]
        have hw : w[k - 1]'(by omega) = y[k - (s₁ + 3)]'(by omega) := by
          have hp : w = (x ++ [a, b]) ++ (y ++ ((if isNeg then [b, a] else [a, b]) ++ z)) := by
            simp [w, twinWord, List.append_assoc]
          have hpl : (x ++ [a, b]).length = s₁ + 2 := by simp [s₁]
          conv_lhs => simp only [hp]
          rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
          simp only [hpl]; congr 1; omega
        have hn : ¬ (k = s₁ + 2 ∨ k = q₂) := by dsimp [q₂]; split_ifs <;> omega
        have hlt1 : ¬ (k < s₁ + 2) := by omega
        have hlt2 : k < q₂ := by dsimp [q₂]; split_ifs <;> omega
        simp only [hn, hlt1, hlt2, ↓reduceIte, hcw, hw]
      · by_cases h4 : k < s₂ + 4
        · have hcw : cw[k] = (if isNeg then [none, some b, some a]
              else [some a, some b, none])[k - (s₂ + 1)]'(by cases isNeg <;> simp <;> omega) := by
            have hp : cw = (x.map some ++ [some a, some b, none] ++ y.map some) ++
                ((if isNeg then [none, some b, some a] else [some a, some b, none]) ++
                  z.map some) := by simp [cw, cloneTwin, List.append_assoc]
            have hpl : (x.map some ++ [some a, some b, none] ++ y.map some).length = s₂ + 1 := by
              simp [s₂]; omega
            conv_lhs => simp only [hp]
            rw [List.getElem_append_right (by omega),
              List.getElem_append_left (by rw [hpl]; cases isNeg <;> simp <;> omega)]
            simp only [hpl]
          have hw2 : ∀ d (hd : d < 2), w[s₂ + d]'(by omega) =
              (if isNeg then [b, a] else [a, b])[d]'(by cases isNeg <;> simp [hd]) := by
            intro d hd
            have hp : w = (x ++ [a, b] ++ y) ++ ((if isNeg then [b, a] else [a, b]) ++ z) := by
              simp [w, twinWord, List.append_assoc]
            have hpl : (x ++ [a, b] ++ y).length = s₂ := by simp [s₂]; omega
            conv_lhs => simp only [hp]
            rw [List.getElem_append_right (by omega),
              List.getElem_append_left (by rw [hpl]; cases isNeg <;> simp [hd])]
            congr 1; omega
          have hidx_eq : ∀ {i j : ℕ} (hi : i < w.length) (hj : j < w.length),
              i = j → w[i] = w[j] := by rintro i _ _ _ rfl; rfl
          have hge1 : ∀ k, s₂ + 1 ≤ k → ¬ (k < s₁ + 2) := fun k hk => by omega
          rcases (show k = s₂ + 1 ∨ k = s₂ + 2 ∨ k = s₂ + 3 by omega) with rfl | rfl | rfl
          · cases isNeg
            · rw [if_neg (by dsimp [q₂]; omega), hcw]
              simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_self, List.getElem_cons_zero]
              exact congrArg some ((hw2 0 (by omega)).symm.trans (hidx_eq _ _
                (by rw [if_neg (hge1 _ le_rfl), if_pos (by dsimp [q₂]; omega)]; omega)))
            · have hp : s₂ + 1 = s₁ + 2 ∨ s₂ + 1 = q₂ := Or.inr rfl
              rw [if_pos hp, hcw]; simp
          · cases isNeg
            · rw [if_neg (by dsimp [q₂]; omega), hcw]
              simp only [Bool.false_eq_true, ↓reduceIte,
                show s₂ + 2 - (s₂ + 1) = 1 by omega, List.getElem_cons_succ, List.getElem_cons_zero]
              exact congrArg some ((hw2 1 (by omega)).symm.trans (hidx_eq _ _
                (by rw [if_neg (hge1 _ (by omega)), if_pos (by dsimp [q₂]; omega)]; omega)))
            · rw [if_neg (by dsimp [q₂]; omega), hcw]
              simp only [↓reduceIte, show s₂ + 2 - (s₂ + 1) = 1 by omega,
                List.getElem_cons_succ, List.getElem_cons_zero]
              exact congrArg some ((hw2 0 (by omega)).symm.trans (hidx_eq _ _
                (by rw [if_neg (hge1 _ (by omega)), if_neg (by dsimp [q₂]; omega)]; omega)))
          · cases isNeg
            · have hp : s₂ + 3 = s₁ + 2 ∨ s₂ + 3 = q₂ := Or.inr rfl
              rw [if_pos hp, hcw]; simp
            · rw [if_neg (by dsimp [q₂]; omega), hcw]
              simp only [↓reduceIte, show s₂ + 3 - (s₂ + 1) = 2 by omega,
                List.getElem_cons_succ, List.getElem_cons_zero]
              exact congrArg some ((hw2 1 (by omega)).symm.trans (hidx_eq _ _
                (by rw [if_neg (hge1 _ (by omega)), if_neg (by dsimp [q₂]; omega)]; omega)))
        · have hcw : cw[k] = some (z[k - (s₂ + 4)]'(by omega)) := by
            have hpl : (x.map some ++ [some a, some b, none] ++ y.map some ++
                (if isNeg then [none, some b, some a] else [some a, some b, none])).length =
                s₂ + 4 := by cases isNeg <;> simp [s₂] <;> omega
            simp only [cw, cloneTwin]
            rw [List.getElem_append_right (by omega), List.getElem_map]; congr 2; omega
          have hw : w[k - 2]'(by omega) = z[k - (s₂ + 4)]'(by omega) := by
            have hpl : (x ++ [a, b] ++ y ++ (if isNeg then [b, a] else [a,
              b])).length = s₂ + 2 := by
              cases isNeg <;> simp [s₂] <;> omega
            simp only [w, twinWord]
            rw [List.getElem_append_right (by omega)]
            simp only [hpl]; congr 1; omega
          have hn : ¬ (k = s₁ + 2 ∨ k = q₂) := by dsimp [q₂]; split_ifs <;> omega
          have hlt1 : ¬ (k < s₁ + 2) := by omega
          have hlt2 : ¬ (k < q₂) := by dsimp [q₂]; split_ifs <;> omega
          simp only [hn, hlt1, hlt2, ↓reduceIte, hcw, hw]

private lemma eraseTwo_getElem {α : Type*} (w : List α) {i₁ i₂ len : ℕ}
    (h12 : i₁ + len ≤ i₂) (h2 : i₂ + len ≤ w.length) :
    let w' := w.take i₁ ++ (w.drop (i₁ + len)).take (i₂ - (i₁ + len)) ++ w.drop (i₂ + len)
    w'.length = w.length - 2 * len ∧
    ∀ k (hk : k < w'.length),
      w'[k] = w[if k < i₁ then k else if k + len < i₂ then k + len else k + 2 * len]'(by
        have : w'.length = w.length - 2 * len := by simp [w']; omega
        split_ifs <;> omega) := by
  intro w'
  have hwl : w'.length = w.length - 2 * len := by simp [w']; omega
  refine ⟨hwl, fun k hk => ?_⟩
  by_cases h1 : k < i₁
  · simp only [h1, ↓reduceIte, w', List.append_assoc]
    rw [List.getElem_append_left (by simp; omega)]; simp
  · by_cases h2' : k + len < i₂
    · simp only [h1, h2', ↓reduceIte, w', List.append_assoc]
      rw [List.getElem_append_right (by simp; omega),
        List.getElem_append_left (by simp; omega)]
      simp [Nat.min_eq_left (by omega : i₁ ≤ w.length)]
      congr 1; omega
    · simp only [h1, h2', ↓reduceIte, w']
      rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_append, List.length_take, List.length_drop,
        Nat.min_eq_left (by omega : i₁ ≤ w.length),
        Nat.min_eq_left (by omega : i₂ - (i₁ + len) ≤ w.length - (i₁ + len)),
        List.getElem_drop]
      congr 1; omega

private lemma cloneTwin_caseA_arith {p k i₁ i₂ len s₁ q₂ : ℕ}
    (hp_range : (k < i₁ ∧ p = k) ∨ (i₁ ≤ k ∧ k + len < i₂ ∧ p = k + len + 1) ∨
      (i₁ ≤ k ∧ i₂ ≤ k + len ∧ p = k + 2 * len + 2))
    (hq2 : s₁ + 2 ≤ q₂ ∧ i₂ + 1 ≤ q₂ ∧ q₂ < i₂ + len + 2)
    (h1s : i₁ ≤ s₁) (h2s : s₁ + 2 ≤ i₁ + len) (h12 : i₁ + len ≤ i₂) :
    ¬ (p = s₁ + 2 ∨ p = q₂) ∧
      (if p < s₁ + 2 then p else if p < q₂ then p - 1 else p - 2) =
        (if k < i₁ then k else if k + len < i₂ then k + len else k + 2 * len) := by
  refine ⟨by omega, ?_⟩
  rcases hp_range with ⟨h1, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩
  · rw [if_pos (by omega), if_pos h1]
  · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos h2]; omega
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega

private lemma maxReducesIn_to_reducesIn {α : Type*} {t : ℕ} {u v : List α}
    (h : MaximalReducesIn t u v) : ReducesIn t u v := by
  induction h with
  | zero x => exact .zero x
  | succ hm _ ih =>
    obtain ⟨_, _, _, _, ho, rfl⟩ := hm
    exact .succ (reduces_of_occ ho.1) ih

private lemma cloneTwin_caseB_disj {isNeg isRet : Bool} {i₁ i₂ len s₁ s₂ : ℕ}
    (h12 : i₁ + len ≤ i₂) (hs12 : s₁ + 2 ≤ s₂) (hpos : 0 < len)
    (hiff_a : ∀ j, j < len →
      (i₂ + j = s₁ ∨ i₂ + j = (if isNeg then s₂ + 1 else s₂) ↔
        i₁ + (if isRet then len - 1 - j else j) = s₁ ∨
        i₁ + (if isRet then len - 1 - j else j) = (if isNeg then s₂ + 1 else s₂)))
    (hiff_b : ∀ j, j < len →
      (i₂ + j = s₁ + 1 ∨ i₂ + j = (if isNeg then s₂ else s₂ + 1) ↔
        i₁ + (if isRet then len - 1 - j else j) = s₁ + 1 ∨
        i₁ + (if isRet then len - 1 - j else j) = (if isNeg then s₂ else s₂ + 1)))
    (h1out : i₁ + len ≤ s₁ ∨ s₁ + 2 ≤ i₁) :
    (i₁ + len ≤ s₁ ∨ (s₁ + 2 ≤ i₁ ∧ i₁ + len ≤ s₂) ∨ s₂ + 2 ≤ i₁) ∧
    (i₂ + len ≤ s₁ ∨ (s₁ + 2 ≤ i₂ ∧ i₂ + len ≤ s₂) ∨ s₂ + 2 ≤ i₂) := by
  let part : ℕ → ℕ := fun j => if isRet then len - 1 - j else j
  have hpt : ∀ j, j < len → part j < len := fun j hj => by dsimp [part]; split_ifs <;> omega
  have hinv : ∀ j, j < len → part (part j) = j := fun j hj => by
    dsimp [part]; split_ifs <;> omega
  have hiff_a' : ∀ j, j < len →
      (i₂ + j = s₁ ∨ i₂ + j = (if isNeg then s₂ + 1 else s₂) ↔
        i₁ + part j = s₁ ∨ i₁ + part j = (if isNeg then s₂ + 1 else s₂)) := hiff_a
  have hiff_b' : ∀ j, j < len →
      (i₂ + j = s₁ + 1 ∨ i₂ + j = (if isNeg then s₂ else s₂ + 1) ↔
        i₁ + part j = s₁ + 1 ∨ i₁ + part j = (if isNeg then s₂ else s₂ + 1)) := hiff_b
  have hn1 : ∀ p, (p = s₁ ∨ p = s₁ + 1 ∨ p = s₂ ∨ p = s₂ + 1) → ¬ (i₁ ≤ p ∧ p < i₁ + len) := by
    rintro p (hp | hp | hp | hp) ⟨g1, g2⟩
    · omega
    · omega
    · have hlt : s₂ - i₁ < len := by omega
      have h1 := hpt (s₂ - i₁) hlt
      have hi := hinv (s₂ - i₁) hlt
      cases isNeg
      · have h := (hiff_a' (part (s₂ - i₁)) h1).mpr (by rw [hi]; exact Or.inr (by simp; omega))
        simp only [Bool.false_eq_true, ↓reduceIte] at h; omega
      · have h := (hiff_b' (part (s₂ - i₁)) h1).mpr (by rw [hi]; exact Or.inr (by simp; omega))
        simp only [↓reduceIte] at h; omega
    · have hlt : s₂ + 1 - i₁ < len := by omega
      have h1 := hpt (s₂ + 1 - i₁) hlt
      have hi := hinv (s₂ + 1 - i₁) hlt
      cases isNeg
      · have h := (hiff_b' (part (s₂ + 1 - i₁)) h1).mpr (by rw [hi]; exact Or.inr (by simp; omega))
        simp only [Bool.false_eq_true, ↓reduceIte] at h; omega
      · have h := (hiff_a' (part (s₂ + 1 - i₁)) h1).mpr (by rw [hi]; exact Or.inr (by simp; omega))
        simp only [↓reduceIte] at h; omega
  have hn1_0 := hn1 s₁ (Or.inl rfl)
  have hn1_1 := hn1 (s₁ + 1) (Or.inr (Or.inl rfl))
  have hn1_2 := hn1 s₂ (Or.inr (Or.inr (Or.inl rfl)))
  have hn1_3 := hn1 (s₂ + 1) (Or.inr (Or.inr (Or.inr rfl)))
  have hn2 : ∀ p, (p = s₁ ∨ p = s₁ + 1 ∨ p = s₂ ∨ p = s₂ + 1) → ¬ (i₂ ≤ p ∧ p < i₂ + len) := by
    rintro p (hp | hp | hp | hp) ⟨g1, g2⟩
    · have h := (hiff_a' (s₁ - i₂) (by omega)).mp (Or.inl (by omega))
      have := hpt (s₁ - i₂) (by omega)
      cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> omega
    · have h := (hiff_b' (s₁ + 1 - i₂) (by omega)).mp (Or.inl (by omega))
      have := hpt (s₁ + 1 - i₂) (by omega)
      cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> omega
    · have := hpt (s₂ - i₂) (by omega)
      cases isNeg
      · have h := (hiff_a' (s₂ - i₂) (by omega)).mp (Or.inr (by simp; omega))
        simp only [Bool.false_eq_true, ↓reduceIte] at h; omega
      · have h := (hiff_b' (s₂ - i₂) (by omega)).mp (Or.inr (by simp; omega))
        simp only [↓reduceIte] at h; omega
    · have := hpt (s₂ + 1 - i₂) (by omega)
      cases isNeg
      · have h := (hiff_b' (s₂ + 1 - i₂) (by omega)).mp (Or.inr (by simp; omega))
        simp only [Bool.false_eq_true, ↓reduceIte] at h; omega
      · have h := (hiff_a' (s₂ + 1 - i₂) (by omega)).mp (Or.inr (by simp; omega))
        simp only [↓reduceIte] at h; omega
  have := hn1 s₁ (Or.inl rfl); have := hn1 (s₁ + 1) (Or.inr (Or.inl rfl))
  have := hn1 s₂ (Or.inr (Or.inr (Or.inl rfl))); have := hn1 (s₂ + 1) (Or.inr (Or.inr (Or.inr rfl)))
  have := hn2 s₁ (Or.inl rfl); have := hn2 (s₁ + 1) (Or.inr (Or.inl rfl))
  have := hn2 s₂ (Or.inr (Or.inr (Or.inl rfl))); have := hn2 (s₂ + 1) (Or.inr (Or.inr (Or.inr rfl)))
  omega

private lemma cloneTwin_caseB_twin {α : Type*} {isNeg : Bool} {w w₁ : List α} {a b : α}
    {i₁ i₂ len s₁ s₂ : ℕ}
    (h12 : i₁ + len ≤ i₂) (h2 : i₂ + len ≤ w.length) (hs12 : s₁ + 2 ≤ s₂) (hs2 : s₂ + 2 ≤ w.length)
    (hw₁ : w₁ = w.take i₁ ++ (w.drop (i₁ + len)).take (i₂ - (i₁ + len)) ++ w.drop (i₂ + len))
    (ha_iff : ∀ k (hk : k < w.length), w[k] = a ↔ k = s₁ ∨ k = (if isNeg then s₂ + 1 else s₂))
    (hb_iff : ∀ k (hk : k < w.length), w[k] = b ↔ k = s₁ + 1 ∨ k = (if isNeg then s₂ else s₂ + 1))
    (hdisj : (i₁ + len ≤ s₁ ∨ (s₁ + 2 ≤ i₁ ∧ i₁ + len ≤ s₂) ∨ s₂ + 2 ≤ i₁) ∧
      (i₂ + len ≤ s₁ ∨ (s₁ + 2 ≤ i₂ ∧ i₂ + len ≤ s₂) ∨ s₂ + 2 ≤ i₂)) :
    let s₁' := s₁ - (if i₁ + len ≤ s₁ then len else 0) - (if i₂ + len ≤ s₁ then len else 0)
    let s₂' := s₂ - (if i₁ + len ≤ s₂ then len else 0) - (if i₂ + len ≤ s₂ then len else 0)
    w₁ = twinWord isNeg (w₁.take s₁') ((w₁.drop (s₁' + 2)).take (s₂' - (s₁' + 2)))
      (w₁.drop (s₂' + 2)) a b := by
  intro s₁' s₂'
  subst hw₁
  obtain ⟨hl_w, hg_w⟩ := eraseTwo_getElem w h12 h2
  have hs_bd : s₁' + 2 ≤ s₂' ∧
      s₂' + 2 ≤ (w.take i₁ ++ (w.drop (i₁ + len)).take (i₂ - (i₁ + len)) ++
        w.drop (i₂ + len)).length := by
    rw [hl_w]; dsimp only [s₁', s₂']; split_ifs <;> omega
  have h1a : (w.take i₁ ++ (w.drop (i₁ + len)).take (i₂ - (i₁ + len)) ++
      w.drop (i₂ + len))[s₁']'(by omega) = a := by
    rw [hg_w s₁' (by omega)]
    exact (ha_iff _ _).mpr (Or.inl (by dsimp only [s₁']; split_ifs <;> omega))
  have h1b : (w.take i₁ ++ (w.drop (i₁ + len)).take (i₂ - (i₁ + len)) ++
      w.drop (i₂ + len))[s₁' + 1]'(by omega) = b := by
    rw [hg_w (s₁' + 1) (by omega)]
    exact (hb_iff _ _).mpr (Or.inl (by dsimp only [s₁']; split_ifs <;> omega))
  set w₁ := w.take i₁ ++ (w.drop (i₁ + len)).take (i₂ - (i₁ + len)) ++ w.drop (i₂ + len)
  have h1a' : w₁[s₁']'(by omega) = a := h1a
  have h1b' : w₁[s₁' + 1]'(by omega) = b := h1b
  have hpair1 : (w₁.drop s₁').take 2 = [a, b] :=
    List.ext_getElem (by simp; omega) fun m _ hm2 => by
      rcases (show m = 0 ∨ m = 1 by simp at hm2; omega) with rfl | rfl
      · simp only [List.getElem_take, List.getElem_drop, Nat.add_zero]; exact h1a'
      · simp only [List.getElem_take, List.getElem_drop]; exact h1b'
  have h20 : (w.take i₁ ++ (w.drop (i₁ + len)).take (i₂ - (i₁ + len)) ++
      w.drop (i₂ + len))[s₂']'(by omega) = if isNeg then b else a := by
    rw [hg_w s₂' (by omega)]
    have hidx : (if s₂' < i₁ then s₂' else if s₂' + len < i₂ then s₂' + len
        else s₂' + 2 * len) = s₂ := by dsimp only [s₂']; split_ifs <;> omega
    cases isNeg
    · exact (ha_iff _ _).mpr (Or.inr hidx)
    · exact (hb_iff _ _).mpr (Or.inr hidx)
  have h21 : (w.take i₁ ++ (w.drop (i₁ + len)).take (i₂ - (i₁ + len)) ++
      w.drop (i₂ + len))[s₂' + 1]'(by omega) = if isNeg then a else b := by
    rw [hg_w (s₂' + 1) (by omega)]
    have hidx : (if s₂' + 1 < i₁ then s₂' + 1 else if s₂' + 1 + len < i₂
        then s₂' + 1 + len else s₂' + 1 + 2 * len) = s₂ + 1 := by
      dsimp only [s₂']; split_ifs <;> omega
    cases isNeg
    · exact (hb_iff _ _).mpr (Or.inr hidx)
    · exact (ha_iff _ _).mpr (Or.inr hidx)
  have h20' : w₁[s₂']'(by omega) = if isNeg then b else a := h20
  have h21' : w₁[s₂' + 1]'(by omega) = if isNeg then a else b := h21
  have hpair2 : (w₁.drop s₂').take 2 = if isNeg then [b, a] else [a, b] :=
    List.ext_getElem (by cases isNeg <;> simp <;> omega) fun m hm1 _ => by
      rcases (show m = 0 ∨ m = 1 by simp at hm1; omega) with rfl | rfl
      · cases isNeg <;>
          (simp only [List.getElem_take, List.getElem_drop, Nat.add_zero]; exact h20')
      · cases isNeg <;> (simp only [List.getElem_take, List.getElem_drop]; exact h21')
  simpa only [twinWord, hpair1, hpair2] using slice_decomp w₁ hs_bd.1 hs_bd.2

private lemma cloneTwin_caseB_occ {α : Type*} {isNeg ret : Bool} {w : List α} {cw : List (Option α)}
    {i₁ i₂ len s₁ s₂ : ℕ}
    (hpos : 0 < len) (h12 : i₁ + len ≤ i₂) (h2 : i₂ + len ≤ w.length)
    (hs12 : s₁ + 2 ≤ s₂) (hs2 : s₂ + 2 ≤ w.length) (hcwl : cw.length = w.length + 2)
    (hcw_get : ∀ k (hk : k < cw.length),
      let q₂ := if isNeg then s₂ + 1 else s₂ + 3
      cw[k] = if h : k = s₁ + 2 ∨ k = q₂ then none
        else some (w[if k < s₁ + 2 then k else if k < q₂ then k - 1 else k - 2]'(by
          dsimp only [q₂] at h ⊢; split_ifs at h ⊢ <;> omega)))
    (hmatch : ∀ m (hm : m < len),
      w[i₂ + m]'(by omega) = w[i₁ + (if ret then len - 1 - m else m)]'(by split_ifs <;> omega))
    (hdisj : (i₁ + len ≤ s₁ ∨ (s₁ + 2 ≤ i₁ ∧ i₁ + len ≤ s₂) ∨ s₂ + 2 ≤ i₁) ∧
      (i₂ + len ≤ s₁ ∨ (s₁ + 2 ≤ i₂ ∧ i₂ + len ≤ s₂) ∨ s₂ + 2 ≤ i₂)) :
    let j₁ := i₁ + (if s₁ + 2 ≤ i₁ then 1 else 0) + (if s₂ + 2 ≤ i₁ then 1 else 0)
    let j₂ := i₂ + (if s₁ + 2 ≤ i₂ then 1 else 0) + (if s₂ + 2 ≤ i₂ then 1 else 0)
    IsPatternOcc cw j₁ j₂ len ret := by
  intro j₁ j₂
  let q₂ := if isNeg then s₂ + 1 else s₂ + 3
  have hbd : j₁ + len ≤ j₂ ∧ j₂ + len ≤ cw.length := by dsimp only [j₁, j₂]; split_ifs <;> omega
  refine (isPatternOcc_iff_getElem cw j₁ j₂ len ret).mpr ⟨hpos, hbd.1, hbd.2, fun m hm => ?_⟩
  let pm := if ret then len - 1 - m else m
  have hpm : pm < len := by dsimp only [pm]; split_ifs <;> omega
  have hn2 : ¬ (j₂ + m = s₁ + 2 ∨ j₂ + m = (if isNeg then s₂ + 1 else s₂ + 3)) := by
    dsimp only [j₂]; split_ifs <;> omega
  have hn1 : ¬ (j₁ + pm = s₁ + 2 ∨ j₁ + pm = (if isNeg then s₂ + 1 else s₂ + 3)) := by
    dsimp only [j₁]; split_ifs <;> omega
  have hg2' : cw[j₂ + m] = _ := (hcw_get (j₂ + m) (by omega)).trans (dif_neg hn2)
  have hg1' : cw[j₁ + pm] = _ := (hcw_get (j₁ + pm) (by omega)).trans (dif_neg hn1)
  change cw[j₂ + m] = cw[j₁ + pm]
  rw [hg2', hg1']
  refine congrArg some ?_
  have hi2 : (if j₂ + m < s₁ + 2 then j₂ + m else if j₂ + m < q₂ then j₂ + m - 1
      else j₂ + m - 2) = i₂ + m := by dsimp only [j₂, q₂]; split_ifs <;> omega
  have hi1 : (if j₁ + pm < s₁ + 2 then j₁ + pm else if j₁ + pm < q₂ then j₁ + pm - 1
      else j₁ + pm - 2) = i₁ + pm := by dsimp only [j₁, q₂]; split_ifs <;> omega
  have hidx : ∀ {u v} (hu : u < w.length) (hv : v < w.length), u = v → w[u] = w[v] :=
    by rintro u _ _ _ rfl; rfl
  exact (hidx _ (by omega) hi2).trans ((hmatch m hm).trans (hidx (by omega) _ hi1.symm))

private lemma cloneTwin_caseB_res_idx (isNeg : Bool) (i₁ i₂ len s₁ s₂ k : ℕ)
    (h12 : i₁ + len ≤ i₂) (hs12 : s₁ + 2 ≤ s₂)
    (hall_disj : (i₁ + len ≤ s₁ ∨ (s₁ + 2 ≤ i₁ ∧ i₁ + len ≤ s₂) ∨ s₂ + 2 ≤ i₁) ∧
      (i₂ + len ≤ s₁ ∨ (s₁ + 2 ≤ i₂ ∧ i₂ + len ≤ s₂) ∨ s₂ + 2 ≤ i₂)) :
    let j₁ := i₁ + (if s₁ + 2 ≤ i₁ then 1 else 0) + (if s₂ + 2 ≤ i₁ then 1 else 0)
    let j₂ := i₂ + (if s₁ + 2 ≤ i₂ then 1 else 0) + (if s₂ + 2 ≤ i₂ then 1 else 0)
    let s₁' := s₁ - (if i₁ + len ≤ s₁ then len else 0) - (if i₂ + len ≤ s₁ then len else 0)
    let s₂' := s₂ - (if i₁ + len ≤ s₂ then len else 0) - (if i₂ + len ≤ s₂ then len else 0)
    let q₂ := if isNeg then s₂ + 1 else s₂ + 3
    let q₂' := if isNeg then s₂' + 1 else s₂' + 3
    let u := if k < j₁ then k else if k + len < j₂ then k + len else k + 2 * len
    let idx := if k < s₁' + 2 then k else if k < q₂' then k - 1 else k - 2
    ((u = s₁ + 2 ∨ u = q₂) ↔ (k = s₁' + 2 ∨ k = q₂')) ∧
      (¬ (k = s₁' + 2 ∨ k = q₂') →
        (if u < s₁ + 2 then u else if u < q₂ then u - 1 else u - 2) =
          (if idx < i₁ then idx else if idx + len < i₂ then idx + len else idx + 2 * len)) := by
  intro j₁ j₂ s₁' s₂' q₂ q₂' u idx
  have hred : ∀ (j₁' j₂' s₁'' s₂'' q₂'' q₂''' : ℕ),
      j₁ = j₁' → j₂ = j₂' → s₁' = s₁'' → s₂' = s₂'' → q₂ = q₂'' → q₂' = q₂''' →
      (j₁' + len ≤ j₂') →
      (q₂'' = s₂ + 1 ∧ q₂''' = s₂'' + 1 ∨ q₂'' = s₂ + 3 ∧ q₂''' = s₂'' + 3) →
      ((j₁' = i₁ ∧ j₂' = i₂ ∧ s₁'' + 2 * len = s₁ ∧ s₂'' + 2 * len = s₂ ∧ i₂ + len ≤ s₁) ∨
       (j₁' = i₁ ∧ j₂' = i₂ + 1 ∧ s₁'' + len = s₁ ∧ s₂'' + 2 * len = s₂ ∧
         i₁ + len ≤ s₁ ∧ s₁ + 2 ≤ i₂ ∧ i₂ + len ≤ s₂) ∨
       (j₁' = i₁ ∧ j₂' = i₂ + 2 ∧ s₁'' + len = s₁ ∧ s₂'' + len = s₂ ∧
         i₁ + len ≤ s₁ ∧ s₂ + 2 ≤ i₂) ∨
       (j₁' = i₁ + 1 ∧ j₂' = i₂ + 1 ∧ s₁'' = s₁ ∧ s₂'' + 2 * len = s₂ ∧
         s₁ + 2 ≤ i₁ ∧ i₂ + len ≤ s₂) ∨
       (j₁' = i₁ + 1 ∧ j₂' = i₂ + 2 ∧ s₁'' = s₁ ∧ s₂'' + len = s₂ ∧
         s₁ + 2 ≤ i₁ ∧ i₁ + len ≤ s₂ ∧ s₂ + 2 ≤ i₂) ∨
       (j₁' = i₁ + 2 ∧ j₂' = i₂ + 2 ∧ s₁'' = s₁ ∧ s₂'' = s₂ ∧ s₂ + 2 ≤ i₁)) →
      ((u = s₁ + 2 ∨ u = q₂) ↔ (k = s₁' + 2 ∨ k = q₂')) ∧
        (¬ (k = s₁' + 2 ∨ k = q₂') →
          (if u < s₁ + 2 then u else if u < q₂ then u - 1 else u - 2) =
            (if idx < i₁ then idx else if idx + len < i₂ then idx + len else idx + 2 * len)) := by
    intro j₁' j₂' s₁'' s₂'' q₂'' q₂''' hj1 hj2 hs1' hs2' hq2 hq2' hj12 hqq hcases
    have hu : (k < j₁' ∧ u = k) ∨ (j₁' ≤ k ∧ k + len < j₂' ∧ u = k + len) ∨
        (j₂' ≤ k + len ∧ u = k + 2 * len) := by dsimp only [u]; rw [hj1, hj2]; split_ifs <;> omega
    have hi : (k < s₁'' + 2 ∧ idx = k) ∨ (s₁'' + 2 ≤ k ∧ k < q₂''' ∧ idx = k - 1) ∨
        (s₁'' + 2 ≤ k ∧ q₂''' ≤ k ∧ idx = k - 2) := by
      dsimp only [idx]; rw [hs1', hq2']; split_ifs <;> omega
    rw [hs1', hq2, hq2']
    clear_value j₁ j₂ s₁' s₂' q₂ q₂' u idx
    clear hj1 hj2 hs1' hs2' hq2 hq2' hall_disj
    refine ⟨⟨?_, ?_⟩, fun hnone => ?_⟩
    · rcases hcases with _ | _ | _ | _ | _ | _ <;> omega
    · rcases hcases with _ | _ | _ | _ | _ | _ <;> omega
    · have hgoal (r t' : ℕ)
          (hr : (u < s₁ + 2 ∧ r = u) ∨ (s₁ + 2 ≤ u ∧ u < q₂'' ∧ r = u - 1) ∨
            (s₁ + 2 ≤ u ∧ q₂'' ≤ u ∧ r = u - 2))
          (ht : (idx < i₁ ∧ t' = idx) ∨ (i₁ ≤ idx ∧ idx + len < i₂ ∧ t' = idx + len) ∨
            (i₁ ≤ idx ∧ i₂ ≤ idx + len ∧ t' = idx + 2 * len)) : r = t' := by
        rcases hcases with _ | _ | _ | _ | _ | _ <;> omega
      exact hgoal _ _ (by split_ifs <;> omega) (by split_ifs <;> omega)
  have hj12 : j₁ + len ≤ j₂ := by
    have : (if s₁ + 2 ≤ i₁ then 1 else 0) ≤ (if s₁ + 2 ≤ i₂ then 1 else 0) := by
      split_ifs <;> omega
    have : (if s₂ + 2 ≤ i₁ then 1 else 0) ≤ (if s₂ + 2 ≤ i₂ then 1 else 0) := by
      split_ifs <;> omega
    dsimp only [j₁, j₂]; omega
  refine hred j₁ j₂ s₁' s₂' q₂ q₂' rfl rfl rfl rfl rfl rfl hj12
    (by cases isNeg <;> simp [q₂, q₂']) ?_
  dsimp only [j₁, j₂, s₁', s₂']
  rcases hall_disj with ⟨h1 | ⟨h1a, h1b⟩ | h1, h2 | ⟨h2a, h2b⟩ | h2⟩
  · left
    simp only [if_neg (show ¬ s₁ + 2 ≤ i₁ by omega), if_neg (show ¬ s₂ + 2 ≤ i₁ by omega),
      if_neg (show ¬ s₁ + 2 ≤ i₂ by omega), if_neg (show ¬ s₂ + 2 ≤ i₂ by omega),
      if_pos h1, if_pos h2, if_pos (show i₁ + len ≤ s₂ by omega),
      if_pos (show i₂ + len ≤ s₂ by omega)]
    exact ⟨rfl, rfl, by omega, by omega, h2⟩
  · right; left
    simp only [if_neg (show ¬ s₁ + 2 ≤ i₁ by omega), if_neg (show ¬ s₂ + 2 ≤ i₁ by omega),
      if_pos h2a, if_neg (show ¬ s₂ + 2 ≤ i₂ by omega), if_pos h1,
      if_neg (show ¬ i₂ + len ≤ s₁ by omega), if_pos (show i₁ + len ≤ s₂ by omega), if_pos h2b]
    exact ⟨rfl, trivial, by omega, by omega, h1, h2a, h2b⟩
  · right; right; left
    simp only [if_neg (show ¬ s₁ + 2 ≤ i₁ by omega), if_neg (show ¬ s₂ + 2 ≤ i₁ by omega),
      if_pos (show s₁ + 2 ≤ i₂ by omega), if_pos h2, if_pos h1,
      if_neg (show ¬ i₂ + len ≤ s₁ by omega), if_pos (show i₁ + len ≤ s₂ by omega),
      if_neg (show ¬ i₂ + len ≤ s₂ by omega)]
    exact ⟨rfl, trivial, by omega, by omega, h1, h2⟩
  · omega
  · right; right; right; left
    simp only [if_pos h1a, if_neg (show ¬ s₂ + 2 ≤ i₁ by omega), if_pos h2a,
      if_neg (show ¬ s₂ + 2 ≤ i₂ by omega), if_neg (show ¬ i₁ + len ≤ s₁ by omega),
      if_neg (show ¬ i₂ + len ≤ s₁ by omega), if_pos h1b, if_pos h2b]
    exact ⟨trivial, trivial, rfl, by omega, h1a, h2b⟩
  · right; right; right; right; left
    simp only [if_pos h1a, if_neg (show ¬ s₂ + 2 ≤ i₁ by omega),
      if_pos (show s₁ + 2 ≤ i₂ by omega), if_pos h2, if_neg (show ¬ i₁ + len ≤ s₁ by omega),
      if_neg (show ¬ i₂ + len ≤ s₁ by omega), if_pos h1b, if_neg (show ¬ i₂ + len ≤ s₂ by omega)]
    exact ⟨trivial, trivial, rfl, by omega, h1a, h1b, h2⟩
  · omega
  · omega
  · right; right; right; right; right
    simp only [if_pos (show s₁ + 2 ≤ i₁ by omega), if_pos h1,
      if_pos (show s₁ + 2 ≤ i₂ by omega), if_pos h2, if_neg (show ¬ i₁ + len ≤ s₁ by omega),
      if_neg (show ¬ i₂ + len ≤ s₁ by omega), if_neg (show ¬ i₁ + len ≤ s₂ by omega),
      if_neg (show ¬ i₂ + len ≤ s₂ by omega)]
    exact ⟨trivial, trivial, rfl, rfl, h1⟩

private lemma cloneTwin_caseB_res {α : Type*} {isNeg : Bool} {w w₁ : List α}
    {cw : List (Option α)} {a b : α} {i₁ i₂ len s₁ s₂ : ℕ}
    (h12 : i₁ + len ≤ i₂) (h2 : i₂ + len ≤ w.length)
    (hs12 : s₁ + 2 ≤ s₂) (hs2 : s₂ + 2 ≤ w.length) (hcwl : cw.length = w.length + 2)
    (hcw_get : ∀ k (hk : k < cw.length),
      let q₂ := if isNeg then s₂ + 1 else s₂ + 3
      cw[k] = if h : k = s₁ + 2 ∨ k = q₂ then none
        else some (w[if k < s₁ + 2 then k else if k < q₂ then k - 1 else k - 2]'(by
          dsimp only [q₂] at h ⊢; split_ifs at h ⊢ <;> omega)))
    (hw₁ : w₁ = w.take i₁ ++ (w.drop (i₁ + len)).take (i₂ - (i₁ + len)) ++ w.drop (i₂ + len))
    (hall_disj : (i₁ + len ≤ s₁ ∨ (s₁ + 2 ≤ i₁ ∧ i₁ + len ≤ s₂) ∨ s₂ + 2 ≤ i₁) ∧
      (i₂ + len ≤ s₁ ∨ (s₁ + 2 ≤ i₂ ∧ i₂ + len ≤ s₂) ∨ s₂ + 2 ≤ i₂))
    (hw₁_twin :
      let s₁' := s₁ - (if i₁ + len ≤ s₁ then len else 0) - (if i₂ + len ≤ s₁ then len else 0)
      let s₂' := s₂ - (if i₁ + len ≤ s₂ then len else 0) - (if i₂ + len ≤ s₂ then len else 0)
      w₁ = twinWord isNeg (w₁.take s₁') ((w₁.drop (s₁' + 2)).take (s₂' - (s₁' + 2)))
        (w₁.drop (s₂' + 2)) a b) :
    let j₁ := i₁ + (if s₁ + 2 ≤ i₁ then 1 else 0) + (if s₂ + 2 ≤ i₁ then 1 else 0)
    let j₂ := i₂ + (if s₁ + 2 ≤ i₂ then 1 else 0) + (if s₂ + 2 ≤ i₂ then 1 else 0)
    let s₁' := s₁ - (if i₁ + len ≤ s₁ then len else 0) - (if i₂ + len ≤ s₁ then len else 0)
    let s₂' := s₂ - (if i₁ + len ≤ s₂ then len else 0) - (if i₂ + len ≤ s₂ then len else 0)
    cw.take j₁ ++ (cw.drop (j₁ + len)).take (j₂ - (j₁ + len)) ++ cw.drop (j₂ + len) =
      cloneTwin isNeg (w₁.take s₁') ((w₁.drop (s₁' + 2)).take (s₂' - (s₁' + 2)))
        (w₁.drop (s₂' + 2)) a b := by
  intro j₁ j₂ s₁' s₂'
  let x₁ := w₁.take s₁'
  let y₁ := (w₁.drop (s₁' + 2)).take (s₂' - (s₁' + 2))
  let z₁ := w₁.drop (s₂' + 2)
  obtain ⟨hl_w, hg_w⟩ := eraseTwo_getElem w h12 h2
  have hbd : j₁ + len ≤ j₂ ∧ j₂ + len ≤ cw.length := by
    dsimp only [j₁, j₂]; split_ifs <;> omega
  obtain ⟨hl_c, hg_c⟩ := eraseTwo_getElem cw hbd.1 hbd.2
  obtain ⟨hcw1l, hcw1_get⟩ := cloneTwin_getElem isNeg x₁ y₁ z₁ a b
  have hx1l : x₁.length = s₁' := by
    simp only [x₁, List.length_take, hw₁, hl_w]; dsimp only [s₁']; split_ifs <;> omega
  have hy1l : x₁.length + 2 + y₁.length = s₂' := by
    simp only [x₁, y₁, List.length_take, List.length_drop, hw₁, hl_w]
    dsimp only [s₁', s₂']; split_ifs <;> omega
  have hw1l : (twinWord isNeg x₁ y₁ z₁ a b).length = w.length - 2 * len := by
    rw [← hw₁_twin, hw₁, hl_w]
  apply List.ext_getElem (by rw [hl_c, hcw1l, hw1l, hcwl]; omega)
  intro k hk1 hk2
  rw [hg_c k hk1, hcw_get, hcw1_get k hk2]
  have hy1l' : s₁' + 2 + y₁.length = s₂' := by rwa [hx1l] at hy1l
  simp only [hx1l, hy1l']
  have htw_get : ∀ idx (hidx : idx < (twinWord isNeg x₁ y₁ z₁ a b).length),
      (twinWord isNeg x₁ y₁ z₁ a b)[idx] =
      w[if idx < i₁ then idx else if idx + len < i₂ then idx + len
        else idx + 2 * len]'(by rw [hw1l] at hidx; split_ifs <;> omega) := by
    intro idx hidx
    have h1' : (twinWord isNeg x₁ y₁ z₁ a b)[idx] = w₁[idx]'(hw₁_twin ▸ hidx) := by
      congr 1; exact hw₁_twin.symm
    rw [h1']; cases hw₁; exact hg_w idx _
  obtain ⟨hnone_iff, hval_eq⟩ := cloneTwin_caseB_res_idx isNeg i₁ i₂ len s₁ s₂ k h12 hs12 hall_disj
  by_cases hnone : k = s₁' + 2 ∨ k = (if isNeg then s₂' + 1 else s₂' + 3)
  · rw [dif_pos (hnone_iff.mpr hnone), if_pos hnone]
  · rw [dif_neg (mt hnone_iff.mp hnone), if_neg hnone]; congr 1
    rw [htw_get]; congr 1
    exact hval_eq hnone

private lemma cloneTwin_no_b_only {α : Type*} {isNeg ret : Bool} {x y z : List α} {a b : α}
    {i₂ len : ℕ}
    (hpos : 0 < len) (h12 : x.length + 1 + len ≤ i₂)
    (h2 : i₂ + len ≤ (twinWord isNeg x y z a b).length)
    (hs12 : x.length + 2 ≤ x.length + 2 + y.length)
    (hs2 : x.length + 2 + y.length + 2 ≤ (twinWord isNeg x y z a b).length)
    (ha_iff : ∀ k (hk : k < (twinWord isNeg x y z a b).length),
      (twinWord isNeg x y z a b)[k] = a ↔
        k = x.length ∨ k = (if isNeg then x.length + 2 + y.length + 1
          else x.length + 2 + y.length))
    (hb_iff : ∀ k (hk : k < (twinWord isNeg x y z a b).length),
      (twinWord isNeg x y z a b)[k] = b ↔
        k = x.length + 1 ∨ k = (if isNeg then x.length + 2 + y.length
          else x.length + 2 + y.length + 1))
    (hmatch : ∀ j (hj : j < len),
      (twinWord isNeg x y z a b)[i₂ + j]'(by omega) =
        (twinWord isNeg x y z a b)[x.length + 1 + (if ret then len - 1 - j else j)]'(by
          split_ifs <;> omega))
    (htwin_occ : IsPatternOcc (twinWord isNeg x y z a b) x.length
      (x.length + 2 + y.length) 2 isNeg)
    (hnot_max : ∀ j₁ j₂ len' ret',
      IsPatternOcc (twinWord isNeg x y z a b) j₁ j₂ len' ret' →
      len < len' → j₁ ≤ x.length + 1 → x.length + 1 + len ≤ j₁ + len' →
      j₂ ≤ i₂ → i₂ + len ≤ j₂ + len' → False) : False := by
  set w := twinWord isNeg x y z a b
  let s₁ := x.length
  let s₂ := x.length + 2 + y.length
  let i₁ := s₁ + 1
  have hi1 : i₁ = s₁ + 1 := rfl
  let part : ℕ → ℕ := fun j => if ret then len - 1 - j else j
  have hinv : ∀ j, j < len → part (part j) = j := fun j hj => by dsimp [part]; split_ifs <;> omega
  let a₂ := if isNeg then s₂ + 1 else s₂
  let b₂ := if isNeg then s₂ else s₂ + 1
  have hiff_a : ∀ j (hj : j < len),
      (i₂ + j = s₁ ∨ i₂ + j = a₂) ↔ (i₁ + part j = s₁ ∨ i₁ + part j = a₂) := fun j hj => by
    rw [← ha_iff (i₂ + j) (by omega), ← ha_iff (i₁ + part j) (by dsimp [part]; split_ifs <;> omega)]
    exact ⟨fun h => (hmatch j hj).symm.trans h, fun h => (hmatch j hj).trans h⟩
  have hiff_b : ∀ j (hj : j < len),
      (i₂ + j = s₁ + 1 ∨ i₂ + j = b₂) ↔ (i₁ + part j = s₁ + 1 ∨ i₁ + part j = b₂) := fun j hj => by
    rw [← hb_iff (i₂ + j) (by omega), ← hb_iff (i₁ + part j) (by dsimp [part]; split_ifs <;> omega)]
    exact ⟨fun h => (hmatch j hj).symm.trans h, fun h => (hmatch j hj).trans h⟩
  have hb2_in : i₂ + part 0 = b₂ := by
    have := (hiff_b (part 0) (by dsimp [part]; split_ifs <;> omega)).mpr
      (by rw [hinv 0 hpos]; exact Or.inl (by omega))
    rcases this with h | h
    · exfalso; dsimp [part] at h; split_ifs at h <;> omega
    · exact h
  have ha2_out : ¬ (i₁ ≤ a₂ ∧ a₂ < i₁ + len) ∧ ¬ (i₂ ≤ a₂ ∧ a₂ < i₂ + len) := by
    refine ⟨fun ⟨g1, g2⟩ => ?_, fun ⟨g1, g2⟩ => ?_⟩
    · have hm1 : part (a₂ - i₁) < len := by dsimp [part]; split_ifs <;> omega
      have := (hiff_a (part (a₂ - i₁)) hm1).mpr
        (by rw [hinv _ (by omega)]; exact Or.inr (by omega))
      dsimp [a₂, b₂, part] at *; split_ifs at * <;> omega
    · have := (hiff_a (a₂ - i₂) (by omega)).mp (Or.inr (by omega))
      dsimp [a₂, b₂, part] at *; split_ifs at * <;> omega
  cases isNeg <;> cases ret <;>
    simp only [a₂, b₂, part, Bool.false_eq_true, ↓reduceIte] at hb2_in ha2_out
  · -- `isNeg = false, ret = false`: extend left to `(s₁, s₂, len + 1, false)`!
    refine hnot_max s₁ s₂ (len +
      1) false ?_ (by omega) (by omega) (by omega) (by omega) (by omega)
    refine (isPatternOcc_iff_getElem w s₁ s₂ (len + 1) false).mpr
      ⟨by omega, by omega, by omega, fun m hm => ?_⟩
    cases m with
    | zero =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ((ha_iff s₂ (by omega)).mpr (Or.inr rfl)).trans ((ha_iff s₁ (by omega)).mpr
        (Or.inl rfl)).symm
    | succ m' =>
      have hm' := hmatch m' (by omega)
      simp only [Bool.false_eq_true, ↓reduceIte] at hm' ⊢
      change (twinWord false x y z a b)[s₂ + (m' + 1)] =
        (twinWord false x y z a b)[s₁ + (m' + 1)]
      convert hm' using 2 <;> omega
  · -- `isNeg = false, ret = true`: forces `len = 1, i₂ = s₂ + 1`; extend to `htwin_occ`!
    exact hnot_max s₁ s₂ 2 false htwin_occ (by omega) (by omega) (by omega) (by omega) (by
      omega)
  · -- `isNeg = true, ret = false`: forces `len = 1, i₂ = s₂`; extend to `htwin_occ`!
    exact hnot_max s₁ s₂ 2 true htwin_occ (by omega) (by omega) (by omega) (by omega) (by
      omega)
  · -- `isNeg = true, ret = true`: extend to `(s₁, i₂, len + 1, true)`!
    refine hnot_max s₁ i₂ (len +
      1) true ?_ (by omega) (by omega) (by omega) (by omega) (by omega)
    refine (isPatternOcc_iff_getElem w s₁ i₂ (len + 1) true).mpr
      ⟨by omega, by omega, by omega, fun m hm => ?_⟩
    by_cases hml : m < len
    · have := hmatch m hml
      simp only [↓reduceIte] at this ⊢
      convert this using 2; omega
    · have hme : m = len := by omega
      simp only [hme, ↓reduceIte, show len + 1 - 1 - len = 0 by omega, Nat.add_zero,
        show i₂ + len = s₂ + 1 by omega]
      exact ((ha_iff (s₂ + 1) (by omega)).mpr (Or.inr rfl)).trans
        ((ha_iff s₁ (by omega)).mpr (Or.inl rfl)).symm

private lemma maxReducesIn_cloneTwin {α : Type*} [DecidableEq α] :
    ∀ (t : ℕ) (isNeg : Bool) (x y z : List α) (a b : α), a ≠ b →
      IsGenDOW (twinWord isNeg x y z a b) →
      MaximalReducesIn t (twinWord isNeg x y z a b) [] →
      ReducesIn t (cloneTwin isNeg x y z a b) []
  | 0, isNeg, x, y, z, a, b, _, _, hm => by
    generalize he : twinWord isNeg x y z a b = u at hm
    cases hm
    simp [twinWord] at he
  | t + 1, isNeg, x, y, z, a, b, hab, hw, hm => by
    cases hm with
    | succ hmr hrest =>
      rename_i w₁
      obtain ⟨i₁, i₂, len, ret, hmo, hw₁⟩ := hmr
      obtain ⟨hwl, ha_iff, hb_iff⟩ := twinWord_pos_iff isNeg x y z hab hw
      obtain ⟨hpos, h12, h2, hmatch⟩ :=
        (isPatternOcc_iff_getElem (twinWord isNeg x y z a b) i₁ i₂ len ret).mp hmo.1
      obtain ⟨hcwl, hcw_get⟩ := cloneTwin_getElem isNeg x y z a b
      let w := twinWord isNeg x y z a b
      let cw := cloneTwin isNeg x y z a b
      let s₁ := x.length
      let s₂ := x.length + 2 + y.length
      have hs12 : s₁ + 2 ≤ s₂ := by dsimp [s₁, s₂]; omega
      have hwl' : (twinWord isNeg x y z a b).length = s₂ + 2 + z.length := hwl
      have h2' : i₂ + len ≤ (twinWord isNeg x y z a b).length := h2
      have hcwl' : (cloneTwin isNeg x y z a b).length =
        (twinWord isNeg x y z a b).length + 2 := hcwl
      change w.length = s₂ + 2 + z.length at hwl
      change i₂ + len ≤ w.length at h2
      change cw.length = w.length + 2 at hcwl
      let a₂ := if isNeg then s₂ + 1 else s₂
      let b₂ := if isNeg then s₂ else s₂ + 1
      let part (m : ℕ) : ℕ := if ret then len - 1 - m else m
      -- Symmetry of occurrence matching between `[i₁, i₁ + len)` and `[i₂, i₂ + len)`.
      have hiff_a : ∀ m (hm : m < len),
          (i₂ + m = s₁ ∨ i₂ + m = a₂) ↔ (i₁ + part m = s₁ ∨ i₁ + part m = a₂) := by
        intro m hm
        rw [← ha_iff (i₂ + m) (by omega),
          ← ha_iff (i₁ + part m) (by dsimp [part]; split_ifs <;> omega)]
        exact ⟨fun h => (hmatch m hm).symm.trans h, fun h => (hmatch m hm).trans h⟩
      have hiff_b : ∀ m (hm : m < len),
          (i₂ + m = s₁ + 1 ∨ i₂ + m = b₂) ↔ (i₁ + part m = s₁ + 1 ∨ i₁ + part m = b₂) := by
        intro m hm
        rw [← hb_iff (i₂ + m) (by omega),
          ← hb_iff (i₁ + part m) (by dsimp [part]; split_ifs <;> omega)]
        exact ⟨fun h => (hmatch m hm).symm.trans h, fun h => (hmatch m hm).trans h⟩
      have hinv : ∀ m (hm : m < len), part (part m) = m := by
        intro m hm; dsimp [part]; split_ifs <;> omega
      have hnot_max : ∀ j₁ j₂ len' ret', IsPatternOcc w j₁ j₂ len' ret' →
          j₁ ≤ i₁ → i₁ + len ≤ j₁ + len' → j₂ ≤ i₂ → i₂ + len ≤ j₂ + len' → len < len' → False :=
        fun j₁ j₂ len' ret' ho c1 c2 c3 c4 hlt => not_lt_of_ge (hmo.2 j₁ j₂ len' ret' ho c1 c2 c3
          c4) hlt
      -- The twin pair `(s₁, s₂, 2, isNeg)` itself is always a valid length-2 occurrence.
      have htwin_occ : IsPatternOcc w s₁ s₂ 2 isNeg := by
        refine (isPatternOcc_iff_getElem w s₁ s₂ 2 isNeg).mpr ⟨by omega, by omega, by omega, ?_⟩
        intro m hm
        rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
        · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
            show 2 - 1 - 0 = 1 by omega]
          · exact ((ha_iff s₂ (by omega)).mpr (Or.inr rfl)).trans ((ha_iff s₁ (by omega)).mpr
              (Or.inl rfl)).symm
          · exact ((hb_iff s₂ (by omega)).mpr (Or.inr rfl)).trans ((hb_iff (s₁ +
              1) (by omega)).mpr (Or.inl rfl)).symm
        · cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte, show 2 - 1 - 1 = 0 by omega,
            Nat.add_zero]
          · exact ((hb_iff (s₂ + 1) (by omega)).mpr (Or.inr rfl)).trans ((hb_iff (s₁ +
              1) (by omega)).mpr (Or.inl rfl)).symm
          · exact ((ha_iff (s₂ +
              1) (by omega)).mpr (Or.inr rfl)).trans ((ha_iff s₁ (by omega)).mpr (Or.inl rfl)).symm
      -- Maximality forbids splitting `[s₁, s₁ + 1]`!
      have hno_b_only : ¬ (i₁ = s₁ + 1) := fun hi1 => by
        subst hi1
        exact cloneTwin_no_b_only hpos h12 h2 hs12 (by omega) ha_iff hb_iff hmatch htwin_occ
          (fun j₁ j₂ l' r' ho hl b1 b2 b3 b4 => hnot_max j₁ j₂ l' r' ho b1 b2 b3 b4 hl)
      have hno_a_only : ¬ (i₁ + len = s₁ + 1) := by
        intro hi1
        have ha2_in : i₂ + part (len - 1) = a₂ := by
          have := (hiff_a (part (len - 1)) (by dsimp [part]; split_ifs <;> omega)).mpr
            (by rw [hinv _ (by omega)]; exact Or.inl (by omega))
          rcases this with h | h
          · exfalso; dsimp [part] at h; split_ifs at h <;> omega
          · exact h
        have hb2_out : ¬ (i₁ ≤ b₂ ∧ b₂ < i₁ + len) ∧ ¬ (i₂ ≤ b₂ ∧ b₂ < i₂ + len) := by
          refine ⟨fun ⟨g1, g2⟩ => ?_, fun ⟨g1, g2⟩ => ?_⟩
          · dsimp [b₂] at g1 g2; split_ifs at g1 g2 <;> omega
          · have := (hiff_b (b₂ - i₂) (by omega)).mp (Or.inr (by omega))
            dsimp [a₂, b₂, part] at *; split_ifs at * <;> omega
        cases isNeg <;> cases ret <;>
          simp only [a₂, b₂, part, Bool.false_eq_true, ↓reduceIte] at ha2_in hb2_out
        · -- `isNeg = false, ret = false`: extend right to `(i₁, i₂, len + 1, false)`!
          refine hnot_max i₁ i₂ (len +
            1) false ?_ (by omega) (by omega) (by omega) (by omega) (by omega)
          have hne_i2 : i₂ ≠ s₁ + 1 := fun he => by
            have hm0 : w[i₁]'(by omega) = w[i₂]'(by omega) := by
              simpa using (hmatch 0 (by omega)).symm
            have hlen1 : 1 ≤ len := by omega
            have hlt1 : i₁ < s₁ + 1 := by omega
            have hlt2 : i₁ < s₂ + 1 := by omega
            rcases (hb_iff i₁ (by omega)).mp
              (hm0.trans ((hb_iff i₂ (by omega)).mpr (Or.inl he))) with h | h
            · exact Nat.ne_of_lt hlt1 h
            · exact Nat.ne_of_lt hlt2 h
          have hi12 : i₁ + (len + 1) ≤ i₂ := by omega
          refine (isPatternOcc_iff_getElem w i₁ i₂ (len + 1) false).mpr
            ⟨by omega, hi12, by omega, fun m hm => ?_⟩
          by_cases hml : m < len
          · simpa using hmatch m hml
          · have hme : m = len := by omega
            simp only [hme, Bool.false_eq_true, ↓reduceIte, hi1, show i₂ + len = s₂ + 1 by omega]
            exact ((hb_iff (s₂ + 1) (by omega)).mpr (Or.inr rfl)).trans
              ((hb_iff (s₁ + 1) (by omega)).mpr (Or.inl rfl)).symm
        · -- `isNeg = false, ret = true`: `len = 1, i₁ = s₁, i₂ = s₂`; extend to `htwin_occ`!
          exact hnot_max s₁ s₂ 2 false htwin_occ (by omega) (by omega) (by omega) (by omega) (by
            omega)
        · -- `isNeg = true, ret = false`: `len = 1, i₁ = s₁, i₂ = s₂ + 1`; extend to `htwin_occ`!
          exact hnot_max s₁ s₂ 2 true htwin_occ (by omega) (by omega) (by omega) (by omega) (by
            omega)
        · -- `isNeg = true, ret = true`: extend to `(i₁, i₂ - 1, len + 1, true)`!
          refine hnot_max i₁ (i₂ - 1) (len +
            1) true ?_ (by omega) (by omega) (by omega) (by omega) (by omega)
          refine (isPatternOcc_iff_getElem w i₁ (i₂ - 1) (len + 1) true).mpr
            ⟨by omega, by omega, by omega, fun m hm => ?_⟩
          cases m with
          | zero =>
            simp only [↓reduceIte, show len + 1 - 1 - 0 = len by omega, Nat.add_zero, hi1,
              show i₂ - 1 = s₂ by omega]
            rw [(hb_iff s₂ (by omega)).mpr (Or.inr rfl),
              (hb_iff (s₁ + 1) (by omega)).mpr (Or.inl rfl)]
          | succ m' =>
            have := hmatch m' (by omega)
            simp only [↓reduceIte] at this ⊢
            convert this using 2 <;> omega
      -- Also maximality forbids splitting `[s₂, s₂ + 1]` when `[i₁, i₁ + len)` misses `[s₁, s₁ +
      -- 1]`!
      have hs1_cases : (i₁ ≤ s₁ ∧ s₁ + 2 ≤ i₁ + len) ∨ (i₁ + len ≤ s₁ ∨ s₁ + 2 ≤ i₁) := by omega
      rcases hs1_cases with ⟨hs1_l, hs1_r⟩ | hs1_disj
      · -- Case A: both `s₁` and `s₁ + 1` lie in `[i₁, i₁ + len)`.
        have ha2_eq : i₂ + part (s₁ - i₁) = a₂ := by
          have := (hiff_a (part (s₁ - i₁)) (by dsimp [part]; split_ifs <;> omega)).mpr
            (by rw [hinv _ (by omega)]; exact Or.inl (by omega))
          rcases this with h | h
          · exfalso; dsimp [part] at h; split_ifs at h <;> omega
          · exact h
        have hb2_eq : i₂ + part (s₁ + 1 - i₁) = b₂ := by
          have := (hiff_b (part (s₁ + 1 - i₁)) (by dsimp [part]; split_ifs <;> omega)).mpr
            (by rw [hinv _ (by omega)]; exact Or.inl (by omega))
          rcases this with h | h
          · exfalso; dsimp [part] at h; split_ifs at h <;> omega
          · exact h
        have hret_eq : ret = isNeg := by
          cases isNeg <;> cases ret <;>
            simp only [a₂, b₂, part, Bool.false_eq_true, ↓reduceIte] at ha2_eq hb2_eq <;>
            first | rfl | omega
        cases hret_eq
        have hs2_in : i₂ ≤ s₂ ∧ s₂ + 2 ≤ i₂ + len ∧
            (if isNeg then s₂ + 1 - i₂ = len - (s₁ + 1 - i₁) else s₂ - i₂ = s₁ - i₁) := by
          cases isNeg <;> simp only [a₂, b₂, part, Bool.false_eq_true, ↓reduceIte]
            at ha2_eq hb2_eq ⊢ <;> omega
        -- `cw` has occurrence `(i₁, i₂ + 1, len + 1, isNeg)` whose deletion equals `w₁.map some`!
        let q₂ := if isNeg then s₂ + 1 else s₂ + 3
        have hocc_cw : IsPatternOcc cw i₁ (i₂ + 1) (len + 1) isNeg := by
          refine (isPatternOcc_iff_getElem cw i₁ (i₂ + 1) (len + 1) isNeg).mpr
            ⟨by omega, by omega, by omega, fun m hm => ?_⟩
          rw [hcw_get (i₂ + 1 + m) (by omega),
            hcw_get (i₁ + (if isNeg then len + 1 - 1 - m else m)) (by split_ifs <;> omega)]
          cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte] at hs2_in ⊢
          · by_cases hmn : i₂ + 1 + m = s₂ + 3
            · have h1n : i₁ + m = s₁ + 2 := by omega
              rw [if_pos (Or.inr hmn), if_pos (Or.inl h1n)]
            · have h1n : i₁ + m ≠ s₁ + 2 := by omega
              have hnL : ¬ (i₂ + 1 + m = s₁ + 2 ∨ i₂ + 1 + m = s₂ + 3) := by omega
              have hnR : ¬ (i₁ + m = s₁ + 2 ∨ i₁ + m = s₂ + 3) := by omega
              rw [if_neg hnL, if_neg hnR]; refine congrArg some ?_
              by_cases hlt : i₁ + m < s₁ + 2
              · have hm0 := hmatch m (by omega)
                simp only [Bool.false_eq_true, ↓reduceIte] at hm0
                convert hm0 using 2; · split_ifs <;> omega
                · split_ifs <;> omega
              · have hm0 := hmatch (m - 1) (by omega)
                simp only [Bool.false_eq_true, ↓reduceIte] at hm0
                convert hm0 using 2; · split_ifs <;> omega
                · split_ifs <;> omega
          · by_cases hmn : i₂ + 1 + m = s₂ + 1
            · have h1n : i₁ + (len + 1 - 1 - m) = s₁ + 2 := by omega
              rw [if_pos (Or.inr hmn), if_pos (Or.inl h1n)]
            · have h1n : i₁ + (len + 1 - 1 - m) ≠ s₁ + 2 := by omega
              have hnL : ¬ (i₂ + 1 + m = s₁ + 2 ∨ i₂ + 1 + m = s₂ + 1) := by omega
              have hnR : ¬ (i₁ + (len + 1 - 1 - m) = s₁ + 2 ∨
                  i₁ + (len + 1 - 1 - m) = s₂ + 1) := by omega
              rw [if_neg hnL, if_neg hnR]; refine congrArg some ?_
              by_cases hlt : i₂ + 1 + m < s₂ + 1
              · have hm0 := hmatch m (by omega)
                simp only [↓reduceIte] at hm0
                convert hm0 using 2; · split_ifs <;> omega
                · split_ifs <;> omega
              · have hm0 := hmatch (m - 1) (by omega)
                simp only [↓reduceIte] at hm0
                convert hm0 using 2; · split_ifs <;> omega
                · split_ifs <;> omega
        have hr_cw := reduces_of_occ hocc_cw
        have hres_eq : cw.take i₁ ++ (cw.drop (i₁ + (len + 1))).take (i₂ + 1 - (i₁ + (len + 1))) ++
            cw.drop (i₂ + 1 + (len + 1)) = w₁.map some := by
          obtain ⟨hl_c, hg_c⟩ := eraseTwo_getElem cw (i₁ := i₁) (i₂ := i₂ + 1) (len := len + 1)
            (by omega) (by omega)
          obtain ⟨hl_w, hg_w⟩ := eraseTwo_getElem w h12 h2
          apply List.ext_getElem (by rw [hl_c, List.length_map, hw₁, hl_w, hcwl]; omega)
          intro k hk1 hk2
          have hk2' : k < (w.take i₁ ++ (w.drop (i₁ + len)).take (i₂ - (i₁ + len)) ++
              w.drop (i₂ + len)).length := by rw [← hw₁]; simpa using hk2
          rw [hg_c k hk1, hcw_get, List.getElem_map]
          have hgw_k : w₁[k]'(by simpa using hk2) = w[if k < i₁ then k else
              if k + len < i₂ then k + len else k + 2 * len]'(by
                rw [hl_w] at hk2'; split_ifs <;> omega) := by
            cases hw₁; exact hg_w k hk2'
          rw [hgw_k]
          let p := if k < i₁ then k else if k + (len + 1) < i₂ + 1 then k + (len + 1)
            else k + 2 * (len + 1)
          have hp_range : (k < i₁ ∧ p = k) ∨
              (i₁ ≤ k ∧ k + len < i₂ ∧ p = k + len + 1) ∨
              (i₁ ≤ k ∧ i₂ ≤ k + len ∧ p = k + 2 * len + 2) := by
            dsimp [p]; split_ifs <;> omega
          change (if p = s₁ + 2 ∨ p = q₂ then none else _) = _
          have hq2_bd : s₁ + 2 ≤ q₂ ∧ i₂ + 1 ≤ q₂ ∧ q₂ < i₂ + len + 2 := by
            have hq2_def : q₂ = if isNeg then s₂ + 1 else s₂ + 3 := rfl
            clear * - hs2_in hs1_l hs1_r h12 hs12 hq2_def
            cases isNeg <;> simp only [Bool.false_eq_true, ↓reduceIte] at hs2_in hq2_def <;> omega
          have hca := cloneTwin_caseA_arith hp_range hq2_bd hs1_l hs1_r h12
          rw [if_neg hca.1]
          have hidx : ∀ {u v} (hu : u < w.length) (hv : v < w.length), u = v → w[u] = w[v] :=
            by rintro u _ _ _ rfl; rfl
          exact congrArg some (hidx _ _ hca.2)
        rw [hres_eq] at hr_cw
        exact ReducesIn.succ hr_cw
          ((reducesIn_map_injective (Option.some_injective α)).mpr
            (maxReducesIn_to_reducesIn hrest))
      · -- Case B: `[i₁, i₁ + len)` is disjoint from `{s₁, s₁ + 1}`; hence both blocks miss all 4
        -- twin positions `{s₁, s₁ + 1, s₂, s₂ + 1}`!
        have hall_disj : (i₁ + len ≤ s₁ ∨ (s₁ + 2 ≤ i₁ ∧ i₁ + len ≤ s₂) ∨ s₂ + 2 ≤ i₁) ∧
            (i₂ + len ≤ s₁ ∨ (s₁ + 2 ≤ i₂ ∧ i₂ + len ≤ s₂) ∨ s₂ + 2 ≤ i₂) := by
          exact cloneTwin_caseB_disj h12 hs12 hpos hiff_a hiff_b (by omega)
        let j₁ := i₁ + (if s₁ + 2 ≤ i₁ then 1 else 0) + (if s₂ + 2 ≤ i₁ then 1 else 0)
        let j₂ := i₂ + (if s₁ + 2 ≤ i₂ then 1 else 0) + (if s₂ + 2 ≤ i₂ then 1 else 0)
        let s₁' := s₁ - (if i₁ + len ≤ s₁ then len else 0) - (if i₂ + len ≤ s₁ then len else 0)
        let s₂' := s₂ - (if i₁ + len ≤ s₂ then len else 0) - (if i₂ + len ≤ s₂ then len else 0)
        let x₁ := w₁.take s₁'
        let y₁ := (w₁.drop (s₁' + 2)).take (s₂' - (s₁' + 2))
        let z₁ := w₁.drop (s₂' + 2)
        obtain ⟨hl_w, hg_w⟩ := eraseTwo_getElem w h12 h2
        have hw₁_twin : w₁ = twinWord isNeg x₁ y₁ z₁ a b :=
          cloneTwin_caseB_twin h12 h2 hs12 (by omega) hw₁ ha_iff hb_iff hall_disj
        have hocc_cw : IsPatternOcc cw j₁ j₂ len ret :=
          cloneTwin_caseB_occ hpos h12 h2 hs12 (by omega) hcwl hcw_get hmatch hall_disj
        have hr_cw := reduces_of_occ hocc_cw
        have hres_cw : cw.take j₁ ++ (cw.drop (j₁ + len)).take (j₂ - (j₁ + len)) ++
            cw.drop (j₂ + len) = cloneTwin isNeg x₁ y₁ z₁ a b :=
          cloneTwin_caseB_res h12 h2 hs12 (by omega) hcwl hcw_get hw₁ hall_disj hw₁_twin
        rw [hres_cw] at hr_cw
        have hgw₁ : IsGenDOW (twinWord isNeg x₁ y₁ z₁ a b) :=
          hw₁_twin ▸ (reduces_count_and_nodup hw (hw₁ ▸ reduces_of_occ hmo.1)).1
        exact ReducesIn.succ hr_cw
          (maxReducesIn_cloneTwin t isNeg x₁ y₁ z₁ a b hab hgw₁ (hw₁_twin ▸ hrest))

private lemma isGenDOW_cloneTwin {α : Type*} [DecidableEq α] (isNeg : Bool) {x y z : List α}
    {a b : α} (hw : IsGenDOW (twinWord isNeg x y z a b)) :
    IsGenDOW (cloneTwin isNeg x y z a b) := by
  have hmc : ∀ [BEq (Option α)] [LawfulBEq (Option α)] (s : List α) (c : α),
      (s.map some).count (some c) = s.count c := by
    intro _ _ s c; induction s with
    | nil => rfl
    | cons d ds ih =>
      rw [List.map_cons]
      by_cases h : d = c
      · subst h; rw [List.count_cons_self, List.count_cons_self, ih]
      · rw [List.count_cons_of_ne (fun e => h (Option.some.inj e)), List.count_cons_of_ne h, ih]
  have hmn : ∀ [BEq (Option α)] [LawfulBEq (Option α)] (s : List α),
      (s.map some).count (none : Option α) = 0 := by
    intro _ _ s; induction s with
    | nil => rfl
    | cons d ds ih => rw [List.map_cons, List.count_cons_of_ne (by simp), ih]
  have hn1 : ∀ [BEq (Option α)] [LawfulBEq (Option α)],
      ([some a, some b, none] : List (Option α)).count none = 1 := fun {_ _} => by
    rw [List.count_cons_of_ne (by simp), List.count_cons_of_ne (by simp),
      List.count_cons_self, List.count_nil]
  have hn2 : ∀ [BEq (Option α)] [LawfulBEq (Option α)],
      ([none, some b, some a] : List (Option α)).count none = 1 := fun {_ _} => by
    rw [List.count_cons_self, List.count_cons_of_ne (by simp),
      List.count_cons_of_ne (by simp), List.count_nil]
  have hc1 : ∀ [BEq (Option α)] [LawfulBEq (Option α)] (c : α),
      ([some a, some b, none] : List (Option α)).count (some c) = ([a, b] : List α).count c :=
    fun {_ _} c => by
      have h0 : ([none] : List (Option α)).count (some c) = 0 := by
        rw [List.count_cons_of_ne (by simp), List.count_nil]
      rw [show [some a, some b, none] = ([a, b].map some) ++ [none] from rfl,
        List.count_append, hmc [a, b] c, h0, Nat.add_zero]
  have hc2 : ∀ [BEq (Option α)] [LawfulBEq (Option α)] (c : α),
      ([none, some b, some a] : List (Option α)).count (some c) = ([b, a] : List α).count c :=
    fun {_ _} c => by rw [List.count_cons_of_ne (by simp)]; exact hmc [b, a] c
  rintro (_ | c)
  · right
    cases isNeg
    · simp only [cloneTwin, Bool.false_eq_true, ↓reduceIte, List.count_append, hmn, hn1]
    · simp only [cloneTwin, ↓reduceIte, List.count_append, hmn, hn1, hn2]
  · have hc := hw c
    cases isNeg
    · simp only [twinWord, Bool.false_eq_true, ↓reduceIte, List.count_append] at hc
      simpa only [cloneTwin, Bool.false_eq_true, ↓reduceIte, List.count_append, hmc, hc1] using hc
    · simp only [twinWord, ↓reduceIte, List.count_append] at hc
      simpa only [cloneTwin, ↓reduceIte, List.count_append, hmc, hc1, hc2] using hc

/-- Oriented twin-cloning invariance (co-oriented case). -/
theorem pi_clonePlus {α : Type*} [DecidableEq α] {x y z : List α} {a b : α} (hab : a ≠ b)
    (hw : IsGenDOW (x ++ [a, b] ++ y ++ [a, b] ++ z)) :
    patternRecurrenceIndex (clonePlus x y z a b) =
      patternRecurrenceIndex (x ++ [a, b] ++ y ++ [a, b] ++ z) := by
  have htw : IsGenDOW (twinWord false x y z a b) := hw
  apply le_antisymm
  · exact pi_le_of_reducesIn (maxReducesIn_cloneTwin _ false x y z a b hab htw
      (maximal_reduction_optimal _ htw))
  · have hk : ∀ s : List α, (s.map some).filter (· ≠ none) = s.map some := fun s =>
      List.filter_eq_self.mpr fun o ho => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp ho; simp
    have hflt : (clonePlus x y z a b).filter (· ≠ none) =
        (x ++ [a, b] ++ y ++ [a, b] ++ z).map some := by
      have hf1 : ([some a, some b, none] : List (Option α)).filter (· ≠ none) = [some a,
        some b] := rfl
      simp only [clonePlus, cloneTwin, Bool.false_eq_true, ↓reduceIte, List.filter_append, hk,
        hf1, List.map_append, List.map_cons, List.map_nil, List.append_assoc]
    rw [← pi_map_injective (Option.some_injective α) (x ++ [a, b] ++ y ++ [a, b] ++ z), ← hflt]
    exact pi_filter_le _ (isGenDOW_cloneTwin false htw)

/-- Oriented twin-cloning invariance (anti-oriented case). -/
theorem pi_cloneMinus {α : Type*} [DecidableEq α] {x y z : List α} {a b : α} (hab : a ≠ b)
    (hw : IsGenDOW (x ++ [a, b] ++ y ++ [b, a] ++ z)) :
    patternRecurrenceIndex (cloneMinus x y z a b) =
      patternRecurrenceIndex (x ++ [a, b] ++ y ++ [b, a] ++ z) := by
  have htw : IsGenDOW (twinWord true x y z a b) := hw
  apply le_antisymm
  · exact pi_le_of_reducesIn (maxReducesIn_cloneTwin _ true x y z a b hab htw
      (maximal_reduction_optimal _ htw))
  · have hk : ∀ s : List α, (s.map some).filter (· ≠ none) = s.map some := fun s =>
      List.filter_eq_self.mpr fun o ho => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp ho; simp
    have hflt : (cloneMinus x y z a b).filter (· ≠ none) =
        (x ++ [a, b] ++ y ++ [b, a] ++ z).map some := by
      have hf1 : ([some a, some b, none] : List (Option α)).filter (· ≠ none) = [some a,
        some b] := rfl
      have hf2 : ([none, some b, some a] : List (Option α)).filter (· ≠ none) = [some b,
        some a] := rfl
      simp only [cloneMinus, cloneTwin, ↓reduceIte, List.filter_append, hk, hf1, hf2,
        List.map_append, List.map_cons, List.map_nil, List.append_assoc]
    rw [← pi_map_injective (Option.some_injective α) (x ++ [a, b] ++ y ++ [b, a] ++ z), ← hflt]
    exact pi_filter_le _ (isGenDOW_cloneTwin true htw)

/-! ## First/second occurrence positions and bond-free ternary-signed factorization -/

/-- Index of the first occurrence of symbol `a` in `w`. -/
def firstPos {α : Type*} [DecidableEq α] (w : List α) (a : α) : ℕ :=
  w.idxOf a

/-- Index of the second occurrence of symbol `a` in `w`. -/
def secondPos {α : Type*} [DecidableEq α] (w : List α) (a : α) : ℕ :=
  w.idxOf a + 1 + (w.drop (w.idxOf a + 1)).idxOf a

lemma count_two_positions {α : Type*} [DecidableEq α] {w : List α} {a : α} (ha : w.count a = 2) :
    firstPos w a < secondPos w a ∧
    ∃ (h₁ : firstPos w a < w.length) (h₂ : secondPos w a < w.length),
      w[firstPos w a] = a ∧ w[secondPos w a] = a ∧
      (∀ i (hi : i < w.length), w[i] = a ↔ i = firstPos w a ∨ i = secondPos w a) ∧
      w = w.take (firstPos w a) ++ [a] ++
          (w.drop (firstPos w a + 1)).take (secondPos w a - (firstPos w a + 1)) ++ [a] ++
          w.drop (secondPos w a + 1) := by
  have hm : a ∈ w := List.count_pos_iff.mp (by omega)
  have h₁ : firstPos w a < w.length := List.idxOf_lt_length_iff.mpr hm
  have hg₁ : w[firstPos w a] = a := List.getElem_idxOf h₁
  have hsplit1 : w = w.take (firstPos w a) ++ [a] ++ w.drop (firstPos w a + 1) := by
    conv_lhs => rw [← List.take_append_drop (firstPos w a) w,
      List.drop_eq_getElem_cons h₁, hg₁]
    simp [List.append_assoc]
  have hnt1 : a ∉ w.take (firstPos w a) := by
    intro hmt
    obtain ⟨i, hi, hgi⟩ := List.getElem_of_mem hmt
    simp only [List.length_take] at hi
    have hlt : i < firstPos w a := by omega
    exact getElem_ne_of_lt_idxOf (Nat.lt_trans hlt h₁) hlt (by simpa using hgi)
  have hcd1 : (w.drop (firstPos w a + 1)).count a = 1 := by
    have hc := ha
    conv_lhs at hc => rw [hsplit1]
    simp only [List.count_append, List.count_eq_zero.mpr hnt1, List.count_singleton_self] at hc
    omega
  set d := w.drop (firstPos w a + 1)
  have hmd : a ∈ d := List.count_pos_iff.mp (by omega)
  have hkd : d.idxOf a < d.length := List.idxOf_lt_length_iff.mpr hmd
  have hgd : d[d.idxOf a] = a := List.getElem_idxOf hkd
  have hlt12 : firstPos w a < secondPos w a := by simp only [secondPos, firstPos]; omega
  have h₂ : secondPos w a < w.length := by
    have hdl : d.length = w.length - (firstPos w a + 1) := List.length_drop
    change firstPos w a + 1 + d.idxOf a < w.length; omega
  have hg₂ : w[secondPos w a] = a := by
    have hge : d[d.idxOf a] = w[secondPos w a] := List.getElem_drop
    exact hge.symm.trans hgd
  have hsplit2 : d = d.take (d.idxOf a) ++ [a] ++ d.drop (d.idxOf a + 1) := by
    conv_lhs => rw [← List.take_append_drop (d.idxOf a) d, List.drop_eq_getElem_cons hkd, hgd]
    simp [List.append_assoc]
  have hnt2 : a ∉ d.take (d.idxOf a) := by
    intro hmt
    obtain ⟨i, hi, hgi⟩ := List.getElem_of_mem hmt
    simp only [List.length_take] at hi
    have hlt2 : i < d.idxOf a := by omega
    exact getElem_ne_of_lt_idxOf (Nat.lt_trans hlt2 hkd) hlt2 (by simpa using hgi)
  have hnd2 : a ∉ d.drop (d.idxOf a + 1) := by
    have hc := hcd1
    conv_lhs at hc => rw [hsplit2]
    simp only [List.count_append, List.count_eq_zero.mpr hnt2, List.count_singleton_self] at hc
    exact List.count_eq_zero.mp (by omega)
  have hfull : w = w.take (firstPos w a) ++ [a] ++
      d.take (secondPos w a - (firstPos w a + 1)) ++ [a] ++ w.drop (secondPos w a + 1) := by
    have hsub : secondPos w a - (firstPos w a + 1) = d.idxOf a := by
      change firstPos w a + 1 + d.idxOf a - (firstPos w a + 1) = d.idxOf a; omega
    have hdd : d.drop (d.idxOf a + 1) = w.drop (secondPos w a + 1) := by
      dsimp only [d]; rw [List.drop_drop]; congr 1
    conv_lhs => rw [hsplit1, hsplit2]
    simp [hsub, hdd, List.append_assoc]
  refine ⟨hlt12, h₁, h₂, hg₁, hg₂, ?_, hfull⟩
  intro i hi
  constructor
  · intro hwi
    by_cases hc1 : i < firstPos w a
    · exact absurd hwi (getElem_ne_of_lt_idxOf hi hc1)
    · by_cases hc2 : i = firstPos w a
      · exact Or.inl hc2
      · right
        have hgt1 : firstPos w a + 1 ≤ i := by omega
        have hdi : d[i - (firstPos w a + 1)]'(by simp [d]; omega) = a := by
          simp [d, Nat.add_sub_cancel' hgt1, hwi]
        by_cases hc3 : i - (firstPos w a + 1) < d.idxOf a
        · exact absurd hdi (getElem_ne_of_lt_idxOf _ hc3)
        · by_cases hc4 : i - (firstPos w a + 1) = d.idxOf a
          · change i = firstPos w a + 1 + d.idxOf a; omega
          · exfalso; apply hnd2
            have hgt2 : d.idxOf a + 1 ≤ i - (firstPos w a + 1) := by omega
            have hdd_lt : i - (firstPos w a + 1) - (d.idxOf a + 1) <
                (d.drop (d.idxOf a + 1)).length := by
              rw [List.length_drop]
              have : d.length = w.length - (firstPos w a + 1) := List.length_drop
              omega
            have hddi : (d.drop (d.idxOf a + 1))[i - (firstPos w a + 1) - (d.idxOf a + 1)] = a := by
              rw [List.getElem_drop]; convert hdi using 2; omega
            have hm := List.getElem_mem hdd_lt; rwa [hddi] at hm
  · rintro (rfl | rfl)
    · exact hg₁
    · exact hg₂

lemma eq_first_and_second_pos {α : Type*} [DecidableEq α] {w : List α} {a : α}
    (ha : w.count a = 2) {p₁ p₂ : ℕ} (hlt : p₁ < p₂) (hp₁ : p₁ < w.length) (hp₂ : p₂ < w.length)
    (hg₁ : w[p₁] = a) (hg₂ : w[p₂] = a) :
    firstPos w a = p₁ ∧ secondPos w a = p₂ := by
  obtain ⟨h12, _, _, _, _, hiff, _⟩ := count_two_positions ha
  rcases (hiff p₁ hp₁).mp hg₁ with rfl | rfl <;>
    rcases (hiff p₂ hp₂).mp hg₂ with h2 | h2 <;> omega

/-- Two consecutive template symbols `j` and `j + 1` form an oriented bond in `(S, ε)` if their
first occurrences are adjacent and their second occurrences are adjacent with compatible signs. -/
def IsBondedAt {k : ℕ} (S : List (Fin k)) (ε : Fin k → BlockSign) (j : ℕ) : Prop :=
  ∃ hj : j + 1 < k,
    let a : Fin k := ⟨j, Nat.lt_of_succ_lt hj⟩
    let b : Fin k := ⟨j + 1, hj⟩
    firstPos S b = firstPos S a + 1 ∧
      ((secondPos S b = secondPos S a + 1 ∧ ε a ≠ .neg ∧ ε b ≠ .neg) ∨
       (secondPos S a = secondPos S b + 1 ∧ ε a ≠ .pos ∧ ε b ≠ .pos))

/-- A ternary-signed DOW `(S, ε)` is bond-free if no consecutive pair of symbols is bonded. -/
def IsBondFree {k : ℕ} (S : List (Fin k)) (ε : Fin k → BlockSign) : Prop :=
  ∀ j : ℕ, ¬ IsBondedAt S ε j

/-- A bond-free ternary-signed leximin DOW template of size `k`. -/
structure Template (k : ℕ) where
  /-- Underlying leximin DOW skeleton of size `k`. -/
  S : List (Fin k)
  /-- Ternary block orientations in `{zero, pos, neg}`. -/
  ε : Fin k → BlockSign
  /-- `S` is a leximin DOW of size `k`. -/
  leximin : IsLeximin S
  /-- `(S, ε)` has no oriented adjacent bond. -/
  bondFree : IsBondFree S ε

/-- Admissible block-length tuples for a ternary sign assignment `ε`. -/
def ValidLengths {k : ℕ} (ε : Fin k → BlockSign) (ℓ : Fin k → ℕ) : Prop :=
  ∀ a : Fin k, if ε a = .zero then ℓ a = 1 else 2 ≤ ℓ a

lemma ValidLengths.pos {k : ℕ} {ε : Fin k → BlockSign} {ℓ : Fin k → ℕ}
    (hℓ : ValidLengths ε ℓ) (a : Fin k) : 1 ≤ ℓ a := by
  have := hℓ a; split_ifs at this <;> omega

/-- Canonical minimal admissible block lengths (`1` for `zero`, `2` for `pos` and `neg`). -/
def baseLen {k : ℕ} (ε : Fin k → BlockSign) (a : Fin k) : ℕ :=
  if ε a = .zero then 1 else 2

lemma validLengths_baseLen {k : ℕ} (ε : Fin k → BlockSign) : ValidLengths ε (baseLen ε) := by
  intro a; simp only [baseLen]; split_ifs <;> omega

/-- Number of flexible (`pos` or `neg`) blocks in a ternary sign assignment `ε`. -/
def numFlex {k : ℕ} (ε : Fin k → BlockSign) : ℕ :=
  (Finset.univ.filter (fun a : Fin k => ε a ≠ .zero)).card

/-- Block emitted at position `i` of `S` during oriented inflation. -/
def emitBlock {k : ℕ} (S : List (Fin k)) (ε : Fin k → BlockSign) (ℓ : Fin k → ℕ)
    (i : Fin S.length) : List (Σ a : Fin k, Fin (ℓ a)) :=
  let a := S[i]
  let fwd := (List.finRange (ℓ a)).map (Sigma.mk a)
  if (i : ℕ) = firstPos S a then fwd
  else if ε a = .neg then fwd.reverse else fwd

/-- Oriented block inflation of `(S, ε)` with block lengths `ℓ`, over the sigma alphabet. -/
def inflate {k : ℕ} (S : List (Fin k)) (ε : Fin k → BlockSign) (ℓ : Fin k → ℕ) :
    List (Σ a : Fin k, Fin (ℓ a)) :=
  (List.finRange S.length).flatMap (emitBlock S ε ℓ)

/-- Partial sum of block lengths strictly preceding block `a`. -/
def blockOffset {k : ℕ} (ℓ : Fin k → ℕ) (a : Fin k) : ℕ :=
  ∑ b ∈ Finset.univ.filter (· < a), ℓ b

lemma blockOffset_add_lt {k : ℕ} (ℓ : Fin k → ℕ) (x : Σ a : Fin k, Fin (ℓ a)) :
    blockOffset ℓ x.1 + x.2.1 < ∑ b : Fin k, ℓ b := by
  have hsub : insert x.1 (Finset.univ.filter (· < x.1)) ⊆ Finset.univ := Finset.subset_univ _
  have hmem : x.1 ∉ Finset.univ.filter (· < x.1) := by simp
  have hle : ∑ b ∈ insert x.1 (Finset.univ.filter (· < x.1)), ℓ b ≤ ∑ b : Fin k, ℓ b :=
    Finset.sum_le_sum_of_subset (f := ℓ) hsub
  rw [Finset.sum_insert hmem] at hle
  have hx2 := x.2.2
  simp only [blockOffset] at *
  omega

private lemma blockOffset_succ {k : ℕ} (ℓ : Fin k → ℕ) {j : ℕ} (hj : j + 1 < k) :
    blockOffset ℓ ⟨j + 1, hj⟩ = blockOffset ℓ ⟨j, Nat.lt_of_succ_lt hj⟩ +
      ℓ ⟨j, Nat.lt_of_succ_lt hj⟩ := by
  have hset : Finset.univ.filter (· < (⟨j + 1, hj⟩ : Fin k)) =
      insert ⟨j, Nat.lt_of_succ_lt hj⟩
        (Finset.univ.filter (· < (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin k))) := by
    ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.lt_def, Fin.ext_iff]; constructor <;> intro h <;> (have := b.2; omega)
  simp only [blockOffset, hset]
  rw [Finset.sum_insert (by simp)]; ring

private lemma blockOffset_strict {k : ℕ} (ℓ : Fin k → ℕ) {a b : Fin k} (hab : a < b)
    (t : Fin (ℓ a)) : blockOffset ℓ a + t.1 < blockOffset ℓ b := by
  have hsub : insert a (Finset.univ.filter (· < a)) ⊆ Finset.univ.filter (· < b) := by
    intro c hc
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    rcases hc with rfl | hca
    · exact hab
    · exact lt_trans hca hab
  have hle := Finset.sum_le_sum_of_subset (f := ℓ) hsub
  rw [Finset.sum_insert (by simp)] at hle
  have := t.2
  simp only [blockOffset] at *; omega

/-- Canonical lexicographic flattening `(Σ a : Fin k, Fin (ℓ a)) → Fin n` when `∑ a, ℓ a = n`. -/
def flattenSigma {k n : ℕ} (ℓ : Fin k → ℕ) (hsum : ∑ a : Fin k, ℓ a = n)
    (x : Σ a : Fin k, Fin (ℓ a)) : Fin n :=
  ⟨blockOffset ℓ x.1 + x.2.1, hsum ▸ blockOffset_add_lt ℓ x⟩

lemma flattenSigma_strictMono {k n : ℕ} {ℓ : Fin k → ℕ} (hsum : ∑ a : Fin k, ℓ a = n)
    {x y : Σ a : Fin k, Fin (ℓ a)}
    (hxy : x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2.1 < y.2.1)) :
    flattenSigma ℓ hsum x < flattenSigma ℓ hsum y := by
  simp only [flattenSigma, Fin.lt_def]
  rcases hxy with h1 | ⟨h1, h2⟩
  · exact Nat.lt_of_lt_of_le (blockOffset_strict ℓ h1 x.2) (Nat.le_add_right _ _)
  · cases x; cases y; simp only at h1 h2; subst h1; simp [h2]

lemma flattenSigma_bijective {k n : ℕ} {ℓ : Fin k → ℕ} (hsum : ∑ a : Fin k, ℓ a = n) :
    Function.Bijective (flattenSigma ℓ hsum) := by
  have hinj : Function.Injective (flattenSigma ℓ hsum) := by
    intro x y hxy
    rcases lt_trichotomy x.1 y.1 with h | h | h
    · exact absurd hxy (ne_of_lt (flattenSigma_strictMono hsum (Or.inl h)))
    · cases x with | mk a tx =>
      cases y with | mk b ty =>
      simp only at h; subst h
      have htx : tx = ty := by
        apply Fin.ext
        simpa [flattenSigma] using congrArg Fin.val hxy
      rw [htx]
    · exact absurd hxy (ne_of_gt (flattenSigma_strictMono hsum (Or.inl h)))
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, ?_⟩
  simp [hsum]

/-- Oriented block inflation of `(S, ε, ℓ)` realized as a word over `Fin n`. -/
def inflateFin {k n : ℕ} (S : List (Fin k)) (ε : Fin k → BlockSign) (ℓ : Fin k → ℕ)
    (hsum : ∑ a : Fin k, ℓ a = n) : List (Fin n) :=
  (inflate S ε ℓ).map (flattenSigma ℓ hsum)

/-- Offset of position `p` of `S` in `inflate S ε ℓ`. -/
private def posOffset {k : ℕ} (S : List (Fin k)) (ℓ : Fin k → ℕ) (p : ℕ) : ℕ :=
  ((List.finRange S.length).take p).map (fun i => ℓ S[i]) |>.sum

private lemma emitBlock_length {k : ℕ} (S : List (Fin k)) (ε : Fin k → BlockSign)
    (ℓ : Fin k → ℕ) (i : Fin S.length) :
    (emitBlock S ε ℓ i).length = ℓ S[i] := by
  simp only [emitBlock]
  split_ifs <;> simp

private lemma emitBlock_count {k : ℕ} (S : List (Fin k)) (ε : Fin k → BlockSign)
    (ℓ : Fin k → ℕ) (i : Fin S.length) (x : Σ a : Fin k, Fin (ℓ a)) :
    (emitBlock S ε ℓ i).count x = if S[i] = x.1 then 1 else 0 := by
  have hfwd : ∀ (a : Fin k), ((List.finRange (ℓ a)).map (Sigma.mk a)).count x =
      if a = x.1 then 1 else 0 := by
    intro a
    by_cases h : a = x.1
    · cases x with | mk a' t =>
      simp only at h; subst h
      simp only [↓reduceIte]
      apply List.count_eq_one_of_mem
      · exact (List.nodup_finRange _).map fun _ _ he => eq_of_heq (Sigma.mk.inj he).2
      · exact List.mem_map.mpr ⟨t, List.mem_finRange t, rfl⟩
    · simp only [h, ↓reduceIte]
      apply List.count_eq_zero.mpr
      intro hm
      obtain ⟨_, _, he⟩ := List.mem_map.mp hm
      exact h (congrArg Sigma.fst he)
  dsimp only [emitBlock]
  by_cases h1 : (i : ℕ) = firstPos S S[i]
  · rw [if_pos h1]; exact hfwd S[i]
  · rw [if_neg h1]
    by_cases h2 : ε S[i] = .neg
    · rw [if_pos h2, List.count_reverse]; exact hfwd S[i]
    · rw [if_neg h2]; exact hfwd S[i]

private lemma inflate_count {k : ℕ} {S : List (Fin k)} (hS : IsDOW k S)
    (ε : Fin k → BlockSign) (ℓ : Fin k → ℕ) (x : Σ a : Fin k, Fin (ℓ a)) :
    (inflate S ε ℓ).count x = 2 := by
  obtain ⟨h12, h₁, h₂, hg₁, hg₂, hiff, _⟩ := count_two_positions (hS x.1)
  rw [inflate, List.count_flatMap]
  have hsum : ((List.finRange S.length).map (fun i => (emitBlock S ε ℓ i).count x)).sum =
      ∑ i : Fin S.length, (if S[i] = x.1 then (1 : ℕ) else 0) := by
    rw [Fin.sum_univ_def]
    congr 1; apply List.map_congr_left
    intro i _; exact emitBlock_count S ε ℓ i x
  simp only [Function.comp_def]; rw [hsum, Finset.sum_boole]
  have hcard : (Finset.univ.filter (fun i : Fin S.length => S[i] = x.1)) =
      {⟨firstPos S x.1, h₁⟩, ⟨secondPos S x.1, h₂⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
    rw [← Fin.ext_iff]; exact hiff i.1 i.2
  rw [hcard, Finset.card_pair (by simp [Fin.ext_iff]; omega)]
  rfl

lemma isGenDOW_inflate {k : ℕ} {S : List (Fin k)} (hS : IsDOW k S)
    (ε : Fin k → BlockSign) (ℓ : Fin k → ℕ) :
    IsGenDOW (inflate S ε ℓ) :=
  fun x => Or.inr (inflate_count hS ε ℓ x)

private lemma inflate_split_at {k : ℕ} (S : List (Fin k)) (ε : Fin k → BlockSign)
    (ℓ : Fin k → ℕ) {p : ℕ} (hp : p < S.length) :
    ∃ pre post : List (Σ a : Fin k, Fin (ℓ a)),
      inflate S ε ℓ = pre ++ emitBlock S ε ℓ ⟨p, hp⟩ ++ post ∧
      pre.length = posOffset S ℓ p := by
  have hfr : List.finRange S.length =
      (List.finRange S.length).take p ++ [⟨p, hp⟩] ++ (List.finRange S.length).drop (p + 1) := by
    conv_lhs => rw [← List.take_append_drop p (List.finRange S.length),
      List.drop_eq_getElem_cons (by simp [hp])]
    simp [List.append_assoc]
  refine ⟨((List.finRange S.length).take p).flatMap (emitBlock S ε ℓ),
    ((List.finRange S.length).drop (p + 1)).flatMap (emitBlock S ε ℓ), ?_, ?_⟩
  · conv_lhs => rw [inflate, hfr]
    simp [List.flatMap_append, List.append_assoc]
  · simp [posOffset, List.length_flatMap, emitBlock_length]

private lemma posOffset_succ {k : ℕ} (S : List (Fin k)) (ℓ : Fin k → ℕ) {p : ℕ}
    (hp : p < S.length) :
    posOffset S ℓ (p + 1) = posOffset S ℓ p + ℓ S[p] := by
  have htk : (List.finRange S.length).take (p + 1) =
      (List.finRange S.length).take p ++ [⟨p, hp⟩] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hp])]
    simp
  simp [posOffset, htk]

private lemma posOffset_mono {k : ℕ} (S : List (Fin k)) (ℓ : Fin k → ℕ) {p q : ℕ}
    (hpq : p ≤ q) : posOffset S ℓ p ≤ posOffset S ℓ q := by
  induction hpq with
  | refl => exact le_rfl
  | @step m hpm ih =>
    by_cases hm : m < S.length
    · rw [posOffset_succ S ℓ hm]; omega
    · have h1 : (List.finRange S.length).take (m + 1) = (List.finRange S.length).take m := by
        rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega)]
      simp only [posOffset, h1]; exact ih

private lemma posOffset_strictMono {k : ℕ} (S : List (Fin k)) {ℓ : Fin k → ℕ}
    (hpos : ∀ a, 1 ≤ ℓ a) {p q : ℕ} (hpq : p < q) (hq : q ≤ S.length) :
    posOffset S ℓ p < posOffset S ℓ q := by
  have h1 : posOffset S ℓ (p + 1) ≤ posOffset S ℓ q := posOffset_mono S ℓ hpq
  rw [posOffset_succ S ℓ (by omega)] at h1
  have := hpos S[p]; omega

private lemma inflate_positions {k : ℕ} {S : List (Fin k)} (hS : IsDOW k S)
    (ε : Fin k → BlockSign) (ℓ : Fin k → ℕ) (x : Σ a : Fin k, Fin (ℓ a)) :
    firstPos (inflate S ε ℓ) x = posOffset S ℓ (firstPos S x.1) + x.2.1 ∧
    secondPos (inflate S ε ℓ) x = posOffset S ℓ (secondPos S x.1) +
      (if ε x.1 = .neg then ℓ x.1 - 1 - x.2.1 else x.2.1) := by
  obtain ⟨h12, h₁, h₂, hg₁, hg₂, _, _⟩ := count_two_positions (hS x.1)
  let w := inflate S ε ℓ
  set p₁ := posOffset S ℓ (firstPos S x.1) + x.2.1
  set off₂ := if ε x.1 = .neg then ℓ x.1 - 1 - x.2.1 else x.2.1
  set p₂ := posOffset S ℓ (secondPos S x.1) + off₂
  have hlt : p₁ < p₂ := by
    have hle : posOffset S ℓ (firstPos S x.1 + 1) ≤ posOffset S ℓ (secondPos S x.1) :=
      posOffset_mono S ℓ h12
    rw [posOffset_succ S ℓ h₁, hg₁] at hle
    have := x.2.2; dsimp only [p₁, p₂]; omega
  obtain ⟨pre1, post1, hw1, hpre1⟩ := inflate_split_at S ε ℓ h₁
  have hem1 : (emitBlock S ε ℓ ⟨firstPos S x.1, h₁⟩).length = ℓ x.1 := by
    rw [emitBlock_length]; simp [hg₁]
  have hp₁lt : p₁ < w.length := by
    change _ < (inflate S ε ℓ).length; rw [hw1]; simp only [List.length_append, hpre1, hem1]
    have := x.2.2; dsimp [p₁]; omega
  have hwg1 : w[p₁] = x := by
    dsimp only [w]; simp only [hw1, List.append_assoc]
    rw [List.getElem_append_right (by rw [hpre1]; dsimp [p₁]; omega),
      List.getElem_append_left (by rw [hem1, hpre1]; dsimp [p₁]; simp)]
    have hidx : p₁ - pre1.length = x.2.1 := by rw [hpre1]; dsimp [p₁]; omega
    have hem_eq : emitBlock S ε ℓ ⟨firstPos S x.1, h₁⟩ =
        (List.finRange (ℓ x.1)).map (Sigma.mk x.1) := by
      simp only [emitBlock, Fin.getElem_fin]
      rw [if_pos (by rw [hg₁])]
      revert hg₁; generalize S[firstPos S x.1] = a'; intro h; subst h; rfl
    simp only [hidx, hem_eq, List.getElem_map, List.getElem_finRange]
    cases x with | mk a' t' => rfl
  obtain ⟨pre2, post2, hw2, hpre2⟩ := inflate_split_at S ε ℓ h₂
  have hem2 : (emitBlock S ε ℓ ⟨secondPos S x.1, h₂⟩).length = ℓ x.1 := by
    rw [emitBlock_length]; simp [hg₂]
  have hoff₂lt : off₂ < ℓ x.1 := by
    have := x.2.2; dsimp [off₂]; split_ifs <;> omega
  have hp₂lt : p₂ < w.length := by
    change _ < (inflate S ε ℓ).length; rw [hw2]; simp only [List.length_append, hpre2, hem2]
    dsimp [p₂]; omega
  have hwg2 : w[p₂] = x := by
    dsimp only [w]; simp only [hw2, List.append_assoc]
    rw [List.getElem_append_right (by rw [hpre2]; dsimp [p₂]; omega),
      List.getElem_append_left (by rw [hem2, hpre2]; dsimp [p₂]; simpa using hoff₂lt)]
    have hidx : p₂ - pre2.length = off₂ := by rw [hpre2]; dsimp [p₂]; omega
    have hem_eq : emitBlock S ε ℓ ⟨secondPos S x.1, h₂⟩ =
        if ε x.1 = .neg then ((List.finRange (ℓ x.1)).map (Sigma.mk x.1)).reverse
        else (List.finRange (ℓ x.1)).map (Sigma.mk x.1) := by
      simp only [emitBlock, Fin.getElem_fin]
      rw [if_neg (by rw [hg₂]; exact ne_of_gt h12)]
      revert hg₂; generalize S[secondPos S x.1] = a'; intro h; subst h; rfl
    rcases x with ⟨a, t⟩
    simp only [hidx, hem_eq]
    have ht2 := t.2
    dsimp only [off₂] at hoff₂lt ⊢
    by_cases hneg : ε a = .neg
    · simp only [hneg, ↓reduceIte, List.getElem_reverse, List.length_map, List.length_finRange,
        List.getElem_map, List.getElem_finRange]
      have hsub : ℓ a - 1 - (ℓ a - 1 - t.1) = t.1 := by omega
      ext; · rfl
      · simp [hsub]
    · simp [hneg]
  exact eq_first_and_second_pos (inflate_count hS ε ℓ x) hlt hp₁lt hp₂lt hwg1 hwg2

private lemma idxOf_map_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) :
    ∀ (w : List α) (a : α), (w.map f).idxOf (f a) = w.idxOf a
  | [], _ => rfl
  | x :: xs, a => by
    by_cases h : x = a
    · subst h; simp
    · have hne : f x ≠ f a := fun he => h (hf he)
      simp [List.idxOf_cons_ne _ h, List.idxOf_cons_ne _ hne, idxOf_map_injective hf xs a]

private lemma firstPos_map_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (w : List α) (a : α) :
    firstPos (w.map f) (f a) = firstPos w a := by
  simp [firstPos, idxOf_map_injective hf]

private lemma secondPos_map_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (w : List α) (a : α) :
    secondPos (w.map f) (f a) = secondPos w a := by
  simp [secondPos, ← List.map_drop, idxOf_map_injective hf]

lemma isLeximin_inflateFin {k n : ℕ} {S : List (Fin k)} (hS : IsLeximin S)
    (ε : Fin k → BlockSign) {ℓ : Fin k → ℕ} (_hpos : ∀ a, 1 ≤ ℓ a)
    (hsum : ∑ a : Fin k, ℓ a = n) :
    IsLeximin (inflateFin S ε ℓ hsum) := by
  obtain ⟨hSd, hSord⟩ := isLeximin_iff_idxOf.mp hS
  have hbij := flattenSigma_bijective hsum
  rw [isLeximin_iff_idxOf]
  refine ⟨?_, ?_⟩
  · intro y
    obtain ⟨x, rfl⟩ := hbij.2 y
    rw [inflateFin, List.count_map_of_injective _ _ hbij.1]
    exact inflate_count hSd ε ℓ x
  · intro y₁ y₂ hlt
    obtain ⟨x₁, rfl⟩ := hbij.2 y₁
    obtain ⟨x₂, rfl⟩ := hbij.2 y₂
    change firstPos (inflateFin S ε ℓ hsum) _ < firstPos (inflateFin S ε ℓ hsum) _
    rw [inflateFin, firstPos_map_injective hbij.1, firstPos_map_injective hbij.1,
      (inflate_positions hSd ε ℓ x₁).1, (inflate_positions hSd ε ℓ x₂).1]
    rcases lt_trichotomy x₁.1 x₂.1 with h | h | h
    · have hp1 : firstPos S x₁.1 < firstPos S x₂.1 := hSord x₁.1 x₂.1 h
      have h₂lt : firstPos S x₂.1 < S.length := List.idxOf_lt_length_iff.mpr (hSd.mem x₂.1)
      have hle : posOffset S ℓ (firstPos S x₁.1 + 1) ≤ posOffset S ℓ (firstPos S x₂.1) :=
        posOffset_mono S ℓ hp1
      have h₁lt : firstPos S x₁.1 < S.length := Nat.lt_trans hp1 h₂lt
      rw [posOffset_succ S ℓ h₁lt] at hle
      have hgi : S[firstPos S x₁.1] = x₁.1 := List.getElem_idxOf h₁lt
      rw [hgi] at hle
      have := x₁.2.2; omega
    · cases x₁ with | mk a t₁ =>
      cases x₂ with | mk b t₂ =>
      simp only at h; subst h
      simp only [flattenSigma, Fin.lt_def] at hlt
      simp only; omega
    · exact absurd hlt (not_lt_of_gt (flattenSigma_strictMono hsum (Or.inl h)))

/-- Adjacent-symbol bonding predicate on a concrete leximin DOW `w : List (Fin n)`. -/
def wordBonded {n : ℕ} (w : List (Fin n)) (j : ℕ) : Bool :=
  if hj : j + 1 < n then
    let a : Fin n := ⟨j, Nat.lt_of_succ_lt hj⟩
    let b : Fin n := ⟨j + 1, hj⟩
    decide (firstPos w b = firstPos w a + 1 ∧
      (secondPos w b = secondPos w a + 1 ∨ secondPos w a = secondPos w b + 1))
  else false

/-- `wordBonded (inflateFin S ε ℓ hsum) j` fails precisely at the inter-block boundaries when
`(S, ε)` is bond-free and `ValidLengths ε ℓ`. -/
private lemma wordBonded_inflateFin_iff {k n : ℕ} {S : List (Fin k)} (hS : IsLeximin S)
    {ε : Fin k → BlockSign} (hbf : IsBondFree S ε) {ℓ : Fin k → ℕ} (hℓ : ValidLengths ε ℓ)
    (hsum : ∑ a : Fin k, ℓ a = n) (x : Σ a : Fin k, Fin (ℓ a))
    (hj : (flattenSigma ℓ hsum x).1 + 1 < n) :
    wordBonded (inflateFin S ε ℓ hsum) (flattenSigma ℓ hsum x).1 = true ↔
      x.2.1 + 1 < ℓ x.1 := by
  let w := inflateFin S ε ℓ hsum
  have hbij := flattenSigma_bijective hsum
  have hSd := hS.1
  simp only [wordBonded, dif_pos hj, decide_eq_true_eq]
  have hfa : (⟨(flattenSigma ℓ hsum x).1, Nat.lt_of_succ_lt hj⟩ : Fin n) =
      flattenSigma ℓ hsum x := Fin.ext rfl
  rw [hfa]
  by_cases htx : x.2.1 + 1 < ℓ x.1
  · simp only [htx, iff_true]
    let x' : Σ a : Fin k, Fin (ℓ a) := ⟨x.1, ⟨x.2.1 + 1, htx⟩⟩
    have hfb : (⟨(flattenSigma ℓ hsum x).1 + 1, hj⟩ : Fin n) = flattenSigma ℓ hsum x' := by
      apply Fin.ext; simp [flattenSigma, x', Nat.add_assoc]
    simp only [hfb, inflateFin]; rw [firstPos_map_injective hbij.1, firstPos_map_injective hbij.1,
      secondPos_map_injective hbij.1, secondPos_map_injective hbij.1]
    obtain ⟨hf1, hs1⟩ := inflate_positions hSd ε ℓ x
    obtain ⟨hf2, hs2⟩ := inflate_positions hSd ε ℓ x'
    rw [hf1, hf2, hs1, hs2]
    refine ⟨by simp [x']; omega, ?_⟩
    by_cases hneg : ε x.1 = .neg
    · right; simp [x', hneg]; omega
    · left; simp [x', hneg]; omega
  · simp only [htx, iff_false]
    have hlast : x.2.1 + 1 = ℓ x.1 := by have := x.2.2; omega
    have hak : x.1.1 + 1 < k := by
      by_contra hge
      have hmax : x.1.1 + 1 = k := by have := x.1.2; omega
      have htot : blockOffset ℓ x.1 + ℓ x.1 = ∑ b : Fin k, ℓ b := by
        have huniv : insert x.1 (Finset.univ.filter (· < x.1)) = Finset.univ := by
          ext b; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
            true_and, Fin.lt_def, Fin.ext_iff]
          exact ⟨fun _ => trivial, fun _ => by have := b.2; omega⟩
        rw [← huniv, Finset.sum_insert (by simp), blockOffset]; ring
      simp only [flattenSigma] at hj; omega
    let b : Fin k := ⟨x.1.1 + 1, hak⟩
    have hbpos : 0 < ℓ b := hℓ.pos b
    let x' : Σ a : Fin k, Fin (ℓ a) := ⟨b, ⟨0, hbpos⟩⟩
    have hfb : (⟨(flattenSigma ℓ hsum x).1 + 1, hj⟩ : Fin n) = flattenSigma ℓ hsum x' := by
      apply Fin.ext
      have hbs := blockOffset_succ ℓ hak
      have hxa : (⟨x.1.1, Nat.lt_of_succ_lt hak⟩ : Fin k) = x.1 := Fin.ext rfl
      rw [hxa] at hbs
      simp only [flattenSigma, x', b, hbs]; omega
    simp only [hfb, inflateFin]; rw [firstPos_map_injective hbij.1, firstPos_map_injective hbij.1,
      secondPos_map_injective hbij.1, secondPos_map_injective hbij.1]
    obtain ⟨hf1, hs1⟩ := inflate_positions hSd ε ℓ x
    obtain ⟨hf2, hs2⟩ := inflate_positions hSd ε ℓ x'
    rw [hf1, hf2, hs1, hs2]
    rintro ⟨hfeq, hseq | hseq⟩
    · -- Co-oriented bond: derive `IsBondedAt S ε x.1.1`, contradicting `hbf`.
      apply hbf x.1.1
      refine ⟨hak, ?_, Or.inl ⟨?_, ?_, ?_⟩⟩
      · have hxa : (⟨x.1.1, Nat.lt_of_succ_lt hak⟩ : Fin k) = x.1 := Fin.ext rfl
        simp only [hxa]
        have hlt1 : firstPos S x.1 < firstPos S b :=
          (isLeximin_iff_idxOf.mp hS).2 x.1 b (by simp [b, Fin.lt_def])
        have h₁lt : firstPos S x.1 < S.length := List.idxOf_lt_length_iff.mpr (hSd.mem x.1)
        have h₂lt : firstPos S b < S.length := List.idxOf_lt_length_iff.mpr (hSd.mem b)
        by_contra hne
        have hgt : firstPos S x.1 + 1 < firstPos S b :=
          lt_of_le_of_ne hlt1 (Ne.symm hne)
        have hpo := posOffset_strictMono S hℓ.pos hgt (le_of_lt h₂lt)
        have hgi : S[firstPos S x.1] = x.1 := List.getElem_idxOf h₁lt
        rw [posOffset_succ S ℓ h₁lt, hgi] at hpo
        simp only [x'] at hfeq; omega
      · have hxa : (⟨x.1.1, Nat.lt_of_succ_lt hak⟩ : Fin k) = x.1 := Fin.ext rfl
        simp only [hxa]
        have h₁lt : secondPos S x.1 < S.length := (count_two_positions (hSd x.1)).2.2.1
        have h₂lt : secondPos S b < S.length := (count_two_positions (hSd b)).2.2.1
        have hg₁ : S[secondPos S x.1] = x.1 := (count_two_positions (hSd x.1)).2.2.2.2.1
        have hne_sb : secondPos S x.1 ≠ secondPos S b := fun he => by
          have hgb : S[secondPos S b] = b := (count_two_positions (hSd b)).2.2.2.2.1
          have : x.1 = b := by rw [← hg₁, ← hgb]; simp [he]
          simp [b, Fin.ext_iff] at this
        have hlt_sb : secondPos S x.1 < secondPos S b := by
          by_contra hge
          have hgt : secondPos S b < secondPos S x.1 := by omega
          have hle := posOffset_mono S ℓ hgt
          rw [posOffset_succ S ℓ h₂lt, (count_two_positions (hSd b)).2.2.2.2.1] at hle
          simp only [x'] at hseq
          have : (if ε b = .neg then ℓ b - 1 - 0 else 0) < ℓ b := by split_ifs <;> omega
          omega
        by_contra hne
        have hgt : secondPos S x.1 + 1 < secondPos S b :=
          lt_of_le_of_ne hlt_sb (Ne.symm hne)
        have hpo := posOffset_strictMono S hℓ.pos hgt (le_of_lt h₂lt)
        rw [posOffset_succ S ℓ h₁lt, hg₁] at hpo
        simp only [x'] at hseq
        have : (if ε x.1 = .neg then ℓ x.1 - 1 - x.2.1 else x.2.1) < ℓ x.1 := by
          split_ifs <;> omega
        omega
      · have hxa : (⟨x.1.1, Nat.lt_of_succ_lt hak⟩ : Fin k) = x.1 := Fin.ext rfl
        rw [hxa]; intro hneg
        have h2 : 2 ≤ ℓ x.1 := by
          have h := hℓ x.1; rw [if_neg (by rw [hneg]; decide)] at h; exact h
        have h₁lt : secondPos S x.1 < S.length := (count_two_positions (hSd x.1)).2.2.1
        have hg₁ : S[secondPos S x.1] = x.1 := (count_two_positions (hSd x.1)).2.2.2.2.1
        have hlt_sb : secondPos S x.1 < secondPos S b := by
          by_contra hge
          have h₂lt : secondPos S b < S.length := (count_two_positions (hSd b)).2.2.1
          have hne : secondPos S x.1 ≠ secondPos S b := fun he => by
            have : x.1 = b := by
              rw [← hg₁, ← (count_two_positions (hSd b)).2.2.2.2.1]; simp [he]
            simp [b, Fin.ext_iff] at this
          have hle := posOffset_mono S ℓ (show secondPos S b + 1 ≤ secondPos S x.1 by omega)
          rw [posOffset_succ S ℓ h₂lt, (count_two_positions (hSd b)).2.2.2.2.1] at hle
          simp only [x', hneg, ↓reduceIte] at hseq
          have : (if ε b = .neg then ℓ b - 1 - 0 else 0) < ℓ b := by split_ifs <;> omega
          omega
        have hle := posOffset_mono S ℓ hlt_sb
        rw [posOffset_succ S ℓ h₁lt, hg₁] at hle
        have := x.2.2; simp only [x', hneg, ↓reduceIte] at hseq; omega
      · intro hneg
        have h2 : 2 ≤ ℓ b := by have h := hℓ b; rw [if_neg (by rw [hneg]; decide)] at h; exact h
        have h₁lt : secondPos S x.1 < S.length := (count_two_positions (hSd x.1)).2.2.1
        have hg₁ : S[secondPos S x.1] = x.1 := (count_two_positions (hSd x.1)).2.2.2.2.1
        have hlt_sb : secondPos S x.1 < secondPos S b := by
          by_contra hge
          have h₂lt : secondPos S b < S.length := (count_two_positions (hSd b)).2.2.1
          have hne : secondPos S x.1 ≠ secondPos S b := fun he => by
            have : x.1 = b := by
              rw [← hg₁, ← (count_two_positions (hSd b)).2.2.2.2.1]; simp [he]
            simp [b, Fin.ext_iff] at this
          have hle := posOffset_mono S ℓ (show secondPos S b + 1 ≤ secondPos S x.1 by omega)
          rw [posOffset_succ S ℓ h₂lt, (count_two_positions (hSd b)).2.2.2.2.1] at hle
          have hb2 : 2 ≤ ℓ b := h2
          dsimp only [x'] at hseq; rw [if_pos hneg] at hseq; omega
        have hle := posOffset_mono S ℓ hlt_sb
        rw [posOffset_succ S ℓ h₁lt, hg₁] at hle
        have hb2 : 2 ≤ ℓ b := h2
        dsimp only [x'] at hseq; rw [if_pos hneg] at hseq
        have hxp := hℓ.pos x.1; have hxlt := x.2.2
        have : (if ε x.1 = .neg then ℓ x.1 - 1 - x.2.1 else x.2.1) ≤ ℓ x.1 - 1 := by
          split_ifs <;> omega
        omega
    · -- Anti-oriented bond: derive `IsBondedAt S ε x.1.1`, contradicting `hbf`.
      apply hbf x.1.1
      have hxa : (⟨x.1.1, Nat.lt_of_succ_lt hak⟩ : Fin k) = x.1 := Fin.ext rfl
      have h₁lt : secondPos S x.1 < S.length := (count_two_positions (hSd x.1)).2.2.1
      have h₂lt : secondPos S b < S.length := (count_two_positions (hSd b)).2.2.1
      have hg₁ : S[secondPos S x.1] = x.1 := (count_two_positions (hSd x.1)).2.2.2.2.1
      have hg₂ : S[secondPos S b] = b := (count_two_positions (hSd b)).2.2.2.2.1
      have hlt_bs : secondPos S b < secondPos S x.1 := by
        by_contra hge
        have hne : secondPos S x.1 ≠ secondPos S b := fun he => by
          have : x.1 = b := by rw [← hg₁, ← hg₂]; simp [he]
          simp [b, Fin.ext_iff] at this
        have hle := posOffset_mono S ℓ (show secondPos S x.1 + 1 ≤ secondPos S b by omega)
        rw [posOffset_succ S ℓ h₁lt, hg₁] at hle
        simp only [x'] at hseq
        have : (if ε x.1 = .neg then ℓ x.1 - 1 - x.2.1 else x.2.1) < ℓ x.1 := by
          split_ifs <;> omega
        omega
      have hle_bs := posOffset_mono S ℓ hlt_bs
      rw [posOffset_succ S ℓ h₂lt, hg₂] at hle_bs
      refine ⟨hak, ?_, Or.inr ⟨?_, ?_, ?_⟩⟩
      · simp only [hxa]
        have hlt1 : firstPos S x.1 < firstPos S b :=
          (isLeximin_iff_idxOf.mp hS).2 x.1 b (by simp [b, Fin.lt_def])
        have hf₁lt : firstPos S x.1 < S.length := List.idxOf_lt_length_iff.mpr (hSd.mem x.1)
        have hf₂lt : firstPos S b < S.length := List.idxOf_lt_length_iff.mpr (hSd.mem b)
        by_contra hne
        have hpo := posOffset_strictMono S hℓ.pos (lt_of_le_of_ne hlt1 (Ne.symm hne))
          (le_of_lt hf₂lt)
        have hgi : S[firstPos S x.1] = x.1 := List.getElem_idxOf hf₁lt
        rw [posOffset_succ S ℓ hf₁lt, hgi] at hpo
        simp only [x'] at hfeq; omega
      · simp only [hxa]
        by_contra hne
        have hpo := posOffset_strictMono S hℓ.pos
          (lt_of_le_of_ne hlt_bs (Ne.symm hne)) (le_of_lt h₁lt)
        rw [posOffset_succ S ℓ h₂lt, hg₂] at hpo
        simp only [x'] at hseq
        have : (if ε b = .neg then ℓ b - 1 - 0 else 0) < ℓ b := by split_ifs <;> omega
        omega
      · rw [hxa]; intro hpos1
        have h2 : 2 ≤ ℓ x.1 := by
          have h := hℓ x.1; rw [if_neg (by rw [hpos1]; decide)] at h; exact h
        have hnn : ε x.1 ≠ .neg := by rw [hpos1]; decide
        simp only [x', hnn, ↓reduceIte] at hseq
        have : (if ε b = .neg then ℓ b - 1 - 0 else 0) ≤ ℓ b - 1 := by split_ifs <;> omega
        omega
      · intro hpos2
        have h2 : 2 ≤ ℓ b := by
          have h := hℓ b; rw [if_neg (by rw [hpos2]; decide)] at h; exact h
        have hnn : ε b ≠ .neg := by rw [hpos2]; decide
        simp only [x', hnn, ↓reduceIte] at hseq; omega

/-- Sorted list of block start indices `0 = c_0 < c_1 < ... < c_{k-1} < n` of a nonempty DOW `w`. -/
def blockStarts {n : ℕ} (w : List (Fin n)) : List ℕ :=
  if n = 0 then []
  else 0 :: ((List.range (n - 1)).filter (fun j => !wordBonded w j)).map (· + 1)

/-- Packed factorization record for size-`n` leximin DOWs (`n ≥ 1`). -/
abbrev FactoredLeximin (n : ℕ) :=
  Σ k : Fin (n + 1), Σ t : Template k.1,
    {ℓ : Fin k.1 → ℕ // ValidLengths t.ε ℓ ∧ ∑ a, ℓ a = n}

/-- Forward map of the bond-free ternary-signed factorization bijection. -/
def factorToWord {n : ℕ} (F : FactoredLeximin n) : {w : List (Fin n) // IsLeximin w} :=
  ⟨inflateFin F.2.1.S F.2.1.ε F.2.2.1 F.2.2.2.2,
    isLeximin_inflateFin F.2.1.leximin F.2.1.ε F.2.2.2.1.pos F.2.2.2.2⟩

private lemma blockStarts_inflateFin {k n : ℕ} (hn : 1 ≤ n) {S : List (Fin k)} (hS : IsLeximin S)
    {ε : Fin k → BlockSign} (hbf : IsBondFree S ε) {ℓ : Fin k → ℕ} (hℓ : ValidLengths ε ℓ)
    (hsum : ∑ a : Fin k, ℓ a = n) :
    blockStarts (inflateFin S ε ℓ hsum) = (List.finRange k).map (blockOffset ℓ) := by
  let w := inflateFin S ε ℓ hsum
  have hk : 1 ≤ k := by
    by_contra hk0
    have hk0' : k = 0 := by omega
    subst hk0'
    have h0 : (∑ a : Fin 0, ℓ a) = 0 := rfl
    omega
  have hbij := flattenSigma_bijective hsum
  have hcut : ∀ j : ℕ, j < n - 1 →
      ((!wordBonded w j) = true ↔ j + 1 ∈ (List.finRange k).map (blockOffset ℓ)) := by
    intro j hj
    have hjlt : j < n := by omega
    obtain ⟨x, hx⟩ := hbij.2 ⟨j, hjlt⟩
    have hjv : (flattenSigma ℓ hsum x).1 = j := congrArg Fin.val hx
    have hwb := wordBonded_inflateFin_iff hS hbf hℓ hsum x (by omega)
    rw [hjv] at hwb
    simp only [Bool.not_eq_true', ← Bool.not_eq_true, List.mem_map, List.mem_finRange,
      true_and]
    constructor
    · intro hge
      have hge' : ¬ (x.2.1 + 1 < ℓ x.1) := mt hwb.mpr hge
      have hlast : x.2.1 + 1 = ℓ x.1 := by have := x.2.2; omega
      have hak : x.1.1 + 1 < k := by
        by_contra hbad
        have htot : blockOffset ℓ x.1 + ℓ x.1 = n := by
          rw [← hsum]
          have huniv : insert x.1 (Finset.univ.filter (· < x.1)) = Finset.univ := by
            ext b; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
              true_and, Fin.lt_def, Fin.ext_iff]
            exact ⟨fun _ => trivial, fun _ => by have := b.2; omega⟩
          rw [← huniv, Finset.sum_insert (by simp), blockOffset]; ring
        simp only [flattenSigma] at hjv; omega
      refine ⟨⟨x.1.1 + 1, hak⟩, ?_⟩
      rw [blockOffset_succ ℓ hak]
      have hxa : (⟨x.1.1, Nat.lt_of_succ_lt hak⟩ : Fin k) = x.1 := Fin.ext rfl
      rw [hxa]; simp only [flattenSigma] at hjv; omega
    · rintro ⟨b, hb⟩
      intro hwb_t
      have hlt : x.2.1 + 1 < ℓ x.1 := hwb.mp hwb_t
      rcases lt_trichotomy x.1 b with h | h | h
      · have hst : blockOffset ℓ x.1 + (x.2.1 + 1) < blockOffset ℓ b :=
          blockOffset_strict ℓ h ⟨x.2.1 + 1, hlt⟩
        simp only [flattenSigma] at hjv; omega
      · subst h; simp only [flattenSigma] at hjv; omega
      · have hst := blockOffset_strict ℓ h ⟨0, hℓ.pos b⟩
        simp only [flattenSigma] at hjv; omega
  have hbo0 : blockOffset ℓ ⟨0, hk⟩ = 0 := by
    have : Finset.univ.filter (· < (⟨0, hk⟩ : Fin k)) = ∅ := by
      ext b; simp [Fin.lt_def]
    simp [blockOffset, this]
  have hbo_strict : List.Pairwise (· < ·) ((List.finRange k).map (blockOffset ℓ)) := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp (fun {a b} (hab : a < b) => ?_) (List.pairwise_lt_finRange k)
    exact blockOffset_strict ℓ hab ⟨0, hℓ.pos a⟩
  have hlhs_strict : List.Pairwise (· < ·) (blockStarts w) := by
    simp only [blockStarts, show n ≠ 0 by omega, ↓reduceIte, List.pairwise_cons]
    refine ⟨fun y hy => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy; omega, ?_⟩
    rw [List.pairwise_map]
    exact List.Pairwise.imp (fun {a b} (h : a < b) => by omega)
      (List.pairwise_lt_range.filter _)
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => (lt_asymm h1 h2).elim) hlhs_strict
    hbo_strict ?_
  refine (List.perm_ext_iff_of_nodup hlhs_strict.nodup hbo_strict.nodup).mpr fun m => ?_
  simp only [blockStarts, show n ≠ 0 by omega, ↓reduceIte, List.mem_cons, List.mem_map,
    List.mem_filter, List.mem_range]
  by_cases hm0 : m = 0
  · subst hm0; simp only [true_or, true_iff]
    exact ⟨⟨0, hk⟩, List.mem_finRange _, hbo0⟩
  · simp only [hm0, false_or]
    constructor
    · rintro ⟨j, ⟨hj, hnb⟩, rfl⟩
      exact (List.mem_map.mp ((hcut j hj).mp hnb))
    · rintro ⟨b, _, rfl⟩
      have hbpos : 0 < blockOffset ℓ b := by
        have hne : b ≠ ⟨0, hk⟩ := fun he => hm0 (he ▸ hbo0)
        have hlt : (⟨0, hk⟩ : Fin k) < b := by
          have : b.1 ≠ 0 := fun h => hne (Fin.ext h); change 0 < b.1; omega
        have := blockOffset_strict ℓ hlt ⟨0, hℓ.pos ⟨0, hk⟩⟩
        omega
      have hblt : blockOffset ℓ b < n := by
        have := blockOffset_add_lt ℓ ⟨b, ⟨0, hℓ.pos b⟩⟩; simp only [Nat.add_zero] at this; omega
      refine ⟨blockOffset ℓ b - 1, ⟨by omega, ?_⟩, by omega⟩
      apply (hcut (blockOffset ℓ b - 1) (by omega)).mpr
      rw [show blockOffset ℓ b - 1 + 1 = blockOffset ℓ b by omega]
      exact List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩

lemma factorToWord_injective (n : ℕ) : Function.Injective (factorToWord (n := n)) := by
  by_cases hn0 : n = 0
  · subst hn0
    rintro ⟨⟨k₁, hk₁⟩, t₁, ℓ₁, hℓ₁, hs₁⟩ ⟨⟨k₂, hk₂⟩, t₂, ℓ₂, hℓ₂, hs₂⟩ _
    have hk10 : k₁ = 0 := by
      by_contra h; have := hℓ₁.pos ⟨0, by omega⟩
      have hle : ℓ₁ ⟨0, by omega⟩ ≤ ∑ a, ℓ₁ a :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
      omega
    have hk20 : k₂ = 0 := by
      by_contra h; have := hℓ₂.pos ⟨0, by omega⟩
      have hle : ℓ₂ ⟨0, by omega⟩ ≤ ∑ a, ℓ₂ a :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
      omega
    subst hk10 hk20
    have hS1 : t₁.S = [] := List.eq_nil_of_length_eq_zero t₁.leximin.1.length_eq
    have hS2 : t₂.S = [] := List.eq_nil_of_length_eq_zero t₂.leximin.1.length_eq
    have hε : t₁.ε = t₂.ε := funext fun a => Fin.elim0 a
    have ht : t₁ = t₂ := by cases t₁; cases t₂; simp only at hS1 hS2 hε; subst hS1 hS2 hε; rfl
    subst ht
    have hℓ : ℓ₁ = ℓ₂ := funext fun a => Fin.elim0 a
    subst hℓ; rfl
  · have hn : 1 ≤ n := by omega
    rintro ⟨⟨k₁, hk₁⟩, t₁, ℓ₁, hℓ₁, hs₁⟩ ⟨⟨k₂, hk₂⟩, t₂, ℓ₂, hℓ₂, hs₂⟩ heq
    have hw : inflateFin t₁.S t₁.ε ℓ₁ hs₁ = inflateFin t₂.S t₂.ε ℓ₂ hs₂ :=
      congrArg Subtype.val heq
    have hbs : (List.finRange k₁).map (blockOffset ℓ₁) =
        (List.finRange k₂).map (blockOffset ℓ₂) := by
      rw [← blockStarts_inflateFin hn t₁.leximin t₁.bondFree hℓ₁ hs₁, hw,
        blockStarts_inflateFin hn t₂.leximin t₂.bondFree hℓ₂ hs₂]
    have hkeq : k₁ = k₂ := by simpa using congrArg List.length hbs
    subst hkeq
    have hbo : ∀ a : Fin k₁, blockOffset ℓ₁ a = blockOffset ℓ₂ a := by
      intro a
      have := congrArg (fun l => l[a.1]?) hbs
      simpa using this
    have hℓeq : ℓ₁ = ℓ₂ := by
      funext a
      by_cases ha : a.1 + 1 < k₁
      · have h1 := blockOffset_succ ℓ₁ ha
        have h2 := blockOffset_succ ℓ₂ ha
        have hb1 := hbo ⟨a.1 + 1, ha⟩
        have hb2 := hbo a
        have hxa : (⟨a.1, Nat.lt_of_succ_lt ha⟩ : Fin k₁) = a := Fin.ext rfl
        rw [hxa] at h1 h2; omega
      · have hamax : a.1 + 1 = k₁ := Nat.le_antisymm a.2 (Nat.not_lt.mp ha)
        have htot : ∀ (ℓ : Fin k₁ → ℕ), blockOffset ℓ a + ℓ a = ∑ b, ℓ b := fun ℓ => by
          have huniv : insert a (Finset.univ.filter (· < a)) = Finset.univ := by
            ext b; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
              true_and, Fin.lt_def, Fin.ext_iff]
            refine ⟨fun _ => trivial, fun _ => ?_⟩
            rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp (lt_of_lt_of_eq b.2 hamax.symm)) with
              h | h
            · exact Or.inl h
            · exact Or.inr h
          rw [← huniv, Finset.sum_insert (by simp), blockOffset]; ring
        have h1 := htot ℓ₁; have h2 := htot ℓ₂; have hb := hbo a; rw [hs₁] at h1; rw [hs₂] at h2
        omega
    subst hℓeq
    have hbij := flattenSigma_bijective hs₁
    have hinf : inflate t₁.S t₁.ε ℓ₁ = inflate t₂.S t₂.ε ℓ₁ :=
      List.map_injective_iff.mpr hbij.1 hw
    have hεeq : t₁.ε = t₂.ε := by
      funext a
      by_cases h1 : ℓ₁ a = 1
      · have he1 : t₁.ε a = .zero := by
          by_contra h; have := hℓ₁ a; simp [h, h1] at this
        have he2 : t₂.ε a = .zero := by
          by_contra h; have := hℓ₂ a; simp [h, h1] at this
        rw [he1, he2]
      · have h2 : 2 ≤ ℓ₁ a := by have := hℓ₁.pos a; omega
        have hne1 : t₁.ε a ≠ .zero := fun h => h1 (by have := hℓ₁ a; simpa [h] using this)
        have hne2 : t₂.ε a ≠ .zero := fun h => h1 (by have := hℓ₂ a; simpa [h] using this)
        let x₀ : Σ c : Fin k₁, Fin (ℓ₁ c) := ⟨a, ⟨0, by omega⟩⟩
        let x₁ : Σ c : Fin k₁, Fin (ℓ₁ c) := ⟨a, ⟨1, by omega⟩⟩
        have hs01 : secondPos (inflate t₁.S t₁.ε ℓ₁) x₀ < secondPos (inflate t₁.S t₁.ε ℓ₁) x₁ ↔
            t₁.ε a ≠ .neg := by
          rw [(inflate_positions t₁.leximin.1 t₁.ε ℓ₁ x₀).2,
            (inflate_positions t₁.leximin.1 t₁.ε ℓ₁ x₁).2]
          simp only [x₀, x₁]; split_ifs with h <;> simp [h]
        have hs02 : secondPos (inflate t₂.S t₂.ε ℓ₁) x₀ < secondPos (inflate t₂.S t₂.ε ℓ₁) x₁ ↔
            t₂.ε a ≠ .neg := by
          rw [(inflate_positions t₂.leximin.1 t₂.ε ℓ₁ x₀).2,
            (inflate_positions t₂.leximin.1 t₂.ε ℓ₁ x₁).2]
          simp only [x₀, x₁]; split_ifs with h <;> simp [h]
        rw [hinf] at hs01
        have hiff := hs01.symm.trans hs02
        cases h1c : t₁.ε a <;> cases h2c : t₂.ε a <;> simp_all
    -- Recover `S` by applying `filterMap (fun x => if x.2.1 = 0 then some x.1 else none)`.
    have hrec : ∀ (S : List (Fin k₁)) (ε : Fin k₁ → BlockSign),
        (inflate S ε ℓ₁).filterMap (fun x => if x.2.1 = 0 then some x.1 else none) = S := by
      intro S ε
      have hem : ∀ i : Fin S.length,
          (emitBlock S ε ℓ₁ i).filterMap (fun x => if x.2.1 = 0 then some x.1 else none) =
            [S[i]] := by
        intro i
        have hfwd_gen : ∀ (a : Fin k₁) (m : ℕ), 0 < m →
            ((List.finRange m).map (fun t : Fin m => (a, t.1))).filterMap
              (fun p : Fin k₁ × ℕ => if p.2 = 0 then some p.1 else none) = [a] := by
          intro a m hm
          cases m with
          | zero => omega
          | succ m' =>
            rw [List.finRange_succ]; simp only [List.map_cons, List.filterMap_cons, Fin.val_zero,
              ↓reduceIte, List.cons.injEq, true_and]
            apply List.filterMap_eq_nil_iff.mpr
            intro p hp; simp only [List.mem_map] at hp
            obtain ⟨_, ⟨_, _, rfl⟩, rfl⟩ := hp; simp
        have hfwd : ∀ a : Fin k₁,
            ((List.finRange (ℓ₁ a)).map (Sigma.mk a)).filterMap
              (fun x : Σ b : Fin k₁, Fin (ℓ₁ b) =>
                if x.2.1 = 0 then some x.1 else none) = [a] := by
          intro a
          simpa [List.filterMap_map, Function.comp_def] using hfwd_gen a (ℓ₁ a) (hℓ₁.pos a)
        simp only [emitBlock]
        split_ifs
        · exact hfwd S[i]
        · rw [List.filterMap_reverse, hfwd S[i]]; rfl
        · exact hfwd S[i]
      rw [inflate, List.filterMap_flatMap]
      have : (List.finRange S.length).flatMap (fun i : Fin S.length => [S[i]]) = S := by
        have hfm : ∀ l : List (Fin S.length),
            l.flatMap (fun j => [S[j]]) = l.map (fun j => S[j]) := by
          intro l; induction l with
          | nil => rfl
          | cons j js ih => rw [List.flatMap_cons, ih]; rfl
        rw [hfm]; exact List.map_getElem_finRange S
      conv_rhs => rw [← this]
      congr 1; funext i; exact hem i
    have hSeq : t₁.S = t₂.S := by
      rw [← hrec t₁.S t₁.ε, hinf, hrec t₂.S t₂.ε]
    have hteq : t₁ = t₂ := by
      cases t₁; cases t₂; simp only at hSeq hεeq; subst hSeq hεeq; rfl
    subst hteq; rfl

private lemma filterMap_indices {α β : Type*} (f : α → Option β) :
    ∀ (l : List α), ∃ idxs : List ℕ,
      List.Pairwise (· < ·) idxs ∧
      ∃ (_ : idxs.length = (l.filterMap f).length),
      ∀ (m : ℕ) (hm : m < idxs.length),
        ∃ (hml : idxs[m] < l.length),
          f l[idxs[m]] = some ((l.filterMap f)[m]'(by omega)) ∧
          ∀ q (hq : q < l.length), f l[q] = some ((l.filterMap f)[m]'(by omega)) → q ∈ idxs
  | [] => ⟨[], .nil, rfl, fun _ h => by simp at h⟩
  | u :: us => by
    obtain ⟨idxs, hpw, hlen, hspec⟩ := filterMap_indices f us
    cases htu : f u with
    | none =>
      refine ⟨idxs.map (· + 1), List.pairwise_map.mpr (hpw.imp fun h => by omega),
        by simp [htu, hlen], fun m hm => ?_⟩
      simp only [List.length_map] at hm
      obtain ⟨hml, htl, hall⟩ := hspec m hm
      refine ⟨by simp [hml], by simpa [htu] using htl, fun q hq hqeq => ?_⟩
      cases q with
      | zero => simp [htu] at hqeq
      | succ q' =>
        exact List.mem_map.mpr ⟨q', hall q' (by simpa using hq) (by simpa [htu] using hqeq), rfl⟩
    | some a =>
      refine ⟨0 :: idxs.map (· + 1), ?_, by simp [htu, hlen], fun m hm => ?_⟩
      · rw [List.pairwise_cons, List.pairwise_map]
        exact ⟨fun y hy => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy; omega,
          hpw.imp fun h => by omega⟩
      · cases m with
        | zero =>
          refine ⟨by simp, by simp [htu], fun q hq hqeq => ?_⟩
          cases q with
          | zero => simp
          | succ q' =>
            simp only [List.filterMap_cons, htu, List.getElem_cons_zero] at hqeq
            have hq' : q' < us.length := by simpa using hq
            have hmem : a ∈ us.filterMap f :=
              List.mem_filterMap.mpr ⟨us[q'], List.getElem_mem hq', hqeq⟩
            obtain ⟨r, hr, hgr⟩ := List.getElem_of_mem hmem
            exact List.mem_cons_of_mem _ (List.mem_map.mpr
              ⟨q', (hspec r (by omega)).2.2 q' hq' (by simpa [hgr] using hqeq), rfl⟩)
        | succ m' =>
          simp only [List.length_cons, List.length_map] at hm
          obtain ⟨hml, htl, hall⟩ := hspec m' (by omega)
          refine ⟨by simp [hml], by simpa [htu] using htl, fun q hq hqeq => ?_⟩
          cases q with
          | zero => simp
          | succ q' =>
            exact List.mem_cons_of_mem _ (List.mem_map.mpr
              ⟨q', hall q' (by simpa using hq) (by simpa [htu] using hqeq), rfl⟩)

private lemma nodup_withFirstOcc {k : ℕ} {S : List (Fin k)} (hS : IsDOW k S) :
    ((List.finRange S.length).map (fun i : Fin S.length =>
      (S[i], decide ((i : ℕ) = firstPos S S[i])))).Nodup := by
  rw [List.nodup_map_iff_inj_on (List.nodup_finRange _)]
  intro i _ j _ heq
  have hS_eq : S[i] = S[j] := congrArg Prod.fst heq
  have hb_eq : decide ((i : ℕ) = firstPos S S[i]) = decide ((j : ℕ) = firstPos S S[j]) :=
    congrArg Prod.snd heq
  obtain ⟨h12, _, _, _, _, hiff, _⟩ := count_two_positions (hS S[i])
  have hi := (hiff i.1 i.2).mp rfl
  have hj := (hiff j.1 j.2).mp hS_eq.symm
  rw [← hS_eq] at hb_eq
  have hne' : ¬ (secondPos S S[i] = firstPos S S[i]) := ne_of_gt h12
  apply Fin.ext
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · omega
  · simp only [hi, hj, decide_true, decide_eq_false hne', reduceCtorEq] at hb_eq
  · simp only [hi, hj, decide_true, decide_eq_false hne', reduceCtorEq] at hb_eq
  · omega

private lemma factorToWord_isBondFree {n k : ℕ} {w : List (Fin n)} {S : List (Fin k)}
    {ε : Fin k → BlockSign} {ℓ : Fin k → ℕ} {hsum : ∑ a, ℓ a = n} {cs : List ℕ}
    (hS_dow : IsDOW k S) (hℓ_valid : ValidLengths ε ℓ)
    (hwinf : inflateFin S ε ℓ hsum = w) (hcs_len : cs.length = k)
    (hcs_lt : ∀ a : Fin k, cs[a.1]'(hcs_len ▸ a.2) < n)
    (hcs_mono : ∀ {i j : ℕ} (hi : i < k) (hj : j < k), i < j →
      cs[i]'(hcs_len ▸ hi) < cs[j]'(hcs_len ▸ hj))
    (hflat_val : ∀ x : Σ a : Fin k, Fin (ℓ a),
      (flattenSigma ℓ hsum x).1 = cs[x.1.1]'(hcs_len ▸ x.1.2) + x.2.1)
    (hℓ_step : ∀ j (hj : j + 1 < k),
      cs[j]'(hcs_len ▸ Nat.lt_of_succ_lt hj) + ℓ ⟨j, Nat.lt_of_succ_lt hj⟩ =
        cs[j + 1]'(hcs_len ▸ hj))
    (hbond_cut : ∀ j (hj : j + 1 < k), wordBonded w (cs[j + 1]'(hcs_len ▸ hj) - 1) = false) :
    IsBondFree S ε := by
  have hbij := flattenSigma_bijective hsum
  have hℓ_pos := hℓ_valid.pos
  rintro j ⟨hj, hfeq, hseq⟩
  let a : Fin k := ⟨j, Nat.lt_of_succ_lt hj⟩
  let b : Fin k := ⟨j + 1, hj⟩
  have hcut := hbond_cut j hj
  have hpa : 1 ≤ ℓ a := hℓ_pos a
  have hpb_pos : 1 ≤ ℓ b := hℓ_pos b
  let x : Σ c : Fin k, Fin (ℓ c) := ⟨a, ⟨ℓ a - 1, by omega⟩⟩
  let x' : Σ c : Fin k, Fin (ℓ c) := ⟨b, ⟨0, hℓ_pos b⟩⟩
  have hp : 0 < cs[j + 1]'(hcs_len ▸ hj) := by
    have := hcs_mono (by omega : 0 < k) hj (by omega); omega
  have hxv : (flattenSigma ℓ hsum x).1 = cs[j + 1]'(hcs_len ▸ hj) - 1 := by
    have hfv : (flattenSigma ℓ hsum x).1 = cs[j]'(hcs_len ▸ Nat.lt_of_succ_lt hj) + (ℓ a - 1) :=
      hflat_val x
    have hst : cs[j]'(hcs_len ▸ Nat.lt_of_succ_lt hj) + ℓ a = cs[j + 1]'(hcs_len ▸ hj) :=
      hℓ_step j hj
    omega
  have hlt_n : cs[j + 1]'(hcs_len ▸ hj) - 1 + 1 < n := by
    have hcb : cs[j + 1]'(hcs_len ▸ hj) < n := hcs_lt b; omega
  have hx'v : (⟨cs[j + 1]'(hcs_len ▸ hj) - 1 + 1, hlt_n⟩ : Fin n) = flattenSigma ℓ hsum x' := by
    apply Fin.ext; rw [hflat_val]; dsimp only [x', b]; omega
  have hxv' : (⟨cs[j + 1]'(hcs_len ▸ hj) - 1, Nat.lt_of_succ_lt hlt_n⟩ : Fin n) =
      flattenSigma ℓ hsum x := Fin.ext hxv.symm
  rw [wordBonded, dif_pos hlt_n, decide_eq_false_iff_not] at hcut
  apply hcut
  rw [hxv', hx'v, ← hwinf, inflateFin,
    firstPos_map_injective hbij.1, firstPos_map_injective hbij.1,
    secondPos_map_injective hbij.1, secondPos_map_injective hbij.1,
    (inflate_positions hS_dow ε ℓ x).1, (inflate_positions hS_dow ε ℓ x').1,
    (inflate_positions hS_dow ε ℓ x).2, (inflate_positions hS_dow ε ℓ x').2]
  have hf1 : firstPos S a < S.length := List.idxOf_lt_length_iff.mpr (hS_dow.mem a)
  have hga : S[firstPos S a] = a := List.getElem_idxOf hf1
  have hfeq' : firstPos S b = firstPos S a + 1 := hfeq
  refine ⟨by dsimp only [x, x']; rw [hfeq', posOffset_succ S ℓ hf1, hga]; omega, ?_⟩
  rcases hseq with ⟨hs, hna, hnb⟩ | ⟨hs, hpa, hpb⟩
  · left
    have hs1 : secondPos S a < S.length := (count_two_positions (hS_dow a)).2.2.1
    have hg1 : S[secondPos S a] = a := (count_two_positions (hS_dow a)).2.2.2.2.1
    have hs' : secondPos S b = secondPos S a + 1 := hs
    have h1 : (if ε a = .neg then ℓ a - 1 - (ℓ a - 1) else ℓ a - 1) = ℓ a - 1 := if_neg hna
    have h2 : (if ε b = .neg then ℓ b - 1 - 0 else 0) = 0 := if_neg hnb
    dsimp only [x, x']; rw [h1, h2, hs', posOffset_succ S ℓ hs1, hg1]; omega
  · right
    have hs2 : secondPos S b < S.length := (count_two_positions (hS_dow b)).2.2.1
    have hg2 : S[secondPos S b] = b := (count_two_positions (hS_dow b)).2.2.2.2.1
    have hs' : secondPos S a = secondPos S b + 1 := hs
    have h1 : (if ε a = .neg then ℓ a - 1 - (ℓ a - 1) else ℓ a - 1) = 0 := by
      cases hca : ε a
      · have h : ℓ a = 1 := by have hv := hℓ_valid a; rwa [if_pos hca] at hv
        simp [h]
      · exact absurd hca hpa
      · simp
    have h2 : (if ε b = .neg then ℓ b - 1 - 0 else 0) = ℓ b - 1 := by
      cases hcb : ε b
      · have h : ℓ b = 1 := by have hv := hℓ_valid b; rwa [if_pos hcb] at hv
        simp [h]
      · exact absurd hcb hpb
      · simp
    dsimp only [x, x']; rw [h1, h2, hs', posOffset_succ S ℓ hs2, hg2]; omega

private lemma factorToWord_inflate_eq {n : ℕ} {w : List (Fin n)} (cs : List ℕ)
    (toLeader : Fin n → Option (Fin cs.length))
    (S : List (Fin cs.length)) (ε : Fin cs.length → BlockSign) (ℓ : Fin cs.length → ℕ)
    (hsum : ∑ a, ℓ a = n) (hwd : IsDOW n w) (hS_dow : IsDOW cs.length S)
    (hS_def : w.filterMap toLeader = S)
    (hℓ_pos : ∀ a, 1 ≤ ℓ a)
    (hcs_lt : ∀ a : Fin cs.length, cs[a.1] < n)
    (htl_eq : ∀ (u : Fin n) (a : Fin cs.length), toLeader u = some a → u = ⟨cs[a.1], hcs_lt a⟩)
    (hflat_val : ∀ x : Σ a : Fin cs.length, Fin (ℓ a),
      (flattenSigma ℓ hsum x).1 = cs[x.1.1] + x.2.1)
    (hrun : ∀ (a : Fin cs.length) (t : ℕ) (ht : t < ℓ a),
      let u : Fin n := ⟨cs[a.1] + t, by
        have := (flattenSigma ℓ hsum ⟨a, ⟨t, ht⟩⟩).2; rwa [hflat_val] at this⟩
      let u0 : Fin n := ⟨cs[a.1], hcs_lt a⟩
      firstPos w u = firstPos w u0 + t ∧
      (if ε a = .neg then secondPos w u + t = secondPos w u0
       else secondPos w u = secondPos w u0 + t)) :
    inflateFin S ε ℓ hsum = w := by
  let k := cs.length
  let leader : Fin k → Fin n := fun a => ⟨cs[a.1], hcs_lt a⟩
  have hbij := flattenSigma_bijective hsum
  -- Map each leader occurrence in `w` to its full contiguous block in `w`.
  let startOf : Fin k → Bool → ℕ := fun a isFirst =>
    if isFirst then firstPos w (leader a)
    else if ε a = .neg then secondPos w (leader a) + 1 - ℓ a
    else secondPos w (leader a)
  let blockList : Fin k → Bool → List (Fin n) := fun a isFirst =>
    let fwd := (List.finRange (ℓ a)).map (fun t => flattenSigma ℓ hsum ⟨a, t⟩)
    if isFirst then fwd else if ε a = .neg then fwd.reverse else fwd
  have hslice : ∀ (a : Fin k) (b : Bool),
      startOf a b + ℓ a ≤ w.length ∧
      (w.drop (startOf a b)).take (ℓ a) = blockList a b := by
    intro a b
    have hp1 := (count_two_positions (hwd (leader a))).2.1
    have hp2 := (count_two_positions (hwd (leader a))).2.2.1
    cases b
    · -- Second occurrence
      by_cases hneg : ε a = .neg
      · have hlast := (hrun a (ℓ a - 1) (by have := hℓ_pos a; omega)).2
        simp only [hneg, ↓reduceIte] at hlast
        have hsp0_lt := (count_two_positions (hwd (leader a))).2.2.1
        have hst : startOf a false + ℓ a ≤ w.length := by
          have := hℓ_pos a
          simp only [startOf, Bool.false_eq_true, ↓reduceIte, hneg, leader] at *
          omega
        refine ⟨hst, List.ext_getElem (by simp [blockList, hneg]; omega) fun i hi1 hi2 => ?_⟩
        simp only [List.getElem_take, List.getElem_drop, startOf, Bool.false_eq_true,
          ↓reduceIte, hneg, blockList, List.getElem_reverse, List.length_map,
          List.length_finRange, List.getElem_map, List.getElem_finRange]
        have ht : ℓ a - 1 - i < ℓ a := by simp [blockList, hneg] at hi2; omega
        have hr := (hrun a (ℓ a - 1 - i) ht).2
        simp only [hneg, ↓reduceIte] at hr
        have hidx : secondPos w (leader a) + 1 - ℓ a + i =
            secondPos w (flattenSigma ℓ hsum ⟨a, ⟨ℓ a - 1 - i, ht⟩⟩) := by
          have hfeq : (⟨cs[a.1] + (ℓ a - 1 - i), by
              have := (flattenSigma ℓ hsum ⟨a, ⟨ℓ a - 1 - i, ht⟩⟩).2
              rw [hflat_val] at this; exact this⟩ : Fin n) =
              flattenSigma ℓ hsum ⟨a, ⟨ℓ a - 1 - i, ht⟩⟩ := by
            apply Fin.ext; simp [hflat_val]
          have hpos_a := hℓ_pos a
          have hi_lt : i < ℓ a := by simp [blockList, hneg] at hi2; omega
          rw [hfeq] at hr; dsimp only [leader] at hr ⊢; omega
        simp only [hidx]
        exact (count_two_positions (hwd _)).2.2.2.2.1
      · have hlast := (hrun a (ℓ a - 1) (by have := hℓ_pos a; omega)).2
        simp only [hneg, ↓reduceIte] at hlast
        have hlast_lt := (count_two_positions (hwd
          (flattenSigma ℓ hsum ⟨a, ⟨ℓ a - 1, by have := hℓ_pos a; omega⟩⟩))).2.2.1
        have hfeq0 : (⟨cs[a.1] + (ℓ a - 1), by
            have := (flattenSigma ℓ hsum ⟨a, ⟨ℓ a - 1, by have := hℓ_pos a; omega⟩⟩).2
            rwa [hflat_val] at this⟩ : Fin n) =
            flattenSigma ℓ hsum ⟨a, ⟨ℓ a - 1, by have := hℓ_pos a; omega⟩⟩ := by
          apply Fin.ext; simp [hflat_val]
        rw [hfeq0] at hlast
        have hst : startOf a false + ℓ a ≤ w.length := by
          have := hℓ_pos a
          simp only [startOf, Bool.false_eq_true, ↓reduceIte, hneg, leader] at *
          omega
        refine ⟨hst, List.ext_getElem (by simp [blockList, hneg]; omega) fun i hi1 hi2 => ?_⟩
        have hi : i < ℓ a := by simpa [blockList, hneg] using hi2
        simp only [List.getElem_take, List.getElem_drop, startOf, Bool.false_eq_true,
          ↓reduceIte, hneg, blockList, List.getElem_map, List.getElem_finRange]
        have hr := (hrun a i hi).2
        simp only [hneg, ↓reduceIte] at hr
        have hfeq : (⟨cs[a.1] + i, by
            have := (flattenSigma ℓ hsum ⟨a, ⟨i, hi⟩⟩).2
            rwa [hflat_val] at this⟩ : Fin n) = flattenSigma ℓ hsum ⟨a, ⟨i, hi⟩⟩ := by
          apply Fin.ext; simp [hflat_val]
        rw [hfeq] at hr
        have hidx_eq : ∀ {u v : ℕ} (hu : u < w.length) (hv : v < w.length),
            u = v → w[u] = w[v] := by rintro u _ _ _ rfl; rfl
        exact (hidx_eq _ ((count_two_positions (hwd _)).2.2.1) hr.symm).trans
          (count_two_positions (hwd _)).2.2.2.2.1
    · -- First occurrence
      have hlast := (hrun a (ℓ a - 1) (by have := hℓ_pos a; omega)).1
      have hfeq0 : (⟨cs[a.1] + (ℓ a - 1), by
          have := (flattenSigma ℓ hsum ⟨a, ⟨ℓ a - 1, by have := hℓ_pos a; omega⟩⟩).2
          rwa [hflat_val] at this⟩ : Fin n) =
          flattenSigma ℓ hsum ⟨a, ⟨ℓ a - 1, by have := hℓ_pos a; omega⟩⟩ := by
        apply Fin.ext; simp [hflat_val]
      rw [hfeq0] at hlast
      have hlast_lt := (count_two_positions (hwd
        (flattenSigma ℓ hsum ⟨a, ⟨ℓ a - 1, by have := hℓ_pos a; omega⟩⟩))).2.1
      have hst : startOf a true + ℓ a ≤ w.length := by
        have := hℓ_pos a; simp only [startOf, ↓reduceIte, leader] at *; omega
      refine ⟨hst, List.ext_getElem (by simp [blockList]; omega) fun i hi1 hi2 => ?_⟩
      have hi : i < ℓ a := by simpa [blockList] using hi2
      simp only [List.getElem_take, List.getElem_drop, startOf, ↓reduceIte,
        blockList, List.getElem_map, List.getElem_finRange]
      clear toLeader htl_eq hS_def S hS_dow
      set u := flattenSigma ℓ hsum ⟨a, ⟨i, hi⟩⟩
      have hfl_lt : cs[a.1] + i < n := by rw [← hflat_val ⟨a, ⟨i, hi⟩⟩]; exact u.2
      have hr := (hrun a i hi).1
      have hfeq : (⟨cs[a.1] + i, hfl_lt⟩ : Fin n) = u :=
        Fin.ext (hflat_val ⟨a, ⟨i, hi⟩⟩).symm
      have hr' : firstPos w u = firstPos w (leader a) + i := hfeq ▸ hr
      have hcu := count_two_positions (hwd u)
      have hidx_eq : ∀ {x y : ℕ} (hx : x < w.length) (hy : y < w.length),
          x = y → w[x] = w[y] := by rintro x _ _ _ rfl; rfl
      exact (hidx_eq _ hcu.2.1 hr'.symm).trans hcu.2.2.2.1
  -- The `2 * k` intervals `[startOf a b, startOf a b + ℓ a)` partition `[0, 2 * n)`.
  let leaderPos : Fin k → Bool → ℕ := fun a b =>
    if b then firstPos w (leader a) else secondPos w (leader a)
  have hdisj : ∀ a₁ b₁ a₂ b₂, (a₁, b₁) ≠ (a₂, b₂) →
      startOf a₁ b₁ + ℓ a₁ ≤ startOf a₂ b₂ ∨ startOf a₂ b₂ + ℓ a₂ ≤ startOf a₁ b₁ := by
    clear toLeader htl_eq hS_def S hS_dow
    intro a₁ b₁ a₂ b₂ hne
    by_contra hlap
    push Not at hlap
    let p := max (startOf a₁ b₁) (startOf a₂ b₂)
    have hdef_p : p = max (startOf a₁ b₁) (startOf a₂ b₂) := rfl
    have hp1 : p - startOf a₁ b₁ < ℓ a₁ := by
      have := hℓ_pos a₁; rw [hdef_p]; omega
    have hp2 : p - startOf a₂ b₂ < ℓ a₂ := by
      have := hℓ_pos a₂; rw [hdef_p]; omega
    have hlen1 := (hslice a₁ b₁).1
    have hpw : p < w.length := by omega
    have hmem_blk : ∀ a b idx (hidx : idx < ℓ a),
        ∃ t : Fin (ℓ a), (blockList a b)[idx]'(by
          dsimp [blockList]; split_ifs <;> simp [hidx]) =
          flattenSigma ℓ hsum ⟨a, t⟩ := by
      intro a b idx hidx
      dsimp only [blockList]
      split_ifs
      · exact ⟨⟨idx, hidx⟩, by simp⟩
      · exact ⟨⟨ℓ a - 1 - idx, by omega⟩, by simp⟩
      · exact ⟨⟨idx, hidx⟩, by simp⟩
    have hg : ∀ a b (hge : startOf a b ≤ p) (hlt : p - startOf a b < ℓ a),
        ∃ t, w[p] = flattenSigma ℓ hsum ⟨a, t⟩ := by
      intro a b hge hlt
      obtain ⟨t, ht⟩ := hmem_blk a b (p - startOf a b) hlt
      refine ⟨t, ?_⟩
      rw [← ht]
      have hs := congrArg (fun l => l[p - startOf a b]?) (hslice a b).2
      have hl : p - startOf a b < ((w.drop (startOf a b)).take (ℓ a)).length := by
        have := (hslice a b).1; simp; omega
      have hr : p - startOf a b < (blockList a b).length := by
        dsimp [blockList]; split_ifs <;> simp [hlt]
      rw [List.getElem?_eq_getElem hl, List.getElem?_eq_getElem hr] at hs
      have hval := Option.some.inj hs
      simpa [Nat.add_sub_cancel' hge] using hval
    obtain ⟨t₁, ht₁⟩ := hg a₁ b₁ (le_max_left _ _) hp1
    obtain ⟨t₂, ht₂⟩ := hg a₂ b₂ (le_max_right _ _) hp2
    have hsig := hbij.1 (ht₁.symm.trans ht₂)
    have ha : a₁ = a₂ := congrArg Sigma.fst hsig
    subst ha
    have hb : b₁ ≠ b₂ := fun h => hne (by rw [h])
    have htx : t₁ = t₂ := eq_of_heq (Sigma.mk.inj hsig).2
    subst htx
    -- Distinct `b₁ ≠ b₂` gives `firstPos < secondPos`, whereas `p` equals both!
    have hpos_in : ∀ b, startOf a₁ b ≤ p → p < startOf a₁ b + ℓ a₁ →
        w[p] = flattenSigma ℓ hsum ⟨a₁, t₁⟩ →
        p = if b then firstPos w (flattenSigma ℓ hsum ⟨a₁, t₁⟩)
            else secondPos w (flattenSigma ℓ hsum ⟨a₁, t₁⟩) := by
      intro b h1 h2 hwp
      have hfeq : (⟨cs[a₁.1] + t₁.1, by
          have := (flattenSigma ℓ hsum ⟨a₁, t₁⟩).2
          rwa [hflat_val] at this⟩ : Fin n) = flattenSigma ℓ hsum ⟨a₁, t₁⟩ := by
        apply Fin.ext; simp [hflat_val]
      have hr := hrun a₁ t₁.1 t₁.2
      rw [hfeq] at hr
      have hl12 := (count_two_positions (hwd (leader a₁))).1
      have hfl : firstPos w (leader a₁) + (ℓ a₁ - 1) < secondPos w (leader a₁) + 1 - ℓ a₁ ∨
          ε a₁ ≠ .neg := by
        by_cases hneg : ε a₁ = .neg
        · left
          have hrl := hrun a₁ (ℓ a₁ - 1) (by have := hℓ_pos a₁; omega)
          simp only [hneg, ↓reduceIte] at hrl
          have hc := (count_two_positions (hwd ⟨cs[a₁.1] + (ℓ a₁ - 1), by
            have := (flattenSigma ℓ hsum ⟨a₁, ⟨ℓ a₁ - 1, by have := hℓ_pos a₁; omega⟩⟩).2
            rwa [hflat_val] at this⟩)).1
          dsimp only [leader] at hrl ⊢; have := hℓ_pos a₁; omega
        · exact Or.inr hneg
      have hfl2 : ε a₁ ≠ .neg → firstPos w (leader a₁) + ℓ a₁ ≤ secondPos w (leader a₁) := by
        intro hneg
        by_contra hgt
        let idx : ℕ := secondPos w (leader a₁) - firstPos w (leader a₁)
        have hidx : idx < ℓ a₁ := by dsimp [idx]; omega
        have hri := (hrun a₁ idx hidx).1
        have hidx_pos : 0 < idx := by dsimp [idx]; omega
        have hg1 : w[secondPos w (leader a₁)]'
            (count_two_positions (hwd (leader a₁))).2.2.1 = leader a₁ :=
          (count_two_positions (hwd (leader a₁))).2.2.2.2.1
        let uidx : Fin n := ⟨cs[a₁.1] + idx, by
          have := (flattenSigma ℓ hsum ⟨a₁, ⟨idx, hidx⟩⟩).2
          rwa [hflat_val] at this⟩
        have hfp : firstPos w uidx = secondPos w (leader a₁) := by
          have hri' : firstPos w uidx = firstPos w (leader a₁) + idx := hri
          have hid' : idx = secondPos w (leader a₁) - firstPos w (leader a₁) := rfl
          omega
        have hg2 : w[firstPos w uidx]'((count_two_positions (hwd uidx)).2.1) = uidx :=
          (count_two_positions (hwd uidx)).2.2.2.1
        have hg12 : w[secondPos w (leader a₁)]'((count_two_positions (hwd (leader a₁))).2.2.1) =
            w[firstPos w uidx]'((count_two_positions (hwd uidx)).2.1) := by
          congr 1; exact hfp.symm
        replace hg2 := hg12.trans hg2
        have := congrArg Fin.val (hg1.symm.trans hg2)
        dsimp only [uidx, leader] at this; omega
      rcases ((count_two_positions (hwd (flattenSigma ℓ hsum ⟨a₁, t₁⟩))).2.2.2.2.2.1 p hpw).mp
          hwp with hp_eq | hp_eq
      · cases b
        · exfalso
          simp only [startOf, Bool.false_eq_true, ↓reduceIte] at h1 h2
          have hrf : firstPos w (flattenSigma ℓ hsum ⟨a₁, t₁⟩) =
              firstPos w (leader a₁) + t₁.1 := hr.1
          by_cases hneg : ε a₁ = .neg
          · simp only [hneg, ↓reduceIte] at h1
            rcases hfl with hfl | hn; · have := t₁.2; omega
            · exact hn hneg
          · simp only [hneg, ↓reduceIte] at h1
            have := hfl2 hneg; have := t₁.2; omega
        · exact hp_eq
      · cases b
        · exact hp_eq
        · exfalso
          have hrs : if ε a₁ = .neg then
                secondPos w (flattenSigma ℓ hsum ⟨a₁, t₁⟩) + t₁.1 = secondPos w (leader a₁)
              else secondPos w (flattenSigma ℓ hsum ⟨a₁, t₁⟩) =
                secondPos w (leader a₁) + t₁.1 := hr.2
          simp only [startOf, ↓reduceIte] at h1 h2
          by_cases hneg : ε a₁ = .neg
          · simp only [hneg, ↓reduceIte] at hrs
            rcases hfl with hfl | hn; · have := t₁.2; omega
            · exact hn hneg
          · simp only [hneg, ↓reduceIte] at hrs
            have := hfl2 hneg; have := t₁.2; omega
    have hp_b1 := hpos_in b₁ (le_max_left _ _) (by omega) ht₁
    have hp_b2 := hpos_in b₂ (le_max_right _ _) (by omega) ht₁
    have hlt12 := (count_two_positions (hwd (flattenSigma ℓ hsum ⟨a₁, t₁⟩))).1
    clear * - hne hp_b1 hp_b2 hlt12
    cases b₁ <;> cases b₂ <;>
      simp only [Bool.false_eq_true, ↓reduceIte] at hp_b1 hp_b2 <;>
      first | exact hne rfl | omega
  have horder : ∀ a₁ b₁ a₂ b₂,
      leaderPos a₁ b₁ < leaderPos a₂ b₂ → startOf a₁ b₁ + ℓ a₁ ≤ startOf a₂ b₂ := by
    intro a₁ b₁ a₂ b₂ hlt
    have hne : (a₁, b₁) ≠ (a₂, b₂) := fun h => by cases h; exact lt_irrefl _ hlt
    have hin : ∀ a b, startOf a b ≤ leaderPos a b ∧ leaderPos a b < startOf a b + ℓ a := by
      intro a b
      have := hℓ_pos a
      cases b <;> simp only [startOf, leaderPos, Bool.false_eq_true, ↓reduceIte]
      · split_ifs with hneg
        · have hrl := (hrun a (ℓ a - 1) (by omega)).2
          simp only [hneg, ↓reduceIte] at hrl; omega
        · omega
      · omega
    rcases hdisj a₁ b₁ a₂ b₂ hne with h | h
    · exact h
    · have := hin a₁ b₁; have := hin a₂ b₂; omega
  -- Sort the `2 * k` pairs `(a, b)` by `leaderPos a b`: they align with `finRange S.length`!
  have hSlen : S.length = 2 * k := hS_dow.length_eq
  let bOf : Fin S.length → Bool := fun i => decide ((i : ℕ) = firstPos S S[i])
  have hpair_nodup : ((List.finRange S.length).map (fun i : Fin S.length => (S[i],
    bOf i))).Nodup := nodup_withFirstOcc hS_dow
  -- `S` is obtained by mapping leader positions in strictly increasing order of `leaderPos`.
  have hlp_mono : ∀ (i j : Fin S.length), i < j →
      leaderPos S[i] (bOf i) < leaderPos S[j] (bOf j) := by
    obtain ⟨idxs, hpw, hlen, hspec⟩ := filterMap_indices toLeader w
    have hlenS : idxs.length = S.length := hS_def ▸ hlen
    have hlp_eq : ∀ r : Fin S.length,
        leaderPos S[r] (bOf r) = idxs[r.1]'(by rw [hlenS]; exact r.2) := by
      intro r
      set a := S[r] with ha_def
      obtain ⟨h12S, h1S, h2S, hg1S, hg2S, hiffS, _⟩ := count_two_positions (hS_dow a)
      obtain ⟨h1l, h1t, _⟩ := hspec (firstPos S a) (by omega)
      obtain ⟨h2l, h2t, _⟩ := hspec (secondPos S a) (by omega)
      have h1t' : toLeader w[idxs[firstPos S a]'(by omega)] = some a := by
        simpa only [hS_def, hg1S] using h1t
      have h2t' : toLeader w[idxs[secondPos S a]'(by omega)] = some a := by
        simpa only [hS_def, hg2S] using h2t
      have hw1 : w[idxs[firstPos S a]'(by omega)] = leader a := htl_eq _ _ h1t'
      have hw2 : w[idxs[secondPos S a]'(by omega)] = leader a := htl_eq _ _ h2t'
      have hlt_idx : idxs[firstPos S a]'(by omega) < idxs[secondPos S a]'(by omega) :=
        List.pairwise_iff_getElem.mp hpw _ _ (by omega) (by omega) h12S
      have hpair := eq_first_and_second_pos (hwd (leader a)) hlt_idx h1l h2l hw1 hw2
      by_cases hbr : (r : ℕ) = firstPos S a
      · have hb1 : bOf r = true := decide_eq_true (by rw [← ha_def]; exact hbr)
        simp only [hb1, leaderPos, ↓reduceIte, hpair.1]
        congr 1; exact hbr.symm
      · have hr2 : (r : ℕ) = secondPos S a :=
          ((hiffS r.1 r.2).mp ha_def.symm).resolve_left hbr
        have hb0 : bOf r = false := decide_eq_false (by rw [← ha_def]; exact hbr)
        simp only [hb0, leaderPos, Bool.false_eq_true, ↓reduceIte, hpair.2]
        congr 1; exact hr2.symm
    intro i j hij
    rw [hlp_eq i, hlp_eq j]
    exact List.pairwise_iff_getElem.mp hpw i.1 j.1 (by omega) (by omega) hij
  -- Sum of block lengths equals `2 * n = w.length`, so adjacent blocks abut with zero gap!
  have htot_len : (inflateFin S ε ℓ hsum).length = w.length := by
    clear * - hwd hsum hS_dow
    rw [hwd.length_eq, inflateFin, List.length_map, inflate, List.length_flatMap]
    have : ((List.finRange S.length).map (fun i => (emitBlock S ε ℓ i).length)).sum =
        ∑ i : Fin S.length, ℓ S[i] := by
      rw [Fin.sum_univ_def]; congr 1; apply List.map_congr_left
      intro i _; exact emitBlock_length S ε ℓ i
    rw [this]
    have h2 : ∑ i : Fin S.length, ℓ S[i] = ∑ a : Fin cs.length, 2 * ℓ a := by
      have hpart : ∀ a : Fin cs.length,
          (Finset.univ.filter (fun i : Fin S.length => S[i] = a)).card = 2 := by
        intro a
        obtain ⟨h12, h₁, h₂, _, _, hiff, _⟩ := count_two_positions (hS_dow a)
        have : Finset.univ.filter (fun i : Fin S.length => S[i] = a) =
            {⟨firstPos S a, h₁⟩, ⟨secondPos S a, h₂⟩} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton]
          exact (hiff i.1 i.2).trans (by simp [Fin.ext_iff])
        rw [this, Finset.card_pair (by simp [Fin.ext_iff]; omega)]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun i : Fin S.length => S[i])
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun a _ => ?_
      have : ∑ i ∈ Finset.univ.filter (fun i : Fin S.length => S[i] = a), ℓ S[i] =
          ∑ _ ∈ Finset.univ.filter (fun i : Fin S.length => S[i] = a), ℓ a :=
        Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
      rw [this, Finset.sum_const, hpart a, smul_eq_mul]
    rw [h2, ← Finset.mul_sum, hsum]
  have hst_ge : ∀ m : ℕ, m ≤ S.length →
      (∀ hm : m < S.length, posOffset S ℓ m ≤ startOf S[m] (bOf ⟨m, hm⟩)) ∧
      (m = S.length → posOffset S ℓ m ≤ w.length) := by
    intro m hm
    induction m with
    | zero => exact ⟨fun _ => Nat.zero_le _, fun h => by simp [posOffset]⟩
    | succ m ih =>
      have hm' : m < S.length := by omega
      have hprev := (ih (le_of_lt hm')).1 hm'
      rw [posOffset_succ S ℓ hm']
      refine ⟨fun hms => ?_, fun _ => ?_⟩
      · have hord := horder S[m] (bOf ⟨m, hm'⟩) S[m + 1] (bOf ⟨m + 1, hms⟩)
          (hlp_mono ⟨m, hm'⟩ ⟨m + 1, hms⟩ (Nat.lt_succ_self m))
        omega
      · have hsl := (hslice S[m] (bOf ⟨m, hm'⟩)).1
        omega
  have hpo_full : posOffset S ℓ S.length = w.length := by
    clear * - htot_len
    rw [← htot_len, inflateFin, List.length_map, inflate, List.length_flatMap, posOffset,
      List.take_of_length_le (by simp only [List.length_finRange, le_rfl])]
    congr 1; apply List.map_congr_left; intro i _; exact (emitBlock_length S ε ℓ i).symm
  have hst_eq : ∀ i : Fin S.length, startOf S[i] (bOf i) = posOffset S ℓ i.1 := by
    intro i
    apply le_antisymm _ ((hst_ge i.1 (le_of_lt i.2)).1 i.2)
    by_contra hgt
    -- Strict gap at `i` propagates to `posOffset S ℓ S.length < w.length`, contradiction!
    have hprop : ∀ d : ℕ, (hd : i.1 + d < S.length) →
        posOffset S ℓ (i.1 + d) < startOf S[i.1 + d] (bOf ⟨i.1 + d, hd⟩) := by
      intro d
      induction d with
      | zero => intro _; simpa using hgt
      | succ d ihd =>
        intro hd
        have hd' : i.1 + d < S.length := by omega
        have h1 := ihd hd'
        have h2 := horder S[i.1 + d] (bOf ⟨i.1 + d, hd'⟩)
          S[i.1 + (d + 1)] (bOf ⟨i.1 + (d + 1), hd⟩)
          (hlp_mono ⟨i.1 + d, hd'⟩ ⟨i.1 + (d + 1), hd⟩ (by simp [Fin.lt_def]))
        have hps : posOffset S ℓ (i.1 + (d + 1)) = posOffset S ℓ (i.1 + d) + ℓ S[i.1 + d] := by
          rw [show i.1 + (d + 1) = i.1 + d + 1 by omega, posOffset_succ S ℓ hd']
        omega
    let last : ℕ := S.length - 1
    have hlast_lt : last < S.length := by have := i.2; omega
    have h1 : posOffset S ℓ last < startOf S[last] (bOf ⟨last, hlast_lt⟩) := by
      have hd := hprop (last - i.1) (by omega)
      have heq : i.1 + (last - i.1) = last := by omega
      simpa [heq] using hd
    have h2 := (hslice S[last] (bOf ⟨last, hlast_lt⟩)).1
    have h3 := posOffset_succ S ℓ hlast_lt
    rw [show last + 1 = S.length by omega, hpo_full] at h3
    omega
  -- Conclude `inflateFin S ε ℓ hsum = w` by concatenating the `S.length` contiguous blocks!
  have hprefix : ∀ m : ℕ, m ≤ S.length →
      (((List.finRange S.length).take m).flatMap (emitBlock S ε ℓ)).map
        (flattenSigma ℓ hsum) = w.take (posOffset S ℓ m) := by
    intro m hm
    induction m with
    | zero => simp [posOffset]
    | succ m ih =>
      have hm' : m < S.length := by omega
      have htk : (List.finRange S.length).take (m + 1) =
          (List.finRange S.length).take m ++ [⟨m, hm'⟩] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hm'])]; simp
      rw [htk, List.flatMap_append, List.map_append, ih (le_of_lt hm'),
        posOffset_succ S ℓ hm', List.take_add]
      congr 1
      simp only [List.flatMap_singleton]
      have hst_m : startOf S[m] (bOf ⟨m, hm'⟩) = posOffset S ℓ m := hst_eq ⟨m, hm'⟩
      rw [← hst_m, (hslice S[m] (bOf ⟨m, hm'⟩)).2]
      dsimp only [emitBlock, blockList, bOf]
      have hgm : S[(⟨m, hm'⟩ : Fin S.length)] = S[m] := rfl
      rw [hgm]
      by_cases hf : m = firstPos S S[m]
      · rw [if_pos hf, if_pos (decide_eq_true hf), List.map_map]; rfl
      · have hbf : decide (m = firstPos S S[m]) = false := decide_eq_false hf
        rw [if_neg hf, hbf, if_neg Bool.false_ne_true]
        by_cases hn : ε S[m] = .neg
        · rw [if_pos hn, if_pos hn, List.map_reverse, List.map_map]; rfl
        · rw [if_neg hn, if_neg hn, List.map_map]; rfl
  have hfull := hprefix S.length le_rfl
  rw [List.take_of_length_le (by simp), hpo_full, List.take_length] at hfull
  exact hfull

private lemma blockStarts_partition {n : ℕ} (w : List (Fin n)) (hn0 : n ≠ 0) :
    let cs := blockStarts w
    let k := cs.length
    let nextC : Fin k → ℕ := fun a => if h : a.1 + 1 < k then cs[a.1 + 1] else n
    let ℓ : Fin k → ℕ := fun a => nextC a - cs[a.1]
    1 ≤ k ∧ k ≤ n ∧ (∀ a : Fin k, cs[a.1] < n) ∧
      (∀ {i j : ℕ} (hi : i < k) (hj : j < k), i < j → cs[i] < cs[j]) ∧
      (∀ a : Fin k, cs[a.1] < nextC a) ∧
      (∀ a : Fin k, 1 ≤ ℓ a) ∧
      (∀ a : Fin k, blockOffset ℓ a = cs[a.1]) ∧
      (∑ a : Fin k, ℓ a = n) ∧
      (∀ (a : Fin k) (t : ℕ), t + 1 < ℓ a → wordBonded w (cs[a.1] + t) = true) ∧
      (∀ (j : ℕ) (hj : j + 1 < k), wordBonded w (cs[j + 1] - 1) = false) := by
  let cs := blockStarts w
  have hcs_ne : cs ≠ [] := by simp [cs, blockStarts, hn0]
  let k := cs.length
  have hk_pos : 1 ≤ k := List.length_pos_iff.mpr hcs_ne
  have hcs_strict : List.Pairwise (· < ·) cs := by
    simp only [cs, blockStarts, hn0, ↓reduceIte, List.pairwise_cons]
    refine ⟨fun y hy => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy; omega, ?_⟩
    rw [List.pairwise_map]
    exact List.Pairwise.imp (fun {a b} (h : a < b) => by omega)
      (List.pairwise_lt_range.filter _)
  have hcs_lt : ∀ a : Fin k, cs[a.1] < n := by
    intro a
    have hcs_def : cs = 0 :: ((List.range (n - 1)).filter (fun j => !wordBonded w j)).map
        (· + 1) := by simp [cs, blockStarts, hn0]
    have hm : cs[a.1] ∈ 0 :: ((List.range (n - 1)).filter (fun j => !wordBonded w j)).map
        (· + 1) := hcs_def ▸ List.getElem_mem a.2
    simp only [List.mem_cons, List.mem_map, List.mem_filter, List.mem_range] at hm
    rcases hm with h0 | ⟨j, ⟨hj, _⟩, he⟩ <;> omega
  have hk_le : k ≤ n := by
    have hsub : cs.toFinset ⊆ Finset.range n := by
      intro m hm
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hm)
      exact Finset.mem_range.mpr (hcs_lt ⟨i, hi⟩)
    have hcard := Finset.card_le_card hsub
    rwa [List.toFinset_card_of_nodup hcs_strict.nodup, Finset.card_range] at hcard
  have hcs0 : cs[0]'(by omega) = 0 := by simp [cs, blockStarts, hn0]
  have hcs_mono : ∀ {i j : ℕ} (hi : i < k) (hj : j < k), i < j → cs[i] < cs[j] :=
    fun {i j} hi hj hij => List.pairwise_iff_getElem.mp hcs_strict i j hi hj hij
  let nextC : Fin k → ℕ := fun a => if h : a.1 + 1 < k then cs[a.1 + 1] else n
  let ℓ : Fin k → ℕ := fun a => nextC a - cs[a.1]
  have hcs_lt_next : ∀ a : Fin k, cs[a.1] < nextC a := by
    intro a; dsimp only [nextC]
    split_ifs with h
    · exact hcs_mono a.2 h (Nat.lt_succ_self _)
    · exact hcs_lt a
  have hℓ_pos : ∀ a : Fin k, 1 ≤ ℓ a := fun a => by have := hcs_lt_next a; dsimp [ℓ]; omega
  have hbo_eq : ∀ a : Fin k, blockOffset ℓ a = cs[a.1] := by
    intro ⟨m, hm⟩
    induction m with
    | zero =>
      have : Finset.univ.filter (· < (⟨0, hm⟩ : Fin k)) = ∅ := by
        ext b; simp [Fin.lt_def]
      simp [blockOffset, this, hcs0]
    | succ m ih =>
      rw [blockOffset_succ ℓ hm, ih (Nat.lt_of_succ_lt hm)]
      have hlt := hcs_lt_next ⟨m, Nat.lt_of_succ_lt hm⟩
      dsimp only [ℓ, nextC] at hlt ⊢
      rw [dif_pos hm] at hlt ⊢; omega
  have hsum : ∑ a : Fin k, ℓ a = n := by
    let last : Fin k := ⟨k - 1, by omega⟩
    have huniv : insert last (Finset.univ.filter (· < last)) = Finset.univ := by
      ext b; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
        true_and, last, Fin.lt_def, Fin.ext_iff]
      exact ⟨fun _ => trivial, fun _ => by have := b.2; omega⟩
    rw [← huniv, Finset.sum_insert (by simp)]
    change ℓ last + blockOffset ℓ last = n
    rw [hbo_eq last]
    have hlt := hcs_lt_next last
    have hnlast : ¬ (last.1 + 1 < k) := by dsimp [last]; omega
    dsimp only [ℓ, nextC] at hlt ⊢
    rw [dif_neg hnlast] at hlt ⊢; omega
  -- Bonding holds inside each block `[cs[a], nextC a)` and fails at `nextC a - 1`.
  have hbond_iff : ∀ j : ℕ, j < n - 1 →
      (wordBonded w j = false ↔ j + 1 ∈ cs) := by
    intro j hj
    simp only [cs, blockStarts, hn0, ↓reduceIte, List.mem_cons, show j + 1 ≠ 0 by omega,
      false_or, List.mem_map, List.mem_filter, List.mem_range]
    constructor
    · intro hf; exact ⟨j, ⟨hj, by simp [hf]⟩, rfl⟩
    · rintro ⟨j', ⟨_, hnb⟩, he⟩
      have : j' = j := by omega
      subst this; simpa using hnb
  have hbond_in : ∀ (a : Fin k) (t : ℕ), t + 1 < ℓ a →
      wordBonded w (cs[a.1] + t) = true := by
    intro a t ht
    have hlt : cs[a.1] + t < n - 1 := by
      have := hcs_lt_next a; have : nextC a ≤ n := by
        dsimp [nextC]; split_ifs with h <;> [exact le_of_lt (hcs_lt ⟨_, h⟩); exact le_rfl]
      dsimp [ℓ] at ht; omega
    by_contra hnf
    have hf : wordBonded w (cs[a.1] + t) = false := Bool.eq_false_iff.mpr hnf
    have hmem := (hbond_iff _ hlt).mp hf
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
    rcases lt_trichotomy i a.1 with h | h | h
    · have := hcs_mono hi a.2 h; omega
    · subst h; omega
    · have hle : cs[a.1 + 1]'(by omega) ≤ cs[i] :=
        if he : a.1 + 1 = i then by subst he; exact le_rfl
        else le_of_lt (hcs_mono (by omega) hi (by omega))
      have hnx : nextC a = cs[a.1 + 1]'(by omega) := dif_pos (by omega)
      dsimp [ℓ] at ht; omega
  have hbond_cut : ∀ (j : ℕ) (hj : j + 1 < k),
      wordBonded w (cs[j + 1] - 1) = false := by
    intro j hj
    have hpos : 0 < cs[j + 1] := by
      have := hcs_mono (by omega : 0 < k) hj (by omega); omega
    have hlt : cs[j + 1] - 1 < n - 1 := by have h1 : cs[j + 1] < n := hcs_lt ⟨j + 1, hj⟩; omega
    apply (hbond_iff _ hlt).mpr
    rw [show cs[j + 1] - 1 + 1 = cs[j + 1] by omega]
    exact List.getElem_mem hj
  exact ⟨hk_pos, hk_le, hcs_lt, hcs_mono, hcs_lt_next, hℓ_pos, hbo_eq, hsum, hbond_in, hbond_cut⟩

lemma factorToWord_surjective (n : ℕ) : Function.Surjective (factorToWord (n := n)) := by
  rintro ⟨w, hw⟩
  by_cases hn0 : n = 0
  · subst hn0
    have hw0 : w = [] := List.eq_nil_of_length_eq_zero hw.1.length_eq
    subst hw0
    let t₀ : Template 0 :=
      { S := []
        ε := Fin.elim0
        leximin := ⟨fun a => Fin.elim0 a, fun _ => le_rfl⟩
        bondFree := fun _ ⟨hj, _⟩ => by omega }
    refine ⟨⟨⟨0, by omega⟩, t₀, ⟨Fin.elim0, fun a => Fin.elim0 a, rfl⟩⟩, ?_⟩
    apply Subtype.ext; rfl
  · have hn : 1 ≤ n := by omega
    obtain ⟨hwd, hword⟩ := isLeximin_iff_idxOf.mp hw
    let cs := blockStarts w; let k := cs.length
    let nextC : Fin k → ℕ := fun a => if h : a.1 + 1 < k then cs[a.1 + 1] else n
    let ℓ : Fin k → ℕ := fun a => nextC a - cs[a.1]
    obtain ⟨hk_pos, hk_le, hcs_lt, hcs_mono, hcs_lt_next, hℓ_pos, hbo_eq, hsum, hbond_in,
      hbond_cut⟩ : 1 ≤ k ∧ k ≤ n ∧ (∀ a : Fin k, cs[a.1] < n) ∧ (∀ {i j} (hi : i < k) (hj : j < k),
      i < j → cs[i] < cs[j]) ∧ (∀ a, cs[a.1] < nextC a) ∧ (∀ a, 1 ≤ ℓ a) ∧ (∀ a, blockOffset ℓ a =
      cs[a.1]) ∧ ∑ a, ℓ a = n ∧ (∀ (a : Fin k) t, t + 1 < ℓ a → wordBonded w (cs[a.1] + t) = true) ∧
      (∀ j (hj : j + 1 < k), wordBonded w (cs[j + 1] - 1) = false) := blockStarts_partition w hn0
    let ε : Fin k → BlockSign := fun a =>
      if h2 : 2 ≤ ℓ a then
        let u₀ : Fin n := ⟨cs[a.1], hcs_lt a⟩
        let u₁ : Fin n := ⟨cs[a.1] + 1, by
          have : nextC a ≤ n := by
            dsimp [nextC]; split_ifs with h <;> [exact le_of_lt (hcs_lt ⟨_, h⟩); exact le_rfl]
          dsimp [ℓ] at h2; omega⟩
        if secondPos w u₁ = secondPos w u₀ + 1 then .pos else .neg
      else .zero
    have hℓ_valid : ValidLengths ε ℓ := by
      intro a
      by_cases h2 : 2 ≤ ℓ a
      · have hne : ε a ≠ .zero := by
          have hcs1 : cs[a.1] + 1 < n := by
            have hnc : nextC a ≤ n := by
              dsimp [nextC]; split_ifs with h <;> [exact le_of_lt (hcs_lt ⟨_, h⟩); exact le_rfl]
            dsimp [ℓ] at h2; omega
          dsimp only [ε]; rw [dif_pos h2]
          by_cases hs : secondPos w ⟨cs[a.1] + 1, hcs1⟩ = secondPos w ⟨cs[a.1], hcs_lt a⟩ + 1
          · rw [if_pos hs]; decide
          · rw [if_neg hs]; decide
        rw [if_neg hne]; exact h2
      · have heq : ε a = .zero := dif_neg h2
        rw [if_pos heq]; have := hℓ_pos a; omega
    have hrun : ∀ (a : Fin k) (t : ℕ) (ht : t < ℓ a),
        let ut : Fin n := ⟨cs[a.1] + t, by
          have : nextC a ≤ n := by
            dsimp [nextC]; split_ifs with h <;> [exact le_of_lt (hcs_lt ⟨_, h⟩); exact le_rfl]
          dsimp [ℓ] at ht; omega⟩
        let u0 : Fin n := ⟨cs[a.1], hcs_lt a⟩
        firstPos w ut = firstPos w u0 + t ∧
          (if ε a = .neg then secondPos w ut + t = secondPos w u0
           else secondPos w ut = secondPos w u0 + t) := by
      intro a t
      induction t using Nat.strong_induction_on with
      | h t ih_all =>
      cases t with
      | zero => intro _; simp
      | succ t =>
        intro ht
        have hprev := ih_all t (Nat.lt_succ_self t) (Nat.lt_of_succ_lt ht)
        have hwb := hbond_in a t ht
        have hlt_n : cs[a.1] + t + 1 < n := by
          have : nextC a ≤ n := by
            dsimp [nextC]; split_ifs with h <;> [exact le_of_lt (hcs_lt ⟨_, h⟩); exact le_rfl]
          dsimp [ℓ] at ht; omega
        simp only [wordBonded, dif_pos hlt_n, decide_eq_true_eq] at hwb
        have h2 : 2 ≤ ℓ a := by omega
        dsimp only at hprev ⊢
        have hfp_step : firstPos w ⟨cs[a.1] + (t + 1), hlt_n⟩ =
            firstPos w ⟨cs[a.1], hcs_lt a⟩ + (t + 1) := by
          have h1 := hwb.1; simp only [← Nat.add_assoc] at h1 ⊢
          rw [h1, hprev.1, Nat.add_assoc]
        refine ⟨hfp_step, ?_⟩
        cases t with
        | zero =>
          have heq : ε a = if secondPos w ⟨cs[a.1] + 1, hlt_n⟩ =
              secondPos w ⟨cs[a.1], hcs_lt a⟩ + 1 then .pos else .neg := dif_pos h2
          rw [heq]
          rcases hwb.2 with hs | hs
          · simp [hs]
          · have hne : secondPos w ⟨cs[a.1] + 1, hlt_n⟩ ≠
                secondPos w ⟨cs[a.1], hcs_lt a⟩ + 1 := by
              simp only [Nat.add_zero] at hs; omega
            simp only [Nat.add_zero] at hs
            simp [hs]
        | succ t' =>
          -- Second-position step cannot reverse back onto `cs[a] + t'`.
          have hprev2 := ih_all t' (by omega) (by omega)
          have hsp_inj : secondPos w ⟨cs[a.1] + (t' + 1) + 1, hlt_n⟩ ≠
              secondPos w ⟨cs[a.1] + t', by omega⟩ := by
            intro he
            have hg1 := (count_two_positions (hwd ⟨cs[a.1] + (t' + 1) + 1, hlt_n⟩)).2.2.2.2.1
            have hg2 := (count_two_positions (hwd ⟨cs[a.1] + t', by omega⟩)).2.2.2.2.1
            have hlt1 := (count_two_positions (hwd ⟨cs[a.1] + (t' + 1) + 1, hlt_n⟩)).2.2.1
            have hlt2 := (count_two_positions (hwd ⟨cs[a.1] + t', by omega⟩)).2.2.1
            have hget : w[secondPos w ⟨cs[a.1] + (t' + 1) + 1, hlt_n⟩]'hlt1 =
                w[secondPos w ⟨cs[a.1] + t', by omega⟩]'hlt2 := by simp [he]
            have : (⟨cs[a.1] + (t' + 1) + 1, hlt_n⟩ : Fin n) = ⟨cs[a.1] + t', by omega⟩ :=
              hg1.symm.trans (hget.trans hg2)
            simp only [Fin.ext_iff] at this; omega
          dsimp only at hprev2
          have hfin_eq : (⟨cs[a.1] + (t' + 1), Nat.lt_of_succ_lt hlt_n⟩ : Fin n) =
              ⟨cs[a.1] + (t' + 1), by
                have : nextC a ≤ n := by
                  dsimp [nextC]; split_ifs with h <;> [exact le_of_lt (hcs_lt ⟨_, h⟩); exact le_rfl]
                have := Nat.lt_of_succ_lt ht; dsimp [ℓ] at this; omega⟩ := rfl
          have hsp_eq : if ε a = .neg then
                secondPos w ⟨cs[a.1] + (t' + 1), Nat.lt_of_succ_lt hlt_n⟩ + (t' + 1) =
                  secondPos w ⟨cs[a.1], hcs_lt a⟩
              else secondPos w ⟨cs[a.1] + (t' + 1), Nat.lt_of_succ_lt hlt_n⟩ =
                secondPos w ⟨cs[a.1], hcs_lt a⟩ + (t' + 1) := hprev.2
          have hsp_eq2 : if ε a = .neg then
                secondPos w ⟨cs[a.1] + t', by omega⟩ + t' = secondPos w ⟨cs[a.1], hcs_lt a⟩
              else secondPos w ⟨cs[a.1] + t', by omega⟩ =
                secondPos w ⟨cs[a.1], hcs_lt a⟩ + t' := hprev2.2
          have hfin' : (⟨cs[a.1] + (t' + 1 + 1), hlt_n⟩ : Fin n) =
              ⟨cs[a.1] + (t' + 1) + 1, hlt_n⟩ := Fin.ext (Nat.add_assoc _ _ _).symm
          by_cases hneg : ε a = .neg
          · simp only [hneg, ↓reduceIte] at hsp_eq hsp_eq2 ⊢
            rcases hwb.2 with hs | hs
            · exfalso; apply hsp_inj
              have hs' : secondPos w ⟨cs[a.1] + (t' + 1) + 1, hlt_n⟩ =
                  secondPos w ⟨cs[a.1] + (t' + 1), Nat.lt_of_succ_lt hlt_n⟩ + 1 := hs
              omega
            · have hs' : secondPos w ⟨cs[a.1] + (t' + 1) + 1, hlt_n⟩ + 1 =
                  secondPos w ⟨cs[a.1] + (t' + 1), Nat.lt_of_succ_lt hlt_n⟩ := hs.symm
              rw [hfin']; omega
          · simp only [hneg, ↓reduceIte] at hsp_eq hsp_eq2 ⊢
            rcases hwb.2 with hs | hs
            · have hs' : secondPos w ⟨cs[a.1] + (t' + 1) + 1, hlt_n⟩ =
                  secondPos w ⟨cs[a.1] + (t' + 1), Nat.lt_of_succ_lt hlt_n⟩ + 1 := hs
              rw [hfin']; omega
            · exfalso; apply hsp_inj
              have hs' : secondPos w ⟨cs[a.1] + (t' + 1) + 1, hlt_n⟩ + 1 =
                  secondPos w ⟨cs[a.1] + (t' + 1), Nat.lt_of_succ_lt hlt_n⟩ := hs.symm
              omega
    -- Extract the skeleton `S` by keeping block leaders `⟨cs[a], _⟩`.
    let leader : Fin k → Fin n := fun a => ⟨cs[a.1], hcs_lt a⟩
    have hlead_inj : Function.Injective leader := by
      intro a b hab
      have h : cs[a.1] = cs[b.1] := congrArg Fin.val hab
      rcases lt_trichotomy a.1 b.1 with hlt | heq | hlt
      · exact absurd h (ne_of_lt (hcs_mono a.2 b.2 hlt))
      · exact Fin.ext heq
      · exact absurd h (ne_of_gt (hcs_mono b.2 a.2 hlt))
    let toLeader : Fin n → Option (Fin k) := fun u =>
      (List.finRange k).find? (fun a => decide (leader a = u))
    have htoLeader_eq : ∀ a : Fin k, toLeader (leader a) = some a := by
      intro a
      cases hb : (List.finRange k).find? (fun b => decide (leader b = leader a)) with
      | none =>
        exfalso
        exact absurd (decide_eq_true (rfl : leader a = leader a))
          (by simpa using List.find?_eq_none.mp hb a (List.mem_finRange a))
      | some b =>
        have hba : leader b = leader a :=
          of_decide_eq_true (List.find?_some (p := fun x => decide (leader x = leader a)) hb)
        change (List.finRange k).find? _ = some a
        rw [hb, hlead_inj hba]
    have htoLeader_none : ∀ u : Fin n, (∀ a : Fin k, leader a ≠ u) → toLeader u = none := by
      intro u hu
      exact List.find?_eq_none.mpr fun a _ => by simp [hu a]
    let S : List (Fin k) := w.filterMap toLeader
    have hS_dow : IsDOW k S := by
      intro a
      have hcnt_gen : ∀ l : List (Fin n), (l.filterMap toLeader).count a = l.count (leader a) := by
        intro l; induction l with
        | nil => rfl
        | cons u us ih =>
          rw [List.filterMap_cons]
          by_cases hex : ∃ b : Fin k, leader b = u
          · obtain ⟨b, hbu⟩ := hex
            rw [← hbu, htoLeader_eq b, List.count_cons, List.count_cons, ih]
            by_cases hab : b = a
            · subst hab; simp
            · have hne : leader b ≠ leader a := fun h => hab (hlead_inj h)
              simp [beq_iff_eq, hab, hne]
          · push Not at hex
            rw [htoLeader_none u hex, List.count_cons, ih]
            have hne : u ≠ leader a := fun h => hex a h.symm
            simp [beq_iff_eq, hne]
      rw [hcnt_gen w]; exact hwd (leader a)
    -- Every element `u : Fin n` maps uniquely to `⟨a, t⟩` via `flattenSigma ℓ hsum`.
    have hbij := flattenSigma_bijective hsum
    have hflat_val : ∀ x : Σ a : Fin k, Fin (ℓ a),
        (flattenSigma ℓ hsum x).1 = cs[x.1.1] + x.2.1 := fun x => by
      simp [flattenSigma, hbo_eq x.1]
    have hwinf : inflateFin S ε ℓ hsum = w :=
      factorToWord_inflate_eq cs toLeader S ε ℓ hsum hwd hS_dow rfl hℓ_pos hcs_lt
        (fun u a h => by
          have hf : (List.finRange k).find? (fun b : Fin k => decide (leader b = u)) = some a := h
          exact (of_decide_eq_true (List.find?_some (p := fun b => decide (leader b = u)) hf)).symm)
        hflat_val hrun
    have hS_lex : IsLeximin S := by
      rw [isLeximin_iff_idxOf]
      refine ⟨hS_dow, fun a b hab => ?_⟩
      have hl : leader a < leader b := by
        simp only [leader, Fin.lt_def]; exact hcs_mono a.2 b.2 hab
      have hfw : firstPos w (leader a) < firstPos w (leader b) := hword _ _ hl
      have hfa : leader a = flattenSigma ℓ hsum ⟨a, ⟨0, hℓ_pos a⟩⟩ := by
        apply Fin.ext; simp [leader, hflat_val]
      have hfb : leader b = flattenSigma ℓ hsum ⟨b, ⟨0, hℓ_pos b⟩⟩ := by
        apply Fin.ext; simp [leader, hflat_val]
      rw [← hwinf, hfa, hfb, inflateFin, firstPos_map_injective hbij.1,
        firstPos_map_injective hbij.1, (inflate_positions hS_dow ε ℓ _).1,
        (inflate_positions hS_dow ε ℓ _).1] at hfw
      simp only [Nat.add_zero] at hfw
      change firstPos S a < firstPos S b
      by_contra hge
      have hle := posOffset_mono S ℓ (Nat.le_of_not_lt hge)
      omega
    have hℓ_step : ∀ j (hj : j + 1 < k),
        cs[j]'(Nat.lt_of_succ_lt hj) + ℓ ⟨j, Nat.lt_of_succ_lt hj⟩ = cs[j + 1] := by
      intro j hj; dsimp only [ℓ, nextC]; rw [dif_pos hj]
      have := hcs_mono (Nat.lt_of_succ_lt hj) hj (Nat.lt_succ_self j); omega
    have hS_bf : IsBondFree S ε :=
      factorToWord_isBondFree hS_dow hℓ_valid hwinf rfl hcs_lt hcs_mono hflat_val
        hℓ_step hbond_cut
    exact ⟨⟨⟨k, Nat.lt_succ_of_le hk_le⟩, ⟨S, ε, hS_lex, hS_bf⟩, ⟨ℓ, hℓ_valid, hsum⟩⟩,
      Subtype.ext hwinf⟩

/-- Unique bond-free ternary-signed block factorization bijection for all size-`n` leximin DOWs. -/
noncomputable def leximin_factorization_equiv (n : ℕ) :
    FactoredLeximin n ≃ {w : List (Fin n) // IsLeximin w} :=
  Equiv.ofBijective factorToWord ⟨factorToWord_injective n, factorToWord_surjective n⟩

/-! ## Scale invariance of pattern recurrence index under block inflation -/

/-- Pattern recurrence index of a ternary-signed template `(S, ε)`, defined at `baseLen ε`. -/
noncomputable def templatePI {k : ℕ} (S : List (Fin k)) (ε : Fin k → BlockSign) : ℕ :=
  patternRecurrenceIndex (inflate S ε (baseLen ε))

private lemma pi_inflate_step {k : ℕ} {S : List (Fin k)} (hS : IsDOW k S)
    (ε : Fin k → BlockSign) (ℓ : Fin k → ℕ) (a : Fin k) (h2 : 2 ≤ ℓ a)
    (hne : ε a ≠ .zero) :
    patternRecurrenceIndex (inflate S ε (Function.update ℓ a (ℓ a + 1))) =
      patternRecurrenceIndex (inflate S ε ℓ) := by
  set ℓ' := Function.update ℓ a (ℓ a + 1)
  let t₀ : Fin (ℓ a) := ⟨0, by omega⟩
  let t₁ : Fin (ℓ a) := ⟨1, by omega⟩
  let x₀ : Σ c : Fin k, Fin (ℓ c) := ⟨a, t₀⟩
  let x₁ : Σ c : Fin k, Fin (ℓ c) := ⟨a, t₁⟩
  have hxne : x₀ ≠ x₁ := by simp [x₀, x₁, t₀, t₁]
  obtain ⟨h12, h₁, h₂, hg₁, hg₂, _, _⟩ := count_two_positions (hS a)
  -- Embed `Option (Σ c, Fin (ℓ c))` into `Σ c, Fin (ℓ' c)` by mapping `none` to `⟨a, 2⟩` and
  -- shifting `⟨a, t⟩` with `t ≥ 2` to `⟨a, t + 1⟩`.
  let emb : Option (Σ c : Fin k, Fin (ℓ c)) → Σ c : Fin k, Fin (ℓ' c)
    | none => ⟨a, ⟨2, by simp [ℓ']; omega⟩⟩
    | some ⟨c, t⟩ =>
      if h : c = a then
        ⟨a, ⟨if t.1 < 2 then t.1 else t.1 + 1, by
          have ht : t.1 < ℓ a := h ▸ t.2
          simp only [ℓ', Function.update_self]; split_ifs <;> omega⟩⟩
      else ⟨c, ⟨t.1, by simp [ℓ', h, t.2]⟩⟩
  have hemb_inj : Function.Injective emb := by
    intro o₁ o₂ heq
    cases o₁ with
    | none =>
      cases o₂ with
      | none => rfl
      | some y =>
        rcases y with ⟨c, t⟩
        dsimp only [emb] at heq
        by_cases h : c = a
        · subst h; simp only [↓reduceDIte] at heq
          have h2 := (Sigma.mk.inj heq).2; rw [heq_iff_eq] at h2
          have hv : (2 : ℕ) = if t.1 < 2 then t.1 else t.1 + 1 := congrArg Fin.val h2
          split_ifs at hv <;> omega
        · simp only [dif_neg h] at heq; exact absurd (congrArg Sigma.fst heq).symm h
    | some y₁ =>
      cases o₂ with
      | none =>
        rcases y₁ with ⟨c, t⟩
        dsimp only [emb] at heq
        by_cases h : c = a
        · subst h; simp only [↓reduceDIte] at heq
          have h2 := (Sigma.mk.inj heq).2; rw [heq_iff_eq] at h2
          have hv : (if t.1 < 2 then t.1 else t.1 + 1) = 2 := congrArg Fin.val h2
          split_ifs at hv <;> omega
        · simp only [dif_neg h] at heq; exact absurd (congrArg Sigma.fst heq) h
      | some y₂ =>
        rcases y₁ with ⟨c₁, s₁⟩; rcases y₂ with ⟨c₂, s₂⟩
        dsimp only [emb] at heq
        by_cases h1 : c₁ = a <;> by_cases h2 : c₂ = a
        · subst h1 h2; simp only [↓reduceDIte] at heq
          have hv : (if s₁.1 < 2 then s₁.1 else s₁.1 + 1) =
              (if s₂.1 < 2 then s₂.1 else s₂.1 + 1) := by
            have h2 := (Sigma.mk.inj heq).2
            rw [heq_iff_eq] at h2; exact congrArg Fin.val h2
          have hs : s₁ = s₂ := by apply Fin.ext; split_ifs at hv <;> omega
          rw [hs]
        · subst h1; simp only [↓reduceDIte, dif_neg h2] at heq
          exact absurd (congrArg Sigma.fst heq).symm h2
        · subst h2; simp only [dif_neg h1, ↓reduceDIte] at heq
          exact absurd (congrArg Sigma.fst heq) h1
        · simp only [dif_neg h1, dif_neg h2] at heq
          have hc : c₁ = c₂ := congrArg Sigma.fst heq
          subst hc
          have h2' := (Sigma.mk.inj heq).2; rw [heq_iff_eq] at h2'
          have hs : s₁ = s₂ := Fin.ext (by simpa using congrArg Fin.val h2')
          rw [hs]
  have hfwd_a : (List.finRange (ℓ a)).map (Sigma.mk a) =
      [x₀, x₁] ++ ((List.finRange (ℓ a)).drop 2).map (Sigma.mk a) := by
    have hfr : List.finRange (ℓ a) = [t₀, t₁] ++ (List.finRange (ℓ a)).drop 2 := by
      conv_lhs => rw [← List.take_append_drop 2 (List.finRange (ℓ a))]
      congr 1
      apply List.ext_getElem (by simp; omega)
      intro i hi1 hi2
      rcases (show i = 0 ∨ i = 1 by simp at hi2; omega) with rfl | rfl <;> simp [t₀, t₁]
    conv_lhs => rw [hfr]
    simp [x₀, x₁]
  have hfwd_emb : (([some x₀, some x₁, none] ++
      (((List.finRange (ℓ a)).drop 2).map (Sigma.mk a)).map some)).map emb =
      (List.finRange (ℓ' a)).map (Sigma.mk a) := by
    have hl : ℓ' a = ℓ a + 1 := by simp [ℓ']
    apply List.ext_getElem (by simp [hl]; omega)
    intro i hi1 hi2
    have hi : i < ℓ a + 1 := by simpa [hl] using hi2
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i by omega) with rfl | rfl | rfl | hi3
    · simp [emb, x₀, t₀]
    · simp [emb, x₁, t₁]
    · simp [emb]
    · simp only [List.getElem_map, List.getElem_finRange]
      rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_cons, List.length_nil, List.getElem_map, List.getElem_drop,
        List.getElem_finRange, emb, ↓reduceDIte]
      refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
      dsimp only [Fin.val_cast]
      split_ifs <;> omega
  have hother_emb : ∀ (i : Fin S.length), S[i] ≠ a →
      ((emitBlock S ε ℓ i).map some).map emb = emitBlock S ε ℓ' i := by
    intro i hne_i
    have hmap : (((List.finRange (ℓ S[i])).map (Sigma.mk S[i])).map some).map emb =
        (List.finRange (ℓ' S[i])).map (Sigma.mk S[i]) := by
      have hl : ℓ' S[i] = ℓ S[i] := Function.update_of_ne hne_i _ _
      apply List.ext_getElem (by simp only [List.length_map, List.length_finRange, hl])
      intro m hm1 hm2
      simp only [List.getElem_map, List.getElem_finRange, emb, dif_neg hne_i]
      ext <;> simp
    simp only [emitBlock]
    split_ifs
    · exact hmap
    · rw [List.map_reverse, List.map_reverse, hmap]
    · exact hmap
  have hfr_split : List.finRange S.length =
      (List.finRange S.length).take (firstPos S a) ++ [⟨firstPos S a, h₁⟩] ++
      ((List.finRange S.length).drop (firstPos S a + 1)).take
        (secondPos S a - (firstPos S a + 1)) ++ [⟨secondPos S a, h₂⟩] ++
      (List.finRange S.length).drop (secondPos S a + 1) := by
    have hd := slice_decomp (List.finRange S.length) (i₁ := firstPos S a) (i₂ := secondPos S a)
      (len := 1) (by omega) (by simp; omega)
    have ht1 : ((List.finRange S.length).drop (firstPos S a)).take 1 = [⟨firstPos S a, h₁⟩] := by
      rw [List.drop_eq_getElem_cons (by simp [h₁])]; simp
    have ht2 : ((List.finRange S.length).drop (secondPos S a)).take 1 = [⟨secondPos S a, h₂⟩] := by
      rw [List.drop_eq_getElem_cons (by simp [h₂])]; simp
    simpa [ht1, ht2] using hd
  let L₁ := (List.finRange S.length).take (firstPos S a)
  let L₂ := ((List.finRange S.length).drop (firstPos S a + 1)).take
    (secondPos S a - (firstPos S a + 1))
  let L₃ := (List.finRange S.length).drop (secondPos S a + 1)
  have hL_ne : (∀ i ∈ L₁, S[i] ≠ a) ∧ (∀ i ∈ L₂, S[i] ≠ a) ∧ (∀ i ∈ L₃, S[i] ≠ a) := by
    have hiff := (count_two_positions (hS a)).2.2.2.2.2.1
    refine ⟨fun i hi he => ?_, fun i hi he => ?_, fun i hi he => ?_⟩
    · obtain ⟨m, hm, hgi⟩ := List.getElem_of_mem hi
      simp only [L₁, List.length_take, List.length_finRange] at hm
      have hv : i.1 = m := by rw [← hgi]; simp [L₁]
      rcases (hiff i.1 i.2).mp he with h | h <;> omega
    · obtain ⟨m, hm, hgi⟩ := List.getElem_of_mem hi
      simp only [L₂, List.length_take, List.length_drop, List.length_finRange] at hm
      have hv : i.1 = firstPos S a + 1 + m := by rw [← hgi]; simp [L₂]
      rcases (hiff i.1 i.2).mp he with h | h <;> omega
    · obtain ⟨m, hm, hgi⟩ := List.getElem_of_mem hi
      simp only [L₃, List.length_drop, List.length_finRange] at hm
      have hv : i.1 = secondPos S a + 1 + m := by rw [← hgi]; simp [L₃]
      rcases (hiff i.1 i.2).mp he with h | h <;> omega
  have hL_map : ∀ L : List (Fin S.length), (∀ i ∈ L, S[i] ≠ a) →
      ((L.flatMap (emitBlock S ε ℓ)).map some).map emb = L.flatMap (emitBlock S ε ℓ') := by
    intro L hL
    induction L with
    | nil => rfl
    | cons i is ih =>
      simp only [List.flatMap_cons, List.map_append,
        hother_emb i (hL i List.mem_cons_self),
        ih (fun j hj => hL j (List.mem_cons_of_mem i hj))]
  let tail_a : List (Σ c : Fin k, Fin (ℓ c)) := ((List.finRange (ℓ a)).drop 2).map (Sigma.mk a)
  have hem1_eq : ∀ (f : Fin k → ℕ), emitBlock S ε f ⟨firstPos S a, h₁⟩ =
      (List.finRange (f a)).map (Sigma.mk a) := by
    intro f; simp only [emitBlock, Fin.getElem_fin]
    have hc : firstPos S a = firstPos S S[firstPos S a] := by rw [hg₁]
    rw [if_pos hc]
    revert hg₁; generalize S[firstPos S a] = a'; intro h; subst h; rfl
  have hem2_eq : ∀ (f : Fin k → ℕ), emitBlock S ε f ⟨secondPos S a, h₂⟩ =
      if ε a = .neg then ((List.finRange (f a)).map (Sigma.mk a)).reverse
      else (List.finRange (f a)).map (Sigma.mk a) := by
    intro f; simp only [emitBlock, Fin.getElem_fin]
    have hc : ¬ (secondPos S a = firstPos S S[secondPos S a]) := by rw [hg₂]; exact ne_of_gt h12
    rw [if_neg hc]
    revert hg₂; generalize S[secondPos S a] = a'; intro h; subst h; rfl
  by_cases hneg : ε a = .neg
  · let X := L₁.flatMap (emitBlock S ε ℓ)
    let Y := tail_a ++ L₂.flatMap (emitBlock S ε ℓ) ++ tail_a.reverse
    let Z := L₃.flatMap (emitBlock S ε ℓ)
    have hwinf : inflate S ε ℓ = X ++ [x₀, x₁] ++ Y ++ [x₁, x₀] ++ Z := by
      change (List.finRange S.length).flatMap (emitBlock S ε ℓ) = _
      rw [hfr_split]
      simp only [List.flatMap_append, List.flatMap_cons,
        hem1_eq, hem2_eq, hneg, ↓reduceIte, hfwd_a,
        List.reverse_cons, List.nil_append,
        List.cons_append, List.append_assoc, L₁, L₂, L₃, X, Y, Z, tail_a]
    have hw'inf : inflate S ε ℓ' = (cloneMinus X Y Z x₀ x₁).map emb := by
      conv_lhs => rw [inflate, hfr_split]
      have hrev_emb : (tail_a.reverse.map some ++ [none, some x₁, some x₀]).map emb =
          ((List.finRange (ℓ' a)).map (Sigma.mk a)).reverse := by
        rw [← hfwd_emb, ← List.map_reverse]
        simp [List.append_assoc]
      have hL1 := hL_map L₁ hL_ne.1
      have hL2 := hL_map L₂ hL_ne.2.1
      have hL3 := hL_map L₃ hL_ne.2.2
      simp only [cloneMinus, cloneTwin, ↓reduceIte, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, hem1_eq, hem2_eq, hneg]
      rw [← hrev_emb, ← hfwd_emb]
      simp only [X, Y, Z, tail_a, List.map_append, List.map_cons, List.map_nil, List.map_nil,
        List.cons_append, List.nil_append, List.append_assoc, hL1, hL2, hL3, L₁, L₂, L₃]
    rw [hw'inf, pi_map_injective hemb_inj,
      pi_cloneMinus hxne (hwinf ▸ isGenDOW_inflate hS ε ℓ), ← hwinf]
  · let X := L₁.flatMap (emitBlock S ε ℓ)
    let Y := tail_a ++ L₂.flatMap (emitBlock S ε ℓ)
    let Z := tail_a ++ L₃.flatMap (emitBlock S ε ℓ)
    have hwinf : inflate S ε ℓ = X ++ [x₀, x₁] ++ Y ++ [x₀, x₁] ++ Z := by
      conv_lhs => rw [inflate, hfr_split]
      simp only [List.flatMap_append, List.flatMap_cons,
        hem1_eq, hem2_eq, hneg, ↓reduceIte, hfwd_a, List.cons_append, List.nil_append,
        List.append_assoc, L₁, L₂, L₃, X, Y, Z, tail_a]
    have hw'inf : inflate S ε ℓ' = (clonePlus X Y Z x₀ x₁).map emb := by
      conv_lhs => rw [inflate, hfr_split]
      have hL1 := hL_map L₁ hL_ne.1
      have hL2 := hL_map L₂ hL_ne.2.1
      have hL3 := hL_map L₃ hL_ne.2.2
      simp only [clonePlus, cloneTwin, Bool.false_eq_true, ↓reduceIte,
        List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        hem1_eq, hem2_eq, hneg]
      rw [← hfwd_emb]
      simp only [X, Y, Z, tail_a, List.map_append, List.map_cons,
        List.cons_append, List.nil_append, List.append_assoc, hL1, hL2, hL3, L₁, L₂, L₃]
    rw [hw'inf, pi_map_injective hemb_inj,
      pi_clonePlus hxne (hwinf ▸ isGenDOW_inflate hS ε ℓ), ← hwinf]

/-- Scale invariance of `patternRecurrenceIndex`: inflating a ternary-signed DOW `(S, ε)` by any
admissible length vector `ℓ` yields the same pattern recurrence index as `baseLen ε`. -/
theorem patternRecurrenceIndex_inflate {k : ℕ} {S : List (Fin k)} (hS : IsDOW k S)
    (ε : Fin k → BlockSign) {ℓ : Fin k → ℕ} (hℓ : ValidLengths ε ℓ) :
    patternRecurrenceIndex (inflate S ε ℓ) = templatePI S ε := by
  have haux : ∀ (d : ℕ) (ℓ : Fin k → ℕ), ValidLengths ε ℓ →
      ∑ a : Fin k, (ℓ a - baseLen ε a) = d →
      patternRecurrenceIndex (inflate S ε ℓ) = templatePI S ε := by
    intro d
    induction d with
    | zero =>
      intro ℓ hℓ hd
      have heq : ℓ = baseLen ε := by
        funext a
        have h0 : ℓ a - baseLen ε a = 0 :=
          Finset.sum_eq_zero_iff.mp hd a (Finset.mem_univ a)
        have hge : baseLen ε a ≤ ℓ a := by
          have := hℓ a; dsimp [baseLen]; split_ifs at this ⊢ <;> omega
        omega
      rw [heq]; rfl
    | succ d ih =>
      intro ℓ hℓ hd
      have hex : ∃ a : Fin k, 0 < ℓ a - baseLen ε a := by
        by_contra hall
        push Not at hall
        have : ∑ a : Fin k, (ℓ a - baseLen ε a) = 0 :=
          Finset.sum_eq_zero fun a _ => Nat.eq_zero_of_le_zero (hall a)
        omega
      obtain ⟨a, ha⟩ := hex
      have hne : ε a ≠ .zero := by
        intro hz
        have h1 : ℓ a = 1 := by have := hℓ a; simpa [hz] using this
        simp [baseLen, hz, h1] at ha
      have h3 : 3 ≤ ℓ a := by simp [baseLen, hne] at ha; omega
      let ℓ₀ := Function.update ℓ a (ℓ a - 1)
      have hℓ₀ : ValidLengths ε ℓ₀ := by
        intro c
        by_cases hca : c = a
        · subst hca; simp [ℓ₀, hne]; omega
        · simpa [ℓ₀, hca] using hℓ c
      have hupd : Function.update ℓ₀ a (ℓ₀ a + 1) = ℓ := by
        funext c
        by_cases hca : c = a
        · subst hca; simp [ℓ₀]; omega
        · simp [ℓ₀, hca]
      have hsum₀ : ∑ c : Fin k, (ℓ₀ c - baseLen ε c) = d := by
        have : ∀ c : Fin k, (ℓ c - baseLen ε c) =
            (ℓ₀ c - baseLen ε c) + if c = a then 1 else 0 := by
          intro c
          by_cases hca : c = a
          · subst hca; simp [ℓ₀, baseLen, hne]; omega
          · simp [ℓ₀, hca]
        have hs : ∑ c : Fin k, (ℓ c - baseLen ε c) =
            (∑ c : Fin k, (ℓ₀ c - baseLen ε c)) + 1 := by
          rw [Finset.sum_congr rfl fun c _ => this c, Finset.sum_add_distrib]; simp
        omega
      rw [← hupd, pi_inflate_step hS ε ℓ₀ a (by simp [ℓ₀]; omega) hne]
      exact ih ℓ₀ hℓ₀ hsum₀
  exact haux _ ℓ hℓ rfl

/-- Scale invariance of `patternRecurrenceIndex` for `inflateFin`. -/
theorem patternRecurrenceIndex_inflateFin {k n : ℕ} {S : List (Fin k)} (hS : IsDOW k S)
    (ε : Fin k → BlockSign) {ℓ : Fin k → ℕ} (hℓ : ValidLengths ε ℓ)
    (hsum : ∑ a : Fin k, ℓ a = n) :
    patternRecurrenceIndex (inflateFin S ε ℓ hsum) = templatePI S ε := by
  rw [inflateFin, pi_map_injective (flattenSigma_bijective hsum).1]
  exact patternRecurrenceIndex_inflate hS ε hℓ

/-! ## Block-deletion recurrence and sharp `k ≤ 3 * r - 2` template-size bound -/

/-- Delete all symbols of block `a` from the canonical base inflation of `(S, ε)`. -/
def deleteBlock {k : ℕ} (S : List (Fin k)) (ε : Fin k → BlockSign) (a : Fin k) :
    List (Σ c : Fin k, Fin (baseLen ε c)) :=
  (inflate S ε (baseLen ε)).filter (fun x => x.1 ≠ a)

lemma reduces_deleteBlock {k : ℕ} {S : List (Fin k)} (hS : IsDOW k S)
    (ε : Fin k → BlockSign) (a : Fin k) :
    Reduces (inflate S ε (baseLen ε)) (deleteBlock S ε a) := by
  obtain ⟨h12, h₁, h₂, hg₁, hg₂, hiff, _⟩ := count_two_positions (hS a)
  have hfr : List.finRange S.length =
      (List.finRange S.length).take (firstPos S a) ++ [⟨firstPos S a, h₁⟩] ++
      ((List.finRange S.length).drop (firstPos S a + 1)).take
        (secondPos S a - (firstPos S a + 1)) ++ [⟨secondPos S a, h₂⟩] ++
      (List.finRange S.length).drop (secondPos S a + 1) := by
    have hd := slice_decomp (List.finRange S.length) (i₁ := firstPos S a) (i₂ := secondPos S a)
      (len := 1) (by omega) (by simp; omega)
    have ht1 : ((List.finRange S.length).drop (firstPos S a)).take 1 = [⟨firstPos S a, h₁⟩] := by
      rw [List.drop_eq_getElem_cons (by simp [h₁])]; simp
    have ht2 : ((List.finRange S.length).drop (secondPos S a)).take 1 = [⟨secondPos S a, h₂⟩] := by
      rw [List.drop_eq_getElem_cons (by simp [h₂])]; simp
    simpa [ht1, ht2] using hd
  set u := ((List.finRange S.length).take (firstPos S a)).flatMap (emitBlock S ε (baseLen ε))
  set p := emitBlock S ε (baseLen ε) ⟨firstPos S a, h₁⟩
  set v := (((List.finRange S.length).drop (firstPos S a + 1)).take
    (secondPos S a - (firstPos S a + 1))).flatMap (emitBlock S ε (baseLen ε))
  set q := emitBlock S ε (baseLen ε) ⟨secondPos S a, h₂⟩
  set z := ((List.finRange S.length).drop (secondPos S a + 1)).flatMap (emitBlock S ε (baseLen ε))
  have hw : inflate S ε (baseLen ε) = u ++ p ++ v ++ q ++ z := by
    conv_lhs => rw [inflate, hfr]
    simp [u, p, v, q, z, List.flatMap_append, List.append_assoc]
  have hpne : p ≠ [] := by
    apply List.length_pos_iff.mp
    rw [emitBlock_length]; exact (validLengths_baseLen ε).pos S[firstPos S a]
  have hp_eq : p = (List.finRange (baseLen ε a)).map (Sigma.mk a) := by
    simp only [p, emitBlock, Fin.getElem_fin]
    rw [if_pos (by rw [hg₁])]
    revert hg₁; generalize S[firstPos S a] = a'; intro h; subst h; rfl
  have hq_eq : q = p ∨ q = p.reverse := by
    simp only [q, emitBlock, Fin.getElem_fin]
    rw [if_neg (by rw [hg₂]; exact ne_of_gt h12), hp_eq]
    by_cases hneg : ε a = .neg
    · right; rw [if_pos (by rwa [hg₂])]
      revert hg₂; generalize S[secondPos S a] = a'; intro h; subst h; rfl
    · left; rw [if_neg (by rwa [hg₂])]
      revert hg₂; generalize S[secondPos S a] = a'; intro h; subst h; rfl
  have hdel : deleteBlock S ε a = u ++ v ++ z := by
    rw [deleteBlock, hw]
    have hdrop : ∀ s : List (Σ b : Fin k, Fin (baseLen ε b)), (∀ x ∈ s, x.1 = a) →
        s.filter (fun x : Σ c, Fin (baseLen ε c) => x.1 ≠ a) = [] :=
      fun s hs => List.filter_eq_nil_iff.mpr fun x hx => by simp [hs x hx]
    have hp_a : ∀ x ∈ p, x.1 = a := by
      rw [hp_eq]; intro x hx; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl
    have hq_a : ∀ x ∈ q, x.1 = a := by
      rcases hq_eq with hq' | hq'
      · rwa [hq']
      · rw [hq']; intro x hx; exact hp_a x (List.mem_reverse.mp hx)
    have hkeep : ∀ s : List (Σ c, Fin (baseLen ε c)), s.count ⟨a, ⟨0,
      (validLengths_baseLen ε).pos a⟩⟩ = 0 →
        (∀ i ∈ s, i.1 ≠ a) → s.filter (fun x => x.1 ≠ a) = s :=
      fun s _ hs => List.filter_eq_self.mpr fun x hx => by simp [hs x hx]
    have hna : ∀ x ∈ u ++ v ++ z, x.1 ≠ a := by
      intro x hx hxa
      have hc := inflate_count hS ε (baseLen ε) x
      rw [hw] at hc
      have hpx : p.count x = 1 := by
        rw [hp_eq]; cases x with | mk c t =>
        simp only at hxa; subst hxa
        exact List.count_eq_one_of_mem
          ((List.nodup_finRange _).map fun _ _ h => eq_of_heq (Sigma.mk.inj h).2)
          (List.mem_map.mpr ⟨t, List.mem_finRange t, rfl⟩)
      have hqx : q.count x = 1 := by rcases hq_eq with hq' | hq' <;> simp [hq', hpx]
      have hpos := List.count_pos_iff.mpr hx
      simp only [List.count_append, hpx, hqx] at hc hpos; omega
    have hku : u.filter (fun x => decide (x.1 ≠ a)) = u :=
      List.filter_eq_self.mpr fun x hx => decide_eq_true (hna x (by simp [hx]))
    have hkv : v.filter (fun x => decide (x.1 ≠ a)) = v :=
      List.filter_eq_self.mpr fun x hx => decide_eq_true (hna x (by simp [hx]))
    have hkz : z.filter (fun x => decide (x.1 ≠ a)) = z :=
      List.filter_eq_self.mpr fun x hx => decide_eq_true (hna x (by simp [hx]))
    simp only [List.filter_append, hdrop p hp_a, hdrop q hq_a, hku, hkv, hkz,
      List.nil_append, List.append_assoc]
  refine ⟨u, p, v, z, hpne, ?_, hdel⟩
  rcases hq_eq with h | h
  · left; rwa [h] at hw
  · right; rwa [h] at hw

/-- In the base inflation of a bond-free template, every repeat/return pattern lies inside a single
block `a : Fin k`. -/
private lemma pattern_single_block {k : ℕ} (t : Template k) {w₁ : List (Σ c, Fin (baseLen t.ε c))}
    (hr : Reduces (inflate t.S t.ε (baseLen t.ε)) w₁) :
    ∃ a : Fin k, deleteBlock t.S t.ε a = w₁.filter (fun x => x.1 ≠ a) := by
  set ℓ := baseLen t.ε
  let w := inflate t.S t.ε ℓ
  have hℓ := validLengths_baseLen t.ε
  have hsum : ∑ c : Fin k, ℓ c = ∑ c : Fin k, ℓ c := rfl
  have hbij := flattenSigma_bijective hsum
  obtain ⟨_, _, u, p, v, q, z, hp, hpnodup, hq, hwq, hw₁, hmem, _⟩ :=
    reduces_count_and_nodup (isGenDOW_inflate t.leximin.1 t.ε ℓ) hr
  let x₀ := p.head hp
  refine ⟨x₀.1, ?_⟩
  have hall : ∀ x ∈ p, x.1 = x₀.1 := by
    -- If not all elements of `p` share block `x₀.1`, some adjacent pair `p[m], p[m + 1]` crosses
    -- a block boundary, yet `p[m]` and `p[m + 1]` are word-bonded in `w`!
    by_contra hnot
    push Not at hnot
    obtain ⟨y, hy, hyne⟩ := hnot
    obtain ⟨iy, hiy, rfl⟩ := List.getElem_of_mem hy
    have hex : ∃ m : ℕ, ∃ hm : m + 1 < p.length, p[m].1 ≠ p[m + 1].1 := by
      have : ∀ idx (hidx : idx < p.length), p[0]'(List.length_pos_iff.mpr hp) = x₀ →
          p[idx].1 ≠ x₀.1 → ∃ m, ∃ hm : m + 1 < p.length, p[m].1 ≠ p[m + 1].1 := by
        intro idx
        induction idx with
        | zero => intro _ h0 hne; exact absurd (congrArg Sigma.fst h0) hne
        | succ idx ih =>
          intro hidx h0 hne
          by_cases hprev : p[idx].1 = x₀.1
          · exact ⟨idx, hidx, fun h => hne (h.symm.trans hprev)⟩
          · exact ih (Nat.lt_of_succ_lt hidx) h0 hprev
      exact this iy hiy (List.getElem_zero _) hyne
    obtain ⟨m, hm, hmne⟩ := hex
    set c := p[m]
    set d := p[m + 1]
    have hcd_ne : c ≠ d := fun h => hmne (congrArg Sigma.fst h)
    -- `c` and `d` appear once in `p` (at `m` and `m + 1`) and once in `q` (adjacent in `q`).
    have hfp : firstPos w c = u.length + m ∧ firstPos w d = u.length + (m + 1) := by
      have hp1 : u.length + m < w.length := by dsimp only [w]; rw [hwq]; simp; omega
      have hp2 : u.length + (m + 1) < w.length := by dsimp only [w]; rw [hwq]; simp; omega
      have hgc : w[u.length + m] = c := by
        dsimp only [w]; simp only [hwq, List.append_assoc]
        rw [List.getElem_append_right (by omega),
          List.getElem_append_left (by simp; omega)]; simp [c]
      have hgd : w[u.length + (m + 1)] = d := by
        dsimp only [w]; simp only [hwq, List.append_assoc]
        rw [List.getElem_append_right (by omega),
          List.getElem_append_left (by simp; omega)]; simp [d]
      have hqlen : q.length = p.length := by rcases hq with rfl | rfl <;> simp
      have hc_q : c ∈ q := by rcases hq with rfl | rfl <;> simp [c]
      have hd_q : d ∈ q := by rcases hq with rfl | rfl <;> simp [d]
      obtain ⟨jc, hjc, hqjc⟩ := List.getElem_of_mem hc_q
      obtain ⟨jd, hjd, hqjd⟩ := List.getElem_of_mem hd_q
      have hwc2 : w[(u ++ p ++ v).length + jc]'(by dsimp only [w]; rw [hwq]; simp; omega) = c := by
        dsimp only [w]; simp only [hwq, show u ++ p ++ v ++ q ++ z = (u ++ p ++ v) ++ (q ++ z) by
          simp [List.append_assoc]]
        rw [List.getElem_append_right (by omega), List.getElem_append_left (by simp [hjc])]
        simpa using hqjc
      have hwd2 : w[(u ++ p ++ v).length + jd]'(by dsimp only [w]; rw [hwq]; simp; omega) = d := by
        dsimp only [w]; simp only [hwq, show u ++ p ++ v ++ q ++ z = (u ++ p ++ v) ++ (q ++ z) by
          simp [List.append_assoc]]
        rw [List.getElem_append_right (by omega), List.getElem_append_left (by simp [hjd])]
        simpa using hqjd
      exact ⟨(eq_first_and_second_pos (inflate_count t.leximin.1 t.ε ℓ c)
          (by simp; omega) hp1 _ hgc hwc2).1,
        (eq_first_and_second_pos (inflate_count t.leximin.1 t.ε ℓ d)
          (by simp; omega) hp2 _ hgd hwd2).1⟩
    have hsp : secondPos w d = secondPos w c + 1 ∨ secondPos w c = secondPos w d + 1 := by
      rcases hq with rfl | rfl
      · left
        have hp1 : u.length + m < w.length := by dsimp only [w]; rw [hwq]; simp; omega
        have hp2 : u.length + (m + 1) < w.length := by dsimp only [w]; rw [hwq]; simp; omega
        have hgc1 : w[u.length + m] = c := by
          dsimp only [w]; simp only [hwq, List.append_assoc]
          rw [List.getElem_append_right (by omega), List.getElem_append_left (by simp; omega)]
          simp [c]
        have hgd1 : w[u.length + (m + 1)] = d := by
          dsimp only [w]; simp only [hwq, List.append_assoc]
          rw [List.getElem_append_right (by omega), List.getElem_append_left (by simp; omega)]
          simp [d]
        have hgc2 : w[(u ++ q ++ v).length + m]'(by dsimp only [w]; rw [hwq]; simp; omega) = c := by
          dsimp only [w]; simp only [hwq, show u ++ q ++ v ++ q ++ z = (u ++ q ++ v) ++ (q ++ z) by
            simp [List.append_assoc]]
          rw [List.getElem_append_right (by omega), List.getElem_append_left (by simp; omega)]
          simp [c]
        have hgd2 : w[(u ++ q ++
          v).length + (m + 1)]'(by dsimp only [w]; rw [hwq]; simp; omega) = d := by
          dsimp only [w]; simp only [hwq, show u ++ q ++ v ++ q ++ z = (u ++ q ++ v) ++ (q ++ z) by
            simp [List.append_assoc]]
          rw [List.getElem_append_right (by omega), List.getElem_append_left (by simp; omega)]
          simp [d]
        have hs1 := (eq_first_and_second_pos (inflate_count t.leximin.1 t.ε ℓ c)
          (by simp; omega) hp1 _ hgc1 hgc2).2
        have hs2 := (eq_first_and_second_pos (inflate_count t.leximin.1 t.ε ℓ d)
          (by simp; omega) hp2 _ hgd1 hgd2).2
        rw [hs1, hs2]; omega
      · right
        have hp1 : u.length + m < w.length := by dsimp only [w]; rw [hwq]; simp; omega
        have hp2 : u.length + (m + 1) < w.length := by dsimp only [w]; rw [hwq]; simp; omega
        have hgc1 : w[u.length + m] = c := by
          dsimp only [w]; simp only [hwq, List.append_assoc]
          rw [List.getElem_append_right (by omega), List.getElem_append_left (by simp; omega)]
          simp [c]
        have hgd1 : w[u.length + (m + 1)] = d := by
          dsimp only [w]; simp only [hwq, List.append_assoc]
          rw [List.getElem_append_right (by omega), List.getElem_append_left (by simp; omega)]
          simp [d]
        let rc := p.length - 1 - m
        let rd := p.length - 1 - (m + 1)
        have hgc2 : w[(u ++ p ++
          v).length + rc]'(by dsimp only [w]; rw [hwq]; simp [rc]; omega) = c := by
          dsimp only [w]
          simp only [hwq, show u ++ p ++ v ++ p.reverse ++ z = (u ++ p ++ v) ++ (p.reverse ++ z) by
            simp [List.append_assoc]]
          rw [List.getElem_append_right (by omega),
            List.getElem_append_left (by simp [rc]; omega)]
          simp [rc, c, show p.length - 1 - (p.length - 1 - m) = m by omega]
        have hgd2 : w[(u ++ p ++
          v).length + rd]'(by dsimp only [w]; rw [hwq]; simp [rd]; omega) = d := by
          dsimp only [w]
          simp only [hwq, show u ++ p ++ v ++ p.reverse ++ z = (u ++ p ++ v) ++ (p.reverse ++ z) by
            simp [List.append_assoc]]
          rw [List.getElem_append_right (by omega),
            List.getElem_append_left (by simp [rd]; omega)]
          simp [rd, d, show p.length - 1 - (p.length - 1 - (m + 1)) = m + 1 by omega]
        have hs1 := (eq_first_and_second_pos (inflate_count t.leximin.1 t.ε ℓ c)
          (by simp [rc]; omega) hp1 _ hgc1 hgc2).2
        have hs2 := (eq_first_and_second_pos (inflate_count t.leximin.1 t.ε ℓ d)
          (by simp [rd]; omega) hp2 _ hgd1 hgd2).2
        rw [hs1, hs2]; dsimp only [rc, rd]; omega
    -- Thus `flattenSigma d = flattenSigma c + 1` (since `inflateFin` is leximin) and they are
    -- word-bonded, forcing `c.2.1 + 1 < ℓ c.1` and hence `d.1 = c.1`, contradicting `hmne`!
    set wf := inflateFin t.S t.ε ℓ hsum
    have hwf_lex := isLeximin_inflateFin t.leximin t.ε hℓ.pos hsum
    have hord := (isLeximin_iff_idxOf.mp hwf_lex).2
    have hfc_lt : flattenSigma ℓ hsum c < flattenSigma ℓ hsum d := by
      by_contra hge
      have hlt : flattenSigma ℓ hsum d < flattenSigma ℓ hsum c :=
        lt_of_le_of_ne (le_of_not_gt hge) fun h => hcd_ne (hbij.1 h.symm)
      have := hord _ _ hlt
      change firstPos wf _ < firstPos wf _ at this
      simp only [wf, inflateFin, firstPos_map_injective hbij.1] at this
      have hfp1 : firstPos (inflate t.S t.ε ℓ) c = u.length + m := hfp.1
      have hfp2 : firstPos (inflate t.S t.ε ℓ) d = u.length + (m + 1) := hfp.2
      omega
    have hsucc : (flattenSigma ℓ hsum d).1 = (flattenSigma ℓ hsum c).1 + 1 := by
      by_contra hne
      have hmid_lt : (flattenSigma ℓ hsum c).1 + 1 < ∑ a, ℓ a := by
        have := (flattenSigma ℓ hsum d).2; omega
      let mid : Fin (∑ a, ℓ a) := ⟨(flattenSigma ℓ hsum c).1 + 1, hmid_lt⟩
      have h1 := hord (flattenSigma ℓ hsum c) mid (by simp [mid, Fin.lt_def])
      have h2 := hord mid (flattenSigma ℓ hsum d) (by
        simp only [mid, Fin.lt_def]; simp only [Fin.lt_def] at hfc_lt; omega)
      change firstPos wf _ < firstPos wf _ at h1 h2
      obtain ⟨xmid, hxmid⟩ := hbij.2 mid
      simp only [wf, inflateFin, ← hxmid, firstPos_map_injective hbij.1] at h1 h2
      have hfp1 : firstPos (inflate t.S t.ε ℓ) c = u.length + m := hfp.1
      have hfp2 : firstPos (inflate t.S t.ε ℓ) d = u.length + (m + 1) := hfp.2
      omega
    have hjlt : (flattenSigma ℓ hsum c).1 + 1 < ∑ a, ℓ a := by
      rw [← hsucc]; exact (flattenSigma ℓ hsum d).2
    have hwb : wordBonded wf (flattenSigma ℓ hsum c).1 = true := by
      have hfa : (⟨(flattenSigma ℓ hsum c).1, Nat.lt_of_succ_lt hjlt⟩ : Fin _) =
          flattenSigma ℓ hsum c := Fin.ext rfl
      have hfb : (⟨(flattenSigma ℓ hsum c).1 + 1, hjlt⟩ : Fin _) =
          flattenSigma ℓ hsum d := Fin.ext hsucc.symm
      simp only [wordBonded, dif_pos hjlt, hfa, hfb, decide_eq_true_eq, wf, inflateFin,
        firstPos_map_injective hbij.1, secondPos_map_injective hbij.1]
      exact ⟨by rw [show firstPos (inflate t.S t.ε ℓ) d = u.length + (m + 1) from hfp.2,
        show firstPos (inflate t.S t.ε ℓ) c = u.length + m from hfp.1]; omega, hsp⟩
    have hct := (wordBonded_inflateFin_iff t.leximin t.bondFree hℓ hsum c hjlt).mp hwb
    let c' : Σ a : Fin k, Fin (ℓ a) := ⟨c.1, ⟨c.2.1 + 1, hct⟩⟩
    have hdc' : d = c' := hbij.1 <| Fin.ext (by rw [hsucc]; simp [flattenSigma, c', Nat.add_assoc])
    exact hmne (congrArg Sigma.fst hdc').symm
  have hq_all : ∀ x ∈ q, x.1 = x₀.1 := by
    intro x hx; apply hall; rcases hq with rfl | rfl <;> simpa using hx
  have hfp0 : p.filter (fun x : Σ c : Fin k, Fin (ℓ c) => decide (x.1 ≠ x₀.1)) = [] :=
    List.filter_eq_nil_iff.mpr fun x hx => by simp [hall x hx]
  have hfq0 : q.filter (fun x : Σ c : Fin k, Fin (ℓ c) => decide (x.1 ≠ x₀.1)) = [] :=
    List.filter_eq_nil_iff.mpr fun x hx => by simp [hq_all x hx]
  let P : (Σ c : Fin k, Fin (ℓ c)) → Bool := fun x => decide (x.1 ≠ x₀.1)
  have h1 : (inflate t.S t.ε ℓ).filter P = u.filter P ++ (v.filter P ++ z.filter P) := by
    rw [hwq]
    simp only [P, List.filter_append, hfp0, hfq0, List.nil_append, List.append_assoc]
  exact h1.trans (by rw [hw₁]; simp only [List.filter_append, List.append_assoc]; rfl)

/-- Block-deletion optimality for bond-free ternary-signed templates of size `k ≥ 1`. -/
theorem templatePI_eq_succ_min {k : ℕ} (t : Template k) (hk : 1 ≤ k) :
    (∀ a : Fin k, templatePI t.S t.ε ≤ patternRecurrenceIndex (deleteBlock t.S t.ε a) + 1) ∧
    (∃ a : Fin k, templatePI t.S t.ε = patternRecurrenceIndex (deleteBlock t.S t.ε a) + 1) := by
  have hgw := isGenDOW_inflate t.leximin.1 t.ε (baseLen t.ε)
  have hub : ∀ a : Fin k,
      templatePI t.S t.ε ≤ patternRecurrenceIndex (deleteBlock t.S t.ε a) + 1 := fun a =>
    pi_le_of_reducesIn (ReducesIn.succ (reduces_deleteBlock t.leximin.1 t.ε a)
      (reducesIn_self_pi (isGenDOW_filter _ hgw)))
  refine ⟨hub, ?_⟩
  have hne : inflate t.S t.ε (baseLen t.ε) ≠ [] := by
    intro h
    have hc := inflate_count t.leximin.1 t.ε (baseLen t.ε)
      ⟨⟨0, hk⟩, ⟨0, (validLengths_baseLen t.ε).pos ⟨0, hk⟩⟩⟩
    rw [h] at hc; simp at hc
  have hself := reducesIn_self_pi hgw
  generalize htp_eq : patternRecurrenceIndex (inflate t.S t.ε (baseLen t.ε)) = tw at hself
  cases tw with
  | zero =>
    have : inflate t.S t.ε (baseLen t.ε) = [] := reducesIn_zero_eq hself
    exact absurd this hne
  | succ m =>
    obtain ⟨w₁, hr, hrest⟩ : ∃ w₁,
      Reduces (inflate t.S t.ε (baseLen t.ε)) w₁ ∧ ReducesIn m w₁ [] := by
      cases hself with | succ hr hrest => exact ⟨_, hr, hrest⟩
    obtain ⟨a, hda⟩ := pattern_single_block t hr
    have hgw₁ := (reduces_count_and_nodup hgw hr).1
    have hle : patternRecurrenceIndex (deleteBlock t.S t.ε a) ≤ m := by
      rw [hda]; exact le_trans (pi_filter_le _ hgw₁) (pi_le_of_reducesIn hrest)
    have hge := hub a
    have heq : templatePI t.S t.ε = m + 1 := htp_eq
    exact ⟨a, by omega⟩

/-- A bond-free template has pattern recurrence index `1` if and only if it has size `k = 1`. -/
theorem templatePI_eq_one_iff {k : ℕ} (t : Template k) :
    templatePI t.S t.ε = 1 ↔ k = 1 := by
  constructor
  · intro h1
    by_cases hk0 : k = 0
    · subst hk0
      have hnil : inflate t.S t.ε (baseLen t.ε) = [] := by
        have hts : t.S.length = 0 := t.leximin.1.length_eq
        rw [inflate, List.flatMap_eq_nil_iff]
        intro i _; exact absurd i.2 (by omega)
      simp [templatePI, hnil] at h1
    · obtain ⟨_, a, ha⟩ := templatePI_eq_succ_min t (by omega)
      have h0 : patternRecurrenceIndex (deleteBlock t.S t.ε a) = 0 := by omega
      by_contra hne
      have hk2 : 2 ≤ k := by omega
      let b : Fin k := if a.1 = 0 then ⟨1, hk2⟩ else ⟨0, by omega⟩
      have hba : b ≠ a := by
        dsimp [b]; split_ifs with h <;> intro he <;> simp [Fin.ext_iff] at he <;> omega
      have hdb_ne : deleteBlock t.S t.ε a ≠ [] := by
        intro hemp
        let xb : Σ c : Fin k, Fin (baseLen t.ε c) := ⟨b, ⟨0, (validLengths_baseLen t.ε).pos b⟩⟩
        have hm : xb ∈ deleteBlock t.S t.ε a := by
          refine List.mem_filter.mpr ⟨?_, by simp [xb, hba]⟩
          exact List.count_pos_iff.mp (by rw [inflate_count t.leximin.1 t.ε _ xb]; omega)
        rw [hemp] at hm; simp at hm
      have hpos : 1 ≤ patternRecurrenceIndex (deleteBlock t.S t.ε a) := pi_pos_of_ne_nil
        (isGenDOW_filter _ (isGenDOW_inflate t.leximin.1 t.ε _)) hdb_ne
      omega
  · rintro rfl
    obtain ⟨_, a, ha⟩ := templatePI_eq_succ_min t le_rfl
    have hnil : deleteBlock t.S t.ε a = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro x _; simp [Subsingleton.elim x.1 a]
    rw [ha, hnil, pi_nil]

/-- Two-cut boundary injection: every bond-free ternary-signed template of pattern recurrence index
`r ≥ 1` has size `k ≤ 3 * r - 2`. -/
theorem template_size_le : ∀ {r k : ℕ}, 1 ≤ r → ∀ (t : Template k),
    templatePI t.S t.ε = r → k ≤ 3 * r - 2
  | 0, _, hr, _, _ => by omega
  | 1, k, _, t, ht => by have := (templatePI_eq_one_iff t).mp ht; omega
  | r + 2, k, _, t, ht => by
    by_cases hk1 : k ≤ 1
    · omega
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hk2 : 1 ≤ k' := by omega
    obtain ⟨_, a, ha⟩ := templatePI_eq_succ_min t (by omega)
    have hpi' : patternRecurrenceIndex (deleteBlock t.S t.ε a) = r + 1 := by omega
    -- Realize `deleteBlock t.S t.ε a` as a leximin DOW `w' : List (Fin n')` of size `n' ≥ 1`.
    set ℓ := baseLen t.ε
    have hℓ := validLengths_baseLen t.ε
    let ℓ' : Fin k' → ℕ := fun b => ℓ (a.succAbove b)
    set n' := ∑ b : Fin k', ℓ' b
    have hn'_pos : 1 ≤ n' := by
      have hb0 : 0 < k' := by omega
      have hle : ℓ' ⟨0, hb0⟩ ≤ n' :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
      have := hℓ.pos (a.succAbove ⟨0, hb0⟩); have : 0 < ℓ' ⟨0, hb0⟩ := hℓ.pos _; omega
    let f' : (Σ b : Fin k', Fin (ℓ' b)) → Fin n' := flattenSigma ℓ' rfl
    have hf'_bij := flattenSigma_bijective (ℓ := ℓ') (n := n') rfl
    let unlift : {x : Σ c : Fin (k' + 1), Fin (ℓ c) // x.1 ≠ a} → Σ b : Fin k', Fin (ℓ' b) :=
      fun ⟨⟨c, s⟩, hne⟩ =>
        let b : Fin k' := if hc : c < a then ⟨c.1, by have := a.2; omega⟩
          else ⟨c.1 - 1, by
            have hne' : c.1 ≠ a.1 := fun h => hne (Fin.ext h)
            simp only [Fin.lt_def] at hc; have := c.2; omega⟩
        have hcb : a.succAbove b = c := by
          by_cases hc : c < a
          · have hb : b = ⟨c.1, by have := a.2; omega⟩ := dif_pos hc
            rw [hb, Fin.succAbove_of_castSucc_lt _ _ (by rwa [Fin.lt_def])]; rfl
          · have hne' : c.1 ≠ a.1 := fun h => hne (Fin.ext h)
            have ha_lt : a.1 < c.1 := by rw [Fin.lt_def] at hc; omega
            have hb : b = ⟨c.1 - 1, by have := c.2; omega⟩ := dif_neg hc
            rw [hb, Fin.succAbove_of_le_castSucc _ _ (show a.1 ≤ c.1 - 1 by omega)]
            apply Fin.ext; change c.1 - 1 + 1 = c.1; omega
        ⟨b, ⟨s.1, by dsimp [ℓ']; rw [hcb]; exact s.2⟩⟩
    have hunlift_spec : ∀ x : {x : Σ c : Fin (k' + 1), Fin (ℓ c) // x.1 ≠ a},
        a.succAbove (unlift x).1 = x.1.1 ∧ (unlift x).2.1 = x.1.2.1 := by
      rintro ⟨⟨c, s⟩, hne⟩
      refine ⟨?_, rfl⟩
      dsimp only [unlift]
      by_cases hc : c < a
      · rw [dif_pos hc, Fin.succAbove_of_castSucc_lt _ _ (by rwa [Fin.lt_def])]; rfl
      · have hne' : c.1 ≠ a.1 := fun h => hne (Fin.ext h)
        have ha_lt : a.1 < c.1 := by rw [Fin.lt_def] at hc; omega
        rw [dif_neg hc,
          Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; change a.1 ≤ c.1 - 1; omega)]
        apply Fin.ext; change c.1 - 1 + 1 = c.1; omega
    have hunlift_inj : Function.Injective unlift := by
      intro x y hxy
      have h1 := (hunlift_spec x).1.symm.trans ((congrArg (a.succAbove ·.1) hxy).trans
        (hunlift_spec y).1)
      have h2 := (hunlift_spec x).2.symm.trans ((congrArg (·.2.1) hxy).trans (hunlift_spec y).2)
      apply Subtype.ext
      rcases x with ⟨⟨cx, sx⟩, _⟩; rcases y with ⟨⟨cy, sy⟩, _⟩
      simp only at h1 h2; subst h1
      congr; exact Fin.ext h2
    let dbSub : List {x : Σ c : Fin (k' + 1), Fin (ℓ c) // x.1 ≠ a} :=
      (deleteBlock t.S t.ε a).attach.map fun ⟨x, hx⟩ =>
        ⟨x, of_decide_eq_true (List.mem_filter.mp hx).2⟩
    let w' : List (Fin n') := dbSub.map (f' ∘ unlift)
    have hdb_map : dbSub.map Subtype.val = deleteBlock t.S t.ε a := by
      simp [dbSub, List.map_map]
    have hw'_pi : patternRecurrenceIndex w' = r + 1 := by
      rw [← hpi', ← hdb_map, pi_map_injective Subtype.val_injective]
      exact pi_map_injective (hf'_bij.1.comp hunlift_inj) dbSub
    have hw'_lex : IsLeximin w' := by
      rw [isLeximin_iff_idxOf]
      have hsub_cnt : ∀ z : {x : Σ c : Fin (k' + 1), Fin (ℓ c) // x.1 ≠ a}, dbSub.count z = 2 := by
        intro z
        rw [← List.count_map_of_injective _ _ Subtype.val_injective, hdb_map, deleteBlock,
          List.count_filter (by simp [z.2])]
        exact inflate_count t.leximin.1 t.ε ℓ z.1
      have hunlift_surj : Function.Surjective unlift := by
        rintro ⟨b, s⟩
        let x : {x : Σ c : Fin (k' + 1), Fin (ℓ c) // x.1 ≠ a} :=
          ⟨⟨a.succAbove b, ⟨s.1, s.2⟩⟩, Fin.succAbove_ne a b⟩
        refine ⟨x, ?_⟩
        have hs := hunlift_spec x
        have hb : (unlift x).1 = b := Fin.succAbove_right_injective hs.1
        rcases hux : unlift x with ⟨b', s'⟩
        rw [hux] at hb hs; simp only at hb hs; subst hb
        congr; exact Fin.ext hs.2
      refine ⟨?_, ?_⟩
      · intro y
        obtain ⟨u, rfl⟩ := hf'_bij.2 y
        obtain ⟨z, rfl⟩ := hunlift_surj u
        change (dbSub.map (f' ∘ unlift)).count ((f' ∘ unlift) z) = 2
        rw [List.count_map_of_injective _ _ (hf'_bij.1.comp hunlift_inj)]
        exact hsub_cnt z
      · intro y₁ y₂ hlt
        obtain ⟨u₁, rfl⟩ := hf'_bij.2 y₁
        obtain ⟨u₂, rfl⟩ := hf'_bij.2 y₂
        obtain ⟨z₁, rfl⟩ := hunlift_surj u₁
        obtain ⟨z₂, rfl⟩ := hunlift_surj u₂
        change firstPos w' ((f' ∘ unlift) z₁) < firstPos w' ((f' ∘ unlift) z₂)
        rw [firstPos_map_injective (hf'_bij.1.comp hunlift_inj)]
        have hlt_z : z₁.1.1 < z₂.1.1 ∨ (z₁.1.1 = z₂.1.1 ∧ z₁.1.2.1 < z₂.1.2.1) := by
          rcases lt_trichotomy (unlift z₁).1 (unlift z₂).1 with h | h | h
          · left
            rw [← (hunlift_spec z₁).1, ← (hunlift_spec z₂).1]
            exact Fin.strictMono_succAbove a h
          · right
            refine ⟨by rw [← (hunlift_spec z₁).1, ← (hunlift_spec z₂).1, h], ?_⟩
            rw [← (hunlift_spec z₁).2, ← (hunlift_spec z₂).2]
            rcases h1 : unlift z₁ with ⟨b₁, s₁⟩
            rcases h2 : unlift z₂ with ⟨b₂, s₂⟩
            have hb_eq : b₁ = b₂ := by rw [h1, h2] at h; exact h
            subst hb_eq
            have hlt' : blockOffset ℓ' b₁ + s₁.1 < blockOffset ℓ' b₁ + s₂.1 := by
              change (f' ⟨b₁, s₁⟩).1 < (f' ⟨b₁, s₂⟩).1; rw [← h1, ← h2]; exact hlt
            exact Nat.lt_of_add_lt_add_left hlt'
          · exact absurd hlt (not_lt_of_gt (flattenSigma_strictMono rfl (Or.inl h)))
        -- Filtering preserves relative order of first occurrences!
        have hidx_filt : ∀ {α : Type} [DecidableEq α] (l : List α) (P : α → Bool) (x y : α),
            x ∈ l → y ∈ l → P x = true → P y = true → l.idxOf x < l.idxOf y →
            (l.filter P).idxOf x < (l.filter P).idxOf y := by
          intro α _ l P x y hx hy hpx hpy hxy
          induction l with
          | nil => simp at hx
          | cons d ds ih =>
            by_cases hdx : d = x
            · cases hdx
              have hne : x ≠ y := fun h => by cases h; exact lt_irrefl _ hxy
              rw [List.filter_cons_of_pos hpx, List.idxOf_cons_self, List.idxOf_cons_ne _ hne]
              exact Nat.succ_pos _
            · by_cases hdy : d = y
              · cases hdy; simp at hxy
              · have hx' : x ∈ ds := (List.mem_cons.mp hx).resolve_left (Ne.symm hdx)
                have hy' : y ∈ ds := (List.mem_cons.mp hy).resolve_left (Ne.symm hdy)
                rw [List.idxOf_cons_ne _ hdx, List.idxOf_cons_ne _ hdy] at hxy
                have hrec := ih hx' hy' (Nat.lt_of_succ_lt_succ hxy)
                cases hpd : P d
                · rw [List.filter_cons_of_neg (by rw [hpd]; decide)]; exact hrec
                · rw [List.filter_cons_of_pos hpd, List.idxOf_cons_ne _ hdx,
                    List.idxOf_cons_ne _ hdy]; exact Nat.succ_lt_succ hrec
        have hfw : firstPos (inflate t.S t.ε ℓ) z₁.1 < firstPos (inflate t.S t.ε ℓ) z₂.1 := by
          rw [(inflate_positions t.leximin.1 t.ε ℓ z₁.1).1,
            (inflate_positions t.leximin.1 t.ε ℓ z₂.1).1]
          rcases hlt_z with h1 | ⟨h1, h2⟩
          · have hp := (isLeximin_iff_idxOf.mp t.leximin).2 _ _ h1
            have h₁lt := List.idxOf_lt_length_iff.mpr (t.leximin.1.mem z₁.1.1)
            have hle := posOffset_mono t.S ℓ hp
            rw [posOffset_succ t.S ℓ h₁lt] at hle
            have hgi : t.S[t.S.idxOf z₁.1.1]'h₁lt = z₁.1.1 := List.getElem_idxOf h₁lt
            rw [hgi] at hle
            exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left z₁.1.2.2 _)
              (le_trans hle (Nat.le_add_right _ _))
          · rcases z₁ with ⟨⟨c₁, s₁⟩, _⟩; rcases z₂ with ⟨⟨c₂, s₂⟩, _⟩
            dsimp only at h1 h2 ⊢; subst h1; exact Nat.add_lt_add_left h2 _
        have hfu_inj : Function.Injective (f' ∘ unlift) :=
          hf'_bij.1.comp fun u₁ u₂ h => by
            have h1 := (hunlift_spec u₁).1; have h2 := (hunlift_spec u₂).1
            have hc : u₁.1.1 = u₂.1.1 := by rw [← h1, ← h2, h]
            have hs : u₁.1.2.1 = u₂.1.2.1 := by
              rw [← (hunlift_spec u₁).2, ← (hunlift_spec u₂).2, h]
            rcases u₁ with ⟨⟨c₁, s₁⟩, _⟩; rcases u₂ with ⟨⟨c₂, s₂⟩, _⟩
            dsimp only at hc hs; subst hc
            exact Subtype.ext (Sigma.ext rfl (heq_of_eq (Fin.ext hs)))
        change firstPos dbSub z₁ < firstPos (dbSub.map (f' ∘ unlift)) ((f' ∘ unlift) z₂)
        rw [firstPos_map_injective hfu_inj]
        rw [← firstPos_map_injective Subtype.val_injective dbSub z₁,
          ← firstPos_map_injective Subtype.val_injective dbSub z₂, hdb_map]
        exact hidx_filt _ _ z₁.1 z₂.1
          (List.count_pos_iff.mp (by rw [inflate_count t.leximin.1 t.ε ℓ]; omega))
          (List.count_pos_iff.mp (by rw [inflate_count t.leximin.1 t.ε ℓ]; omega))
          (by simp [z₁.2]) (by simp [z₂.2]) hfw
    -- Factor `w'` into a bond-free template `t'` of size `k'` with `templatePI = r + 1`.
    obtain ⟨⟨⟨km, _⟩, t', ℓ'', hℓ'', hs''⟩, hw'_fac⟩ := factorToWord_surjective n' ⟨w', hw'_lex⟩
    have hw'_eq : inflateFin t'.S t'.ε ℓ'' hs'' = w' := congrArg Subtype.val hw'_fac
    have ht'_pi : templatePI t'.S t'.ε = r + 1 := by
      rw [← patternRecurrenceIndex_inflateFin t'.leximin.1 t'.ε hℓ'' hs'', hw'_eq, hw'_pi]
    have hkm_le : km ≤ 3 * (r + 1) - 2 := template_size_le (by omega) t' ht'_pi
    -- `km = (blockStarts w').length = 1 + |{j < n' - 1 | !wordBonded w' j}|`.
    have hkm_cuts : km = 1 + ((Finset.range (n' - 1)).filter (fun j => !wordBonded w' j)).card := by
      have hbs := blockStarts_inflateFin hn'_pos t'.leximin t'.bondFree hℓ'' hs''
      rw [hw'_eq] at hbs
      have hlen := congrArg List.length hbs
      simp only [List.length_map, List.length_finRange, blockStarts,
        show n' ≠ 0 by omega, ↓reduceIte, List.length_cons] at hlen
      have hfc : ((List.range (n' - 1)).filter (fun j => !wordBonded w' j)).length =
          ((Finset.range (n' - 1)).filter (fun j => !wordBonded w' j)).card := by
        rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
        congr 1; ext j; simp
      omega
    -- Among the `k - 2` inter-block boundaries of `ℓ'`, at most `2` become bonded in `w'`!
    let bndIdx : Fin (k' - 1) → ℕ := fun e =>
      blockOffset ℓ' ⟨e.1 + 1, by omega⟩ - 1
    have hbnd_lt : ∀ e : Fin (k' - 1), bndIdx e < n' - 1 := by
      intro e
      have h1 : blockOffset ℓ' ⟨e.1 + 1, by omega⟩ < n' := by
        have := blockOffset_add_lt ℓ' ⟨⟨e.1 + 1, by omega⟩, ⟨0, hℓ.pos _⟩⟩
        simp only [Nat.add_zero] at this; exact this
      have h0 : 0 < blockOffset ℓ' ⟨e.1 + 1, by omega⟩ := by
        rw [blockOffset_succ ℓ' (by omega)]
        exact lt_of_lt_of_le (hℓ.pos (a.succAbove ⟨e.1, by omega⟩)) (Nat.le_add_left _ _)
      dsimp [bndIdx]; omega
    have hbnd_inj : Function.Injective bndIdx := by
      intro e₁ e₂ heq
      rcases lt_trichotomy e₁.1 e₂.1 with h | h | h
      · have h1 : (⟨e₁.1 + 1, by omega⟩ : Fin k') < ⟨e₂.1 + 1, by omega⟩ :=
          Nat.add_lt_add_right h 1
        have hst : blockOffset ℓ' ⟨e₁.1 + 1, by omega⟩ < blockOffset ℓ' ⟨e₂.1 + 1, by omega⟩ := by
          simpa only [Nat.add_zero] using blockOffset_strict ℓ' h1 ⟨0, hℓ.pos _⟩
        have hpos : 0 < blockOffset ℓ' ⟨e₁.1 + 1, by omega⟩ := by
          rw [blockOffset_succ ℓ' (by omega)]
          exact lt_of_lt_of_le (hℓ.pos (a.succAbove ⟨e₁.1, by omega⟩)) (Nat.le_add_left _ _)
        have heq' : blockOffset ℓ' ⟨e₁.1 + 1, by omega⟩ - 1 =
            blockOffset ℓ' ⟨e₂.1 + 1, by omega⟩ - 1 := heq
        omega
      · exact Fin.ext h
      · have h1 : (⟨e₂.1 + 1, by omega⟩ : Fin k') < ⟨e₁.1 + 1, by omega⟩ :=
          Nat.add_lt_add_right h 1
        have hst : blockOffset ℓ' ⟨e₂.1 + 1, by omega⟩ < blockOffset ℓ' ⟨e₁.1 + 1, by omega⟩ := by
          simpa only [Nat.add_zero] using blockOffset_strict ℓ' h1 ⟨0, hℓ.pos _⟩
        have hpos : 0 < blockOffset ℓ' ⟨e₂.1 + 1, by omega⟩ := by
          rw [blockOffset_succ ℓ' (by omega)]
          exact lt_of_lt_of_le (hℓ.pos (a.succAbove ⟨e₂.1, by omega⟩)) (Nat.le_add_left _ _)
        have heq' : blockOffset ℓ' ⟨e₁.1 + 1, by omega⟩ - 1 =
            blockOffset ℓ' ⟨e₂.1 + 1, by omega⟩ - 1 := heq
        omega
    -- Split `w = u ++ p ++ v ++ q ++ z` so `deleteBlock = u ++ v ++ z` has at most 2 new seams!
    obtain ⟨u, p, v, z, hp, hsplit, hdel_eq⟩ := reduces_deleteBlock t.leximin.1 t.ε a
    set db := deleteBlock t.S t.ε a
    let seamLift : ℕ → ℕ := fun pos =>
      if pos < u.length then pos
      else if pos < u.length + v.length then pos + p.length
      else pos + 2 * p.length
    have hseam_mono : StrictMono seamLift := by
      intro i j hij; dsimp only [seamLift]; split_ifs <;> omega
    have hseam_lt : ∀ pos : ℕ, pos < db.length →
        seamLift pos < (inflate t.S t.ε ℓ).length := by
      intro pos hpos
      have hdbl : db.length = u.length + v.length + z.length := by rw [hdel_eq]; simp; omega
      have hwl : (inflate t.S t.ε ℓ).length = u.length + v.length + z.length + 2 * p.length := by
        rcases hsplit with h | h <;> rw [h] <;> simp <;> omega
      dsimp only [seamLift]; split_ifs <;> omega
    have hseam_get : ∀ pos : ℕ, ∀ hpos : pos < db.length,
        (inflate t.S t.ε ℓ)[seamLift pos]'(hseam_lt pos hpos) = db[pos] := by
      intro pos hpos
      obtain ⟨q, hq, hwq⟩ : ∃ q, q.length = p.length ∧
          inflate t.S t.ε ℓ = u ++ p ++ v ++ q ++ z := by
        rcases hsplit with h | h
        · exact ⟨p, rfl, h⟩
        · exact ⟨p.reverse, by simp, h⟩
      have hdbl : db.length = u.length + v.length + z.length := by rw [hdel_eq]; simp; omega
      dsimp only [seamLift]
      split_ifs with h1 h2
      · simp only [hwq, hdel_eq, List.append_assoc]
        rw [List.getElem_append_left h1, List.getElem_append_left h1]
      · have h1' : db[pos] = v[pos - u.length]'(by omega) := by
          simp only [hdel_eq, List.append_assoc]
          rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
        have h2' : (inflate t.S t.ε ℓ)[pos + p.length]'(by rw [hwq]; simp [hq]; omega) =
            v[pos - u.length]'(by omega) := by
          have heq' : inflate t.S t.ε ℓ = (u ++ p) ++ (v ++ (q ++ z)) := by
            simp [hwq, List.append_assoc]
          simp only [heq']
          rw [List.getElem_append_right (by simp; omega), List.getElem_append_left (by simp; omega)]
          congr 1; simp; omega
        rw [h2', h1']
      · have hdbp : db[pos] = z[pos - (u.length + v.length)]'(by omega) := by
          simp only [hdel_eq]; rw [List.getElem_append_right (by simp; omega)]; simp
        have hwp : (inflate t.S t.ε ℓ)[pos + 2 * p.length]'(by rw [hwq]; simp [hq]; omega) =
            z[pos - (u.length + v.length)]'(by omega) := by
          simp only [hwq]; rw [List.getElem_append_right (by simp [hq]; omega)]
          congr 1; simp [hq]; omega
        rw [hwp, hdbp]
    have hseam_succ : ∀ pos : ℕ, pos + 1 < db.length →
        pos + 1 ≠ u.length → pos + 1 ≠ u.length + v.length →
        seamLift (pos + 1) = seamLift pos + 1 := by
      intro pos _ hnu hnuv; dsimp only [seamLift]; split_ifs <;> omega
    have hdbSub_len : dbSub.length = db.length := by
      have := congrArg List.length hdb_map; simpa [db] using this
    have hw'_len : w'.length = db.length := by simp [w', hdbSub_len]
    -- The set of unordered block-pairs across the two seams `{|u|, |u| + |v|}` has card `≤ 2`.
    let seamPair : ℕ → Finset (Fin k') := fun s =>
      if hs : 0 < s ∧ s < db.length then
        let c₁ := (Function.surjInv hf'_bij.2 (w'[s - 1]'(by rw [hw'_len]; omega))).1
        let c₂ := (Function.surjInv hf'_bij.2 (w'[s]'(by rw [hw'_len]; omega))).1
        {c₁, c₂}
      else ∅
    let seamSet : Finset (Finset (Fin k')) :=
      ({u.length, u.length + v.length} : Finset ℕ).image seamPair
    have hseam_card : seamSet.card ≤ 2 :=
      le_trans Finset.card_image_le Finset.card_le_two
    have hbonded_in_seam : ∀ e : Fin (k' - 1),
        wordBonded w' (bndIdx e) = true →
        ({⟨e.1, by omega⟩, ⟨e.1 + 1, by omega⟩} : Finset (Fin k')) ∈ seamSet := by
      intro e hwb
      set b₁ : Fin k' := ⟨e.1, by omega⟩
      set b₂ : Fin k' := ⟨e.1 + 1, by omega⟩
      let u₁ : Σ b : Fin k', Fin (ℓ' b) :=
        ⟨b₁, ⟨ℓ' b₁ - 1, Nat.sub_lt (hℓ.pos (a.succAbove b₁)) Nat.one_pos⟩⟩
      let u₂ : Σ b : Fin k', Fin (ℓ' b) := ⟨b₂, ⟨0, hℓ.pos (a.succAbove b₂)⟩⟩
      let x₁ : Σ c : Fin (k' + 1), Fin (ℓ c) := ⟨a.succAbove b₁, ⟨u₁.2.1, u₁.2.2⟩⟩
      let x₂ : Σ c : Fin (k' + 1), Fin (ℓ c) := ⟨a.succAbove b₂, ⟨0, u₂.2.2⟩⟩
      have hjlt : bndIdx e + 1 < n' := by have := hbnd_lt e; omega
      have hfu1 : (⟨bndIdx e, Nat.lt_of_succ_lt hjlt⟩ : Fin n') = f' u₁ := by
        apply Fin.ext
        have hbs := blockOffset_succ ℓ' (show e.1 + 1 < k' by omega)
        have hbp : 1 ≤ ℓ' b₁ := hℓ.pos (a.succAbove b₁)
        change blockOffset ℓ' ⟨e.1 + 1, _⟩ = blockOffset ℓ' b₁ + ℓ' b₁ at hbs
        change blockOffset ℓ' ⟨e.1 + 1, _⟩ - 1 = blockOffset ℓ' b₁ + (ℓ' b₁ - 1)
        omega
      have hfu2 : (⟨bndIdx e + 1, hjlt⟩ : Fin n') = f' u₂ := by
        apply Fin.ext
        have hpos : 0 < blockOffset ℓ' b₂ := by
          rw [blockOffset_succ ℓ' (show e.1 + 1 < k' by omega)]
          exact lt_of_lt_of_le (hℓ.pos (a.succAbove b₁)) (Nat.le_add_left _ _)
        change blockOffset ℓ' b₂ - 1 + 1 = blockOffset ℓ' b₂ + 0
        omega
      simp only [wordBonded, dif_pos hjlt, hfu1, hfu2, decide_eq_true_eq] at hwb
      let s₂ := max (secondPos w' (f' u₁)) (secondPos w' (f' u₂))
      have hw'_db : ∀ pos (hp : pos < db.length) (uu : Σ b, Fin (ℓ' b))
          (xx : Σ c, Fin (ℓ c)), a.succAbove uu.1 = xx.1 → uu.2.1 = xx.2.1 →
          (w'[pos]'(by rw [hw'_len]; exact hp) = f' uu ↔ db[pos] = xx) := by
        intro pos hp uu xx h1 h2
        have hdbx : (dbSub[pos]'(by rw [hdbSub_len]; exact hp)).1 = db[pos] := by
          have hm := congrArg (fun l => l[pos]?) hdb_map
          rw [List.getElem?_map,
            List.getElem?_eq_getElem (by rw [hdbSub_len]; exact hp),
            List.getElem?_eq_getElem hp] at hm
          exact Option.some.inj hm
        have hget : w'[pos]'(by rw [hw'_len]; exact hp) =
            f' (unlift (dbSub[pos]'(by rw [hdbSub_len]; exact hp))) := by simp [w']
        rw [hget]
        constructor
        · intro he
          have hu := hf'_bij.1 he
          have hsp := hunlift_spec (dbSub[pos]'(by rw [hdbSub_len]; exact hp))
          rw [hu, hdbx] at hsp
          rcases hdx : db[pos] with ⟨cx, sx⟩; rcases xx with ⟨cx', sx'⟩
          rw [hdx] at hsp; simp only at h1 h2 hsp
          have hc : cx = cx' := hsp.1.symm.trans h1
          subst hc; congr; exact Fin.ext (hsp.2.symm.trans h2)
        · intro he
          congr 1
          have hsp := hunlift_spec (dbSub[pos]'(by rw [hdbSub_len]; exact hp))
          rw [hdbx, he] at hsp
          have hb : (unlift (dbSub[pos]'(by rw [hdbSub_len]; exact hp))).1 = uu.1 :=
            Fin.succAbove_right_injective (hsp.1.trans h1.symm)
          rcases hux : unlift (dbSub[pos]'(by rw [hdbSub_len]; exact hp)) with ⟨bu, su⟩
          rcases uu with ⟨bu', su'⟩
          rw [hux] at hb hsp; simp only at hb hsp h2; subst hb
          congr; exact Fin.ext (hsp.2.trans h2.symm)
      have hmk_seam : ∀ s : ℕ, (s = u.length ∨ s = u.length + v.length) →
          (h0 : 0 < s) → (hlt : s < db.length) →
          ((w'[s - 1]'(by rw [hw'_len]; omega) = f' u₁ ∧
            w'[s]'(by rw [hw'_len]; omega) = f' u₂) ∨
           (w'[s - 1]'(by rw [hw'_len]; omega) = f' u₂ ∧
            w'[s]'(by rw [hw'_len]; omega) = f' u₁)) →
          ({b₁, b₂} : Finset (Fin k')) ∈ seamSet := by
        intro s hmem h0 hlt hvals
        have hsinv : ∀ uu, Function.surjInv hf'_bij.2 (f' uu) = uu := fun uu =>
          hf'_bij.1 (Function.surjInv_eq hf'_bij.2 (f' uu))
        refine Finset.mem_image.mpr ⟨s, by rcases hmem with rfl | rfl <;> simp, ?_⟩
        simp only [seamPair, dif_pos (And.intro h0 hlt)]
        rcases hvals with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp only [h1, h2, hsinv]; rfl
        · simp only [h1, h2, hsinv]; exact Finset.pair_comm b₂ b₁
      have hc1 := count_two_positions (hw'_lex.1 (f' u₁))
      have hc2 := count_two_positions (hw'_lex.1 (f' u₂))
      have hpos_lift : ∀ (uu : Σ b, Fin (ℓ' b)) (xx : Σ c, Fin (ℓ c)),
          a.succAbove uu.1 = xx.1 → uu.2.1 = xx.2.1 →
          firstPos (inflate t.S t.ε ℓ) xx = seamLift (firstPos w' (f' uu)) ∧
          secondPos (inflate t.S t.ε ℓ) xx = seamLift (secondPos w' (f' uu)) := by
        intro uu xx h1 h2
        have hcu := count_two_positions (hw'_lex.1 (f' uu))
        have hp1 : firstPos w' (f' uu) < db.length := by have := hcu.2.1; omega
        have hp2 : secondPos w' (f' uu) < db.length := by have := hcu.2.2.1; omega
        refine eq_first_and_second_pos (inflate_count t.leximin.1 t.ε ℓ xx)
          (hseam_mono hcu.1) (hseam_lt _ hp1) (hseam_lt _ hp2) ?_ ?_
        · rw [hseam_get _ hp1]; exact (hw'_db _ hp1 uu xx h1 h2).mp hcu.2.2.2.1
        · rw [hseam_get _ hp2]; exact (hw'_db _ hp2 uu xx h1 h2).mp hcu.2.2.2.2.1
      by_cases hfs : firstPos w' (f' u₂) = u.length ∨ firstPos w' (f' u₂) = u.length + v.length
      · apply hmk_seam (firstPos w' (f' u₂)) hfs (by omega) (by have := hc2.2.1; omega)
        left
        refine ⟨?_, hc2.2.2.2.1⟩
        have hidx_e : ∀ {p q} (hp : p < w'.length) (hq : q < w'.length),
            p = q → w'[p] = w'[q] := by rintro p _ _ _ rfl; rfl
        exact (hidx_e _ hc1.2.1 (by omega)).trans hc1.2.2.2.1
      · by_cases hss : s₂ = u.length ∨ s₂ = u.length + v.length
        · apply hmk_seam s₂ hss (by dsimp [s₂]; rcases hwb.2 with h | h <;> omega)
            (by dsimp [s₂]; have := hc1.2.2.1; have := hc2.2.2.1; omega)
          rcases hwb.2 with hs | hs
          · left
            have hidx_e : ∀ {p q} (hp : p < w'.length) (hq : q < w'.length),
                p = q → w'[p] = w'[q] := by rintro p _ _ _ rfl; rfl
            exact ⟨(hidx_e _ hc1.2.2.1 (by dsimp [s₂]; omega)).trans hc1.2.2.2.2.1,
              (hidx_e _ hc2.2.2.1 (by dsimp [s₂]; omega)).trans hc2.2.2.2.2.1⟩
          · right
            have hidx_e : ∀ {p q} (hp : p < w'.length) (hq : q < w'.length),
                p = q → w'[p] = w'[q] := by rintro p _ _ _ rfl; rfl
            exact ⟨(hidx_e _ hc2.2.2.1 (by dsimp [s₂]; omega)).trans hc2.2.2.2.2.1,
              (hidx_e _ hc1.2.2.1 (by dsimp [s₂]; omega)).trans hc1.2.2.2.2.1⟩
        · -- Neither boundary is a seam, so `x₁, x₂` were bonded in `inflate t.S t.ε ℓ`.
          exfalso
          push Not at hfs hss
          obtain ⟨hf_x1, hs_x1⟩ := hpos_lift u₁ x₁ rfl rfl
          obtain ⟨hf_x2, hs_x2⟩ := hpos_lift u₂ x₂ rfl rfl
          have hf_adj : firstPos (inflate t.S t.ε ℓ) x₂ = firstPos (inflate t.S t.ε ℓ) x₁ + 1 := by
            rw [hf_x1, hf_x2, hwb.1]
            exact hseam_succ _ (by have := hc2.2.1; omega) (by omega) (by omega)
          have hs_adj : secondPos (inflate t.S t.ε ℓ) x₂ = secondPos (inflate t.S t.ε ℓ) x₁ + 1 ∨
              secondPos (inflate t.S t.ε ℓ) x₁ = secondPos (inflate t.S t.ε ℓ) x₂ + 1 := by
            rcases hwb.2 with hs | hs
            · left; rw [hs_x1, hs_x2, hs]
              have : s₂ = secondPos w' (f' u₂) := by dsimp [s₂]; omega
              exact hseam_succ _ (by have := hc2.2.2.1; omega) (by omega) (by omega)
            · right; rw [hs_x1, hs_x2, hs]
              have : s₂ = secondPos w' (f' u₁) := by dsimp [s₂]; omega
              exact hseam_succ _ (by have := hc1.2.2.1; omega) (by omega) (by omega)
          have hsum₀ : ∑ c : Fin (k' + 1), ℓ c = ∑ c : Fin (k' + 1), ℓ c := rfl
          have hbij₀ := flattenSigma_bijective hsum₀
          -- Note `a.succAbove b₂ = a.succAbove b₁ + 1` (since `firstPos x₂ = firstPos x₁ + 1`).
          have hsucc_c : (a.succAbove b₂).1 = (a.succAbove b₁).1 + 1 := by
            have hlt_c : a.succAbove b₁ < a.succAbove b₂ :=
              Fin.strictMono_succAbove a (by simp [b₁, b₂, Fin.lt_def])
            by_contra hne
            have hca : (a.succAbove b₁).1 + 1 = a.1 := by
              have hbv1 : b₁.1 = e.1 := rfl
              have hbv2 : b₂.1 = e.1 + 1 := rfl
              by_cases hc1 : b₁.castSucc < a <;> by_cases hc2 : b₂.castSucc < a
              · rw [Fin.succAbove_of_castSucc_lt _ _ hc1,
                  Fin.succAbove_of_castSucc_lt _ _ hc2] at hne
                exact absurd (rfl : e.1 + 1 = e.1 + 1) hne
              · rw [Fin.succAbove_of_castSucc_lt _ _ hc1] at hne ⊢
                rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hc2)] at hne
                have h1lt : b₁.1 < a.1 := hc1
                have h2ge : a.1 ≤ b₂.1 := not_lt.mp hc2
                change e.1 + 1 = a.1; omega
              · have h12b : b₁.castSucc < b₂.castSucc := Nat.lt_succ_self e.1
                exact absurd (lt_trans h12b hc2) hc1
              · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hc1),
                  Fin.succAbove_of_le_castSucc _ _ (not_lt.mp hc2)] at hne
                exact absurd (rfl : e.1 + 1 + 1 = e.1 + 1 + 1) hne
            let xa : Σ c : Fin (k' + 1), Fin (ℓ c) := ⟨a, ⟨0, hℓ.pos a⟩⟩
            have hord := (isLeximin_iff_idxOf.mp
              (isLeximin_inflateFin t.leximin t.ε hℓ.pos hsum₀)).2
            have h1 := hord (flattenSigma ℓ hsum₀ x₁) (flattenSigma ℓ hsum₀ xa)
              (flattenSigma_strictMono hsum₀ (Or.inl (by change (a.succAbove b₁).1 < a.1; omega)))
            have h2 := hord (flattenSigma ℓ hsum₀ xa) (flattenSigma ℓ hsum₀ x₂)
              (flattenSigma_strictMono hsum₀ (Or.inl (by
                simp only [x₂, xa, Fin.lt_def]; simp only [Fin.lt_def] at hlt_c; omega)))
            have hfm : ∀ u, (inflateFin t.S t.ε ℓ hsum₀).idxOf (flattenSigma ℓ hsum₀ u) =
                firstPos (inflate t.S t.ε ℓ) u :=
              firstPos_map_injective hbij₀.1 (inflate t.S t.ε ℓ)
            have h1' : firstPos (inflate t.S t.ε ℓ) x₁ < firstPos (inflate t.S t.ε ℓ) xa := by
              rwa [hfm x₁, hfm xa] at h1
            have h2' : firstPos (inflate t.S t.ε ℓ) xa < firstPos (inflate t.S t.ε ℓ) x₂ := by
              rwa [hfm xa, hfm x₂] at h2
            omega
          have hflat_succ : (flattenSigma ℓ hsum₀ x₂).1 = (flattenSigma ℓ hsum₀ x₁).1 + 1 := by
            have hklt : (a.succAbove b₁).1 + 1 < k' + 1 := by
              rw [← hsucc_c]; exact (a.succAbove b₂).2
            have hbs := blockOffset_succ ℓ hklt
            have he1 : (⟨(a.succAbove b₁).1,
              Nat.lt_of_succ_lt hklt⟩ : Fin (k' + 1)) = a.succAbove b₁ :=
              Fin.ext rfl
            have he2 : (⟨(a.succAbove b₁).1 + 1, hklt⟩ : Fin (k' + 1)) = a.succAbove b₂ :=
              Fin.ext hsucc_c.symm
            rw [he1, he2] at hbs
            have hbp : 1 ≤ ℓ (a.succAbove b₁) := hℓ.pos (a.succAbove b₁)
            change blockOffset ℓ (a.succAbove b₂) + 0 =
              blockOffset ℓ (a.succAbove b₁) + (ℓ (a.succAbove b₁) - 1) + 1
            omega
          have hj0 : (flattenSigma ℓ hsum₀ x₁).1 + 1 < ∑ c : Fin (k' + 1), ℓ c := by
            rw [← hflat_succ]; exact (flattenSigma ℓ hsum₀ x₂).2
          have hwb0 : wordBonded (inflateFin t.S t.ε ℓ hsum₀)
              (flattenSigma ℓ hsum₀ x₁).1 = true := by
            have ha1 : (⟨(flattenSigma ℓ hsum₀ x₁).1, Nat.lt_of_succ_lt hj0⟩ : Fin _) =
                flattenSigma ℓ hsum₀ x₁ := Fin.ext rfl
            have ha2 : (⟨(flattenSigma ℓ hsum₀ x₁).1 + 1, hj0⟩ : Fin _) =
                flattenSigma ℓ hsum₀ x₂ := Fin.ext hflat_succ.symm
            simp only [wordBonded, dif_pos hj0, ha1, ha2, decide_eq_true_eq, inflateFin,
              firstPos_map_injective hbij₀.1, secondPos_map_injective hbij₀.1]
            exact ⟨hf_adj, hs_adj⟩
          have hbad := (wordBonded_inflateFin_iff t.leximin t.bondFree hℓ hsum₀ x₁ hj0).mp hwb0
          have hbp : 1 ≤ ℓ (a.succAbove b₁) := hℓ.pos (a.succAbove b₁)
          have hbad' : ℓ (a.succAbove b₁) - 1 + 1 < ℓ (a.succAbove b₁) := hbad
          omega
    have hcard_bnd : ((Finset.univ : Finset (Fin (k' - 1))).filter
        (fun e => wordBonded w' (bndIdx e) = true)).card ≤ 2 := by
      refine le_trans ?_ hseam_card
      refine Finset.card_le_card_of_injOn
        (fun e => ({⟨e.1, by omega⟩, ⟨e.1 + 1, by omega⟩} : Finset (Fin k')))
        (fun e he => hbonded_in_seam e (Finset.mem_filter.mp he).2) ?_
      intro e₁ _ e₂ _ heq
      have hm1 : (⟨e₁.1, by omega⟩ : Fin k') ∈
          ({⟨e₂.1, by omega⟩, ⟨e₂.1 + 1, by omega⟩} : Finset (Fin k')) := by
        dsimp only at heq; rw [← heq]; simp
      have hm2 : (⟨e₁.1 + 1, by omega⟩ : Fin k') ∈
          ({⟨e₂.1, by omega⟩, ⟨e₂.1 + 1, by omega⟩} : Finset (Fin k')) := by
        dsimp only at heq; rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hm1 hm2
      apply Fin.ext; omega
    have hcard_unbnd : k' - 1 ≤
        ((Finset.univ : Finset (Fin (k' - 1))).filter
          (fun e => !wordBonded w' (bndIdx e))).card + 2 := by
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (k' - 1))))
        (p := fun e => wordBonded w' (bndIdx e) = true)
      simp only [Finset.card_univ, Fintype.card_fin, Bool.not_eq_true] at hpart
      have heq_f : (Finset.univ.filter (fun e : Fin (k' - 1) => (!wordBonded w' (bndIdx e)) =
        true)) =
          Finset.univ.filter (fun e : Fin (k' - 1) => wordBonded w' (bndIdx e) = false) := by
        ext e; simp
      rw [heq_f]; omega
    have hinj_cuts : ((Finset.univ : Finset (Fin (k' - 1))).filter
        (fun e => !wordBonded w' (bndIdx e))).card ≤
        ((Finset.range (n' - 1)).filter (fun j => !wordBonded w' j)).card := by
      refine Finset.card_le_card_of_injOn bndIdx ?_ (fun _ _ _ _ h => hbnd_inj h)
      intro e he
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hbnd_lt e), (Finset.mem_filter.mp he).2⟩
    have : k' - 1 ≤ 3 * (r + 1) - 2 + 1 := by omega
    omega

/-! ## Stars-and-bars template decomposition and universal sharp eventual polynomiality -/

private lemma card_nat_tuples_sum : ∀ (m s : ℕ),
    {f : Fin m → ℕ | ∑ i : Fin m, f i = s}.ncard =
      if m = 0 then (if s = 0 then 1 else 0) else Nat.choose (s + m - 1) (m - 1)
  | 0, 0 => by
    have h0 : {f : Fin 0 → ℕ | ∑ i, f i = 0} = {Fin.elim0} := by
      ext f; simp [Subsingleton.elim f Fin.elim0]
    rw [h0]; simp
  | 0, s + 1 => by
    have h0 : {f : Fin 0 → ℕ | ∑ i, f i = s + 1} = ∅ := by ext f; simp
    rw [h0]; simp
  | 1, s => by
    have : {f : Fin 1 → ℕ | ∑ i, f i = s} = {fun _ => s} := by
      ext f; simp [funext_iff, Fin.forall_fin_one]
    rw [this, Set.ncard_singleton]; simp
  | m + 2, 0 => by
    have : {f : Fin (m + 2) → ℕ | ∑ i, f i = 0} = {fun _ => 0} := by
      ext f; simp [funext_iff]
    rw [this, Set.ncard_singleton]; simp
  | m + 2, s + 1 => by
    -- Split `f : Fin (m + 2) → ℕ` by `f 0 = 0` vs `f 0 ≥ 1` (Pascal's identity)!
    set A := {f : Fin (m + 2) → ℕ | ∑ i, f i = s + 1}
    have hfin : A.Finite := by
      refine ((Set.finite_range fun g : Fin (m + 2) → Fin (s + 2) => fun i => (g i).1)).subset ?_
      intro f hf
      have hle : ∀ i, f i ≤ s + 1 := fun i =>
        hf ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      exact ⟨fun i => ⟨f i, Nat.lt_succ_of_le (hle i)⟩, rfl⟩
    let A₀ := {f ∈ A | f 0 = 0}
    let A₁ := {f ∈ A | 1 ≤ f 0}
    have hunion : A = A₀ ∪ A₁ := by
      ext f; simp only [A, A₀, A₁, Set.mem_union, Set.mem_ofPred]; constructor <;> intro h <;> omega
    have hdisj : Disjoint A₀ A₁ := Set.disjoint_left.mpr fun f h0 h1 => by
      simp only [A₀, A₁, Set.mem_ofPred] at h0 h1; omega
    have hc0 : A₀.ncard = {g : Fin (m + 1) → ℕ | ∑ i, g i = s + 1}.ncard := by
      refine Set.ncard_congr (fun f _ => fun i => f i.succ) ?_ ?_ ?_
      · intro f ⟨hf, hf0⟩
        simp only [A, Set.mem_ofPred, Fin.sum_univ_succ, hf0, zero_add] at hf ⊢; exact hf
      · intro f₁ f₂ hf₁ hf₂ heq
        have h1 := hf₁.2; have h2 := hf₂.2
        funext i; refine Fin.cases (by rw [h1, h2]) (fun j => congrFun heq j) i
      · intro g hg
        refine ⟨Fin.cases 0 g, ⟨?_, by simp⟩, funext fun _ => by simp⟩
        change ∑ i : Fin (m + 2), Fin.cases 0 g i = s + 1
        rw [Fin.sum_univ_succ]; simpa using (hg : ∑ i, g i = s + 1)
    have hc1 : A₁.ncard = {f : Fin (m + 2) → ℕ | ∑ i, f i = s}.ncard := by
      refine Set.ncard_congr (fun f _ => Function.update f 0 (f 0 - 1)) ?_ ?_ ?_
      · intro f ⟨hf, hf1⟩
        change ∑ i : Fin (m + 2), f i = s + 1 at hf
        rw [Fin.sum_univ_succ] at hf
        change ∑ i : Fin (m + 2), Function.update f 0 (f 0 - 1) i = s
        rw [Fin.sum_univ_succ, Function.update_self]
        have htl : ∑ i : Fin (m + 1), Function.update f 0 (f 0 - 1) i.succ =
            ∑ i : Fin (m + 1), f i.succ :=
          Finset.sum_congr rfl fun i _ => Function.update_of_ne (Fin.succ_ne_zero i) _ _
        rw [htl]; omega
      · intro f₁ f₂ hf₁ hf₂ heq
        have h1 := hf₁.2; have h2 := hf₂.2
        funext i
        by_cases hi : i = 0
        · subst hi; have := congrFun heq 0; simp only [Function.update_self] at this; omega
        · have := congrFun heq i; simpa [hi] using this
      · intro g hg
        refine ⟨Function.update g 0 (g 0 + 1), ⟨?_, by simp⟩, ?_⟩
        · change ∑ i : Fin (m + 2), g i = s at hg
          rw [Fin.sum_univ_succ] at hg
          change ∑ i : Fin (m + 2), Function.update g 0 (g 0 + 1) i = s + 1
          rw [Fin.sum_univ_succ, Function.update_self]
          have htl : ∑ i : Fin (m + 1), Function.update g 0 (g 0 + 1) i.succ =
              ∑ i : Fin (m + 1), g i.succ :=
            Finset.sum_congr rfl fun i _ => Function.update_of_ne (Fin.succ_ne_zero i) _ _
          rw [htl]; omega
        · funext i; by_cases hi : i = 0 <;> simp [hi]
    rw [hunion, Set.ncard_union_eq hdisj (hfin.subset fun _ h => h.1) (hfin.subset fun _ h => h.1),
      hc0, hc1, card_nat_tuples_sum (m + 1) (s + 1), card_nat_tuples_sum (m + 2) s]
    simp only [Nat.succ_ne_zero, ↓reduceIte,
      show s + 1 + (m + 1) - 1 = s + m + 1 by omega,
      show m + 1 - 1 = m by omega,
      show s + (m + 2) - 1 = s + m + 1 by omega,
      show m + 2 - 1 = m + 1 by omega,
      show s + 1 + (m + 2) - 1 = s + m + 2 by omega]
    exact Nat.choose_succ_succ (s + m + 1) m

lemma card_validLengths {k n : ℕ} (ε : Fin k → BlockSign) :
    {ℓ : Fin k → ℕ | ValidLengths ε ℓ ∧ ∑ a, ℓ a = n}.ncard =
      if numFlex ε = 0 then (if n = k then 1 else 0)
      else if k + 1 ≤ n then Nat.choose (n - k - 1) (numFlex ε - 1) else 0 := by
  set F := Finset.univ.filter (fun a : Fin k => ε a ≠ .zero)
  set m := numFlex ε
  have hm_card : F.card = m := rfl
  by_cases hm0 : m = 0
  · simp only [hm0, ↓reduceIte]
    have hall0 : ∀ a : Fin k, ε a = .zero := by
      intro a; by_contra h
      have : a ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩
      have := Finset.card_pos.mpr ⟨a, this⟩; omega
    by_cases hnk : n = k
    · cases hnk
      have : {ℓ : Fin k → ℕ | ValidLengths ε ℓ ∧ ∑ a, ℓ a = k} = {fun _ => 1} := by
        ext ℓ; simp only [Set.mem_ofPred, Set.mem_singleton_iff, funext_iff, ValidLengths,
          hall0, ↓reduceIte]
        exact ⟨fun h => h.1, fun h => ⟨h, by simp [h]⟩⟩
      rw [this, Set.ncard_singleton]; simp
    · simp only [hnk, ↓reduceIte]
      have : {ℓ : Fin k → ℕ | ValidLengths ε ℓ ∧ ∑ a, ℓ a = n} = ∅ := by
        ext ℓ; simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false, not_and]
        intro hℓ
        have h1 : ∀ a, ℓ a = 1 := fun a => by simpa [hall0 a] using hℓ a
        simp [h1, Ne.symm hnk]
      simp [this]
  · simp only [hm0, ↓reduceIte]
    by_cases hmin : k + m ≤ n
    · have hk1 : k + 1 ≤ n := by omega
      simp only [hk1, ↓reduceIte]
      let e : Fin m ≃ {a : Fin k // a ∈ F} := (Fintype.equivFinOfCardEq (by simp [hm_card])).symm
      have hbase_sum : ∑ a : Fin k, baseLen ε a = k + m := by
        have hpt : ∀ a : Fin k, baseLen ε a = 1 + if ε a ≠ .zero then 1 else 0 := by
          intro a; dsimp [baseLen]; split_ifs <;> simp_all
        rw [Finset.sum_congr rfl fun a _ => hpt a, Finset.sum_add_distrib, Finset.sum_boole]
        simp [m, numFlex]
      have hbij : {ℓ : Fin k → ℕ | ValidLengths ε ℓ ∧ ∑ a, ℓ a = n}.ncard =
          {f : Fin m → ℕ | ∑ i, f i = n - (k + m)}.ncard := by
        refine Set.ncard_congr (fun ℓ _ i => ℓ (e i).1 - 2) ?_ ?_ ?_
        · rintro ℓ ⟨hℓ, hsum⟩
          simp only [Set.mem_ofPred]
          have hsumF : ∑ i : Fin m, (ℓ (e i).1 - 2) = ∑ a ∈ F, (ℓ a - 2) := by
            rw [← Finset.sum_coe_sort F (fun a => ℓ a - 2)]
            exact Equiv.sum_comp e (fun x => ℓ x.1 - 2)
          rw [hsumF]
          have hpt : ∀ a : Fin k, ℓ a = baseLen ε a + if a ∈ F then ℓ a - 2 else 0 := by
            intro a
            have ha := hℓ a
            by_cases hz : ε a = .zero
            · have hn : a ∉ F := by simp [F, hz]
              rw [if_pos hz] at ha; simp only [baseLen, hz, hn, ↓reduceIte, ha]
            · simp [F, baseLen, hz] at ha ⊢; omega
          have hs : ∑ a : Fin k, ℓ a = (∑ a, baseLen ε a) + ∑ a ∈ F, (ℓ a - 2) := by
            conv_lhs => rw [Finset.sum_congr rfl fun a _ => hpt a]
            rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
          omega
        · intro ℓ₁ ℓ₂ h1 h2 heq
          have hℓ₁ := h1.1; have hℓ₂ := h2.1
          funext a
          by_cases hz : ε a = .zero
          · have h1 : ℓ₁ a = 1 := by simpa [hz] using hℓ₁ a
            have h2 : ℓ₂ a = 1 := by simpa [hz] using hℓ₂ a
            omega
          · have haF : a ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hz⟩
            have h1 : 2 ≤ ℓ₁ a := by simpa [hz] using hℓ₁ a
            have h2 : 2 ≤ ℓ₂ a := by simpa [hz] using hℓ₂ a
            have hi := congrFun heq (e.symm ⟨a, haF⟩)
            simp only [Equiv.apply_symm_apply] at hi; omega
        · intro f hf
          let ℓ : Fin k → ℕ := fun a =>
            if h : a ∈ F then 2 + f (e.symm ⟨a, h⟩) else 1
          refine ⟨ℓ, ⟨?_, ?_⟩, ?_⟩
          · intro a
            by_cases hz : ε a = .zero
            · have hnF : a ∉ F := by simp [F, hz]
              simp [ℓ, hz, hnF]
            · have haF : a ∈ F := by simp [F, hz]
              simp [ℓ, hz, haF]
          · have hpt : ∀ a : Fin k, ℓ a = baseLen ε a +
                if h : a ∈ F then f (e.symm ⟨a, h⟩) else 0 := by
              intro a; by_cases hz : ε a = .zero <;> simp [ℓ, baseLen, F, hz]
            rw [Finset.sum_congr rfl fun a _ => hpt a, Finset.sum_add_distrib, hbase_sum]
            have hsf : (∑ a : Fin k, if h : a ∈ F then f (e.symm ⟨a, h⟩) else 0) =
                ∑ i : Fin m, f i := by
              have h1 : (∑ a : Fin k, if h : a ∈ F then f (e.symm ⟨a, h⟩) else 0) =
                  ∑ x : {a : Fin k // a ∈ F}, f (e.symm x) := by
                rw [Finset.sum_coe_sort_eq_attach, ← Finset.sum_subset (Finset.subset_univ F)]
                · rw [← Finset.sum_attach F (fun a => if h : a ∈ F then f (e.symm ⟨a, h⟩) else 0)]
                  exact Finset.sum_congr rfl fun x _ => dif_pos x.2
                · intro a _ ha; exact dif_neg ha
              rw [h1]
              exact Equiv.sum_comp e.symm f
            rw [hsf, show ∑ i, f i = n - (k + m) from hf]; omega
          · funext i; simp [ℓ, (e i).2]
      rw [hbij, card_nat_tuples_sum m (n - (k + m)), if_neg hm0,
        show n - (k + m) + m - 1 = n - k - 1 by omega]
    · have hemp : {ℓ : Fin k → ℕ | ValidLengths ε ℓ ∧ ∑ a, ℓ a = n} = ∅ := by
        ext ℓ; simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false, not_and]
        intro hℓ hsum
        have hge : ∀ a : Fin k, baseLen ε a ≤ ℓ a := fun a => by
          have := hℓ a; dsimp [baseLen]; split_ifs at this ⊢ <;> omega
        have h1 : ∑ a, baseLen ε a ≤ ∑ a, ℓ a := Finset.sum_le_sum fun a _ => hge a
        have h2 : ∑ a : Fin k, baseLen ε a = k + m := by
          have hpt : ∀ a : Fin k, baseLen ε a = 1 + if a ∈ F then 1 else 0 := by
            intro a; dsimp only [baseLen]
            by_cases h : ε a = .zero
            · have hn : a ∉ F := by simp [F, h]
              rw [if_pos h, if_neg hn]
            · have hm : a ∈ F := by simp [F, h]
              rw [if_neg h, if_pos hm]
          rw [Finset.sum_congr rfl fun a _ => hpt a, Finset.sum_add_distrib]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
            Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id, hm_card]
        omega
      rw [hemp, Set.ncard_empty]
      split_ifs with hk1
      · symm; exact Nat.choose_eq_zero_of_lt (by omega)
      · rfl

/-- Number `c^{(r)}_{k, m}` of bond-free ternary-signed templates `(S, ε)` of size `k` having
`templatePI S ε = r` and `numFlex ε = m`. -/
noncomputable def templateCount (r k m : ℕ) : ℕ :=
  {p : List (Fin k) × (Fin k → BlockSign) |
    IsLeximin p.1 ∧ IsBondFree p.1 p.2 ∧ templatePI p.1 p.2 = r ∧ numFlex p.2 = m}.ncard

lemma finite_templateSet (r k m : ℕ) :
    {p : List (Fin k) × (Fin k → BlockSign) |
      IsLeximin p.1 ∧ IsBondFree p.1 p.2 ∧ templatePI p.1 p.2 = r ∧ numFlex p.2 = m}.Finite :=
  ((finite_setOf_isDOW k).prod Set.finite_univ).subset fun _ h => ⟨h.1.1, Set.mem_univ _⟩

/-- Master finite stars-and-bars formula for `countLeximinWithPI n r` valid for all `r ≥ 1` and
every `n : ℕ`. -/
theorem countLeximinWithPI_eq_sum (n : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    countLeximinWithPI n r =
      ∑ k ∈ Finset.Icc 1 (3 * r - 2),
        ((if n = k then templateCount r k 0 else 0) +
         ∑ m ∈ Finset.Icc 1 k,
           if k + 1 ≤ n then templateCount r k m * Nat.choose (n - k - 1) (m - 1) else 0) := by
  by_cases hn0 : n = 0
  · subst hn0
    have h0 : countLeximinWithPI 0 r = 0 := by
      have : {w : List (Fin 0) | IsLeximin w ∧ patternRecurrenceIndex w = r} = ∅ := by
        ext w; simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false, not_and]
        intro hw
        have : w = [] := List.eq_nil_of_length_eq_zero hw.1.length_eq
        rw [this, pi_nil]; omega
      simp [countLeximinWithPI, this]
    rw [h0]; symm
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    simp only [show 0 ≠ k by omega, ↓reduceIte, zero_add]
    exact Finset.sum_eq_zero fun m _ => by simp
  -- Use `leximin_factorization_equiv n` + `patternRecurrenceIndex_inflateFin` + `template_size_le`.
  have hcard_fac : countLeximinWithPI n r =
      {F : FactoredLeximin n | templatePI F.2.1.S F.2.1.ε = r}.ncard := by
    rw [countLeximinWithPI]
    symm
    refine Set.ncard_congr (fun F _ => (factorToWord F).1) ?_ ?_ ?_
    · intro F hF
      refine ⟨(factorToWord F).2, ?_⟩
      dsimp [factorToWord]
      rw [patternRecurrenceIndex_inflateFin F.2.1.leximin.1 F.2.1.ε F.2.2.2.1 F.2.2.2.2]
      exact hF
    · intro F₁ _ F₂ _ heq
      exact factorToWord_injective n (Subtype.ext heq)
    · rintro w ⟨hw, hpi⟩
      obtain ⟨F, hF⟩ := factorToWord_surjective n ⟨w, hw⟩
      have hfw : (factorToWord F).1 = w := congrArg Subtype.val hF
      refine ⟨F, ?_, hfw⟩
      simp only [Set.mem_ofPred,
        ← patternRecurrenceIndex_inflateFin F.2.1.leximin.1 F.2.1.ε F.2.2.2.1 F.2.2.2.2]
      change patternRecurrenceIndex (factorToWord F).1 = r; rwa [hfw]
  rw [hcard_fac]
  -- Partition `FactoredLeximin n` by `k ∈ Icc 1 (3 * r - 2)`.
  let fiberK (k : ℕ) : ℕ :=
    {q : (List (Fin k) × (Fin k → BlockSign)) × (Fin k → ℕ) |
      IsLeximin q.1.1 ∧ IsBondFree q.1.1 q.1.2 ∧ templatePI q.1.1 q.1.2 = r ∧
      ValidLengths q.1.2 q.2 ∧ ∑ a, q.2 a = n}.ncard
  have hsplit_k : {F : FactoredLeximin n | templatePI F.2.1.S F.2.1.ε = r}.ncard =
      ∑ k ∈ Finset.Icc 1 (3 * r - 2), fiberK k := by
    have hfin_all : {F : FactoredLeximin n | templatePI F.2.1.S F.2.1.ε = r}.Finite := by
      refine Set.Finite.of_finite_image ((finite_setOf_isLeximin_pi n r).subset ?_)
        (fun F₁ _ F₂ _ h => factorToWord_injective n (Subtype.ext h))
      intro w hw; obtain ⟨F, hF, rfl⟩ := hw
      refine ⟨(factorToWord F).2, ?_⟩
      change patternRecurrenceIndex (inflateFin _ _ _ _) = r
      rwa [patternRecurrenceIndex_inflateFin F.2.1.leximin.1 F.2.1.ε F.2.2.2.1 F.2.2.2.2]
    -- Convert to Finset and sum fiberwise over `F.1.1 ∈ Icc 1 (3 * r - 2)`.
    set SF := hfin_all.toFinset
    have hmaps : ∀ F ∈ SF, F.1.1 ∈ Finset.Icc 1 (3 * r - 2) := by
      intro F hF
      have hpi : templatePI F.2.1.S F.2.1.ε = r := (Set.Finite.mem_toFinset hfin_all).mp hF
      have hk1 : 1 ≤ F.1.1 := by
        by_contra h0; have hk0 : F.1.1 = 0 := by omega
        rcases F with ⟨⟨fk, _⟩, ft, fℓ, _, hsum⟩; dsimp only at hk0; subst hk0; simp at hsum; omega
      exact Finset.mem_Icc.mpr ⟨hk1, template_size_le hr F.2.1 hpi⟩
    rw [Set.ncard_eq_toFinset_card _ hfin_all, Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun k hk => ?_
    by_cases hkn : k ≤ n
    · rw [← Set.ncard_coe_finset]
      refine Set.ncard_congr
        (fun (F : FactoredLeximin n) hF =>
          if h : F.1.1 = k then
            h ▸ ((F.2.1.S, F.2.1.ε), F.2.2.1)
          else (([], fun _ => .zero), fun _ => 0)) ?_ ?_ ?_
      · intro F hF
        simp only [Finset.mem_coe, Finset.mem_filter] at hF
        obtain ⟨hFm, hfk⟩ := hF
        have hpi : templatePI F.2.1.S F.2.1.ε = r := (Set.Finite.mem_toFinset hfin_all).mp hFm
        rcases F with ⟨⟨kf, hkf⟩, tf, ℓf, hℓf, hsf⟩
        simp only at hfk hpi; subst hfk
        simp only [↓reduceDIte, Set.mem_ofPred]
        exact ⟨tf.leximin, tf.bondFree, hpi, hℓf, hsf⟩
      · intro F₁ F₂ h₁ h₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
        rcases F₁ with ⟨⟨k₁, hk₁⟩, ⟨S₁, ε₁, hl₁, hb₁⟩, ℓ₁, hv₁, hs₁⟩
        rcases F₂ with ⟨⟨k₂, hk₂⟩, ⟨S₂, ε₂, hl₂, hb₂⟩, ℓ₂, hv₂, hs₂⟩
        obtain ⟨_, rfl⟩ := h₁; obtain ⟨_, h2k⟩ := h₂
        simp only at h2k; subst h2k
        simp only [↓reduceDIte, Prod.mk.injEq] at heq
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq; rfl
      · rintro ⟨⟨S, ε⟩, ℓ⟩ ⟨hl, hb, hpi, hv, hs⟩
        let F : FactoredLeximin n := ⟨⟨k, Nat.lt_succ_of_le hkn⟩, ⟨S, ε, hl, hb⟩, ℓ, hv, hs⟩
        refine ⟨F, ?_, by simp [F]⟩
        exact Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset hfin_all).mpr hpi, rfl⟩
    · have h1 : (SF.filter (fun F => F.1.1 = k)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro F _; have := F.1.2; omega
      have h2 : fiberK k = 0 := by
        have : {q : (List (Fin k) × (Fin k → BlockSign)) × (Fin k → ℕ) |
            IsLeximin q.1.1 ∧ IsBondFree q.1.1 q.1.2 ∧ templatePI q.1.1 q.1.2 = r ∧
            ValidLengths q.1.2 q.2 ∧ ∑ a, q.2 a = n} = ∅ := by
          ext q; simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
          rintro ⟨_, _, _, hv, hs⟩
          have : k ≤ ∑ a : Fin k, q.2 a := by
            have := Finset.sum_le_sum (s := Finset.univ) fun a _ => hv.pos a
            simpa using this
          omega
        simp [fiberK, this]
      rw [h1, h2]
  rw [hsplit_k]
  refine Finset.sum_congr rfl fun k hk => ?_
  -- Evaluate `fiberK k` by grouping templates `(S, ε)` according to `m = numFlex ε ∈ [0, k]`.
  have hfin_len : {ℓ : Fin k → ℕ | ∑ a, ℓ a = n}.Finite := by
    refine (Set.finite_range fun g : Fin k → Fin (n + 1) => fun a => (g a).1).subset ?_
    intro ℓ hℓ
    refine ⟨fun a => ⟨ℓ a, Nat.lt_succ_of_le
      (hℓ ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))⟩, rfl⟩
  have hfin_q : {q : (List (Fin k) × (Fin k → BlockSign)) × (Fin k → ℕ) |
      IsLeximin q.1.1 ∧ IsBondFree q.1.1 q.1.2 ∧ templatePI q.1.1 q.1.2 = r ∧
      ValidLengths q.1.2 q.2 ∧ ∑ a, q.2 a = n}.Finite :=
    (((finite_setOf_isDOW k).prod Set.finite_univ).prod hfin_len).subset
      fun _ h => ⟨⟨h.1.1, Set.mem_univ _⟩, h.2.2.2.2⟩
  have hfin_p : {p : List (Fin k) × (Fin k → BlockSign) |
      IsLeximin p.1 ∧ IsBondFree p.1 p.2 ∧ templatePI p.1 p.2 = r}.Finite :=
    ((finite_setOf_isDOW k).prod Set.finite_univ).subset fun _ h => ⟨h.1.1, Set.mem_univ _⟩
  set QF := hfin_q.toFinset
  set PF := hfin_p.toFinset
  have hfk : fiberK k = ∑ p ∈ PF,
      (if numFlex p.2 = 0 then (if n = k then 1 else 0)
       else if k + 1 ≤ n then Nat.choose (n - k - 1) (numFlex p.2 - 1) else 0) := by
    dsimp only [fiberK]
    rw [Set.ncard_eq_toFinset_card _ hfin_q,
      Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := PF)
        (fun q hq => by
          have h := (Set.Finite.mem_toFinset hfin_q).mp hq
          exact (Set.Finite.mem_toFinset hfin_p).mpr ⟨h.1, h.2.1, h.2.2.1⟩)]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← card_validLengths p.2, ← Set.ncard_coe_finset]
    have hp' := (Set.Finite.mem_toFinset hfin_p).mp hp
    refine Set.ncard_congr (fun q _ => q.2) ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset] at hq
      rw [← hq.2]; exact ⟨hq.1.2.2.2.1, hq.1.2.2.2.2⟩
    · intro q₁ q₂ h₁ h₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
      exact Prod.ext (h₁.2.trans h₂.2.symm) heq
    · intro ℓ ⟨hv, hs⟩
      refine ⟨(p, ℓ), ?_, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨(Set.Finite.mem_toFinset hfin_q).mpr ⟨hp'.1, hp'.2.1, hp'.2.2, hv, hs⟩, rfl⟩
  rw [hfk, ← Finset.sum_fiberwise_of_maps_to (g := fun p => numFlex p.2)
    (t := Finset.range (k + 1)) (fun p _ => Finset.mem_range.mpr (Nat.lt_succ_of_le
      (le_trans (Finset.card_le_univ _) (by simp))))]
  have htc : ∀ m : ℕ, (PF.filter (fun p => numFlex p.2 = m)).card = templateCount r k m := by
    intro m
    rw [templateCount, Set.ncard_eq_toFinset_card _ (finite_templateSet r k m)]
    congr 1; ext p
    simp only [PF, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred, and_assoc]
  have hrange : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
    ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp)]
  congr 1
  · have h0 : ∑ p ∈ PF.filter (fun p => numFlex p.2 = 0),
        (if numFlex p.2 = 0 then if n = k then 1 else 0
         else if k + 1 ≤ n then Nat.choose (n - k - 1) (numFlex p.2 - 1) else 0) =
        ∑ _ ∈ PF.filter (fun p => numFlex p.2 = 0), (if n = k then 1 else 0) :=
      Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]; simp
    rw [h0, Finset.sum_const, htc 0, smul_eq_mul]; split_ifs <;> simp
  · refine Finset.sum_congr rfl fun m hm => ?_
    have hm1 : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
    have hm_eq : ∑ p ∈ PF.filter (fun p => numFlex p.2 = m),
        (if numFlex p.2 = 0 then if n = k then 1 else 0
         else if k + 1 ≤ n then Nat.choose (n - k - 1) (numFlex p.2 - 1) else 0) =
        ∑ _ ∈ PF.filter (fun p => numFlex p.2 = m),
          (if k + 1 ≤ n then Nat.choose (n - k - 1) (m - 1) else 0) :=
      Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2, if_neg hm1]
    rw [hm_eq, Finset.sum_const, htc m, smul_eq_mul]; split_ifs <;> simp

/-- Falling-binomial polynomial `choose(X - shift, d) ∈ ℚ[X]`. -/
noncomputable def choosePoly (d shift : ℕ) : ℚ[X] :=
  C ((d.factorial : ℚ)⁻¹) * ∏ i ∈ Finset.range d, (X - C ((shift + i : ℕ) : ℚ))

lemma choosePoly_eval_nat (d shift n : ℕ) (hn : shift ≤ n) :
    (choosePoly d shift).eval (n : ℚ) = (Nat.choose (n - shift) d : ℚ) := by
  simp only [choosePoly, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  have hdesc : ∀ (m d : ℕ), (∏ i ∈ Finset.range d, ((m : ℚ) - (i : ℚ))) =
      (d.factorial : ℚ) * (m.choose d : ℚ) := by
    intro m d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Finset.prod_range_succ, ih]
      by_cases hdm : d ≤ m
      · have hrec : (d + 1) * m.choose (d + 1) = (m - d) * m.choose d := by
          have hsub := Nat.choose_succ_right_eq m d
          linarith
        have hcq : (((d + 1) * m.choose (d + 1) : ℕ) : ℚ) =
            (((m - d) * m.choose d : ℕ) : ℚ) := congrArg Nat.cast hrec
        simp only [Nat.cast_mul, Nat.cast_sub hdm] at hcq
        rw [Nat.factorial_succ, Nat.cast_mul]
        calc (d.factorial : ℚ) * (m.choose d : ℚ) * ((m : ℚ) - (d : ℚ))
            = (d.factorial : ℚ) * (((m : ℚ) - (d : ℚ)) * (m.choose d : ℚ)) := by ring
          _ = (d.factorial : ℚ) * (((d + 1 : ℕ) : ℚ) * (m.choose (d + 1) : ℚ)) := by
              rw [← hcq]
          _ = (((d + 1 : ℕ) : ℚ) * (d.factorial : ℚ)) * (m.choose (d + 1) : ℚ) := by ring
      · rw [Nat.choose_eq_zero_of_lt (by omega : m < d + 1),
          Nat.choose_eq_zero_of_lt (by omega : m < d)]
        simp
  have hprod : (∏ i ∈ Finset.range d, ((n : ℚ) - ((shift + i : ℕ) : ℚ))) =
      ∏ i ∈ Finset.range d, (((n - shift : ℕ) : ℚ) - (i : ℚ)) :=
    Finset.prod_congr rfl fun i _ => by rw [Nat.cast_sub hn, Nat.cast_add]; ring
  have hne : (d.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  rw [hprod, hdesc, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

lemma choosePoly_natDegree_and_leading (d shift : ℕ) :
    (choosePoly d shift).natDegree = d ∧
    (choosePoly d shift).leadingCoeff = ((d.factorial : ℚ)⁻¹) := by
  have hmonic : (∏ i ∈ Finset.range d, (X - C ((shift + i : ℕ) : ℚ))).Monic :=
    monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hdeg : (∏ i ∈ Finset.range d, (X - C ((shift + i : ℕ) : ℚ))).natDegree = d := by
    rw [natDegree_prod _ _ fun i _ => (monic_X_sub_C _).ne_zero]
    rw [Finset.sum_congr rfl fun i _ => natDegree_X_sub_C _]
    simp
  have hcne : ((d.factorial : ℚ)⁻¹) ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))
  refine ⟨?_, ?_⟩
  · rw [choosePoly, natDegree_C_mul hcne, hdeg]
  · rw [choosePoly, leadingCoeff_mul, leadingCoeff_C, hmonic.leadingCoeff, mul_one]

/-- The exact asymptotic/eventual counting polynomial `P_r ∈ ℚ[X]` for leximin DOWs with fixed
pattern recurrence index `r ≥ 1`. -/
noncomputable def piPoly (r : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.Icc 1 (3 * r - 2),
    ∑ m ∈ Finset.Icc 1 k,
      C (templateCount r k m : ℚ) * choosePoly (m - 1) (k + 1)

theorem countLeximinWithPI_eq_piPoly {r n : ℕ} (hr : 1 ≤ r) (hn : 3 * r - 1 ≤ n) :
    (countLeximinWithPI n r : ℚ) = (piPoly r).eval (n : ℚ) := by
  rw [countLeximinWithPI_eq_sum n hr, piPoly, eval_finsetSum]
  push_cast
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_bd := Finset.mem_Icc.mp hk
  have hnk : n ≠ k := by omega
  have hk1 : k + 1 ≤ n := by omega
  simp only [hnk, ↓reduceIte, zero_add, hk1, eval_finsetSum, eval_mul, eval_C]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [choosePoly_eval_nat (m - 1) (k + 1) n hk1, show n - k - 1 = n - (k + 1) by omega]

/-! ### Separated-chord lower bound and extremal `(3 * r - 2)`-block template family -/

/-- Separated-chord lower bound: if `w` is a general DOW containing `r` symbols `y 0, ...,
  y (r - 1)`
with `secondPos w (y i) < firstPos w (y (i + 1))`, then `r ≤ patternRecurrenceIndex w`. -/
theorem pi_ge_of_separated_chords {α : Type*} [DecidableEq α] :
    ∀ (r : ℕ) {w : List α}, IsGenDOW w →
      ∀ y : Fin r → α, (∀ i, w.count (y i) = 2) →
        (∀ (i : ℕ) (hi : i + 1 < r),
          secondPos w (y ⟨i, Nat.lt_of_succ_lt hi⟩) < firstPos w (y ⟨i + 1, hi⟩)) →
        r ≤ patternRecurrenceIndex w
  | 0, _, _, _, _, _ => Nat.zero_le _
  | r + 1, w, hw, y, hcnt, hsep => by
    have hmono : ∀ i j : Fin (r + 1), i < j → secondPos w (y i) < firstPos w (y j) := by
      intro ⟨i, hi⟩ ⟨j, hj⟩ hij
      simp only [Fin.lt_def] at hij
      induction hij with
      | refl => exact hsep i hj
      | @step m him ih =>
        have hm : m < r + 1 := Nat.lt_of_succ_lt hj
        exact lt_trans (ih hm)
          (lt_trans (count_two_positions (hcnt ⟨m, hm⟩)).1 (hsep m hj))
    have hself := reducesIn_self_pi hw
    generalize hpi_w : patternRecurrenceIndex w = tw at hself
    cases hself with
    | zero => exfalso; have := hcnt 0; simp at this
    | succ hr hrest =>
      rename_i t w₁
      obtain ⟨hgw₁, _, u, p, v, q, z, hp, _, hq, hwq, hw₁, hmem, hnmem⟩ :=
        reduces_count_and_nodup hw hr
      have hpq : ∀ c, c ∈ q ↔ c ∈ p := fun c => by rcases hq with rfl | rfl <;> simp
      -- Every `y i ∈ p` satisfies `firstPos w (y i) < (u ++ p).length ≤ secondPos w (y i)`.
      have hcut : ∀ i : Fin (r + 1), y i ∈ p →
          firstPos w (y i) < (u ++ p).length ∧ (u ++ p).length ≤ secondPos w (y i) := by
        intro i hyi
        obtain ⟨j₁, hj₁, hgj₁⟩ := List.getElem_of_mem hyi
        obtain ⟨j₂, hj₂, hgj₂⟩ := List.getElem_of_mem ((hpq (y i)).mpr hyi)
        have h1 : u.length + j₁ < w.length := by rw [hwq]; simp; omega
        have h2 : (u ++ p ++ v).length + j₂ < w.length := by rw [hwq]; simp; omega
        have hwg1 : w[u.length + j₁] = y i := by
          simp only [hwq, List.append_assoc]
          rw [List.getElem_append_right (by omega), List.getElem_append_left (by simp [hj₁])]
          simpa using hgj₁
        have hwg2 : w[(u ++ p ++ v).length + j₂] = y i := by
          simp only [hwq, show u ++ p ++ v ++ q ++ z = (u ++ p ++ v) ++ (q ++ z) by
            simp [List.append_assoc]]
          rw [List.getElem_append_right (by omega), List.getElem_append_left (by simp [hj₂])]
          simpa using hgj₂
        obtain ⟨hf, hs⟩ := eq_first_and_second_pos (hcnt i) (by simp; omega) h1 h2 hwg1 hwg2
        exact ⟨by simp; omega, by simp at hs ⊢; omega⟩
      -- Hence at most one `i : Fin (r + 1)` has `y i ∈ p`!
      have hatmost : ∀ i j : Fin (r + 1), y i ∈ p → y j ∈ p → i = j := by
        intro i j hi hj
        rcases lt_trichotomy i j with h | h | h
        · have := hmono i j h; have := hcut i hi; have := hcut j hj; omega
        · exact h
        · have := hmono j i h; have := hcut i hi; have := hcut j hj; omega
      let del : Fin (r + 1) :=
        if hex : ∃ i : Fin (r + 1), y i ∈ p then Classical.choose hex else 0
      let y' : Fin r → α := fun i => y (del.succAbove i)
      have hy'_not : ∀ i : Fin r, y' i ∉ p := by
        intro i hm
        have hex : ∃ j, y j ∈ p := ⟨del.succAbove i, hm⟩
        have hdel : del = Classical.choose hex := dif_pos hex
        have heq := hatmost (del.succAbove i) (Classical.choose hex) hm (Classical.choose_spec hex)
        exact Fin.succAbove_ne del i (heq.trans hdel.symm)
      have hy'_cnt : ∀ i : Fin r, w₁.count (y' i) = 2 := fun i => by
        rw [hnmem _ (hy'_not i)]; exact hcnt _
      -- Project positions from `w₁ = u ++ v ++ z` back to `w = u ++ p ++ v ++ q ++ z`
      -- monotonically.
      let lift : ℕ → ℕ := fun pos =>
        if pos < u.length then pos
        else if pos < u.length + v.length then pos + p.length
        else pos + 2 * p.length
      have hqlen : q.length = p.length := by rcases hq with rfl | rfl <;> simp
      have hlift_mono : StrictMono lift := fun a b hab => by dsimp [lift]; split_ifs <;> omega
      have hlift_lt : ∀ pos, pos < w₁.length → lift pos < w.length := by
        intro pos hpos; rw [hw₁] at hpos; rw [hwq]
        simp only [List.length_append, hqlen] at hpos ⊢; dsimp [lift]; split_ifs <;> omega
      have hlift_get : ∀ pos (hpos : pos < w₁.length),
          w[lift pos]'(hlift_lt pos hpos) = w₁[pos] := by
        intro pos hpos
        have hl1 : pos < u.length + v.length + z.length := by simp [hw₁] at hpos; omega
        dsimp only [lift]
        split_ifs with h1 h2
        · simp only [hwq, hw₁, List.append_assoc]
          rw [List.getElem_append_left h1, List.getElem_append_left h1]
        · have h1' : w₁[pos] = v[pos - u.length]'(by omega) := by
            simp only [hw₁, List.append_assoc]
            rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
          have h2' : w[pos + p.length]'(by rw [hwq]; simp [hqlen]; omega) =
              v[pos - u.length]'(by omega) := by
            have heq' : w = (u ++ p) ++ (v ++ (q ++ z)) := by simp [hwq, List.append_assoc]
            simp only [heq']
            rw [List.getElem_append_right (by simp; omega),
              List.getElem_append_left (by simp; omega)]
            congr 1; simp; omega
          rw [h1', h2']
        · have h1' : w₁[pos] = z[pos - (u.length + v.length)]'(by omega) := by
            simp only [hw₁]; rw [List.getElem_append_right (by simp; omega)]; simp
          have h2' : w[pos + 2 * p.length]'(by rw [hwq]; simp [hqlen]; omega) =
              z[pos - (u.length + v.length)]'(by omega) := by
            simp only [hwq]; rw [List.getElem_append_right (by simp [hqlen]; omega)]
            congr 1; simp [hqlen]; omega
          rw [h1', h2']
      have hy'_pos : ∀ i : Fin r,
          firstPos w (y' i) = lift (firstPos w₁ (y' i)) ∧
          secondPos w (y' i) = lift (secondPos w₁ (y' i)) := by
        intro i
        have hc := count_two_positions (hy'_cnt i)
        exact eq_first_and_second_pos (hcnt _) (hlift_mono hc.1)
          (hlift_lt _ hc.2.1) (hlift_lt _ hc.2.2.1)
          (by rw [hlift_get _ hc.2.1]; exact hc.2.2.2.1)
          (by rw [hlift_get _ hc.2.2.1]; exact hc.2.2.2.2.1)
      have hy'_sep : ∀ (i : ℕ) (hi : i + 1 < r),
          secondPos w₁ (y' ⟨i, Nat.lt_of_succ_lt hi⟩) < firstPos w₁ (y' ⟨i + 1, hi⟩) := by
        intro i hi
        have hlt := hmono (del.succAbove ⟨i, Nat.lt_of_succ_lt hi⟩)
          (del.succAbove ⟨i + 1, hi⟩) (Fin.strictMono_succAbove del (by simp [Fin.lt_def]))
        change secondPos w (y' _) < firstPos w (y' _) at hlt
        rw [(hy'_pos _).2, (hy'_pos _).1] at hlt
        by_contra hge
        have : lift (firstPos w₁ (y' ⟨i + 1, hi⟩)) ≤
            lift (secondPos w₁ (y' ⟨i, Nat.lt_of_succ_lt hi⟩)) := hlift_mono.monotone (by omega)
        omega
      have hih := pi_ge_of_separated_chords r hgw₁ y' hy'_cnt hy'_sep
      have hle := pi_le_of_reducesIn hrest
      omega

/-- Explicit extremal `(3 * m + 1)`-symbol skeleton `W_{m+1}` (corresponding to `r = m + 1`):
`[0] ++ [1, 2, 1, 3] ++ [4, 5, 4, 6] ++ ... ++ [3m-2, 3m-1, 3m-2, 3m] ++ [0, 2, 3, 5, 6, ..., 3m]`.
Deleting the `m` jumper blocks `3j + 1` (`0 ≤ j < m`) leaves a single repeat, while the `m`
jumpers plus the final backbone symbol `3m` form `m + 1` pairwise separated chords. -/
private def extremalLeft (m : ℕ) : List (Fin (3 * m + 1)) :=
  ⟨0, by omega⟩ :: (List.finRange m).flatMap fun j =>
    [⟨3 * j.1 + 1, by omega⟩, ⟨3 * j.1 + 2, by omega⟩,
     ⟨3 * j.1 + 1, by omega⟩, ⟨3 * j.1 + 3, by omega⟩]

/-- Right half `[0, 2, 3, 5, 6, ..., 3m]` of the extremal skeleton `W_{m+1}`. -/
private def extremalRight (m : ℕ) : List (Fin (3 * m + 1)) :=
  ⟨0, by omega⟩ :: (List.finRange m).flatMap fun j =>
    [⟨3 * j.1 + 2, by omega⟩, ⟨3 * j.1 + 3, by omega⟩]

/-- Full extremal skeleton `W_{m+1}` of size `3 * m + 1 = 3 * (m + 1) - 2`. -/
private def extremalSkeleton (m : ℕ) : List (Fin (3 * m + 1)) :=
  extremalLeft m ++ extremalRight m

private lemma extremalLeft_getElem (m : ℕ) :
    (extremalLeft m).length = 4 * m + 1 ∧
    (extremalLeft m)[0]'(by
      simp [extremalLeft, List.length_flatMap]) = ⟨0, by omega⟩ ∧
    ∀ j : Fin m,
      ∃ h : 4 * j.1 + 4 < (extremalLeft m).length,
        (extremalLeft m)[4 * j.1 + 1] = ⟨3 * j.1 + 1, by omega⟩ ∧
        (extremalLeft m)[4 * j.1 + 2] = ⟨3 * j.1 + 2, by omega⟩ ∧
        (extremalLeft m)[4 * j.1 + 3] = ⟨3 * j.1 + 1, by omega⟩ ∧
        (extremalLeft m)[4 * j.1 + 4] = ⟨3 * j.1 + 3, by omega⟩ := by
  have hlen : (extremalLeft m).length = 4 * m + 1 := by
    simp [extremalLeft, List.length_flatMap]; omega
  refine ⟨hlen, by simp [extremalLeft], fun j => ⟨by omega, ?_⟩⟩
  have hsplit : List.finRange m =
      (List.finRange m).take j.1 ++ [j] ++ (List.finRange m).drop (j.1 + 1) := by
    conv_lhs => rw [← List.take_append_drop j.1 (List.finRange m),
      List.drop_eq_getElem_cons (by simp [j.2])]
    simp [List.append_assoc]
  let f : Fin m → List (Fin (3 * m + 1)) := fun i =>
    [⟨3 * i.1 + 1, by omega⟩, ⟨3 * i.1 + 2, by omega⟩,
     ⟨3 * i.1 + 1, by omega⟩, ⟨3 * i.1 + 3, by omega⟩]
  have hpre : (((List.finRange m).take j.1).flatMap f).length = 4 * j.1 := by
    simp [f, List.length_flatMap]; omega
  have hget : ∀ d (hd : d < 4),
    (extremalLeft m)[4 * j.1 + 1 + d]'(by omega) = (f j)[d]'(by simp [f]; omega) := by
    intro d hd
    have hel : extremalLeft m = ⟨0, by omega⟩ ::
        (((List.finRange m).take j.1).flatMap f ++ (f j ++
          ((List.finRange m).drop (j.1 + 1)).flatMap f)) := by
      conv_lhs => unfold extremalLeft; rw [hsplit]
      simp [f, List.flatMap_append, List.append_assoc]
    simp only [hel, show 4 * j.1 + 1 + d = (4 * j.1 + d) + 1 by omega, List.getElem_cons_succ]
    rw [List.getElem_append_right (by omega), List.getElem_append_left (by simp [f, hpre, hd])]
    simp [hpre]
  exact ⟨hget 0 (by omega), hget 1 (by omega), hget 2 (by omega), hget 3 (by omega)⟩

private lemma extremalRight_getElem (m : ℕ) :
    (extremalRight m).length = 2 * m + 1 ∧
    (extremalRight m)[0]'(by
      simp [extremalRight, List.length_flatMap]) = ⟨0, by omega⟩ ∧
    ∀ j : Fin m,
      ∃ h : 2 * j.1 + 2 < (extremalRight m).length,
        (extremalRight m)[2 * j.1 + 1] = ⟨3 * j.1 + 2, by omega⟩ ∧
        (extremalRight m)[2 * j.1 + 2] = ⟨3 * j.1 + 3, by omega⟩ := by
  have hlen : (extremalRight m).length = 2 * m + 1 := by
    simp [extremalRight, List.length_flatMap]; omega
  refine ⟨hlen, by simp [extremalRight], fun j => ⟨by omega, ?_⟩⟩
  have hsplit : List.finRange m =
      (List.finRange m).take j.1 ++ [j] ++ (List.finRange m).drop (j.1 + 1) := by
    conv_lhs => rw [← List.take_append_drop j.1 (List.finRange m),
      List.drop_eq_getElem_cons (by simp [j.2])]
    simp [List.append_assoc]
  let g : Fin m → List (Fin (3 * m + 1)) := fun i =>
    [⟨3 * i.1 + 2, by omega⟩, ⟨3 * i.1 + 3, by omega⟩]
  have hpre : (((List.finRange m).take j.1).flatMap g).length = 2 * j.1 := by
    simp [g, List.length_flatMap]; omega
  have hget : ∀ d (hd : d < 2),
      (extremalRight m)[2 * j.1 + 1 + d]'(by omega) = (g j)[d]'(by simp [g]; omega) := by
    intro d hd
    have her : extremalRight m = ⟨0, by omega⟩ ::
        (((List.finRange m).take j.1).flatMap g ++
          (g j ++ ((List.finRange m).drop (j.1 + 1)).flatMap g)) := by
      conv_lhs => unfold extremalRight; rw [hsplit]
      simp [g, List.flatMap_append, List.append_assoc]
    simp only [her, show 2 * j.1 + 1 + d = (2 * j.1 + d) + 1 by omega, List.getElem_cons_succ]
    rw [List.getElem_append_right (by omega), List.getElem_append_left (by simp [g, hpre, hd])]
    simp [hpre]
  exact ⟨hget 0 (by omega), hget 1 (by omega)⟩

/-- For each jumper-sign assignment `δ : Fin m → Bool`, `extremalSign m δ` has every block flexible
(`pos` on all backbone symbols, `pos`/`neg` on the `m` jumper symbols `3j + 1`), yielding `2 ^ m`
distinct bond-free templates of size `3 * m + 1` with pattern recurrence index `m + 1`. -/
private def extremalSign (m : ℕ) (δ : Fin m → Bool) (a : Fin (3 * m + 1)) : BlockSign :=
  if h : a.1 % 3 = 1 then
    if δ ⟨a.1 / 3, by omega⟩ then .pos else .neg
  else .pos

private lemma extremal_isTemplate_and_pi (m : ℕ) (δ : Fin m → Bool) :
    IsLeximin (extremalSkeleton m) ∧
    IsBondFree (extremalSkeleton m) (extremalSign m δ) ∧
    templatePI (extremalSkeleton m) (extremalSign m δ) = m + 1 ∧
    numFlex (extremalSign m δ) = 3 * m + 1 := by
  set S := extremalSkeleton m
  set ε := extremalSign m δ
  obtain ⟨hLl, hL0, hLj⟩ := extremalLeft_getElem m
  obtain ⟨hRl, hR0, hRj⟩ := extremalRight_getElem m
  have hSl : S.length = 6 * m + 2 := by simp [S, extremalSkeleton, hLl, hRl]; omega
  -- Explicit `(firstPos, secondPos)` table for all `a : Fin (3 * m + 1)`.
  let fp : Fin (3 * m + 1) → ℕ := fun a =>
    if a.1 = 0 then 0
    else if a.1 % 3 = 1 then 4 * (a.1 / 3) + 1
    else if a.1 % 3 = 2 then 4 * (a.1 / 3) + 2
    else 4 * (a.1 / 3 - 1) + 4
  let sp : Fin (3 * m + 1) → ℕ := fun a =>
    if a.1 = 0 then 4 * m + 1
    else if a.1 % 3 = 1 then 4 * (a.1 / 3) + 3
    else if a.1 % 3 = 2 then (4 * m + 1) + (2 * (a.1 / 3) + 1)
    else (4 * m + 1) + (2 * (a.1 / 3 - 1) + 2)
  have hS_at : ∀ a : Fin (3 * m + 1),
      fp a < sp a ∧ sp a < S.length ∧
      (∀ (hf : fp a < S.length) (hs : sp a < S.length), S[fp a] = a ∧ S[sp a] = a) := by
    intro a
    by_cases ha0 : a.1 = 0
    · have haeq : a = ⟨0, by omega⟩ := Fin.ext ha0
      refine ⟨by simp only [fp, sp, ha0, ↓reduceIte]; omega,
        by simp only [sp, ha0, ↓reduceIte, hSl]; omega, fun _ _ => ⟨?_, ?_⟩⟩
      · simp only [S, extremalSkeleton, fp, ha0, ↓reduceIte]
        rw [List.getElem_append_left (by omega)]; exact hL0.trans haeq.symm
      · simp only [S, extremalSkeleton, sp, ha0, ↓reduceIte]
        rw [List.getElem_append_right (by omega)]; simp only [hLl, Nat.sub_self]
        exact hR0.trans haeq.symm
    · by_cases hm1 : a.1 % 3 = 1
      · let j : Fin m := ⟨a.1 / 3, by omega⟩
        obtain ⟨_, hg1, _, hg3, _⟩ := hLj j
        have haeq : a = ⟨3 * j.1 + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
        refine ⟨by simp only [fp, sp, ha0, hm1, ↓reduceIte]; omega,
          by have := a.2; simp only [sp, ha0, hm1, ↓reduceIte, hSl]; omega,
          fun _ _ => ⟨?_, ?_⟩⟩
        · simp only [S, extremalSkeleton, fp, ha0, hm1, ↓reduceIte]
          rw [List.getElem_append_left (by omega)]; exact hg1.trans haeq.symm
        · simp only [S, extremalSkeleton, sp, ha0, hm1, ↓reduceIte]
          rw [List.getElem_append_left (by omega)]; exact hg3.trans haeq.symm
      · by_cases hm2 : a.1 % 3 = 2
        · let j : Fin m := ⟨a.1 / 3, by omega⟩
          obtain ⟨_, _, hg2, _, _⟩ := hLj j
          obtain ⟨_, hr1, _⟩ := hRj j
          have haeq : a = ⟨3 * j.1 + 2, by omega⟩ := Fin.ext (by dsimp [j]; omega)
          have hjlt : a.1 / 3 < m := j.2
          have h21 : (2 : ℕ) ≠ 1 := by decide
          refine ⟨by simp only [fp, sp, ha0, hm2, h21, ↓reduceIte]; omega,
            by simp only [sp, ha0, hm2, h21, ↓reduceIte, hSl]; omega, fun _ _ => ⟨?_, ?_⟩⟩
          · simp only [S, extremalSkeleton, fp, ha0, hm2, h21, ↓reduceIte]
            rw [List.getElem_append_left (by omega)]; exact hg2.trans haeq.symm
          · simp only [S, extremalSkeleton, sp, ha0, hm2, h21, ↓reduceIte]
            rw [List.getElem_append_right (by omega)]
            simp only [hLl, Nat.add_sub_cancel_left]; exact hr1.trans haeq.symm
        · have hm0 : a.1 % 3 = 0 := by omega
          let j : Fin m := ⟨a.1 / 3 - 1, by omega⟩
          obtain ⟨_, _, _, _, hg4⟩ := hLj j
          obtain ⟨_, _, hr2⟩ := hRj j
          have haeq : a = ⟨3 * j.1 + 3, by omega⟩ := Fin.ext (by dsimp [j]; omega)
          have hjlt : a.1 / 3 - 1 < m := j.2
          have ha3 : 3 ≤ a.1 := by omega
          have hadiv : 1 ≤ a.1 / 3 := by omega
          refine ⟨by simp only [fp, sp, ha0, hm1, hm2, ↓reduceIte]; omega,
            by simp only [sp, ha0, hm1, hm2, ↓reduceIte, hSl]; omega,
            fun _ _ => ⟨?_, ?_⟩⟩
          · simp only [S, extremalSkeleton, fp, ha0, hm1, hm2, ↓reduceIte]
            rw [List.getElem_append_left (by omega)]; exact hg4.trans haeq.symm
          · simp only [S, extremalSkeleton, sp, ha0, hm1, hm2, ↓reduceIte]
            rw [List.getElem_append_right (by omega)]
            simp only [hLl, Nat.add_sub_cancel_left]; exact hr2.trans haeq.symm
  have hS_dow : IsDOW (3 * m + 1) S := by
    have hge2 : ∀ a : Fin (3 * m + 1), 2 ≤ S.count a := by
      intro a
      obtain ⟨hlt, hsp, hget⟩ := hS_at a
      have hfp : fp a < S.length := Nat.lt_trans hlt hsp
      obtain ⟨hg1, hg2⟩ := hget hfp hsp
      let I : Finset (Fin S.length) := {⟨fp a, hfp⟩, ⟨sp a, hsp⟩}
      have hcard : I.card = 2 := Finset.card_pair (by simp [Fin.ext_iff]; omega)
      have hsub : I ⊆ Finset.univ.filter (fun i : Fin S.length => S[i] = a) := by
        intro i hi
        simp only [I, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> simp [hg1, hg2]
      have hcnt : S.count a = (Finset.univ.filter (fun i : Fin S.length => S[i] = a)).card := by
        rw [List.count_eq_length_filter]
        have : S = (List.finRange S.length).map (fun i => S[i]) :=
          List.ext_getElem (by simp) fun _ _ _ => by simp
        conv_lhs => rw [this, List.filter_map, List.length_map]
        rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
        congr 1; ext i; simp
      rw [hcnt]; exact hcard ▸ Finset.card_le_card hsub
    have hsum : ∑ a : Fin (3 * m + 1), S.count a = ∑ _ : Fin (3 * m + 1), 2 := by
      rw [← length_eq_sum_count_finset Finset.univ S (fun _ _ => Finset.mem_univ _), hSl]
      simp; omega
    intro a
    by_contra hne
    have hgt : 2 < S.count a := lt_of_le_of_ne (hge2 a) (Ne.symm hne)
    have := Finset.sum_lt_sum (fun b _ => hge2 b) ⟨a, Finset.mem_univ a, hgt⟩
    omega
  have hpos_eq : ∀ a : Fin (3 * m + 1), firstPos S a = fp a ∧ secondPos S a = sp a := by
    intro a
    obtain ⟨hlt, hsp, hget⟩ := hS_at a
    have hfp : fp a < S.length := Nat.lt_trans hlt hsp
    exact eq_first_and_second_pos (hS_dow a) hlt hfp hsp (hget hfp hsp).1 (hget hfp hsp).2
  have hS_lex : IsLeximin S := by
    rw [isLeximin_iff_idxOf]
    refine ⟨hS_dow, fun a b hab => ?_⟩
    change firstPos S a < firstPos S b
    rw [(hpos_eq a).1, (hpos_eq b).1]
    simp only [Fin.lt_def] at hab
    dsimp only [fp]; split_ifs <;> omega
  have hS_bf : IsBondFree S ε := by
    rintro j ⟨hj, hfeq, hseq⟩
    set a : Fin (3 * m + 1) := ⟨j, Nat.lt_of_succ_lt hj⟩
    set b : Fin (3 * m + 1) := ⟨j + 1, hj⟩
    rw [(hpos_eq a).1, (hpos_eq b).1] at hfeq
    rw [(hpos_eq a).2, (hpos_eq b).2] at hseq
    dsimp only [fp, sp, a, b] at hfeq hseq
    rcases hseq with ⟨hs, _, _⟩ | ⟨hs, _, _⟩ <;> split_ifs at hfeq hs <;> omega
  have hflex : numFlex ε = 3 * m + 1 := by
    have : Finset.univ.filter (fun a : Fin (3 * m + 1) => ε a ≠ .zero) = Finset.univ := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ε, extremalSign]
      split_ifs <;> decide
    simp [numFlex, this]
  -- Upper bound `templatePI S ε ≤ m + 1`: delete the `m` jumper blocks `3j + 1`, then delete the
  -- remaining single repeat `(extremalRight m)` inflation!
  set ℓ := baseLen ε
  let w := inflate S ε ℓ
  have hℓ2 : ∀ a, ℓ a = 2 := by
    intro a
    have hne : ε a ≠ .zero := by
      dsimp only [ε, extremalSign]
      by_cases h : a.1 % 3 = 1
      · rw [dif_pos h]; cases δ ⟨a.1 / 3, by have := a.2; omega⟩ <;> decide
      · rw [dif_neg h]; decide
    exact if_neg hne
  let keepFrom (s : ℕ) : (Σ a : Fin (3 * m + 1), Fin (ℓ a)) → Bool :=
    fun x => decide (¬ (x.1.1 % 3 = 1 ∧ s ≤ x.1.1 / 3))
  have hred_down : ∀ s : ℕ, s ≤ m →
      ReducesIn s (w.filter (keepFrom s)) (w.filter (keepFrom 0)) := by
    intro s hs
    induction s with
    | zero => exact ReducesIn.zero _
    | succ s ih =>
      let aj : Fin (3 * m + 1) := ⟨3 * s + 1, by omega⟩
      have hf_eq : (deleteBlock S ε aj).filter (keepFrom (s + 1)) = w.filter (keepFrom s) := by
        rw [deleteBlock, List.filter_filter]
        congr 1; funext x
        have hiff' : (¬ (x.1.1 % 3 = 1 ∧ s + 1 ≤ x.1.1 / 3) ∧ x.1 ≠ aj) ↔
            ¬ (x.1.1 % 3 = 1 ∧ s ≤ x.1.1 / 3) := by
          have hajv : aj.1 = 3 * s + 1 := rfl
          rw [ne_eq, Fin.ext_iff, hajv]; omega
        apply Bool.eq_iff_iff.mpr
        simp only [keepFrom, Bool.and_eq_true, decide_eq_true_eq]
        exact hiff'
      have hstep : Reduces (w.filter (keepFrom (s + 1))) (w.filter (keepFrom s)) := by
        rcases reduces_filter (keepFrom (s + 1)) (reduces_deleteBlock hS_dow ε aj) with heq | hr'
        · exfalso
          let xj : Σ a : Fin (3 * m + 1), Fin (ℓ a) := ⟨aj, ⟨0, by rw [hℓ2]; omega⟩⟩
          have h1 : xj ∈ w.filter (keepFrom (s + 1)) := List.mem_filter.mpr
            ⟨List.count_pos_iff.mp (by rw [inflate_count hS_dow ε ℓ xj]; omega),
              decide_eq_true (by dsimp [xj, aj]; omega)⟩
          rw [hf_eq] at heq
          have hnot : xj ∉ w.filter (keepFrom s) := by
            intro hm; have := (List.mem_filter.mp hm).2
            simp only [keepFrom, decide_eq_true_eq] at this
            exact this ⟨by dsimp [xj, aj]; omega, by dsimp [xj, aj]; omega⟩
          exact hnot (heq ▸ h1)
        · rwa [hf_eq] at hr'
      exact ReducesIn.succ hstep (ih (by omega))
  have hw_top : w.filter (keepFrom m) = w :=
    List.filter_eq_self.mpr fun x _ => by simp [keepFrom]; have := x.1.2; omega
  have hw_bot : Reduces (w.filter (keepFrom 0)) [] := by
    let blk (a : Fin (3 * m + 1)) : List (Σ c : Fin (3 * m + 1), Fin (ℓ c)) :=
      (List.finRange (ℓ a)).map (Sigma.mk a)
    let half := (extremalRight m).flatMap blk
    have hne : half ≠ [] := by
      simp [half, extremalRight, blk, hℓ2]
    have hfilt_emit : ∀ i : Fin S.length,
        (emitBlock S ε ℓ i).filter (keepFrom 0) =
          if S[i].1 % 3 = 1 then [] else blk S[i] := by
      intro i
      by_cases h1 : S[i].1 % 3 = 1
      · rw [if_pos h1]
        apply List.filter_eq_nil_iff.mpr
        intro x hx
        have hc := emitBlock_count S ε ℓ i x
        have hpos := List.count_pos_iff.mpr hx
        split_ifs at hc with he
        · have hf : keepFrom 0 x = false :=
            decide_eq_false (not_not.mpr ⟨he ▸ h1, Nat.zero_le _⟩)
          rw [hf]; decide
        · omega
      · rw [if_neg h1]
        have hne_e : ε S[i] ≠ .neg := by simp only [ε, extremalSign, dif_neg h1]; decide
        have hem : emitBlock S ε ℓ i = blk S[i] := by
          dsimp only [emitBlock, blk]
          by_cases hfp : (i : ℕ) = firstPos S S[i]
          · rw [if_pos hfp]
          · rw [if_neg hfp, if_neg hne_e]
        rw [hem]
        exact List.filter_eq_self.mpr fun x hx => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; exact decide_eq_true fun h => h1 h.1
    have hmap_S : w.filter (keepFrom 0) =
        (S.filter (fun a => decide (a.1 % 3 ≠ 1))).flatMap blk := by
      rw [show w = inflate S ε ℓ from rfl, inflate, List.filter_flatMap]
      have h1 : ∀ l : List (Fin S.length),
          l.flatMap (fun i => if S[i].1 % 3 = 1 then [] else blk S[i]) =
            ((l.map (fun i => S[i])).filter (fun a => decide (a.1 % 3 ≠ 1))).flatMap blk := by
        intro l; induction l with
        | nil => rfl
        | cons i is ih =>
          let P : Fin (3 * m + 1) → Bool := fun a => decide (a.1 % 3 ≠ 1)
          rw [List.flatMap_cons, List.map_cons]
          change (if S[i].1 % 3 = 1 then [] else blk S[i]) ++ _ =
            ((S[i] :: is.map (fun r => S[r])).filter P).flatMap blk
          by_cases hc : S[i].1 % 3 = 1
          · have hpn : P S[i] = false := decide_eq_false (not_not.mpr hc)
            rw [if_pos hc, List.nil_append,
              List.filter_cons_of_neg (by rw [hpn]; decide), ih]
          · have hpp : P S[i] = true := decide_eq_true hc
            rw [if_neg hc, List.filter_cons_of_pos hpp, List.flatMap_cons, ih]
      have hS_fr : (List.finRange S.length).map (fun i => S[i]) = S :=
        List.ext_getElem (by simp) fun _ _ _ => by simp
      have hfeq : (fun i : Fin S.length => (emitBlock S ε ℓ i).filter (keepFrom 0)) =
        (fun i => if S[i].1 % 3 = 1 then [] else blk S[i]) := funext hfilt_emit; rw [hfeq]
      rw [h1, hS_fr]
    have hL_flt : (extremalLeft m).filter (fun a => decide (a.1 % 3 ≠ 1)) = extremalRight m := by
      have hfl : ∀ l : List (Fin m),
          (l.flatMap fun j : Fin m =>
            ([⟨3 * j.1 + 1, by omega⟩, ⟨3 * j.1 + 2, by omega⟩,
              ⟨3 * j.1 + 1, by omega⟩, ⟨3 * j.1 + 3, by omega⟩] :
              List (Fin (3 * m + 1)))).filter (fun a => decide (a.1 % 3 ≠ 1)) =
          l.flatMap fun j : Fin m =>
            [⟨3 * j.1 + 2, by omega⟩, ⟨3 * j.1 + 3, by omega⟩] := by
        intro l; induction l with
        | nil => rfl
        | cons j js ih =>
          have h1 : (3 * j.1 + 1) % 3 = 1 := by omega
          have h2 : (3 * j.1 + 2) % 3 ≠ 1 := by omega
          have h3 : (3 * j.1 + 3) % 3 ≠ 1 := by omega
          simp only [List.flatMap_cons, List.filter_append, ih]
          simp [h1]
      rw [extremalLeft, extremalRight,
        List.filter_cons_of_pos (p := fun a : Fin (3 * m + 1) => decide (a.1 % 3 ≠ 1)) rfl]
      exact congrArg _ (hfl (List.finRange m))
    have hR_flt : (extremalRight m).filter (fun a => decide (a.1 % 3 ≠ 1)) = extremalRight m := by
      apply List.filter_eq_self.mpr
      intro a ha
      simp only [extremalRight, List.mem_cons, List.mem_flatMap, List.mem_finRange, true_and] at ha
      rcases ha with rfl | ⟨j, hj⟩
      · simp
      · simp only [List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl <;> (apply decide_eq_true; dsimp only; omega)
    have hrep : w.filter (keepFrom 0) = half ++ half := by
      rw [hmap_S]; simp only [S, extremalSkeleton, List.filter_append]
      rw [hL_flt, hR_flt, List.flatMap_append]
    exact ⟨[], half, [], [], hne, Or.inl (by simpa using hrep), rfl⟩
  have hred_all : ReducesIn (m + 1) w [] := by
    have h1 := hred_down m le_rfl
    rw [hw_top] at h1
    have htr : ∀ {t} {w₁ w₂ w₃ : List (Σ c, Fin (ℓ c))},
        ReducesIn t w₁ w₂ → ReducesIn 1 w₂ w₃ → ReducesIn (t + 1) w₁ w₃ := by
      intro t; induction t with
      | zero => intro _ _ _ h0 h1; cases h0; exact h1
      | succ t ih =>
        intro _ _ _ hs h1; cases hs with | succ hr hrest => exact ReducesIn.succ hr (ih hrest h1)
    exact htr h1 (ReducesIn.succ hw_bot (ReducesIn.zero []))
  have hpi_le : templatePI S ε ≤ m + 1 := pi_le_of_reducesIn hred_all
  -- Lower bound `m + 1 ≤ templatePI S ε` via `m + 1` separated chords!
  let y : Fin (m + 1) → Σ a : Fin (3 * m + 1), Fin (ℓ a) := fun i =>
    if hi : i.1 < m then ⟨⟨3 * i.1 + 1, by omega⟩, ⟨0, by rw [hℓ2]; omega⟩⟩
    else ⟨⟨3 * m, by omega⟩, ⟨0, by rw [hℓ2]; omega⟩⟩
  have hpi_ge : m + 1 ≤ templatePI S ε := by
    refine pi_ge_of_separated_chords (m + 1) (isGenDOW_inflate hS_dow ε ℓ) y
      (fun i => inflate_count hS_dow ε ℓ (y i)) ?_
    intro i hi
    have him : i < m := by omega
    rw [(inflate_positions hS_dow ε ℓ _).2, (inflate_positions hS_dow ε ℓ _).1]
    have hsp_i : secondPos S (y ⟨i, Nat.lt_of_succ_lt hi⟩).1 = 4 * i + 3 := by
      simp only [y, dif_pos him, (hpos_eq _).2, sp]
      have h1 : 3 * i + 1 ≠ 0 := by omega
      have h2 : (3 * i + 1) % 3 = 1 := by omega
      have h3 : (3 * i + 1) / 3 = i := by omega
      simp [h2, h3]
    have hfp_next : 4 * i + 4 ≤ firstPos S (y ⟨i + 1, hi⟩).1 := by
      by_cases hi2 : i + 1 < m
      · simp only [y, dif_pos hi2, (hpos_eq _).1, fp]
        have h1 : 3 * (i + 1) + 1 ≠ 0 := by omega
        have h2 : (3 * (i + 1) + 1) % 3 = 1 := by omega
        simp only [h1, h2, ↓reduceIte]; omega
      · have hieq : i + 1 = m := by omega
        simp only [y, dif_neg hi2, (hpos_eq _).1, fp]
        split_ifs <;> omega
    have hsp_lt : 4 * i + 3 < S.length := by rw [hSl]; omega
    have hle := posOffset_mono S ℓ (show (4 * i + 3) + 1 ≤ firstPos S (y ⟨i + 1, hi⟩).1 by omega)
    rw [posOffset_succ S ℓ hsp_lt] at hle
    rw [hsp_i]
    have h1 := hℓ2 (y ⟨i, Nat.lt_of_succ_lt hi⟩).1
    have h2 := hℓ2 S[4 * i + 3]
    simp only [h1, h2] at hle ⊢
    split_ifs <;> omega
  exact ⟨hS_lex, hS_bf, le_antisymm hpi_le hpi_ge, hflex⟩

/-- Explicit exponential lower bound `2 ^ (r - 1) ≤ c^{(r)}_{3r-2, 3r-2}` for all `r ≥ 1`. -/
theorem two_pow_le_top_templateCount {r : ℕ} (hr : 1 ≤ r) :
    2 ^ (r - 1) ≤ templateCount r (3 * r - 2) (3 * r - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel, show 3 * (m + 1) - 2 = 3 * m + 1 by omega, templateCount]
  have hcard : (Finset.univ : Finset (Fin m → Bool)).card = 2 ^ m := by simp
  rw [← hcard, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (fun δ => (extremalSkeleton m, extremalSign m δ)) ?_ ?_
    (finite_templateSet (m + 1) (3 * m + 1) (3 * m + 1))
  · intro δ _; exact extremal_isTemplate_and_pi m δ
  · intro δ₁ _ δ₂ _ heq
    have hs := (Prod.mk.inj heq).2
    funext j
    have hj := congrFun hs ⟨3 * j.1 + 1, by omega⟩
    have hmod : (3 * j.1 + 1) % 3 = 1 := by omega
    have hdiv : (⟨(3 * j.1 + 1) / 3, by omega⟩ : Fin m) = j := Fin.ext (by simp; omega)
    simp only [extremalSign, dif_pos hmod, hdiv] at hj
    cases h1 : δ₁ j <;> cases h2 : δ₂ j <;> simp_all

lemma piPoly_natDegree_and_leading {r : ℕ} (hr : 1 ≤ r) :
    (piPoly r).natDegree = 3 * r - 3 ∧
    (piPoly r).leadingCoeff =
      (templateCount r (3 * r - 2) (3 * r - 2) : ℚ) / ((3 * r - 3).factorial : ℚ) ∧
    (2 : ℚ) ^ (r - 1) / ((3 * r - 3).factorial : ℚ) ≤ (piPoly r).leadingCoeff ∧
    0 < (piPoly r).leadingCoeff := by
  set K := 3 * r - 2
  have hK1 : 1 ≤ K := by omega
  have hKm1 : K - 1 = 3 * r - 3 := by omega
  set ctop := templateCount r K K
  have hctop_ge : 2 ^ (r - 1) ≤ ctop := two_pow_le_top_templateCount hr
  have hctop_pos : (0 : ℚ) < (ctop : ℚ) := by
    have : 1 ≤ ctop := le_trans (Nat.one_le_two_pow) hctop_ge
    exact_mod_cast (show 0 < ctop by omega)
  let term (k m : ℕ) : ℚ[X] := C (templateCount r k m : ℚ) * choosePoly (m - 1) (k + 1)
  have htop_deg : (term K K).natDegree = K - 1 := by
    rw [natDegree_C_mul (ne_of_gt hctop_pos), (choosePoly_natDegree_and_leading (K - 1) (K + 1)).1]
  have htop_lc : (term K K).leadingCoeff = (ctop : ℚ) / ((K - 1).factorial : ℚ) := by
    rw [leadingCoeff_mul, leadingCoeff_C, (choosePoly_natDegree_and_leading (K - 1) (K + 1)).2,
      div_eq_mul_inv]
  by_cases hr1 : r = 1
  · subst hr1
    have hK : K = 1 := rfl
    have hpoly : piPoly 1 = term 1 1 := by
      simp [piPoly, term]
    rw [hpoly]
    have hfac : ((0 : ℕ).factorial : ℚ) = 1 := by simp
    refine ⟨htop_deg, htop_lc, ?_, ?_⟩
    · rw [htop_lc]; simp only [hK, Nat.sub_self, hfac, div_one, pow_zero]
      exact_mod_cast hctop_ge
    · rw [htop_lc]
      have h1c : 1 ≤ ctop := le_trans Nat.one_le_two_pow hctop_ge
      exact div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (Nat.factorial_pos _))
  · have hK2 : 2 ≤ K := by omega
    -- Split `piPoly r = rest + term K K` where every summand of `rest` has `degree < K - 1`.
    let pairs := (Finset.Icc 1 K).sigma fun k => Finset.Icc 1 k
    have hpi_eq : piPoly r = ∑ p ∈ pairs, term p.1 p.2 := by
      simp [piPoly, pairs, Finset.sum_sigma, K, term]
    have hmem_top : (⟨K, K⟩ : Σ _ : ℕ, ℕ) ∈ pairs := by simp [pairs, hK1]
    let rest := ∑ p ∈ pairs.erase ⟨K, K⟩, term p.1 p.2
    have hsplit : piPoly r = rest + term K K := by
      rw [hpi_eq, ← Finset.add_sum_erase _ _ hmem_top, add_comm]
    have hrest_lt : rest.degree < (term K K).degree := by
      have htop_d : (term K K).degree = ((K - 1 : ℕ) : WithBot ℕ) := by
        rw [degree_eq_natDegree (fun h => by
          have := congrArg leadingCoeff h
          rw [htop_lc, leadingCoeff_zero] at this
          have h1c : 1 ≤ ctop := le_trans Nat.one_le_two_pow hctop_ge
          exact ne_of_gt (div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr
            (Nat.factorial_pos _))) this), htop_deg]
      rw [htop_d]
      refine lt_of_le_of_lt (degree_sum_le _ _) ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe (K - 1))).mpr ?_
      intro p hp
      obtain ⟨hpne, hpm⟩ := Finset.mem_erase.mp hp
      simp only [pairs, Finset.mem_sigma, Finset.mem_Icc] at hpm
      have hm_lt : p.2 - 1 < K - 1 := by
        rcases p with ⟨pk, pm⟩
        simp only at hpne hpm ⊢
        have : ¬ (pk = K ∧ pm = K) := fun ⟨h1, h2⟩ => hpne (by subst h1 h2; rfl)
        omega
      by_cases h0 : term p.1 p.2 = 0
      · rw [h0, degree_zero]; exact WithBot.bot_lt_coe _
      · rw [degree_eq_natDegree h0]
        have hnd : (term p.1 p.2).natDegree = p.2 - 1 := by
          have hc0 : (templateCount r p.1 p.2 : ℚ) ≠ 0 :=
            fun h => h0 (by simp only [term, h, map_zero, zero_mul])
          rw [natDegree_C_mul hc0, (choosePoly_natDegree_and_leading _ _).1]
        exact WithBot.coe_lt_coe.mpr (hnd ▸ hm_lt)
    have hnd : (piPoly r).natDegree = 3 * r - 3 := by
      rw [hsplit, add_comm, natDegree_add_eq_left_of_degree_lt hrest_lt, htop_deg, hKm1]
    have hlc : (piPoly r).leadingCoeff = (ctop : ℚ) / ((3 * r - 3).factorial : ℚ) := by
      rw [hsplit, add_comm, leadingCoeff_add_of_degree_lt' hrest_lt, htop_lc, hKm1]
    have hge : (2 : ℚ) ^ (r - 1) / ((3 * r - 3).factorial : ℚ) ≤ (piPoly r).leadingCoeff := by
      rw [hlc]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast hctop_ge
    refine ⟨hnd, hlc, hge, lt_of_lt_of_le ?_ hge⟩
    exact div_pos (pow_pos (by norm_num) _) (Nat.cast_pos.mpr (Nat.factorial_pos _))

/-- Universal sharp eventual polynomiality (resolving the Section 7 fixed-index problem of
Cohen-Rider, Riehl, and Wang Hu for every `r ≥ 1`): for every `r ≥ 1`,
there exists a unique polynomial
`P ∈ ℚ[X]` such that `(countLeximinWithPI n r : ℚ) = P.eval (n : ℚ)` for all `n ≥ 3 * r - 1`;
moreover `P.natDegree = 3 * r - 3` and `P.leadingCoeff ≥ 2 ^ (r - 1) / (3 * r - 3)! > 0`. -/
theorem eventually_polynomial_countLeximinWithPI (r : ℕ) (hr : 1 ≤ r) :
    ∃! P : ℚ[X], (∀ n : ℕ, 3 * r - 1 ≤ n → (countLeximinWithPI n r : ℚ) = P.eval (n : ℚ)) ∧
      P.natDegree = 3 * r - 3 ∧
      (2 : ℚ) ^ (r - 1) / ((3 * r - 3).factorial : ℚ) ≤ P.leadingCoeff ∧
      0 < P.leadingCoeff := by
  obtain ⟨hd, _, hge, hpos⟩ := piPoly_natDegree_and_leading hr
  refine ⟨piPoly r, ⟨fun n hn => countLeximinWithPI_eq_piPoly hr hn, hd, hge, hpos⟩, ?_⟩
  rintro Q ⟨hQ, _, _, _⟩
  by_contra hne
  have hdiff : Q - piPoly r ≠ 0 := sub_ne_zero.mpr hne
  let N := (Q - piPoly r).roots.toFinset.card + 1
  let S : Finset ℚ := (Finset.range N).image (fun i : ℕ => ((3 * r - 1 + i : ℕ) : ℚ))
  have hS_sub : S ⊆ (Q - piPoly r).roots.toFinset := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, mem_roots hdiff, IsRoot.def, eval_sub,
      ← hQ _ (by omega), ← countLeximinWithPI_eq_piPoly hr (by omega), sub_self]
  have hScard : S.card = N := by
    rw [Finset.card_image_of_injective _ fun i j hij => by
      have : 3 * r - 1 + i = 3 * r - 1 + j := Nat.cast_injective hij; omega,
      Finset.card_range]
  have := Finset.card_le_card hS_sub
  omega

/-- Exact pattern recurrence index `1` counts: `a_{0, 1} = 0`, `a_{1, 1} = 1`, and `a_{n, 1} = 2`
for every `n ≥ 2`. -/
theorem countLeximinWithPI_one :
    countLeximinWithPI 0 1 = 0 ∧ countLeximinWithPI 1 1 = 1 ∧
    ∀ n : ℕ, 2 ≤ n → countLeximinWithPI n 1 = 2 := by
  have hS1 : ∀ S : List (Fin 1), IsLeximin S ↔ S = [0, 0] := by
    intro S
    constructor
    · intro h
      have hlen : S.length = 2 := h.1.length_eq
      rcases S with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hlen
      simp [Subsingleton.elim a 0, Subsingleton.elim b 0]
    · rintro rfl
      refine ⟨fun a => by fin_cases a; decide, fun σ => ?_⟩
      have : σ = Equiv.refl _ := Equiv.ext fun a => Subsingleton.elim _ _
      simp [this]
  have hbf1 : ∀ ε : Fin 1 → BlockSign, IsBondFree [0, 0] ε :=
    fun _ _ ⟨hj, _⟩ => by omega
  have hpi1 : ∀ ε : Fin 1 → BlockSign, templatePI [0, 0] ε = 1 := fun ε =>
    (templatePI_eq_one_iff ⟨[0, 0], ε, (hS1 _).mpr rfl, hbf1 ε⟩).mpr rfl
  have htc0 : templateCount 1 1 0 = 1 := by
    have : {p : List (Fin 1) × (Fin 1 → BlockSign) |
        IsLeximin p.1 ∧ IsBondFree p.1 p.2 ∧ templatePI p.1 p.2 = 1 ∧ numFlex p.2 = 0} =
        {([0, 0], fun _ => .zero)} := by
      ext ⟨S, ε⟩
      simp only [Set.mem_ofPred, Set.mem_singleton_iff, Prod.mk.injEq, hS1]
      constructor
      · rintro ⟨rfl, _, _, h0⟩
        refine ⟨rfl, funext fun a => ?_⟩
        fin_cases a
        by_contra hne
        have hm0 : (0 : Fin 1) ∈ Finset.univ.filter (fun c : Fin 1 => ε c ≠ .zero) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hne⟩
        have hcp : 0 < numFlex ε := Finset.card_pos.mpr ⟨0, hm0⟩
        omega
      · rintro ⟨rfl, rfl⟩
        exact ⟨rfl, hbf1 _, hpi1 _, by decide⟩
    simp [templateCount, this]
  have htc1 : templateCount 1 1 1 = 2 := by
    let p₁ : List (Fin 1) × (Fin 1 → BlockSign) := ([0, 0], fun _ => .pos)
    let p₂ : List (Fin 1) × (Fin 1 → BlockSign) := ([0, 0], fun _ => .neg)
    have : {p : List (Fin 1) × (Fin 1 → BlockSign) |
        IsLeximin p.1 ∧ IsBondFree p.1 p.2 ∧ templatePI p.1 p.2 = 1 ∧ numFlex p.2 = 1} =
        {p₁, p₂} := by
      ext ⟨S, ε⟩
      simp only [Set.mem_ofPred, Set.mem_insert_iff, Set.mem_singleton_iff, p₁, p₂,
        Prod.mk.injEq, hS1]
      constructor
      · rintro ⟨rfl, _, _, h1⟩
        cases hc : ε 0
        · have : numFlex ε = 0 := by
            have he : ε = fun _ => .zero := funext fun a => by fin_cases a; exact hc
            rw [he]; decide
          omega
        · left; exact ⟨rfl, funext fun a => by fin_cases a; exact hc⟩
        · right; exact ⟨rfl, funext fun a => by fin_cases a; exact hc⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨rfl, hbf1 _, hpi1 _, by decide⟩
        · exact ⟨rfl, hbf1 _, hpi1 _, by decide⟩
    rw [templateCount, this, Set.ncard_pair]
    intro h; have := congrFun (Prod.mk.inj h).2 0; simp at this
  refine ⟨?_, ?_, ?_⟩
  · rw [countLeximinWithPI_eq_sum 0 (le_refl 1)]; simp
  · rw [countLeximinWithPI_eq_sum 1 (le_refl 1)]; simp [htc0]
  · intro n hn
    rw [countLeximinWithPI_eq_sum n (le_refl 1)]
    have hne : n ≠ 1 := by omega
    have hge : 2 ≤ n := by omega
    simp [hne, htc1]; omega

/-! ## Exact structural classification of `PI = 2` templates and proof of Conjecture 6.1 -/

/-- Decidable skeleton-level witness that deleting block `j` leaves a `PI = 1` inflation. -/
def deletesToPI1 {k : ℕ} (S : List (Fin k)) (ε : Fin k → BlockSign) (j : Fin k) : Prop :=
  let r := S.filter (· ≠ j)
  (r.take (k - 1) = r.drop (k - 1) ∧ ∀ a : Fin k, a ≠ j → ε a ≠ .neg) ∨
  (r.take (k - 1) = (r.drop (k - 1)).reverse ∧ ∀ a : Fin k, a ≠ j → ε a ≠ .pos)

private lemma deletesToPI1_imp_split {k : ℕ} (t : Template k) (hk : 2 ≤ k) (j : Fin k)
    (hdel : deletesToPI1 t.S t.ε j) :
    ∃ p : List (Σ c : Fin k, Fin (baseLen t.ε c)), p ≠ [] ∧
      (deleteBlock t.S t.ε j = p ++ p ∨ deleteBlock t.S t.ε j = p ++ p.reverse) := by
  set ℓ := baseLen t.ε
  set db := deleteBlock t.S t.ε j
  set r := t.S.filter (· ≠ j)
  have hr_cnt : ∀ a : Fin k, r.count a = if a = j then 0 else 2 := by
    intro a; by_cases h : a = j
    · subst h; simp [r, List.count_eq_zero]
    · simp [r, t.leximin.1 a, h]
  have hr_len : r.length = 2 * (k - 1) := by
    rw [length_eq_sum_count_finset Finset.univ r (fun _ _ => Finset.mem_univ _)]
    have : ∑ a : Fin k, r.count a = ∑ a ∈ Finset.univ.erase j, 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hr_cnt j]
      simp only [↓reduceIte, zero_add]
      exact Finset.sum_congr rfl fun a ha => by simp [hr_cnt a, Finset.ne_of_mem_erase ha]
    rw [this]; simp [mul_comm]
  let fwd (a : Fin k) : List (Σ c : Fin k, Fin (ℓ c)) := (List.finRange (ℓ a)).map (Sigma.mk a)
  set L := r.take (k - 1)
  set R := r.drop (k - 1)
  have hr_split : r = L ++ R := (List.take_append_drop (k - 1) r).symm
  have hL_ne : L ≠ [] := by
    intro h; have := congrArg List.length h; simp [L, hr_len] at this; omega
  rcases hdel with ⟨hLR, hnneg⟩ | ⟨hLR, hnpos⟩
  · -- Repeat case: every `a ≠ j` has `ε a ≠ .neg`, so both copies emit `fwd a`!
    have hdb_eq : db = r.flatMap fwd := by
      rw [show db = deleteBlock t.S t.ε j from rfl, deleteBlock, inflate, List.filter_flatMap]
      have hem : ∀ i : Fin t.S.length,
          (emitBlock t.S t.ε ℓ i).filter (fun x => x.1 ≠ j) =
            if t.S[i] = j then [] else fwd t.S[i] := by
        intro i
        by_cases hij : t.S[i] = j
        · rw [if_pos hij]; apply List.filter_eq_nil_iff.mpr; intro x hx
          have he : t.S[i] = x.1 := by
            by_contra h; have := emitBlock_count t.S t.ε ℓ i x; rw [if_neg h] at this
            exact absurd (List.count_pos_iff.mpr hx) (by omega)
          simp [← he, hij]
        · rw [if_neg hij]
          have hem0 : emitBlock t.S t.ε ℓ i = fwd t.S[i] := by
            dsimp only [emitBlock, fwd]; split_ifs with _ hng
            · rfl
            · exact absurd hng (hnneg t.S[i] hij)
            · rfl
          rw [hem0]; exact List.filter_eq_self.mpr fun x hx => by
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; exact decide_eq_true hij
      have hfeq : (fun i : Fin t.S.length => (emitBlock t.S t.ε ℓ i).filter (fun x => decide (x.1
        ≠ j))) = (fun i => if t.S[i] = j then [] else fwd t.S[i]) := _root_.funext hem; rw [hfeq]
      have hgen : ∀ l : List (Fin t.S.length),
          l.flatMap (fun i => if t.S[i] = j then [] else fwd t.S[i]) =
            ((l.map (fun i => t.S[i])).filter (· ≠ j)).flatMap fwd := by
        intro l; induction l with
        | nil => rfl
        | cons i is ih =>
          rw [List.flatMap_cons, List.map_cons]
          by_cases h : t.S[i] = j
          · rw [if_pos h, List.nil_append, List.filter_cons_of_neg (by simp [h]), ih]
          · rw [if_neg h, List.filter_cons_of_pos (p := (· ≠ j)) (decide_eq_true h),
              List.flatMap_cons, ih]
      rw [hgen]
      have : (List.finRange t.S.length).map (fun i => t.S[i]) = t.S :=
        List.ext_getElem (by simp) fun _ _ _ => by simp
      rw [this]
    refine ⟨L.flatMap fwd, ?_, Or.inl ?_⟩
    · cases hL : L with
      | nil => exact absurd hL hL_ne
      | cons a as =>
        have : 0 < (fwd a).length := by
          simp only [fwd, List.length_map, List.length_finRange]
          exact (validLengths_baseLen t.ε).pos a
        intro h; simp [List.flatMap_cons] at h; simp [h.1] at this
    · rw [hdb_eq, hr_split, show R = L from hLR.symm, List.flatMap_append]
  · -- Return case: every `a ≠ j` has `ε a ≠ .pos`, so `L` emits `fwd` and `R` `fwd.reverse`.
    have hrev_a : ∀ a : Fin k, a ≠ j →
        (if t.ε a = .neg then (fwd a).reverse else fwd a) = (fwd a).reverse := by
      intro a haj
      cases hc : t.ε a
      · have h1 : ℓ a = 1 := by simp [ℓ, baseLen, hc]
        have hfr1 : (fwd a).length = 1 := by simp [fwd, h1]
        obtain ⟨z, hz⟩ := List.length_eq_one_iff.mp hfr1; simp [hz]
      · exact absurd hc (hnpos a haj)
      · simp
    have hL_cnt : ∀ a : Fin k, L.count a = if a = j then 0 else 1 := by
      intro a
      have hc := hr_cnt a
      have hRc : R.count a = L.count a := by
        have h := congrArg (List.count a) hLR; rw [List.count_reverse] at h; exact h.symm
      rw [hr_split, List.count_append, hRc] at hc
      by_cases h : a = j <;> simp only [h, ↓reduceIte] at hc ⊢ <;> omega
    -- The `k - 1` kept indices in `L` are all first occurrences; those in `R` are all second!
    have hdb_eq : db = L.flatMap fwd ++ R.flatMap (fun a => (fwd a).reverse) := by
      -- Keep track of seen symbols via a general lemma on lists with counts in `{0, 2}`.
      have hfr : (((List.finRange t.S.length).map (fun (i : Fin t.S.length) =>
          (t.S[i], decide ((i : ℕ) = firstPos t.S t.S[i])))).filter
            (fun p : Fin k × Bool => decide (p.1 ≠ j))) =
          L.map (·, true) ++ R.map (·, false) := by
        set pairs := ((List.finRange t.S.length).map (fun (i : Fin t.S.length) =>
          (t.S[i], decide ((i : ℕ) = firstPos t.S t.S[i])))).filter (fun p => p.1 ≠ j)
        have hfst : pairs.map Prod.fst = L ++ R := by
          rw [← hr_split]
          have : ∀ l : List (Fin t.S.length),
              ((l.map (fun (i : Fin t.S.length) => (t.S[i],
                decide ((i : ℕ) = firstPos t.S t.S[i])))).filter
                (fun p => p.1 ≠ j)).map Prod.fst = (l.map (fun i => t.S[i])).filter (· ≠ j) := by
            intro l; induction l with
            | nil => rfl
            | cons i is ih =>
              rw [List.map_cons, List.map_cons]
              by_cases h : t.S[i] = j
              · rw [List.filter_cons_of_neg (by simp [h]),
                  List.filter_cons_of_neg (by simp [h]), ih]
              · rw [List.filter_cons_of_pos (p := fun p : Fin k × Bool => decide (p.1 ≠ j))
                    (decide_eq_true h),
                  List.filter_cons_of_pos (p := (· ≠ j)) (decide_eq_true h),
                  List.map_cons, ih]
          rw [this]
          have : (List.finRange t.S.length).map (fun i => t.S[i]) = t.S :=
            List.ext_getElem (by simp) fun _ _ _ => by simp
          rw [this]
        have hplen : pairs.length = 2 * (k - 1) := by
          have := congrArg List.length hfst; rwa [List.length_map, ← hr_split, hr_len] at this
        have hLl : L.length = k - 1 := by simp [L, hr_len]; omega
        have hRl : R.length = k - 1 := by simp [R, hr_len]; omega
        -- For every `a ≠ j`, `(a, true)` precedes `(a, false)` in `pairs`, and both occur once!
        have hp_ord : ∀ a : Fin k, a ≠ j →
            (a, true) ∈ pairs ∧ (a, false) ∈ pairs ∧
            pairs.idxOf (a, true) < pairs.idxOf (a, false) := by
          intro a haj
          obtain ⟨h12, h₁, h₂, hg₁, hg₂, _⟩ := count_two_positions (t.leximin.1 a)
          let raw := (List.finRange t.S.length).map (fun (i : Fin t.S.length) =>
            (t.S[i], decide ((i : ℕ) = firstPos t.S t.S[i])))
          have hr1 : raw[firstPos t.S a]'(by simp [raw, h₁]) = (a, true) := by
            simp [raw, hg₁]
          have hr2 : raw[secondPos t.S a]'(by simp [raw, h₂]) = (a, false) := by
            simp [raw, hg₂, ne_of_gt h12]
          have hraw_nd : raw.Nodup := by
            rw [List.nodup_map_iff_inj_on (List.nodup_finRange _)]
            intro i₁ _ i₂ _ he
            have hs : t.S[i₁] = t.S[i₂] := (Prod.mk.inj he).1
            have hb : decide ((i₁ : ℕ) = firstPos t.S t.S[i₁]) =
                decide ((i₂ : ℕ) = firstPos t.S t.S[i₂]) := (Prod.mk.inj he).2
            have hiff := (count_two_positions (t.leximin.1 t.S[i₁])).2.2.2.2.2.1
            have hlt' := (count_two_positions (t.leximin.1 t.S[i₁])).1
            rcases (hiff i₁.1 i₁.2).mp rfl with h1 | h1 <;>
              rcases (hiff i₂.1 i₂.2).mp hs.symm with h2 | h2
            · exact Fin.ext (h1.trans h2.symm)
            · have hbt : decide ((i₁ : ℕ) = firstPos t.S t.S[i₁]) = true := decide_eq_true h1
              have hbf : decide ((i₂ : ℕ) = firstPos t.S t.S[i₂]) = false :=
                decide_eq_false (by rw [← hs, h2]; exact ne_of_gt hlt')
              exact absurd (hbt.symm.trans (hb.trans hbf)) (by decide)
            · have hbf : decide ((i₁ : ℕ) = firstPos t.S t.S[i₁]) = false :=
                decide_eq_false (fun he => ne_of_gt hlt' (h1.symm.trans he))
              have hbt : decide ((i₂ : ℕ) = firstPos t.S t.S[i₂]) = true :=
                decide_eq_true (by rw [← hs, h2])
              exact absurd (hbf.symm.trans (hb.trans hbt)) (by decide)
            · exact Fin.ext (h1.trans h2.symm)
          have hm1 : (a, true) ∈ pairs :=
            List.mem_filter.mpr ⟨hr1 ▸ List.getElem_mem _, by simp [haj]⟩
          have hm2 : (a, false) ∈ pairs :=
            List.mem_filter.mpr ⟨hr2 ▸ List.getElem_mem _, by simp [haj]⟩
          refine ⟨hm1, hm2, ?_⟩
          have hraw_inj := List.nodup_iff_injective_getElem.mp hraw_nd
          have hidx_raw : ∀ (x : Fin k × Bool) (p : ℕ) (hp : p < raw.length),
              raw[p] = x → raw.idxOf x = p := by
            intro x p hp hgx
            have hlt_i : raw.idxOf x < raw.length :=
              List.idxOf_lt_length_iff.mpr (hgx ▸ List.getElem_mem hp)
            have hg_i : raw[raw.idxOf x] = x := List.getElem_idxOf hlt_i
            exact congrArg Fin.val (@hraw_inj ⟨raw.idxOf x, hlt_i⟩ ⟨p, hp⟩ (hg_i.trans hgx.symm))
          have hi1 : raw.idxOf (a, true) = firstPos t.S a :=
            hidx_raw _ _ (by simp [raw, h₁]) hr1
          have hi2 : raw.idxOf (a, false) = secondPos t.S a :=
            hidx_raw _ _ (by simp [raw, h₂]) hr2
          have hraw_lt : raw.idxOf (a, true) < raw.idxOf (a, false) := by omega
          have hfilt_ord : ∀ (l : List (Fin k × Bool)) (P : Fin k × Bool → Bool),
              (a, true) ∈ l → (a, false) ∈ l →
              P (a, true) = true → P (a, false) = true →
              l.idxOf (a, true) < l.idxOf (a, false) →
              (l.filter P).idxOf (a, true) < (l.filter P).idxOf (a, false) := by
            intro l P m1 m2 p1 p2 hlt_l
            induction l with
            | nil => cases m1
            | cons x xs ih =>
              by_cases hx1 : x = (a, true)
              · subst hx1
                have hne_tf : ((a, true) : Fin k × Bool) ≠ (a, false) := by simp
                rw [List.filter_cons_of_pos p1, List.idxOf_cons_self,
                  List.idxOf_cons_ne _ hne_tf]
                exact Nat.succ_pos _
              · by_cases hx2 : x = (a, false)
                · subst hx2; rw [List.idxOf_cons_self] at hlt_l; omega
                · rw [List.idxOf_cons_ne _ hx1, List.idxOf_cons_ne _ hx2] at hlt_l
                  have hrec := ih ((List.mem_cons.mp m1).resolve_left (Ne.symm hx1))
                    ((List.mem_cons.mp m2).resolve_left (Ne.symm hx2))
                    (Nat.lt_of_succ_lt_succ hlt_l)
                  cases hpx : P x
                  · rw [List.filter_cons_of_neg (by rw [hpx]; decide)]; exact hrec
                  · rw [List.filter_cons_of_pos hpx, List.idxOf_cons_ne _ hx1,
                      List.idxOf_cons_ne _ hx2]
                    exact Nat.succ_lt_succ hrec
          obtain ⟨hrm1, hp1⟩ := List.mem_filter.mp hm1
          obtain ⟨hrm2, hp2⟩ := List.mem_filter.mp hm2
          exact hfilt_ord raw _ hrm1 hrm2 hp1 hp2 hraw_lt
        have hp_nd : pairs.Nodup := by
          refine List.Nodup.filter _ ?_
          rw [List.nodup_map_iff_inj_on (List.nodup_finRange _)]
          intro i₁ _ i₂ _ he
          have hs : t.S[i₁] = t.S[i₂] := (Prod.mk.inj he).1
          have hb : decide ((i₁ : ℕ) = firstPos t.S t.S[i₁]) =
              decide ((i₂ : ℕ) = firstPos t.S t.S[i₂]) := (Prod.mk.inj he).2
          have hiff := (count_two_positions (t.leximin.1 t.S[i₁])).2.2.2.2.2.1
          have hlt' := (count_two_positions (t.leximin.1 t.S[i₁])).1
          have hiff_b : ((i₁ : ℕ) = firstPos t.S t.S[i₁]) ↔
              ((i₂ : ℕ) = firstPos t.S t.S[i₁]) := by
            simpa only [← hs] using decide_eq_decide.mp hb
          rcases (hiff i₁.1 i₁.2).mp rfl with h1 | h1 <;>
            rcases (hiff i₂.1 i₂.2).mp hs.symm with h2 | h2 <;>
            exact Fin.ext (by omega)
        apply List.ext_getElem (by simp [hplen, hLl, hRl]; omega)
        intro m hm1 hm2
        have hfst_m : (pairs[m]).1 = (L ++ R)[m]'(by
            simp [hLl, hRl]; rw [hplen] at hm1; omega) := by
          have := congrArg (fun l => l[m]?) hfst
          rw [List.getElem?_eq_getElem (by simp [hm1]),
            List.getElem?_eq_getElem (by simp [hLl, hRl]; rw [hplen] at hm1; omega)] at this
          simpa using Option.some.inj this
        set a := (pairs[m]).1
        have haj : a ≠ j := of_decide_eq_true (List.mem_filter.mp (List.getElem_mem hm1)).2
        obtain ⟨hm_t, hm_f, htf⟩ := hp_ord a haj
        by_cases hml : m < k - 1
        · have hLa : L[m]'(by omega) = a := by
            rw [List.getElem_append_left (by omega)] at hfst_m; exact hfst_m.symm
          -- `a` also occurs in `R` at some `m' ≥ k - 1 > m`, so `pairs[m]` must be `(a, true)`!
          have haR : a ∈ R := by
            have : R.count a = 1 := by
              have h := congrArg (List.count a) hLR
              rw [List.count_reverse, hL_cnt a, if_neg haj] at h; exact h.symm
            exact List.count_pos_iff.mp (by omega)
          obtain ⟨r', hr', hRr'⟩ := List.getElem_of_mem haR
          have hm' : k - 1 + r' < pairs.length := by omega
          have hfst_m' : (pairs[k - 1 + r']).1 = a := by
            have := congrArg (fun l => l[k - 1 + r']?) hfst
            rw [List.getElem?_eq_getElem (by simp [hm']),
              List.getElem?_eq_getElem (by simp [hLl, hRl]; omega)] at this
            have hv := Option.some.inj this
            simp only [List.getElem_map,
              List.getElem_append_right (by omega : L.length ≤ k - 1 + r'),
              hLl, Nat.add_sub_cancel_left, hRr'] at hv
            exact hv
          have hbt : (pairs[m]).2 = true := by
            cases hb1 : (pairs[m]).2
            · have hp1 : pairs[m] = (a, false) := Prod.ext rfl hb1
              cases hb2 : (pairs[k - 1 + r']).2
              · have hp2 : pairs[k - 1 + r'] = (a, false) := Prod.ext hfst_m' hb2
                have hp_inj := List.nodup_iff_injective_getElem.mp hp_nd
                have := congrArg Fin.val (@hp_inj ⟨m, hm1⟩ ⟨k - 1 + r', hm'⟩ (hp1.trans hp2.symm))
                dsimp only at this; omega
              · have hp2 : pairs[k - 1 + r'] = (a, true) := Prod.ext hfst_m' hb2
                have hp_inj := List.nodup_iff_injective_getElem.mp hp_nd
                have hi1 : pairs.idxOf (a, false) = m := congrArg Fin.val
                  (@hp_inj ⟨_, List.idxOf_lt_length_iff.mpr hm_f⟩ ⟨m, hm1⟩
                    ((List.getElem_idxOf _).trans hp1.symm))
                have hi2 : pairs.idxOf (a, true) = k - 1 + r' := congrArg Fin.val
                  (@hp_inj ⟨_, List.idxOf_lt_length_iff.mpr hm_t⟩ ⟨k - 1 + r', hm'⟩
                    ((List.getElem_idxOf _).trans hp2.symm))
                omega
            · rfl
          rw [List.getElem_append_left (by simp [hLl, hml])]
          simp [hLa, Prod.ext_iff, hbt]; rfl
        · have haL : a ∈ L := List.count_pos_iff.mp (by simp [hL_cnt a, haj])
          obtain ⟨l', hl', hLl'⟩ := List.getElem_of_mem haL
          have hml' : l' < pairs.length := by omega
          have hfst_l' : (pairs[l']).1 = a := by
            have := congrArg (fun l => l[l']?) hfst
            rw [List.getElem?_eq_getElem (by simp [hml']),
              List.getElem?_eq_getElem (by simp [hLl, hRl]; omega)] at this
            have hv := Option.some.inj this
            simp only [List.getElem_map, List.getElem_append_left hl', hLl'] at hv
            exact hv
          have hbf : (pairs[m]).2 = false := by
            cases hb1 : (pairs[m]).2
            · rfl
            · have hp1 : pairs[m] = (a, true) := Prod.ext rfl hb1
              cases hb2 : (pairs[l']).2
              · have hp2 : pairs[l'] = (a, false) := Prod.ext hfst_l' hb2
                have hp_inj := List.nodup_iff_injective_getElem.mp hp_nd
                have hi1 : pairs.idxOf (a, true) = m := congrArg Fin.val
                  (@hp_inj ⟨_, List.idxOf_lt_length_iff.mpr hm_t⟩ ⟨m, hm1⟩
                    ((List.getElem_idxOf _).trans hp1.symm))
                have hi2 : pairs.idxOf (a, false) = l' := congrArg Fin.val
                  (@hp_inj ⟨_, List.idxOf_lt_length_iff.mpr hm_f⟩ ⟨l', hml'⟩
                    ((List.getElem_idxOf _).trans hp2.symm))
                omega
              · have hp2 : pairs[l'] = (a, true) := Prod.ext hfst_l' hb2
                have hp_inj := List.nodup_iff_injective_getElem.mp hp_nd
                have := congrArg Fin.val (@hp_inj ⟨m, hm1⟩ ⟨l', hml'⟩ (hp1.trans hp2.symm))
                dsimp only at this; omega
          have hRa : R[m - (k - 1)]'(by rw [hplen] at hm1; omega) = a := by
            rw [List.getElem_append_right (by omega)] at hfst_m; simpa [hLl] using hfst_m.symm
          rw [List.getElem_append_right (by simp [hLl]; omega)]
          simp [hLl, hRa, Prod.ext_iff, hbf]; rfl
      let emitP : Fin k × Bool → List (Σ c : Fin k, Fin (ℓ c)) :=
        fun p => if p.2 then fwd p.1 else (fwd p.1).reverse
      have hdb_p : db = (((List.finRange t.S.length).map (fun (i : Fin t.S.length) =>
          (t.S[i], decide ((i : ℕ) = firstPos t.S t.S[i])))).filter
          (fun p => p.1 ≠ j)).flatMap emitP := by
        rw [show db = deleteBlock t.S t.ε j from rfl, deleteBlock, inflate, List.filter_flatMap]
        have hgen : ∀ l : List (Fin t.S.length),
            l.flatMap (fun i => (emitBlock t.S t.ε ℓ i).filter (fun x => x.1 ≠ j)) =
              ((l.map (fun (i : Fin t.S.length) => (t.S[i],
                decide ((i : ℕ) = firstPos t.S t.S[i])))).filter
                (fun p => p.1 ≠ j)).flatMap emitP := by
          intro l; induction l with
          | nil => rfl
          | cons i is ih =>
            simp only [List.flatMap_cons, List.map_cons, List.filter_cons]
            by_cases hij : t.S[i] = j
            · have hnil : (emitBlock t.S t.ε ℓ i).filter (fun x => decide (x.1 ≠ j)) = [] := by
                apply List.filter_eq_nil_iff.mpr; intro x hx
                have he : t.S[i] = x.1 := by
                  by_contra h; have := emitBlock_count t.S t.ε ℓ i x; rw [if_neg h] at this
                  exact absurd (List.count_pos_iff.mpr hx) (by omega)
                simp [← he, hij]
              rw [hnil, List.nil_append, if_neg (by simp [hij]), ih]
            · have hkeep : (emitBlock t.S t.ε ℓ i).filter (fun x => decide (x.1 ≠ j)) =
                  emitP (t.S[i], decide ((i : ℕ) = firstPos t.S t.S[i])) := by
                have hk' : (emitBlock t.S t.ε ℓ i).filter (fun x => decide (x.1 ≠ j)) =
                    emitBlock t.S t.ε ℓ i := List.filter_eq_self.mpr fun x hx => by
                  have he : t.S[i] = x.1 := by
                    by_contra h; have := emitBlock_count t.S t.ε ℓ i x; rw [if_neg h] at this
                    exact absurd (List.count_pos_iff.mpr hx) (by omega)
                  exact decide_eq_true (he ▸ hij)
                rw [hk']
                by_cases hfp : (i : ℕ) = firstPos t.S t.S[i]
                · simp only [emitBlock, emitP, fwd, hfp, decide_true, ↓reduceIte]
                · simp only [emitBlock, emitP, hfp, decide_false, Bool.false_eq_true, ↓reduceIte]
                  exact hrev_a t.S[i] hij
              rw [hkeep, if_pos (decide_eq_true hij), List.flatMap_cons, ih]
        exact hgen _
      rw [hdb_p, hfr, List.flatMap_append, List.flatMap_map, List.flatMap_map]
      rfl
    have hrev_flat : ∀ l : List (Fin k),
        (l.flatMap fwd).reverse = l.reverse.flatMap (fun a => (fwd a).reverse) := by
      intro l; induction l with
      | nil => rfl
      | cons a as ih => simp [List.flatMap_cons, List.flatMap_append, ih]
    refine ⟨L.flatMap fwd, ?_, Or.inr ?_⟩
    · cases hL : L with
      | nil => exact absurd hL hL_ne
      | cons a as =>
        have : 0 < (fwd a).length := by
          simp only [fwd, List.length_map, List.length_finRange]
          exact (validLengths_baseLen t.ε).pos a
        intro h; simp [List.flatMap_cons] at h; simp [h.1] at this
    · have hRL : R = L.reverse := by
        change r.drop (k - 1) = (r.take (k - 1)).reverse
        rw [hLR, List.reverse_reverse]
      rw [hdb_eq, hrev_flat, hRL]

/-- For every bond-free template `t` of size `k ≥ 2`, `templatePI t.S t.ε = 2` if and only if
`∃ j : Fin k, deletesToPI1 t.S t.ε j`. -/
theorem templatePI_eq_two_iff {k : ℕ} (t : Template k) (hk : 2 ≤ k) :
    templatePI t.S t.ε = 2 ↔ ∃ j : Fin k, deletesToPI1 t.S t.ε j := by
  have hne1 : templatePI t.S t.ε ≠ 1 := fun h => by
    have := (templatePI_eq_one_iff t).mp h; omega
  have hne0 : templatePI t.S t.ε ≠ 0 := by
    have hpos : 0 < templatePI t.S t.ε := pi_pos_of_ne_nil
      (isGenDOW_inflate t.leximin.1 t.ε _) (fun hemp => by
        have := inflate_count t.leximin.1 t.ε (baseLen t.ε)
          ⟨⟨0, by omega⟩, ⟨0, (validLengths_baseLen t.ε).pos _⟩⟩
        rw [hemp] at this; simp at this)
    omega
  obtain ⟨hub, j₀, hj₀⟩ := templatePI_eq_succ_min t (by omega)
  have hpi2_iff : templatePI t.S t.ε = 2 ↔
      ∃ j : Fin k, patternRecurrenceIndex (deleteBlock t.S t.ε j) = 1 := by
    constructor
    · intro h2; exact ⟨j₀, by omega⟩
    · rintro ⟨j, hj1⟩; have := hub j; omega
  rw [hpi2_iff]
  refine exists_congr fun j => ?_
  set ℓ := baseLen t.ε
  set db := deleteBlock t.S t.ε j
  have hgdb : IsGenDOW db := isGenDOW_filter _ (isGenDOW_inflate t.leximin.1 t.ε ℓ)
  rw [pi_eq_one_iff hgdb]
  set r := t.S.filter (· ≠ j)
  have hr_cnt : ∀ a : Fin k, r.count a = if a = j then 0 else 2 := by
    intro a
    by_cases h : a = j
    · subst h; simp [r, List.count_eq_zero]
    · simp [r, t.leximin.1 a, h]
  have hr_len : r.length = 2 * (k - 1) := by
    rw [length_eq_sum_count_finset Finset.univ r (fun _ _ => Finset.mem_univ _)]
    have : ∑ a : Fin k, r.count a = ∑ a ∈ Finset.univ.erase j, 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hr_cnt j]
      simp only [↓reduceIte, zero_add]
      exact Finset.sum_congr rfl fun a ha => by simp [hr_cnt a, Finset.ne_of_mem_erase ha]
    rw [this]; simp [mul_comm]
  let fwd (a : Fin k) : List (Σ c : Fin k, Fin (ℓ c)) := (List.finRange (ℓ a)).map (Sigma.mk a)
  constructor
  · rintro ⟨p, hp, hsplit⟩
    have hqex : ∃ (isRet : Bool), db = p ++ (if isRet then p.reverse else p) := by
      rcases hsplit with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    obtain ⟨isRet, hdb_eq⟩ := hqex
    set q := if isRet then p.reverse else p
    have hq_cnt : ∀ x, q.count x = p.count x := fun x => by dsimp [q]; split_ifs <;> simp
    have hpc : ∀ x : Σ c : Fin k, Fin (ℓ c), p.count x = if x.1 = j then 0 else 1 := by
      intro x
      have hc : db.count x = if x.1 = j then 0 else 2 := by
        by_cases h : x.1 = j
        · simp [db, deleteBlock, h, List.count_eq_zero]
        · rw [if_neg h]
          let P : (Σ c : Fin k, Fin (ℓ c)) → Bool := fun y => decide (y.1 ≠ j)
          have hpx : P x = true := decide_eq_true h
          change ((inflate t.S t.ε ℓ).filter P).count x = 2
          rw [List.count_filter hpx]
          exact inflate_count t.leximin.1 t.ε ℓ x
      rw [hdb_eq, List.count_append, hq_cnt] at hc
      by_cases h : x.1 = j <;> simp only [h, ↓reduceIte] at hc ⊢ <;> omega
    -- Recover `r` from `db` by taking leader elements `x.2.1 = 0`!
    let lead : (Σ c : Fin k, Fin (ℓ c)) → Option (Fin k) :=
      fun x => if x.2.1 = 0 then some x.1 else none
    have hdb_lead : db.filterMap lead = r := by
      have hem : ∀ i : Fin t.S.length,
          ((emitBlock t.S t.ε ℓ i).filter (fun x => x.1 ≠ j)).filterMap lead =
            if t.S[i] = j then [] else [t.S[i]] := by
        intro i
        have hfl : ∀ a : Fin k, (fwd a).filterMap lead = [a] := by
          intro a
          have hgen : ∀ m : ℕ, 0 < m → (List.finRange m).filterMap
              (fun s : Fin m => if s.1 = 0 then some a else none) = [a] := by
            intro m hm; cases m with
            | zero => omega
            | succ m' =>
              rw [List.finRange_succ, List.filterMap_cons]
              simp only [Fin.val_zero, ↓reduceIte, List.cons.injEq, true_and]
              exact List.filterMap_eq_nil_iff.mpr fun v hv => by
                obtain ⟨u, _, rfl⟩ := List.mem_map.mp hv
                simp only [Fin.val_succ, Nat.add_one_ne_zero, ↓reduceIte]
          rw [show (fwd a).filterMap lead = (List.finRange (ℓ a)).filterMap
              (fun s => if s.1 = 0 then some a else none) by
            simp only [fwd, lead, List.filterMap_map]; rfl]
          exact hgen (ℓ a) ((validLengths_baseLen t.ε).pos a)
        by_cases hij : t.S[i] = j
        · rw [if_pos hij]
          have hnil : (emitBlock t.S t.ε ℓ i).filter (fun x => decide (x.1 ≠ j)) = [] := by
            apply List.filter_eq_nil_iff.mpr; intro x hx
            have he : t.S[i] = x.1 := by
              by_contra h; have := emitBlock_count t.S t.ε ℓ i x; rw [if_neg h] at this
              exact absurd (List.count_pos_iff.mpr hx) (by omega)
            simp [← he, hij]
          rw [hnil]; rfl
        · rw [if_neg hij]
          have hkeep : (emitBlock t.S t.ε ℓ i).filter (fun x => x.1 ≠ j) =
              emitBlock t.S t.ε ℓ i := by
            apply List.filter_eq_self.mpr; intro x hx
            have he : t.S[i] = x.1 := by
              by_contra h; have := emitBlock_count t.S t.ε ℓ i x; rw [if_neg h] at this
              exact absurd (List.count_pos_iff.mpr hx) (by omega)
            rw [← he]; exact decide_eq_true hij
          rw [hkeep]; dsimp [emitBlock]
          split_ifs
          · exact hfl _
          · rw [List.filterMap_reverse, hfl _]; rfl
          · exact hfl _
      rw [show db = deleteBlock t.S t.ε j from rfl, deleteBlock, inflate, List.filter_flatMap,
        List.filterMap_flatMap]
      have hfeq : (List.filterMap lead ∘ fun i : Fin t.S.length =>
          (emitBlock t.S t.ε ℓ i).filter (fun x => decide (x.1 ≠ j))) =
          (fun i => if t.S[i] = j then [] else [t.S[i]]) := _root_.funext hem
      simp only [Function.comp_def] at hfeq ⊢; rw [hfeq]
      have hgen : ∀ l : List (Fin t.S.length),
          l.flatMap (fun i => if t.S[i] = j then [] else [t.S[i]]) =
            (l.map (fun i => t.S[i])).filter (· ≠ j) := by
        intro l; induction l with
        | nil => rfl
        | cons i is ih =>
          rw [List.flatMap_cons, List.map_cons]
          by_cases h : t.S[i] = j
          · rw [if_pos h, List.nil_append,
              List.filter_cons_of_neg (by simp [h]), ih]
          · rw [if_neg h, List.filter_cons_of_pos (p := (· ≠ j)) (decide_eq_true h),
              List.singleton_append, ih]
      rw [hgen]
      have : (List.finRange t.S.length).map (fun i => t.S[i]) = t.S :=
        List.ext_getElem (by simp) fun _ _ _ => by simp
      rw [this]
    have hpl_len : (p.filterMap lead).length = k - 1 := by
      have : r = p.filterMap lead ++ q.filterMap lead := by
        rw [← hdb_lead, hdb_eq, List.filterMap_append]
      have hql : (q.filterMap lead).length = (p.filterMap lead).length := by
        dsimp [q]; split_ifs <;> simp [List.filterMap_reverse]
      have hl := congrArg List.length this
      rw [hr_len, List.length_append, hql] at hl; omega
    have hsplit_r : r.take (k - 1) = p.filterMap lead ∧ r.drop (k - 1) = q.filterMap lead := by
      have hrp : r = p.filterMap lead ++ q.filterMap lead := by
        rw [← hdb_lead, hdb_eq, List.filterMap_append]
      exact ⟨by rw [hrp, List.take_left' hpl_len], by rw [hrp, List.drop_left' hpl_len]⟩
    -- Check the sign orientation of every `a ≠ j` by comparing `x₀ = ⟨a, 0⟩` and `x₁ = ⟨a, 1⟩`!
    cases isRet
    · left
      refine ⟨by rw [hsplit_r.1, hsplit_r.2]; simp [q], fun a haj hneg => ?_⟩
      have hℓa : ℓ a = 2 := by simp [ℓ, baseLen, hneg]
      let x₀ : Σ c : Fin k, Fin (ℓ c) := ⟨a, ⟨0, by omega⟩⟩
      let x₁ : Σ c : Fin k, Fin (ℓ c) := ⟨a, ⟨1, by omega⟩⟩
      have hmp0 : x₀ ∈ p := List.count_pos_iff.mp (by simp [hpc x₀, x₀, haj])
      have hmp1 : x₁ ∈ p := List.count_pos_iff.mp (by simp [hpc x₁, x₁, haj])
      -- In `inflate`, `firstPos x₀ < firstPos x₁` and `secondPos x₁ < secondPos x₀` (as `ε a =
      -- .neg`).
      have hf01 : firstPos (inflate t.S t.ε ℓ) x₀ < firstPos (inflate t.S t.ε ℓ) x₁ := by
        rw [(inflate_positions t.leximin.1 t.ε ℓ x₀).1,
          (inflate_positions t.leximin.1 t.ε ℓ x₁).1]; simp [x₀, x₁]
      have hs10 : secondPos (inflate t.S t.ε ℓ) x₁ < secondPos (inflate t.S t.ε ℓ) x₀ := by
        rw [(inflate_positions t.leximin.1 t.ε ℓ x₀).2,
          (inflate_positions t.leximin.1 t.ε ℓ x₁).2]; simp [x₀, x₁, hneg, hℓa]
      -- In `db = p ++ p`, `firstPos db x = p.idxOf x` and `secondPos db x = p.length + p.idxOf x`!
      have hdb_pos : ∀ x : Σ c, Fin (ℓ c), x ∈ p →
          firstPos db x = p.idxOf x ∧ secondPos db x = p.length + p.idxOf x := by
        intro x hx
        have hlt := List.idxOf_lt_length_iff.mpr hx
        have hdbc : db.count x = 2 := by
          have : x.1 ≠ j := fun h => by
            have := hpc x; simp [h] at this
            exact absurd (List.count_pos_iff.mpr hx) (by omega)
          let P : (Σ c : Fin k, Fin (ℓ c)) → Bool := fun y => decide (y.1 ≠ j)
          have hpx : P x = true := decide_eq_true this
          change ((inflate t.S t.ε ℓ).filter P).count x = 2
          rw [List.count_filter hpx]
          exact inflate_count t.leximin.1 t.ε ℓ x
        have hdbeq : db = p ++ p := by simpa [q] using hdb_eq
        refine eq_first_and_second_pos hdbc (by omega)
          (by rw [hdbeq]; simp; omega) (by rw [hdbeq]; simp; omega) ?_ ?_
        · simp only [hdbeq]; rw [List.getElem_append_left hlt]; exact List.getElem_idxOf hlt
        · simp only [hdbeq]; rw [List.getElem_append_right (by omega)]
          simp [List.getElem_idxOf hlt]
      -- Filtering `inflate` to `db` strictly preserves order of occurrences!
      have hfilt_ord : ∀ (w₀ : List (Σ c, Fin (ℓ c))) (P : _ → Bool) (y₁ y₂ : _),
          w₀.count y₁ = 2 → w₀.count y₂ = 2 → P y₁ = true → P y₂ = true →
          (firstPos w₀ y₁ < firstPos w₀ y₂ →
            firstPos (w₀.filter P) y₁ < firstPos (w₀.filter P) y₂) ∧
          (secondPos w₀ y₁ < secondPos w₀ y₂ →
            secondPos (w₀.filter P) y₁ < secondPos (w₀.filter P) y₂) := by
        intro w₀ P y₁ y₂ hc1 hc2 hp1 hp2
        have hdrop_f : ∀ m : ℕ, (w₀.filter P).length - ((w₀.drop m).filter P).length =
            ((w₀.take m).filter P).length := fun m => by
          have hlen_f : (w₀.filter P).length =
              ((w₀.take m).filter P).length + ((w₀.drop m).filter P).length := by
            conv_lhs => rw [← List.take_append_drop m w₀]
            rw [List.filter_append, List.length_append]
          omega
        have hmap_pos : ∀ y, w₀.count y = 2 → P y = true →
            firstPos (w₀.filter P) y = ((w₀.take (firstPos w₀ y)).filter P).length ∧
            secondPos (w₀.filter P) y = ((w₀.take (secondPos w₀ y)).filter P).length := by
          intro y hcy hpy
          obtain ⟨h12, h₁, h₂, _, _, _, hsp⟩ := count_two_positions hcy
          have hcf : (w₀.filter P).count y = 2 := by rw [List.count_filter hpy]; exact hcy
          set f₁ := ((w₀.take (firstPos w₀ y)).filter P).length
          set f₂ := ((w₀.take (secondPos w₀ y)).filter P).length
          have htk2 : w₀.take (secondPos w₀ y) = w₀.take (firstPos w₀ y) ++ [y] ++
              (w₀.drop (firstPos w₀ y + 1)).take (secondPos w₀ y - (firstPos w₀ y + 1)) := by
            have hl : (w₀.take (firstPos w₀ y) ++ [y] ++
                (w₀.drop (firstPos w₀ y + 1)).take (secondPos w₀ y - (firstPos w₀ y + 1))).length =
                secondPos w₀ y := by
              have h1w : firstPos w₀ y < w₀.length := h₁
              have h2w : secondPos w₀ y < w₀.length := h₂
              have h12w : firstPos w₀ y < secondPos w₀ y := h12
              simp only [List.length_append, List.length_take, List.length_drop,
                List.length_singleton]; omega
            have hsp2 : w₀ = (w₀.take (firstPos w₀ y) ++ [y] ++
                  (w₀.drop (firstPos w₀ y + 1)).take (secondPos w₀ y - (firstPos w₀ y + 1))) ++
                ([y] ++ w₀.drop (secondPos w₀ y + 1)) := by
              conv_lhs => rw [hsp]
              simp only [List.append_assoc]
            exact (congrArg (List.take (secondPos w₀ y)) hsp2).trans (List.take_left' hl)
          have hflt : f₁ < f₂ := by
            dsimp [f₁, f₂]; rw [htk2]; simp [List.filter_append, hpy]
          have hwf : w₀.filter P = (w₀.take (firstPos w₀ y)).filter P ++ [y] ++
              ((w₀.drop (firstPos w₀ y + 1)).take
                (secondPos w₀ y - (firstPos w₀ y + 1))).filter P ++ [y] ++
              (w₀.drop (secondPos w₀ y + 1)).filter P := by
            conv_lhs => rw [hsp]
            simp [List.filter_append, hpy, List.append_assoc]
          have hf2_eq : f₂ = f₁ + 1 + (((w₀.drop (firstPos w₀ y + 1)).take
              (secondPos w₀ y - (firstPos w₀ y + 1))).filter P).length := by
            dsimp [f₁, f₂]; rw [htk2]; simp [List.filter_append, hpy]; omega
          exact eq_first_and_second_pos hcf hflt
            (by rw [hwf]; simp; omega) (by rw [hwf]; simp; omega)
            (by simp only [hwf, List.append_assoc]
                rw [List.getElem_append_right (le_refl f₁)]; simp [f₁])
            (by have hwf' : w₀.filter P = ((w₀.take (firstPos w₀ y)).filter P ++ [y] ++
                    ((w₀.drop (firstPos w₀ y + 1)).take
                      (secondPos w₀ y - (firstPos w₀ y + 1))).filter P) ++
                    ([y] ++ (w₀.drop (secondPos w₀ y + 1)).filter P) := by
                  rw [hwf]; simp [List.append_assoc]
                simp only [hwf']
                rw [List.getElem_append_right (by simp [f₁] at hf2_eq ⊢; omega)]
                have h0 : f₂ - ((w₀.take (firstPos w₀ y)).filter P ++ [y] ++
                    ((w₀.drop (firstPos w₀ y + 1)).take
                      (secondPos w₀ y - (firstPos w₀ y + 1))).filter P).length = 0 := by
                  simp [f₁] at hf2_eq ⊢; omega
                simp only [h0, List.singleton_append, List.getElem_cons_zero])
        have htk_strict : ∀ m₁ m₂, m₁ < m₂ → m₂ ≤ w₀.length →
            (∀ hm₁ : m₁ < w₀.length, P w₀[m₁] = true) →
            ((w₀.take m₁).filter P).length < ((w₀.take m₂).filter P).length := by
          intro m₁ m₂ hlt hm₂ hpm
          have htk : w₀.take m₂ = w₀.take m₁ ++ [w₀[m₁]'(by omega)] ++
              (w₀.drop (m₁ + 1)).take (m₂ - (m₁ + 1)) := by
            have : m₂ = m₁ + (m₂ - m₁) := by omega
            conv_lhs => rw [this, List.take_add, List.drop_eq_getElem_cons (by omega)]
            have : m₂ - m₁ = (m₂ - (m₁ + 1)) + 1 := by omega
            rw [this, List.take_succ_cons, List.append_assoc]; rfl
          rw [htk]
          simp only [List.filter_append, List.filter_cons_of_pos (hpm (by omega)),
            List.filter_nil, List.length_append, List.length_singleton]; omega
        obtain ⟨h1f, h1s⟩ := hmap_pos y₁ hc1 hp1
        obtain ⟨h2f, h2s⟩ := hmap_pos y₂ hc2 hp2
        refine ⟨fun h => ?_, fun h => ?_⟩
        · rw [h1f, h2f]
          exact htk_strict _ _ h (le_of_lt (count_two_positions hc2).2.1) fun _ => by
            rw [(count_two_positions hc1).2.2.2.1]; exact hp1
        · rw [h1s, h2s]
          exact htk_strict _ _ h (le_of_lt (count_two_positions hc2).2.2.1) fun _ => by
            rw [(count_two_positions hc1).2.2.2.2.1]; exact hp1
      have hfo := hfilt_ord (inflate t.S t.ε ℓ) (fun x => x.1 ≠ j) x₀ x₁
        (inflate_count t.leximin.1 t.ε ℓ x₀) (inflate_count t.leximin.1 t.ε ℓ x₁)
        (by simp [x₀, haj]) (by simp [x₁, haj])
      have hfo' := hfilt_ord (inflate t.S t.ε ℓ) (fun x => x.1 ≠ j) x₁ x₀
        (inflate_count t.leximin.1 t.ε ℓ x₁) (inflate_count t.leximin.1 t.ε ℓ x₀)
        (by simp [x₁, haj]) (by simp [x₀, haj])
      have hd1 := hfo.1 hf01
      have hd2 := hfo'.2 hs10
      change firstPos db x₀ < firstPos db x₁ at hd1
      change secondPos db x₁ < secondPos db x₀ at hd2
      rw [(hdb_pos x₀ hmp0).1, (hdb_pos x₁ hmp1).1] at hd1
      rw [(hdb_pos x₁ hmp1).2, (hdb_pos x₀ hmp0).2] at hd2
      omega
    · right
      refine ⟨by rw [hsplit_r.1, hsplit_r.2]; simp [q, List.filterMap_reverse],
        fun a haj hpos => ?_⟩
      have hℓa : ℓ a = 2 := by simp [ℓ, baseLen, hpos]
      have hnneg : t.ε a ≠ .neg := by rw [hpos]; decide
      let x₀ : Σ c : Fin k, Fin (ℓ c) := ⟨a, ⟨0, by omega⟩⟩
      let x₁ : Σ c : Fin k, Fin (ℓ c) := ⟨a, ⟨1, by omega⟩⟩
      have hmp0 : x₀ ∈ p := List.count_pos_iff.mp (by simp [hpc x₀, x₀, haj])
      have hmp1 : x₁ ∈ p := List.count_pos_iff.mp (by simp [hpc x₁, x₁, haj])
      have hpnodup : p.Nodup := List.nodup_iff_count_le_one.mpr fun x => by
        rw [hpc x]; split_ifs <;> omega
      have hdb_pos : ∀ x : Σ c, Fin (ℓ c), x ∈ p →
          firstPos db x = p.idxOf x ∧ secondPos db x = p.length + (p.length - 1 - p.idxOf x) := by
        intro x hx
        have hlt := List.idxOf_lt_length_iff.mpr hx
        have hdbc : db.count x = 2 := by
          have : x.1 ≠ j := fun h => by
            have := hpc x; simp [h] at this
            exact absurd (List.count_pos_iff.mpr hx) (by omega)
          let P : (Σ c : Fin k, Fin (ℓ c)) → Bool := fun y => decide (y.1 ≠ j)
          have hpx : P x = true := decide_eq_true this
          change ((inflate t.S t.ε ℓ).filter P).count x = 2
          rw [List.count_filter hpx]
          exact inflate_count t.leximin.1 t.ε ℓ x
        have hdbeq : db = p ++ p.reverse := by simpa [q] using hdb_eq
        refine eq_first_and_second_pos hdbc (by omega)
          (by rw [hdbeq]; simp; omega) (by rw [hdbeq]; simp; omega) ?_ ?_
        · simp only [hdbeq]; rw [List.getElem_append_left hlt]; exact List.getElem_idxOf hlt
        · simp only [hdbeq]; rw [List.getElem_append_right (by omega)]
          simp [show p.length - 1 - (p.length - 1 - p.idxOf x) = p.idxOf x by omega,
            List.getElem_idxOf hlt]
      -- In `inflate`, both `firstPos x₀ < firstPos x₁` and `secondPos x₀ < secondPos x₁`, and both
      -- inequalities survive filtering to `db`!
      have hf01 : firstPos (inflate t.S t.ε ℓ) x₀ < firstPos (inflate t.S t.ε ℓ) x₁ := by
        rw [(inflate_positions t.leximin.1 t.ε ℓ x₀).1,
          (inflate_positions t.leximin.1 t.ε ℓ x₁).1]; simp [x₀, x₁]
      have hs01 : secondPos (inflate t.S t.ε ℓ) x₀ < secondPos (inflate t.S t.ε ℓ) x₁ := by
        rw [(inflate_positions t.leximin.1 t.ε ℓ x₀).2,
          (inflate_positions t.leximin.1 t.ε ℓ x₁).2]; simp [x₀, x₁, hnneg]
      have hmap_pos : ∀ y : Σ c, Fin (ℓ c), y.1 ≠ j →
          firstPos db y = (((inflate t.S t.ε ℓ).take
            (firstPos (inflate t.S t.ε ℓ) y)).filter (fun x => x.1 ≠ j)).length ∧
          secondPos db y = (((inflate t.S t.ε ℓ).take
            (secondPos (inflate t.S t.ε ℓ) y)).filter (fun x => x.1 ≠ j)).length := by
        intro y hy
        let w₀ := inflate t.S t.ε ℓ
        set P : (Σ c, Fin (ℓ c)) → Bool := fun x => x.1 ≠ j
        have hcy := inflate_count t.leximin.1 t.ε ℓ y
        have hpy : P y = true := decide_eq_true hy
        obtain ⟨h12, h₁, h₂, _, _, _, hsp⟩ := count_two_positions hcy
        have hcf : db.count y = 2 := by
          change (w₀.filter P).count y = 2; rw [List.count_filter hpy]; exact hcy
        have h1w : firstPos w₀ y < w₀.length := h₁
        have h2w : secondPos w₀ y < w₀.length := h₂
        have h12w : firstPos w₀ y < secondPos w₀ y := h12
        have hsp' : w₀ = w₀.take (firstPos w₀ y) ++ [y] ++
            (w₀.drop (firstPos w₀ y + 1)).take (secondPos w₀ y - (firstPos w₀ y + 1)) ++
            [y] ++ w₀.drop (secondPos w₀ y + 1) := hsp
        have htk2 : w₀.take (secondPos w₀ y) = w₀.take (firstPos w₀ y) ++ [y] ++
            (w₀.drop (firstPos w₀ y + 1)).take (secondPos w₀ y - (firstPos w₀ y + 1)) := by
          refine (congrArg (List.take (secondPos w₀ y)) hsp').trans ?_
          rw [show w₀.take (firstPos w₀ y) ++ [y] ++
              (w₀.drop (firstPos w₀ y + 1)).take (secondPos w₀ y - (firstPos w₀ y + 1)) ++
              [y] ++ w₀.drop (secondPos w₀ y + 1) =
              (w₀.take (firstPos w₀ y) ++ [y] ++
                (w₀.drop (firstPos w₀ y + 1)).take (secondPos w₀ y - (firstPos w₀ y + 1))) ++
              ([y] ++ w₀.drop (secondPos w₀ y + 1)) by simp [List.append_assoc],
            List.take_left' (by
              have hl1 : (w₀.take (firstPos w₀ y)).length = firstPos w₀ y :=
                List.length_take_of_le (le_of_lt h1w)
              have hl2 : ((w₀.drop (firstPos w₀ y + 1)).take
                  (secondPos w₀ y - (firstPos w₀ y + 1))).length =
                  secondPos w₀ y - (firstPos w₀ y + 1) :=
                List.length_take_of_le (by rw [List.length_drop]; omega)
              rw [List.length_append, List.length_append, hl1, hl2, List.length_singleton]
              omega)]
        have hwf : db = (w₀.take (firstPos w₀ y)).filter P ++ [y] ++
            ((w₀.drop (firstPos w₀ y + 1)).take
              (secondPos w₀ y - (firstPos w₀ y + 1))).filter P ++ [y] ++
            (w₀.drop (secondPos w₀ y + 1)).filter P := by
          change w₀.filter P = _; conv_lhs => rw [hsp']
          simp [List.filter_append, hpy, List.append_assoc]
        have hlen_y : ([y].filter P).length = 1 := by
          rw [List.filter_cons_of_pos (p := P) hpy]; rfl
        have hlen_s : ([y] : List (Σ c, Fin (ℓ c))).length = 1 := rfl
        have htk2_l : ((w₀.take (secondPos w₀ y)).filter P).length =
            ((w₀.take (firstPos w₀ y)).filter P).length + 1 +
            (((w₀.drop (firstPos w₀ y + 1)).take
              (secondPos w₀ y - (firstPos w₀ y + 1))).filter P).length := by
          rw [htk2]; simp only [List.filter_append, List.length_append, hlen_y]
        have hwf_l : db.length =
            ((w₀.take (firstPos w₀ y)).filter P).length + 1 +
            (((w₀.drop (firstPos w₀ y + 1)).take
              (secondPos w₀ y - (firstPos w₀ y + 1))).filter P).length + 1 +
            ((w₀.drop (secondPos w₀ y + 1)).filter P).length := by
          rw [hwf]; simp only [List.length_append, hlen_s]
        have hlt_12 : ((w₀.take (firstPos w₀ y)).filter P).length <
            ((w₀.take (secondPos w₀ y)).filter P).length := by rw [htk2_l]; omega
        have hlt_1d : ((w₀.take (firstPos w₀ y)).filter P).length < db.length := by
          rw [hwf_l]; omega
        have hlt_2d : ((w₀.take (secondPos w₀ y)).filter P).length < db.length := by
          rw [htk2_l, hwf_l]; omega
        refine eq_first_and_second_pos hcf hlt_12 hlt_1d hlt_2d
          (by simp only [hwf, List.append_assoc]; rw [List.getElem_append_right le_rfl]; simp)
          (by have hwf' : db = ((w₀.take (firstPos w₀ y)).filter P ++ [y] ++
                  ((w₀.drop (firstPos w₀ y + 1)).take
                    (secondPos w₀ y - (firstPos w₀ y + 1))).filter P) ++
                  ([y] ++ (w₀.drop (secondPos w₀ y + 1)).filter P) := by
                rw [hwf]; simp [List.append_assoc]
              have hfl2 : ((w₀.take (secondPos w₀ y)).filter P).length =
                  ((w₀.take (firstPos w₀ y)).filter P ++ [y] ++
                    ((w₀.drop (firstPos w₀ y + 1)).take
                      (secondPos w₀ y - (firstPos w₀ y + 1))).filter P).length := by
                rw [htk2]; simp [List.filter_append, hpy]
              simp only [hwf']
              rw [List.getElem_append_right (le_of_eq hfl2.symm)]
              simp [hfl2])
      have hstrict : ∀ m₁ m₂ (hm₁ : m₁ < (inflate t.S t.ε ℓ).length),
          m₁ < m₂ → m₂ ≤ (inflate t.S t.ε ℓ).length →
          ((inflate t.S t.ε ℓ)[m₁]).1 ≠ j →
          (((inflate t.S t.ε ℓ).take m₁).filter (fun x => x.1 ≠ j)).length <
            (((inflate t.S t.ε ℓ).take m₂).filter (fun x => x.1 ≠ j)).length := by
        intro m₁ m₂ hm₁ hlt hm₂ hne
        have htk : (inflate t.S t.ε ℓ).take m₂ =
            (inflate t.S t.ε ℓ).take m₁ ++ [(inflate t.S t.ε ℓ)[m₁]] ++
            ((inflate t.S t.ε ℓ).drop (m₁ + 1)).take (m₂ - (m₁ + 1)) := by
          conv_lhs => rw [show m₂ = m₁ + (m₂ - m₁) by omega, List.take_add,
            List.drop_eq_getElem_cons hm₁, show m₂ - m₁ = (m₂ - (m₁ + 1)) + 1 by omega,
            List.take_succ_cons]
          simp only [List.append_assoc, List.singleton_append]
        have hlen_m : (([(inflate t.S t.ε ℓ)[m₁]]).filter
            (fun x : Σ c, Fin (ℓ c) => decide (x.1 ≠ j))).length = 1 := by
          rw [List.filter_cons_of_pos (p := fun x : Σ c, Fin (ℓ c) => decide (x.1 ≠ j))
            (decide_eq_true hne)]; rfl
        rw [htk]; simp only [List.filter_append, List.length_append, hlen_m]; omega
      have c0 := count_two_positions (inflate_count t.leximin.1 t.ε ℓ x₀)
      have c1 := count_two_positions (inflate_count t.leximin.1 t.ε ℓ x₁)
      have hd1 : firstPos db x₀ < firstPos db x₁ := by
        rw [(hmap_pos x₀ haj).1, (hmap_pos x₁ haj).1]
        exact hstrict _ _ c0.2.1 hf01 (le_of_lt c1.2.1) (by rw [c0.2.2.2.1]; exact haj)
      have hd2 : secondPos db x₀ < secondPos db x₁ := by
        rw [(hmap_pos x₀ haj).2, (hmap_pos x₁ haj).2]
        exact hstrict _ _ c0.2.2.1 hs01 (le_of_lt c1.2.2.1) (by rw [c0.2.2.2.2.1]; exact haj)
      rw [(hdb_pos x₀ hmp0).1, (hdb_pos x₁ hmp1).1] at hd1
      rw [(hdb_pos x₀ hmp0).2, (hdb_pos x₁ hmp1).2] at hd2
      have := List.idxOf_lt_length_iff.mpr hmp1
      omega
  · exact deletesToPI1_imp_split t hk j

/-! ### Decidable template criterion and exact 19-skeleton enumeration for `k ∈ {2, 3, 4}` -/

/-- Decidable check for `IsLeximin S` via counts and strictly increasing first occurrences. -/
def isLeximinBool {k : ℕ} (S : List (Fin k)) : Bool :=
  (List.finRange k).all (fun a => S.count a == 2) &&
  (List.finRange k).all (fun a => (List.finRange k).all fun b =>
    if a < b then decide (S.idxOf a < S.idxOf b) else true)

lemma isLeximinBool_eq_true_iff {k : ℕ} (S : List (Fin k)) :
    isLeximinBool S = true ↔ IsLeximin S := by
  rw [isLeximin_iff_idxOf]
  simp only [isLeximinBool, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    beq_iff_eq, forall_const]
  refine and_congr Iff.rfl ⟨fun h a b hab => ?_, fun h a b => ?_⟩
  · simpa [hab] using h a b
  · split_ifs with hab
    · exact decide_eq_true (h a b hab)
    · rfl

/-- Decidable check for `IsBondFree S ε`. -/
def isBondFreeBool {k : ℕ} (S : List (Fin k)) (ε : Fin k → BlockSign) : Bool :=
  (List.range (k - 1)).all fun j =>
    if hj : j + 1 < k then
      let a : Fin k := ⟨j, Nat.lt_of_succ_lt hj⟩
      let b : Fin k := ⟨j + 1, hj⟩
      !decide (firstPos S b = firstPos S a + 1 ∧
        ((secondPos S b = secondPos S a + 1 ∧ ε a ≠ .neg ∧ ε b ≠ .neg) ∨
         (secondPos S a = secondPos S b + 1 ∧ ε a ≠ .pos ∧ ε b ≠ .pos)))
    else true

lemma isBondFreeBool_eq_true_iff {k : ℕ} (S : List (Fin k)) (ε : Fin k → BlockSign) :
    isBondFreeBool S ε = true ↔ IsBondFree S ε := by
  simp only [isBondFreeBool, List.all_eq_true, List.mem_range, IsBondFree, IsBondedAt]
  constructor
  · intro h j ⟨hj, hrest⟩
    have := h j (by omega)
    simp [dif_pos hj, hrest] at this
  · intro h j hj
    have hj' : j + 1 < k := by omega
    rw [dif_pos hj']
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    intro hrest; exact h j ⟨hj', hrest⟩

/-- Decidable check for `∃ j : Fin k, deletesToPI1 S ε j`. -/
def hasPI1DeletionBool {k : ℕ} (S : List (Fin k)) (ε : Fin k → BlockSign) : Bool :=
  (List.finRange k).any fun j =>
    let r := S.filter (· ≠ j)
    (decide (r.take (k - 1) = r.drop (k - 1)) &&
      (List.finRange k).all (fun a => decide (a ≠ j → ε a ≠ .neg))) ||
    (decide (r.take (k - 1) = (r.drop (k - 1)).reverse) &&
      (List.finRange k).all (fun a => decide (a ≠ j → ε a ≠ .pos)))

lemma hasPI1DeletionBool_eq_true_iff {k : ℕ} (S : List (Fin k)) (ε : Fin k → BlockSign) :
    hasPI1DeletionBool S ε = true ↔ ∃ j : Fin k, deletesToPI1 S ε j := by
  simp only [hasPI1DeletionBool, deletesToPI1, List.any_eq_true, List.mem_finRange, true_and,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine exists_congr fun j => or_congr (and_congr_right fun _ => ?_) (and_congr_right fun _ => ?_)
  · exact ⟨fun h a haj => h a trivial haj, fun h a _ haj => h a haj⟩
  · exact ⟨fun h a haj => h a trivial haj, fun h a _ haj => h a haj⟩

/-- Insert two copies of `j` at gap positions `i₁ ≤ i₂` into a base word `r`
of length `2(k - 1)`. -/
def insertPair {k : ℕ} (r : List (Fin k)) (j : Fin k) (i₁ i₂ : ℕ) : List (Fin k) :=
  r.take i₁ ++ [j] ++ (r.drop i₁).take (i₂ - i₁) ++ [j] ++ r.drop i₂

/-- Base repeat and return words on `Fin k \ {j}` in ascending first-appearance order. -/
def baseOuter (k : ℕ) (j : Fin k) (isRet : Bool) : List (Fin k) :=
  let L := (List.finRange k).filter (· ≠ j)
  if isRet then L ++ L.reverse else L ++ L

/-- Every `(S, ε)` with `IsLeximin S` and `deletesToPI1 S ε j` equals `insertPair (baseOuter k j b)
j i₁ i₂` for some `b : Bool` and `0 ≤ i₁ ≤ i₂ ≤ 2 * (k - 1)`. -/
private lemma eq_insertPair_of_deletesToPI1 {k : ℕ} (hk : 2 ≤ k) {S : List (Fin k)}
    (hS : IsLeximin S) {ε : Fin k → BlockSign} {j : Fin k} (hdel : deletesToPI1 S ε j) :
    ∃ (isRet : Bool) (i₁ i₂ : ℕ), i₁ ≤ i₂ ∧ i₂ ≤ 2 * (k - 1) ∧
      S = insertPair (baseOuter k j isRet) j i₁ i₂ ∧
      (if isRet then ∀ a : Fin k, a ≠ j → ε a ≠ .pos
       else ∀ a : Fin k, a ≠ j → ε a ≠ .neg) := by
  obtain ⟨hSd, hSord⟩ := isLeximin_iff_idxOf.mp hS
  set r := S.filter (· ≠ j)
  obtain ⟨h12, h₁, h₂, _, _, _, hsp⟩ := count_two_positions (hSd j)
  let u := S.take (firstPos S j)
  let v := (S.drop (firstPos S j + 1)).take (secondPos S j - (firstPos S j + 1))
  let z := S.drop (secondPos S j + 1)
  have hS_uvz : S = u ++ [j] ++ v ++ [j] ++ z := hsp
  have hnj : j ∉ u ∧ j ∉ v ∧ j ∉ z := by
    have hc := hSd j; conv_lhs at hc => rw [hS_uvz]
    simp only [List.count_append, List.count_singleton_self] at hc
    exact ⟨List.count_eq_zero.mp (by omega), List.count_eq_zero.mp (by omega),
      List.count_eq_zero.mp (by omega)⟩
  have hr_uvz : r = u ++ v ++ z := by
    change S.filter (· ≠ j) = _; conv_lhs => rw [hS_uvz]
    have hk' : ∀ s : List (Fin k), j ∉ s → s.filter (· ≠ j) = s := fun s hs =>
      List.filter_eq_self.mpr fun a ha => decide_eq_true fun h => hs (h ▸ ha)
    have hfj : ([j] : List (Fin k)).filter (· ≠ j) = [] := by simp
    simp only [List.filter_append, hk' u hnj.1, hk' v hnj.2.1, hk' z hnj.2.2, hfj,
      List.nil_append, List.append_assoc]
  have hr_len : r.length = 2 * (k - 1) := by
    have hSl := hSd.length_eq; rw [hS_uvz] at hSl; rw [hr_uvz]
    simp only [List.length_append, List.length_singleton] at hSl ⊢; omega
  have hins : S = insertPair r j u.length (u.length + v.length) := by
    dsimp [insertPair]
    have ht1 : r.take u.length = u := by rw [hr_uvz]; simp [List.append_assoc]
    have ht2 : (r.drop u.length).take v.length = v := by
      rw [hr_uvz, List.append_assoc, List.drop_left' rfl, List.take_left' rfl]
    have ht3 : r.drop (u.length + v.length) = z := by rw [hr_uvz, List.drop_left' (by simp)]
    rw [ht1, show u.length + v.length - u.length = v.length by omega, ht2, ht3, hS_uvz]
  -- Show `r.take (k - 1) = (List.finRange (k - 1)).map j.succAbove` because `r.take (k - 1)` has
  -- each `a ≠ j` once and in strictly increasing order!
  have hL_eq : (r.take (k - 1) = r.drop (k - 1) ∨ r.take (k - 1) = (r.drop (k - 1)).reverse) →
      r.take (k - 1) = (List.finRange k).filter (· ≠ j) := by
    intro hhalf
    set L := r.take (k - 1)
    have hL_cnt : ∀ a : Fin k, L.count a = if a = j then 0 else 1 := by
      intro a
      have hrc : r.count a = if a = j then 0 else 2 := by
        by_cases h : a = j
        · subst h; simp [r, List.count_eq_zero]
        · simp [r, hSd a, h]
      have hRc : (r.drop (k - 1)).count a = L.count a := by
        rcases hhalf with h | h
        · rw [← h]
        · have hc' := congrArg (List.count a) h; rw [List.count_reverse] at hc'; exact hc'.symm
      rw [← List.take_append_drop (k - 1) r, List.count_append, hRc] at hrc
      change L.count a + L.count a = _ at hrc
      by_cases h : a = j <;> simp only [h, ↓reduceIte] at hrc ⊢ <;> omega
    have hL_nd : L.Nodup := List.nodup_iff_count_le_one.mpr fun a => by
      rw [hL_cnt a]; split_ifs <;> omega
    have hL_sorted : List.Pairwise (· < ·) L := by
      rw [List.pairwise_iff_getElem]
      intro m₁ m₂ hm₁ hm₂ hlt
      by_contra hge
      have hL_inj := List.nodup_iff_injective_getElem.mp hL_nd
      have hne : L[m₁] ≠ L[m₂] := fun h =>
        absurd (congrArg Fin.val (@hL_inj ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ h)) (ne_of_lt hlt)
      have hba : L[m₂] < L[m₁] := lt_of_le_of_ne (le_of_not_gt hge) hne.symm
      have hord_S : S.idxOf L[m₂] < S.idxOf L[m₁] := hSord _ _ hba
      -- Filtering preserves strict `idxOf` order, and in `r = L ++ _`, `r.idxOf L[m] = m`!
      have hr_idx : ∀ m (hm : m < L.length), r.idxOf L[m] = m := fun m hm => by
        rw [← List.take_append_drop (k - 1) r, List.idxOf_append_of_mem (List.getElem_mem hm)]
        have hL_inj := List.nodup_iff_injective_getElem.mp hL_nd
        have hi : L.idxOf L[m] < L.length := List.idxOf_lt_length_iff.mpr (List.getElem_mem hm)
        exact congrArg Fin.val (@hL_inj ⟨L.idxOf L[m], hi⟩ ⟨m, hm⟩ (List.getElem_idxOf hi))
      have hfilt_lt : ∀ (l : List (Fin k)) (x y : Fin k), x ∈ l → y ∈ l →
          x ≠ j → y ≠ j → l.idxOf x < l.idxOf y →
          (l.filter (· ≠ j)).idxOf x < (l.filter (· ≠ j)).idxOf y := by
        intro l x y hx hy hxj hyj hxy
        induction l with
        | nil => simp at hx
        | cons c cs ih =>
          by_cases hcx : c = x
          · subst hcx
            have hne' : c ≠ y := fun h => by subst h; exact lt_irrefl _ hxy
            rw [List.filter_cons_of_pos (p := (· ≠ j)) (decide_eq_true hxj),
              List.idxOf_cons_self, List.idxOf_cons_ne _ hne']
            exact Nat.succ_pos _
          · by_cases hcy : c = y
            · cases hcy; rw [List.idxOf_cons_self] at hxy; omega
            · rw [List.idxOf_cons_ne _ hcx, List.idxOf_cons_ne _ hcy] at hxy
              have hrec := ih ((List.mem_cons.mp hx).resolve_left (Ne.symm hcx))
                ((List.mem_cons.mp hy).resolve_left (Ne.symm hcy))
                (Nat.lt_of_succ_lt_succ hxy)
              by_cases hcj : c = j
              · rw [List.filter_cons_of_neg (p := (· ≠ j)) (by simp [hcj])]; exact hrec
              · rw [List.filter_cons_of_pos (p := (· ≠ j)) (decide_eq_true hcj),
                  List.idxOf_cons_ne _ hcx, List.idxOf_cons_ne _ hcy]
                exact Nat.succ_lt_succ hrec
      have hj1 : L[m₁] ≠ j := fun h => by
        have hc0 : L.count L[m₁] = 0 := by rw [hL_cnt L[m₁], if_pos h]
        have hcp : 0 < L.count L[m₁] := List.count_pos_iff.mpr (List.getElem_mem hm₁)
        omega
      have hj2 : L[m₂] ≠ j := fun h => by
        have hc0 : L.count L[m₂] = 0 := by rw [hL_cnt L[m₂], if_pos h]
        have hcp : 0 < L.count L[m₂] := List.count_pos_iff.mpr (List.getElem_mem hm₂)
        omega
      have := hfilt_lt S L[m₂] L[m₁] (hSd.mem _) (hSd.mem _) hj2 hj1 hord_S
      change r.idxOf L[m₂] < r.idxOf L[m₁] at this
      rw [hr_idx m₂ hm₂, hr_idx m₁ hm₁] at this; omega
    let R₀ := (List.finRange k).filter (· ≠ j)
    have hR₀_sorted : List.Pairwise (· < ·) R₀ := (List.pairwise_lt_finRange k).filter _
    refine List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => (lt_asymm h1 h2).elim)
      hL_sorted hR₀_sorted ?_
    refine (List.perm_ext_iff_of_nodup hL_nd hR₀_sorted.nodup).mpr fun a => ?_
    simp only [← List.count_pos_iff, hL_cnt a]
    by_cases h : a = j <;> simp [R₀, h]
  have hi2 : u.length + v.length ≤ 2 * (k - 1) := by rw [← hr_len, hr_uvz]; simp
  rcases hdel with ⟨hLR, hnneg⟩ | ⟨hLR, hnpos⟩
  · have hL := hL_eq (Or.inl hLR)
    have hreq : r = baseOuter k j false := by
      rw [← List.take_append_drop (k - 1) r, ← hLR, hL]; rfl
    exact ⟨false, u.length, u.length + v.length, by omega, hi2, hreq ▸ hins, by simpa using hnneg⟩
  · have hL := hL_eq (Or.inr hLR)
    have hreq : r = baseOuter k j true := by
      have hR : r.drop (k - 1) = (r.take (k - 1)).reverse := by rw [hLR, List.reverse_reverse]
      rw [← List.take_append_drop (k - 1) r, hR, hL]; rfl
    exact ⟨true, u.length, u.length + v.length, by omega, hi2, hreq ▸ hins, by simpa using hnpos⟩

/-- The `3` underlying leximin skeletons of size `2` supporting bond-free `PI = 2` templates. -/
def skeletons2 : List (List (Fin 2)) :=
  [[0, 0, 1, 1], [0, 1, 0, 1], [0, 1, 1, 0]]

/-- The `10` underlying leximin skeletons of size `3` supporting bond-free `PI = 2` templates. -/
def skeletons3 : List (List (Fin 3)) :=
  [[0, 1, 0, 2, 1, 2], [0, 1, 0, 2, 2, 1], [0, 1, 1, 2, 0, 2], [0, 1, 1, 2, 2, 0],
   [0, 1, 2, 0, 1, 2], [0, 1, 2, 0, 2, 1], [0, 1, 2, 1, 0, 2], [0, 1, 2, 1, 2, 0],
   [0, 1, 2, 2, 0, 1], [0, 1, 2, 2, 1, 0]]

/-- The `6` underlying leximin skeletons of size `4` supporting bond-free `PI = 2` templates. -/
def skeletons4 : List (List (Fin 4)) :=
  [[0, 1, 2, 0, 3, 1, 3, 2], [0, 1, 2, 1, 3, 0, 2, 3],
   [0, 1, 2, 1, 3, 3, 2, 0], [0, 1, 2, 2, 3, 1, 3, 0],
   [0, 1, 2, 3, 0, 2, 1, 3], [0, 1, 2, 3, 3, 1, 2, 0]]

/-- Exhaustive boundary-separation classification of skeletons for `k = 2, 3, 4`: every valid
insertion `insertPair (baseOuter k j b) j i₁ i₂` that is leximin and bond-free lies in
`skeletons2`, `skeletons3`, or `skeletons4` respectively. -/
private lemma mem_skeletons2 {S : List (Fin 2)} {ε : Fin 2 → BlockSign}
    (hS : IsLeximin S) (hbf : IsBondFree S ε) (hpi : templatePI S ε = 2) :
    S ∈ skeletons2 := by
  obtain ⟨j, hdel⟩ := (templatePI_eq_two_iff ⟨S, ε, hS, hbf⟩ le_rfl).mp hpi
  obtain ⟨b, i₁, i₂, h12, h2, rfl, _⟩ := eq_insertPair_of_deletesToPI1 le_rfl hS hdel
  have hlex : isLeximinBool (insertPair (baseOuter 2 j b) j i₁ i₂) = true :=
    (isLeximinBool_eq_true_iff _).mpr hS
  revert hlex
  have : ∀ (j : Fin 2) (b : Bool) (i₁ : Fin 3) (i₂ : Fin 3), i₁.1 ≤ i₂.1 →
      isLeximinBool (insertPair (baseOuter 2 j b) j i₁.1 i₂.1) = true →
      insertPair (baseOuter 2 j b) j i₁.1 i₂.1 ∈ skeletons2 := by decide
  exact this j b ⟨i₁, by omega⟩ ⟨i₂, by omega⟩ h12

private lemma mem_skeletons3 {S : List (Fin 3)} {ε : Fin 3 → BlockSign}
    (hS : IsLeximin S) (hbf : IsBondFree S ε) (hpi : templatePI S ε = 2) :
    S ∈ skeletons3 := by
  obtain ⟨j, hdel⟩ := (templatePI_eq_two_iff ⟨S, ε, hS, hbf⟩ (by omega)).mp hpi
  obtain ⟨b, i₁, i₂, h12, h2, rfl, hsgn⟩ := eq_insertPair_of_deletesToPI1 (by omega) hS hdel
  -- `isBondFreeBool` still holds when we replace `ε a` (`a ≠ j`) by `.zero`? Wait: setting
  -- `ε' a := if a = j then .pos else .pos` (for `b = false`) preserves every `≠ .neg` bond!
  have hlex : isLeximinBool (insertPair (baseOuter 3 j b) j i₁ i₂) = true :=
    (isLeximinBool_eq_true_iff _).mpr hS
  -- Keep only gap pairs that do not leave the two non-`j` symbols bonded!
  have hnb : ¬ ∃ (c : Fin 2),
      let S₀ := insertPair (baseOuter 3 j b) j i₁ i₂
      let a₁ : Fin 3 := ⟨c.1, by omega⟩
      let a₂ : Fin 3 := ⟨c.1 + 1, by omega⟩
      a₁ ≠ j ∧ a₂ ≠ j ∧ firstPos S₀ a₂ = firstPos S₀ a₁ + 1 ∧
        (if b then secondPos S₀ a₁ = secondPos S₀ a₂ + 1
         else secondPos S₀ a₂ = secondPos S₀ a₁ + 1) := by
    rintro ⟨c, ha1, ha2, hf, hs⟩
    apply hbf c.1
    refine ⟨by omega, hf, ?_⟩
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at hs hsgn
      exact Or.inl ⟨hs, hsgn _ ha1, hsgn _ ha2⟩
    · simp only [↓reduceIte] at hs hsgn
      exact Or.inr ⟨hs, hsgn _ ha1, hsgn _ ha2⟩
  have hfin : ∀ (j : Fin 3) (b : Bool) (i₁ i₂ : Fin 5), i₁.1 ≤ i₂.1 →
      isLeximinBool (insertPair (baseOuter 3 j b) j i₁.1 i₂.1) = true →
      (¬ ∃ (c : Fin 2),
        let S₀ := insertPair (baseOuter 3 j b) j i₁.1 i₂.1
        let a₁ : Fin 3 := ⟨c.1, Nat.lt_trans c.2 (Nat.lt_succ_self 2)⟩
        let a₂ : Fin 3 := ⟨c.1 + 1, Nat.succ_lt_succ c.2⟩
        a₁ ≠ j ∧ a₂ ≠ j ∧ firstPos S₀ a₂ = firstPos S₀ a₁ + 1 ∧
          (if b then secondPos S₀ a₁ = secondPos S₀ a₂ + 1
           else secondPos S₀ a₂ = secondPos S₀ a₁ + 1)) →
      insertPair (baseOuter 3 j b) j i₁.1 i₂.1 ∈ skeletons3 := by decide
  exact hfin j b ⟨i₁, by omega⟩ ⟨i₂, by omega⟩ h12 hlex hnb

private lemma mem_skeletons4 {S : List (Fin 4)} {ε : Fin 4 → BlockSign}
    (hS : IsLeximin S) (hbf : IsBondFree S ε) (hpi : templatePI S ε = 2) :
    S ∈ skeletons4 := by
  obtain ⟨j, hdel⟩ := (templatePI_eq_two_iff ⟨S, ε, hS, hbf⟩ (by omega)).mp hpi
  obtain ⟨b, i₁, i₂, h12, h2, rfl, hsgn⟩ := eq_insertPair_of_deletesToPI1 (by omega) hS hdel
  have hlex : isLeximinBool (insertPair (baseOuter 4 j b) j i₁ i₂) = true :=
    (isLeximinBool_eq_true_iff _).mpr hS
  have hnb : ¬ ∃ (c : Fin 3),
      let S₀ := insertPair (baseOuter 4 j b) j i₁ i₂
      let a₁ : Fin 4 := ⟨c.1, by omega⟩
      let a₂ : Fin 4 := ⟨c.1 + 1, by omega⟩
      a₁ ≠ j ∧ a₂ ≠ j ∧ firstPos S₀ a₂ = firstPos S₀ a₁ + 1 ∧
        (if b then secondPos S₀ a₁ = secondPos S₀ a₂ + 1
         else secondPos S₀ a₂ = secondPos S₀ a₁ + 1) := by
    rintro ⟨c, ha1, ha2, hf, hs⟩
    apply hbf c.1
    refine ⟨by omega, hf, ?_⟩
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at hs hsgn
      exact Or.inl ⟨hs, hsgn _ ha1, hsgn _ ha2⟩
    · simp only [↓reduceIte] at hs hsgn
      exact Or.inr ⟨hs, hsgn _ ha1, hsgn _ ha2⟩
  -- For `k = 4`, the two non-`j` internal boundaries force `(i₁, i₂)` into the 4 boundary-hitting
  -- pairs `{(1, 2), (1, 5), (2, 4), (4, 5)}` (for `b = false`) or `{(1, 2), (1, 4), (2, 5), (4,
  -- 5)}`
  -- (for `b = true`), yielding the exact `6` skeletons of `skeletons4`.
  have hfin : ∀ (j : Fin 4) (b : Bool) (i₁ i₂ : Fin 7), i₁.1 ≤ i₂.1 →
      isLeximinBool (insertPair (baseOuter 4 j b) j i₁.1 i₂.1) = true →
      (¬ ∃ (c : Fin 3),
        let S₀ := insertPair (baseOuter 4 j b) j i₁.1 i₂.1
        let a₁ : Fin 4 := ⟨c.1, Nat.lt_trans c.2 (Nat.lt_succ_self 3)⟩
        let a₂ : Fin 4 := ⟨c.1 + 1, Nat.succ_lt_succ c.2⟩
        a₁ ≠ j ∧ a₂ ≠ j ∧ firstPos S₀ a₂ = firstPos S₀ a₁ + 1 ∧
          (if b then secondPos S₀ a₁ = secondPos S₀ a₂ + 1
           else secondPos S₀ a₂ = secondPos S₀ a₁ + 1)) →
      insertPair (baseOuter 4 j b) j i₁.1 i₂.1 ∈ skeletons4 := by decide
  exact hfin j b ⟨i₁, by omega⟩ ⟨i₂, by omega⟩ h12 hlex hnb

/-- Decidable ternary-sign counter over an explicit duplicate-free list of skeletons `L`. -/
def countSignsOnSkeletons (k m : ℕ) (L : List (List (Fin k))) : ℕ :=
  (L.map fun S =>
    ((Finset.univ : Finset (Fin k → BlockSign)).filter fun ε =>
      isBondFreeBool S ε && hasPI1DeletionBool S ε && decide (numFlex ε = m)).card).sum

private lemma templateCount_two_eq_on_list {k : ℕ} (hk : 2 ≤ k) (m : ℕ)
    (L : List (List (Fin k))) (hnd : L.Nodup) (hlex : ∀ S ∈ L, isLeximinBool S = true)
    (hcov : ∀ S ε, IsLeximin S → IsBondFree S ε → templatePI S ε = 2 → S ∈ L) :
    templateCount 2 k m = countSignsOnSkeletons k m L := by
  let TF : Finset (List (Fin k) × (Fin k → BlockSign)) :=
    L.toFinset.biUnion fun S =>
      (Finset.univ.filter fun ε : Fin k → BlockSign =>
        isBondFreeBool S ε && hasPI1DeletionBool S ε && decide (numFlex ε = m)).map
        ⟨fun ε => (S, ε), fun _ _ h => (Prod.mk.inj h).2⟩
  have hset : {p : List (Fin k) × (Fin k → BlockSign) |
      IsLeximin p.1 ∧ IsBondFree p.1 p.2 ∧ templatePI p.1 p.2 = 2 ∧ numFlex p.2 = m} =
      (TF : Set (List (Fin k) × (Fin k → BlockSign))) := by
    ext ⟨S, ε⟩
    simp only [TF, Finset.mem_coe, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_map,
      Finset.mem_filter, Finset.mem_univ, true_and,
      Bool.and_eq_true, isBondFreeBool_eq_true_iff, hasPI1DeletionBool_eq_true_iff,
      decide_eq_true_eq, Set.mem_ofPred]
    constructor
    · rintro ⟨hS, hbf, hpi, hm⟩
      exact ⟨S, hcov S ε hS hbf hpi, ε,
        ⟨⟨hbf, (templatePI_eq_two_iff ⟨S, ε, hS, hbf⟩ hk).mp hpi⟩, hm⟩, rfl⟩
    · rintro ⟨S', hS'm, ε', ⟨⟨hbf, hdel⟩, hm⟩, hpeq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpeq
      have hS := (isLeximinBool_eq_true_iff S').mp (hlex S' hS'm)
      exact ⟨hS, hbf, (templatePI_eq_two_iff ⟨S', ε', hS, hbf⟩ hk).mpr hdel, hm⟩
  rw [templateCount, hset, Set.ncard_coe_finset]
  dsimp only [TF, countSignsOnSkeletons]
  rw [Finset.card_biUnion (fun S₁ _ S₂ _ hne => Finset.disjoint_left.mpr fun p hp₁ hp₂ => by
    simp only [Finset.mem_map] at hp₁ hp₂
    obtain ⟨_, _, rfl⟩ := hp₁; obtain ⟨_, _, he⟩ := hp₂
    exact hne (Prod.mk.inj he).1.symm)]
  simp only [Finset.card_map]
  exact List.sum_toFinset _ hnd

/-- Exact closed-form predicate characterizing bond-free `PI = 2` ternary signs on a single
skeleton `S` for each of the `19` skeletons, evaluated via kernel computation on the `27` (`k = 2`),
`270` (`k = 3`), and `486` (`k = 4`) sign assignments. -/
private lemma sign_card_helper {k : ℕ} (S : List (Fin k)) (m : ℕ)
    (pred : (Fin k → BlockSign) → Bool)
    (hpred : ∀ ε, (isBondFreeBool S ε && hasPI1DeletionBool S ε) = pred ε) :
    ((Finset.univ : Finset (Fin k → BlockSign)).filter fun ε =>
      isBondFreeBool S ε && hasPI1DeletionBool S ε && decide (numFlex ε = m)).card =
    ((Finset.univ : Finset (Fin k → BlockSign)).filter fun ε =>
      pred ε && decide (numFlex ε = m)).card := by
  congr 1; ext ε; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpred ε]

private lemma templateCounts_two_k2 :
    templateCount 2 2 0 = 1 ∧ templateCount 2 2 1 = 8 ∧ templateCount 2 2 2 = 10 := by
  have hnd : skeletons2.Nodup := by decide
  have hlex : ∀ S ∈ skeletons2, isLeximinBool S = true := by decide
  have heq : ∀ m, templateCount 2 2 m = countSignsOnSkeletons 2 m skeletons2 :=
    fun m => templateCount_two_eq_on_list le_rfl m skeletons2 hnd hlex
      fun _ _ => mem_skeletons2
  rw [heq 0, heq 1, heq 2]
  exact ⟨by decide, by decide, by decide⟩

private lemma templateCounts_two_k3 :
    templateCount 2 3 0 = 4 ∧ templateCount 2 3 1 = 32 ∧
    templateCount 2 3 2 = 56 ∧ templateCount 2 3 3 = 28 := by
  have hnd : skeletons3.Nodup := by decide
  have hlex : ∀ S ∈ skeletons3, isLeximinBool S = true := by decide
  have heq : ∀ m, templateCount 2 3 m = countSignsOnSkeletons 3 m skeletons3 :=
    fun m => templateCount_two_eq_on_list (by omega) m skeletons3 hnd hlex
      fun _ _ => mem_skeletons3
  -- Factor `(Fin 3 → BlockSign)` explicitly via the 3-tuple enumeration `allSigns3` (27 elements).
  let allSigns3 : List (Fin 3 → BlockSign) :=
    let bs : List BlockSign := [.zero, .pos, .neg]
    bs.flatMap fun e0 => bs.flatMap fun e1 => bs.map fun e2 => ![e0, e1, e2]
  have hnodup3 : allSigns3.Nodup := by
    have hfm : ∀ {α β : Type} {l : List α} {f : α → List β},
        l.Nodup → (∀ a ∈ l, (f a).Nodup) →
        (∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x, x ∈ f a → x ∈ f b → False) →
        (l.flatMap f).Nodup := by
      intro α β l f hl hf hd
      rw [List.nodup_flatMap]
      exact ⟨hf, hl.imp_of_mem fun {a b} ha hb hne => List.disjoint_left.mpr fun x hxa hxb =>
        hd a ha b hb hne x hxa hxb⟩
    have hne : ∀ (a0 a1 a2 b0 b1 b2 : BlockSign),
        (![a0, a1, a2] : Fin 3 → BlockSign) = ![b0, b1, b2] →
        a0 = b0 ∧ a1 = b1 ∧ a2 = b2 := fun _ _ _ _ _ _ h =>
      ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
    have hbs : ([BlockSign.zero, .pos, .neg]).Nodup := by decide
    let bs3 : List BlockSign := [BlockSign.zero, .pos, .neg]
    let mk3 : BlockSign → BlockSign → BlockSign → (Fin 3 → BlockSign) :=
      fun e0 e1 x => ![e0, e1, x]
    refine hfm (f := fun e0 => bs3.flatMap fun e1 => bs3.map (mk3 e0 e1)) hbs
      (fun e0 _ => hfm (f := fun e1 => bs3.map (mk3 e0 e1)) hbs
        (fun e1 _ => hbs.map fun x y h => (hne e0 e1 x e0 e1 y h).2.2)
        fun e1 _ e1' _ h12 f hf1 hf2 => ?_)
      fun e0 _ e0' _ h01 f hf1 hf2 => ?_
    · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hf1
      obtain ⟨y, _, he⟩ := List.mem_map.mp hf2
      exact h12 (hne _ _ _ _ _ _ he).2.1.symm
    · obtain ⟨e1, _, hf1'⟩ := List.mem_flatMap.mp hf1
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hf1'
      obtain ⟨e1', _, hf2'⟩ := List.mem_flatMap.mp hf2
      obtain ⟨y, _, he⟩ := List.mem_map.mp hf2'
      exact h01 (hne _ _ _ _ _ _ he).1.symm
  have hmem3 : ∀ ε : Fin 3 → BlockSign, ε ∈ allSigns3 := by
    intro ε
    have hη : ε = ![ε 0, ε 1, ε 2] := funext fun i => by fin_cases i <;> rfl
    have hb : ∀ x : BlockSign, x ∈ ([.zero, .pos, .neg] : List BlockSign) := fun x => by
      cases x <;> simp
    rw [hη]
    exact List.mem_flatMap.mpr ⟨ε 0, hb _, List.mem_flatMap.mpr
      ⟨ε 1, hb _, List.mem_map.mpr ⟨ε 2, hb _, rfl⟩⟩⟩
  let nf3 (ε : Fin 3 → BlockSign) : ℕ :=
    (if ε 0 = .zero then 0 else 1) + (if ε 1 = .zero then 0 else 1) +
    (if ε 2 = .zero then 0 else 1)
  have hnf3 : ∀ ε : Fin 3 → BlockSign, numFlex ε = nf3 ε := by
    intro ε
    have : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
    simp only [numFlex, this, Finset.filter_insert, Finset.filter_singleton, nf3]
    split_ifs <;> simp_all
  have hfast : ∀ m, countSignsOnSkeletons 3 m skeletons3 =
      (skeletons3.map fun S => (allSigns3.filter fun ε =>
        isBondFreeBool S ε && hasPI1DeletionBool S ε && decide (nf3 ε = m)).length).sum := by
    intro m; dsimp [countSignsOnSkeletons]; congr 1; apply List.map_congr_left
    intro S _
    rw [← List.toFinset_card_of_nodup (hnodup3.filter _)]
    congr 1; ext ε; simp [hmem3 ε, hnf3 ε]
  simp only [heq, hfast]
  exact ⟨by decide, by decide, by decide, by decide⟩

private lemma templateCounts_two_k4 :
    templateCount 2 4 0 = 4 ∧ templateCount 2 4 1 = 24 ∧
    templateCount 2 4 2 = 50 ∧ templateCount 2 4 3 = 44 ∧
    templateCount 2 4 4 = 14 := by
  have hnd : skeletons4.Nodup := by decide
  have hlex : ∀ S ∈ skeletons4, isLeximinBool S = true := by decide
  have heq : ∀ m, templateCount 2 4 m = countSignsOnSkeletons 4 m skeletons4 :=
    fun m => templateCount_two_eq_on_list (by omega) m skeletons4 hnd hlex
      fun _ _ => mem_skeletons4
  let bs : List BlockSign := [.zero, .pos, .neg]
  let allSigns4 : List (Fin 4 → BlockSign) :=
    bs.flatMap fun e0 => bs.flatMap fun e1 => bs.flatMap fun e2 => bs.map fun e3 =>
      ![e0, e1, e2, e3]
  have hne4 : ∀ (a0 a1 a2 a3 b0 b1 b2 b3 : BlockSign),
      (![a0, a1, a2, a3] : Fin 4 → BlockSign) = ![b0, b1, b2, b3] →
      a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 := fun _ _ _ _ _ _ _ _ h =>
    ⟨congrFun h 0, congrFun h 1, congrFun h 2, congrFun h 3⟩
  have hbs : bs.Nodup := by decide
  have hnodup4 : allSigns4.Nodup := by
    have hfm : ∀ {α β : Type} {l : List α} {f : α → List β},
        l.Nodup → (∀ a ∈ l, (f a).Nodup) →
        (∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x, x ∈ f a → x ∈ f b → False) →
        (l.flatMap f).Nodup := by
      intro α β l f hl hf hd
      rw [List.nodup_flatMap]
      exact ⟨hf, hl.imp_of_mem fun {a b} ha hb hne => List.disjoint_left.mpr fun x hxa hxb =>
        hd a ha b hb hne x hxa hxb⟩
    let mk4 : BlockSign → BlockSign → BlockSign → BlockSign → (Fin 4 → BlockSign) :=
      fun e0 e1 e2 x => ![e0, e1, e2, x]
    refine hfm (f := fun e0 => bs.flatMap fun e1 => bs.flatMap fun e2 => bs.map (mk4 e0 e1 e2))
      hbs (fun e0 _ => hfm (f := fun e1 => bs.flatMap fun e2 => bs.map (mk4 e0 e1 e2)) hbs
        (fun e1 _ => hfm (f := fun e2 => bs.map (mk4 e0 e1 e2)) hbs
          (fun e2 _ => hbs.map fun x y h => (hne4 e0 e1 e2 x e0 e1 e2 y h).2.2.2)
          fun e2 _ e2' _ h2 f hf1 hf2 => ?_)
        fun e1 _ e1' _ h1 f hf1 hf2 => ?_)
      fun e0 _ e0' _ h0 f hf1 hf2 => ?_
    · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hf1
      obtain ⟨y, _, he⟩ := List.mem_map.mp hf2
      exact h2 (hne4 _ _ _ _ _ _ _ _ he).2.2.1.symm
    · obtain ⟨e2, _, h1'⟩ := List.mem_flatMap.mp hf1
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp h1'
      obtain ⟨e2', _, h2'⟩ := List.mem_flatMap.mp hf2
      obtain ⟨y, _, he⟩ := List.mem_map.mp h2'
      exact h1 (hne4 _ _ _ _ _ _ _ _ he).2.1.symm
    · obtain ⟨e1, _, h1a⟩ := List.mem_flatMap.mp hf1
      obtain ⟨e2, _, h1b⟩ := List.mem_flatMap.mp h1a
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp h1b
      obtain ⟨e1', _, h2a⟩ := List.mem_flatMap.mp hf2
      obtain ⟨e2', _, h2b⟩ := List.mem_flatMap.mp h2a
      obtain ⟨y, _, he⟩ := List.mem_map.mp h2b
      exact h0 (hne4 _ _ _ _ _ _ _ _ he).1.symm
  have hmem4 : ∀ ε : Fin 4 → BlockSign, ε ∈ allSigns4 := by
    intro ε
    have hη : ε = ![ε 0, ε 1, ε 2, ε 3] := funext fun i => by fin_cases i <;> rfl
    have hb : ∀ x : BlockSign, x ∈ bs := fun x => by cases x <;> simp [bs]
    rw [hη]
    exact List.mem_flatMap.mpr ⟨ε 0, hb _, List.mem_flatMap.mpr ⟨ε 1, hb _,
      List.mem_flatMap.mpr ⟨ε 2, hb _, List.mem_map.mpr ⟨ε 3, hb _, rfl⟩⟩⟩⟩
  let nf4 (ε : Fin 4 → BlockSign) : ℕ :=
    (if ε 0 = .zero then 0 else 1) + (if ε 1 = .zero then 0 else 1) +
    (if ε 2 = .zero then 0 else 1) + (if ε 3 = .zero then 0 else 1)
  have hnf4 : ∀ ε : Fin 4 → BlockSign, numFlex ε = nf4 ε := by
    intro ε
    have : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
    simp only [numFlex, this, Finset.filter_insert, Finset.filter_singleton, nf4]
    split_ifs <;> simp_all
  have hfast : ∀ m, countSignsOnSkeletons 4 m skeletons4 =
      (skeletons4.map fun S => (allSigns4.filter fun ε =>
        isBondFreeBool S ε && hasPI1DeletionBool S ε && decide (nf4 ε = m)).length).sum := by
    intro m; dsimp [countSignsOnSkeletons]; congr 1; apply List.map_congr_left
    intro S _
    rw [← List.toFinset_card_of_nodup (hnodup4.filter _)]
    congr 1; ext ε; simp [hmem4 ε, hnf4 ε]
  simp only [heq, hfast]
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

private lemma templateCounts_two_k1 (m : ℕ) : templateCount 2 1 m = 0 := by
  have : {p : List (Fin 1) × (Fin 1 → BlockSign) |
      IsLeximin p.1 ∧ IsBondFree p.1 p.2 ∧ templatePI p.1 p.2 = 2 ∧ numFlex p.2 = m} = ∅ := by
    ext ⟨S, ε⟩
    simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hS, hbf, hpi, _⟩
    have h1 : templatePI S ε = 1 := (templatePI_eq_one_iff ⟨S, ε, hS, hbf⟩).mpr rfl
    omega
  simp [templateCount, this]

/-- Explicit master binomial expansion of `countLeximinWithPI n 2` across all `n : ℕ`, combining
the `19 + 120 + 136 = 275` bond-free ternary-signed templates of sizes `k ∈ {2, 3, 4}`. -/
theorem countLeximinWithPI_two_binomial (n : ℕ) :
    countLeximinWithPI n 2 =
      ((if n = 2 then 1 else 0) +
        (if 3 ≤ n then 8 + 10 * (n - 3).choose 1 else 0)) +
      ((if n = 3 then 4 else 0) +
        (if 4 ≤ n then 32 + 56 * (n - 4).choose 1 + 28 * (n - 4).choose 2 else 0)) +
      ((if n = 4 then 4 else 0) +
        (if 5 ≤ n then 24 + 50 * (n - 5).choose 1 + 44 * (n - 5).choose 2 +
          14 * (n - 5).choose 3 else 0)) := by
  rw [countLeximinWithPI_eq_sum n (by omega : 1 ≤ 2)]
  have hIcc4 : Finset.Icc 1 (3 * 2 - 2) = {1, 2, 3, 4} := by decide
  have hI1 : Finset.Icc 1 1 = {1} := by decide
  have hI2 : Finset.Icc 1 2 = {1, 2} := by decide
  have hI3 : Finset.Icc 1 3 = {1, 2, 3} := by decide
  have hI4 : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  obtain ⟨h20, h21, h22⟩ := templateCounts_two_k2
  obtain ⟨h30, h31, h32, h33⟩ := templateCounts_two_k3
  obtain ⟨h40, h41, h42, h43, h44⟩ := templateCounts_two_k4
  rw [hIcc4]
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)),
    Finset.sum_singleton, hI1, hI2, hI3, hI4,
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)),
    templateCounts_two_k1, h20, h21, h22, h30, h31, h32, h33, h40, h41, h42, h43, h44]
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ 5 ≤ n by omega) with
    rfl | rfl | rfl | rfl | rfl | hn5
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp only [show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega,
      show 2 ≤ n by omega, show 3 ≤ n by omega, show 4 ≤ n by omega, hn5, ↓reduceIte,
      Nat.sub_sub, Nat.sub_self, Nat.choose_zero_right]
    ring

/-- Small-size values of `a_{n, 2}` (`n = 0, 1, 2`), exhibiting the unique sub-threshold exception
`a_{2, 2} = 1` (from the sole size-`2` template `(1122, (0, 0))`). -/
theorem countLeximinWithPI_two_small :
    countLeximinWithPI 0 2 = 0 ∧ countLeximinWithPI 1 2 = 0 ∧ countLeximinWithPI 2 2 = 1 := by
  simp [countLeximinWithPI_two_binomial]

/-- Resolution of Conjecture 6.1 of Cohen-Rider, Riehl, and Wang Hu (`arXiv:2612.00880`): for every
integer `n ≥ 3`, the number of leximin double occurrence words of size `n` with pattern recurrence
index `2` is `(7 / 3) * n ^ 3 - 6 * n ^ 2 - (7 / 3) * n + 10`. -/
theorem arxiv_2612_00880 (n : ℕ) (hn : 3 ≤ n) :
    (countLeximinWithPI n 2 : ℚ) =
      (7 : ℚ) / 3 * (n : ℚ) ^ 3 - 6 * (n : ℚ) ^ 2 - (7 : ℚ) / 3 * (n : ℚ) + 10 := by
  by_cases hn3 : n = 3
  · subst hn3; rw [countLeximinWithPI_two_binomial]; norm_num
  · by_cases hn4 : n = 4
    · subst hn4; rw [countLeximinWithPI_two_binomial]; norm_num
    · have hn5 : 5 ≤ n := by omega
      rw [countLeximinWithPI_two_binomial]
      simp only [show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega,
        show 3 ≤ n by omega, show 4 ≤ n by omega, hn5, ↓reduceIte, zero_add]
      have hc1 : ∀ m : ℕ, ((m.choose 1 : ℕ) : ℚ) = (m : ℚ) := fun m => by
        have h := choosePoly_eval_nat 1 0 m (Nat.zero_le m); simp only [Nat.sub_zero] at h; rw [← h]
        simp [choosePoly]
      have hc2 : ∀ m : ℕ, ((m.choose 2 : ℕ) : ℚ) = (m : ℚ) * ((m : ℚ) - 1) / 2 := fun m => by
        have h := choosePoly_eval_nat 2 0 m (Nat.zero_le m); simp only [Nat.sub_zero] at h; rw [← h]
        simp [choosePoly, Finset.prod_range_succ]; ring
      have hc3 : ∀ m : ℕ, ((m.choose 3 : ℕ) : ℚ) =
          (m : ℚ) * ((m : ℚ) - 1) * ((m : ℚ) - 2) / 6 := fun m => by
        have h := choosePoly_eval_nat 3 0 m (Nat.zero_le m); simp only [Nat.sub_zero] at h; rw [← h]
        simp [choosePoly, Finset.prod_range_succ, Nat.factorial]; ring
      push_cast
      rw [hc1, hc1, hc1, hc2, hc2, hc3,
        Nat.cast_sub (show 3 ≤ n by omega),
        Nat.cast_sub (show 4 ≤ n by omega),
        Nat.cast_sub hn5]
      push_cast
      ring

/-- Clearing-denominators natural-number identity for `a_{n, 2}` valid for all `n ≥ 3`. -/
theorem countLeximinWithPI_two_mul_three (n : ℕ) (hn : 3 ≤ n) :
    3 * countLeximinWithPI n 2 + 18 * n ^ 2 + 7 * n = 7 * n ^ 3 + 30 := by
  have hq := arxiv_2612_00880 n hn
  have hq' : ((3 * countLeximinWithPI n 2 + 18 * n ^ 2 + 7 * n : ℕ) : ℚ) =
      ((7 * n ^ 3 + 30 : ℕ) : ℚ) := by push_cast; linarith
  exact Nat.cast_injective hq'

/-- Closed-form identification of the degree-`3` eventual polynomial `piPoly 2`. -/
theorem piPoly_two_eq :
    piPoly 2 = C ((7 : ℚ) / 3) * X ^ 3 - C 6 * X ^ 2 - C ((7 : ℚ) / 3) * X + C 10 := by
  let Q : ℚ[X] := C ((7 : ℚ) / 3) * X ^ 3 - C 6 * X ^ 2 - C ((7 : ℚ) / 3) * X + C 10
  by_contra hne
  have hdiff : piPoly 2 - Q ≠ 0 := sub_ne_zero.mpr hne
  let N := (piPoly 2 - Q).roots.toFinset.card + 1
  let S : Finset ℚ := (Finset.range N).image fun i : ℕ => ((5 + i : ℕ) : ℚ)
  have hsub : S ⊆ (piPoly 2 - Q).roots.toFinset := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, mem_roots hdiff, IsRoot.def, eval_sub,
      ← countLeximinWithPI_eq_piPoly (by omega : 1 ≤ 2) (by omega : 3 * 2 - 1 ≤ 5 + i),
      arxiv_2612_00880 (5 + i) (by omega)]
    simp [Q]
  have hcard : S.card = N := by
    rw [Finset.card_image_of_injective _ fun i j hij => by
      have : 5 + i = 5 + j := Nat.cast_injective hij; omega, Finset.card_range]
  have := Finset.card_le_card hsub
  omega

/-- Exact rational ordinary generating function partial-sum identity for `a_{n, 2}`: for every
`x ≠ 1` in `ℚ` and every truncation order `N ≥ 3`, subtracting the closed-form rational function
`x ^ 2 + 2 * x ^ 3 * (6 + 3 * x - 2 * x ^ 2) / (1 - x) ^ 4` from `∑_{n < N} a_{n, 2} x ^ n` equals
`-x ^ N * R_N(x) / (1 - x) ^ 4` with cubic forward-difference remainder `R_N(x)`, yielding the
exact ordinary generating function formally in `ℚ[[X]]` and analytically for `|x| < 1`. -/
theorem countLeximinWithPI_two_genfun (x : ℚ) (hx : x ≠ 1) (N : ℕ) (hN : 3 ≤ N) :
    (∑ n ∈ Finset.range N, (countLeximinWithPI n 2 : ℚ) * x ^ n) -
      (x ^ 2 + 2 * x ^ 3 * (6 + 3 * x - 2 * x ^ 2) / (1 - x) ^ 4) =
    - x ^ N * ((((countLeximinWithPI N 2 : ℚ) * (1 - x) ^ 3 +
      ((countLeximinWithPI (N + 1) 2 : ℚ) - countLeximinWithPI N 2) * x * (1 - x) ^ 2 +
      ((countLeximinWithPI (N + 2) 2 : ℚ) - 2 * countLeximinWithPI (N + 1) 2 +
        countLeximinWithPI N 2) * x ^ 2 * (1 - x) +
      14 * x ^ 3)) / (1 - x) ^ 4) := by
  have h1x4 : (1 - x) ^ 4 ≠ 0 := pow_ne_zero 4 (sub_ne_zero.mpr hx.symm)
  induction N, hN using Nat.le_induction with
  | base =>
    obtain ⟨h0, h1, h2⟩ := countLeximinWithPI_two_small
    have h3 := arxiv_2612_00880 3 (by omega)
    have h4 := arxiv_2612_00880 4 (by omega)
    have h5 := arxiv_2612_00880 5 (by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, h3, h4, h5]
    apply mul_right_cancel₀ h1x4
    simp only [sub_mul, add_mul, mul_div_assoc', div_mul_cancel₀ _ h1x4]
    ring
  | succ N hN ih =>
    rw [Finset.sum_range_succ, add_sub_right_comm, ih,
      arxiv_2612_00880 N hN,
      arxiv_2612_00880 (N + 1) (by omega),
      arxiv_2612_00880 (N + 2) (by omega),
      arxiv_2612_00880 (N + 3) (by omega)]
    push_cast
    apply mul_right_cancel₀ h1x4
    simp only [sub_mul, add_mul, mul_div_assoc', div_mul_cancel₀ _ h1x4]
    ring

end Arxiv261200880

end
