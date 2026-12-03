module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.Lattice.Nat

@[expose] public section

namespace Arxiv261200880

open scoped BigOperators
open Polynomial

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

/-- A word over a decidable alphabet is a general DOW if each symbol occurs `0` or `2` times. -/
def IsGenDOW {α : Type*} [DecidableEq α] (w : List α) : Prop :=
  ∀ a : α, w.count a = 0 ∨ w.count a = 2

/-- A concrete pattern occurrence `(i₁, i₂, len, isReturn)` in `w`. -/
def IsPatternOcc {α : Type*} (w : List α) (i₁ i₂ len : ℕ) (isReturn : Bool) : Prop :=
  0 < len ∧ i₁ + len ≤ i₂ ∧ i₂ + len ≤ w.length ∧
    let p := (w.drop i₁).take len
    let q := (w.drop i₂).take len
    if isReturn then q = p.reverse else q = p

/-- A pattern occurrence is maximal if no strictly longer pattern occurrence encloses both of its
block intervals. -/
def IsMaximalOcc {α : Type*} (w : List α) (i₁ i₂ len : ℕ) (isReturn : Bool) : Prop :=
  IsPatternOcc w i₁ i₂ len isReturn ∧
    ∀ j₁ j₂ len' ret', IsPatternOcc w j₁ j₂ len' ret' →
      j₁ ≤ i₁ → i₁ + len ≤ j₁ + len' → j₂ ≤ i₂ → i₂ + len ≤ j₂ + len' → len' ≤ len

/-- A single maximal reduction of `w`. -/
def MaximalReduces {α : Type*} (w w' : List α) : Prop :=
  ∃ i₁ i₂ len ret, IsMaximalOcc w i₁ i₂ len ret ∧
    w' = w.take i₁ ++ (w.drop (i₁ + len)).take (i₂ - (i₁ + len)) ++ w.drop (i₂ + len)

/-- Reduction sequence using only maximal reductions. -/
inductive MaximalReducesIn {α : Type*} : ℕ → List α → List α → Prop
  | zero (w : List α) : MaximalReducesIn 0 w w
  | succ {t : ℕ} {w₁ w₂ w₃ : List α} :
      MaximalReduces w₁ w₂ → MaximalReducesIn t w₂ w₃ → MaximalReducesIn (t + 1) w₁ w₃

/-- Oriented twin-cloning insertion of `none` alongside `some b` after `some a`. -/
def cloneTwin {α : Type*} (isNeg : Bool) (x y z : List α) (a b : α) : List (Option α) :=
  x.map some ++ [some a, some b, none] ++ y.map some ++
    (if isNeg then [none, some b, some a] else [some a, some b, none]) ++ z.map some

/-- Co-oriented twin-cloning of `[a, b] ⋯ [a, b]` to `[a, b, b'] ⋯ [a, b, b']`. -/
abbrev clonePlus {α : Type*} (x y z : List α) (a b : α) : List (Option α) :=
  cloneTwin false x y z a b

/-- Anti-oriented twin-cloning of `[a, b] ⋯ [b, a]` to `[a, b, b'] ⋯ [b', b, a]`. -/
abbrev cloneMinus {α : Type*} (x y z : List α) (a b : α) : List (Option α) :=
  cloneTwin true x y z a b

/-- Index of the first occurrence of `a` in `w`. -/
def firstPos {α : Type*} [DecidableEq α] (w : List α) (a : α) : ℕ :=
  w.idxOf a

/-- Index of the second occurrence of `a` in `w`. -/
def secondPos {α : Type*} [DecidableEq α] (w : List α) (a : α) : ℕ :=
  w.idxOf a + 1 + (w.drop (w.idxOf a + 1)).idxOf a

theorem isLeximin_iff_idxOf {n : ℕ} {w : List (Fin n)} :
    IsLeximin w ↔ IsDOW n w ∧ ∀ a b : Fin n, a < b → w.idxOf a < w.idxOf b := by
  sorry

theorem maximal_reduction_optimal {α : Type*} [DecidableEq α] :
    ∀ w : List α, IsGenDOW w → MaximalReducesIn (patternRecurrenceIndex w) w [] := by
  sorry

theorem pi_clonePlus {α : Type*} [DecidableEq α] {x y z : List α} {a b : α} (hab : a ≠ b)
    (hw : IsGenDOW (x ++ [a, b] ++ y ++ [a, b] ++ z)) :
    patternRecurrenceIndex (clonePlus x y z a b) =
      patternRecurrenceIndex (x ++ [a, b] ++ y ++ [a, b] ++ z) := by
  sorry

theorem pi_cloneMinus {α : Type*} [DecidableEq α] {x y z : List α} {a b : α} (hab : a ≠ b)
    (hw : IsGenDOW (x ++ [a, b] ++ y ++ [b, a] ++ z)) :
    patternRecurrenceIndex (cloneMinus x y z a b) =
      patternRecurrenceIndex (x ++ [a, b] ++ y ++ [b, a] ++ z) := by
  sorry

theorem pi_ge_of_separated_chords {α : Type*} [DecidableEq α] :
    ∀ (r : ℕ) {w : List α}, IsGenDOW w →
      ∀ y : Fin r → α, (∀ i, w.count (y i) = 2) →
        (∀ (i : ℕ) (hi : i + 1 < r),
          secondPos w (y ⟨i, Nat.lt_of_succ_lt hi⟩) < firstPos w (y ⟨i + 1, hi⟩)) →
        r ≤ patternRecurrenceIndex w := by
  sorry

theorem eventually_polynomial_countLeximinWithPI (r : ℕ) (hr : 1 ≤ r) :
    ∃! P : ℚ[X], (∀ n : ℕ, 3 * r - 1 ≤ n → (countLeximinWithPI n r : ℚ) = P.eval (n : ℚ)) ∧
      P.natDegree = 3 * r - 3 ∧
      (2 : ℚ) ^ (r - 1) / ((3 * r - 3).factorial : ℚ) ≤ P.leadingCoeff ∧
      0 < P.leadingCoeff := by
  sorry

theorem countLeximinWithPI_one :
    countLeximinWithPI 0 1 = 0 ∧ countLeximinWithPI 1 1 = 1 ∧
    ∀ n : ℕ, 2 ≤ n → countLeximinWithPI n 1 = 2 := by
  sorry

theorem countLeximinWithPI_two_binomial (n : ℕ) :
    countLeximinWithPI n 2 =
      ((if n = 2 then 1 else 0) +
        (if 3 ≤ n then 8 + 10 * (n - 3).choose 1 else 0)) +
      ((if n = 3 then 4 else 0) +
        (if 4 ≤ n then 32 + 56 * (n - 4).choose 1 + 28 * (n - 4).choose 2 else 0)) +
      ((if n = 4 then 4 else 0) +
        (if 5 ≤ n then 24 + 50 * (n - 5).choose 1 + 44 * (n - 5).choose 2 +
          14 * (n - 5).choose 3 else 0)) := by
  sorry

theorem countLeximinWithPI_two_small :
    countLeximinWithPI 0 2 = 0 ∧ countLeximinWithPI 1 2 = 0 ∧ countLeximinWithPI 2 2 = 1 := by
  sorry

theorem arxiv_2612_00880 (n : ℕ) (hn : 3 ≤ n) :
    (countLeximinWithPI n 2 : ℚ) =
      (7 : ℚ) / 3 * (n : ℚ) ^ 3 - 6 * (n : ℚ) ^ 2 - (7 : ℚ) / 3 * (n : ℚ) + 10 := by
  sorry

theorem countLeximinWithPI_two_mul_three (n : ℕ) (hn : 3 ≤ n) :
    3 * countLeximinWithPI n 2 + 18 * n ^ 2 + 7 * n = 7 * n ^ 3 + 30 := by
  sorry

theorem countLeximinWithPI_two_genfun (x : ℚ) (hx : x ≠ 1) (N : ℕ) (hN : 3 ≤ N) :
    (∑ n ∈ Finset.range N, (countLeximinWithPI n 2 : ℚ) * x ^ n) -
      (x ^ 2 + 2 * x ^ 3 * (6 + 3 * x - 2 * x ^ 2) / (1 - x) ^ 4) =
    - x ^ N * ((((countLeximinWithPI N 2 : ℚ) * (1 - x) ^ 3 +
      ((countLeximinWithPI (N + 1) 2 : ℚ) - countLeximinWithPI N 2) * x * (1 - x) ^ 2 +
      ((countLeximinWithPI (N + 2) 2 : ℚ) - 2 * countLeximinWithPI (N + 1) 2 +
        countLeximinWithPI N 2) * x ^ 2 * (1 - x) +
      14 * x ^ 3)) / (1 - x) ^ 4) := by
  sorry

end Arxiv261200880

end
