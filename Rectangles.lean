module

public import Targets
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases

/-! # Rectangular arrays of exponential values -/

@[expose] public noncomputable section

namespace SharpShiftTests

variable {ι κ : Type*} {x : ι → ℂ} {y : κ → ℂ}

/-- Any entry lies in a two-by-two subarray. Independence is required
only for pairs of distinct indices in each family. -/
theorem sharp_rectangle [Nontrivial ι] [Nontrivial κ]
    (hx : Pairwise fun i k => LinearIndependent ℚ ![x i, x k])
    (hy : Pairwise fun j l => LinearIndependent ℚ ![y j, y l])
    (β : ι → κ → ℂ) (hb : ∀ i j, IsAlgebraic ℚ (β i j))
    (he : ∀ i j, IsAlgebraic ℚ (Complex.exp (x i * y j - β i j))) :
    ∀ i j, x i * y j = β i j := by
  intro i j
  obtain ⟨k, hk⟩ := exists_ne i
  obtain ⟨l, hl⟩ := exists_ne j
  let B : Mat ℂ := Matrix.of fun u v => β (![i, k] u) (![j, l] v)
  have h := sharp_four_over_algebraics (hx hk.symm) (hy hl.symm) B
    (fun u v => hb _ _) (by
      intro u v
      fin_cases u <;> fin_cases v <;> exact he _ _)
  exact h 0 0

/-- Two distinct rows cannot share two distinct columns of algebraic values. -/
theorem common_algebraic_columns
    (hx : Pairwise fun i k => LinearIndependent ℚ ![x i, x k])
    (hy : Pairwise fun j l => LinearIndependent ℚ ![y j, y l])
    {i k : ι} (hik : i ≠ k) {j l : κ}
    (hij : IsAlgebraic ℚ (Complex.exp (x i * y j)))
    (hil : IsAlgebraic ℚ (Complex.exp (x i * y l)))
    (hkj : IsAlgebraic ℚ (Complex.exp (x k * y j)))
    (hkl : IsAlgebraic ℚ (Complex.exp (x k * y l))) :
    j = l := by
  by_contra hjl
  obtain ⟨u, v, h⟩ := ordinary_four_exponentials (hx hik) (hy hjl)
  apply h
  fin_cases u <;> fin_cases v
  · exact hij
  · exact hil
  · exact hkj
  · exact hkl

/-- For pairs independent over the algebraic numbers, the same restriction
holds for products in the affine span of the logarithms. -/
theorem common_affine_columns
    (hx : Pairwise fun i k => LinearIndependent qbar ![x i, x k])
    (hy : Pairwise fun j l => LinearIndependent qbar ![y j, y l])
    {i k : ι} (hik : i ≠ k) {j l : κ}
    (hij : x i * y j ∈ V qbar) (hil : x i * y l ∈ V qbar)
    (hkj : x k * y j ∈ V qbar) (hkl : x k * y l ∈ V qbar) :
    j = l := by
  by_contra hjl
  obtain ⟨u, v, h⟩ := strong_four_exponentials (hx hik) (hy hjl)
  apply h
  fin_cases u <;> fin_cases v
  · exact hij
  · exact hil
  · exact hkj
  · exact hkl

open Finset

/-- Count unordered column pairs by row. The hypothesis gives disjointness
of the sets of pairs, even if the rows share individual columns. -/
theorem column_pair_bound [Fintype ι] [Fintype κ] (A : ι → Finset κ)
    (h : ∀ {i k : ι} {j l : κ}, i ≠ k →
      j ∈ A i → l ∈ A i → j ∈ A k → l ∈ A k → j = l) :
    ∑ i, (A i).card.choose 2 ≤ (Fintype.card κ).choose 2 := by
  classical
  let pairs (i : ι) := (A i).powersetCard 2
  have hd : (↑(univ : Finset ι) : Set ι).PairwiseDisjoint pairs := by
    intro i _ k _ hik
    apply disjoint_left.mpr
    intro s hsi hsk
    obtain ⟨hi, hcard⟩ := mem_powersetCard.mp hsi
    have hk := (mem_powersetCard.mp hsk).1
    obtain ⟨j, hj, l, hl, hjl⟩ := one_lt_card.mp (show 1 < s.card by rw [hcard]; decide)
    exact hjl (h hik (hi hj) (hi hl) (hk hj) (hk hl))
  have sub : univ.biUnion pairs ⊆ (univ : Finset κ).powersetCard 2 := by
    intro s hs
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hs
    exact mem_powersetCard.mpr ⟨subset_univ s, (mem_powersetCard.mp hi).2⟩
  have hcard := card_le_card sub
  rw [card_biUnion hd] at hcard
  simpa only [pairs, card_powersetCard, card_univ] using hcard

private theorem twice_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 2
  rw [Nat.factorial_two] at h
  rw [← h, Nat.descFactorial_succ, Nat.descFactorial_one, mul_comm]

private theorem square_count (d : ℕ) : d ^ 2 = d + 2 * d.choose 2 := by
  rw [twice_choose_two]
  cases d with
  | zero => rfl
  | succ d => rw [Nat.add_sub_cancel, sq, mul_add, mul_one, add_comm]

/-- Cauchy–Schwarz converts the pair count into a bound for the total. -/
theorem entry_bound_of_pair_bound [Fintype ι] (d : ι → ℕ) (n : ℕ)
    (h : ∑ i, (d i).choose 2 ≤ n.choose 2) :
    let N := ∑ i, d i
    N ^ 2 ≤ Fintype.card ι * N + Fintype.card ι * n * (n - 1) := by
  have hs : ∑ i, (d i) ^ 2 ≤ (∑ i, d i) + n * (n - 1) := by
    simp only [square_count, sum_add_distrib, ← mul_sum, ← twice_choose_two]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 h) _
  have cs : (∑ i, d i) ^ 2 ≤ Fintype.card ι * ∑ i, (d i) ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq (univ : Finset ι) (fun _ => 1) d
  dsimp only
  rw [mul_assoc, ← mul_add]
  exact cs.trans (Nat.mul_le_mul_left _ hs)

/-- Columns whose exponential value in the row indexed by `a` is algebraic. -/
def algebraicColumns [Fintype κ] (a : ℂ) (y : κ → ℂ) : Finset κ := by
  classical
  exact univ.filter fun j => IsAlgebraic ℚ (Complex.exp (a * y j))

@[simp] theorem mem_algebraicColumns [Fintype κ] {a : ℂ} {j : κ} :
    j ∈ algebraicColumns a y ↔ IsAlgebraic ℚ (Complex.exp (a * y j)) := by
  classical
  simp [algebraicColumns]

/-- Columns whose product in the row indexed by `a` is an algebraic linear
combination of 1 and logarithms of algebraic numbers. -/
def affineColumns [Fintype κ] (a : ℂ) (y : κ → ℂ) : Finset κ := by
  classical
  exact univ.filter fun j => a * y j ∈ V qbar

@[simp] theorem mem_affineColumns [Fintype κ] {a : ℂ} {j : κ} :
    j ∈ affineColumns a y ↔ a * y j ∈ V qbar := by
  classical
  simp [affineColumns]

variable [Fintype ι] [Fintype κ]

/-- Every unordered pair of columns with algebraic exponential values
in one row is excluded from all other rows. -/
theorem algebraic_column_pair_bound
    (hx : Pairwise fun i k => LinearIndependent ℚ ![x i, x k])
    (hy : Pairwise fun j l => LinearIndependent ℚ ![y j, y l]) :
    ∑ i, (algebraicColumns (x i) y).card.choose 2 ≤ (Fintype.card κ).choose 2 := by
  refine column_pair_bound (fun i => algebraicColumns (x i) y) ?_
  intro i k j l hik hij hil hkj hkl
  exact common_algebraic_columns hx hy hik
    (mem_algebraicColumns.mp hij) (mem_algebraicColumns.mp hil)
    (mem_algebraicColumns.mp hkj) (mem_algebraicColumns.mp hkl)

/-- The pair count for the strong four exponentials theorem. -/
theorem strong_column_pair_bound
    (hx : Pairwise fun i k => LinearIndependent qbar ![x i, x k])
    (hy : Pairwise fun j l => LinearIndependent qbar ![y j, y l]) :
    ∑ i, (affineColumns (x i) y).card.choose 2 ≤ (Fintype.card κ).choose 2 := by
  refine column_pair_bound (fun i => affineColumns (x i) y) ?_
  intro i k j l hik hij hil hkj hkl
  exact common_affine_columns hx hy hik
    (mem_affineColumns.mp hij) (mem_affineColumns.mp hil)
    (mem_affineColumns.mp hkj) (mem_affineColumns.mp hkl)

/-- Total number of algebraic exponential values, counted by position. -/
theorem algebraic_entry_bound
    (hx : Pairwise fun i k => LinearIndependent ℚ ![x i, x k])
    (hy : Pairwise fun j l => LinearIndependent ℚ ![y j, y l]) :
    let N := ∑ i, (algebraicColumns (x i) y).card
    N ^ 2 ≤ Fintype.card ι * N + Fintype.card ι * Fintype.card κ * (Fintype.card κ - 1) :=
  entry_bound_of_pair_bound (fun i => (algebraicColumns (x i) y).card) _
    (algebraic_column_pair_bound hx hy)

/-- Total number of products in the affine span, counted by position. -/
theorem strong_entry_bound
    (hx : Pairwise fun i k => LinearIndependent qbar ![x i, x k])
    (hy : Pairwise fun j l => LinearIndependent qbar ![y j, y l]) :
    let N := ∑ i, (affineColumns (x i) y).card
    N ^ 2 ≤ Fintype.card ι * N + Fintype.card ι * Fintype.card κ * (Fintype.card κ - 1) :=
  entry_bound_of_pair_bound (fun i => (affineColumns (x i) y).card) _
    (strong_column_pair_bound hx hy)

end SharpShiftTests
