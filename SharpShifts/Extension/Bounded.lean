module

public import SharpShifts.Extension.OneParameter
public import Mathlib.Data.Nat.Digits.Lemmas

/-! Theorem 13(iii). Radix separation of the support of a multivariate polynomial. -/
@[expose] public noncomputable section
namespace SharpShifts.Extension
open IntermediateField Set
variable {B F : FieldC} {z : ℕ → ℂ} {e : ℕ → ℕ} {h : ℕ}

theorem radix_sum (b n : ℕ) (f : ℕ → ℕ) :
    Nat.ofDigits b (List.ofFn (fun i : Fin n => f i)) =
    ∑ i ∈ Finset.range n, b ^ i * f i := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, Nat.ofDigits_cons, Finset.sum_range_succ']
    change f 0 + b * Nat.ofDigits b (List.ofFn (fun i : Fin n => f (i+1))) = _
    rw [ih (fun i => f (i+1)), Finset.mul_sum, pow_zero, one_mul, add_comm]
    simp only [pow_succ', mul_assoc]

def encode (b : ℕ) (m : ℕ →₀ ℕ) : ℕ := m.sum (fun i d => b ^ i * d)

theorem encode_inj {b : ℕ} (hb : 1 < b) {m n : ℕ →₀ ℕ}
    (hm : ∀ i, m i < b) (hn : ∀ i, n i < b) (he : encode b m = encode b n) : m = n := by
  classical
  let s := m.support ∪ n.support
  let N := s.sup id + 1
  have hs : s ⊆ Finset.range N := by
    intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  have digits (f : ℕ →₀ ℕ) (hf : f.support ⊆ s) :
      encode b f = Nat.ofDigits b (List.ofFn (fun i : Fin N => f i)) := by
    rw [radix_sum b N f]
    exact f.sum_of_support_subset (hf.trans hs) _ (by simp)
  have he' := (digits m Finset.subset_union_left).symm.trans
    (he.trans (digits n Finset.subset_union_right))
  have eq := Nat.ofDigits_inj_of_len_eq hb (by simp)
    (by intro l hl; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl; exact hm i)
    (by intro l hl; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl; exact hn i) he'
  have heq := List.ofFn_injective eq
  ext i
  by_cases hi : i ∈ s
  · exact congrFun heq ⟨i,Finset.mem_range.mp (hs hi)⟩
  · simp only [s, Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hi
    exact hi.1.trans hi.2.symm

/-- Write each zᵢ as a nonzero coefficient in F times the designated power of τ. -/
theorem factor_over (hz : z 0 = τ) (hi : AlgebraicIndependent B z) (he : e 0 = 1) :
    ∃ c : ℕ → paramField B z e, (∀ i, c i ≠ 0) ∧ ∀ i, z i = (c i : ℂ) * τ ^ e i := by
  let F := paramField B z e
  have hm (i : ℕ) : ratios z e i ∈ F :=
    le_acl _ (subset_adjoinSet _ _ (mem_range_self i))
  let c : ℕ → F := fun i => Nat.casesOn i 1 (fun j => ⟨ratios z e j, hm j⟩)
  have h (i : ℕ) : z i = (c i).val * τ ^ e i := by
    cases i with
    | zero => simpa [he,c] using hz
    | succ i => exact (recover z e i).symm
  refine ⟨c,fun i h0 => ?_,h⟩
  have hu := h i
  rw [h0] at hu
  exact (hi.transcendental i).ne_zero (by simpa using hu)

theorem bounded_evaluation (ht : Transcendental F τ) (hh : 1 ≤ h)
    (c : ℕ → F) (hc : ∀ i, c i ≠ 0) (hf : ∀ i, z i = (c i : ℂ) * τ ^ (h+1)^i)
    (p : MvPolynomial ℕ F) (hd : p.totalDegree ≤ h) (he : MvPolynomial.aeval z p = 0) :
    p = 0 := by
  classical
  let a := fun m : ℕ →₀ ℕ => p.coeff m * m.prod (fun i d => c i ^ d)
  let q : Polynomial F := ∑ m ∈ p.support, Polynomial.C (a m) * Polynomial.X ^ encode (h+1) m
  have hv : Polynomial.aeval τ q = 0 := by
    rw [← he, MvPolynomial.as_sum p, show q = _ from rfl, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, MvPolynomial.aeval_monomial]
    simp only [a, encode, Finsupp.sum, Finsupp.prod, hf, mul_pow, ← pow_mul,
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, map_mul, map_prod, map_pow, mul_assoc]
    rfl
  have hq := transcendental_iff.mp ht q hv
  have hlt (m) (hm : m ∈ p.support) (i : ℕ) : m i < h + 1 :=
    Nat.lt_succ_of_le (((MvPolynomial.monomial_le_degreeOf i hm).trans
      (p.degreeOf_le_totalDegree i)).trans hd)
  apply MvPolynomial.support_eq_empty.mp
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro m hm
  have hcoeff := congrArg (fun r : Polynomial F => r.coeff (encode (h+1) m)) hq
  dsimp only [q] at hcoeff
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single_of_mem m hm,
    Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl, Polynomial.coeff_zero] at hcoeff
  · exact (mul_ne_zero (MvPolynomial.mem_support_iff.mp hm)
      (Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero (m i) (hc i)))) hcoeff
  · intro n hn hne
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (fun eq =>
      hne (encode_inj (by omega) (hlt m hm) (hlt n hn) eq).symm)]

end SharpShifts.Extension
