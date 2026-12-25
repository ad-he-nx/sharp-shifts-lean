module

public import PolynomialExponentials
public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.Analysis.Complex.IsIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Multiplicative independence modulo algebraic numbers

The logarithm theorem suffices for the two finite-product assertions.
The exponents in the products may be negative.
-/

@[expose] public noncomputable section

namespace SharpShifts.Logarithms
open IntermediateField OAI.NumberTheory.Transcendence Set

/-- If a rational linear combination of natural powers of a nonzero real b
has algebraic exponential and exp(ib) is algebraic, all coefficients vanish. -/
theorem real_powers_zero {b : ℝ} (hb : b ≠ 0)
    (he : IsAlgebraic ℚ (Complex.exp ((b : ℂ) * Complex.I)))
    (s : Finset ℕ) (c : ℕ → ℚ)
    (h : IsAlgebraic ℚ (Complex.exp (∑ i ∈ s, c i • (b : ℂ) ^ i))) :
    ∀ i ∈ s, c i = 0 := by
  let z := (b : ℂ) * Complex.I
  let x : Fin 1 → ℂ := fun _ => z
  have hx : LinearIndependent ℚ x := by
    apply linearIndependent_unique_iff.mpr
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hb) Complex.I_ne_zero
  have hi : Complex.I ∈ qbar := mem_algebraicClosure_iff'.mpr (Complex.isIntegral_I ℚ)
  have ht : Transcendental ℚ (b : ℂ) := by
    intro ha
    have hz : z ∈ qbar := qbar.mul_mem (mem_algebraicClosure_iff.mpr ha) hi
    have hz' := (logarithm_theorem _ x (fun _ => mem_algebraicClosure_iff.mpr he) hx).transcendental 0
    exact hz' (isAlgebraic_algebraMap (⟨z,hz⟩ : qbar))
  let K := qbar.adjoinSet (range x)
  have hK : (b : ℂ) ∈ K := by
    have h₁ : z ∈ K := subset_adjoinSet _ _ (mem_range_self 0)
    have h₂ : Complex.I ∈ K := le_adjoinSet _ _ hi
    exact (mul_div_cancel_right₀ (b : ℂ) Complex.I_ne_zero) ▸ K.div_mem h₁ h₂
  let a := ∑ i ∈ s, c i • (b : ℂ) ^ i
  have ha : a ∈ K :=
    K.toSubalgebra.toSubmodule.sum_mem fun i _ =>
      K.toSubalgebra.toSubmodule.smul_mem _ (pow_mem hK i)
  have hm := (algebraic_exp_iff hx (fun _ => he) (mem_acl.mp (le_acl K ha))).mp h
  rw [show range x = {z} from range_const] at hm
  obtain ⟨q,hq⟩ := Submodule.mem_span_singleton.mp hm
  have him : a.im = 0 := by
    have hr : a = ((∑ i ∈ s, c i • b ^ i : ℝ) : ℂ) := by
      simp only [a, Rat.smul_def, Complex.ofReal_sum, Complex.ofReal_mul,
        Complex.ofReal_ratCast, Complex.ofReal_pow]
    rw [hr, Complex.ofReal_im]
  have hq' := congrArg Complex.im hq
  rw [Complex.im_qsmul, show z.im = b by simp [z], Rat.smul_def, him] at hq'
  have h0 := Rat.cast_eq_zero.mp ((mul_eq_zero.mp hq').resolve_right hb)
  rw [h0, zero_smul] at hq
  let f := (Polynomial.aeval (R := ℚ) (b : ℂ)).toLinearMap
  have hu := (Polynomial.basisMonomials ℚ).linearIndependent.map' f
    (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp ht))
  have hf : f ∘ Polynomial.basisMonomials ℚ = fun n : ℕ => (b : ℂ) ^ n := by
    funext n
    simp [f, Polynomial.aeval_monomial]
  rw [hf] at hu
  exact linearIndependent_iff'.mp hu s c hq.symm

/-- All the numbers exp(πⁱ), including exp(1), are multiplicatively
independent modulo the nonzero algebraic numbers. -/
theorem pi_power_product (s : Finset ℕ) (n : ℕ → ℤ) (hn : ∃ i ∈ s, n i ≠ 0) :
    Transcendental ℚ (∏ i ∈ s, Complex.exp ((Real.pi : ℂ) ^ i) ^ n i) := by
  intro ha
  have he : IsAlgebraic ℚ (Complex.exp ((Real.pi : ℂ) * Complex.I)) := by
    rw [Complex.exp_pi_mul_I, ← mem_algebraicClosure_iff]
    exact qbar.neg_mem qbar.one_mem
  obtain ⟨i,hi,hne⟩ := hn
  have h := real_powers_zero Real.pi_ne_zero he s (fun j => (n j : ℚ)) (by
    simp only [Complex.exp_sum, Rat.smul_def, Rat.cast_intCast, Complex.exp_int_mul]
    exact ha) i hi
  exact hne (Int.cast_eq_zero.mp h)

/-- The same assertion for the real-valued exponential. -/
theorem real_pi_power_product (s : Finset ℕ) (n : ℕ → ℤ) (hn : ∃ i ∈ s, n i ≠ 0) :
    Transcendental ℚ (∏ i ∈ s, Real.exp (Real.pi ^ i) ^ n i) := by
  intro h
  apply pi_power_product s n hn
  have hc : IsAlgebraic ℚ ((∏ i ∈ s, Real.exp (Real.pi ^ i) ^ n i : ℝ) : ℂ) :=
    h.algHom Complex.ofRealHom.toRatAlgHom
  simpa only [Complex.ofReal_prod, Complex.ofReal_zpow, Complex.ofReal_exp,
    Complex.ofReal_pow] using hc

open MvPolynomial in
/-- In a product indexed by distinct monomials, a nonzero exponent
at even one monomial other than a variable forces transcendence. -/
theorem monomial_product_of_nonlinear_term {ι κ : Type} (x : ι → ℂ)
    (hx : LinearIndependent ℚ x) (he : ∀ i, IsAlgebraic ℚ (Complex.exp (x i)))
    (d : κ → ι →₀ ℕ) (hd : Function.Injective d)
    (s : Finset κ) (n : κ → ℤ)
    (hn : ∃ j ∈ s, n j ≠ 0 ∧ ∀ i, d j ≠ Finsupp.single i 1) :
    Transcendental ℚ (∏ j ∈ s, Complex.exp ((d j).prod fun i k => x i ^ k) ^ n j) := by
  classical
  intro ha
  let p : MvPolynomial ι qbar := ∑ j ∈ s, monomial (d j) (n j : qbar)
  have hp : p ∈ Submodule.span ℚ (range (X : ι → MvPolynomial ι qbar)) := by
    apply (polynomial_exp_iff hx he p).mp
    simp only [p, map_sum, aeval_monomial, map_intCast, Complex.exp_sum, Complex.exp_int_mul]
    exact ha
  obtain ⟨j,hj,hne,hdeg⟩ := hn
  have h0 : AddMonoidAlgebra.coeff p (d j) = 0 := by
    generalize p = u at hp ⊢
    induction hp using Submodule.span_induction with
    | mem a h =>
      obtain ⟨i,rfl⟩ := h
      rw [coeff_X, ite_eq_right (Ne.symm (hdeg i))]
    | zero => rfl
    | add a b _ _ ha hb => simp [ha, hb]
    | smul r a _ ha => rw [coeff_smul, ha, smul_zero]
  unfold p at h0
  rw [coeff_sum, Finset.sum_eq_single_of_mem j hj] at h0
  · rw [coeff_monomial, ite_eq_left rfl] at h0
    exact hne (Int.cast_eq_zero.mp h0)
  · intro k _ hkj
    exact (coeff_monomial _ _ _).trans (ite_eq_right (hd.ne hkj))

/-- The exponentials of all monomials of total degree at least two
are multiplicatively independent modulo the nonzero algebraic numbers. -/
theorem monomial_product {ι : Type} (x : ι → ℂ)
    (hx : LinearIndependent ℚ x) (he : ∀ i, IsAlgebraic ℚ (Complex.exp (x i)))
    (s : Finset {d : ι →₀ ℕ // 2 ≤ d.sum (fun _ n => n)})
    (n : {d : ι →₀ ℕ // 2 ≤ d.sum (fun _ n => n)} → ℤ)
    (hn : ∃ j ∈ s, n j ≠ 0) :
    Transcendental ℚ (∏ j ∈ s, Complex.exp (j.val.prod fun i k => x i ^ k) ^ n j) := by
  apply monomial_product_of_nonlinear_term x hx he Subtype.val Subtype.val_injective s n
  obtain ⟨j,hj,hne⟩ := hn
  refine ⟨j,hj,hne,?_⟩
  intro i hi
  have h := j.property
  rw [hi] at h
  simp [Finsupp.sum_single_index] at h

end SharpShifts.Logarithms
