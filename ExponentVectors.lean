module

public import Monomials
public import Mathlib.RingTheory.Localization.Module

/-! # Rational independence of exponent vectors -/

@[expose] public noncomputable section

namespace SharpShifts.Monomials
open OAI.NumberTheory.Transcendence
variable {ι J : Type}

/-- An integral relation splits into an equality of two natural combinations. -/
private theorem independent_int {M : Type} [AddCommGroup M] {v : J → M}
    (h : LinearIndependent ℕ v) : LinearIndependent ℤ v := by
  apply linearIndependent_iff'.mpr
  intro s f hf j hj
  have he : ∑ i ∈ s, (f i).toNat • v i = ∑ i ∈ s, (-f i).toNat • v i := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    simpa only [← natCast_zsmul, ← sub_smul, Int.toNat_sub_toNat_neg] using hf
  have hc := linearIndependent_iff'ₛ.mp h s (fun i => (f i).toNat)
    (fun i => (-f i).toNat) he j hj
  rw [← (f j).toNat_sub_toNat_neg, hc, sub_self]

/-- A family of exponent vectors has distinct natural linear combinations
exactly when its coordinate vectors are linearly independent over ℚ. -/
theorem exponent_vectors_iff (A : J → ι →₀ ℕ) :
    Function.Injective (Finsupp.linearCombination ℕ A) ↔
      LinearIndependent ℚ (fun j i => (A j i : ℚ)) := by
  let f : (ι →₀ ℕ) →ₗ[ℕ] (ι → ℚ) :=
    { toFun := fun a i => (a i : ℚ)
      map_add' := by
        intro a b
        ext i
        simp
      map_smul' := by
        intro n a
        ext i
        simp [nsmul_eq_mul] }
  have hf : Function.Injective f := by
    intro a b h
    exact Finsupp.ext fun i => Nat.cast_injective (R := ℚ) (congrFun h i)
  change LinearIndependent ℕ A ↔ LinearIndependent ℚ (f ∘ A)
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ]
  exact ⟨fun h => independent_int (h.map_injOn f hf.injOn),
    fun h => LinearIndependent.of_comp f (h.restrict_scalars' ℕ)⟩

/-- Rational exponent-vector criterion over any coefficient field. -/
theorem rational_criterion {K : FieldC} {x : ι → ℂ} (hx : AlgebraicIndependent K x)
    (A : J → ι →₀ ℕ) :
    AlgebraicIndependent K (values x A) ↔ LinearIndependent ℚ (fun j i => (A j i : ℚ)) :=
  (criterion hx A).trans (exponent_vectors_iff A)

/-- The criterion applies to every independent family of logarithm branches. -/
theorem logarithmic_rational_criterion {x : ι → ℂ} (hx : LinearIndependent ℚ x)
    (he : ∀ i, IsAlgebraic ℚ (Complex.exp (x i))) (A : J → ι →₀ ℕ) :
    AlgebraicIndependent qbar (values x A) ↔ LinearIndependent ℚ (fun j i => (A j i : ℚ)) :=
  (logarithmic_criterion hx he A).trans (exponent_vectors_iff A)

/-- The family consisting of 2πi and the natural logarithms of all primes. -/
theorem prime_rational_criterion (A : J → Option Nat.Primes →₀ ℕ) :
    AlgebraicIndependent qbar
        (values (fun i : Option Nat.Primes => i.elim tatePeriod primeLog) A) ↔
      LinearIndependent ℚ (fun j i => (A j i : ℚ)) :=
  (prime_criterion A).trans (exponent_vectors_iff A)

end SharpShifts.Monomials
