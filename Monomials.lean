module

public import SharpShifts.OpenAI

/-! # Exact independence criterion for families of logarithmic monomials -/
@[expose] public noncomputable section

namespace SharpShifts.Monomials
open MvPolynomial OAI.NumberTheory.Transcendence
variable {ι J : Type}

/-- The entries of an exponent vector have finite support. -/
def values (x : ι → ℂ) (A : J → ι →₀ ℕ) (j : J) : ℂ :=
  (A j).prod (fun i n => x i ^ n)

/-- Substitution on monomials acts on exponents by the corresponding
additive map. Thus the absence of collisions is necessary and sufficient. -/
theorem criterion {K : FieldC} {x : ι → ℂ} (hx : AlgebraicIndependent K x)
    (A : J → ι →₀ ℕ) :
    AlgebraicIndependent K (values x A) ↔
      Function.Injective (Finsupp.linearCombination ℕ A) := by
  let L := (Finsupp.linearCombination ℕ A).toAddMonoidHom
  let P : MvPolynomial J K →ₐ[K] MvPolynomial ι K :=
    AddMonoidAlgebra.mapDomainAlgHom K K L
  have he (d : J →₀ ℕ) : P (monomial d 1) = monomial (L d) 1 :=
    AddMonoidAlgebra.mapDomain_single
  have hs : (aeval (values x A) : MvPolynomial J K →ₐ[K] ℂ) = (aeval x).comp P := by
    apply algHom_ext
    intro j
    rw [aeval_X, AlgHom.comp_apply, X, he, aeval_monomial, map_one, one_mul]
    have hL : L (Finsupp.single j 1) = A j := by
      change Finsupp.linearCombination ℕ A (Finsupp.single j 1) = _
      rw [Finsupp.linearCombination_single, one_smul]
    rw [hL]
    rfl
  change Function.Injective (aeval (values x A) : MvPolynomial J K →ₐ[K] ℂ) ↔ _
  rw [hs]
  constructor
  · intro h d e hde
    apply monomial_left_injective (one_ne_zero : (1 : K) ≠ 0)
    apply h
    change L d = L e at hde
    rw [AlgHom.comp_apply, AlgHom.comp_apply, he, he, hde]
  · intro h
    have hp : Function.Injective P := AddMonoidAlgebra.mapDomain_injective (R := K) (f := L) h
    intro d e hde
    apply hp
    exact hx hde

/-- All logarithm branches are allowed. The index sets may be infinite. -/
theorem logarithmic_criterion {x : ι → ℂ} (hx : LinearIndependent ℚ x)
    (he : ∀ i, IsAlgebraic ℚ (Complex.exp (x i))) (A : J → ι →₀ ℕ) :
    AlgebraicIndependent qbar (values x A) ↔
      Function.Injective (Finsupp.linearCombination ℕ A) :=
  criterion (logarithm_theorem ι x (fun i => mem_algebraicClosure_iff.mpr (he i)) hx) A

/-- No independence hypothesis on the variables is needed for this family.
The extra variable is the period 2πi. -/
theorem prime_criterion (A : J → Option Nat.Primes →₀ ℕ) :
    AlgebraicIndependent qbar
        (values (fun i : Option Nat.Primes => i.elim tatePeriod primeLog) A) ↔
      Function.Injective (Finsupp.linearCombination ℕ A) := by
  apply logarithmic_criterion linearIndependent_tatePeriod_primeLog
  rintro (_|p)
  · change IsAlgebraic ℚ (Complex.exp tatePeriod)
    rw [exp_tatePeriod]
    exact isAlgebraic_one
  · exact mem_algebraicClosure_iff.mp (primeLog_mem_logSpace p)

end SharpShifts.Monomials
