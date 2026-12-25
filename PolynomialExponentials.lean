module

public import SharpShifts.OpenAI
public import OAI.NumberTheory.Transcendence.Fields.Option

/-! # Exponentiation inside the algebraic closure of a logarithm field -/
@[expose] public noncomputable section

namespace SharpShifts.Logarithms
open MvPolynomial IntermediateField OAI.NumberTheory.Transcendence

variable {ι : Type} {x : ι → ℂ}

/-- The algebraic closure of a logarithm field introduces no additional
logarithms apart from rational linear combinations of its generators. -/
theorem algebraic_exp_iff (hx : LinearIndependent ℚ x)
    (he : ∀ i, IsAlgebraic ℚ (Complex.exp (x i))) {z : ℂ}
    (hz : IsAlgebraic (qbar.adjoinSet (Set.range x)) z) :
    IsAlgebraic ℚ (Complex.exp z) ↔ z ∈ Submodule.span ℚ (Set.range x) := by
  constructor
  · intro hz'
    by_contra hn
    have hl : LinearIndependent ℚ (fun i : Option ι => i.elim z x) :=
      linearIndependent_option.mpr ⟨hx, hn⟩
    have hi := logarithm_theorem _ _ (by
      rintro (_|i)
      · exact mem_algebraicClosure_iff.mpr hz'
      · exact mem_algebraicClosure_iff.mpr (he i)) hl
    exact (ai_option_iff'.mp hi).2 hz
  · intro h
    have hs : Submodule.span ℚ (Set.range x) ≤ logSpace := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact mem_algebraicClosure_iff.mpr (he i)
    exact mem_algebraicClosure_iff.mp (hs h)

/-- The criterion is an identity of polynomials. In particular no nonzero
constant term or nonlinear term can occur. -/
theorem polynomial_exp_iff (hx : LinearIndependent ℚ x)
    (he : ∀ i, IsAlgebraic ℚ (Complex.exp (x i))) (p : MvPolynomial ι qbar) :
    IsAlgebraic ℚ (Complex.exp (aeval x p)) ↔
      p ∈ Submodule.span ℚ (Set.range (X : ι → MvPolynomial ι qbar)) := by
  have hm : aeval x p ∈ Algebra.adjoin qbar (Set.range x) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨p, rfl⟩
  have hm' : aeval x p ∈ qbar.adjoinSet (Set.range x) :=
    (Algebra.adjoin_le (S := (adjoin qbar (Set.range x)).toSubalgebra)
      (subset_adjoin qbar (Set.range x))) hm
  rw [algebraic_exp_iff hx he (mem_acl.mp (le_acl _ hm'))]
  let L : MvPolynomial ι qbar →ₗ[ℚ] ℂ := (aeval x).toLinearMap.restrictScalars ℚ
  have hL : Function.Injective L :=
    logarithm_theorem _ x (fun i => mem_algebraicClosure_iff.mpr (he i)) hx
  have hs : (Submodule.span ℚ (Set.range (X : ι → MvPolynomial ι qbar))).map L =
      Submodule.span ℚ (Set.range x) := by
    rw [Submodule.map_span, ← Set.range_comp]
    have hX : L ∘ X = x := funext (fun i => aeval_X x i)
    rw [hX]
  rw [← hs, Submodule.mem_map]
  constructor
  · rintro ⟨q,hq,h⟩
    exact hL (show L q = L p from h) ▸ hq
  · exact fun h => ⟨p,h,rfl⟩

end SharpShifts.Logarithms
