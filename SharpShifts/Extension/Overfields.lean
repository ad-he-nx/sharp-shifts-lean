module

public import SharpShifts.Extension.Ambient

/-! The existence assertion of §13 needs no comparison hypothesis when
the coefficient field is free to vary. -/
@[expose] public noncomputable section
namespace SharpShifts.Extension
open IntermediateField OAI.NumberTheory.Transcendence Set

/-- In every relatively algebraically closed ambient field containing
the logarithms, all four sharp and product tests can hold while the
strong four exponentials test fails. -/
theorem separation_in (Ω : FieldC) (hΩ : Ω.acl = Ω) (hl : (logSpace : Set ℂ) ⊆ Ω) :
    ∃ F : FieldC, qbar ≤ F ∧ MaximalIn F Ω ∧ Ω = plus F ∧
      differences F = {0} ∧ ProductTest F ∧ ThreeTest F ∧ FiveTest F ∧ ¬ RectangleTest F := by
  obtain ⟨z,hz,hi,hs⟩ := logarithm_coordinates
  obtain ⟨B,hq,_,hb,he⟩ := exists_complement Ω hΩ hl hi hs
  obtain ⟨F,hF,hm,ha,ht⟩ := separation hz hb hs
  rw [← he]
  exact ⟨F,hq.trans hF,hm,ha,ht⟩

theorem separation_complex :
    ∃ F : FieldC, qbar ≤ F ∧ MaximalIn F ⊤ ∧ (⊤ : FieldC) = plus F ∧
      differences F = {0} ∧ ProductTest F ∧ ThreeTest F ∧ FiveTest F ∧ ¬ RectangleTest F :=
  separation_in ⊤ (top_unique (le_acl _)) (fun _ _ => mem_top)

/-- The same basis works for every degree bound, in the chosen ambient field. -/
theorem finite_degree_in (Ω : FieldC) (hΩ : Ω.acl = Ω) (hl : (logSpace : Set ℂ) ⊆ Ω) :
    ∃ z : ℕ → ℂ, z 0 = τ ∧ LinearIndependent ℚ z ∧
      Submodule.span ℚ (range z) = logSpace ∧
      ∀ h : ℕ, 1 ≤ h → ∃ F : FieldC, qbar ≤ F ∧ MaximalIn F Ω ∧ Ω = plus F ∧
        (∀ p : MvPolynomial ℕ F, p.totalDegree ≤ h → MvPolynomial.aeval z p = 0 → p = 0) ∧
        (∀ K : FieldC, F < K → K ≤ Ω → ¬ LinearIndependent K z) := by
  obtain ⟨z,hz,hi,hs⟩ := logarithm_coordinates
  obtain ⟨B,hq,_,hb,he⟩ := exists_complement Ω hΩ hl hi hs
  refine ⟨z,hz,hi.linearIndependent.restrict_scalars' ℚ,hs,?_⟩
  intro h hh
  let e := fun i : ℕ => (h+1)^i
  rw [← he,ambient_eq B hs]
  obtain ⟨hl,hm⟩ := maximal_parameter hz hb e
  exact ⟨_,hq.trans (param_contains B z e),⟨param_closed ..,hl,fun K h hK => (hm K h hK).1⟩,
    decomposition B hz e,bounded_degree hz hb h hh⟩

end SharpShifts.Extension
