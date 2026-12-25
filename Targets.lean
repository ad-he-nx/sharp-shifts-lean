module

public import SharpShifts.Tests

/-! # Exponential tests over the algebraic numbers

The logarithm space uses all branches. Independence of the two pairs in
the strong test is taken over the algebraic numbers. The sharp test
only requires rational independence.
-/
@[expose] public noncomputable section
namespace SharpShiftTests
open IntermediateField

theorem sharp_four_over_algebraics {x y : Fin 2 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
    (β : Mat ℂ) (hb : ∀ i j, IsAlgebraic ℚ (β i j))
    (he : ∀ i j, IsAlgebraic ℚ (Complex.exp (x i * y j - β i j))) :
    ∀ i j, x i * y j = β i j :=
  sharp_four_exponentials hx hy β hb he

/-- Ordinary four exponentials by specializing the shifts to zero. -/
theorem ordinary_four_exponentials {x y : Fin 2 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y) :
    ∃ i j, Transcendental ℚ (Complex.exp (x i * y j)) := by
  by_contra! h
  have he (i j : Fin 2) : IsAlgebraic ℚ (Complex.exp (x i * y j)) :=
    Classical.byContradiction (h i j)
  have ht := sharp_four_over_algebraics hx hy 0 (fun _ _ => isAlgebraic_zero) (by simpa using he)
  exact (mul_ne_zero (hx.ne_zero 0) (hy.ne_zero 0)) (ht 0 0)

/-- Strong four exponentials over the field of algebraic numbers. -/
theorem strong_four_exponentials {x y : Fin 2 → ℂ} (hx : LinearIndependent qbar x)
    (hy : LinearIndependent qbar y) : ∃ i j, x i * y j ∉ V qbar :=
  SharpShifts.rectangle_test SharpShifts.tate_log_independent SharpShifts.qbar_le_tate
    (SharpShifts.deg_neither SharpShifts.tau_transcendental).2 x y hx hy

theorem ordinary_three_exponentials {x₁ x₂ y γ : ℂ} (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hy : y ≠ 0)
    (hγ : IsAlgebraic ℚ γ) (hγ₀ : γ ≠ 0) :
    Transcendental ℚ (Complex.exp (x₁ * y)) ∨
    Transcendental ℚ (Complex.exp (x₂ * y)) ∨
    Transcendental ℚ (Complex.exp (γ * x₁ / x₂)) :=
  three_exponentials hx₁ hx₂ hy hγ hγ₀

theorem sharp_three_over_algebraics {x₁ x₂ y β₁ β₂ γ α : ℂ}
    (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hy : y ≠ 0)
    (hβ₁ : IsAlgebraic ℚ β₁) (hβ₂ : IsAlgebraic ℚ β₂)
    (hγ : IsAlgebraic ℚ γ) (hα : IsAlgebraic ℚ α)
    (h₁ : IsAlgebraic ℚ (Complex.exp (x₁ * y - β₁)))
    (h₂ : IsAlgebraic ℚ (Complex.exp (x₂ * y - β₂)))
    (h₃ : IsAlgebraic ℚ (Complex.exp (γ * x₁ / x₂ - α))) :
    x₂ * y = β₂ ∨ γ * x₁ = α * x₂ :=
  sharp_three_exponentials hx₁ hx₂ hy hβ₁ hβ₂ hγ hα h₁ h₂ h₃

/-- The first product need not be assumed transcendental. -/
theorem strong_three_without_first_hypothesis {x₁ x₂ y : ℂ} (hx₂ : x₂ ≠ 0)
    (hu : Transcendental ℚ (x₂ * y)) (hv : Transcendental ℚ (x₁ / x₂)) :
    x₁ * y ∉ V qbar ∨ x₂ * y ∉ V qbar ∨ x₁ / x₂ ∉ V qbar :=
  strong_three_exponentials hx₂ hu hv

theorem sharp_five_over_algebraics {x y : Fin 2 → ℂ} {γ α : ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
    (β : Mat ℂ) (hb : ∀ i j, IsAlgebraic ℚ (β i j))
    (hγ : IsAlgebraic ℚ γ) (hα : IsAlgebraic ℚ α)
    (he : ∀ i j, IsAlgebraic ℚ (Complex.exp (x i * y j - β i j)))
    (h₅ : IsAlgebraic ℚ (Complex.exp (γ * x 1 / x 0 - α))) :
    (∀ i j, x i * y j = β i j) ∧ γ * x 1 = α * x 0 :=
  sharp_five_exponentials hx hy β hb hγ hα he h₅

/-- The real pair is algebraically independent, even when a = b. -/
theorem real_logarithmic_independence {a b : ℝ} (ha : 0 < a) (ha₁ : a ≠ 1) (ha' : IsAlgebraic ℚ a)
    (hb : 0 < b) (hb₁ : b ≠ 1) (hb' : IsAlgebraic ℚ b) :
    AlgebraicIndependent ℚ ![Real.pi ^ 2, Real.log a * Real.log b] :=
  SharpShifts.Strong.real_log_product_rat ha ha₁ ha' hb hb₁ hb'

theorem weak_four_exponentials {a b : ℝ} (ha : 0 < a) (ha₁ : a ≠ 1) (ha' : IsAlgebraic ℚ a)
    (hb : 0 < b) (hb₁ : b ≠ 1) (hb' : IsAlgebraic ℚ b) :
    LinearIndependent ℚ ![Real.pi ^ 2, Real.log a * Real.log b] :=
  (real_logarithmic_independence ha ha₁ ha' hb hb₁ hb').linearIndependent

end SharpShiftTests

namespace SharpShifts.Strong
open IntermediateField OAI.NumberTheory.Transcendence
variable {u v : ℂ}

/-- For nonzero logarithms of algebraic numbers the product is algebraic
over the Tate field exactly when both logarithms are rational periods. -/
theorem product_algebraic_iff (hu : u ∈ logSpace) (hv : v ∈ logSpace)
    (hu₀ : u ≠ 0) (hv₀ : v ≠ 0) :
    IsAlgebraic tateField (u*v) ↔
      u ∈ Submodule.span ℚ ({τ} : Set ℂ) ∧ v ∈ Submodule.span ℚ ({τ} : Set ℂ) := by
  have h := tate_log_independent
  constructor
  · intro hm
    have hh := mem_acl.mpr hm
    rw [show tateField.acl = tateField from acl_acl _] at hh
    rcases (log_product_iff h hu hv).mp (mem_V hh) with htu | htv
    · have h' := tateField.div_mem hh (mem_of_tau_span h htu)
      rw [mul_div_cancel_left₀ _ hu₀] at h'
      exact ⟨htu, h.intersection h' hv⟩
    · have h' := tateField.div_mem hh (mem_of_tau_span h htv)
      rw [mul_div_cancel_right₀ _ hv₀] at h'
      exact ⟨h.intersection h' hu, htv⟩
  · rintro ⟨htu, htv⟩
    exact mem_acl.mp (le_acl _ (tateField.mul_mem (mem_of_tau_span h htu) (mem_of_tau_span h htv)))

/-- The extension of weak four exponentials to arbitrary logarithm branches.
At least one of the exponentials must be non-torsion. -/
theorem complex_product (hu : u ∈ logSpace) (hv : v ∈ logSpace)
    (hu₀ : u ≠ 0) (hv₀ : v ≠ 0)
    (hn : (¬ ∃ m : ℕ, 0 < m ∧ (Complex.exp u)^m = 1) ∨
          (¬ ∃ m : ℕ, 0 < m ∧ (Complex.exp v)^m = 1)) :
    AlgebraicIndependent qbar ![(Real.pi : ℂ)^2, u*v] := by
  apply algebraic_pair qbar_le_tate (pi_sq_mem tate_log_independent)
    (pi_sq_transcendental tau_transcendental)
  intro ha
  obtain ⟨hu', hv'⟩ := (product_algebraic_iff hu hv hu₀ hv₀).mp ha
  exact hn.elim (fun h => h (Modular.cls_zero_iff_torsion.mp (Modular.cls_zero.mpr hu')))
    (fun h => h (Modular.cls_zero_iff_torsion.mp (Modular.cls_zero.mpr hv')))

end SharpShifts.Strong
