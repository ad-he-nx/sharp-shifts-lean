module

public import SharpShifts.Extension.LogProducts
public import SharpShifts.Extension.ModularNomes

/-! # Products over an arbitrary logarithmically independent field -/

@[expose] public noncomputable section

namespace SharpShifts.Strong
open IntermediateField OAI.NumberTheory.Transcendence
variable {K B : FieldC} {u v : ℂ}

/-- For nonzero logarithms the product lies in the coefficient field
precisely when both logarithms are rational periods. -/
theorem product_in_field (h : LogIndependent K)
    (hu : u ∈ logSpace) (hv : v ∈ logSpace) (hu₀ : u ≠ 0) (hv₀ : v ≠ 0) :
    u * v ∈ K ↔
      u ∈ Submodule.span ℚ ({τ} : Set ℂ) ∧ v ∈ Submodule.span ℚ ({τ} : Set ℂ) := by
  constructor
  · intro hh
    rcases (log_product_iff h hu hv).mp (mem_V hh) with htu | htv
    · have h' := K.div_mem hh (mem_of_tau_span h htu)
      rw [mul_div_cancel_left₀ _ hu₀] at h'
      exact ⟨htu, h.intersection h' hv⟩
    · have h' := K.div_mem hh (mem_of_tau_span h htv)
      rw [mul_div_cancel_right₀ _ hv₀] at h'
      exact ⟨h.intersection h' hu, htv⟩
  · rintro ⟨htu, htv⟩
    exact K.mul_mem (mem_of_tau_span h htu) (mem_of_tau_span h htv)

/-- This version allows one of the exponentials to be a root of unity. -/
theorem mixed_product (h : LogIndependent K) (hle : B ≤ K) (ht : Transcendental B τ)
    (hu : u ∈ logSpace) (hv : v ∈ logSpace) (hu₀ : u ≠ 0) (hv₀ : v ≠ 0)
    (hn : (¬ ∃ m : ℕ, 0 < m ∧ (Complex.exp u)^m = 1) ∨
          (¬ ∃ m : ℕ, 0 < m ∧ (Complex.exp v)^m = 1)) :
    AlgebraicIndependent B ![(Real.pi : ℂ)^2, u*v] := by
  apply algebraic_pair hle (pi_sq_mem h) (pi_sq_transcendental ht)
  intro ha
  have hc : LogIndependent K.acl := by
    obtain ⟨hk, ι, x, hi, hs⟩ := h
    exact ⟨le_acl K hk, ι, x, ai_acl_iff.mpr hi, hs⟩
  obtain ⟨hu', hv'⟩ := (product_in_field hc hu hv hu₀ hv₀).mp (mem_acl.mpr ha)
  exact hn.elim (fun h => h (Modular.cls_zero_iff_torsion.mp (Modular.cls_zero.mpr hu')))
    (fun h => h (Modular.cls_zero_iff_torsion.mp (Modular.cls_zero.mpr hv')))

end SharpShifts.Strong
