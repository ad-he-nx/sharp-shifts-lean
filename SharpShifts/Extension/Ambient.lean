module

public import SharpShifts.Extension.Separation
public import SharpShifts.Extension.Fields

/-! # A complement to the logarithms in an arbitrary ambient field

For the existence statement of Section 13, a relative transcendence basis
suffices. This construction specifies no normalization of the complement.
-/

@[expose] public noncomputable section
namespace SharpShifts.Extension
open IntermediateField OAI.NumberTheory.Transcendence Set

theorem exists_complement (Ω : FieldC) (hΩ : Ω.acl = Ω)
    (hlog : (logSpace : Set ℂ) ⊆ Ω) {z : ℕ → ℂ}
    (hi : AlgebraicIndependent qbar z) (hs : Submodule.span ℚ (range z) = logSpace) :
    ∃ B : FieldC, qbar ≤ B ∧ B.acl = B ∧ AlgebraicIndependent B z ∧ ambient B = Ω := by
  have hq : qbar ≤ Ω := by
    rw [← hΩ, qbar, ← acl_bot]
    exact acl_mono bot_le
  have hz : range z ⊆ Ω := by
    apply Subset.trans _ hlog
    rw [← hs]
    exact Submodule.subset_span
  obtain ⟨ι,u,hu,hm,hcov,_⟩ := exists_rel_basis (qbar.adjoinSet (range z)) Ω
  let B := (qbar.adjoinSet (range u)).acl
  refine ⟨B, (le_adjoinSet ..).trans (le_acl _), acl_acl _,
    ai_acl_iff.mpr (interchange hi hu), ?_⟩
  rw [ambient_eq B hs]
  dsimp only [B]
  rw [closure_adjoin, ← adjoinSet_union, union_comm, adjoinSet_union]
  have hle : (qbar.adjoinSet (range z)).adjoinSet (range u) ≤ Ω :=
    adjoinSet_le_iff.mpr ⟨adjoinSet_le_iff.mpr ⟨hq,hz⟩, range_subset_iff.mpr hm⟩
  exact le_antisymm ((acl_mono hle).trans_eq hΩ) hcov

end SharpShifts.Extension
