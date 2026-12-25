module

public import SharpShifts.Extra
public import OAI.NumberTheory.Transcendence.Proofs.ExponentialAndLogarithmIndependence

/-! No period assumptions are needed in this file. Import the actual proof,
not the Comparator challenge statement. -/
@[expose] public section
noncomputable section
namespace SharpShifts
open IntermediateField OAI.NumberTheory.Transcendence

theorem logarithm_theorem : Exponential.LogAI.{0} :=
  Exponential.LogAI.assembled

theorem tau_transcendental : Transcendental qbar τ :=
  tau_transcendental_of logarithm_theorem

theorem tau_transcendental_rat : Transcendental (⊥ : FieldC) τ :=
  fun h => tau_transcendental (h.mono_base bot_le)

theorem tate_log_independent : LogIndependent tateField :=
  tate_log_independent_of logarithm_theorem

theorem rational_empty : differences ⊥ = ∅ :=
  rational_empty_of tate_log_independent tau_transcendental_rat

/-- All three cases, with no arithmetic hypotheses, for every subfield of
the relative algebraic closure of ℚ̄(2πi). -/
theorem classify_tate {F : FieldC} (hne : ⊥ < F) (hle : F ≤ tateField) :
    differences F = classification F :=
  classify tate_log_independent hle hne

theorem classify_algebraic : differences qbar = {0} :=
  classify_gt_two tate_log_independent qbar_le_tate qbar_nontrivial
    (deg_gt_two_iff.mpr (deg_neither tau_transcendental))

/-- The sharp four exponentials conjecture with four arbitrary algebraic shifts. -/
theorem sharp_four_exponentials {x y : Pair} (hx : LinearIndependent ℚ x)
    (hy : LinearIndependent ℚ y) (β : Mat ℂ)
    (hb : ∀ i j, IsAlgebraic ℚ (β i j))
    (he : ∀ i j, IsAlgebraic ℚ (Complex.exp (x i * y j - β i j))) :
    ∀ i j, x i * y j = β i j :=
  sharp_algebraic_of logarithm_theorem hx hy β hb he

theorem classify_power {F : FieldC} (h : F ≤ qbar) {m : ℕ} (hm : 0 < m) :
    differences (F.adjoinSet {τ ^ m}) =
      if m = 1 then Set.range scale
      else if m = 2 then {0} ∪ scale '' {A | A.det ≠ 0}
      else {0} := by
  have ht : Transcendental F τ := fun he => tau_transcendental (he.mono_base h)
  have hl : F.adjoinSet {τ ^ m} ≤ tateField := adjoinSet_le_iff.mpr
    ⟨h.trans qbar_le_tate, Set.singleton_subset_iff.mpr (tateField.pow_mem tau_tate m)⟩
  have hn : ⊥ < F.adjoinSet {τ ^ m} := by
    refine lt_iff_le_not_ge.mpr ⟨bot_le,fun he => ?_⟩
    have hu : τ ^ m ∈ F := bot_le (a := F) (he (subset_adjoinSet _ _ (Set.mem_singleton _)))
    exact (ht.pow hm) (mem_acl.mp (le_acl _ hu))
  rw [classify_tate hn hl, classification, degree_power ht hm]
  split_ifs <;> first | rfl | (exfalso; norm_cast at *)

end SharpShifts
