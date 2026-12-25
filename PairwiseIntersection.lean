module

public import Rigidity

/-! # The intersection of two fields of logarithmic ratios

As in `ratios`, index `i` represents the original coordinate `i+1`.
The common monomials use signed differences, so the two exponent
sequences need not be ordered.
-/

@[expose] public noncomputable section

namespace SharpShifts.Extension

open IntermediateField Set
variable {B F H : FieldC} {z : ℕ → ℂ} {e f : ℕ → ℕ} {j : ℕ}

/-- The signed difference of the exponents on the same logarithm. -/
def exponentDifference (e f : ℕ → ℕ) (i : ℕ) : ℤ :=
  (e (i+1) : ℤ) - (f (i+1) : ℤ)

/-- The powers of the parameter cancel in these quotients. -/
def commonMonomial (z : ℕ → ℂ) (e f : ℕ → ℕ) (j i : ℕ) : ℂ :=
  ratios z e i ^ exponentDifference e f j / ratios z e j ^ exponentDifference e f i

def commonField (B : FieldC) (z : ℕ → ℂ) (e f : ℕ → ℕ) (j : ℕ) : FieldC :=
  (B.adjoinSet (commonMonomial z e f j '' {i | i ≠ j})).acl

theorem change_ratio (z : ℕ → ℂ) (e f : ℕ → ℕ) (i : ℕ) :
    ratios z f i = ratios z e i * τ ^ exponentDifference e f i := by
  rw [exponentDifference, zpow_sub₀ tau_ne, zpow_natCast, zpow_natCast,
    ← mul_div_assoc, recover]
  rfl

theorem commonMonomial_eq (z : ℕ → ℂ) (e f : ℕ → ℕ) (j i : ℕ) :
    commonMonomial z e f j i =
      ratios z f i ^ exponentDifference e f j / ratios z f j ^ exponentDifference e f i := by
  rw [change_ratio z e f i, change_ratio z e f j, mul_zpow, mul_zpow, ← zpow_mul,
    ← zpow_mul, mul_comm (exponentDifference e f i) (exponentDifference e f j),
    mul_div_mul_right _ _ (zpow_ne_zero _ tau_ne)]
  rfl

private theorem ratio_ne_zero (hi : AlgebraicIndependent B z) (e : ℕ → ℕ) (i : ℕ) :
    ratios z e i ≠ 0 :=
  div_ne_zero (hi.linearIndependent.ne_zero _) (pow_ne_zero _ tau_ne)

/-- A nonzero integer power suffices in an algebraically closed field. -/
private theorem mem_of_power {x : ℂ} {d : ℤ} (hc : F.acl = F)
    (hd : d ≠ 0) (hm : x ^ d ∈ F) : x ∈ F := by
  have hp : x ^ d.natAbs ∈ F := by
    rcases Int.natAbs_eq d with h | h
    · rwa [h, zpow_natCast] at hm
    · rw [h, zpow_neg, zpow_natCast] at hm
      simpa only [inv_inv] using F.inv_mem hm
  by_contra hn
  have ht : Transcendental F x := fun a => hn (hc ▸ mem_acl.mpr a)
  exact ht.pow (Int.natAbs_pos.mpr hd) (mem_acl.mp (le_acl _ hp))

/-- The selected coordinate in the second field is transcendental over the first. -/
theorem other_ratio_transcendental (hz : z 0 = τ) (hi : AlgebraicIndependent B z)
    (hj : e (j+1) ≠ f (j+1)) :
    Transcendental (paramField B z e) (ratios z f j) := by
  have hd : exponentDifference e f j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hj)
  intro ha
  have hm : ratios z f j ∈ paramField B z e := (param_closed B z e) ▸ mem_acl.mpr ha
  have hp := (paramField B z e).div_mem hm (ratio_mem B z e j)
  rw [change_ratio z e f j, mul_div_cancel_left₀ _ (ratio_ne_zero hi e j)] at hp
  have ht := mem_of_power (param_closed B z e) hd hp
  exact parameter_trans hz hi e (mem_acl.mp (le_acl _ ht))

/-- Adjoining the selected coordinate recovers all the ratios up to algebraic extension. -/
private theorem recover_field (g : ℕ → ℕ) (hi : AlgebraicIndependent B z)
    (hd : exponentDifference e f j ≠ 0)
    (hm : ∀ i, commonMonomial z e f j i =
      ratios z g i ^ exponentDifference e f j / ratios z g j ^ exponentDifference e f i) :
    commonField B z e f j ≤ paramField B z g ∧
    paramField B z g = ((commonField B z e f j).adjoinSet {ratios z g j}).acl := by
  let L := paramField B z g
  let H := commonField B z e f j
  have hl : H ≤ L := by
    refine acl_le_acl.mpr (adjoinSet_le_iff.mpr ⟨param_contains B z g, ?_⟩)
    rintro _ ⟨i, _, rfl⟩
    rw [hm]
    exact L.div_mem (zpow_mem (ratio_mem B z g i) _) (zpow_mem (ratio_mem B z g j) _)
  let A := (H.adjoinSet {ratios z g j}).acl
  have hHA : H ≤ A := (le_adjoinSet ..).trans (le_acl _)
  have hc : ratios z g j ∈ A :=
    le_acl _ (subset_adjoinSet _ _ (mem_singleton _))
  refine ⟨hl, le_antisymm ?_ (acl_le_acl.mpr (adjoinSet_le_iff.mpr
    ⟨hl, singleton_subset_iff.mpr (ratio_mem B z g j)⟩))⟩
  have hBH : B ≤ H := (le_adjoinSet ..).trans (le_acl _)
  refine acl_le_acl.mpr (adjoinSet_le_iff.mpr ⟨hBH.trans hHA, ?_⟩)
  rintro _ ⟨i, rfl⟩
  by_cases hij : i = j
  · exact hij.symm ▸ hc
  have hh : commonMonomial z e f j i ∈ H :=
    le_acl _ (subset_adjoinSet _ _ (mem_image_of_mem _ hij))
  rw [hm] at hh
  have hp := A.mul_mem (hHA hh) (zpow_mem hc (exponentDifference e f i))
  rw [div_mul_cancel₀ _ (zpow_ne_zero _ (ratio_ne_zero hi g j))] at hp
  exact mem_of_power (acl_acl _) hd hp

private theorem maximal_of_one_generator {x : ℂ} (hc : H.acl = H)
    (ht : Transcendental H x) (hF : F = (H.adjoinSet {x}).acl) : MaximalIn H F := by
  subst F
  have hx : x ∈ (H.adjoinSet {x}).acl :=
    le_acl _ (subset_adjoinSet _ _ (mem_singleton _))
  refine ⟨hc, lt_iff_le_not_ge.mpr ⟨(le_adjoinSet ..).trans (le_acl _),
    fun h => ht (mem_acl.mp (le_acl _ (h hx)))⟩, ?_⟩
  intro K hK hl hclosed
  have ha : IsAlgebraic K x := by
    by_contra hn
    have ai : AlgebraicIndependent K (fun _ : Unit => x) :=
      (algebraicIndependent_singleton_iff ()).mpr hn
    exact hK.ne (maximal_independence hc hK.le (by rw [range_const]; exact hl) ai).symm
  exact le_antisymm hl ((acl_le_acl.mpr (adjoinSet_le_iff.mpr
    ⟨hK.le.trans (le_acl _), singleton_subset_iff.mpr (mem_acl.mpr ha)⟩)).trans_eq hclosed)

/-- For any index where the exponents differ, the common monomials generate the
intersection up to algebraic closure. It is maximal in each of the two fields. -/
theorem pairwise_intersection (hz : z 0 = τ) (hi : AlgebraicIndependent B z)
    (hj : e (j+1) ≠ f (j+1)) :
    paramField B z e ⊓ paramField B z f = commonField B z e f j ∧
    MaximalIn (commonField B z e f j) (paramField B z e) ∧
    MaximalIn (commonField B z e f j) (paramField B z f) := by
  have hd : exponentDifference e f j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hj)
  obtain ⟨he, heq⟩ := recover_field e hi hd (fun _ => rfl)
  obtain ⟨hf, hfq⟩ := recover_field f hi hd (commonMonomial_eq z e f j)
  have ht := other_ratio_transcendental hz hi hj
  have hs := other_ratio_transcendental hz hi hj.symm
  have hc : (commonField B z e f j).acl = commonField B z e f j := acl_acl _
  have ai : AlgebraicIndependent (paramField B z e) (fun _ : Unit => ratios z f j) :=
    (algebraicIndependent_singleton_iff ()).mpr ht
  have intersection := closure_intersection he ai
  rw [range_const, param_closed, ← hfq, hc] at intersection
  exact ⟨intersection,
    maximal_of_one_generator hc (fun a => hs (a.mono_base hf)) heq,
    maximal_of_one_generator hc (fun a => ht (a.mono_base he)) hfq⟩

end SharpShifts.Extension
