module

public import InfiniteIntersections

/-! # Monomial generators for arbitrary intersections

Each element depends algebraically on finitely many coordinates.
Restrict all exponent rows to these coordinates and pivot until all
the remaining rows vanish. The number of active columns decreases
strictly, irrespective of the number of rows. -/

@[expose] public noncomputable section
namespace SharpShifts.Extension
open IntermediateField Set
open scoped Classical

variable {B : FieldC} {z : ℕ → ℂ} {e : ℕ → ℕ} {A : Set (ℕ → ℕ)}

/-- Laurent monomials whose integer weight vanishes for every row in A. -/
def invariantMonomials (z : ℕ → ℂ) (e : ℕ → ℕ) (A : Set (ℕ → ℕ)) : Set ℂ :=
  {u | ∃ (t : Finset ℕ) (m : ℕ → ℤ), u = ∏ i ∈ t, ratios z e i ^ m i ∧
    ∀ f ∈ A, ∑ i ∈ t, m i * exponentDifference e f i = 0}

private theorem monomial_change (z : ℕ → ℂ) (e f : ℕ → ℕ) (t : Finset ℕ) (m : ℕ → ℤ) :
    (∏ i ∈ t, ratios z f i ^ m i) =
      (∏ i ∈ t, ratios z e i ^ m i) * τ ^ (∑ i ∈ t, m i * exponentDifference e f i) := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.sum_insert hi,ih,
      change_ratio z e f i,mul_zpow,← zpow_mul,mul_comm (exponentDifference e f i),
      zpow_add₀ tau_ne]
    exact mul_mul_mul_comm ..

private def MonomialSystem (s : RatioSystem) (z : ℕ → ℂ) (e : ℕ → ℕ) (t : Finset ℕ) : Prop :=
  ∀ j, ∃ m : ℕ → ℤ, s.value j = ∏ i ∈ t, ratios z e i ^ m i ∧
    ∀ g, s.weight g j = ∑ i ∈ t, m i * exponentDifference e g i

variable {s : RatioSystem} {t : Finset ℕ}

private theorem MonomialSystem.pivot (hi : AlgebraicIndependent B z)
    (h : MonomialSystem s z e t) (f : ℕ → ℕ) (j : ℕ) :
    MonomialSystem (s.pivot f j) z e t := by
  intro k
  obtain ⟨m,hm,hw⟩ := h k
  obtain ⟨n,hn,hu⟩ := h j
  refine ⟨fun i => m i * s.weight f j - n i * s.weight f k,?_,?_⟩
  · change s.value k ^ s.weight f j / s.value j ^ s.weight f k = _
    rw [hm,hn,← Finset.prod_zpow,← Finset.prod_zpow,← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have hne : ratios z e i ≠ 0 := (RatioSystem.initial_represents hi e).1 i
    rw [zpow_sub₀ hne,zpow_mul,zpow_mul]
  · intro g
    change s.weight f j * s.weight g k - s.weight f k * s.weight g j = _
    rw [hw g,hu g]
    simp only [Finset.mul_sum,sub_mul,Finset.sum_sub_distrib]
    congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

private theorem eliminate_active (hz : z 0 = τ) (hi : AlgebraicIndependent B z)
    (hs : s.Represents B z) (hm : MonomialSystem s z e t)
    (r : Finset ℕ) (hr : ∀ f ∈ A, ∀ i ∉ r, s.weight f i = 0) {u : ℂ}
    (hu : u ∈ ratioHull B s.value) (ha : ∀ f ∈ A, u ∈ paramField B z f) :
    u ∈ (B.adjoinSet (invariantMonomials z e A)).acl := by
  induction r using Finset.strongInductionOn generalizing s with
  | _ r ih =>
    by_cases hn : ∃ f ∈ A, ∃ j, s.weight f j ≠ 0
    · obtain ⟨f,hf,j,hj⟩ := hn
      have hjr : j ∈ r := by by_contra h; exact hj (hr f hf j h)
      refine ih _ (Finset.erase_ssubset hjr) (hs.pivot f j) (hm.pivot hi f j) ?_ ?_
      · intro g hg i hni
        change s.weight f j * s.weight g i - s.weight f i * s.weight g j = 0
        by_cases he : i = j
        · rw [he,sub_self]
        · have hi' : i ∉ r := fun h => hni (Finset.mem_erase.mpr ⟨he,h⟩)
          rw [hr g hg _ hi',hr f hf _ hi',zero_mul,mul_zero,sub_self]
      · have hu' := IntermediateField.mem_inf.mpr ⟨hu,ha f hf⟩
        rw [(pivot_intersection (param_contains ..) (param_closed ..) (parameter_trans hz hi f)
          hs.1 (hs.2 f) hj).1] at hu'
        exact hu'
    · push Not at hn
      refine acl_mono (adjoinSet_mono le_rfl ?_) hu
      rintro _ ⟨j,rfl⟩
      obtain ⟨m,hv,hw⟩ := hm j
      exact ⟨t,m,hv,fun f hf => (hw f).symm.trans (hn f hf j)⟩

private def restrictRatios (z : ℕ → ℂ) (e : ℕ → ℕ) (t : Finset ℕ) : RatioSystem :=
  ⟨fun i => if i ∈ t then ratios z e i else 1,
    fun f i => if i ∈ t then exponentDifference e f i else 0⟩

private theorem restrict_represents (hi : AlgebraicIndependent B z) (e : ℕ → ℕ) (t : Finset ℕ) :
    (restrictRatios z e t).Represents B z := by
  have h := RatioSystem.initial_represents hi e
  constructor
  · intro i
    by_cases hi' : i ∈ t
    · simpa only [restrictRatios,ite_eq_left hi',RatioSystem.initial] using h.1 i
    · simp [restrictRatios,hi']
  · intro f i
    by_cases hi' : i ∈ t
    · simpa only [restrictRatios,ite_eq_left hi',RatioSystem.initial] using h.2 f i
    · simp [restrictRatios,hi']

private theorem restrict_monomial (z : ℕ → ℂ) (e : ℕ → ℕ) (t : Finset ℕ) :
    MonomialSystem (restrictRatios z e t) z e t := by
  intro j
  refine ⟨fun i => if i = j then 1 else 0,?_,?_⟩
  · by_cases hj : j ∈ t <;> simp [restrictRatios,apply_ite,hj]
  · intro g
    simp [restrictRatios,ite_mul]

/-- Every intersection, even for an uncountable family of assignments,
is generated up to relative algebraic closure by the Laurent monomials
orthogonal to all the exponent differences. -/
theorem arbitrary_intersection_generators (hz : z 0 = τ) (hi : AlgebraicIndependent B z)
    (e : ℕ → ℕ) (A : Set (ℕ → ℕ)) :
    familyIntersection B z e A = (B.adjoinSet (invariantMonomials z e A)).acl := by
  apply le_antisymm
  · intro u hu
    have hu' : u ∈ paramField B z e := (IntermediateField.mem_inf.mp hu).1
    obtain ⟨t,ht⟩ := mem_acl_adjoinSet_range.mp hu'
    refine eliminate_active hz hi (restrict_represents hi e t) (restrict_monomial z e t) t
      (fun f _ i h => by simp [restrictRatios,h]) ?_ ?_
    · refine acl_mono (adjoinSet_mono le_rfl ?_) ht
      rintro _ ⟨i,hi',rfl⟩
      exact ⟨i,by simp [restrictRatios,show i ∈ t from hi']⟩
    · intro f hf
      exact (show familyIntersection B z e A ≤ paramField B z f from
        inf_le_right.trans (iInf₂_le f hf)) hu
  · refine le_inf ((acl_mono (adjoinSet_le_iff.mpr ⟨param_contains ..,?_⟩)).trans_eq
      (param_closed ..)) (le_iInf₂ ?_)
    · rintro _ ⟨t,m,rfl,_⟩
      exact (paramField B z e).prod_mem fun i _ => zpow_mem (ratio_mem B z e i) _
    · intro f hf
      refine (acl_mono (adjoinSet_le_iff.mpr ⟨param_contains ..,?_⟩)).trans_eq (param_closed ..)
      rintro _ ⟨t,m,rfl,h⟩
      have he := monomial_change z e f t m
      rw [h f hf,zpow_zero,mul_one] at he
      rw [← he]
      exact (paramField B z f).prod_mem fun i _ => zpow_mem (ratio_mem B z f i) _

/-- A single Laurent monomial lies in the intersection precisely when
its integer exponent vector annihilates each difference row. -/
theorem monomial_mem_iff (hz : z 0 = τ) (hi : AlgebraicIndependent B z)
    (e : ℕ → ℕ) (A : Set (ℕ → ℕ)) (t : Finset ℕ) (m : ℕ → ℤ) :
    (∏ i ∈ t, ratios z e i ^ m i) ∈ familyIntersection B z e A ↔
      ∀ f ∈ A, ∑ i ∈ t, m i * exponentDifference e f i = 0 := by
  constructor
  · intro hm f hf
    let d := ∑ i ∈ t, m i * exponentDifference e f i
    have hu := (show familyIntersection B z e A ≤ paramField B z f from
      inf_le_right.trans (iInf₂_le f hf)) hm
    have hn : (∏ i ∈ t, ratios z e i ^ m i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ =>
        zpow_ne_zero _ ((RatioSystem.initial_represents hi e).1 i)
    have hv : (∏ i ∈ t, ratios z f i ^ m i) ∈ paramField B z f :=
      (paramField B z f).prod_mem fun i _ => zpow_mem (ratio_mem B z f i) _
    have hp := (paramField B z f).div_mem hv hu
    rw [monomial_change z e f,mul_div_cancel_left₀ _ hn] at hp
    change τ ^ d ∈ paramField B z f at hp
    change d = 0
    by_contra hd
    apply (parameter_trans hz hi f).pow (Int.natAbs_pos.mpr hd)
    apply mem_acl.mp
    apply le_acl
    rcases Int.natAbs_eq d with h | h
    · rwa [h,zpow_natCast] at hp
    · rw [h,zpow_neg,zpow_natCast] at hp
      simpa only [inv_inv] using (paramField B z f).inv_mem hp
  · intro h
    rw [arbitrary_intersection_generators hz hi]
    exact le_acl _ (subset_adjoinSet _ _ ⟨t,m,rfl,h⟩)

/-- For a fixed reference assignment, inclusion is equivalent to
inclusion of the sets of finitely supported integer annihilators. -/
theorem arbitrary_intersection_le_iff (hz : z 0 = τ) (hi : AlgebraicIndependent B z)
    (e : ℕ → ℕ) (A D : Set (ℕ → ℕ)) :
    familyIntersection B z e A ≤ familyIntersection B z e D ↔
      ∀ (t : Finset ℕ) (m : ℕ → ℤ),
        (∀ f ∈ A, ∑ i ∈ t, m i * exponentDifference e f i = 0) →
        (∀ f ∈ D, ∑ i ∈ t, m i * exponentDifference e f i = 0) := by
  constructor
  · intro h t m hm
    exact (monomial_mem_iff hz hi e D t m).mp (h ((monomial_mem_iff hz hi e A t m).mpr hm))
  · intro h
    rw [arbitrary_intersection_generators hz hi,arbitrary_intersection_generators hz hi]
    refine acl_mono (adjoinSet_mono le_rfl ?_)
    rintro _ ⟨t,m,rfl,hm⟩
    exact ⟨t,m,rfl,h t m hm⟩

/-- The integer annihilator completely determines the intersection. -/
theorem arbitrary_intersection_eq_iff (hz : z 0 = τ) (hi : AlgebraicIndependent B z)
    (e : ℕ → ℕ) (A D : Set (ℕ → ℕ)) :
    familyIntersection B z e A = familyIntersection B z e D ↔
      ∀ (t : Finset ℕ) (m : ℕ → ℤ),
        (∀ f ∈ A, ∑ i ∈ t, m i * exponentDifference e f i = 0) ↔
        (∀ f ∈ D, ∑ i ∈ t, m i * exponentDifference e f i = 0) := by
  rw [le_antisymm_iff,arbitrary_intersection_le_iff hz hi,arbitrary_intersection_le_iff hz hi]
  exact ⟨fun h t m => ⟨h.1 t m,h.2 t m⟩,
    fun h => ⟨fun t m => (h t m).mp,fun t m => (h t m).mpr⟩⟩

end SharpShifts.Extension
