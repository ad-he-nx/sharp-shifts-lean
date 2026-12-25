module

public import SharpShifts.Necessity

/-! Section 2, explicit witnesses and equality of the sets of matrices. -/
@[expose] public section
noncomputable section
namespace SharpShifts
open IntermediateField OAI.NumberTheory.Transcendence

variable {F K : FieldC} {z : ℂ}

theorem li_one (hz : z ∉ F) : LinearIndependent F ![1, z] := by
  apply LinearIndependent.pair_iff.mpr
  intro a b e
  simp only [Algebra.smul_def, IntermediateField.algebraMap_apply, mul_one] at e
  obtain ⟨hb,ha⟩ := affine_zero hz b.property a.property ((add_comm _ _).trans e)
  exact ⟨Subtype.ext ha, Subtype.ext hb⟩

theorem li_rat (hz : z ∉ (⊥ : FieldC)) : LinearIndependent ℚ ![1, z] := by
  apply LinearIndependent.pair_iff.mpr
  intro a b e
  rw [Rat.smul_def, Rat.smul_def, mul_one, add_comm] at e
  obtain ⟨hb,ha⟩ := affine_zero hz ((⊥ : FieldC).algebraMap_mem b)
    ((⊥ : FieldC).algebraMap_mem a) e
  exact ⟨(algebraMap ℚ ℂ).injective (ha.trans (map_zero _).symm),
    (algebraMap ℚ ℂ).injective (hb.trans (map_zero _).symm)⟩

theorem li_rat_rev (hz : z ∉ (⊥ : FieldC)) : LinearIndependent ℚ ![z, 1] := by
  apply LinearIndependent.pair_iff.mpr
  intro a b e
  exact (LinearIndependent.pair_iff.mp (li_rat hz) b a ((add_comm _ _).trans e)).symm

theorem rat_mem (F : FieldC) (q : ℚ) : (q : ℂ) ∈ F := F.algebraMap_mem q

theorem no_constant_rectangle {x y : Pair} (hx : LinearIndependent F x) (hy : y 0 ≠ 0)
    (hc : ∀ i j, x i * y j ∈ F) : False := by
  let a : F := ⟨_, F.div_mem (hc 0 0) (hc 1 0)⟩
  apply (linearIndependent_fin2.mp hx).2 a
  change (x 0 * y 0 / (x 1 * y 0)) * x 1 = x 0
  have hn := hx.ne_zero 1
  field_simp

theorem zero_mem (hF : ⊥ < F) : 0 ∈ differences F := by
  obtain ⟨a,ha,hn⟩ := IsConcreteLE.exists_of_lt hF
  have hm (i : Fin 2) : (![1,a] : Pair) i ∈ F := by
    fin_cases i
    · exact F.one_mem
    · exact ha
  exact ⟨_,_,li_rat hn,li_rat hn,fun i j => F.sub_mem (F.mul_mem (hm i) (hm j)) F.zero_mem,
    fun _ _ => logSpace.zero_mem⟩

theorem all_mem (ht : τ ∈ F) (A : Mat ℚ) : scale A ∈ differences F := by
  have hm (i : Fin 2) : (![1,τ] : Pair) i ∈ F := by
    fin_cases i
    · exact F.one_mem
    · exact ht
  exact ⟨_,_,li_rat tau_not_rat,li_rat tau_not_rat,
    fun i j => F.sub_mem (F.mul_mem (hm i) (hm j)) (F.mul_mem ht (rat_mem F _)),scale_mem A⟩

def rows (A : Mat ℚ) (z : ℂ) : Pair :=
  fun i => (A i 0 : ℂ) + (A i 1 : ℂ) * z

theorem rows_li {A : Mat ℚ} (hd : A.det ≠ 0) (hz : z ∉ (⊥ : FieldC)) :
    LinearIndependent ℚ (rows A z) := by
  have aux {a b : ℚ} (e : (a : ℂ) + b * z = 0) : a = 0 ∧ b = 0 :=
    LinearIndependent.pair_iff.mp (li_rat hz) a b (by simpa [Rat.smul_def])
  rw [linearIndependent_fin2]
  constructor
  · intro h
    obtain ⟨ha,hb⟩ := aux (a := A 1 0) (b := A 1 1) h
    exact hd (by rw [Matrix.det_fin_two,ha,hb]; ring)
  · intro q e
    rw [Rat.smul_def] at e
    unfold rows at e
    obtain ⟨ha,hb⟩ := aux (a := q * A 1 0 - A 0 0) (b := q * A 1 1 - A 0 1)
      (by push_cast; linear_combination e)
    apply hd
    rw [Matrix.det_fin_two, ← sub_eq_zero.mp ha, ← sub_eq_zero.mp hb]
    ring

/-- Left multiplication by A of (1,τ+b)ᵀ (τ,1). -/
theorem quadratic_mem (ht : τ ∉ F) (hq : HasQuadratic F) {A : Mat ℚ}
    (hd : A.det ≠ 0) : scale A ∈ differences F := by
  obtain ⟨b,c,e⟩ := hq
  have hn : τ + (b : ℂ) ∉ (⊥ : FieldC) := by
    intro he
    exact ht (by simpa using F.sub_mem (bot_le (a := F) he) b.property)
  refine ⟨_,_,rows_li hd hn,li_rat_rev tau_not_rat,?_,scale_mem A⟩
  intro i j
  fin_cases j
  · change ((A i 0 : ℂ) + (A i 1 : ℂ) * (τ + (b : ℂ))) * τ - τ * (A i 0 : ℂ) ∈ F
    convert F.mul_mem (rat_mem F (A i 1)) (F.neg_mem c.property) using 1
    linear_combination (A i 1 : ℂ) * e
  · change ((A i 0 : ℂ) + (A i 1 : ℂ) * (τ + (b : ℂ))) * 1 - τ * (A i 1 : ℂ) ∈ F
    convert F.add_mem (rat_mem F (A i 0)) (F.mul_mem (rat_mem F (A i 1)) b.property) using 1
    ring

/-- Exact three-way statement of Theorem 1. In the middle branch we
write GL₂(ℚ) as the set of matrices with nonzero determinant. -/
def classification (F : FieldC) : Set (Mat ℂ) :=
  if deg F = 1 then Set.range scale
  else if deg F = 2 then {0} ∪ scale '' {A | A.det ≠ 0}
  else {0}

theorem classify (h : LogIndependent K) (hF : F ≤ K) (hne : ⊥ < F) :
    differences F = classification F := by
  ext M
  unfold classification
  constructor
  · intro hm
    obtain ⟨A,rfl,ha⟩ := necessary h hF hm
    split
    · exact ⟨A,rfl⟩
    next h1 =>
      rcases ha.resolve_left h1 with rfl | ⟨h2,hd⟩
      · split <;> simp [scale_zero]
      · simp only [h2, ↓reduceIte]
        exact Or.inr ⟨A,hd,rfl⟩
  · split
    · next h1 =>
        rintro ⟨A,rfl⟩
        exact all_mem (deg_one.mp h1) A
    next h1 =>
      split
      · next h2 =>
          rintro (rfl | ⟨A,hd,rfl⟩)
          · exact zero_mem hne
          · have ht := mt deg_one.mpr h1
            exact quadratic_mem ht ((deg_two ht).mp h2) hd
      · rintro rfl
        exact zero_mem hne

theorem exact_shifts (h : LogIndependent K) (hF : F ≤ K)
    (h1 : deg F ≠ 1) (h2 : deg F ≠ 2) {M : Mat ℂ} (hm : M ∈ differences F) : M = 0 := by
  obtain ⟨A,rfl,ha⟩ := necessary h hF hm
  rcases ha.resolve_left h1 with rfl | ⟨hd,_⟩
  · exact scale_zero
  · exact (h2 hd).elim

theorem rational_empty_of (h : LogIndependent K) (ht : Transcendental (⊥ : FieldC) τ) :
    differences ⊥ = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro M hm
  have ⟨x,y,hx,hy,hc,_⟩ := hm
  obtain ⟨h1,h2⟩ := deg_neither ht
  rw [exact_shifts h bot_le h1 h2 hm] at hc
  obtain ⟨a,ha⟩ := mem_bot.mp ((⊥ : FieldC).div_mem (show x 0 * y 0 ∈ (⊥ : FieldC)
    by simpa using hc 0 0) (show x 1 * y 0 ∈ (⊥ : FieldC) by simpa using hc 1 0))
  apply (linearIndependent_fin2.mp hx).2 a
  rw [Algebra.smul_def,ha]
  have h' := hx.ne_zero 1
  have h'' := hy.ne_zero 0
  field_simp

end SharpShifts
