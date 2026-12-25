module

public import SharpShifts.Affine

/-! The two exponential tests in the second part of Corollary 7. -/
@[expose] public section
noncomputable section
namespace SharpShifts
open IntermediateField OAI.NumberTheory.Transcendence Submodule Set

variable {F K : FieldC} {z : ℂ}

theorem LogIndependent.intersection (h : LogIndependent K) (hz : z ∈ K) (hl : z ∈ logSpace) :
    z ∈ span ℚ ({τ} : Set ℂ) := by
  obtain ⟨ht,ι,v,hi,hs⟩ := h
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro f hf
  have he := reads_span K.algebraMap_mem (singleton_subset_iff.mpr ht)
    (f := f) (v := v) (fun u hu => (mem_dualAnnihilator _).mp hf u (subset_span hu)) 1
    (z := z) (by rw [singleton_union]; exact hs hl)
  have he' := he.equal (Reads.const _ _ hz) hi rfl
  apply (algebraMap ℚ ℂ).injective
  simpa using he'

theorem log_zero (h : LogIndependent K) (hF : F ≤ K) (ht : τ ∉ F)
    (hz : z ∈ F) (hl : z ∈ logSpace) : z = 0 := by
  obtain ⟨q,hq⟩ := mem_span_singleton.mp (h.intersection (hF hz) hl)
  rw [Rat.smul_def] at hq
  have h0 := (affine_zero ht (rat_mem F q) (F.neg_mem hz) (by rw [hq, add_neg_cancel])).1
  rwa [h0,zero_mul,eq_comm] at hq

theorem affine_V {a b : ℂ} (ha : a ∈ F) (h : b - a ∈ logSpace) : b ∈ V F := by
  simpa using (V F).add_mem (log_V F h) (mem_V ha)

def ThreeTest (F : FieldC) : Prop :=
  ∀ x₁ x₂ y : ℂ, x₁ ≠ 0 → x₂ ≠ 0 → y ≠ 0 → ∀ β₁ β₂ γ α : F,
    x₁ * y - β₁ ∈ logSpace → x₂ * y - β₂ ∈ logSpace →
    (γ : ℂ) * x₁ / x₂ - α ∈ logSpace →
    x₂ * y = β₂ ∨ (γ : ℂ) * x₁ = α * x₂

def FiveTest (F : FieldC) : Prop :=
  ∀ x y : Pair, LinearIndependent ℚ x → LinearIndependent ℚ y →
    ∀ M : Mat ℂ, (∀ i j, x i * y j - M i j ∈ F) → (∀ i j, M i j ∈ logSpace) →
    ∀ γ α : F, (γ : ℂ) * x 1 / x 0 - α ∈ logSpace →
    M = 0 ∧ (γ : ℂ) * x 1 = α * x 0

theorem three_test (h : LogIndependent K) (hF : F ≤ K) (hd : 2 < deg F) :
    ThreeTest F := by
  intro x₁ x₂ y _ hx₂ _ β₁ β₂ γ α h₁ h₂ h₃
  obtain ⟨h1,h2⟩ := deg_gt_two_iff.mp hd
  have ht := mt deg_one.mpr h1
  have hp := product_test h hF h2 _ _ (affine_V β₂.property h₂) (affine_V α.property h₃)
  have e : x₂ * y * (γ * x₁ / x₂) = γ * (x₁ * y) := by field_simp
  rcases hp (e.symm ▸ mul_V γ.property (affine_V β₁.property h₁)) with ha | hb
  · exact Or.inl (sub_eq_zero.mp (log_zero h hF ht (F.sub_mem ha β₂.property) h₂))
  · exact Or.inr ((div_eq_iff hx₂).mp
      (sub_eq_zero.mp (log_zero h hF ht (F.sub_mem hb α.property) h₃)))

theorem five_test (h : LogIndependent K) (hF : F ≤ K) (hd : 2 < deg F) :
    FiveTest F := by
  intro x y hx hy M hc hm γ α he
  obtain ⟨h1,h2⟩ := deg_gt_two_iff.mp hd
  have hz := exact_shifts h hF h1 h2 (M := M) ⟨x,y,hx,hy,hc,hm⟩
  subst M
  have hp (i j) : x i * y j ∈ F := by simpa using hc i j
  have hr : x 1 / x 0 ∈ F := by
    have e : x 1 / x 0 = (x 1 * y 0) / (x 0 * y 0) := (mul_div_mul_right _ _ (hy.ne_zero 0)).symm
    rw [e]
    exact F.div_mem (hp _ _) (hp _ _)
  have ha : (γ : ℂ) * x 1 / x 0 - α ∈ F := by
    rw [mul_div_assoc]
    exact F.sub_mem (F.mul_mem γ.property hr) α.property
  exact ⟨rfl,(div_eq_iff (hx.ne_zero 0)).mp (sub_eq_zero.mp
    (log_zero h hF (mt deg_one.mpr h1) ha he))⟩

theorem quad_if_small (hd : ¬2 < deg F) : HasQuadratic F := by
  by_cases ht : τ ∈ F
  · exact ⟨0,⟨-(τ^2), F.neg_mem (F.pow_mem ht 2)⟩,by simp⟩
  · exact (deg_two ht).mp (by
      by_contra he
      exact hd (deg_gt_two_iff.mpr ⟨mt deg_one.mp ht,he⟩))

/-- The witness in degree one is obtained by setting b = 0. -/
theorem witness_if_small (hd : ¬2 < deg F) :
    ∃ b c : F, τ ^ 2 + (b : ℂ) * τ + (c : ℂ) = 0 ∧ τ + (b : ℂ) ∉ (⊥ : FieldC) := by
  by_cases ht : τ ∈ F
  · refine ⟨0,⟨-(τ^2), F.neg_mem (F.pow_mem ht 2)⟩,by simp,?_⟩
    simpa using tau_not_rat
  · obtain ⟨b,c,e⟩ := quad_if_small hd
    exact ⟨b,c,e,fun h => ht (by simpa using F.sub_mem (bot_le (a := F) h) b.property)⟩

theorem three_iff (h : LogIndependent K) (hF : F ≤ K) :
    ThreeTest F ↔ 2 < deg F := by
  refine ⟨fun hp => ?_,three_test h hF⟩
  by_contra hd
  obtain ⟨b,c,e,hn⟩ := witness_if_small hd
  have hne : τ + (b : ℂ) ≠ 0 := fun he => hn (he.symm ▸ (⊥ : FieldC).zero_mem)
  have he : τ * (τ + (b : ℂ)) - ((-c : F) : ℂ) = 0 := by
    rw [IntermediateField.coe_neg]
    linear_combination e
  have hv := hp τ 1 (τ + b) tatePeriod_ne_zero one_ne_zero hne (-c) b 1 0
    (he.symm ▸ logSpace.zero_mem) (by simp) (by simp)
  rcases hv with hv|hv
  · exact tatePeriod_ne_zero (show τ = 0 by linear_combination hv)
  · simp at hv

theorem five_iff (h : LogIndependent K) (hF : F ≤ K) :
    FiveTest F ↔ 2 < deg F := by
  refine ⟨fun hp => ?_,five_test h hF⟩
  by_contra hd
  obtain ⟨b,c,e,hn⟩ := witness_if_small hd
  let M : Mat ℂ := !![τ,0;0,τ]
  have hm : ∀ i j, M i j ∈ logSpace := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [M, τ]
  have hc : ∀ i j, (![1,τ+(b : ℂ)] : Pair) i * (![τ,1] : Pair) j - M i j ∈ F := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [M]
    · rw [show (τ + (b : ℂ)) * τ = -(c : ℂ) by linear_combination e]
      exact F.neg_mem c.property
  have hz := (hp _ _ (li_rat hn) (li_rat_rev tau_not_rat) M hc hm 1 b (by simp [τ])).1
  exact tatePeriod_ne_zero (congrArg (fun N : Mat ℂ => N 0 0) hz)

end SharpShifts
