module

public import SharpShifts.Algebraic

/-! Section 8. The product and rectangle tests for the affine logarithm span. -/
@[expose] public section
noncomputable section
namespace SharpShifts
open IntermediateField OAI.NumberTheory.Transcendence Submodule Set

variable {F K : FieldC} {u v : ℂ}

def V (F : FieldC) : Submodule F ℂ := span F (insert 1 (logSpace : Set ℂ))
def plane (F : FieldC) : Submodule F ℂ := span F ({1, τ} : Set ℂ)

theorem one_V (F : FieldC) : (1 : ℂ) ∈ V F := subset_span (mem_insert _ _)
theorem log_V (F : FieldC) {z : ℂ} (h : z ∈ logSpace) : z ∈ V F :=
  subset_span (Or.inr h)
theorem tau_V (F : FieldC) : τ ∈ V F := log_V F two_pi_I_mem_logSpace

theorem mem_V {z : ℂ} (hz : z ∈ F) : z ∈ V F := by
  simpa [Algebra.smul_def] using (V F).smul_mem (⟨z,hz⟩ : F) (one_V F)

theorem mul_V {z w : ℂ} (hz : z ∈ F) (hw : w ∈ V F) : z * w ∈ V F :=
  (V F).smul_mem (⟨z,hz⟩ : F) hw

theorem plane_form {z : ℂ} (hz : z ∈ plane F) :
    ∃ a : F, z - τ * (a : ℂ) ∈ F := by
  obtain ⟨b,a,e⟩ := mem_span_pair.mp hz
  rw [← e]
  refine ⟨a,?_⟩
  simp [Algebra.smul_def, mul_comm τ]

theorem V_span {ι : Type} {x : ι → ℂ}
    (hs : logSpace ≤ span ℚ (insert τ (range x))) (F : FieldC) :
    V F ≤ span F (({1,τ} : Set ℂ) ∪ range x) := by
  simp only [Set.insert_union, Set.singleton_union]
  apply span_le.mpr
  rintro z (rfl|hz)
  · exact subset_span (mem_insert _ _)
  · apply span_mono (subset_insert 1 (insert τ (range x)))
    exact span_le_restrictScalars ℚ F _ (hs hz)

theorem product_translate (h : LogIndependent K) (hF : F ≤ K)
    (hu : u ∈ V F) (hv : v ∈ V F) (hp : u * v ∈ V F)
    (f : Module.Dual F ℂ) (hf : f ∈ (plane F).dualAnnihilator) (t : ℂ) :
    (u + t * (f u : ℂ)) * (v + t * (f v : ℂ)) =
      u * v + t * (f (u * v) : ℂ) := by
  obtain ⟨ht,ι,x,hi,hs⟩ := h
  have hc : ({1,τ} : Set ℂ) ⊆ K := by
    rintro z (rfl|rfl)
    · exact K.one_mem
    · exact ht
  have r (z : ℂ) (hz : z ∈ V F) :
      Reads K x (translate x f t) z (z + t * (f z : ℂ)) :=
    reads_span (fun c : F => hF c.property) hc
      (fun z hz => (mem_dualAnnihilator _).mp hf z (subset_span hz)) t (V_span hs F hz)
  exact ((r u hu).mul (r v hv)).equal (r _ hp) hi rfl

theorem product_outside (h : LogIndependent K) (hF : F ≤ K)
    (hu : u ∈ V F) (hv : v ∈ V F) (hp : u * v ∈ V F) (hn : u ∉ plane F) : v ∈ F := by
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff] at hn
  push Not at hn
  obtain ⟨f,hf,hu'⟩ := hn
  have h1 := product_translate h hF hu hv hp f hf 1
  have h2 := product_translate h hF hu hv hp f hf (-1)
  have he : (f u : ℂ) * (f v : ℂ) = 0 := by linear_combination (h1 + h2) / 2
  have hne : (f u : ℂ) ≠ 0 := fun h => hu' (Subtype.ext h)
  have hv' := (mul_eq_zero.mp he).resolve_left hne
  have eq : v = (f (u*v) : ℂ) / f u := by
    rw [eq_div_iff hne]
    linear_combination (h1 - h2) / 2 - u * hv'
  rw [eq]
  exact F.div_mem (f _).property (f _).property

theorem product_plane (h : LogIndependent K) (hF : F ≤ K) (hd : deg F ≠ 2)
    (hu : u ∈ V F) (hv : v ∈ V F) (hp : u * v ∈ V F) (hu' : u ∈ plane F)
    (hv' : v ∈ plane F) : u ∈ F ∨ v ∈ F := by
  by_cases hn : u * v ∈ plane F
  · obtain ⟨a,ha⟩ := plane_form hu'
    obtain ⟨b,hb⟩ := plane_form hv'
    obtain ⟨c,hc⟩ := plane_form hn
    by_cases ht : τ ∈ F
    · exact Or.inl (by simpa using F.add_mem ha (F.mul_mem ht a.property))
    by_cases h0 : (a : ℂ) = 0
    · exact Or.inl (by simpa [h0] using ha)
    by_cases h1 : (b : ℂ) = 0
    · exact Or.inr (by simpa [h1] using hb)
    exfalso
    apply hd
    apply (deg_two ht).mpr
    apply quadratic_of_relation (F.mul_mem a.property b.property)
      (F.sub_mem (F.add_mem (F.mul_mem ha b.property) (F.mul_mem hb a.property)) c.property)
      (F.sub_mem (F.mul_mem ha hb) hc) (mul_ne_zero h0 h1)
    ring
  · exfalso
    rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff] at hn
    push Not at hn
    obtain ⟨f,hf,hne⟩ := hn
    have e := product_translate h hF hu hv hp f hf 1
    rw [(mem_dualAnnihilator _).mp hf _ hu', (mem_dualAnnihilator _).mp hf _ hv'] at e
    apply hne
    apply Subtype.ext
    simpa using e.symm

def ProductTest (F : FieldC) : Prop :=
  ∀ u v : ℂ, u ∈ V F → v ∈ V F → u * v ∈ V F → u ∈ F ∨ v ∈ F

def RectangleTest (F : FieldC) : Prop :=
  ∀ x y : Pair, LinearIndependent F x → LinearIndependent F y →
    ∃ i j, x i * y j ∉ V F

theorem product_test (h : LogIndependent K) (hF : F ≤ K) (hd : deg F ≠ 2) : ProductTest F := by
  intro u v hu hv hp
  by_cases hu' : u ∈ plane F
  · by_cases hv' : v ∈ plane F
    · exact product_plane h hF hd hu hv hp hu' hv'
    · exact Or.inl (product_outside h hF hv hu (by rwa [mul_comm]) hv')
  · exact Or.inr (product_outside h hF hu hv hp hu')

theorem rectangle_test (h : LogIndependent K) (hF : F ≤ K) (hd : deg F ≠ 2) :
    RectangleTest F := by
  intro x y hx hy
  by_contra! hall
  obtain ⟨ht,ι,w,hi,hs⟩ := h
  have hc : ({1,τ} : Set ℂ) ⊆ K := by
    rintro z (rfl|rfl)
    · exact K.one_mem
    · exact ht
  have ha := affine_rectangle hx hy hi (fun c : F => hF c.property) hc
    (Matrix.of fun i j => x i * y j) (by simp) (fun i j => V_span hs F (hall i j))
  choose a he using fun i j => plane_form (ha i j)
  apply no_constant_rectangle hx (hy.ne_zero 0)
  by_cases ht' : τ ∈ F
  · intro i j
    simpa using F.add_mem (he i j) (F.mul_mem ht' (a i j).property)
  · have h0 := degree_obstruction ht' hx hy (fun c : F => c.property) (Matrix.of a) he
    have hz := h0.resolve_right (fun h => hd h.1)
    intro i j
    have he' : a i j = 0 := congrArg (fun A : Mat F => A i j) hz
    simpa [he'] using he i j

theorem tau_sq_V (hq : HasQuadratic F) : τ ^ 2 ∈ V F := by
  obtain ⟨b,c,e⟩ := hq
  rw [show τ ^ 2 = -((b : ℂ) * τ + (c : ℂ)) by linear_combination e]
  exact (V F).neg_mem ((V F).add_mem (mul_V b.property (tau_V F)) (mem_V c.property))

theorem tau_outside_of_two (hd : deg F = 2) : τ ∉ F := by
  intro h
  have he : (1 : Cardinal) = 2 := (deg_one.mpr h).symm.trans hd
  exact (by exact_mod_cast (by decide : (1 : ℕ) ≠ 2) : (1 : Cardinal) ≠ 2) he

theorem product_iff (h : LogIndependent K) (hF : F ≤ K) :
    ProductTest F ↔ deg F ≠ 2 := by
  refine ⟨fun hp hd => ?_, product_test h hF⟩
  have hn := tau_outside_of_two hd
  have hm := tau_sq_V ((deg_two hn).mp hd)
  rw [sq] at hm
  exact hn (or_self_iff.mp (hp _ _ (tau_V _) (tau_V _) hm))

theorem rectangle_iff (h : LogIndependent K) (hF : F ≤ K) :
    RectangleTest F ↔ deg F ≠ 2 := by
  refine ⟨fun hr hd => ?_, rectangle_test h hF⟩
  have hn := tau_outside_of_two hd
  obtain ⟨i,j,hij⟩ := hr _ _ (li_one hn) (li_one hn)
  apply hij
  fin_cases i <;> fin_cases j <;> simp [one_V, tau_V, ← sq, tau_sq_V ((deg_two hn).mp hd)]

end SharpShifts
