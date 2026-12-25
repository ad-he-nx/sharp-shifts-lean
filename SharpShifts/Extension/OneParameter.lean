module

public import SharpShifts.Extension.Fields

/-! The change of coordinates and the two different maximality arguments of §13. -/
@[expose] public noncomputable section
namespace SharpShifts.Extension
open IntermediateField OAI.NumberTheory.Transcendence Set
variable {B F K Ω : FieldC} {z : ℕ → ℂ} {e : ℕ → ℕ}

/-- The tail coordinates. The omitted zeroth coordinate is 1. -/
def ratios (z : ℕ → ℂ) (e : ℕ → ℕ) (n : ℕ) : ℂ := z (n+1) / τ ^ e (n+1)
def paramField (B : FieldC) (z : ℕ → ℂ) (e : ℕ → ℕ) : FieldC :=
  (B.adjoinSet (range (ratios z e))).acl

theorem tau_ne : τ ≠ 0 := tatePeriod_ne_zero

theorem recover (z : ℕ → ℂ) (e : ℕ → ℕ) (n : ℕ) :
    ratios z e n * τ ^ e (n+1) = z (n+1) :=
  div_mul_cancel₀ _ (pow_ne_zero _ tau_ne)

theorem coordinates_independent (hz : z 0 = τ) (hi : AlgebraicIndependent B z) (e : ℕ → ℕ) :
    AlgebraicIndependent B (fun i : Option ℕ => i.elim τ (ratios z e)) := by
  let f : Option ℕ → ℕ := fun i => i.elim 0 Nat.succ
  have hf : Function.Injective f := by
    rintro (_|a) (_|b) <;> simp [f]
  have h : AlgebraicIndependent B
      (fun i : Option ℕ => i.elim τ (fun n => z (n+1))) := by
    have he : z ∘ f = (fun i : Option ℕ => i.elim τ (fun n => z (n+1))) := by
      funext i
      cases i
      · exact hz
      · rfl
    rw [← he]
    exact hi.comp f hf
  obtain ⟨ht,hl⟩ := ai_head.mp h
  refine ai_head.mpr ⟨ht, hl.replace_singletons ?_⟩
  intro i
  let L := adjoin (B.adjoinSet {τ}) {ratios z e i}
  have hm : τ ∈ L := L.algebraMap_mem ⟨_,tau_adjoin _⟩
  have hx : z (i+1) ∈ L := by
    rw [← recover z e i]
    exact L.mul_mem (mem_adjoin_simple_self _ _) (L.pow_mem hm (e (i+1)))
  exact mem_acl.mp (le_acl _ hx)

theorem parameter_trans (hz : z 0 = τ) (hi : AlgebraicIndependent B z) (e : ℕ → ℕ) :
    Transcendental (paramField B z e) τ :=
  transcendental_acl.mpr (ai_option_iff'.mp (coordinates_independent hz hi e)).2

theorem decomposition (B : FieldC) (hz : z 0 = τ) (e : ℕ → ℕ) :
    (B.adjoinSet (range z)).acl = plus (paramField B z e) := by
  unfold plus paramField
  rw [closure_adjoin]
  apply le_antisymm <;> apply acl_mono
  · let L := (B.adjoinSet (range (ratios z e))).adjoinSet {τ}
    refine adjoinSet_le_iff.mpr ⟨(le_adjoinSet ..).trans (le_adjoinSet ..),?_⟩
    rintro _ ⟨(_|i),rfl⟩
    · rw [hz]; exact tau_adjoin _
    · rw [← recover z e i]
      exact L.mul_mem (le_adjoinSet _ _ (subset_adjoinSet _ _ (mem_range_self _)))
        (L.pow_mem (tau_adjoin _) (e (i+1)))
  · let L := B.adjoinSet (range z)
    have ht : τ ∈ L := hz ▸ subset_adjoinSet B _ (mem_range_self 0)
    refine adjoinSet_le_iff.mpr ⟨adjoinSet_le_iff.mpr ⟨le_adjoinSet ..,?_⟩,
      singleton_subset_iff.mpr ht⟩
    rintro _ ⟨i,rfl⟩
    exact L.div_mem (subset_adjoinSet _ _ (mem_range_self _)) (L.pow_mem ht (e (i+1)))

/-- Any strict enlargement in a one-variable algebraic closure makes τ algebraic. -/
theorem parameter_algebraic (hc : F.acl = F) (hk : F < K) (hle : K ≤ plus F) :
    IsAlgebraic K τ := by
  by_contra ht
  have hi : AlgebraicIndependent K (fun _ : Unit => τ) :=
    (algebraicIndependent_singleton_iff ()).mpr ht
  have hf := maximal_independence hc hk.le (v := fun _ : Unit => τ)
    (by rw [range_const]; exact hle) hi
  exact hk.ne hf.symm

theorem maximal_closed (hc : F.acl = F) (ht : Transcendental F τ) :
    F < plus F ∧ ∀ K : FieldC, F < K → K ≤ plus F → K.acl = K → K = plus F := by
  have hm : τ ∈ plus F := le_acl _ (tau_adjoin _)
  refine ⟨lt_iff_le_not_ge.mpr ⟨(le_adjoinSet ..).trans (le_acl _),fun h =>
    ht (mem_acl.mp (le_acl _ (h hm)))⟩,?_⟩
  intro K hk hle hclosed
  apply le_antisymm hle
  have hτ : τ ∈ K.acl := mem_acl.mpr (parameter_algebraic hc hk hle)
  exact (acl_le_acl.mpr (adjoinSet_le_iff.mpr
    ⟨hk.le.trans (le_acl _),singleton_subset_iff.mpr hτ⟩)).trans_eq hclosed

theorem lose_linear_independence (hc : F.acl = F) (hk : F < K) (hle : K ≤ plus F)
    (hz : range z ⊆ F.adjoinSet {τ}) : ¬ LinearIndependent K z := by
  intro hi
  let L := adjoin K {τ}
  let : FiniteDimensional K L := adjoin.finiteDimensional (parameter_algebraic hc hk hle).isIntegral
  have hm (i : ℕ) : z i ∈ L := adjoinSet_mono hk.le (Subset.refl {τ}) (hz (mem_range_self i))
  have hl : LinearIndependent K (fun i => (⟨z i,hm i⟩ : L)) :=
    LinearIndependent.of_comp L.val.toLinearMap hi
  have := hl.finite
  exact _root_.not_finite ℕ

end SharpShifts.Extension
