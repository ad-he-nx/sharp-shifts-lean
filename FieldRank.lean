module

public import Rigidity

/-! # The rank of a family of normalized logarithms

Allow different powers of the Tate parameter on the same logarithm.
One such repetition recovers the parameter up to algebraic extension.
Without a repetition, the entire family is obtained by restricting a
single coordinate system. As in `ratios`, index i represents z (i+1). -/

@[expose] public noncomputable section
namespace SharpShifts.Extension
open IntermediateField OAI.NumberTheory.Transcendence Set
open scoped Classical

variable {B : FieldC} {z : ℕ → ℂ} {ι : Type} {f a : ι → ℕ}

/-- The coordinate chosen at position j is z(f(j)+1) divided by τ to
the power a(j). Exponent zero retains the original logarithm. -/
def mixedRatios (z : ℕ → ℂ) (f a : ι → ℕ) (j : ι) : ℂ :=
  z (f j + 1) / τ ^ a j

private theorem mixed_as_ratios (z : ℕ → ℂ) (h : Function.FactorsThrough a f) :
    ∃ e : ℕ → ℕ, mixedRatios z f a = ratios z e ∘ f := by
  obtain ⟨g,hg⟩ := (Function.factorsThrough_iff _).mp h
  refine ⟨fun i => g (i-1),?_⟩
  ext j : 1
  simp [mixedRatios,ratios,hg]

private theorem mixed_tau_of_lt (hi : AlgebraicIndependent B z) {i j : ι}
    (hij : f i = f j) (hlt : a i < a j) :
    IsAlgebraic (B.adjoinSet (range (mixedRatios z f a))) τ := by
  let L := B.adjoinSet (range (mixedRatios z f a))
  have hm (k : ι) : mixedRatios z f a k ∈ L := subset_adjoinSet _ _ (mem_range_self k)
  have he : τ ^ (a j - a i) = mixedRatios z f a i / mixedRatios z f a j := by
    have hn := hi.linearIndependent.ne_zero (f j + 1)
    rw [mixedRatios,mixedRatios,hij,pow_sub₀ _ tau_ne hlt.le]
    field_simp [tau_ne]
  apply IsAlgebraic.of_pow (Nat.sub_pos_of_lt hlt)
  rw [he]
  exact mem_acl.mp (le_acl L (L.div_mem (hm i) (hm j)))

/-- The parameter stays transcendental exactly when equal logarithm
indices always receive equal exponents. -/
theorem mixed_tau_iff (hz : z 0 = τ) (hi : AlgebraicIndependent B z) :
    Transcendental (B.adjoinSet (range (mixedRatios z f a))) τ ↔
      Function.FactorsThrough a f := by
  constructor
  · intro ht i j h
    exact le_antisymm (le_of_not_gt fun h' => ht (mixed_tau_of_lt hi h.symm h'))
      (le_of_not_gt fun h' => ht (mixed_tau_of_lt hi h h'))
  · intro h
    obtain ⟨e,he⟩ := mixed_as_ratios z h
    rw [he]
    intro ht
    apply parameter_trans hz hi e
    exact ht.mono_base ((adjoinSet_mono le_rfl (range_comp_subset_range ..)).trans (le_acl _))

private theorem mixed_rank_repeated (hz : z 0 = τ) (hi : AlgebraicIndependent B z)
    (h : ¬ Function.FactorsThrough a f) :
    B.relDegree (B.adjoinSet (range (mixedRatios z f a))) = Cardinal.mk (range f) + 1 := by
  let L := B.adjoinSet (range (mixedRatios z f a))
  have ht : τ ∈ L.acl := mem_acl.mpr (by
    by_contra ht
    exact h ((mixed_tau_iff hz hi).mp ht))
  let p : Option (range f) → ℕ := fun i => i.elim 0 (fun j => j.val+1)
  have hp : Function.Injective p := by
    rintro (_|i) (_|j) <;> simp [p]
    exact Subtype.ext
  rw [← Cardinal.mk_option]
  apply relDegree_of_basis (hi.comp p hp)
  · rw [sup_eq_right.mpr (le_adjoinSet _ _)]
    rintro (_|⟨_,⟨i,rfl⟩⟩)
    · exact (show z 0 ∈ L.acl from hz.symm ▸ ht)
    · have hq : mixedRatios z f a i ∈ L.acl := le_acl _ (subset_adjoinSet _ _ (mem_range_self _))
      have hpow : τ ^ a i ∈ L.acl := pow_mem ht _
      have hx := L.acl.mul_mem hq hpow
      rw [mixedRatios,div_mul_cancel₀ _ (pow_ne_zero _ tau_ne)] at hx
      exact hx
  · let K := B.adjoinSet (range (z ∘ p))
    have ht' : τ ∈ K := hz ▸ subset_adjoinSet _ _ (mem_range_self (f := z ∘ p) none)
    apply le_trans _ (le_acl K)
    refine adjoinSet_le_iff.mpr ⟨le_adjoinSet ..,?_⟩
    rintro _ ⟨i,rfl⟩
    have hz' : z (f i + 1) ∈ K := subset_adjoinSet _ _
      (mem_range_self (f := z ∘ p) (some ⟨f i,mem_range_self i⟩))
    exact K.div_mem hz' (K.pow_mem ht' (a i))

/-- The rank is the number of logarithms represented, with one extra
parameter if any logarithm occurs with two distinct exponents.
The identity is valid for arbitrary index sets, including the empty set. -/
theorem mixed_ratio_rank (hz : z 0 = τ) (hi : AlgebraicIndependent B z) (f a : ι → ℕ) :
    Algebra.trdeg B (adjoin B (range (mixedRatios z f a))) =
      Cardinal.mk (range f) + (if Function.FactorsThrough a f then 0 else 1) := by
  by_cases h : Function.FactorsThrough a f
  · rw [ite_eq_left h,add_zero]
    obtain ⟨e,he⟩ := mixed_as_ratios z h
    have ha := (ai_option_iff'.mp (coordinates_independent hz hi e)).1
    have hr : range (mixedRatios z f a) =
        range (ratios z e ∘ ((↑) : range f → ℕ)) := by
      rw [he,range_comp,range_comp,Subtype.range_coe]
    rw [hr]
    exact trdeg_adjoin_of_ai (ha.comp _ Subtype.val_injective)
  · rw [ite_eq_right h,← relDegree_adjoinSet]
    exact mixed_rank_repeated hz hi h

/-- A finite family is algebraically independent if and only if the
number of positions equals the number of distinct logarithms, plus the
possible one extra parameter. -/
theorem mixed_ratio_independent_iff [Finite ι] (hz : z 0 = τ) (hi : AlgebraicIndependent B z)
    (f a : ι → ℕ) :
    AlgebraicIndependent B (mixedRatios z f a) ↔
      Cardinal.mk ι = Cardinal.mk (range f) + (if Function.FactorsThrough a f then 0 else 1) := by
  rw [← mixed_ratio_rank hz hi f a]
  exact ⟨fun h => (trdeg_adjoin_of_ai h).symm,fun h => ai_of_le_trdeg h.le⟩

/-- Over the enlarged base B(τ)ᵃˡᵍ only the logarithm indices contribute,
regardless of how many exponents are used on any one index. -/
theorem mixed_ratio_rank_over_plus (hz : z 0 = τ) (hi : AlgebraicIndependent B z) (f a : ι → ℕ) :
    Algebra.trdeg (plus B) (adjoin (plus B) (range (mixedRatios z f a))) =
      Cardinal.mk (range f) := by
  let y : ℕ → ℂ := fun i => z (i+1)
  have hy : AlgebraicIndependent (plus B) y := by
    have hu := (ai_head.mp (coordinates_independent hz hi (fun _ => 0))).2
    have hey : ratios z (fun _ => 0) = y := by funext i; simp [ratios,y]
    rw [hey] at hu
    exact ai_acl_iff.mpr hu
  let r : range f → ℂ := fun i => y i.val
  have hr : AlgebraicIndependent (plus B) r := hy.comp _ Subtype.val_injective
  let A := (plus B).adjoinSet (range (mixedRatios z f a))
  let C := (plus B).adjoinSet (range r)
  have ht : τ ∈ plus B := le_acl _ (tau_adjoin _)
  have he : A = C := by
    apply le_antisymm
    · refine adjoinSet_le_iff.mpr ⟨le_adjoinSet ..,?_⟩
      rintro _ ⟨i,rfl⟩
      have hyi : z (f i+1) ∈ C := subset_adjoinSet _ _
        (mem_range_self (f := r) ⟨f i,mem_range_self i⟩)
      exact C.div_mem hyi (pow_mem (show τ ∈ C from le_adjoinSet _ _ ht) (a i))
    · refine adjoinSet_le_iff.mpr ⟨le_adjoinSet ..,?_⟩
      rintro _ ⟨⟨_,⟨i,rfl⟩⟩,rfl⟩
      have hq : mixedRatios z f a i ∈ A := subset_adjoinSet _ _ (mem_range_self i)
      have hp : τ ^ a i ∈ A := pow_mem (show τ ∈ A from le_adjoinSet _ _ ht) _
      have hx := A.mul_mem hq hp
      rw [mixedRatios,div_mul_cancel₀ _ (pow_ne_zero _ tau_ne)] at hx
      exact hx
  rw [← relDegree_adjoinSet]
  change (plus B).relDegree A = _
  rw [he]
  exact relDegree_adjoinSet_of_ai hr

/-- Every family in Fₑ has the same algebraic independence over B and
over the algebraic closure of B(τ). This applies to arbitrary elements
of the field, including algebraic functions of the ratios. -/
theorem parameter_independent_iff (hz : z 0 = τ) (hi : AlgebraicIndependent B z)
    {e : ℕ → ℕ} {y : ι → ℂ} (hy : range y ⊆ paramField B z e) :
    AlgebraicIndependent (plus B) y ↔ AlgebraicIndependent B y := by
  constructor
  · exact fun h => h.mono_base ((le_adjoinSet ..).trans (le_acl _))
  · intro h
    have hl : B.adjoinSet (range y) ≤ paramField B z e :=
      adjoinSet_le_iff.mpr ⟨param_contains ..,hy⟩
    have ht : Transcendental (B.adjoinSet (range y)) τ :=
      fun ha => parameter_trans hz hi e (ha.mono_base hl)
    exact ai_acl_iff.mpr (ai_head.mp (ai_option_iff'.mpr ⟨h,ht⟩)).2

/-- Adjoining the Tate parameter and taking the relative algebraic closure
of the base leaves the transcendence degree of every subset of Fₑ unchanged. -/
theorem parameter_subset_rank (hz : z 0 = τ) (hi : AlgebraicIndependent B z)
    {e : ℕ → ℕ} {s : Set ℂ} (hs : s ⊆ paramField B z e) :
    Algebra.trdeg (plus B) (adjoin (plus B) s) = Algebra.trdeg B (adjoin B s) := by
  have hl : B.adjoinSet s ≤ paramField B z e := adjoinSet_le_iff.mpr ⟨param_contains ..,hs⟩
  have hb : B ≤ plus B := (le_adjoinSet ..).trans (le_acl _)
  obtain ⟨I,y,hy,hm,ha,hr⟩ := exists_rel_basis B (B.adjoinSet s)
  have he : range y ⊆ paramField B z e := by
    rintro _ ⟨i,rfl⟩
    exact hl (hm i)
  rw [← relDegree_adjoinSet,← relDegree_adjoinSet B s,hr]
  apply relDegree_of_basis ((parameter_independent_iff hz hi he).mpr hy)
  · intro i
    rw [sup_eq_right.mpr (le_adjoinSet _ _)]
    exact le_acl _ (adjoinSet_mono hb Subset.rfl (hm i))
  · refine adjoinSet_le_iff.mpr ⟨(le_adjoinSet ..).trans (le_acl _),?_⟩
    intro x hx
    exact acl_mono (adjoinSet_mono hb Subset.rfl) (ha (subset_adjoinSet B s hx))

/-- The subfield generated up to algebraic closure by the logarithmic
ratios has countably infinite transcendence degree over the base. -/
theorem parameter_field_rank (hz : z 0 = τ) (hi : AlgebraicIndependent B z) (e : ℕ → ℕ) :
    Algebra.trdeg B (adjoin B (paramField B z e : Set ℂ)) = Cardinal.aleph0 := by
  have h := (ai_option_iff'.mp (coordinates_independent hz hi e)).1
  rw [← relDegree_adjoinSet,adjoinSet_coe,sup_eq_right.mpr (param_contains ..),
    paramField,relDegree_acl,relDegree_adjoinSet_of_ai h,Cardinal.mk_nat]

end SharpShifts.Extension
