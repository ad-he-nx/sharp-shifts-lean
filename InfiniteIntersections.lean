module

public import FieldRank
public import FiniteIntersections

/-! # The rank of an arbitrary intersection

Choose a basis among the difference rows. If the basis is finite it
already gives the entire intersection. Otherwise its finite subsets
force arbitrarily large degrees, and the degree over the base supplies
the countable upper bound. -/

@[expose] public noncomputable section
namespace SharpShifts.Extension
open IntermediateField Set
open scoped Classical

variable {B : FieldC} {z : ℕ → ℂ} {e : ℕ → ℕ} {S A : Set (ℕ → ℕ)}

/-- Intersection with the fields of a set of assignments. -/
def familyIntersection (B : FieldC) (z : ℕ → ℂ) (e : ℕ → ℕ) (A : Set (ℕ → ℕ)) : FieldC :=
  paramField B z e ⊓ (⨅ f ∈ A, paramField B z f)

/-- Rational span of the differences from the reference assignment. -/
def differenceSpace (e : ℕ → ℕ) (A : Set (ℕ → ℕ)) : Submodule ℚ (ℕ → ℚ) :=
  Submodule.span ℚ ((fun f i => (exponentDifference e f i : ℚ)) '' A)

theorem familyIntersection_antitone (h : S ⊆ A) :
    familyIntersection B z e A ≤ familyIntersection B z e S :=
  le_inf inf_le_left (le_iInf₂ fun f hf => inf_le_right.trans (iInf₂_le f (h hf)))

private theorem familyIntersection_finite_rank (hz : z 0 = τ) (hi : AlgebraicIndependent B z)
    (e : ℕ → ℕ) (hS : S.Finite) :
    (familyIntersection B z e S).relDegree (paramField B z e) =
      Module.rank ℚ (differenceSpace e S) := by
  let l := hS.toFinset.toList
  have he : S = {f | f ∈ l} := by ext f; simp [l]
  rw [he]
  exact finite_intersection_rank hz hi e l

/-- A finite subset spanning all the difference rows suffices to
compute the intersection, even for an infinite family. -/
theorem familyIntersection_of_finite_span (hz : z 0 = τ) (hi : AlgebraicIndependent B z)
    (hS : S.Finite) (h : S ⊆ A) (hs : differenceSpace e S = differenceSpace e A) :
    familyIntersection B z e A = familyIntersection B z e S := by
  refine le_antisymm (familyIntersection_antitone h) (le_inf inf_le_left ?_)
  apply le_iInf₂
  intro f hf
  have hm : (fun i => (exponentDifference e f i : ℚ)) ∈ differenceSpace e S := by
    rw [hs]
    exact Submodule.subset_span (mem_image_of_mem _ hf)
  let l := hS.toFinset.toList
  have he : S = {g | g ∈ l} := by ext g; simp [l]
  rw [he] at hm ⊢
  exact (finite_intersection_contained_iff hz hi e l f).mpr hm

/-- The transcendence degree over an arbitrary intersection is the
dimension of the span of the difference rows, capped at countable
infinity. No finiteness assumption on the set of assignments is needed. -/
theorem arbitrary_intersection_rank (hz : z 0 = τ) (hi : AlgebraicIndependent B z)
    (e : ℕ → ℕ) (A : Set (ℕ → ℕ)) :
    let H := familyIntersection B z e A
    Algebra.trdeg H (adjoin H (paramField B z e : Set ℂ)) =
      min (Module.rank ℚ (differenceSpace e A)) Cardinal.aleph0 := by
  change (familyIntersection B z e A).relDegree (paramField B z e) = _
  let row : (ℕ → ℕ) → ℕ → ℚ := fun f i => (exponentDifference e f i : ℚ)
  let v : A → ℕ → ℚ := row ∘ Subtype.val
  obtain ⟨κ,p,_,hspan,hli⟩ := exists_linearIndependent' ℚ v
  let y : κ → ℕ → ℕ := fun i => (p i).val
  have hm : range y ⊆ A := by rintro _ ⟨i,rfl⟩; exact (p i).2
  have hs : differenceSpace e (range y) = differenceSpace e A := by
    have hr : range v = row '' A := by rw [show v = row ∘ Subtype.val from rfl,
      range_comp,Subtype.range_coe]
    change Submodule.span ℚ (row '' range y) = Submodule.span ℚ (row '' A)
    rw [← range_comp,← hr]
    exact hspan
  have hrk : Module.rank ℚ (differenceSpace e A) = Cardinal.mk κ := by
    rw [← hs,differenceSpace,← range_comp]
    change Module.rank ℚ (Submodule.span ℚ (range (v ∘ p))) = _
    rw [rank_span hli,Cardinal.mk_congr (Equiv.ofInjective _ hli.injective).symm]
  rcases finite_or_infinite κ with hκ|hκ
  · have hfin : (range y).Finite := finite_range _
    rw [familyIntersection_of_finite_span hz hi hfin hm hs,
      familyIntersection_finite_rank hz hi e hfin,hs,min_eq_left]
    rw [hrk]
    exact (Cardinal.mk_lt_aleph0_iff.mpr hκ).le
  · rw [min_eq_right (by rw [hrk]; exact Cardinal.aleph0_le_mk κ)]
    refine le_antisymm ?_ ?_
    · have hb : B ≤ familyIntersection B z e A :=
        le_inf (param_contains ..) (le_iInf₂ fun _ _ => param_contains ..)
      exact (relDegree_anti (hb.trans (le_acl _))).trans_eq (parameter_field_rank hz hi e)
    · apply Cardinal.aleph0_le.mpr
      intro n
      let i : Fin n → κ := fun t => Infinite.natEmbedding κ t.val
      have hij : Function.Injective i := (Infinite.natEmbedding κ).injective.comp Fin.val_injective
      have hf : (range (y ∘ i)).Finite := finite_range _
      have hl := familyIntersection_antitone (B := B) (z := z) (e := e)
        ((range_comp_subset_range i y).trans hm)
      refine le_trans ?_ (relDegree_anti (hl.trans (le_acl _)))
      rw [familyIntersection_finite_rank hz hi e hf,differenceSpace,← range_comp]
      have hli' := hli.comp i hij
      change (n : Cardinal) ≤ Module.rank ℚ (Submodule.span ℚ (range ((v ∘ p) ∘ i)))
      rw [rank_span hli',Cardinal.mk_congr (Equiv.ofInjective _ hli'.injective).symm,
        Cardinal.mk_fintype,Fintype.card_fin]

end SharpShifts.Extension
