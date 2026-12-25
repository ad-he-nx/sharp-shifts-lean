module

public import SharpShifts.Classification
public import OAI.NumberTheory.Transcendence.Exponential.Headline

/-!
Field-theoretic interface for §§1–2 and 6. The numerical period sets are
parameters. All algebraic closures are taken inside ℂ.
-/
@[expose] public section
noncomputable section
namespace SharpShifts
open IntermediateField OAI.NumberTheory.Transcendence Set

variable {K F : FieldC} {ι : Type} {v : ι → ℂ}

/-- First adjoin the distinguished coordinate, then the family. -/
theorem ai_head {a : ℂ} :
    AlgebraicIndependent K (fun i : Option ι => i.elim a v) ↔
      Transcendental K a ∧ AlgebraicIndependent (K.adjoinSet {a}) v := by
  let e : Option ι ≃ PUnit.{1} ⊕ ι := (Equiv.optionEquivSumPUnit ι).trans (Equiv.sumComm ..)
  have he : Sum.elim (fun _ : PUnit.{1} => a) v ∘ e = fun i => i.elim a v := by
    funext i
    cases i <;> rfl
  rw [algebraicIndependent_equiv' e he, ai_sum_iff', algebraicIndependent_singleton_iff PUnit.unit,
    range_const]

theorem tau_adjoin (K : FieldC) : τ ∈ K.adjoinSet {τ} :=
  subset_adjoinSet _ _ (mem_singleton _)

theorem transcendental_acl {a : ℂ} : Transcendental K.acl a ↔ Transcendental K a := by
  rw [← algebraicIndependent_iff_transcendental, ai_acl_iff, algebraicIndependent_iff_transcendental]

/-- Choosing representatives of a basis of the logarithms modulo ℚτ is
equivalent to adjoining τ and having a basis of the entire log space. -/
structure LogBasis where
  ι : Type
  val : ι → ℂ
  li : LinearIndependent ℚ (fun i : Option ι => i.elim τ val)
  spans : Submodule.span ℚ (insert τ (range val)) = logSpace

theorem LogBasis.exists_basis : Nonempty LogBasis := by
  obtain ⟨ι,_,x,he,hi,hs⟩ := exists_logBasis
  refine ⟨⟨ι,x ∘ some,?_,?_⟩⟩
  · have h : (fun i : Option ι => i.elim τ (x ∘ some)) = x := by
      funext i
      cases i
      · exact he.symm
      · rfl
    rwa [h]
  · have h : insert τ (range (x ∘ some)) = range x := by
      ext z
      constructor
      · rintro (rfl | ⟨i,rfl⟩)
        · exact ⟨none,he⟩
        · exact ⟨some i,rfl⟩
      · rintro ⟨(_|i),rfl⟩
        · exact Or.inl he
        · exact Or.inr ⟨i,rfl⟩
    rwa [h]

theorem LogBasis.mem (l : LogBasis) (i : l.ι) : l.val i ∈ logSpace := by
  rw [← l.spans]
  exact Submodule.subset_span (Or.inr (mem_range_self _))

theorem LogBasis.over (l : LogBasis) (ht : τ ∈ K) (hi : AlgebraicIndependent K l.val) :
    LogIndependent K :=
  ⟨ht,l.ι,l.val,hi,l.spans.ge⟩

/-- This is exactly the OpenAI input for the algebraic-shift specialization. -/
theorem LogBasis.from_logAI (l : LogBasis) (h : Exponential.LogAI.{0}) :
    Transcendental qbar τ ∧ AlgebraicIndependent (qbar.adjoinSet {τ}) l.val := by
  apply ai_head.mp
  apply h _ _ _ l.li
  rintro (_|i)
  · exact two_pi_I_mem_logSpace
  · exact l.mem i

/-- In relative algebraic closures it suffices to check a rational spanning set. -/
theorem adjoin_span_le {s t : Set ℂ} (h : s ⊆ Submodule.span ℚ t) (K : FieldC) :
    K.adjoinSet s ≤ K.adjoinSet t := by
  have he : Submodule.span ℚ t ≤ (K.adjoinSet t).toSubmodule :=
    Submodule.span_le.mpr (subset_adjoinSet ..)
  exact adjoinSet_le_iff.mpr ⟨le_adjoinSet .., fun _ hz => he (h hz)⟩

/-- Pure cohomology periods indexed by degree, curve periods, and single-valued
values indexed by weight minus two. This record supplies numbers only. -/
structure PeriodData where
  pure : ℕ → Set ℂ
  curves : Set ℂ
  single : ℕ → Set ℂ

namespace PeriodData
variable (d : PeriodData)

def P : FieldC := qbar.adjoinSet (insert τ (d.curves ∪ ⋃ j, d.pure j))

def squares : Set ℂ := {x | ∃ j, ∃ p ∈ d.pure j, x = p^2 / τ^j}

def N₂ : FieldC := qbar.adjoinSet d.squares

/-- Adjoining both signs is equivalent to adjoining one of the square roots. -/
def N : FieldC := qbar.adjoinSet {x | x^2 ∈ d.squares}

def D : Set ℂ := ⋃ j, d.single j

def large : FieldC := (d.P.adjoinSet d.D).acl

def normalized : FieldC := (d.N.adjoinSet d.D).acl

theorem tau_P : τ ∈ d.P := subset_adjoinSet _ _ (mem_insert _ _)

theorem N₂_le_P : d.N₂ ≤ d.P := by
  apply adjoinSet_le_iff.mpr
  refine ⟨le_adjoinSet .., ?_⟩
  rintro _ ⟨j,p,hp,rfl⟩
  have hp' : p ∈ d.P := subset_adjoinSet _ _ (Or.inr (Or.inr (mem_iUnion.mpr ⟨j,hp⟩)))
  exact d.P.div_mem (d.P.pow_mem hp' 2) (d.P.pow_mem d.tau_P j)

theorem N_le_acl : d.N ≤ d.N₂.acl := by
  refine adjoinSet_le_iff.mpr ⟨(le_adjoinSet ..).trans (le_acl _), ?_⟩
  intro x hx
  have h : x ^ 2 ∈ d.N₂ := subset_adjoinSet _ _ hx
  exact mem_acl.mpr (IsAlgebraic.of_pow (n := 2) (by decide)
    (mem_acl.mp (le_acl _ h)))

theorem N_tau_le : d.N.adjoinSet {τ} ≤ d.P.acl :=
  adjoinSet_le_iff.mpr ⟨d.N_le_acl.trans (acl_mono d.N₂_le_P),
    singleton_subset_iff.mpr (le_acl _ d.tau_P)⟩

theorem normalized_le : d.normalized ≤ d.large := by
  apply acl_le_acl.mpr
  exact adjoinSet_le_iff.mpr ⟨((adjoinSet_le_iff.mp d.N_tau_le).1).trans
    (acl_mono (le_adjoinSet ..)), fun _ h => le_acl _ (subset_adjoinSet _ _ h)⟩

/-- Indices from different weights remain distinct even if the numerical
values happen to agree. -/
structure Bases where
  B : ℕ → Set ℂ
  subset : ∀ n, B n ⊆ d.single n
  li : ∀ n, LinearIndependent ℚ (fun x : B n => (x : ℂ))
  spans : ∀ n, d.single n ⊆ Submodule.span ℚ (B n)

variable {d} (l : LogBasis) (b : d.Bases)

def Bases.values : (Σ n, b.B n) → ℂ := fun i => i.2.val

theorem Bases.cover : d.D ⊆ Submodule.span ℚ (range b.values) := by
  intro z hz
  obtain ⟨n,h⟩ := mem_iUnion.mp hz
  exact Submodule.span_mono (s := b.B n) (t := range b.values) (fun x hx => ⟨⟨n,x,hx⟩,rfl⟩) (b.spans n h)

/-- The pair of indexed assertions of Theorem 2, with a fixed order of summands. -/
structure PeriodTheorem : Prop where
  ordinary : AlgebraicIndependent d.P (Sum.elim b.values l.val)
  normalized : AlgebraicIndependent d.N
    (fun i : Option ((Σ n, b.B n) ⊕ l.ι) => i.elim τ (Sum.elim b.values l.val))

theorem period_of_ordinary (ha : AlgebraicIndependent d.P (Sum.elim b.values l.val))
    (ht : Transcendental d.N₂ τ) : PeriodTheorem l b := by
  refine ⟨ha, ai_head.mpr ⟨fun h => transcendental_acl.mpr ht (h.mono_base d.N_le_acl),
    (ai_acl_iff.mpr ha).mono_base d.N_tau_le⟩⟩

theorem log_independent (ha : AlgebraicIndependent d.P (Sum.elim b.values l.val)) :
    LogIndependent d.large :=
  l.over (le_acl _ (le_adjoinSet _ _ d.tau_P)) (ai_acl_iff.mpr
    ((ai_sum_iff'.mp ha).2.mono_base (adjoin_span_le b.cover _)))

theorem normalized_trans (h : PeriodTheorem l b) : Transcendental d.normalized τ := by
  have ht := (ai_option_iff'.mp h.normalized).2
  have hs : d.D ⊆ Submodule.span ℚ (range (Sum.elim b.values l.val)) :=
    fun _ hz => Submodule.span_mono (show range b.values ⊆ range (Sum.elim b.values l.val) by
      rintro _ ⟨i,rfl⟩; exact ⟨Sum.inl i,rfl⟩) (b.cover hz)
  exact transcendental_acl.mpr (fun he => ht (he.mono_base (adjoin_span_le hs _)))

theorem theorem_one (h : PeriodTheorem l b) (hF : F ≤ d.large) (hne : ⊥ < F) :
    differences F = classification F :=
  classify (log_independent l b h.ordinary) hF hne

theorem normalized_exact (h : PeriodTheorem l b) {M : Mat ℂ} (hm : M ∈ differences d.normalized) :
    M = 0 := by
  obtain ⟨h1,h2⟩ := deg_neither (normalized_trans l b h)
  exact exact_shifts (log_independent l b h.ordinary) d.normalized_le h1 h2 hm

end PeriodData
end SharpShifts
