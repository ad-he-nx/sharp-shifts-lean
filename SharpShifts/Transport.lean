module

public import SharpShifts.Pencil
public import SharpShifts.Degree
public import OAI.NumberTheory.Transcendence.Shared.LogSpan

/-!
For independent variables, one may substitute arbitrary complex numbers.
Only the values of the same polynomial at the two points have to be tracked.
This also covers infinite families, since every polynomial has finite support.
-/
@[expose] public section
noncomputable section
namespace SharpShifts
open IntermediateField OAI.NumberTheory.Transcendence Submodule MvPolynomial

variable {ι : Type} {K : FieldC} {v w : ι → ℂ}

/-- A polynomial evaluated at the original and the translated coordinates. -/
def Reads (K : FieldC) (v w : ι → ℂ) (z z' : ℂ) : Prop :=
  ∃ p : MvPolynomial ι K, aeval v p = z ∧ aeval w p = z'

namespace Reads

variable {a a' b b' : ℂ}

theorem const (v w : ι → ℂ) (h : a ∈ K) : Reads K v w a a :=
  ⟨C (⟨a,h⟩ : K), aeval_C _ _, aeval_C _ _⟩

theorem var (K : FieldC) (v w : ι → ℂ) (i : ι) : Reads K v w (v i) (w i) :=
  ⟨X i, aeval_X _ _, aeval_X _ _⟩

theorem add (ha : Reads K v w a a') (hb : Reads K v w b b') :
    Reads K v w (a + b) (a' + b') := by
  obtain ⟨p,rfl,rfl⟩ := ha
  obtain ⟨q,rfl,rfl⟩ := hb
  exact ⟨p+q, map_add _ _ _, map_add _ _ _⟩

theorem mul (ha : Reads K v w a a') (hb : Reads K v w b b') :
    Reads K v w (a * b) (a' * b') := by
  obtain ⟨p,rfl,rfl⟩ := ha
  obtain ⟨q,rfl,rfl⟩ := hb
  exact ⟨p*q, map_mul _ _ _, map_mul _ _ _⟩

theorem equal (ha : Reads K v w a a') (hb : Reads K v w b b')
    (hi : AlgebraicIndependent K v) (he : a = b) : a' = b' := by
  obtain ⟨p,rfl,rfl⟩ := ha
  obtain ⟨q,rfl,rfl⟩ := hb
  exact congrArg (aeval w) (hi he)

theorem singular_of (hi : AlgebraicIndependent K v) {m n : Fin 2 → Fin 2 → ℂ}
    (h : ∀ i j, Reads K v w (m i j) (n i j)) (he : singular m) : singular n :=
  ((h 0 0).mul (h 1 1)).equal ((h 0 1).mul (h 1 0)) hi he

end Reads

variable {k : Type} [Field k] [Algebra k ℂ]

/-- Translate each independent variable by a multiple of a linear functional. -/
def translate (v : ι → ℂ) (f : Module.Dual k ℂ) (t : ℂ) (i : ι) : ℂ :=
  v i + t * algebraMap k ℂ (f (v i))

theorem reads_span (hk : ∀ c : k, algebraMap k ℂ c ∈ K)
    {s : Set ℂ} (hs : s ⊆ K) {f : Module.Dual k ℂ} (hf : ∀ z ∈ s, f z = 0)
    (t : ℂ) {z : ℂ} (hz : z ∈ span k (s ∪ Set.range v)) :
    Reads K v (translate v f t) z (z + t * algebraMap k ℂ (f z)) := by
  induction hz using Submodule.span_induction with
  | mem z h =>
    rcases h with h | ⟨i,rfl⟩
    · simpa only [hf z h, map_zero, mul_zero, add_zero] using
        (Reads.const v (translate v f t) (hs h))
    · exact Reads.var K v (translate v f t) i
  | zero =>
    simp only [map_zero, mul_zero, add_zero]
    exact Reads.const _ _ K.zero_mem
  | add x y _ _ hx hy =>
    rw [map_add, map_add, mul_add, add_add_add_comm]
    exact hx.add hy
  | smul a x _ hx =>
    rw [map_smul, smul_eq_mul, map_mul, Algebra.smul_def, ← mul_assoc t,
      mul_comm t, mul_assoc, ← mul_add]
    exact (Reads.const _ _ (hk a)).mul hx

/-- All entries are a sum of a fixed term from K and a movable affine form.
Every movable form must lie in the span of the fixed generators s. -/
theorem affine_rectangle {x y : Pair} (hx : LinearIndependent k x) (hy : LinearIndependent k y)
    (hi : AlgebraicIndependent K v) (hk : ∀ c : k, algebraMap k ℂ c ∈ K)
    {s : Set ℂ} (hs : s ⊆ K) (m : Mat ℂ)
    (hc : ∀ i j, x i * y j - m i j ∈ K)
    (hm : ∀ i j, m i j ∈ span k (s ∪ Set.range v)) :
    ∀ i j, m i j ∈ span k s := by
  intro i j
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro f hf
  let A : Mat k := Matrix.of fun i j => f (m i j)
  have he : A = 0 := by
    apply pencil_rigid hx hy
    intro t
    refine Reads.singular_of (w := translate v f t) (m := fun i j => x i * y j)
      hi (fun a b => ?_) (by unfold singular; ring)
    have h := (Reads.const v (translate v f t) (hc a b)).add
      (reads_span hk hs (fun z hz => (mem_dualAnnihilator _).mp hf z (subset_span hz)) t (hm a b))
    rw [sub_add_cancel, ← add_assoc, sub_add_cancel] at h
    exact h
  exact congrArg (fun B : Mat k => B i j) he

/-- The arithmetic input needed in §2. The basis can be infinite. -/
def LogIndependent (K : FieldC) : Prop :=
  τ ∈ K ∧ ∃ (ι : Type) (v : ι → ℂ), AlgebraicIndependent K v ∧
    logSpace ≤ span ℚ (insert τ (Set.range v))

theorem LogIndependent.shrink {L : FieldC} (h : LogIndependent K)
    (hL : L ≤ K) (ht : τ ∈ L) : LogIndependent L := by
  obtain ⟨_,ι,v,hi,hs⟩ := h
  exact ⟨ht,ι,v,hi.mono_base hL,hs⟩

theorem LogIndependent.rectangle (h : LogIndependent K)
    {x y : Pair} (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
    {m : Mat ℂ} (hc : ∀ i j, x i * y j - m i j ∈ K)
    (hm : ∀ i j, m i j ∈ logSpace) :
    ∀ i j, m i j ∈ span ℚ ({τ} : Set ℂ) := by
  obtain ⟨ht,ι,v,hi,hs⟩ := h
  refine affine_rectangle hx hy hi K.algebraMap_mem (Set.singleton_subset_iff.mpr ht) m hc ?_
  simpa only [Set.singleton_union] using fun i j => hs (hm i j)

end SharpShifts
