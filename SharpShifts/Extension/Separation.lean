module

public import SharpShifts.Extension.Enumeration
public import SharpShifts.Extension.Parametric
public import SharpShifts.OpenAI

/-! Theorem 13 and the sharp/strong separation. The application to the
relative algebraic closure of the logarithm field uses the proved OpenAI
logarithm theorem, with no geometric input. -/
@[expose] public noncomputable section
namespace SharpShifts.Extension
open IntermediateField OAI.NumberTheory.Transcendence Set Sidon
variable {B : FieldC} {z : ℕ → ℂ} {e : ℕ → ℕ}

def ambient (B : FieldC) : FieldC := (B.adjoinSet (logSpace : Set ℂ)).acl

theorem ambient_eq (B : FieldC) (hs : Submodule.span ℚ (range z) = logSpace) :
    ambient B = (B.adjoinSet (range z)).acl := by
  apply congrArg IntermediateField.acl
  exact le_antisymm (adjoin_span_le (by rw [hs]) B)
    (adjoinSet_mono le_rfl (by rw [← hs]; exact Submodule.subset_span))

def MaximalIn (F Ω : FieldC) : Prop :=
  F.acl = F ∧ F < Ω ∧ ∀ K : FieldC, F < K → K ≤ Ω → K.acl = K → K = Ω

theorem theorem13 (hz : z 0 = τ) (hi : AlgebraicIndependent B z)
    (hs : Submodule.span ℚ (range z) = logSpace)
    (h0 : e 0 = 1) (hp : ∀ i, 0 < e i) (hin : Function.Injective e) :
    let F := paramField B z e
    B ≤ F ∧ MaximalIn F (ambient B) ∧ ambient B = plus F ∧
    (differences F = {0} ↔ SumFree (range e)) ∧
    (ProductTest F ↔ SumFree (range e)) ∧
    (ThreeTest F ↔ SumFree (range e)) ∧
    (FiveTest F ↔ SumFree (range e)) ∧
    (RectangleTest F ↔ IsSidon (insert 0 (range e))) := by
  dsimp only
  rw [ambient_eq B hs]
  obtain ⟨hl,hm⟩ := maximal_parameter hz hi e
  exact ⟨param_contains ..,⟨param_closed ..,hl,fun K h hK => (hm K h hK).1⟩,
    decomposition B hz e,(model hz hi hs h0 hp hin).criteria⟩

theorem separation (hz : z 0 = τ) (hi : AlgebraicIndependent B z)
    (hs : Submodule.span ℚ (range z) = logSpace) :
    ∃ F : FieldC, B ≤ F ∧ MaximalIn F (ambient B) ∧ ambient B = plus F ∧
      differences F = {0} ∧ ProductTest F ∧ ThreeTest F ∧ FiveTest F ∧ ¬ RectangleTest F := by
  let e := fun i : ℕ => 2 * i + 1
  obtain ⟨hle,hm,he,hd,hp,h3,h5,hr⟩ := theorem13 (e := e) hz hi hs rfl
    (fun i => by dsimp [e]; omega) (by intro i j h; dsimp [e] at h; omega)
  obtain ⟨hsf,hns⟩ := odd_exponents
  exact ⟨_,hle,hm,he,hd.mpr hsf,hp.mpr hsf,h3.mpr hsf,h5.mpr hsf,fun h => hns (hr.mp h)⟩

theorem logarithm_coordinates :
    ∃ z : ℕ → ℂ, z 0 = τ ∧ AlgebraicIndependent qbar z ∧
      Submodule.span ℚ (range z) = logSpace := by
  obtain ⟨z,hz,hli,hs⟩ := exists_log_enumeration
  refine ⟨z,hz,logarithm_theorem _ _ ?_ hli,hs⟩
  intro i
  change z i ∈ logSpace
  rw [← hs]
  exact Submodule.subset_span (mem_range_self i)

/-- The existence statement, without geometric or comparison hypotheses. -/
theorem sharp_not_strong :
    ∃ F : FieldC, qbar ≤ F ∧ MaximalIn F (ambient qbar) ∧ ambient qbar = plus F ∧
      differences F = {0} ∧ ProductTest F ∧ ThreeTest F ∧ FiveTest F ∧ ¬ RectangleTest F := by
  obtain ⟨z,hz,hi,hs⟩ := logarithm_coordinates
  exact separation hz hi hs

theorem finite_degree_fields :
    ∃ z : ℕ → ℂ, z 0 = τ ∧ LinearIndependent ℚ z ∧
      Submodule.span ℚ (range z) = logSpace ∧
      ∀ h : ℕ, 1 ≤ h → ∃ F : FieldC, qbar ≤ F ∧ MaximalIn F (ambient qbar) ∧
        (∀ p : MvPolynomial ℕ F, p.totalDegree ≤ h → MvPolynomial.aeval z p = 0 → p = 0) ∧
        (∀ K : FieldC, F < K → K ≤ ambient qbar → ¬ LinearIndependent K z) := by
  obtain ⟨z,hz,hi,hs⟩ := logarithm_coordinates
  refine ⟨z,hz,?_,hs,?_⟩
  · exact hi.linearIndependent.restrict_scalars' ℚ
  intro h hh
  let e := fun i : ℕ => (h+1)^i
  rw [ambient_eq qbar hs]
  obtain ⟨hl,hm⟩ := maximal_parameter hz hi e
  exact ⟨_,param_contains qbar z e,⟨param_closed ..,hl,fun K h hK => (hm K h hK).1⟩,
    bounded_degree hz hi h hh⟩

end SharpShifts.Extension
