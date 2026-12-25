module

public import SharpShifts.OpenAI

/-! # The sharp four exponentials conjecture

Section 2 and Corollary 7 of Adam Henriksson, *A proof of the sharp four
exponentials conjecture*, v3. The classification and equivalences below
use the subfield of complex numbers algebraic over ℚ̄(2πi).
-/

@[expose] public noncomputable section

namespace SharpShiftsV3
open IntermediateField

abbrev FieldC := IntermediateField ℚ ℂ
abbrev Mat (k : Type) := Matrix (Fin 2) (Fin 2) k
abbrev qbar : FieldC := algebraicClosure ℚ ℂ
def τ : ℂ := 2 * (Real.pi : ℂ) * Complex.I

/-- The subfield F(z) of ℂ. -/
def extend (F : FieldC) (z : ℂ) : FieldC := (adjoin F {z}).restrictScalars ℚ

/-- The relative algebraic closure of ℚ̄(2πi) in ℂ. -/
def K : FieldC := (algebraicClosure (extend qbar τ) ℂ).restrictScalars ℚ

/-- The extension degree, with infinite degrees included. -/
def degree (F : FieldC) : Cardinal := Module.rank F (adjoin F {τ})

/-- The matrices of differences in Section 2, with explicit shifts. -/
def 𝓔 (F : FieldC) : Set (Mat ℂ) :=
  {M | ∃ (x y : Fin 2 → ℂ) (β : Matrix (Fin 2) (Fin 2) F),
    LinearIndependent ℚ x ∧ LinearIndependent ℚ y ∧
    (∀ i j, M i j = x i * y j - β i j) ∧ (∀ i j, Complex.exp (M i j) ∈ qbar)}

def scale (A : Mat ℚ) : Mat ℂ := Matrix.of fun i j => τ * (A i j : ℂ)

/-- The three alternatives in equation (2). -/
def casesAt (d : Cardinal.{0}) : Set (Mat ℂ) :=
  if d = 1 then Set.range scale
  else if d = 2 then {0} ∪ scale '' {A | A.det ≠ 0}
  else {0}

/-- The F-linear span of 1 and all logarithms of algebraic numbers. -/
def V (F : FieldC) : Submodule F ℂ :=
  Submodule.span F (insert 1 {z : ℂ | Complex.exp z ∈ qbar})

def threeExp (F : FieldC) : Prop :=
  ∀ x₁ x₂ y : ℂ, x₁ ≠ 0 → x₂ ≠ 0 → y ≠ 0 → ∀ β₁ β₂ γ α : F,
    Complex.exp (x₁ * y - β₁) ∈ qbar →
    Complex.exp (x₂ * y - β₂) ∈ qbar →
    Complex.exp ((γ : ℂ) * x₁ / x₂ - α) ∈ qbar →
    x₂ * y = β₂ ∨ (γ : ℂ) * x₁ = α * x₂

def fiveExp (F : FieldC) : Prop :=
  ∀ x y : Fin 2 → ℂ, LinearIndependent ℚ x → LinearIndependent ℚ y →
    ∀ β : Matrix (Fin 2) (Fin 2) F,
    (∀ i j, Complex.exp (x i * y j - β i j) ∈ qbar) →
    ∀ γ α : F, Complex.exp ((γ : ℂ) * x 1 / x 0 - α) ∈ qbar →
    (∀ i j, x i * y j = β i j) ∧ (γ : ℂ) * x 1 = α * x 0

theorem mem_differences_iff {F : FieldC} {M : Mat ℂ} :
    M ∈ SharpShifts.differences F ↔
      ∃ (x y : Fin 2 → ℂ) (β : Matrix (Fin 2) (Fin 2) F),
        LinearIndependent ℚ x ∧ LinearIndependent ℚ y ∧
        (∀ i j, M i j = x i * y j - β i j) ∧ (∀ i j, Complex.exp (M i j) ∈ qbar) := by
  constructor
  · rintro ⟨x,y,hx,hy,hβ,he⟩
    refine ⟨x,y,Matrix.of fun i j => ⟨_,hβ i j⟩,hx,hy,fun i j => ?_,he⟩
    exact (sub_sub_cancel _ _).symm
  · rintro ⟨x,y,β,hx,hy,hβ,he⟩
    refine ⟨x,y,hx,hy,fun i j => ?_,he⟩
    rw [hβ,sub_sub_cancel]
    exact (β i j).property

theorem differences_eq (F : FieldC) : 𝓔 F = SharpShifts.differences F :=
  Set.ext fun _ => mem_differences_iff.symm

theorem five_exp_iff (F : FieldC) : fiveExp F ↔ SharpShifts.FiveTest F := by
  constructor
  · intro h x y hx hy M hβ hm γ α hs
    let β : Mat F := Matrix.of fun i j => ⟨_,hβ i j⟩
    have he : ∀ i j, x i * y j - β i j = M i j :=
      fun i j => sub_sub_cancel _ _
    obtain ⟨hh,hg⟩ := h x y hx hy β (by intro i j; rw [he]; exact hm i j) γ α hs
    exact ⟨Matrix.ext fun i j => by rw [← he,hh,sub_self]; rfl,hg⟩
  · intro h x y hx hy β hβ γ α hs
    let M : Mat ℂ := Matrix.of fun i j => x i * y j - β i j
    have hf : ∀ i j, x i * y j - M i j ∈ F := by
      intro i j
      simp only [M,Matrix.of_apply,sub_sub_cancel]
      exact (β i j).prop
    obtain ⟨hm,hg⟩ := h x y hx hy M hf hβ γ α hs
    exact ⟨fun i j => sub_eq_zero.mp (show M i j = 0 by rw [hm]; rfl),hg⟩

/-- Waldschmidt's sharp four exponentials conjecture for algebraic shifts. -/
theorem sharp_four_exponentials {x y : Fin 2 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
    (β : Mat ℂ) (hb : ∀ i j, IsAlgebraic ℚ (β i j))
    (he : ∀ i j, IsAlgebraic ℚ (Complex.exp (x i * y j - β i j))) :
    ∀ i j, x i * y j = β i j :=
  SharpShifts.sharp_four_exponentials hx hy β hb he

/-- Theorem 1 for the field of algebraic numbers, including attainability of zero. -/
theorem algebraic_shifts : 𝓔 qbar = {0} :=
  (differences_eq _).trans SharpShifts.classify_algebraic

/-- The exceptional rational base field. -/
theorem rational_shifts : 𝓔 ⊥ = ∅ :=
  (differences_eq _).trans SharpShifts.rational_empty

/-- The three cases of Theorem 1 for every intermediate field ℚ ⊊ F ⊆ K. -/
theorem classification {F : FieldC} (hne : ⊥ < F) (hle : F ≤ K) :
    𝓔 F = casesAt (degree F) :=
  (differences_eq _).trans (SharpShifts.classify_tate hne hle)

/-- Every exponential in an admissible matrix is a root of unity. -/
theorem torsion {F : FieldC} (hle : F ≤ K) {M : Mat ℂ} (hM : M ∈ 𝓔 F)
    (i j : Fin 2) : ∃ n : ℕ, 0 < n ∧ Complex.exp (M i j) ^ n = 1 := by
  rw [differences_eq] at hM
  exact SharpShifts.roots_of_unity SharpShifts.tate_log_independent hle hM i j

/-- Every positive integer m occurs as the degree over F(τᵐ), for F ⊆ ℚ̄. -/
theorem power_shifts {F : FieldC} (h : F ≤ qbar) {m : ℕ} (hm : 0 < m) :
    degree (extend F (τ ^ m)) = m ∧ 𝓔 (extend F (τ ^ m)) = casesAt m := by
  have ht : Transcendental F SharpShifts.τ :=
    fun he => SharpShifts.tau_transcendental (he.mono_base h)
  have hd : degree (extend F (τ ^ m)) = m := SharpShifts.degree_power ht hm
  have hK : extend F (τ ^ m) ≤ K :=
    adjoinSet_le_iff.mpr ⟨h.trans SharpShifts.qbar_le_tate,
      Set.singleton_subset_iff.mpr (SharpShifts.tateField.pow_mem SharpShifts.tau_tate m)⟩
  have hn : ⊥ < extend F (τ ^ m) := by
    refine lt_iff_le_not_ge.mpr ⟨bot_le, fun he => ?_⟩
    have hu : SharpShifts.τ ^ m ∈ F :=
      bot_le (a := F) (he (subset_adjoin F {τ ^ m} (Set.mem_singleton _)))
    exact (ht.pow hm) (mem_acl.mp (le_acl _ hu))
  exact ⟨hd, (classification hn hK).trans (congrArg casesAt hd)⟩

/-- The four equivalences of Corollary 7 for fields contained in K. -/
theorem corollary7 {F : FieldC} (hle : F ≤ K) :
    ((∀ u v : ℂ, u ∈ V F → v ∈ V F → u * v ∈ V F → u ∈ F ∨ v ∈ F) ↔ degree F ≠ 2) ∧
    ((∀ x y : Fin 2 → ℂ, LinearIndependent F x → LinearIndependent F y →
      ∃ i j, x i * y j ∉ V F) ↔ degree F ≠ 2) ∧
    (threeExp F ↔ 2 < degree F) ∧ (fiveExp F ↔ 2 < degree F) := by
  rw [five_exp_iff]
  have hi := SharpShifts.tate_log_independent
  exact ⟨SharpShifts.product_iff hi hle, SharpShifts.rectangle_iff hi hle,
    SharpShifts.three_iff hi hle, SharpShifts.five_iff hi hle⟩

end SharpShiftsV3

#print axioms SharpShiftsV3.sharp_four_exponentials
#print axioms SharpShiftsV3.algebraic_shifts
#print axioms SharpShiftsV3.rational_shifts
#print axioms SharpShiftsV3.classification
#print axioms SharpShiftsV3.torsion
#print axioms SharpShiftsV3.power_shifts
#print axioms SharpShiftsV3.corollary7
