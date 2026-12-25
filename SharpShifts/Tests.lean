module

public import SharpShifts.Definitions
public import SharpShifts.OpenAI
public import SharpShifts.Extension.LogProducts
public import SharpShifts.Extension.ModularNomes
public import SharpShifts.Extension.Overfields

@[expose] public noncomputable section

namespace SharpShiftTests
open IntermediateField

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

/-- Corollary 10(i), with nonzero algebraic coefficient. -/
theorem three_exponentials {x₁ x₂ y γ : ℂ} (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hy : y ≠ 0)
    (hγ : IsAlgebraic ℚ γ) (hγ₀ : γ ≠ 0) :
    Transcendental ℚ (Complex.exp (x₁ * y)) ∨
    Transcendental ℚ (Complex.exp (x₂ * y)) ∨
    Transcendental ℚ (Complex.exp (γ * x₁ / x₂)) :=
  SharpShifts.Strong.three_exponentials hx₁ hx₂ hy hγ hγ₀

/-- Corollary 10(ii), the sharp three exponentials test. -/
theorem sharp_three_exponentials {x₁ x₂ y β₁ β₂ γ α : ℂ}
    (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hy : y ≠ 0)
    (hβ₁ : IsAlgebraic ℚ β₁) (hβ₂ : IsAlgebraic ℚ β₂)
    (hγ : IsAlgebraic ℚ γ) (hα : IsAlgebraic ℚ α)
    (h₁ : IsAlgebraic ℚ (Complex.exp (x₁ * y - β₁)))
    (h₂ : IsAlgebraic ℚ (Complex.exp (x₂ * y - β₂)))
    (h₃ : IsAlgebraic ℚ (Complex.exp (γ * x₁ / x₂ - α))) :
    x₂ * y = β₂ ∨ γ * x₁ = α * x₂ :=
  SharpShifts.Strong.sharp_three_exponentials hx₁ hx₂ hy hβ₁ hβ₂ hγ hα h₁ h₂ h₃

/-- Corollary 10(iii), with no transcendence hypothesis on x₁y. -/
theorem strong_three_exponentials {x₁ x₂ y : ℂ} (hx₂ : x₂ ≠ 0)
    (hu : Transcendental ℚ (x₂ * y)) (hv : Transcendental ℚ (x₁ / x₂)) :
    x₁ * y ∉ V qbar ∨ x₂ * y ∉ V qbar ∨ x₁ / x₂ ∉ V qbar :=
  SharpShifts.Strong.strong_three_exponentials hx₂ hu hv

/-- Corollary 10(iv), with algebraic shifts in all five exponentials. -/
theorem sharp_five_exponentials {x y : Fin 2 → ℂ} {γ α : ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
    (β : Mat ℂ) (hb : ∀ i j, IsAlgebraic ℚ (β i j))
    (hγ : IsAlgebraic ℚ γ) (hα : IsAlgebraic ℚ α)
    (he : ∀ i j, IsAlgebraic ℚ (Complex.exp (x i * y j - β i j)))
    (h₅ : IsAlgebraic ℚ (Complex.exp (γ * x 1 / x 0 - α))) :
    (∀ i j, x i * y j = β i j) ∧ γ * x 1 = α * x 0 :=
  SharpShifts.Strong.sharp_five_exponentials hx hy β hb hγ hα he h₅

/-- The specialization of Corollary 10 to the two logarithms iπ and −iπ. -/
theorem exp_pi_sq : Transcendental ℚ (Real.exp (Real.pi ^ 2)) :=
  SharpShifts.Strong.exp_pi_sq_transcendental

/-- Corollary 11 over K. -/
theorem log_product_iff {u v : ℂ} (hu : u ∈ logarithms) (hv : v ∈ logarithms) :
    u * v ∈ V K ↔ u ∈ Submodule.span ℚ ({τ} : Set ℂ) ∨ v ∈ Submodule.span ℚ ({τ} : Set ℂ) :=
  SharpShifts.Strong.log_product_iff SharpShifts.tate_log_independent hu hv

/-- Corollary 11 over K and the algebraic numbers. -/
theorem real_log_product {a b : ℝ} (ha : 0 < a) (ha₁ : a ≠ 1) (ha' : IsAlgebraic ℚ a)
    (hb : 0 < b) (hb₁ : b ≠ 1) (hb' : IsAlgebraic ℚ b) :
    Transcendental K ((Real.log a : ℂ) * (Real.log b : ℂ)) ∧
    LinearIndependent K ![(Real.pi : ℂ) ^ 2, (Real.log a : ℂ) * (Real.log b : ℂ)] ∧
    AlgebraicIndependent qbar ![(Real.pi : ℂ) ^ 2, (Real.log a : ℂ) * (Real.log b : ℂ)] :=
  SharpShifts.Strong.real_log_product_tate ha ha₁ ha' hb hb₁ hb'

/-- Theorem 13(i)–(ii). A single logarithm basis and coefficient field work
simultaneously for all the exponent sequences, in any relatively algebraically
closed ambient field containing the logarithms. -/
theorem exponent_criteria (Ω : FieldC) (hΩ : closure Ω = Ω) (hlog : logarithms ⊆ Ω) :
    ∃ z : ℕ → ℂ, z 0 = τ ∧ LinearIndependent ℚ z ∧
      (Submodule.span ℚ (Set.range z) : Set ℂ) = logarithms ∧
      ∃ B : FieldC, qbar ≤ B ∧ closure B = B ∧ AlgebraicIndependent B z ∧
        closure ((IntermediateField.adjoin B logarithms).restrictScalars ℚ) = Ω ∧
        ∀ e : ℕ → ℕ, e 0 = 1 → (∀ i, 0 < e i) → Function.Injective e →
          let F := exponentField B z e
          B ≤ F ∧ maximalIn F Ω ∧ Ω = closure (extend F τ) ∧ Transcendental F τ ∧
          (𝓔 F = {0} ↔ sumFree (Set.range e)) ∧
          (productTest F ↔ sumFree (Set.range e)) ∧
          (threeExp F ↔ sumFree (Set.range e)) ∧
          (fiveExp F ↔ sumFree (Set.range e)) ∧
          (strongTest F ↔ sidon (insert 0 (Set.range e))) := by
  obtain ⟨z,hz,hi,hs⟩ := SharpShifts.Extension.logarithm_coordinates
  obtain ⟨B,hq,hc,hB,he⟩ := SharpShifts.Extension.exists_complement Ω hΩ hlog hi hs
  refine ⟨z,hz,hi.linearIndependent.restrict_scalars' ℚ,?_,B,hq,hc,hB,he,?_⟩
  · rw [hs]
    rfl
  · intro e h₀ hp hin
    obtain ⟨hle,hm,hΩ',hd,hp',h₃,h₅,hr⟩ := SharpShifts.Extension.theorem13 hz hB hs h₀ hp hin
    dsimp only
    rw [← he, differences_eq, five_exp_iff]
    exact ⟨hle,hm,hΩ',SharpShifts.Extension.parameter_trans hz hB e,hd,hp',h₃,h₅,hr⟩

/-- Sections 12 and 13. The maximal proper field works for all three sharp
tests and the product test, while the strong four exponentials test fails. -/
theorem sharp_not_strong (Ω : FieldC) (hΩ : closure Ω = Ω) (hl : logarithms ⊆ Ω) :
    ∃ F : FieldC, qbar ≤ F ∧ maximalIn F Ω ∧ Ω = closure (extend F τ) ∧
      𝓔 F = {0} ∧ productTest F ∧ threeExp F ∧ fiveExp F ∧ ¬ strongTest F := by
  obtain ⟨F,hF,hm,he,hd,hp,h₃,h₅,hr⟩ := SharpShifts.Extension.separation_in Ω hΩ hl
  exact ⟨F,hF,hm,he,(differences_eq F).trans hd,hp,h₃,(five_exp_iff (F := F)).mpr h₅,hr⟩

/-- Theorem 13(iii) with freely chosen coefficient field as in Section 12.
One basis works simultaneously for every finite degree bound. -/
theorem bounded_degree (Ω : FieldC) (hΩ : closure Ω = Ω) (hl : logarithms ⊆ Ω) :
    ∃ z : ℕ → ℂ, z 0 = τ ∧ LinearIndependent ℚ z ∧
      (Submodule.span ℚ (Set.range z) : Set ℂ) = logarithms ∧
      ∀ h : ℕ, 1 ≤ h → ∃ F : FieldC, qbar ≤ F ∧ maximalIn F Ω ∧ Ω = closure (extend F τ) ∧
        (∀ p : MvPolynomial ℕ F, p.totalDegree ≤ h → MvPolynomial.aeval z p = 0 → p = 0) ∧
        (∀ L : FieldC, F < L → L ≤ Ω → ¬ LinearIndependent L z) := by
  obtain ⟨z,hz,hi,hs,h⟩ := SharpShifts.Extension.finite_degree_in Ω hΩ hl
  refine ⟨z,hz,hi,?_,h⟩
  rw [hs]
  rfl

/-- Orbit criterion for arbitrary logarithm choices. -/
theorem nome_orbit_iff {q r x y : ℂ} (hq : Nome q) (hr : Nome r)
    (hx : Complex.exp x = q) (hy : Complex.exp y = r) :
    Orbit (x / τ) (y / τ) ↔ Dependent q r := by
  have hn : SharpShifts.Modular.Nome x := by
    unfold SharpShifts.Modular.Nome
    rw [hx]
    exact ⟨hq.1,hq.2.2⟩
  have hm : SharpShifts.Modular.Nome y := by
    unfold SharpShifts.Modular.Nome
    rw [hy]
    exact ⟨hr.1,hr.2.2⟩
  rw [← hx,← hy]
  exact SharpShifts.Modular.orbit_iff SharpShifts.tate_log_independent hn hm

/-- Integer relations on the logarithm classes are exactly the
multiplicative relations up to a root of unity. -/
theorem nome_relations {n : ℕ} (q : Fin n → ℂ) (hq : ∀ i, Nome (q i)) (a : Fin n → ℤ) :
    (∑ i, a i • nomeClass (q i)) = 0 ↔
      ∃ k : ℕ, 0 < k ∧ (∏ i, q i ^ a i) ^ k = 1 := by
  have h := SharpShifts.Modular.torsion_relation (Complex.log ∘ q) Finset.univ a
  simp only [Function.comp_apply,Complex.exp_log (hq _).2.1] at h
  exact h

/-- Rank of the normalized arguments over the relative
algebraic closure of ℚ̄(2πi), for arbitrary logarithm choices. -/
theorem nome_argument_rank {n : ℕ} (q x : Fin n → ℂ) (hq : ∀ i, Nome (q i))
    (hx : ∀ i, Complex.exp (x i) = q i) :
    Algebra.trdeg K (adjoin K (Set.range (fun i => x i / τ))) = nomeRank q := by
  have hn (i : Fin n) : SharpShifts.Modular.Nome (x i) := by
    unfold SharpShifts.Modular.Nome
    rw [hx]
    exact ⟨(hq i).1,(hq i).2.2⟩
  have he (i : Fin n) : Complex.exp (x i) = Complex.exp ((Complex.log ∘ q) i) :=
    (hx i).trans (Complex.exp_log (hq i).2.1).symm
  exact (SharpShifts.Modular.argument_rank SharpShifts.tate_log_independent x hn).trans
    (SharpShifts.Modular.nomeRank_congr he)

end SharpShiftTests
