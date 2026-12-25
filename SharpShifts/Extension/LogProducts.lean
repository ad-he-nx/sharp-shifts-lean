module

public import SharpShifts.OpenAI

/-! # Three and five exponentials and products of logarithms

The tests for algebraic shifts are unconditional. For the product
criterion, the only input on the larger field is logarithmic independence.
-/

@[expose] public noncomputable section

namespace SharpShifts.Strong

open IntermediateField OAI.NumberTheory.Transcendence
open scoped ComplexConjugate

variable {x₁ x₂ y β₁ β₂ γ α : ℂ}

private theorem qbar_degree : 2 < deg qbar :=
  deg_gt_two_iff.mpr (deg_neither tau_transcendental)

private theorem algebraic_log {z : ℂ} (h : IsAlgebraic ℚ (Complex.exp z)) : z ∈ logSpace :=
  mem_algebraicClosure_iff.mpr h

/-- Corollary 10(ii), the sharp three exponentials test. -/
theorem sharp_three_exponentials (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hy : y ≠ 0)
    (hβ₁ : IsAlgebraic ℚ β₁) (hβ₂ : IsAlgebraic ℚ β₂)
    (hγ : IsAlgebraic ℚ γ) (hα : IsAlgebraic ℚ α)
    (h₁ : IsAlgebraic ℚ (Complex.exp (x₁ * y - β₁)))
    (h₂ : IsAlgebraic ℚ (Complex.exp (x₂ * y - β₂)))
    (h₃ : IsAlgebraic ℚ (Complex.exp (γ * x₁ / x₂ - α))) :
    x₂ * y = β₂ ∨ γ * x₁ = α * x₂ :=
  three_test tate_log_independent qbar_le_tate qbar_degree _ _ _ hx₁ hx₂ hy
    ⟨_, mem_algebraicClosure_iff.mpr hβ₁⟩ ⟨_, mem_algebraicClosure_iff.mpr hβ₂⟩
    ⟨_, mem_algebraicClosure_iff.mpr hγ⟩ ⟨_, mem_algebraicClosure_iff.mpr hα⟩
    (algebraic_log h₁) (algebraic_log h₂) (algebraic_log h₃)

/-- Corollary 10(i), with arbitrary nonzero algebraic coefficient. -/
theorem three_exponentials (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hy : y ≠ 0)
    (hγ : IsAlgebraic ℚ γ) (hγ₀ : γ ≠ 0) :
    Transcendental ℚ (Complex.exp (x₁ * y)) ∨
    Transcendental ℚ (Complex.exp (x₂ * y)) ∨
    Transcendental ℚ (Complex.exp (γ * x₁ / x₂)) := by
  unfold Transcendental
  by_contra! h
  obtain ⟨h₁, h₂, h₃⟩ := h
  have hz : IsAlgebraic ℚ (0 : ℂ) := isAlgebraic_zero
  rcases sharp_three_exponentials hx₁ hx₂ hy hz hz hγ hz
      (by simpa using h₁) (by simpa using h₂) (by simpa using h₃) with e | e
  · exact mul_ne_zero hx₂ hy e
  · exact mul_ne_zero hγ₀ hx₁ (e.trans (zero_mul _))

/-- Corollary 10(iii). Transcendence of the first product is unnecessary. -/
theorem strong_three_exponentials (hx₂ : x₂ ≠ 0)
    (hu : Transcendental ℚ (x₂ * y)) (hv : Transcendental ℚ (x₁ / x₂)) :
    x₁ * y ∉ V qbar ∨ x₂ * y ∉ V qbar ∨ x₁ / x₂ ∉ V qbar := by
  by_contra! h
  obtain ⟨hw, hu', hv'⟩ := h
  have he : x₂ * y * (x₁ / x₂) = x₁ * y := by field_simp
  rcases product_test tate_log_independent qbar_le_tate qbar_degree.ne' _ _ hu' hv'
      (by rwa [he]) with h | h
  · exact hu (mem_algebraicClosure_iff.mp h)
  · exact hv (mem_algebraicClosure_iff.mp h)

/-- Corollary 10(iv). The fifth exponential uses the ratio of the second
coordinate to the first. -/
theorem sharp_five_exponentials {x y : Pair} (hx : LinearIndependent ℚ x)
    (hy : LinearIndependent ℚ y) (β : Mat ℂ) (hb : ∀ i j, IsAlgebraic ℚ (β i j))
    (hγ : IsAlgebraic ℚ γ) (hα : IsAlgebraic ℚ α)
    (he : ∀ i j, IsAlgebraic ℚ (Complex.exp (x i * y j - β i j)))
    (h₅ : IsAlgebraic ℚ (Complex.exp (γ * x 1 / x 0 - α))) :
    (∀ i j, x i * y j = β i j) ∧ γ * x 1 = α * x 0 := by
  let M : Mat ℂ := Matrix.of fun i j => x i * y j - β i j
  have hm : ∀ i j, x i * y j - M i j ∈ qbar := by
    intro i j
    simpa [M] using (show β i j ∈ qbar from mem_algebraicClosure_iff.mpr (hb i j))
  obtain ⟨hM, hg⟩ := five_test tate_log_independent qbar_le_tate qbar_degree x y hx hy
    M hm (fun i j => algebraic_log (he i j)) ⟨_, mem_algebraicClosure_iff.mpr hγ⟩
    ⟨_, mem_algebraicClosure_iff.mpr hα⟩ (algebraic_log h₅)
  exact ⟨fun i j => sub_eq_zero.mp (show M i j = 0 by rw [hM]; rfl), hg⟩

/-- The logarithmic form of the three exponentials test. -/
theorem log_product_zero {u v w : ℂ} (hu : u ∈ logSpace) (hv : v ∈ logSpace)
    (hw : w ∈ logSpace) (hγ : IsAlgebraic ℚ γ) (he : u * v = γ * w) :
    u * v = 0 ∧ γ * w = 0 := by
  have ht : τ ∉ qbar := mt deg_one.mpr (deg_neither tau_transcendental).1
  have hp : u * v ∈ V qbar := by
    rw [he]
    exact mul_V (mem_algebraicClosure_iff.mpr hγ) (log_V _ hw)
  suffices hz : u * v = 0 from ⟨hz, he.symm.trans hz⟩
  rcases product_test tate_log_independent qbar_le_tate qbar_degree.ne' _ _
      (log_V _ hu) (log_V _ hv) hp with h | h
  · rw [log_zero tate_log_independent qbar_le_tate ht h hu, zero_mul]
  · rw [log_zero tate_log_independent qbar_le_tate ht h hv, mul_zero]

/-- The exponential of π², viewed as a complex number. -/
theorem complex_exp_pi_sq_transcendental :
    Transcendental ℚ (Complex.exp ((Real.pi : ℂ) ^ 2)) := by
  intro h
  have hi : (Real.pi : ℂ) * Complex.I ∈ logSpace := by
    rw [mem_logSpace, Complex.exp_pi_mul_I]
    exact qbar.neg_mem qbar.one_mem
  have he : (Real.pi : ℂ) * Complex.I * -((Real.pi : ℂ) * Complex.I) =
      1 * (Real.pi : ℂ) ^ 2 := by
    rw [mul_neg, ← sq, mul_pow, Complex.I_sq]
    ring
  have hz := (log_product_zero hi (logSpace.neg_mem hi) (algebraic_log h)
    isAlgebraic_one he).2
  exact pow_ne_zero 2 (show (Real.pi : ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero)
    ((one_mul _).symm.trans hz)

/-- In particular, the real number exp(π²) is transcendental. -/
theorem exp_pi_sq_transcendental : Transcendental ℚ (Real.exp (Real.pi ^ 2)) := by
  intro h
  apply complex_exp_pi_sq_transcendental
  rw [← Complex.ofReal_pow, ← Complex.ofReal_exp]
  exact h.algebraMap

variable {K K₀ : FieldC} {u v : ℂ}

theorem mem_of_tau_span (h : LogIndependent K)
    (hu : u ∈ Submodule.span ℚ ({τ} : Set ℂ)) : u ∈ K := by
  obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.mp hu
  rw [Rat.smul_def]
  exact K.mul_mem (rat_mem K q) h.1

/-- Corollary 11. The product belongs to the affine span precisely when one
factor is a rational multiple of the Tate period. -/
theorem log_product_iff (h : LogIndependent K) (hu : u ∈ logSpace) (hv : v ∈ logSpace) :
    u * v ∈ V K ↔ u ∈ Submodule.span ℚ ({τ} : Set ℂ) ∨
      v ∈ Submodule.span ℚ ({τ} : Set ℂ) := by
  constructor
  · intro hp
    have hd : deg K ≠ 2 := fun hd => tau_outside_of_two hd h.1
    exact (product_test h le_rfl hd _ _ (log_V _ hu) (log_V _ hv) hp).imp
      (fun he => h.intersection he hu) (fun he => h.intersection he hv)
  · rintro (ha | hb)
    · exact mul_V (mem_of_tau_span h ha) (log_V _ hv)
    · rw [mul_comm]
      exact mul_V (mem_of_tau_span h hb) (log_V _ hu)

/-- The independence hypothesis persists on passing to the relative
algebraic closure, so no closure assumption is needed on K. -/
theorem log_product_transcendental (h : LogIndependent K)
    (hu : u ∈ logSpace) (hv : v ∈ logSpace)
    (hu' : u ∉ Submodule.span ℚ ({τ} : Set ℂ))
    (hv' : v ∉ Submodule.span ℚ ({τ} : Set ℂ)) : Transcendental K (u * v) := by
  have ha : LogIndependent K.acl := by
    obtain ⟨ht, ι, x, hi, hs⟩ := h
    exact ⟨le_acl K ht, ι, x, ai_acl_iff.mpr hi, hs⟩
  intro he
  exact ((log_product_iff ha hu hv).mp (mem_V (mem_acl.mpr he))).elim hu' hv'

private theorem pi_sq_formula : τ ^ 2 = -(4 : ℂ) * (Real.pi : ℂ) ^ 2 := by
  rw [τ, tatePeriod, mul_pow, Complex.I_sq]
  ring

theorem pi_sq_mem (h : LogIndependent K) : (Real.pi : ℂ) ^ 2 ∈ K := by
  have he : (Real.pi : ℂ) ^ 2 = τ ^ 2 / -(4 : ℂ) := by
    rw [pi_sq_formula]
    ring
  rw [he]
  exact K.div_mem (K.pow_mem h.1 2) (K.neg_mem (by simp))

theorem pi_sq_transcendental (ht : Transcendental K₀ τ) :
    Transcendental K₀ ((Real.pi : ℂ) ^ 2) := by
  intro he
  apply ht.pow (show 0 < 2 by decide)
  rw [pi_sq_formula]
  have h4 : (4 : ℂ) ∈ K₀.acl := by simp
  exact mem_acl.mp (K₀.acl.mul_mem (K₀.acl.neg_mem h4) (mem_acl.mpr he))

private theorem linear_pair (hu : u ∈ K) (hn : u ≠ 0) (hv : v ∉ K) :
    LinearIndependent K ![u, v] := by
  apply LinearIndependent.pair_iff.mpr
  intro a b e
  simp only [Algebra.smul_def, IntermediateField.algebraMap_apply] at e
  obtain ⟨hb, ha⟩ := affine_zero hv b.property (K.mul_mem a.property hu) ((add_comm _ _).trans e)
  exact ⟨Subtype.ext ((mul_eq_zero.mp ha).resolve_right hn), Subtype.ext hb⟩

theorem algebraic_pair (h : K₀ ≤ K) (hu : u ∈ K)
    (ht : Transcendental K₀ u) (hv : Transcendental K v) :
    AlgebraicIndependent K₀ ![u, v] := by
  have hs : K₀.adjoinSet {u} ≤ K :=
    adjoinSet_le_iff.mpr ⟨h, Set.singleton_subset_iff.mpr hu⟩
  have ht' : Transcendental (K₀.adjoinSet {u}) v := fun he => hv (he.mono_base hs)
  let w : Option Unit → ℂ := fun i => i.elim u (fun _ => v)
  have hi : AlgebraicIndependent K₀ w :=
    ai_head.mpr ⟨ht, (algebraicIndependent_singleton_iff ()).mpr ht'⟩
  let f : Fin 2 → Option Unit := ![none, some ()]
  have hf : Function.Injective f := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [f]
  have he : w ∘ f = ![u, v] := by funext i; fin_cases i <;> rfl
  rw [← he]
  exact hi.comp f hf

variable {a b : ℝ}

private theorem real_log_mem (ha : 0 < a) (ha' : IsAlgebraic ℚ a) :
    (Real.log a : ℂ) ∈ logSpace := by
  apply algebraic_log
  rw [← Complex.ofReal_exp, Real.exp_log ha]
  exact ha'.algebraMap

private theorem real_log_not_mem (ha : 0 < a) (ha₁ : a ≠ 1) :
    (Real.log a : ℂ) ∉ Submodule.span ℚ ({τ} : Set ℂ) := by
  intro h
  obtain ⟨q, he⟩ := Submodule.mem_span_singleton.mp h
  rw [Rat.smul_def] at he
  have hc : conj (Real.log a : ℂ) = -(Real.log a : ℂ) := by rw [← he]; simp [τ]
  rw [Complex.conj_ofReal, eq_comm] at hc
  exact Real.log_ne_zero_of_pos_of_ne_one ha ha₁ (Complex.ofReal_eq_zero.mp (neg_eq_self.mp hc))

/-- Corollary 11 for real logarithms. Neither the two inputs being distinct
nor their multiplicative independence is required. -/
theorem real_log_product (h : LogIndependent K) (hle : K₀ ≤ K) (ht : Transcendental K₀ τ)
    (ha : 0 < a) (ha₁ : a ≠ 1) (ha' : IsAlgebraic ℚ a)
    (hb : 0 < b) (hb₁ : b ≠ 1) (hb' : IsAlgebraic ℚ b) :
    Transcendental K ((Real.log a : ℂ) * (Real.log b : ℂ)) ∧
    LinearIndependent K ![(Real.pi : ℂ) ^ 2, (Real.log a : ℂ) * (Real.log b : ℂ)] ∧
    AlgebraicIndependent K₀ ![(Real.pi : ℂ) ^ 2, (Real.log a : ℂ) * (Real.log b : ℂ)] := by
  have hp := log_product_transcendental h (real_log_mem ha ha') (real_log_mem hb hb')
    (real_log_not_mem ha ha₁) (real_log_not_mem hb hb₁)
  have hn : (Real.pi : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast Real.pi_ne_zero)
  exact ⟨hp, linear_pair (pi_sq_mem h) hn (fun he => hp (mem_acl.mp (le_acl K he))),
    algebraic_pair hle (pi_sq_mem h) (pi_sq_transcendental ht) hp⟩

/-- The unconditional case with K the relative algebraic closure of ℚ̄(2πi)
and K₀ the algebraic numbers. -/
theorem real_log_product_tate (ha : 0 < a) (ha₁ : a ≠ 1) (ha' : IsAlgebraic ℚ a)
    (hb : 0 < b) (hb₁ : b ≠ 1) (hb' : IsAlgebraic ℚ b) :
    Transcendental tateField ((Real.log a : ℂ) * (Real.log b : ℂ)) ∧
    LinearIndependent tateField ![(Real.pi : ℂ) ^ 2, (Real.log a : ℂ) * (Real.log b : ℂ)] ∧
    AlgebraicIndependent qbar ![(Real.pi : ℂ) ^ 2, (Real.log a : ℂ) * (Real.log b : ℂ)] :=
  real_log_product tate_log_independent qbar_le_tate tau_transcendental ha ha₁ ha' hb hb₁ hb'

/-- The two real numbers are algebraically independent over the rationals. -/
theorem real_log_product_rat (ha : 0 < a) (ha₁ : a ≠ 1) (ha' : IsAlgebraic ℚ a)
    (hb : 0 < b) (hb₁ : b ≠ 1) (hb' : IsAlgebraic ℚ b) :
    AlgebraicIndependent ℚ ![Real.pi ^ 2, Real.log a * Real.log b] := by
  have hi := (real_log_product_tate ha ha₁ ha' hb hb₁ hb').2.2
  apply AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom ℚ ℝ ℂ)
  have he : (IsScalarTower.toAlgHom ℚ ℝ ℂ) ∘ ![Real.pi ^ 2, Real.log a * Real.log b] =
      ![(Real.pi : ℂ) ^ 2, (Real.log a : ℂ) * (Real.log b : ℂ)] := by
    funext i
    fin_cases i <;> simp
  rw [he]
  exact ai_bot.mp (hi.mono_base bot_le)

/-- The rational linear independence in the weak four exponentials conjecture. -/
theorem weak_four_exponentials (ha : 0 < a) (ha₁ : a ≠ 1) (ha' : IsAlgebraic ℚ a)
    (hb : 0 < b) (hb₁ : b ≠ 1) (hb' : IsAlgebraic ℚ b) :
    LinearIndependent ℚ ![Real.pi ^ 2, Real.log a * Real.log b] :=
  (real_log_product_rat ha ha₁ ha' hb hb₁ hb').linearIndependent

end SharpShifts.Strong
