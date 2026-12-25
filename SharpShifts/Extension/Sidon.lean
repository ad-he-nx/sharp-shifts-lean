module

public import SharpShifts.Extra
public import Mathlib.Algebra.Polynomial.Basis

/-! # The sum-free and Sidon criteria in Theorem 13

Write the logarithm basis as nonzero scalar multiples of distinct positive
powers of a transcendental parameter. Linear maps on the powers separate
the different parts of the determinant. The quadratic part in the sharp
test can then be transported using independence over the rational field.
-/

@[expose] public noncomputable section
namespace SharpShifts.Sidon
open IntermediateField OAI.NumberTheory.Transcendence Submodule Set

/-- No sum of two elements belongs to the set. Repetitions are allowed. -/
def SumFree (S : Set ℕ) : Prop := ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S

/-- An unordered pair is determined by its sum, including repeated elements. -/
def IsSidon (A : Set ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a + b = c + d →
    (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- The data supplied by the change of variables in §13. -/
structure Model (F : FieldC) (t : ℂ) (e : ℕ → ℕ) (z : ℕ → ℂ) : Prop where
  trans : Transcendental F t
  pos : ∀ i, 0 < e i
  inj : Function.Injective e
  coeff : ∀ i, ∃ c ∈ F, c ≠ 0 ∧ z i = c * t ^ e i
  basis : span ℚ (range z) = logSpace
  indep : AlgebraicIndependent (⊥ : FieldC) z

variable {F : FieldC} {t x y : ℂ} {e : ℕ → ℕ} {z : ℕ → ℂ} {S : Set ℕ}

def powers (F : FieldC) (t : ℂ) (S : Set ℕ) : Submodule F ℂ :=
  span F ((fun a : ℕ => t ^ a) '' S)

/-- Prescribe arbitrary values on the powers of a transcendental element. -/
theorem interpolate (ht : Transcendental F t) (v : ℕ → ℂ) :
    ∃ L : ℂ →ₗ[F] ℂ, ∀ n : ℕ, L (t ^ n) = v n := by
  let E : Polynomial F →ₗ[F] ℂ := (Polynomial.aeval t).toLinearMap
  have he : E.ker = ⊥ := LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp ht)
  let B := Polynomial.basisMonomials F
  refine ⟨(B.constr F v).comp E.leftInverse, fun n => ?_⟩
  have hn : E (B n) = t ^ n := by
    simp [B, E, Polynomial.aeval_monomial]
  rw [← hn, LinearMap.comp_apply, LinearMap.leftInverse_apply_of_inj he,
    Module.Basis.constr_basis]

private theorem map_mul_F (L : ℂ →ₗ[F] ℂ) (hx : x ∈ F) (y : ℂ) :
    L (x * y) = x * L y := L.map_smul (⟨x,hx⟩ : F) y

private theorem map_F (L : ℂ →ₗ[F] ℂ) (hx : x ∈ F) : L x = x * L 1 := by
  simpa only [mul_one] using map_mul_F L hx 1

private theorem on_products (L T : ℂ →ₗ[F] ℂ)
    (h : ∀ a ∈ S, ∀ b ∈ S, L (t ^ (a + b)) = T (t ^ a) * T (t ^ b))
    (hx : x ∈ powers F t S) (hy : y ∈ powers F t S) :
    L (x * y) = T x * T y := by
  refine Submodule.span_induction₂ (p := fun u v _ _ => L (u * v) = T u * T v)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
  · rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    rw [← pow_add]
    exact h a ha b hb
  · simp
  · simp
  · intro u v w _ _ _ hu hv
    rw [add_mul, map_add, hu, hv, map_add, add_mul]
  · intro u v w _ _ _ hv hw
    rw [mul_add, map_add, hv, hw, map_add, mul_add]
  · intro c u v _ _ huv
    rw [smul_mul_assoc, map_smul, huv, map_smul, smul_mul_assoc]
  · intro c u v _ _ huv
    rw [mul_smul_comm, map_smul, huv, map_smul, mul_smul_comm]

namespace Model
variable (m : Model F t e z)
include m

theorem log (i : ℕ) : z i ∈ logSpace := m.basis ▸ subset_span (mem_range_self i)

theorem nonzero (i : ℕ) : z i ≠ 0 := m.indep.linearIndependent.ne_zero i

theorem log_powers (hx : x ∈ logSpace) : x ∈ powers F t (range e) := by
  rw [← m.basis] at hx
  suffices span F (range z) ≤ powers F t (range e) from
    this (span_le_restrictScalars ℚ F _ hx)
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  obtain ⟨c,hc,_,he⟩ := m.coeff i
  rw [he]
  exact (powers F t (range e)).smul_mem (⟨c,hc⟩ : F)
    (subset_span ⟨e i, mem_range_self i, rfl⟩)

theorem pow_V {a : ℕ} (ha : a ∈ insert 0 (range e)) : t ^ a ∈ V F := by
  rcases ha with rfl | ⟨i,rfl⟩
  · rw [pow_zero]
    exact one_V F
  · obtain ⟨c,hc,hne,he⟩ := m.coeff i
    have hu := mul_V (F.inv_mem hc) (log_V F (m.log i))
    rwa [he, inv_mul_cancel_left₀ hne] at hu

theorem V_eq : V F = powers F t (insert 0 (range e)) := by
  apply le_antisymm
  · apply span_le.mpr
    rintro u (rfl|hu)
    · exact subset_span ⟨0,mem_insert _ _,pow_zero t⟩
    · exact span_mono (image_mono (subset_insert 0 (range e))) (m.log_powers hu)
  · apply span_le.mpr
    rintro _ ⟨a,ha,rfl⟩
    exact m.pow_V ha

theorem split (hx : x ∈ V F) : ∃ c ∈ F, x - c ∈ powers F t (range e) := by
  rw [m.V_eq, powers, image_insert_eq, pow_zero, span_insert] at hx
  obtain ⟨d,hd,u,hu,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp hd
  refine ⟨c,c.property,?_⟩
  simpa [Algebra.smul_def, powers] using hu

theorem log_zero (hx : x ∈ F) (hl : x ∈ logSpace) : x = 0 := by
  obtain ⟨L,hL⟩ := interpolate m.trans (fun n => if n = 0 then 1 else 0)
  have h1 : L 1 = 1 := by simpa using hL 0
  have hp := m.log_powers hl
  have hu : L x = 0 := by
    clear hx hl
    induction hp using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨_,⟨i,rfl⟩,rfl⟩ := hu
      exact (hL _).trans (ite_eq_right (m.pos i).ne')
    | zero => exact map_zero _
    | add _ _ _ _ h₁ h₂ => rw [map_add, h₁, h₂, add_zero]
    | smul _ _ _ h => rw [map_smul, h, smul_zero]
  rwa [map_F L hx, h1, mul_one] at hu

theorem outside (i : ℕ) : z i ∉ F := fun h => m.nonzero i (m.log_zero h (m.log i))

end Model

/-- A Sidon set lets us prescribe transformed products consistently. -/
private theorem sidon_products (h : IsSidon S) (ht : Transcendental F t)
    (T : ℂ →ₗ[F] ℂ) :
    ∃ L : ℂ →ₗ[F] ℂ, ∀ x ∈ powers F t S, ∀ y ∈ powers F t S, L (x * y) = T x * T y := by
  have aux (n : ℕ) : ∃ v : ℂ, ∀ a ∈ S, ∀ b ∈ S, a + b = n → v = T (t ^ a) * T (t ^ b) := by
    by_cases hn : ∃ c ∈ S, ∃ d ∈ S, c + d = n
    · obtain ⟨c,hc,d,hd,rfl⟩ := hn
      refine ⟨T (t ^ c) * T (t ^ d), fun a ha b hb he => ?_⟩
      rcases h a ha b hb c hc d hd he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rfl
      · exact mul_comm _ _
    · exact ⟨0,fun a ha b hb he => (hn ⟨a,ha,b,hb,he⟩).elim⟩
  choose v hv using aux
  obtain ⟨L,hL⟩ := interpolate ht v
  exact ⟨L,fun _ hx _ hy => on_products L T
    (fun a ha b hb => (hL _).trans (hv _ a ha b hb rfl)) hx hy⟩

private theorem ratio_outside (ht : Transcendental F t) {a b : ℕ} (hne : a ≠ b) :
    t ^ a / t ^ b ∉ F := by
  intro hc
  obtain ⟨L,hL⟩ := interpolate ht (fun n => if n = a then 1 else 0)
  have he := map_mul_F L hc (t ^ b)
  rw [div_mul_cancel₀ _ (pow_ne_zero _ ht.ne_zero), hL, hL] at he
  simp [hne.symm] at he

private theorem li_of_ratio (hx : x ≠ 0) (hy : y / x ∉ F) :
    LinearIndependent F ![x,y] := by
  apply LinearIndependent.pair_iff.mpr
  intro a b he
  simp only [Algebra.smul_def, IntermediateField.algebraMap_apply] at he
  obtain ⟨hb,ha⟩ := affine_zero hy b.property a.property (by
    apply mul_right_cancel₀ hx
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hx, add_comm, he, zero_mul])
  exact ⟨Subtype.ext ha,Subtype.ext hb⟩

namespace Model
variable (m : Model F t e z)
include m

/-- Theorem 13(ii). The homogeneous quadratic substitution test. -/
theorem rectangle_iff : RectangleTest F ↔ IsSidon (insert 0 (range e)) := by
  constructor
  · intro hr a ha b hb c hc d hd he
    by_cases hac : a = c
    · exact Or.inl ⟨hac,by omega⟩
    by_cases had : a = d
    · exact Or.inr ⟨had,by omega⟩
    have hne := pow_ne_zero a m.trans.ne_zero
    obtain ⟨i,j,hij⟩ := hr _ _ (li_of_ratio hne (ratio_outside m.trans (Ne.symm hac)))
      (li_one (ratio_outside m.trans (Ne.symm had)))
    exfalso
    apply hij
    have eq : t ^ c * (t ^ d / t ^ a) = t ^ b := by
      rw [← mul_div_assoc, ← pow_add, ← he, pow_add, mul_comm, mul_div_cancel_right₀ _ hne]
    fin_cases i <;> fin_cases j <;> simp [eq, mul_div_cancel₀ _ hne, m.pow_V ha, m.pow_V hb, m.pow_V hc, m.pow_V hd]
  · intro hs x y hx hy
    by_contra! hall
    rw [m.V_eq] at hall
    apply mul_ne_zero (hx.ne_zero 0) (hy.ne_zero 0)
    apply (show x 0 * y 0 ∈ (⊥ : Submodule F ℂ) → x 0 * y 0 = 0 from id)
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
    intro f _
    let A : Mat F := Matrix.of fun i j => f (x i * y j)
    have hA : A = 0 := by
      apply pencil_rigid hx hy
      intro u
      let T : ℂ →ₗ[F] ℂ := LinearMap.id + u • ((Algebra.linearMap F ℂ).comp f)
      obtain ⟨L,hL⟩ := sidon_products hs m.trans T
      have hh := congrArg L (show x 0 * y 0 * (x 1 * y 1) = x 0 * y 1 * (x 1 * y 0) by ring)
      rw [hL _ (hall _ _) _ (hall _ _), hL _ (hall _ _) _ (hall _ _)] at hh
      exact hh
    exact congrArg (fun B : Mat F => B 0 0) hA

/-- Under the sum-free hypothesis, the powers in S and S + S are disjoint.
One may act arbitrarily on the rational basis, fixing constants and killing
products of two nonconstant parts. -/
private theorem project (hs : SumFree (range e)) (T : ℂ →ₗ[ℚ] ℂ) :
    ∃ L : ℂ →ₗ[F] ℂ, L 1 = 1 ∧ (∀ x ∈ logSpace, L x = T x) ∧
      ∀ x ∈ powers F t (range e), ∀ y ∈ powers F t (range e), L (x * y) = 0 := by
  choose c hc hn he using m.coeff
  have aux (n : ℕ) : ∃ v : ℂ, (n = 0 → v = 1) ∧ (∀ i, n = e i → c i * v = T (z i)) ∧
      (n ≠ 0 → n ∉ range e → v = 0) := by
    by_cases h : n ∈ range e
    · obtain ⟨i,rfl⟩ := h
      refine ⟨T (z i) / c i, fun h => ((m.pos i).ne' h).elim, ?_,
        fun _ h => (h (mem_range_self i)).elim⟩
      intro j hij
      rw [m.inj hij, mul_div_cancel₀ _ (hn j)]
    · refine ⟨if n = 0 then 1 else 0, fun h0 => by simp [h0],
        fun i hi => (h ⟨i,hi.symm⟩).elim, fun h0 _ => by simp [h0]⟩
  choose v hv using aux
  obtain ⟨L,hL⟩ := interpolate m.trans v
  refine ⟨L, by simpa using (hL 0).trans ((hv 0).1 rfl), ?_, ?_⟩
  · intro u hu
    rw [← m.basis] at hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨i,rfl⟩ := hu
      exact (congrArg L (he i)).trans ((map_mul_F L (hc i) _).trans
        ((congrArg (c i * ·) (hL _)).trans ((hv _).2.1 i rfl)))
    | zero => rw [map_zero, map_zero]
    | add _ _ _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    | smul _ _ _ h => rw [L.map_smul_of_tower, map_smul, h]
  · intro u hu w hw
    have H (a : ℕ) (ha : a ∈ range e) (b : ℕ) (hb : b ∈ range e) :
        L (t ^ (a + b)) = (0 : ℂ →ₗ[F] ℂ) (t ^ a) * (0 : ℂ →ₗ[F] ℂ) (t ^ b) := by
      have h := hs a ha b hb
      obtain ⟨i,rfl⟩ := ha
      rw [hL, (hv _).2.2 (by have := m.pos i; omega) h]
      simp
    simpa using on_products L 0 H hu hw

private theorem projection (hs : SumFree (range e)) :
    ∃ L : ℂ →ₗ[F] ℂ, (∀ x ∈ V F, L x = x) ∧
      ∀ x ∈ powers F t (range e), ∀ y ∈ powers F t (range e), L (x * y) = 0 := by
  obtain ⟨L,h1,hl,hp⟩ := m.project hs LinearMap.id
  refine ⟨L,?_,hp⟩
  intro u hu
  induction hu using Submodule.span_induction with
  | mem u hu =>
    rcases hu with rfl | hu
    · exact h1
    · exact hl _ hu
  | zero => exact map_zero _
  | add _ _ _ _ h₁ h₂ => rw [map_add, h₁, h₂]
  | smul _ _ _ h => rw [map_smul, h]

theorem product (hs : SumFree (range e)) : ProductTest F := by
  intro u v hu hv hp
  obtain ⟨L,hL,hp'⟩ := m.projection hs
  obtain ⟨a,ha,hu'⟩ := m.split hu
  obtain ⟨b,hb,hv'⟩ := m.split hv
  have he : (u - a) * (v - b) ∈ V F := by
    rw [show (u - a) * (v - b) = u * v - a * v - b * (u - a) by ring]
    exact (V F).sub_mem ((V F).sub_mem hp (mul_V ha hv))
      (mul_V hb ((V F).sub_mem hu (mem_V ha)))
  rcases mul_eq_zero.mp ((hL _ he).symm.trans (hp' _ hu' _ hv')) with h|h
  · exact Or.inl ((sub_eq_zero.mp h).symm ▸ ha)
  · exact Or.inr ((sub_eq_zero.mp h).symm ▸ hb)

theorem three (hs : SumFree (range e)) : ThreeTest F := by
  intro x₁ x₂ y _ hx₂ _ β₁ β₂ γ α h₁ h₂ h₃
  have hp := m.product hs _ _ (affine_V β₂.property h₂) (affine_V α.property h₃)
  have he : x₂ * y * (γ * x₁ / x₂) = γ * (x₁ * y) := by field_simp
  rcases hp (he.symm ▸ mul_V γ.property (affine_V β₁.property h₁)) with ha | hb
  · exact Or.inl (sub_eq_zero.mp (m.log_zero (F.sub_mem ha β₂.property) h₂))
  · exact Or.inr ((div_eq_iff hx₂).mp
      (sub_eq_zero.mp (m.log_zero (F.sub_mem hb α.property) h₃)))

/-- Subtract the product of the two movable entries. What remains is
constant or linear in them, hence is carried by the projection. -/
private theorem projected_determinant (hs : SumFree (range e))
    {x y : Pair} {M : Mat ℂ} (hc : ∀ i j, x i * y j - M i j ∈ F)
    (hm : ∀ i j, M i j ∈ logSpace) (T : ℂ →ₗ[ℚ] ℂ) :
    let N := fun i j => T (M i j)
    let X := fun i j => x i * y j - M i j + N i j
    X 0 0 * X 1 1 - N 0 0 * N 1 1 = X 0 1 * X 1 0 - N 0 1 * N 1 0 := by
  obtain ⟨L,h1,hl,hp⟩ := m.project hs T
  have aux {a b u v : ℂ} (ha : a - u ∈ F) (hb : b - v ∈ F)
      (hu : u ∈ logSpace) (hv : v ∈ logSpace) :
      L (a * b) = (a - u + T u) * (b - v + T v) - T u * T v := by
    have hab := F.mul_mem ha hb
    rw [show a * b = (a - u) * (b - v) + (a - u) * v + (b - v) * u + u * v by ring,
      map_add, map_add, map_add, map_F L hab, h1, map_mul_F L ha, map_mul_F L hb,
      hl _ hu, hl _ hv, hp _ (m.log_powers hu) _ (m.log_powers hv)]
    ring
  exact (aux (hc 0 0) (hc 1 1) (hm 0 0) (hm 1 1)).symm.trans
    ((congrArg L (show x 0 * y 0 * (x 1 * y 1) = x 0 * y 1 * (x 1 * y 0) by ring)).trans
      (aux (hc 0 1) (hc 1 0) (hm 0 1) (hm 1 0)))

/-- The quadratic part vanishes separately. Its coefficients are rational,
so logarithmic independence transports this identity without a Sidon hypothesis. -/
theorem sharp (hs : SumFree (range e)) {M : Mat ℂ} (hd : M ∈ differences F) : M = 0 := by
  obtain ⟨x,y,hx,hy,hc,hm⟩ := hd
  change ∀ i j, M i j ∈ logSpace at hm
  have hd : singular (fun i j => M i j) := by
    have h := m.projected_determinant hs hc hm LinearMap.id
    simp only [LinearMap.id_apply, sub_add_cancel] at h
    unfold singular
    linear_combination -h
  ext i j
  change M i j ∈ (⊥ : Submodule ℚ ℂ)
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro f _
  let A : Mat ℚ := Matrix.of fun i j => f (M i j)
  have he : A = 0 := by
    apply pencil_rigid hx hy
    intro u
    let T : ℂ →ₗ[ℚ] ℂ := LinearMap.id + u • ((Algebra.linearMap ℚ ℂ).comp f)
    have hN : singular (fun i j => T (M i j)) := by
      refine Reads.singular_of (w := translate z f u) m.indep (fun a b => ?_) hd
      exact reads_span (⊥ : FieldC).algebraMap_mem (empty_subset _) (f := f)
        (fun _ h => h.elim) u (by rw [empty_union,m.basis]; exact hm a b)
    have h := m.projected_determinant hs hc hm T
    dsimp only at h
    rw [show T (M 0 0) * T (M 1 1) = T (M 0 1) * T (M 1 0) from hN] at h
    have eq (a b : Fin 2) : x a * y b - M a b + T (M a b) = pencil x y A u a b := by
      change x a * y b - M a b + (M a b + u * algebraMap ℚ ℂ (f (M a b))) = _
      rw [← add_assoc,sub_add_cancel]
      rfl
    simp only [eq] at h
    exact sub_left_inj.mp h
  exact congrArg (fun B : Mat ℚ => B i j) he

theorem five (hs : SumFree (range e)) : FiveTest F := by
  intro x y hx hy M hc hm γ α he
  have hz := m.sharp hs (M := M) ⟨x,y,hx,hy,hc,hm⟩
  subst M
  have hp (i j) : x i * y j ∈ F := by simpa using hc i j
  have hr : x 1 / x 0 ∈ F := by
    have eq : x 1 / x 0 = (x 1 * y 0) / (x 0 * y 0) := (mul_div_mul_right _ _ (hy.ne_zero 0)).symm
    rw [eq]
    exact F.div_mem (hp _ _) (hp _ _)
  have ha : (γ : ℂ) * x 1 / x 0 - α ∈ F := by
    rw [mul_div_assoc]
    exact F.sub_mem (F.mul_mem γ.property hr) α.property
  exact ⟨rfl,(div_eq_iff (hx.ne_zero 0)).mp (sub_eq_zero.mp (m.log_zero ha he))⟩

/-- A collision supplies the sole nonzero shift c in the counterexample. -/
private theorem collision (hs : ¬ SumFree (range e)) :
    ∃ (i j k : ℕ) (c : F), (c : ℂ) ≠ 0 ∧ z i * z j = c * z k := by
  unfold SumFree at hs
  push Not at hs
  obtain ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,k,hk⟩ := hs
  obtain ⟨a,ha,ha',hi⟩ := m.coeff i
  obtain ⟨b,hb,hb',hj⟩ := m.coeff j
  obtain ⟨d,hd,hd',hl⟩ := m.coeff k
  refine ⟨i,j,k,⟨a * b / d,F.div_mem (F.mul_mem ha hb) hd⟩,
    div_ne_zero (mul_ne_zero ha' hb') hd',?_⟩
  change z i * z j = a * b / d * z k
  rw [hi,hj,hl,hk,pow_add,← mul_assoc (a * b / d),div_mul_cancel₀ _ hd']
  ring

/-- The same rank-one matrix disproves each of the four sharp tests. -/
private theorem failure (hs : ¬ SumFree (range e)) :
    ¬ ProductTest F ∧ ¬ ThreeTest F ∧ differences F ≠ {0} ∧ ¬ FiveTest F := by
  obtain ⟨i,j,k,c,hc,he⟩ := m.collision hs
  have he' : z j / c * z i = z k := by
    rw [div_mul_eq_mul_div, mul_comm, he, mul_div_cancel_left₀ _ hc]
  have hdiv (a : ℕ) : z a / c ∉ F := by
    intro h
    exact m.outside a (by simpa only [div_mul_cancel₀ _ hc] using F.mul_mem h c.property)
  let x : Pair := ![(c : ℂ),z i]
  let y : Pair := ![1,z j / c]
  let M : Mat ℂ := !![0,z j; z i,z k]
  have hx : LinearIndependent ℚ x :=
    (li_of_ratio hc (hdiv i)).restrict_scalars (by
      simp only [Algebra.smul_def,mul_one]
      exact (algebraMap ℚ F).injective)
  have hy : LinearIndependent ℚ y := li_rat (fun h => hdiv j (bot_le (a := F) h))
  have hm (r s) : M r s ∈ logSpace := by
    fin_cases r <;> fin_cases s <;> simp [M,m.log]
  have hshift (r s) : x r * y s - M r s ∈ F := by
    fin_cases r <;> fin_cases s <;>
      simp [x,y,M,mul_div_cancel₀ _ hc, (mul_comm _ _).trans he']
  have hM : M ≠ 0 := fun h => m.nonzero i (congrArg (fun A : Mat ℂ => A 1 0) h)
  refine ⟨?_,?_,?_,?_⟩
  · intro hp
    have hu := hp _ _ (log_V F (m.log i)) (log_V F (m.log j))
      (he.symm ▸ mul_V c.property (log_V F (m.log k)))
    exact hu.elim (m.outside i) (m.outside j)
  · intro ht
    have hu := ht (z j / c) 1 (z i) (div_ne_zero (m.nonzero j) hc)
      one_ne_zero (m.nonzero i) 0 0 c 0
      (by simpa [he'] using m.log k) (by simpa using m.log i)
      (by simpa [mul_div_cancel₀ _ hc] using m.log j)
    simp [m.nonzero, mul_div_cancel₀ _ hc] at hu
  · intro hd
    have h : M ∈ differences F := ⟨x,y,hx,hy,hshift,hm⟩
    exact hM (show M ∈ ({0} : Set (Mat ℂ)) by rwa [← hd])
  · intro hf
    exact hM (hf x y hx hy M hshift hm c 0
      (by simpa [x,mul_div_cancel_right₀ _ hc,mul_comm (c : ℂ)] using m.log i)).1

/-- The sharp four exponentials criterion, with a nontrivial coefficient field
so that the zero matrix occurs. -/
theorem sharp_iff (hF : ⊥ < F) : differences F = {0} ↔ SumFree (range e) := by
  refine ⟨fun h => by_contra fun hs => (m.failure hs).2.2.1 h, fun hs => ?_⟩
  exact Set.eq_singleton_iff_unique_mem.mpr ⟨SharpShifts.zero_mem hF,fun _ h => m.sharp hs h⟩

theorem product_iff : ProductTest F ↔ SumFree (range e) :=
  ⟨fun h => by_contra fun hs => (m.failure hs).1 h,m.product⟩

theorem three_iff : ThreeTest F ↔ SumFree (range e) :=
  ⟨fun h => by_contra fun hs => (m.failure hs).2.1 h,m.three⟩

theorem five_iff : FiveTest F ↔ SumFree (range e) :=
  ⟨fun h => by_contra fun hs => (m.failure hs).2.2.2 h,m.five⟩

/-- Two different basis elements cannot both be rational multiples of powers
of a single parameter. Thus a model already provides a nontrivial field. -/
theorem nontrivial : ⊥ < F := by
  refine lt_of_le_not_ge bot_le ?_
  intro h
  have hi : AlgebraicIndependent F z := m.indep.mono_base h
  let w := fun n : ℕ => if n = 0 then (0 : ℂ) else z n
  have hp {a b : ℂ} (ha : Reads F z w a b) (n : ℕ) :
      Reads F z w (a ^ n) (b ^ n) := by
    induction n with
    | zero => rw [pow_zero,pow_zero]; exact Reads.const _ _ F.one_mem
    | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul ha
  choose c hc hn he using m.coeff
  have hs (i : ℕ) : Reads F z w (t ^ e i) ((c i)⁻¹ * w i) := by
    have hu := (Reads.const z w (F.inv_mem (hc i))).mul (Reads.var F z w i)
    rwa [he i, inv_mul_cancel_left₀ (hn i)] at hu
  have hpow : (t ^ e 0) ^ e 1 = (t ^ e 1) ^ e 0 := by
    rw [← pow_mul,← pow_mul,mul_comm]
  have hu := (hp (hs 0) (e 1)).equal (hp (hs 1) (e 0)) hi hpow
  simp [w, (m.pos 1).ne'] at hu
  exact pow_ne_zero _ (mul_ne_zero (inv_ne_zero (hn 1)) (m.nonzero 1)) hu.symm

/-- Theorem 13(i)–(ii) together, for the same field and the same exponents. -/
theorem criteria :
    (differences F = {0} ↔ SumFree (range e)) ∧
    (ProductTest F ↔ SumFree (range e)) ∧
    (ThreeTest F ↔ SumFree (range e)) ∧
    (FiveTest F ↔ SumFree (range e)) ∧
    (RectangleTest F ↔ IsSidon (insert 0 (range e))) :=
  ⟨m.sharp_iff m.nontrivial, m.product_iff, m.three_iff, m.five_iff, m.rectangle_iff⟩

end Model

/-- The example 1 + 5 = 3 + 3 at the end of §13. -/
theorem odd_exponents :
    SumFree (range (fun n : ℕ => 2 * n + 1)) ∧
    ¬ IsSidon (insert 0 (range (fun n : ℕ => 2 * n + 1))) := by
  constructor
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ ⟨k,hk⟩
    dsimp only at hk
    omega
  · intro h
    have hu := h 1 (Or.inr ⟨0,rfl⟩) 5 (Or.inr ⟨2,rfl⟩)
      3 (Or.inr ⟨1,rfl⟩) 3 (Or.inr ⟨1,rfl⟩) rfl
    omega

/-- A Sidon set containing zero has a sum-free positive part. -/
theorem sumFree_of_sidon (hS : 0 ∉ S) (h : IsSidon (insert 0 S)) : SumFree S := by
  intro a ha b hb hu
  rcases h a (Or.inr ha) b (Or.inr hb) (a+b) (Or.inr hu) 0 (mem_insert _ _) rfl with
    ⟨_,rfl⟩ | ⟨rfl,_⟩
  · exact hS hb
  · exact hS ha

/-- Powers of three satisfy both criteria. For any two different entries
of the enlarged set, the larger is more than twice the smaller. -/
theorem powers_of_three :
    SumFree (range (fun n : ℕ => 3 ^ n)) ∧
    IsSidon (insert 0 (range (fun n : ℕ => 3 ^ n))) := by
  let A := insert 0 (range (fun n : ℕ => 3 ^ n))
  have gap (a : ℕ) (ha : a ∈ A) (b : ℕ) (hb : b ∈ A) (hlt : a < b) : 2*a < b := by
    rcases ha with rfl | ⟨i,rfl⟩
    · omega
    rcases hb with rfl | ⟨j,rfl⟩
    · omega
    have hij : i < j := by
      by_contra! hji
      exact hlt.not_ge (Nat.pow_le_pow_right (by decide : 0 < 3) hji)
    have h := Nat.pow_le_pow_right (by decide : 0 < 3) (show i + 1 ≤ j from hij)
    rw [pow_succ] at h
    have : 0 < 3 ^ i := Nat.pow_pos (by decide)
    change 2 * 3 ^ i < 3 ^ j
    omega
  have hs : IsSidon A := by
    intro a ha b hb c hc d hd he
    have eq : max a b = max c d := by
      have hm : max a b ∈ A := (max_choice a b).elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ hb)
      have hn : max c d ∈ A := (max_choice c d).elim (fun h => h.symm ▸ hc) (fun h => h.symm ▸ hd)
      rcases lt_trichotomy (max a b) (max c d) with h|h|h
      · have := gap _ hm _ hn h
        omega
      · exact h
      · have := gap _ hn _ hm h
        omega
    omega
  exact ⟨sumFree_of_sidon (by rintro ⟨i,h⟩; exact pow_ne_zero i (by decide : (3:ℕ) ≠ 0) h) hs,hs⟩

end SharpShifts.Sidon
