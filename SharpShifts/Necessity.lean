module

public import SharpShifts.Transport

/-! Section 2, the necessary part of the classification. -/
@[expose] public section
noncomputable section
namespace SharpShifts
open IntermediateField OAI.NumberTheory.Transcendence Submodule

variable {F K : FieldC} {k : Type} [Field k] [Algebra k ℂ] {x y : Pair}

/-- An affine equation over F vanishing at a point outside F is identically zero. -/
theorem affine_zero {z a b : ℂ} (ht : z ∉ F) (ha : a ∈ F) (hb : b ∈ F)
    (he : a * z + b = 0) : a = 0 ∧ b = 0 := by
  by_cases h : a = 0
  · exact ⟨h,by simpa [h] using he⟩
  have he' : z = -b / a := (eq_div_iff h).mpr (by linear_combination he)
  exact (ht (he' ▸ F.div_mem (F.neg_mem hb) ha)).elim

theorem quadratic_of_relation {a b c : ℂ} (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F)
    (hn : a ≠ 0) (he : a * τ ^ 2 + b * τ + c = 0) : HasQuadratic F := by
  refine ⟨⟨b/a, F.div_mem hb ha⟩, ⟨c/a, F.div_mem hc ha⟩, ?_⟩
  change τ ^ 2 + b/a * τ + c/a = 0
  field_simp
  linear_combination he

/-- An independent outer product with entries in F + τk has zero τ-coefficient
or an invertible τ-coefficient matrix and degree two, provided τ is outside F. -/
theorem degree_obstruction (ht : τ ∉ F)
    (hx : LinearIndependent k x) (hy : LinearIndependent k y)
    (hk : ∀ a : k, algebraMap k ℂ a ∈ F)
    (A : Mat k) (hm : ∀ i j, x i * y j - τ * algebraMap k ℂ (A i j) ∈ F) :
    A = 0 ∨ deg F = 2 ∧ A.det ≠ 0 := by
  let f := algebraMap k ℂ
  let B : Mat ℂ := Matrix.of fun i j => x i * y j - τ * f (A i j)
  let l := B 0 0 * f (A 1 1) + f (A 0 0) * B 1 1 -
    B 0 1 * f (A 1 0) - f (A 0 1) * B 1 0
  have hB (i j) : B i j ∈ F := hm i j
  have hl : l ∈ F := F.sub_mem (F.sub_mem
    (F.add_mem (F.mul_mem (hB _ _) (hk _)) (F.mul_mem (hk _) (hB _ _)))
    (F.mul_mem (hB _ _) (hk _))) (F.mul_mem (hk _) (hB _ _))
  have hd : B.det ∈ F := by
    rw [Matrix.det_fin_two]
    exact F.sub_mem (F.mul_mem (hB _ _) (hB _ _)) (F.mul_mem (hB _ _) (hB _ _))
  have he : f A.det * τ ^ 2 + l * τ + B.det = 0 := by
    simp only [l, B, Matrix.det_fin_two, Matrix.of_apply, map_sub, map_mul]
    ring
  by_cases h : A.det = 0
  · left
    rw [h, map_zero, zero_mul, zero_add] at he
    have hz := (affine_zero ht hl hd he).1
    apply pencil_zero hx hy A h
    have h' := congrArg f h
    simp only [Matrix.det_fin_two, map_mul, map_sub, map_zero] at h'
    simp only [l, B, Matrix.of_apply] at hz
    unfold mixed
    change x 0 * y 0 * f _ + f _ * _ - _ * f _ - f _ * _ = 0
    linear_combination hz + 2 * τ * h'
  · exact Or.inr ⟨(deg_two ht).mpr (quadratic_of_relation (hk _) hl hd
      ((map_ne_zero_iff f f.injective).mpr h) he), h⟩

/-- The set E(F). The shift β is recovered as xᵢ yⱼ − Mᵢⱼ. -/
def differences (F : FieldC) : Set (Mat ℂ) :=
  {M | ∃ x y : Pair, LinearIndependent ℚ x ∧ LinearIndependent ℚ y ∧
    (∀ i j, x i * y j - M i j ∈ F) ∧ (∀ i j, Complex.exp (M i j) ∈ qbar)}

def scale (A : Mat ℚ) : Mat ℂ := Matrix.of fun i j => τ * (A i j : ℂ)

theorem scale_zero : scale 0 = 0 := by ext; simp [scale]

theorem scale_mem (A : Mat ℚ) (i j : Fin 2) : scale A i j ∈ logSpace := by
  change τ * (A i j : ℂ) ∈ logSpace
  rw [mul_comm, ← Rat.smul_def]
  exact logSpace.smul_mem _ two_pi_I_mem_logSpace

theorem necessary (h : LogIndependent K) (hF : F ≤ K) {M : Mat ℂ}
    (hM : M ∈ differences F) :
    ∃ A : Mat ℚ, M = scale A ∧ (deg F = 1 ∨ A = 0 ∨ deg F = 2 ∧ A.det ≠ 0) := by
  obtain ⟨x,y,hx,hy,hc,hm⟩ := hM
  have hall := h.rectangle hx hy (m := M) (fun i j => hF (hc i j)) hm
  choose a ha using fun i j => mem_span_singleton.mp (hall i j)
  let A : Mat ℚ := Matrix.of a
  have he : M = scale A := by
    ext i j
    rw [← ha i j, Rat.smul_def, mul_comm]
    rfl
  refine ⟨A,he,?_⟩
  by_cases ht : τ ∈ F
  · exact Or.inl (deg_one.mpr ht)
  · rw [he] at hc
    exact Or.inr (degree_obstruction ht hx hy F.algebraMap_mem A hc)

theorem roots_of_unity (h : LogIndependent K) (hF : F ≤ K) {M : Mat ℂ}
    (hM : M ∈ differences F) (i j : Fin 2) :
    ∃ n : ℕ, 0 < n ∧ Complex.exp (M i j) ^ n = 1 := by
  obtain ⟨A,rfl,_⟩ := necessary h hF hM
  refine ⟨(A i j).den, (A i j).den_pos, ?_⟩
  let q := A i j
  change Complex.exp (τ * (q : ℂ)) ^ q.den = 1
  rw [← Complex.exp_nat_mul, mul_left_comm, show (q.den : ℂ) * q = q.num by
    exact_mod_cast q.den_mul_eq_num, mul_comm, Complex.exp_int_mul, exp_tatePeriod, one_zpow]

end SharpShifts
