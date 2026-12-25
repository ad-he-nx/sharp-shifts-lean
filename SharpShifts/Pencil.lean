module

public import Mathlib.Analysis.Complex.IsIntegral
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases

/-! A rank-one pencil with coefficients in a smaller field. -/
@[expose] public section
noncomputable section
namespace SharpShifts

abbrev Pair := Fin 2 → ℂ
abbrev Mat (k : Type) := Matrix (Fin 2) (Fin 2) k

variable {k : Type} [Field k] [Algebra k ℂ] {x y : Pair}

theorem independent_cross (hx : LinearIndependent k x) {a b : k}
    (h : algebraMap k ℂ a * x 1 - algebraMap k ℂ b * x 0 = 0) : a = 0 ∧ b = 0 := by
  have he : ∑ i, (![(-b), a] : Fin 2 → k) i • x i = 0 := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Algebra.smul_def, map_neg]
    linear_combination h
  have h0 := Fintype.linearIndependent_iff.mp hx _ he
  exact ⟨h0 1, neg_eq_zero.mp (h0 0)⟩

/-- Linear term of det(x yᵀ + t A), in the ambient field. -/
def mixed (x y : Pair) (A : Mat k) : ℂ :=
  x 0 * y 0 * algebraMap k ℂ (A 1 1) + algebraMap k ℂ (A 0 0) * (x 1 * y 1)
    - x 0 * y 1 * algebraMap k ℂ (A 1 0) - algebraMap k ℂ (A 0 1) * (x 1 * y 0)

/-- If both nonconstant coefficients vanish, then A vanishes. No factorization
of singular matrices or choice of a nonzero pivot is needed. -/
theorem pencil_zero (hx : LinearIndependent k x) (hy : LinearIndependent k y)
    (A : Mat k) (hd : A.det = 0) (hm : mixed x y A = 0) : A = 0 := by
  let f := algebraMap k ℂ
  let u := f (A 1 1) * y 0 - f (A 1 0) * y 1
  let v := f (A 0 0) * y 1 - f (A 0 1) * y 0
  have hl : x 0 * u + x 1 * v = 0 := by
    dsimp [u, v, f]
    unfold mixed at hm
    linear_combination hm
  have he := congrArg f hd
  rw [Matrix.det_fin_two, map_sub, map_mul, map_mul, map_zero] at he
  by_cases hv : v = 0
  · have hu : u = 0 := (mul_eq_zero.mp (by simpa [hv] using hl : x 0 * u = 0)).resolve_left
      (hx.ne_zero 0)
    obtain ⟨ha,hb⟩ := independent_cross hy (a := A 0 0) (b := A 0 1) hv
    obtain ⟨hc,hd'⟩ := independent_cross hy (a := A 1 0) (b := A 1 1) (by
      change f _ * _ - f _ * _ = 0
      unfold u at hu
      linear_combination -hu)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha,hb,hc,hd']
  · have ha : (f (A 0 0) * x 1 - f (A 1 0) * x 0) * v = 0 := by
      unfold u v at hl
      unfold v
      linear_combination f (A 0 0) * hl - x 0 * y 0 * he
    have hb : (f (A 0 1) * x 1 - f (A 1 1) * x 0) * v = 0 := by
      unfold u v at hl
      unfold v
      linear_combination f (A 0 1) * hl - x 0 * y 1 * he
    have h1 := (independent_cross hx (a := A 0 0) (b := A 1 0)
      ((mul_eq_zero.mp ha).resolve_right hv)).1
    have h2 := (independent_cross hx (a := A 0 1) (b := A 1 1)
      ((mul_eq_zero.mp hb).resolve_right hv)).1
    exact (hv (by simp [v, h1, h2])).elim

def singular (m : Fin 2 → Fin 2 → ℂ) : Prop :=
  m 0 0 * m 1 1 = m 0 1 * m 1 0

def pencil (x y : Pair) (A : Mat k) (t : ℂ) (i j : Fin 2) : ℂ :=
  x i * y j + t * algebraMap k ℂ (A i j)

theorem pencil_eq (x y : Pair) (A : Mat k) (t : ℂ) :
    singular (pencil x y A t) ↔
      t * mixed x y A + t ^ 2 * algebraMap k ℂ A.det = 0 := by
  simp only [singular, pencil, mixed, Matrix.det_fin_two, map_sub, map_mul]
  rw [← sub_eq_zero]
  constructor <;> intro h <;> linear_combination h

theorem pencil_rigid (hx : LinearIndependent k x) (hy : LinearIndependent k y)
    (A : Mat k) (h : ∀ t : ℂ, singular (pencil x y A t)) : A = 0 := by
  have hp := (pencil_eq x y A 1).mp (h 1)
  have hn := (pencil_eq x y A (-1)).mp (h (-1))
  apply pencil_zero hx hy
  · apply (algebraMap k ℂ).injective
    rw [map_zero]
    linear_combination (hp + hn) / 2
  · linear_combination (hp - hn) / 2

end SharpShifts
