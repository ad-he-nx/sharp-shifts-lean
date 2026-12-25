module

public import SharpShifts.Powers

/-! Specialization to fields algebraic over the field of the Tate period. -/
@[expose] public section
noncomputable section
namespace SharpShifts
open IntermediateField OAI.NumberTheory.Transcendence
open scoped ComplexConjugate

/-- All complex numbers algebraic over ℚ̄(2πi). -/
def tateField : FieldC := (qbar.adjoinSet {τ}).acl

theorem qbar_le_tate : qbar ≤ tateField := (le_adjoinSet _ _).trans (le_acl _)

theorem tau_tate : τ ∈ tateField := le_acl _ (tau_adjoin _)

theorem i_not_rat : Complex.I ∉ (⊥ : FieldC) := by
  intro hi
  obtain ⟨q,hq⟩ := mem_bot.mp hi
  have he : conj Complex.I = Complex.I := by rw [← hq]; simp
  rw [Complex.conj_I] at he
  exact Complex.I_ne_zero (neg_eq_self.mp he)

theorem qbar_nontrivial : ⊥ < qbar :=
  lt_iff_le_not_ge.mpr ⟨bot_le, (fun h => i_not_rat (h (show Complex.I ∈ qbar from
    Complex.isIntegral_I ℚ)))⟩

theorem deg_gt_two_iff {F : FieldC} : 2 < deg F ↔ deg F ≠ 1 ∧ deg F ≠ 2 := by
  constructor
  · intro h
    exact ⟨((show (1 : Cardinal) < 2 by exact_mod_cast (by decide : (1 : ℕ) < 2)).trans h).ne', h.ne'⟩
  · rintro ⟨h1,h2⟩
    have hpos : 1 ≤ deg F := Cardinal.one_le_iff_ne_zero.mpr rank_pos.ne'
    apply lt_of_le_of_ne _ h2.symm
    by_contra! h
    have hle : deg F ≤ 1 := by
      simpa using (Cardinal.lt_natCast_add_one_iff (n := 1) (c := deg F)).mp
        (by simpa only [Nat.cast_one, one_add_one_eq_two] using h)
    exact h1 (le_antisymm hle hpos)

theorem classify_gt_two {K F : FieldC} (h : LogIndependent K) (hF : F ≤ K)
    (hne : ⊥ < F) (hd : 2 < deg F) : differences F = {0} := by
  obtain ⟨h1,h2⟩ := deg_gt_two_iff.mp hd
  rw [classify h hF hne]
  simp [classification,h1,h2]

theorem exact_products {K F : FieldC} (h : LogIndependent K) (hF : F ≤ K)
    (hd : 2 < deg F) {x y : Pair} (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
    (β : Mat ℂ) (hb : ∀ i j, β i j ∈ F)
    (he : ∀ i j, IsAlgebraic ℚ (Complex.exp (x i * y j - β i j))) :
    ∀ i j, x i * y j = β i j := by
  let M : Mat ℂ := Matrix.of fun i j => x i * y j - β i j
  have hm : M ∈ differences F :=
    ⟨x,y,hx,hy,fun i j => by simpa [M] using hb i j,
      fun i j => mem_algebraicClosure_iff.mpr (he i j)⟩
  obtain ⟨h1,h2⟩ := deg_gt_two_iff.mp hd
  exact fun i j => sub_eq_zero.mp (congrArg (fun A : Mat ℂ => A i j) (exact_shifts h hF h1 h2 hm))

section
variable (h : Exponential.LogAI.{0})
include h

theorem tate_log_independent_of : LogIndependent tateField := by
  obtain ⟨l⟩ := LogBasis.exists_basis
  exact l.over tau_tate (ai_acl_iff.mpr (l.from_logAI h).2)

theorem tau_transcendental_of : Transcendental qbar τ := by
  obtain ⟨l⟩ := LogBasis.exists_basis
  exact (l.from_logAI h).1

theorem sharp_algebraic_of {x y : Pair} (hx : LinearIndependent ℚ x)
    (hy : LinearIndependent ℚ y) (β : Mat ℂ)
    (hb : ∀ i j, IsAlgebraic ℚ (β i j))
    (he : ∀ i j, IsAlgebraic ℚ (Complex.exp (x i * y j - β i j))) :
    ∀ i j, x i * y j = β i j :=
  exact_products (tate_log_independent_of h) qbar_le_tate
    (deg_gt_two_iff.mpr (deg_neither (tau_transcendental_of h))) hx hy β
    (fun i j => mem_algebraicClosure_iff.mpr (hb i j)) he

end
end SharpShifts
