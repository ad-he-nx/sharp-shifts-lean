module

public import SharpShifts.Periods
public import Mathlib.FieldTheory.RatFunc.IntermediateField

/-! The exact degree after adjoining τ^m, for all positive m. -/
@[expose] public section
noncomputable section
namespace SharpShifts
open IntermediateField Polynomial
open scoped IntermediateField Polynomial IntermediateField.algebraAdjoinAdjoin

private theorem universal_irreducible (k : Type) [Field k] (m : ℕ) :
    Irreducible (X ^ m - C X : k[X][X]) := by
  have he : (X ^ m - C X : k[X][X]) =
      Bivariate.swap (C (-1) * X + C (X ^ m)) := by
    rw [map_add, map_mul, map_neg, map_one, map_neg, map_one, Bivariate.swap_Y,
      map_pow, map_pow, Bivariate.swap_X]
    ring
  rw [he, MulEquiv.irreducible_iff]
  exact irreducible_C_mul_X_add_C (neg_ne_zero.mpr one_ne_zero)
    (isUnit_neg_one.isRelPrime_left)

theorem irreducible_power {k : Type} [Field k] [Algebra k ℂ] {z : ℂ}
    (ht : Transcendental k z) {m : ℕ} (hm : 0 < m) :
    Irreducible (X ^ m - C (AdjoinSimple.gen k z)) := by
  let e := algEquivOfTranscendental k z ht
  let a : Algebra.adjoin k ({z} : Set ℂ) := ⟨z,Algebra.self_mem_adjoin_singleton k z⟩
  have hi : Irreducible (X ^ m - C a) := by
    have e' : mapEquiv e.toRingEquiv (X ^ m - C X : k[X][X]) = X ^ m - C a := by
      simp only [mapEquiv_apply, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C,
        AlgEquiv.toRingEquiv_toRingHom, RingHom.coe_coe, e, algEquivOfTranscendental_coe, aeval_X]
      rfl
    rw [← e', MulEquiv.irreducible_iff]
    exact universal_irreducible k m
  let := ht.uniqueFactorizationMonoid_adjoin
  have hu := (monic_X_pow_sub_C a hm.ne').irreducible_iff_irreducible_map_fraction_map
    (K := adjoin k {z}) |>.mp hi
  rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C] at hu
  exact hu

theorem degree_power {F : FieldC} (ht : Transcendental F τ) {m : ℕ} (hm : 0 < m) :
    deg (F.adjoinSet {τ ^ m}) = (m : Cardinal) := by
  let L := adjoin F {τ ^ m}
  let p : Polynomial L := X ^ m - C (AdjoinSimple.gen F (τ ^ m))
  have he : aeval τ p = 0 := by
    unfold p
    rw [aeval_sub, map_pow, aeval_X, aeval_C]
    exact sub_self _
  have hmon : p.Monic := monic_X_pow_sub_C _ hm.ne'
  have hint : IsIntegral L τ := ⟨p,hmon,he⟩
  have hi : Irreducible p := irreducible_power (ht.pow hm) hm
  let := adjoin.finiteDimensional hint
  change Module.rank L (adjoin L {τ}) = _
  rw [← Module.finrank_eq_rank, adjoin.finrank hint,
    ← minpoly.eq_of_irreducible_of_monic hi he hmon]
  exact congrArg Nat.cast (natDegree_X_pow_sub_C (r := AdjoinSimple.gen F (τ ^ m)))

theorem PeriodData.degree_power {d : PeriodData} {l : LogBasis} {b : d.Bases}
    (h : PeriodData.PeriodTheorem l b) {m : ℕ} (hm : 0 < m) :
    deg (d.normalized.adjoinSet {τ ^ m}) = (m : Cardinal) :=
  SharpShifts.degree_power (d.normalized_trans l b h) hm

end SharpShifts
