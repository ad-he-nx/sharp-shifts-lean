module

public import OAI.NumberTheory.Transcendence.Shared.TatePeriod
public import OAI.NumberTheory.Transcendence.Fields.Option
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Tactic.LinearCombination

/-! The three possible degree regimes for the Tate period. -/

@[expose] public section
noncomputable section
namespace SharpShifts
open IntermediateField OAI.NumberTheory.Transcendence
open scoped ComplexConjugate

abbrev FieldC := IntermediateField ℚ ℂ
abbrev τ := tatePeriod

/-- Cardinal-valued so that a transcendental period has infinite degree. -/
def deg (F : FieldC) : Cardinal := Module.rank F (adjoin F {τ})

theorem deg_one {F : FieldC} : deg F = 1 ↔ τ ∈ F := by
  rw [deg, rank_adjoin_simple_eq_one_iff, mem_bot]
  exact ⟨fun ⟨a, e⟩ => e ▸ a.property, fun h => ⟨⟨τ,h⟩,rfl⟩⟩

theorem tau_not_rat : τ ∉ (⊥ : FieldC) := by
  intro h
  obtain ⟨a, ha⟩ := mem_bot.mp h
  have hc : conj τ = τ := by rw [← ha]; simp
  rw [conj_tatePeriod] at hc
  exact tatePeriod_ne_zero (neg_eq_self.mp hc)

/-- Includes the degenerate degree-one case. -/
def HasQuadratic (F : FieldC) : Prop :=
  ∃ b c : F, τ ^ 2 + (b : ℂ) * τ + (c : ℂ) = 0

open Polynomial in
theorem deg_two {F : FieldC} (ht : τ ∉ F) : deg F = 2 ↔ HasQuadratic F := by
  rw [deg, Module.rank_eq_ofNat_iff_finrank_eq_ofNat 2]
  constructor
  · intro h
    let := FiniteDimensional.of_finrank_pos (show 0 < Module.finrank F (adjoin F {τ}) by rw [h]; decide)
    have hi : IsIntegral F τ :=
      (IsIntegral.of_finite F (AdjoinSimple.gen F τ)).map (adjoin F {τ}).val
    rw [adjoin.finrank hi] at h
    refine ⟨(minpoly F τ).coeff 1, (minpoly F τ).coeff 0, ?_⟩
    have hc : (minpoly F τ).coeff 2 = 1 := h ▸ (minpoly.monic hi).coeff_natDegree
    have he := minpoly.aeval F τ
    rw [aeval_eq_sum_range, h] at he
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hc,
      pow_zero, pow_one, Algebra.smul_def, OneMemClass.coe_one, IntermediateField.algebraMap_apply, mul_one] at he
    linear_combination he
  · rintro ⟨b, c, e⟩
    let p : F[X] := C 1 * X ^ 2 + C b * X + C c
    have hd : p.natDegree = 2 := natDegree_quadratic one_ne_zero
    have hn : p ≠ 0 := by intro h; simp [h] at hd
    have hp : aeval τ p = 0 := by simpa [p] using e
    have hi := (show IsAlgebraic F τ from ⟨p,hn,hp⟩).isIntegral
    rw [adjoin.finrank hi]
    refine le_antisymm ((natDegree_le_of_dvd (minpoly.dvd F τ hp) hn).trans hd.le)
      ((minpoly.two_le_natDegree_iff hi).mpr ?_)
    rintro ⟨a, ha⟩
    exact ht (ha ▸ a.property)

theorem deg_neither {F : FieldC} (ht : Transcendental F τ) :
    deg F ≠ 1 ∧ deg F ≠ 2 := by
  have h : τ ∉ F := fun hm => ht (isAlgebraic_algebraMap (⟨τ,hm⟩ : F))
  refine ⟨mt deg_one.mp h, fun h2 => ?_⟩
  have hf := (Module.rank_eq_ofNat_iff_finrank_eq_ofNat 2).mp h2
  let := FiniteDimensional.of_finrank_pos (show 0 < Module.finrank F (adjoin F {τ}) by rw [hf]; decide)
  exact ht ((IsIntegral.of_finite F (AdjoinSimple.gen F τ)).map (adjoin F {τ}).val).isAlgebraic

end SharpShifts
