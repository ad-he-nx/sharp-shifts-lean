module

public import PowersOfBases
public import Rectangles
public import Continuum
public import MonomialGenerators
public import ExponentVectors
public import PowerProducts
public import TwoLogs

/-! # Sharp shifts and strong exponential tests

The degree classification and the basic tests are proved in SharpShifts.Tests
and Targets. The statements below express the remaining results in the
notation of the comparison. -/

@[expose] public noncomputable section
namespace SharpShiftTests
open IntermediateField

theorem log_product_in_field {u v : ℂ} (hu : u ∈ logarithms) (hv : v ∈ logarithms)
    (hu₀ : u ≠ 0) (hv₀ : v ≠ 0) :
    u * v ∈ K ↔ u ∈ Submodule.span ℚ ({τ} : Set ℂ) ∧ v ∈ Submodule.span ℚ ({τ} : Set ℂ) :=
  SharpShifts.Strong.product_in_field SharpShifts.tate_log_independent hu hv hu₀ hv₀

theorem complex_log_product {u v : ℂ} (hu : u ∈ logarithms) (hv : v ∈ logarithms)
    (hu₀ : u ≠ 0) (hv₀ : v ≠ 0)
    (hn : (¬ ∃ m : ℕ, 0 < m ∧ (Complex.exp u)^m = 1) ∨
          (¬ ∃ m : ℕ, 0 < m ∧ (Complex.exp v)^m = 1)) :
    AlgebraicIndependent qbar ![(Real.pi : ℂ)^2, u*v] :=
  SharpShifts.Strong.complex_product hu hv hu₀ hv₀ hn

theorem many_maximal_fields (Ω : FieldC) (hΩ : closure Ω = Ω) (hl : logarithms ⊆ Ω) :
    ∃ F : (ℕ → Bool) ↪ FieldC,
      (∀ u, qbar ≤ F u ∧ maximalIn (F u) Ω ∧ Ω = closure (extend (F u) τ) ∧
        𝓔 (F u) = {0} ∧ productTest (F u) ∧ threeExp (F u) ∧
        fiveExp (F u) ∧ ¬ strongTest (F u)) ∧
      ∀ u v, u ≠ v → closure (F u ⊔ F v) = Ω := by
  obtain ⟨F,hF,hjoin⟩ := SharpShifts.Extension.continuum_separation_in Ω hΩ hl
  refine ⟨F, fun u => ?_, hjoin⟩
  obtain ⟨hq,hm,ht,hd,hp,h₃,h₅,hr⟩ := hF u
  exact ⟨hq,hm,ht,(differences_eq _).trans hd,hp,h₃,(five_exp_iff _).mpr h₅,hr⟩

theorem intersection_rank {B : FieldC} {z : ℕ → ℂ} (hz : z 0 = τ) (hi : AlgebraicIndependent B z)
    (e : ℕ → ℕ) (A : Set (ℕ → ℕ)) :
    let H := intersectionField B z e A
    Algebra.trdeg H (adjoin H (exponentField B z e : Set ℂ)) =
      min (Module.rank ℚ (Submodule.span ℚ ((fun f i => (row e f i : ℚ)) '' A))) Cardinal.aleph0 :=
  SharpShifts.Extension.arbitrary_intersection_rank hz hi e A

theorem intersection_generators {B : FieldC} {z : ℕ → ℂ} (hz : z 0 = τ) (hi : AlgebraicIndependent B z)
    (e : ℕ → ℕ) (A : Set (ℕ → ℕ)) :
    intersectionField B z e A = closure ((adjoin B {u : ℂ | ∃ (s : Finset ℕ) (m : ℕ → ℤ),
      u = ∏ i ∈ s, (z (i+1) / τ ^ e (i+1)) ^ m i ∧
      ∀ f ∈ A, ∑ i ∈ s, m i * row e f i = 0}).restrictScalars ℚ) :=
  SharpShifts.Extension.arbitrary_intersection_generators hz hi e A

theorem logarithm_field {ι : Type} {x : ι → ℂ} (hx : LinearIndependent ℚ x)
    (he : ∀ i, IsAlgebraic ℚ (Complex.exp (x i))) {z : ℂ}
    (hz : IsAlgebraic ((adjoin qbar (Set.range x)).restrictScalars ℚ) z) :
    IsAlgebraic ℚ (Complex.exp z) ↔ z ∈ Submodule.span ℚ (Set.range x) :=
  SharpShifts.Logarithms.algebraic_exp_iff hx he hz

theorem polynomial_exp_iff {ι : Type} {x : ι → ℂ} (hx : LinearIndependent ℚ x)
    (he : ∀ i, IsAlgebraic ℚ (Complex.exp (x i))) (p : MvPolynomial ι qbar) :
    IsAlgebraic ℚ (Complex.exp (MvPolynomial.aeval x p)) ↔
      p ∈ Submodule.span ℚ (Set.range (MvPolynomial.X : ι → MvPolynomial ι qbar)) :=
  SharpShifts.Logarithms.polynomial_exp_iff hx he p

theorem monomial_independence {ι J : Type} {x : ι → ℂ} (hx : LinearIndependent ℚ x)
    (he : ∀ i, IsAlgebraic ℚ (Complex.exp (x i))) (A : J → ι →₀ ℕ) :
    AlgebraicIndependent qbar (fun j => (A j).prod (fun i n => x i ^ n)) ↔
      LinearIndependent ℚ (fun j i => (A j i : ℚ)) :=
  SharpShifts.Monomials.logarithmic_rational_criterion hx he A

theorem pi_power_product (s : Finset ℕ) (n : ℕ → ℤ) (hn : ∃ i ∈ s, n i ≠ 0) :
    Transcendental ℚ (∏ i ∈ s, Real.exp (Real.pi ^ i) ^ n i) :=
  SharpShifts.Logarithms.real_pi_power_product s n hn

theorem monomial_product {ι : Type} (x : ι → ℂ) (hx : LinearIndependent ℚ x)
    (he : ∀ i, IsAlgebraic ℚ (Complex.exp (x i)))
    (s : Finset {d : ι →₀ ℕ // 2 ≤ d.sum (fun _ n => n)})
    (n : {d : ι →₀ ℕ // 2 ≤ d.sum (fun _ k => k)} → ℤ) (hn : ∃ j ∈ s, n j ≠ 0) :
    Transcendental ℚ (∏ j ∈ s, Complex.exp (j.val.prod fun i k => x i ^ k) ^ n j) :=
  SharpShifts.Logarithms.monomial_product x hx he s n hn

end SharpShiftTests

#print axioms SharpShiftTests.sharp_four_exponentials
#print axioms SharpShiftTests.algebraic_shifts
#print axioms SharpShiftTests.rational_shifts
#print axioms SharpShiftTests.classification
#print axioms SharpShiftTests.torsion
#print axioms SharpShiftTests.power_shifts
#print axioms SharpShiftTests.corollary7
#print axioms SharpShiftTests.ordinary_four_exponentials
#print axioms SharpShiftTests.strong_four_exponentials
#print axioms SharpShiftTests.three_exponentials
#print axioms SharpShiftTests.sharp_three_exponentials
#print axioms SharpShiftTests.strong_three_exponentials
#print axioms SharpShiftTests.sharp_five_exponentials
#print axioms SharpShiftTests.exp_pi_sq
#print axioms SharpShiftTests.log_product_iff
#print axioms SharpShiftTests.log_product_in_field
#print axioms SharpShiftTests.complex_log_product
#print axioms SharpShiftTests.real_log_product
#print axioms SharpShiftTests.weak_four_exponentials
#print axioms SharpShiftTests.algebraic_powers_iff_rational
#print axioms SharpShiftTests.integer_of_prime_powers
#print axioms SharpShiftTests.exponent_criteria
#print axioms SharpShiftTests.bounded_degree
#print axioms SharpShiftTests.many_maximal_fields
#print axioms SharpShiftTests.intersection_rank
#print axioms SharpShiftTests.intersection_generators
#print axioms SharpShiftTests.nome_orbit_iff
#print axioms SharpShiftTests.nome_relations
#print axioms SharpShiftTests.nome_argument_rank
#print axioms SharpShiftTests.logarithm_field
#print axioms SharpShiftTests.polynomial_exp_iff
#print axioms SharpShiftTests.monomial_independence
#print axioms SharpShiftTests.pi_power_product
#print axioms SharpShiftTests.monomial_product
