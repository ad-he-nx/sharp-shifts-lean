module

public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.Algebra.CharP.IntermediateField
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-! # Sharp shifts and strong exponential tests

The coefficient field K is the relative algebraic closure of ℚ̄(2πi).
The one-parameter construction applies to any algebraically closed
subfield of ℂ containing all logarithms of nonzero algebraic numbers.
-/

@[expose] public noncomputable section
namespace SharpShiftTests
open IntermediateField

/-- Subfields of the complex numbers. -/
abbrev FieldC := IntermediateField ℚ ℂ
/-- Two by two matrices. -/
abbrev Mat (k : Type) := Matrix (Fin 2) (Fin 2) k
/-- The algebraic numbers in ℂ. -/
abbrev qbar : FieldC := algebraicClosure ℚ ℂ
/-- The period 2πi. -/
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

/-- Multiply every matrix entry by 2πi. -/
def scale (A : Mat ℚ) : Mat ℂ := Matrix.of fun i j => τ * (A i j : ℂ)
/-- The three alternatives in equation (2). -/
def casesAt (d : Cardinal.{0}) : Set (Mat ℂ) :=
  if d = 1 then Set.range scale
  else if d = 2 then {0} ∪ scale '' {A | A.det ≠ 0}
  else {0}

/-- The F-linear span of 1 and all logarithms of algebraic numbers. -/
def V (F : FieldC) : Submodule F ℂ :=
  Submodule.span F (insert 1 {z : ℂ | Complex.exp z ∈ qbar})

/-- The sharp three exponentials assertion for shifts and coefficients in F. -/
def threeExp (F : FieldC) : Prop :=
  ∀ x₁ x₂ y : ℂ, x₁ ≠ 0 → x₂ ≠ 0 → y ≠ 0 → ∀ β₁ β₂ γ α : F,
    Complex.exp (x₁ * y - β₁) ∈ qbar →
    Complex.exp (x₂ * y - β₂) ∈ qbar →
    Complex.exp ((γ : ℂ) * x₁ / x₂ - α) ∈ qbar →
    x₂ * y = β₂ ∨ (γ : ℂ) * x₁ = α * x₂

/-- The sharp five exponentials assertion over F. -/
def fiveExp (F : FieldC) : Prop :=
  ∀ x y : Fin 2 → ℂ, LinearIndependent ℚ x → LinearIndependent ℚ y →
    ∀ β : Matrix (Fin 2) (Fin 2) F,
    (∀ i j, Complex.exp (x i * y j - β i j) ∈ qbar) →
    ∀ γ α : F, Complex.exp ((γ : ℂ) * x 1 / x 0 - α) ∈ qbar →
    (∀ i j, x i * y j = β i j) ∧ (γ : ℂ) * x 1 = α * x 0

/-- Relative algebraic closure inside ℂ. -/
def closure (F : FieldC) : FieldC := (algebraicClosure F ℂ).restrictScalars ℚ
/-- Maximal among proper algebraically closed subfields of Ω. -/
def maximalIn (F Ω : FieldC) : Prop :=
  closure F = F ∧ F < Ω ∧ ∀ K : FieldC, F < K → K ≤ Ω → closure K = K → K = Ω

/-- All logarithms of nonzero algebraic numbers, with all branches allowed. -/
def logarithms : Set ℂ := {x : ℂ | Complex.exp x ∈ qbar}
/-- A product in the affine logarithm span must have a factor in F if both factors lie in the span. -/
def productTest (F : FieldC) : Prop :=
  ∀ u v : ℂ, u ∈ V F → v ∈ V F → u * v ∈ V F → u ∈ F ∨ v ∈ F
/-- The strong four exponentials assertion over F. -/
def strongTest (F : FieldC) : Prop :=
  ∀ x y : Fin 2 → ℂ, LinearIndependent F x → LinearIndependent F y →
    ∃ i j, x i * y j ∉ V F

/-- A sum of two elements of S cannot belong to S. Repetitions are allowed. -/
def sumFree (S : Set ℕ) : Prop := ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S
/-- Equality of sums determines the unordered pair, with repetitions allowed. -/
def sidon (A : Set ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a + b = c + d →
    (a = c ∧ b = d) ∨ (a = d ∧ b = c)
/-- The relative algebraic closure of B(c₁,c₂,…), where cᵢ = zᵢ / τ^(eᵢ). -/
def exponentField (B : FieldC) (z : ℕ → ℂ) (e : ℕ → ℕ) : FieldC :=
  closure ((IntermediateField.adjoin B
    (Set.range (fun n : ℕ => z (n+1) / τ ^ e (n+1)))).restrictScalars ℚ)
/-- The intersection of the reference field with the fields indexed by A. -/
def intersectionField (B : FieldC) (z : ℕ → ℂ) (e : ℕ → ℕ) (A : Set (ℕ → ℕ)) : FieldC :=
  exponentField B z e ⊓ (⨅ f ∈ A, exponentField B z f)
/-- Differences of positive-index exponents, starting at index one. -/
def row (e f : ℕ → ℕ) (i : ℕ) : ℤ := (e (i+1) : ℤ) - (f (i+1) : ℤ)

/-- A nonzero algebraic nome in the open unit disk. -/
def Nome (q : ℂ) : Prop := q ∈ qbar ∧ q ≠ 0 ∧ ‖q‖ < 1
/-- Rational fractional linear equivalence with positive determinant. -/
def Orbit (z w : ℂ) : Prop :=
  ∃ a b c d : ℚ, 0 < a*d-b*c ∧ (c : ℂ)*z + d ≠ 0 ∧
    w = ((a : ℂ)*z + b) / ((c : ℂ)*z + d)
/-- Multiplicative dependence of two non-torsion nomes. -/
def Dependent (q r : ℂ) : Prop :=
  ∃ a b : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ q ^ a = r ^ b
/-- Logarithm modulo rational multiples of the Tate period. -/
def nomeClass (q : ℂ) : ℂ ⧸ Submodule.span ℚ ({τ} : Set ℂ) :=
  (Submodule.span ℚ ({τ} : Set ℂ)).mkQ (Complex.log q)
/-- Multiplicative rank modulo roots of unity, using logarithm classes. -/
def nomeRank {n : ℕ} (q : Fin n → ℂ) : Cardinal :=
  Module.rank ℚ (Submodule.span ℚ (Set.range (nomeClass ∘ q)))

/-! ## Sharp shifts and the degree classification -/

theorem sharp_four_exponentials {x y : Fin 2 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
    (β : Mat ℂ) (hb : ∀ i j, IsAlgebraic ℚ (β i j))
    (he : ∀ i j, IsAlgebraic ℚ (Complex.exp (x i * y j - β i j))) :
    ∀ i j, x i * y j = β i j := by sorry

theorem algebraic_shifts : 𝓔 qbar = {0} := by sorry

theorem rational_shifts : 𝓔 ⊥ = ∅ := by sorry

theorem classification {F : FieldC} (hne : ⊥ < F) (hle : F ≤ K) :
    𝓔 F = casesAt (degree F) := by sorry

theorem torsion {F : FieldC} (hle : F ≤ K) {M : Mat ℂ} (hM : M ∈ 𝓔 F)
    (i j : Fin 2) : ∃ n : ℕ, 0 < n ∧ Complex.exp (M i j) ^ n = 1 := by sorry

theorem power_shifts {F : FieldC} (h : F ≤ qbar) {m : ℕ} (hm : 0 < m) :
    degree (extend F (τ ^ m)) = m ∧ 𝓔 (extend F (τ ^ m)) = casesAt m := by sorry

theorem corollary7 {F : FieldC} (hle : F ≤ K) :
    ((∀ u v : ℂ, u ∈ V F → v ∈ V F → u * v ∈ V F → u ∈ F ∨ v ∈ F) ↔ degree F ≠ 2) ∧
    ((∀ x y : Fin 2 → ℂ, LinearIndependent F x → LinearIndependent F y →
      ∃ i j, x i * y j ∉ V F) ↔ degree F ≠ 2) ∧
    (threeExp F ↔ 2 < degree F) ∧ (fiveExp F ↔ 2 < degree F) := by sorry

/-! ## Three, four and five exponentials -/

theorem ordinary_four_exponentials {x y : Fin 2 → ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y) :
    ∃ i j, Transcendental ℚ (Complex.exp (x i * y j)) := by sorry

theorem strong_four_exponentials {x y : Fin 2 → ℂ} (hx : LinearIndependent qbar x)
    (hy : LinearIndependent qbar y) : ∃ i j, x i * y j ∉ V qbar := by sorry

theorem three_exponentials {x₁ x₂ y γ : ℂ} (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hy : y ≠ 0)
    (hγ : IsAlgebraic ℚ γ) (hγ₀ : γ ≠ 0) :
    Transcendental ℚ (Complex.exp (x₁ * y)) ∨
    Transcendental ℚ (Complex.exp (x₂ * y)) ∨
    Transcendental ℚ (Complex.exp (γ * x₁ / x₂)) := by sorry

theorem sharp_three_exponentials {x₁ x₂ y β₁ β₂ γ α : ℂ}
    (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hy : y ≠ 0)
    (hβ₁ : IsAlgebraic ℚ β₁) (hβ₂ : IsAlgebraic ℚ β₂)
    (hγ : IsAlgebraic ℚ γ) (hα : IsAlgebraic ℚ α)
    (h₁ : IsAlgebraic ℚ (Complex.exp (x₁ * y - β₁)))
    (h₂ : IsAlgebraic ℚ (Complex.exp (x₂ * y - β₂)))
    (h₃ : IsAlgebraic ℚ (Complex.exp (γ * x₁ / x₂ - α))) :
    x₂ * y = β₂ ∨ γ * x₁ = α * x₂ := by sorry

theorem strong_three_exponentials {x₁ x₂ y : ℂ} (hx₂ : x₂ ≠ 0)
    (hu : Transcendental ℚ (x₂ * y)) (hv : Transcendental ℚ (x₁ / x₂)) :
    x₁ * y ∉ V qbar ∨ x₂ * y ∉ V qbar ∨ x₁ / x₂ ∉ V qbar := by sorry

theorem sharp_five_exponentials {x y : Fin 2 → ℂ} {γ α : ℂ}
    (hx : LinearIndependent ℚ x) (hy : LinearIndependent ℚ y)
    (β : Mat ℂ) (hb : ∀ i j, IsAlgebraic ℚ (β i j))
    (hγ : IsAlgebraic ℚ γ) (hα : IsAlgebraic ℚ α)
    (he : ∀ i j, IsAlgebraic ℚ (Complex.exp (x i * y j - β i j)))
    (h₅ : IsAlgebraic ℚ (Complex.exp (γ * x 1 / x 0 - α))) :
    (∀ i j, x i * y j = β i j) ∧ γ * x 1 = α * x 0 := by sorry

theorem exp_pi_sq : Transcendental ℚ (Real.exp (Real.pi ^ 2)) := by sorry

/-! ## Products of logarithms and common real exponents -/

theorem log_product_iff {u v : ℂ} (hu : u ∈ logarithms) (hv : v ∈ logarithms) :
    u * v ∈ V K ↔ u ∈ Submodule.span ℚ ({τ} : Set ℂ) ∨ v ∈ Submodule.span ℚ ({τ} : Set ℂ) := by sorry

theorem log_product_in_field {u v : ℂ} (hu : u ∈ logarithms) (hv : v ∈ logarithms)
    (hu₀ : u ≠ 0) (hv₀ : v ≠ 0) :
    u * v ∈ K ↔ u ∈ Submodule.span ℚ ({τ} : Set ℂ) ∧ v ∈ Submodule.span ℚ ({τ} : Set ℂ) := by sorry

theorem complex_log_product {u v : ℂ} (hu : u ∈ logarithms) (hv : v ∈ logarithms)
    (hu₀ : u ≠ 0) (hv₀ : v ≠ 0)
    (hn : (¬ ∃ m : ℕ, 0 < m ∧ (Complex.exp u)^m = 1) ∨
          (¬ ∃ m : ℕ, 0 < m ∧ (Complex.exp v)^m = 1)) :
    AlgebraicIndependent qbar ![(Real.pi : ℂ)^2, u*v] := by sorry

theorem real_log_product {a b : ℝ} (ha : 0 < a) (ha₁ : a ≠ 1) (ha' : IsAlgebraic ℚ a)
    (hb : 0 < b) (hb₁ : b ≠ 1) (hb' : IsAlgebraic ℚ b) :
    Transcendental K ((Real.log a : ℂ) * (Real.log b : ℂ)) ∧
    LinearIndependent K ![(Real.pi : ℂ) ^ 2, (Real.log a : ℂ) * (Real.log b : ℂ)] ∧
    AlgebraicIndependent qbar ![(Real.pi : ℂ) ^ 2, (Real.log a : ℂ) * (Real.log b : ℂ)] := by sorry

theorem weak_four_exponentials {a b : ℝ} (ha : 0 < a) (ha₁ : a ≠ 1) (ha' : IsAlgebraic ℚ a)
    (hb : 0 < b) (hb₁ : b ≠ 1) (hb' : IsAlgebraic ℚ b) :
    LinearIndependent ℚ ![Real.pi ^ 2, Real.log a * Real.log b] := by sorry

theorem algebraic_powers_iff_rational {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ha' : IsAlgebraic ℚ a) (hb' : IsAlgebraic ℚ b)
    (hli : LinearIndependent ℚ ![Real.log a, Real.log b]) :
    IsAlgebraic ℚ (a ^ t) ∧ IsAlgebraic ℚ (b ^ t) ↔ ∃ r : ℚ, t = r := by sorry

theorem integer_of_prime_powers {p q : ℕ} {t : ℝ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpt : ∃ y : ℚ, (p : ℝ) ^ t = y) (hqt : IsAlgebraic ℚ ((q : ℝ) ^ t)) :
    ∃ k : ℤ, t = k := by sorry

/-! ## Maximal subfields and their intersections -/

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
          (strongTest F ↔ sidon (insert 0 (Set.range e))) := by sorry

theorem bounded_degree (Ω : FieldC) (hΩ : closure Ω = Ω) (hl : logarithms ⊆ Ω) :
    ∃ z : ℕ → ℂ, z 0 = τ ∧ LinearIndependent ℚ z ∧
      (Submodule.span ℚ (Set.range z) : Set ℂ) = logarithms ∧
      ∀ h : ℕ, 1 ≤ h → ∃ F : FieldC, qbar ≤ F ∧ maximalIn F Ω ∧ Ω = closure (extend F τ) ∧
        (∀ p : MvPolynomial ℕ F, p.totalDegree ≤ h → MvPolynomial.aeval z p = 0 → p = 0) ∧
        (∀ L : FieldC, F < L → L ≤ Ω → ¬ LinearIndependent L z) := by sorry

theorem many_maximal_fields (Ω : FieldC) (hΩ : closure Ω = Ω) (hl : logarithms ⊆ Ω) :
    ∃ F : (ℕ → Bool) ↪ FieldC,
      (∀ u, qbar ≤ F u ∧ maximalIn (F u) Ω ∧ Ω = closure (extend (F u) τ) ∧
        𝓔 (F u) = {0} ∧ productTest (F u) ∧ threeExp (F u) ∧
        fiveExp (F u) ∧ ¬ strongTest (F u)) ∧
      ∀ u v, u ≠ v → closure (F u ⊔ F v) = Ω := by sorry

theorem intersection_rank {B : FieldC} {z : ℕ → ℂ} (hz : z 0 = τ) (hi : AlgebraicIndependent B z)
    (e : ℕ → ℕ) (A : Set (ℕ → ℕ)) :
    let H := intersectionField B z e A
    Algebra.trdeg H (adjoin H (exponentField B z e : Set ℂ)) =
      min (Module.rank ℚ (Submodule.span ℚ ((fun f i => (row e f i : ℚ)) '' A))) Cardinal.aleph0 := by sorry

theorem intersection_generators {B : FieldC} {z : ℕ → ℂ} (hz : z 0 = τ) (hi : AlgebraicIndependent B z)
    (e : ℕ → ℕ) (A : Set (ℕ → ℕ)) :
    intersectionField B z e A = closure ((adjoin B {u : ℂ | ∃ (s : Finset ℕ) (m : ℕ → ℤ),
      u = ∏ i ∈ s, (z (i+1) / τ ^ e (i+1)) ^ m i ∧
      ∀ f ∈ A, ∑ i ∈ s, m i * row e f i = 0}).restrictScalars ℚ) := by sorry

/-! ## Algebraic nomes -/

theorem nome_orbit_iff {q r x y : ℂ} (hq : Nome q) (hr : Nome r)
    (hx : Complex.exp x = q) (hy : Complex.exp y = r) :
    Orbit (x / τ) (y / τ) ↔ Dependent q r := by sorry

theorem nome_relations {n : ℕ} (q : Fin n → ℂ) (hq : ∀ i, Nome (q i)) (a : Fin n → ℤ) :
    (∑ i, a i • nomeClass (q i)) = 0 ↔
      ∃ k : ℕ, 0 < k ∧ (∏ i, q i ^ a i) ^ k = 1 := by sorry

theorem nome_argument_rank {n : ℕ} (q x : Fin n → ℂ) (hq : ∀ i, Nome (q i))
    (hx : ∀ i, Complex.exp (x i) = q i) :
    Algebra.trdeg K (adjoin K (Set.range (fun i => x i / τ))) = nomeRank q := by sorry

/-! ## Polynomials and monomials in logarithms -/

theorem logarithm_field {ι : Type} {x : ι → ℂ} (hx : LinearIndependent ℚ x)
    (he : ∀ i, IsAlgebraic ℚ (Complex.exp (x i))) {z : ℂ}
    (hz : IsAlgebraic ((adjoin qbar (Set.range x)).restrictScalars ℚ) z) :
    IsAlgebraic ℚ (Complex.exp z) ↔ z ∈ Submodule.span ℚ (Set.range x) := by sorry

theorem polynomial_exp_iff {ι : Type} {x : ι → ℂ} (hx : LinearIndependent ℚ x)
    (he : ∀ i, IsAlgebraic ℚ (Complex.exp (x i))) (p : MvPolynomial ι qbar) :
    IsAlgebraic ℚ (Complex.exp (MvPolynomial.aeval x p)) ↔
      p ∈ Submodule.span ℚ (Set.range (MvPolynomial.X : ι → MvPolynomial ι qbar)) := by sorry

theorem monomial_independence {ι J : Type} {x : ι → ℂ} (hx : LinearIndependent ℚ x)
    (he : ∀ i, IsAlgebraic ℚ (Complex.exp (x i))) (A : J → ι →₀ ℕ) :
    AlgebraicIndependent qbar (fun j => (A j).prod (fun i n => x i ^ n)) ↔
      LinearIndependent ℚ (fun j i => (A j i : ℚ)) := by sorry

theorem pi_power_product (s : Finset ℕ) (n : ℕ → ℤ) (hn : ∃ i ∈ s, n i ≠ 0) :
    Transcendental ℚ (∏ i ∈ s, Real.exp (Real.pi ^ i) ^ n i) := by sorry

theorem monomial_product {ι : Type} (x : ι → ℂ) (hx : LinearIndependent ℚ x)
    (he : ∀ i, IsAlgebraic ℚ (Complex.exp (x i)))
    (s : Finset {d : ι →₀ ℕ // 2 ≤ d.sum (fun _ n => n)})
    (n : {d : ι →₀ ℕ // 2 ≤ d.sum (fun _ k => k)} → ℤ) (hn : ∃ j ∈ s, n j ≠ 0) :
    Transcendental ℚ (∏ j ∈ s, Complex.exp (j.val.prod fun i k => x i ^ k) ^ n j) := by sorry

end SharpShiftTests
