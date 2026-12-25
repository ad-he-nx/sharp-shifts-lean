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

end SharpShiftTests
