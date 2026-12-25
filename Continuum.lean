module

public import Rigidity

/-! # Continuum many maximal fields with a fixed set of exponents

Interchanging the entries indexed by 2k + 1 and 2k + 2 according to
the kth bit preserves the range of the exponent sequence. Rigidity
distinguishes the fields for distinct choices of the bits. -/

@[expose] public noncomputable section
namespace SharpShifts.Extension
open IntermediateField OAI.NumberTheory.Transcendence Set Sidon

/-- Swap any specified collection of adjacent pairs of positive indices. -/
def swapPairs (u : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if u (n / 2) then (if n % 2 = 0 then n + 2 else n) else n + 1

@[simp] theorem swapPairs_zero (u : ℕ → Bool) : swapPairs u 0 = 0 := rfl

theorem swapPairs_first (u : ℕ → Bool) (k : ℕ) :
    swapPairs u (2*k + 1) = if u k then 2*k + 2 else 2*k + 1 := by
  rw [swapPairs,show 2*k / 2 = k by omega,ite_eq_left (show 2*k % 2 = 0 by omega)]

theorem swapPairs_second (u : ℕ → Bool) (k : ℕ) :
    swapPairs u (2*k + 2) = if u k then 2*k + 1 else 2*k + 2 := by
  rw [swapPairs,show (2*k + 1) / 2 = k by omega,ite_eq_right (show (2*k + 1) % 2 ≠ 0 by omega)]

theorem swapPairs_involutive (u : ℕ → Bool) : Function.Involutive (swapPairs u) := by
  rintro (_|n)
  · rfl
  · have h : n+1 = 2*(n/2)+1 ∨ n+1 = 2*(n/2)+2 := by omega
    rcases h with h|h <;> rw [h] <;> cases b : u (n/2) <;>
      simp only [swapPairs_first,swapPairs_second,b,Bool.false_eq_true,ite_false,ite_true]

theorem swapPairs_injective : Function.Injective swapPairs := by
  intro u v h
  funext k
  have he := congrFun h (2*k+1)
  rw [swapPairs_first,swapPairs_first] at he
  cases hu : u k <;> cases hv : v k <;> simp [hu,hv] at he ⊢

variable {B : FieldC} {z : ℕ → ℂ} {e : ℕ → ℕ}

theorem reindex_injective (hin : Function.Injective e) :
    Function.Injective (fun u => e ∘ swapPairs u) := by
  intro u v h
  exact swapPairs_injective (funext fun k => hin (congrFun h k))

/-- The same exponent set gives an injectively indexed family of fields.
The criteria for all tests are common to the family, and two distinct
members generate the ambient field up to algebraic closure. -/
theorem continuum_fixed_exponents (hz : z 0 = τ) (hi : AlgebraicIndependent B z)
    (hs : Submodule.span ℚ (range z) = logSpace)
    (h0 : e 0 = 1) (hp : ∀ i, 0 < e i) (hin : Function.Injective e) :
    ∃ F : (ℕ → Bool) ↪ FieldC,
      (∀ u, F u = paramField B z (e ∘ swapPairs u) ∧
        range (e ∘ swapPairs u) = range e ∧ B ≤ F u ∧
        MaximalIn (F u) (ambient B) ∧ ambient B = plus (F u) ∧
        (differences (F u) = {0} ↔ SumFree (range e)) ∧
        (ProductTest (F u) ↔ SumFree (range e)) ∧
        (ThreeTest (F u) ↔ SumFree (range e)) ∧
        (FiveTest (F u) ↔ SumFree (range e)) ∧
        (RectangleTest (F u) ↔ IsSidon (insert 0 (range e)))) ∧
      ∀ u v, u ≠ v → (F u ⊔ F v).acl = ambient B := by
  have hf : Function.Injective (fun u => paramField B z (e ∘ swapPairs u)) := by
    intro u v h
    apply reindex_injective hin
    exact (parameter_rigidity hz hi (e := e ∘ swapPairs u) (f := e ∘ swapPairs v) rfl).mp h
  refine ⟨⟨_,hf⟩,?_,?_⟩
  · intro u
    have hr := (swapPairs_involutive u).surjective.range_comp e
    refine ⟨rfl,hr,?_⟩
    have ht := theorem13 hz hi hs (e := e ∘ swapPairs u) h0 (fun i => hp _)
      (hin.comp (swapPairs_involutive u).injective)
    dsimp only at ht
    rw [hr] at ht
    exact ht
  · intro u v huv
    exact parameter_join hz hi hs (e := e ∘ swapPairs u) (f := e ∘ swapPairs v) rfl
      ((reindex_injective hin).ne huv)

/-- In every relatively algebraically closed ambient field containing
the logarithms, the positive odd exponents give continuum many maximal
proper algebraically closed subfields satisfying all the sharp tests
and the product test, but failing the strong four exponentials test. -/
theorem continuum_separation_in (Ω : FieldC) (hΩ : Ω.acl = Ω) (hl : (logSpace : Set ℂ) ⊆ Ω) :
    ∃ F : (ℕ → Bool) ↪ FieldC,
      (∀ u, qbar ≤ F u ∧ MaximalIn (F u) Ω ∧ Ω = plus (F u) ∧
        differences (F u) = {0} ∧ ProductTest (F u) ∧ ThreeTest (F u) ∧
        FiveTest (F u) ∧ ¬ RectangleTest (F u)) ∧
      ∀ u v, u ≠ v → (F u ⊔ F v).acl = Ω := by
  obtain ⟨B,z,hq,_,hz,hi,hs,he,_⟩ := simultaneous_fields Ω hΩ hl
  obtain ⟨F,hF,hjoin⟩ := continuum_fixed_exponents (e := fun i => 2*i+1) hz hi hs rfl
    (fun _ => by omega) (by intro i j h; change 2*i + 1 = 2*j + 1 at h; omega)
  rw [← he]
  refine ⟨F,fun u => ?_,hjoin⟩
  obtain ⟨_,_,hle,hm,ha,hd,hp,h3,h5,hr⟩ := hF u
  obtain ⟨hsf,hns⟩ := odd_exponents
  exact ⟨hq.trans hle,hm,ha,hd.mpr hsf,hp.mpr hsf,h3.mpr hsf,h5.mpr hsf,
    fun h => hns (hr.mp h)⟩

/-- Specialization to the full complex field. -/
theorem continuum_separation_complex :
    ∃ F : (ℕ → Bool) ↪ FieldC,
      (∀ u, qbar ≤ F u ∧ MaximalIn (F u) ⊤ ∧ (⊤ : FieldC) = plus (F u) ∧
        differences (F u) = {0} ∧ ProductTest (F u) ∧ ThreeTest (F u) ∧
        FiveTest (F u) ∧ ¬ RectangleTest (F u)) ∧
      ∀ u v, u ≠ v → (F u ⊔ F v).acl = ⊤ :=
  continuum_separation_in ⊤ (top_unique (le_acl _)) (fun _ _ => mem_top)

end SharpShifts.Extension
