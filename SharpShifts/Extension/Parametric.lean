module

public import SharpShifts.Extension.Bounded
public import SharpShifts.Extension.Sidon

/-! Specialization to the logarithm basis z₀ = 2πi in §13. -/
@[expose] public noncomputable section
namespace SharpShifts.Extension
open IntermediateField OAI.NumberTheory.Transcendence Set
variable {B : FieldC} {z : ℕ → ℂ} {e : ℕ → ℕ}

theorem model (hz : z 0 = τ) (hi : AlgebraicIndependent B z)
    (hs : Submodule.span ℚ (range z) = logSpace)
    (h0 : e 0 = 1) (hp : ∀ i, 0 < e i) (hin : Function.Injective e) :
    Sidon.Model (paramField B z e) τ e z := by
  obtain ⟨c,hc,h⟩ := factor_over hz hi h0
  refine ⟨parameter_trans hz hi e,hp,hin,?_,hs,hi.mono_base bot_le⟩
  intro i
  exact ⟨_,(c i).property,fun ha => hc i (Subtype.ext ha),h i⟩

theorem param_contains (B : FieldC) (z : ℕ → ℂ) (e : ℕ → ℕ) :
    B ≤ paramField B z e :=
  (le_adjoinSet ..).trans (le_acl _)

theorem param_closed (B : FieldC) (z : ℕ → ℂ) (e : ℕ → ℕ) :
    (paramField B z e).acl = paramField B z e := acl_acl _

theorem maximal_parameter (hz : z 0 = τ) (hi : AlgebraicIndependent B z) (e : ℕ → ℕ) :
    let F := paramField B z e
    let Ω := (B.adjoinSet (range z)).acl
    F < Ω ∧ ∀ K : FieldC, F < K → K ≤ Ω → (K.acl = K → K = Ω) ∧ ¬ LinearIndependent K z := by
  dsimp only
  rw [decomposition B hz e]
  have hc := param_closed B z e
  obtain ⟨hlt,hmax⟩ := maximal_closed hc (parameter_trans hz hi e)
  refine ⟨hlt,fun K hK hΩ => ⟨hmax K hK hΩ, lose_linear_independence hc hK hΩ ?_⟩⟩
  rintro _ ⟨(_|i),rfl⟩
  · rw [hz]; exact tau_adjoin _
  · rw [← recover z e i]
    exact ((paramField B z e).adjoinSet {τ}).mul_mem
      (le_adjoinSet _ _ (le_acl _ (subset_adjoinSet _ _ (mem_range_self i))))
      (((paramField B z e).adjoinSet {τ}).pow_mem (tau_adjoin _) (e (i+1)))

/-- Theorem 13(iii), using the actual exponents (h+1)ⁱ. The polynomial may
involve any finite set of indices, with no bound on its largest index. -/
theorem bounded_degree (hz : z 0 = τ) (hi : AlgebraicIndependent B z)
    (h : ℕ) (hh : 1 ≤ h) :
    let F := paramField B z (fun i => (h+1)^i)
    (∀ p : MvPolynomial ℕ F, p.totalDegree ≤ h → MvPolynomial.aeval z p = 0 → p = 0) ∧
    (∀ K : FieldC, F < K → K ≤ (B.adjoinSet (range z)).acl → ¬ LinearIndependent K z) := by
  let e := fun i : ℕ => (h+1)^i
  obtain ⟨c,hc,hf⟩ := factor_over (e := e) hz hi (pow_zero _)
  exact ⟨bounded_evaluation (parameter_trans hz hi e) hh c hc hf,
    fun K hk hle => ((maximal_parameter hz hi e).2 K hk hle).2⟩

end SharpShifts.Extension
