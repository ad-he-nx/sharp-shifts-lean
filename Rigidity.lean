module

public import SharpShifts.Extension.Overfields

/-! # The common subfield and rigidity of the exponent sequence -/

@[expose] public noncomputable section
namespace SharpShifts.Extension
open IntermediateField OAI.NumberTheory.Transcendence Set
variable {B : FieldC} {z : ℕ → ℂ} {e f : ℕ → ℕ}

theorem parameter_intersection (hz : z 0 = τ) (hi : AlgebraicIndependent B z)
    (hc : B.acl = B) (e : ℕ → ℕ) :
    plus B ⊓ paramField B z e = B := by
  have ha := (ai_head.mp (coordinates_independent hz hi e)).2
  exact (closure_intersection (le_adjoinSet _ _) ha).trans hc

theorem ratio_mem (B : FieldC) (z : ℕ → ℂ) (e : ℕ → ℕ) (n : ℕ) :
    ratios z e n ∈ paramField B z e :=
  le_acl _ (subset_adjoinSet _ _ (mem_range_self n))

private theorem exponent_le (hz : z 0 = τ) (hi : AlgebraicIndependent B z)
    (he : paramField B z e = paramField B z f) (n : ℕ) :
    e (n+1) ≤ f (n+1) := by
  by_contra! h
  have hne := hi.linearIndependent.ne_zero (n+1)
  have hn : 0 < e (n+1) - f (n+1) := Nat.sub_pos_of_lt h
  have hpow : τ ^ (e (n+1) - f (n+1)) = ratios z f n / ratios z e n := by
    unfold ratios
    rw [pow_sub₀ _ tau_ne h.le]
    field_simp [tau_ne]
  have hm := ratio_mem B z f n
  rw [← he] at hm
  apply (parameter_trans hz hi e).pow hn
  rw [hpow]
  exact mem_acl.mp (le_acl _ ((paramField B z e).div_mem hm (ratio_mem B z e n)))

theorem parameter_rigidity (hz : z 0 = τ) (hi : AlgebraicIndependent B z)
    (h0 : e 0 = f 0) : paramField B z e = paramField B z f ↔ e = f := by
  refine ⟨fun h => ?_,fun h => by rw [h]⟩
  funext n
  cases n with
  | zero => exact h0
  | succ n => exact le_antisymm (exponent_le hz hi h n) (exponent_le hz hi h.symm n)

theorem parameter_join (hz : z 0 = τ) (hi : AlgebraicIndependent B z)
    (hs : Submodule.span ℚ (range z) = logSpace) (h0 : e 0 = f 0) (hne : e ≠ f) :
    (paramField B z e ⊔ paramField B z f).acl = ambient B := by
  rw [ambient_eq B hs]
  obtain ⟨hel,hem⟩ := maximal_parameter hz hi e
  obtain ⟨hfl,hfm⟩ := maximal_parameter hz hi f
  have hnot : ¬paramField B z f ≤ paramField B z e := by
    intro h
    rcases h.eq_or_lt with h | h
    · exact hne ((parameter_rigidity hz hi h0).mp h.symm)
    · exact hel.ne ((hfm _ h hel.le).1 (param_closed ..))
  apply (hem _ (lt_of_lt_of_le (lt_of_le_not_ge le_sup_left (fun h => hnot (le_sup_right.trans h))) (le_acl _)) ?_).1 (acl_acl _)
  exact acl_le_acl.mpr (sup_le hel.le hfl.le)

theorem simultaneous_fields (Ω : FieldC) (hΩ : Ω.acl = Ω) (hl : (logSpace : Set ℂ) ⊆ Ω) :
    ∃ (B : FieldC) (z : ℕ → ℂ), qbar ≤ B ∧ B.acl = B ∧ z 0 = τ ∧
      AlgebraicIndependent B z ∧ Submodule.span ℚ (range z) = logSpace ∧
      ambient B = Ω ∧ (∀ e, plus B ⊓ paramField B z e = B) ∧
      (∀ e f : ℕ → ℕ, e 0 = f 0 → e ≠ f →
        (paramField B z e ⊔ paramField B z f).acl = Ω) := by
  obtain ⟨z,hz,hi,hs⟩ := logarithm_coordinates
  obtain ⟨B,hq,hc,hb,he⟩ := exists_complement Ω hΩ hl hi hs
  exact ⟨B,z,hq,hc,hz,hb,hs,he,parameter_intersection hz hb hc,
    fun _ _ h0 hn => (parameter_join hz hb hs h0 hn).trans he⟩

end SharpShifts.Extension
