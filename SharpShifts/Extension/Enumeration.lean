module

public import SharpShifts.Extra
public import Mathlib.Algebra.AlgebraicCard

/-! # A rational basis of the logarithms indexed by the natural numbers -/

@[expose] public noncomputable section
namespace SharpShifts.Extension
open IntermediateField OAI.NumberTheory.Transcendence Set

/-- All branches of the logarithms of algebraic numbers form a countable set. -/
theorem logarithms_countable : (logSpace : Set ℂ).Countable := by
  let f : ℂ × ℤ → ℂ := fun p => Complex.log p.1 + (p.2 : ℂ) * (2 * Real.pi * Complex.I)
  refine (((Algebraic.countable ℚ ℂ).prod (countable_univ (α := ℤ))).image f).mono ?_
  intro x hx
  have he := (Complex.exp_log (Complex.exp_ne_zero x)).symm
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  exact ⟨(Complex.exp x,n),⟨mem_algebraicClosure_iff.mp hx,mem_univ _⟩,hn.symm⟩

/-- Extend the prime logarithms together with the Tate period, then
enumerate the resulting basis with the Tate period in position zero. -/
theorem exists_log_enumeration :
    ∃ z : ℕ → ℂ, z 0 = τ ∧ LinearIndependent ℚ z ∧
      Submodule.span ℚ (range z) = logSpace := by
  classical
  let v : Option Nat.Primes → ℂ := fun i => i.elim τ primeLog
  have hi : LinearIndependent ℚ v := linearIndependent_tatePeriod_primeLog
  have hv : range v ⊆ logSpace := by
    rintro _ ⟨(_|p),rfl⟩
    · exact two_pi_I_mem_logSpace
    · exact primeLog_mem_logSpace _
  have h := hi.linearIndepOn_id
  let S := h.extend hv
  have hc : S.Countable := logarithms_countable.mono (h.extend_subset hv)
  have hinf : S.Infinite := by
    apply Set.Infinite.mono (h.subset_extend hv)
    exact infinite_range_of_injective hi.injective
  obtain ⟨hden⟩ := Set.countable_infinite_iff_nonempty_denumerable.mp ⟨hc,hinf⟩
  let e := (Denumerable.eqv S).symm
  let first : S := ⟨v none,h.subset_extend hv (mem_range_self none)⟩
  let b := e.trans (Equiv.swap (e 0) first)
  have hli : LinearIndependent ℚ (Subtype.val : S → ℂ) := h.linearIndepOn_extend hv
  refine ⟨Subtype.val ∘ b,?_,hli.comp b b.injective,?_⟩
  · change ((Equiv.swap (e 0) first (e 0) : S) : ℂ) = τ
    rw [Equiv.swap_apply_left]
    rfl
  · rw [b.surjective.range_comp, Subtype.range_val]
    exact (h.span_extend_eq_span hv).trans (Submodule.span_eq _)

end SharpShifts.Extension
