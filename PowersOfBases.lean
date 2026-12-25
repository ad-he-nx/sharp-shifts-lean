module

public import Targets
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! # Common exponents of two positive algebraic bases -/

@[expose] public noncomputable section

namespace SharpShiftTests

private theorem algebraic_power_entry {a t : ℝ} (ha : 0 < a) (ht : IsAlgebraic ℚ (a ^ t)) :
    IsAlgebraic ℚ (Complex.exp ((Real.log a : ℂ) * (t : ℂ))) := by
  rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos ha]
  exact ht.algHom Complex.ofRealHom.toRatAlgHom

/-- If two positive algebraic bases have rationally independent logarithms,
a common real exponent giving two algebraic values must be rational. -/
theorem rational_of_algebraic_powers {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ha' : IsAlgebraic ℚ a) (hb' : IsAlgebraic ℚ b)
    (hli : LinearIndependent ℚ ![Real.log a, Real.log b])
    (hat : IsAlgebraic ℚ (a ^ t)) (hbt : IsAlgebraic ℚ (b ^ t)) :
    ∃ r : ℚ, t = r := by
  by_contra ht
  have hn : (t : ℂ) ∉ (⊥ : SharpShifts.FieldC) := by
    intro h
    obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp h
    exact ht ⟨r, Complex.ofReal_injective (by simpa using hr.symm)⟩
  let f := Complex.ofRealHom.toRatAlgHom.toLinearMap
  have hx := hli.map' f (LinearMap.ker_eq_bot.mpr Complex.ofReal_injective)
  obtain ⟨i, j, h⟩ := ordinary_four_exponentials hx (SharpShifts.li_rat hn)
  apply h
  fin_cases i <;> fin_cases j
  · change IsAlgebraic ℚ (Complex.exp ((Real.log a : ℂ) * 1))
    simpa only [Complex.ofReal_one] using algebraic_power_entry (t := 1) ha (by simpa using ha')
  · exact algebraic_power_entry ha hat
  · change IsAlgebraic ℚ (Complex.exp ((Real.log b : ℂ) * 1))
    simpa only [Complex.ofReal_one] using algebraic_power_entry (t := 1) hb (by simpa using hb')
  · exact algebraic_power_entry hb hbt

private theorem clear_denominator {a : ℝ} (ha : 0 < a) (r : ℚ) :
    (a ^ (r : ℝ)) ^ r.den = a ^ r.num := by
  rw [← Real.rpow_mul_natCast ha.le, ← Real.rpow_intCast]
  congr 1
  have h : r * (r.den : ℚ) = r.num :=
    (div_eq_iff (by exact_mod_cast r.den_ne_zero : (r.den : ℚ) ≠ 0)).mp (Rat.num_div_den r) |>.symm
  exact_mod_cast h

private theorem algebraic_rational_power {a : ℝ} (ha : 0 < a) (ha' : IsAlgebraic ℚ a)
    (r : ℚ) : IsAlgebraic ℚ (a ^ (r : ℝ)) := by
  apply IsAlgebraic.of_pow r.den_pos
  rw [clear_denominator ha, ← mem_algebraicClosure_iff]
  exact zpow_mem (mem_algebraicClosure_iff.mpr ha') _

/-- The common exponents yielding algebraic powers are exactly the rationals. -/
theorem algebraic_powers_iff_rational {a b t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ha' : IsAlgebraic ℚ a) (hb' : IsAlgebraic ℚ b)
    (hli : LinearIndependent ℚ ![Real.log a, Real.log b]) :
    IsAlgebraic ℚ (a ^ t) ∧ IsAlgebraic ℚ (b ^ t) ↔ ∃ r : ℚ, t = r := by
  constructor
  · exact fun h => rational_of_algebraic_powers ha hb ha' hb' hli h.1 h.2
  · rintro ⟨r, rfl⟩
    exact ⟨algebraic_rational_power ha ha' r, algebraic_rational_power hb hb' r⟩

open OAI.NumberTheory.Transcendence in
private theorem prime_log_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    LinearIndependent ℚ ![Real.log p, Real.log q] := by
  let e : Fin 2 → Option Nat.Primes := ![some ⟨p,hp⟩, some ⟨q,hq⟩]
  have hi : Function.Injective e := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [e]
    · exact fun h => hpq (congrArg (fun z : Nat.Primes => z.val) (Option.some.inj h))
    · exact fun h => hpq.symm (congrArg (fun z : Nat.Primes => z.val) (Option.some.inj h))
  apply LinearIndependent.of_comp Complex.ofRealHom.toRatAlgHom.toLinearMap
  have he : Complex.ofRealHom.toRatAlgHom.toLinearMap ∘ ![Real.log p, Real.log q] =
      (fun i : Option Nat.Primes => i.elim tatePeriod primeLog) ∘ e := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  exact linearIndependent_tatePeriod_primeLog.comp e hi

/-- At a prime base, a rational exponent with rational power equals the
valuation of the power. The valuation also covers negative exponents. -/
theorem exponent_eq_valuation {p : ℕ} (hp : p.Prime) {r y : ℚ}
    (hy : (p : ℝ) ^ (r : ℝ) = y) : (r : ℝ) = (padicValRat p y : ℝ) := by
  let : Fact p.Prime := ⟨hp⟩
  have h := clear_denominator (a := (p : ℝ)) (by exact_mod_cast hp.pos) r
  rw [hy] at h
  have hq : y ^ r.den = (p : ℚ) ^ r.num := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    exact h
  have hv := congrArg (padicValRat p) hq
  rw [padicValRat.pow, padicValRat.zpow, padicValRat.self hp.one_lt, mul_one] at hv
  have he : r = (padicValRat p y : ℚ) := by
    rw [← Rat.num_div_den r, div_eq_iff (by exact_mod_cast r.den_ne_zero : (r.den : ℚ) ≠ 0),
      mul_comm]
    exact_mod_cast hv.symm
  exact_mod_cast he

/-- Distinct primes suffice even when only the first power is rational
and the second power is algebraic. -/
theorem integer_of_prime_powers {p q : ℕ} {t : ℝ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpt : ∃ y : ℚ, (p : ℝ) ^ t = y) (hqt : IsAlgebraic ℚ ((q : ℝ) ^ t)) :
    ∃ k : ℤ, t = k := by
  obtain ⟨y,hy⟩ := hpt
  obtain ⟨r,rfl⟩ := rational_of_algebraic_powers (by exact_mod_cast hp.pos)
    (by exact_mod_cast hq.pos) (isAlgebraic_natCast p) (isAlgebraic_natCast q)
    (prime_log_pair hp hq hpq) (t := t) (by rw [hy]; exact isAlgebraic_ratCast ℚ y) hqt
  exact ⟨padicValRat p y, exponent_eq_valuation hp hy⟩

/-- For distinct primes the common exponents yielding rational powers
are exactly the integers. -/
theorem rational_prime_powers_iff_integer {p q : ℕ} {t : ℝ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (∃ y : ℚ, (p : ℝ) ^ t = y) ∧ (∃ z : ℚ, (q : ℝ) ^ t = z) ↔ ∃ k : ℤ, t = k := by
  constructor
  · rintro ⟨hpt, z, hz⟩
    exact integer_of_prime_powers hp hq hpq hpt (by rw [hz]; exact isAlgebraic_ratCast ℚ z)
  · rintro ⟨k, rfl⟩
    exact ⟨⟨(p : ℚ) ^ k, by rw [Real.rpow_intCast]; push_cast; rfl⟩,
      ⟨(q : ℚ) ^ k, by rw [Real.rpow_intCast]; push_cast; rfl⟩⟩

end SharpShiftTests
