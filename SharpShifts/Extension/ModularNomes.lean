module

public import SharpShifts.Extra
public import OAI.NumberTheory.Transcendence.Fields.Kaehler

@[expose] public noncomputable section

namespace SharpShifts.Modular
open IntermediateField OAI.NumberTheory.Transcendence Fields Submodule Set KaehlerDifferential

variable {K A : FieldC} {ι : Type} {x y : ℂ}

/-- Representatives are arbitrary complex logarithms. -/
def Nome (x : ℂ) : Prop := Complex.exp x ∈ qbar ∧ ‖Complex.exp x‖ < 1

/-- A logarithm modulo rational multiples of the Tate period. -/
abbrev cls := (span ℚ ({τ} : Set ℂ)).mkQ

theorem cls_zero : cls x = 0 ↔ x ∈ span ℚ ({τ} : Set ℂ) :=
  Submodule.Quotient.mk_eq_zero _

theorem cls_eq : cls x = cls y ↔ x - y ∈ span ℚ ({τ} : Set ℂ) :=
  Submodule.Quotient.eq _

theorem cls_tau : cls τ = 0 := cls_zero.mpr (subset_span (mem_singleton _))

theorem cls_of_exp_eq (h : Complex.exp x = Complex.exp y) : cls x = cls y := by
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  apply cls_eq.mpr
  refine mem_span_singleton.mpr ⟨(n : ℚ),?_⟩
  rw [Rat.smul_def, Rat.cast_intCast, hn, add_sub_cancel_left]
  rfl

theorem cls_zero_iff_torsion : cls x = 0 ↔ ∃ n : ℕ, 0 < n ∧ (Complex.exp x)^n = 1 := by
  rw [cls_zero, mem_span_singleton]
  constructor
  · rintro ⟨q,rfl⟩
    refine ⟨q.den,q.den_pos,?_⟩
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    refine ⟨q.num,?_⟩
    rw [Rat.smul_def, Rat.cast_def]
    change (q.den : ℂ) * (q.num / (q.den : ℂ) * τ) = (q.num : ℂ) * τ
    have hn : (q.den : ℂ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    field_simp
  · rintro ⟨n, hn, h⟩
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h
    obtain ⟨a,ha⟩ := h
    refine ⟨(a : ℚ) / n,?_⟩
    rw [Rat.smul_def, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, div_mul_eq_mul_div]
    exact (div_eq_iff (by exact_mod_cast hn.ne')).mpr (by rw [mul_comm x]; exact ha.symm)

/-- In particular, all integral dependencies of the classes are exactly the
multiplicative relations up to a root of unity. -/
theorem torsion_relation (X : ι → ℂ) (s : Finset ι) (n : ι → ℤ) :
    ∑ i ∈ s, n i • cls (X i) = 0 ↔
      ∃ k : ℕ, 0 < k ∧ (∏ i ∈ s, (Complex.exp (X i)) ^ n i)^k = 1 := by
  have he := @cls_zero_iff_torsion (∑ i ∈ s, n i • X i)
  simp only [map_sum, map_zsmul] at he
  simpa only [Complex.exp_sum, zsmul_eq_mul, Complex.exp_int_mul] using he

/-- The multiplicative rank of the nomes, computed with any logarithms. -/
def nomeRank (X : ι → ℂ) := Module.rank ℚ (span ℚ (range (cls ∘ X)))

theorem nomeRank_congr {X Y : ι → ℂ} (h : ∀ i, Complex.exp (X i) = Complex.exp (Y i)) :
    nomeRank X = nomeRank Y := by
  have he : cls ∘ X = cls ∘ Y := funext fun i => cls_of_exp_eq (h i)
  rw [nomeRank,nomeRank,he]

/-- Every differential prescription on a rationally independent family of
logarithm classes extends to the given independent logarithmic coordinates. -/
theorem ai_arguments (h : LogIndependent K) {X : ι → ℂ}
    (hx : ∀ i, X i ∈ logSpace) (hi : LinearIndependent ℚ (cls ∘ X)) :
    AlgebraicIndependent K (fun i => X i / τ) := by
  obtain ⟨ht,I,v,hv,hs⟩ := h
  apply ai_iff_li_differential.mpr
  apply li_iff_dual.mpr
  intro u
  obtain ⟨g,hg⟩ := exists_linearMap hi u
  obtain ⟨f,hf⟩ := exists_linearMap (ai_iff_li_differential.mp hv)
    (fun j => τ * g (cls (v j)))
  have dt : D K ℂ τ = 0 := (D K ℂ).map_algebraMap ⟨τ,ht⟩
  have aux (w : ℂ) (hw : w ∈ span ℚ (insert τ (range v))) :
      f (D K ℂ w) = τ * g (cls w) := by
    induction hw using Submodule.span_induction with
    | mem w hw =>
      rcases hw with rfl | ⟨j,rfl⟩
      · rw [dt,map_zero,cls_tau,map_zero,mul_zero]
      · exact hf j
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, map_add, ha, hb, map_add, map_add, mul_add]
    | smul a b _ hb =>
      rw [map_rat_smul, map_rat_smul, hb, map_smul, map_smul, Rat.smul_def, Rat.smul_def]
      ring
  refine ⟨f, fun i => ?_⟩
  have he := aux (X i) (hs (hx i))
  have hd : D K ℂ (X i) = τ • D K ℂ (X i / τ) := by
    have e := (D K ℂ).leibniz τ (X i / τ)
    rwa [mul_div_cancel₀ _ tatePeriod_ne_zero,dt,smul_zero,add_zero] at e
  rw [hd, map_smul, smul_eq_mul] at he
  exact (mul_left_cancel₀ tatePeriod_ne_zero he).trans (hg i)

theorem lift_span {V : Type} [AddCommGroup V] [Module ℚ V] (f : ℂ →ₗ[ℚ] V)
    {s : Set ℂ} (hx : f x ∈ span ℚ (f '' s)) :
    ∃ y ∈ span ℚ s, x - y ∈ LinearMap.ker f := by
  rw [← Submodule.map_span,Submodule.mem_map] at hx
  obtain ⟨y,hy,he⟩ := hx
  exact ⟨y,hy,by rw [LinearMap.mem_ker,map_sub,he,sub_self]⟩

theorem span_argument {Y : ι → ℂ} (ht : τ ∈ K)
    (hy : ∀ j, Y j / τ ∈ K) (hx : cls x ∈ span ℚ (range (cls ∘ Y))) :
    x / τ ∈ K := by
  rw [range_comp] at hx
  obtain ⟨y,ym,hxy⟩ := lift_span cls hx
  rw [LinearMap.mem_ker, cls_zero] at hxy
  have hy' : span ℚ (range Y) ≤ K.toSubmodule := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (show Y i ∈ K by simpa [tatePeriod_ne_zero] using K.mul_mem (hy i) ht)
  have hc : span ℚ ({τ} : Set ℂ) ≤ K.toSubmodule :=
    Submodule.span_le.mpr (singleton_subset_iff.mpr ht)
  exact K.div_mem (by simpa using K.add_mem (hc hxy) (hy' ym)) ht

/-- Rank of the modular arguments. -/
theorem argument_rank (h : LogIndependent K) (X : ι → ℂ) (hx : ∀ i, Nome (X i)) :
    Algebra.trdeg K (adjoin K (range (fun i => X i / τ))) = nomeRank X := by
  obtain ⟨κ,a,_,hs,hi⟩ := exists_linearIndependent' ℚ (cls ∘ X)
  let Y := X ∘ a
  let L := K.adjoinSet (range (fun j => Y j / τ))
  have he : K.adjoinSet (range (fun i => X i / τ)) = L := by
    apply le_antisymm
    · refine adjoinSet_le_iff.mpr ⟨le_adjoinSet _ _, ?_⟩
      rintro _ ⟨i,rfl⟩
      apply span_argument (Y := Y) (le_adjoinSet _ _ h.1)
        (fun j => subset_adjoinSet _ _ (mem_range_self j))
      change (cls ∘ X) i ∈ span ℚ (range ((cls ∘ X) ∘ a))
      rw [hs]
      exact subset_span (mem_range_self i)
    · exact adjoinSet_mono le_rfl (fun _ ⟨j,hj⟩ => ⟨a j,hj⟩)
  rw [← relDegree_adjoinSet,he, nomeRank,← hs,rank_span hi,
    Cardinal.mk_congr (Equiv.ofInjective _ hi.injective).symm]
  exact relDegree_adjoinSet_of_ai (ai_arguments h (X := Y) (fun j => (hx (a j)).1) hi)

theorem Nome.re_neg (hx : Nome x) : x.re < 0 := by
  simpa only [Complex.norm_exp, Real.exp_lt_one_iff] using hx.2

theorem Nome.upper (hx : Nome x) : 0 < (x / τ).im := by
  have ht : 0 < Complex.normSq τ := Complex.normSq_pos.mpr tatePeriod_ne_zero
  have him : 0 < τ.im := by simpa [tatePeriod] using Real.pi_pos
  have hre : τ.re = 0 := by simp [tatePeriod]
  rw [Complex.div_im,hre,mul_zero,zero_div,zero_sub,neg_pos]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hx.re_neg him) ht

theorem Nome.cls_ne (hx : Nome x) : cls x ≠ 0 := by
  intro he
  obtain ⟨q,hq⟩ := mem_span_singleton.mp (cls_zero.mp he)
  rw [Rat.smul_def] at hq
  have hn := hx.re_neg
  rw [← hq] at hn
  simp [tatePeriod] at hn

theorem Nome.transcendental (hx : Nome x) (h : LogIndependent K) :
    Transcendental K (x / τ) :=
  (ai_arguments h (X := fun _ : Unit => x) (fun _ => hx.1)
    (linearIndependent_unique_iff.mpr hx.cls_ne)).transcendental ()

theorem Nome.notMem (hx : Nome x) (h : LogIndependent K) : x / τ ∉ K :=
  fun hxK => hx.transcendental h (mem_acl.mp (le_acl _ hxK))

/-- Fractional-linear equivalence under positive determinant rational matrices. -/
def Orbit (z w : ℂ) : Prop :=
  ∃ a b c d : ℚ, 0 < a*d-b*c ∧ (c : ℂ) * z + d ≠ 0 ∧
    w = ((a : ℂ) * z + b) / ((c : ℂ) * z + d)

/-- Integer power dependence after absorbing torsion. -/
def Dependent (q r : ℂ) : Prop :=
  ∃ a b : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ q ^ a = r ^ b

theorem affine_iff_dependent :
    (∃ a b : ℚ, a ≠ 0 ∧ y / τ = a * (x / τ) + b) ↔
      Dependent (Complex.exp x) (Complex.exp y) := by
  have ht : τ ≠ 0 := tatePeriod_ne_zero
  constructor
  · rintro ⟨a,b,ha,e⟩
    have hc : y = a • x + b • τ := by
      rw [Rat.smul_def,Rat.smul_def]
      field_simp at e
      linear_combination e
    have hden : (a.den : ℚ) ≠ 0 := by exact_mod_cast a.den_ne_zero
    have hnum : a.num ≠ 0 := by
      intro he
      apply ha
      simpa [he] using (Rat.num_div_den a).symm
    have hq : cls ((a.num : ℂ) * x - (a.den : ℂ) * y) = 0 := by
      have hy : cls y = a • cls x := by rw [hc,map_add,map_smul,map_smul,cls_tau,smul_zero,add_zero]
      have hq' : (a.num : ℚ) = (a.den : ℚ) * a := by
        simp [mul_comm]
      have e₁ : (a.num : ℂ) * x = (a.num : ℚ) • x := by simp [Rat.smul_def]
      have e₂ : (a.den : ℂ) * y = (a.den : ℚ) • y := by simp [Rat.smul_def]
      rw [e₁,e₂,map_sub,map_smul,map_smul,hy,smul_smul,hq',sub_self]
    obtain ⟨n,hn,hN⟩ := cls_zero_iff_torsion.mp hq
    refine ⟨n * a.num, n * (a.den : ℤ),
      mul_ne_zero (by exact_mod_cast hn.ne') hnum,
      mul_ne_zero (by exact_mod_cast hn.ne') (by exact_mod_cast a.den_ne_zero), ?_⟩
    rw [Complex.exp_sub, div_pow, div_eq_one_iff_eq (by simp [Complex.exp_ne_zero])] at hN
    rw [← Complex.exp_int_mul,← Complex.exp_int_mul,Int.cast_mul,Int.cast_mul,
      Int.cast_natCast,Int.cast_natCast,mul_assoc,mul_assoc,Complex.exp_nat_mul,Complex.exp_nat_mul]
    exact hN
  · rintro ⟨a,b,ha,hb,e⟩
    rw [← Complex.exp_int_mul,← Complex.exp_int_mul,Complex.exp_eq_exp_iff_exists_int] at e
    obtain ⟨n,he⟩ := e
    change (a : ℂ) * x = (b : ℂ) * y + n * τ at he
    refine ⟨(a : ℚ) / b,-(n : ℚ) / b,div_ne_zero (by exact_mod_cast ha) (by exact_mod_cast hb),?_⟩
    have hnb : (b : ℂ) ≠ 0 := by exact_mod_cast hb
    push_cast
    field_simp
    linear_combination -he

theorem Nome.memV (hx : Nome x) (ht : τ ∈ K) : x / τ ∈ V K := by
  rw [div_eq_inv_mul]
  exact mul_V (K.inv_mem ht) (log_V K hx.1)

/-- Orbit criterion. The product test rules out every
fractional-linear relation with nonzero lower-left entry. -/
theorem orbit_iff (h : LogIndependent K) (hx : Nome x) (hy : Nome y) :
    Orbit (x / τ) (y / τ) ↔ Dependent (Complex.exp x) (Complex.exp y) := by
  rw [← affine_iff_dependent]
  constructor
  · rintro ⟨a,b,c,d,had,hn,e⟩
    rw [eq_div_iff hn] at e
    by_cases hc : c = 0
    · subst c
      simp only [Rat.cast_zero,zero_mul,zero_add,mul_zero,sub_zero] at hn had e
      have hd : d ≠ 0 := by exact_mod_cast hn
      refine ⟨a / d,b / d,div_ne_zero (left_ne_zero_of_mul had.ne') hd,?_⟩
      push_cast
      rw [div_mul_eq_mul_div,← add_div,eq_div_iff hn]
      exact e
    · have hnc : (c : ℂ) ≠ 0 := by exact_mod_cast hc
      have h1 := (V K).add_mem (mul_V (rat_mem K c) (hx.memV h.1)) (mem_V (rat_mem K d))
      have h2 := (V K).sub_mem (mul_V (rat_mem K c) (hy.memV h.1)) (mem_V (rat_mem K a))
      have h3 : ((c : ℂ) * (x / τ) + d) * (c * (y / τ) - a) ∈ V K := by
        rw [show ((c : ℂ) * (x / τ) + d) * (c * (y / τ) - a) = c*b-a*d by
          linear_combination (c : ℂ) * e]
        exact mem_V (K.sub_mem (K.mul_mem (rat_mem K c) (rat_mem K b))
          (K.mul_mem (rat_mem K a) (rat_mem K d)))
      have hd : deg K ≠ 2 := by rw [deg_one.mpr h.1]; norm_num
      exfalso
      rcases product_test h le_rfl hd _ _ h1 h2 h3 with hx' | hy'
      · exact hx.notMem h (by
          simpa [hnc] using K.div_mem (K.sub_mem hx' (rat_mem K d)) (rat_mem K c))
      · exact hy.notMem h (by
          simpa [hnc] using K.div_mem (K.add_mem hy' (rat_mem K a)) (rat_mem K c))
  · rintro ⟨a,b,_,e⟩
    have hpos := hy.upper
    rw [e,Complex.add_im, Complex.mul_im,Complex.ratCast_im,Complex.ratCast_im,
      Complex.ratCast_re, zero_mul, add_zero, add_zero] at hpos
    have hpa : 0 < (a : ℝ) := pos_of_mul_pos_left hpos hx.upper.le
    refine ⟨a,b,0,1,by simpa using (show 0 < a by exact_mod_cast hpa),by simp,?_⟩
    simpa using e
end SharpShifts.Modular
