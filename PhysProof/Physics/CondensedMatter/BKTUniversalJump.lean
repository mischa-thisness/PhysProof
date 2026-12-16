import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel
import PhysProof.Validation.CondensedMatter.CondensedMatterClassicsTest

/-! BKT Universal Jump — Kosterlitz-Thouless RG hyperbolas, stiffness jump K_c = 2/π, and essential singularity. -/

set_option linter.style.longLine false

namespace PhysProof.Physics.CondensedMatter.BKTUniversalJump

noncomputable section

def ktCriticalStiffness : ℝ :=
  2 / Real.pi

def ktStiffness (x : ℝ) : ℝ :=
  (2 + x) / Real.pi

def ktSeparatrix (x₀ ℓ : ℝ) : ℝ :=
  x₀ / (1 + x₀ * ℓ)

def ktSuperfluidX (c r ℓ : ℝ) : ℝ :=
  c * (1 + r * Real.exp (-2 * c * ℓ)) / (1 - r * Real.exp (-2 * c * ℓ))

def ktSuperfluidY (c r ℓ : ℝ) : ℝ :=
  2 * c * Real.sqrt r * Real.exp (-c * ℓ) / (1 - r * Real.exp (-2 * c * ℓ))

def nelsonKosterlitzJumpFromHbar (hbar m kB : ℝ) : ℝ :=
  ktCriticalStiffness * (m ^ 2 * kB / hbar ^ 2)

def nelsonKosterlitzJumpFromPlanck (h m kB : ℝ) : ℝ :=
  8 * Real.pi * kB * (m / h) ^ 2

def bktCorrelationLength (b t : ℝ) : ℝ :=
  Real.exp (b / Real.sqrt t)

def powerLawCorrelationLength (ν : ℕ) (t : ℝ) : ℝ :=
  (t ^ ν)⁻¹

theorem kt_rg_invariant_hasDerivAt {x y : ℝ → ℝ} {ℓ : ℝ}
    (hx : HasDerivAt x (-(y ℓ) ^ 2) ℓ)
    (hy : HasDerivAt y (-(x ℓ) * y ℓ) ℓ) :
    HasDerivAt (fun s => (x s) ^ 2 - (y s) ^ 2) 0 ℓ := by
  have hx2 := hx.pow 2
  have hy2 := hy.pow 2
  have hsub : HasDerivAt (fun s => (x s) ^ 2 - (y s) ^ 2)
      ((2 : ℕ) * (x ℓ) ^ (2 - 1) * (-(y ℓ) ^ 2) -
        (2 : ℕ) * (y ℓ) ^ (2 - 1) * (-(x ℓ) * y ℓ)) ℓ :=
    hx2.sub hy2
  convert hsub using 1
  norm_num
  ring

theorem kt_rg_hyperbola_invariant {a b : ℝ} {x y : ℝ → ℝ}
    (hx : ∀ ℓ ∈ Set.Icc a b, HasDerivAt x (-(y ℓ) ^ 2) ℓ)
    (hy : ∀ ℓ ∈ Set.Icc a b, HasDerivAt y (-(x ℓ) * y ℓ) ℓ)
    {ℓ : ℝ} (hℓ : ℓ ∈ Set.Icc a b) :
    (x ℓ) ^ 2 - (y ℓ) ^ 2 = (x a) ^ 2 - (y a) ^ 2 := by
  let f : ℝ → ℝ := fun s => (x s) ^ 2 - (y s) ^ 2
  have hf : ∀ s ∈ Set.Icc a b, HasDerivAt f 0 s := fun s hs =>
    kt_rg_invariant_hasDerivAt (hx s hs) (hy s hs)
  rcases eq_or_lt_of_le hℓ.1 with rfl | hlt
  · rfl
  · have hsub : Set.Icc a ℓ ⊆ Set.Icc a b := Set.Icc_subset_Icc_right hℓ.2
    have hcont : ContinuousOn f (Set.Icc a ℓ) := fun s hs =>
      (hf s (hsub hs)).continuousAt.continuousWithinAt
    have hderiv : ∀ s ∈ Set.Ioo a ℓ, HasDerivAt f 0 s := fun s hs =>
      hf s (hsub ⟨hs.1.le, hs.2.le⟩)
    obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hlt hcont hderiv
    have hne : ℓ - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have hzero : f ℓ - f a = 0 := (div_eq_zero_iff.mp hslope.symm).resolve_right hne
    exact sub_eq_zero.mp hzero

theorem kt_rg_hyperbola_invariant_Ici {x y : ℝ → ℝ}
    (hx : ∀ ℓ : ℝ, 0 ≤ ℓ → HasDerivAt x (-(y ℓ) ^ 2) ℓ)
    (hy : ∀ ℓ : ℝ, 0 ≤ ℓ → HasDerivAt y (-(x ℓ) * y ℓ) ℓ)
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    (x ℓ) ^ 2 - (y ℓ) ^ 2 = (x 0) ^ 2 - (y 0) ^ 2 :=
  kt_rg_hyperbola_invariant (fun s hs => hx s hs.1) (fun s hs => hy s hs.1) ⟨hℓ, le_rfl⟩

theorem kt_superfluid_phase_bound {x y : ℝ → ℝ}
    (hx : ∀ ℓ : ℝ, 0 ≤ ℓ → HasDerivAt x (-(y ℓ) ^ 2) ℓ)
    (hy : ∀ ℓ : ℝ, 0 ≤ ℓ → HasDerivAt y (-(x ℓ) * y ℓ) ℓ)
    (hsup : |y 0| < x 0) :
    0 < (x 0) ^ 2 - (y 0) ^ 2 ∧
      ∀ ℓ : ℝ, 0 ≤ ℓ →
        (x 0) ^ 2 - (y 0) ^ 2 ≤ (x ℓ) ^ 2 ∧
        Real.sqrt ((x 0) ^ 2 - (y 0) ^ 2) ≤ x ℓ ∧
        ktCriticalStiffness < ktStiffness (x ℓ) := by
  have hx0_pos : 0 < x 0 := lt_of_le_of_lt (abs_nonneg (y 0)) hsup
  have hinv_pos : 0 < (x 0) ^ 2 - (y 0) ^ 2 := by
    have hsq : (y 0) ^ 2 < (x 0) ^ 2 := by
      rw [← sq_abs (y 0), ← sq_abs (x 0)]
      have hax : |x 0| = x 0 := abs_of_pos hx0_pos
      nlinarith [abs_nonneg (y 0), hax]
    linarith
  refine ⟨hinv_pos, fun ℓ hℓ => ?_⟩
  have hinv := kt_rg_hyperbola_invariant_Ici hx hy hℓ
  have hsq_ge : (x 0) ^ 2 - (y 0) ^ 2 ≤ (x ℓ) ^ 2 := by
    nlinarith [sq_nonneg (y ℓ)]
  have hxl_pos : 0 < x ℓ := by
    by_contra hle
    push Not at hle
    have hcont : ContinuousOn x (Set.Icc 0 ℓ) := fun s hs =>
      (hx s hs.1).continuousAt.continuousWithinAt
    have h0mem : (0 : ℝ) ∈ Set.Icc (x ℓ) (x 0) := ⟨hle, hx0_pos.le⟩
    obtain ⟨c, hc, hxc⟩ := intermediate_value_Icc' hℓ hcont h0mem
    have hinvc := kt_rg_hyperbola_invariant_Ici hx hy hc.1
    have hsqc : (x 0) ^ 2 - (y 0) ^ 2 ≤ (x c) ^ 2 := by
      nlinarith [sq_nonneg (y c)]
    rw [hxc] at hsqc
    linarith
  have hsqrt_le : Real.sqrt ((x 0) ^ 2 - (y 0) ^ 2) ≤ x ℓ :=
    (Real.sqrt_le_left hxl_pos.le).mpr hsq_ge
  have hstiff : ktCriticalStiffness < ktStiffness (x ℓ) := by
    unfold ktCriticalStiffness ktStiffness
    exact div_lt_div_of_pos_right (by linarith) Real.pi_pos
  exact ⟨hsq_ge, hsqrt_le, hstiff⟩

theorem ktSuperfluid_solves_rg_nontrivial {c r : ℝ} (hc : 0 < c) (hr0 : 0 < r) (hr1 : r < 1) :
    0 < ktSuperfluidY c r 0 ∧
    |ktSuperfluidY c r 0| < ktSuperfluidX c r 0 ∧
    (∀ ℓ : ℝ, 0 ≤ ℓ →
      HasDerivAt (ktSuperfluidX c r) (-(ktSuperfluidY c r ℓ) ^ 2) ℓ ∧
      HasDerivAt (ktSuperfluidY c r) (-(ktSuperfluidX c r ℓ) * ktSuperfluidY c r ℓ) ℓ ∧
      (ktSuperfluidX c r ℓ) ^ 2 - (ktSuperfluidY c r ℓ) ^ 2 = c ^ 2 ∧
      ktCriticalStiffness < ktStiffness (ktSuperfluidX c r ℓ)) ∧
    Filter.Tendsto (fun ℓ : ℝ => ktStiffness (ktSuperfluidX c r ℓ))
      Filter.atTop (nhds ((2 + c) / Real.pi)) := by
  have hden_pos : ∀ ℓ : ℝ, 0 ≤ ℓ → 0 < 1 - r * Real.exp (-2 * c * ℓ) := fun ℓ hℓ => by
    have hexp_le : Real.exp (-2 * c * ℓ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hr_exp_lt : r * Real.exp (-2 * c * ℓ) < 1 := by
      calc
        r * Real.exp (-2 * c * ℓ) ≤ r * 1 := mul_le_mul_of_nonneg_left hexp_le hr0.le
        _ = r := mul_one r
        _ < 1 := hr1
    linarith
  have hden0 : 0 < 1 - r := by linarith
  have hy0_pos : 0 < ktSuperfluidY c r 0 := by
    unfold ktSuperfluidY
    simp only [mul_zero, Real.exp_zero, mul_one]
    exact div_pos (mul_pos (mul_pos (by norm_num) hc) (Real.sqrt_pos.mpr hr0)) hden0
  have hsup0 : |ktSuperfluidY c r 0| < ktSuperfluidX c r 0 := by
    rw [abs_of_pos hy0_pos]
    unfold ktSuperfluidX ktSuperfluidY
    simp only [mul_zero, Real.exp_zero, mul_one]
    apply div_lt_div_of_pos_right _ hden0
    have hrt_lt : 2 * Real.sqrt r < 1 + r := by
      have hne : 1 - Real.sqrt r ≠ 0 := by
        intro h
        have h1 : Real.sqrt r = 1 := by linarith
        have hsq := congrArg (fun z : ℝ => z ^ 2) h1
        rw [Real.sq_sqrt hr0.le] at hsq
        linarith
      have hsq_pos : 0 < (1 - Real.sqrt r) ^ 2 := sq_pos_of_ne_zero hne
      have hsr : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr0.le
      nlinarith
    nlinarith
  have hode : ∀ ℓ : ℝ, 0 ≤ ℓ →
      HasDerivAt (ktSuperfluidX c r) (-(ktSuperfluidY c r ℓ) ^ 2) ℓ ∧
      HasDerivAt (ktSuperfluidY c r) (-(ktSuperfluidX c r ℓ) * ktSuperfluidY c r ℓ) ℓ := by
    intro ℓ hℓ
    have hdpos := hden_pos ℓ hℓ
    have hdne : 1 - r * Real.exp (-2 * c * ℓ) ≠ 0 := hdpos.ne'
    have he2 : HasDerivAt (fun s : ℝ => Real.exp (-2 * c * s))
        (Real.exp (-2 * c * ℓ) * (-2 * c)) ℓ := by
      have hlin : HasDerivAt (fun s : ℝ => -2 * c * s) (-2 * c) ℓ := by
        simpa using (hasDerivAt_id ℓ).const_mul (-2 * c)
      exact hlin.exp
    have he1 : HasDerivAt (fun s : ℝ => Real.exp (-c * s))
        (Real.exp (-c * ℓ) * (-c)) ℓ := by
      have hlin : HasDerivAt (fun s : ℝ => -c * s) (-c) ℓ := by
        simpa using (hasDerivAt_id ℓ).const_mul (-c)
      exact hlin.exp
    have hnumX : HasDerivAt (fun s : ℝ => c * (1 + r * Real.exp (-2 * c * s)))
        (c * (0 + r * (Real.exp (-2 * c * ℓ) * (-2 * c)))) ℓ :=
      ((hasDerivAt_const ℓ (1 : ℝ)).fun_add (he2.const_mul r)).const_mul c
    have hdenD : HasDerivAt (fun s : ℝ => 1 - r * Real.exp (-2 * c * s))
        (0 - r * (Real.exp (-2 * c * ℓ) * (-2 * c))) ℓ :=
      (hasDerivAt_const ℓ (1 : ℝ)).fun_sub (he2.const_mul r)
    have hqX := hnumX.fun_div hdenD hdne
    have hnumY : HasDerivAt (fun s : ℝ => 2 * c * Real.sqrt r * Real.exp (-c * s))
        (2 * c * Real.sqrt r * (Real.exp (-c * ℓ) * (-c))) ℓ :=
      he1.const_mul (2 * c * Real.sqrt r)
    have hqY := hnumY.fun_div hdenD hdne
    have hexp_sq : Real.exp (-c * ℓ) ^ 2 = Real.exp (-2 * c * ℓ) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    have hsr : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr0.le
    constructor
    · unfold ktSuperfluidX ktSuperfluidY
      convert hqX using 1
      rw [div_pow, ← neg_div]
      congr 1
      calc
        -((2 * c * Real.sqrt r * Real.exp (-c * ℓ)) ^ 2)
          = -(4 * c ^ 2 * (Real.sqrt r ^ 2) * (Real.exp (-c * ℓ) ^ 2)) := by ring
        _ = -(4 * c ^ 2 * r * Real.exp (-2 * c * ℓ)) := by rw [hsr, hexp_sq]
        _ = c * (0 + r * (Real.exp (-2 * c * ℓ) * (-2 * c))) *
              (1 - r * Real.exp (-2 * c * ℓ)) -
            c * (1 + r * Real.exp (-2 * c * ℓ)) *
              (0 - r * (Real.exp (-2 * c * ℓ) * (-2 * c))) := by ring
    · unfold ktSuperfluidX ktSuperfluidY
      convert hqY using 1
      rw [neg_mul, div_mul_div_comm, ← sq, ← neg_div]
      congr 1
      ring
  have hbound := kt_superfluid_phase_bound (fun ℓ hℓ => (hode ℓ hℓ).1)
    (fun ℓ hℓ => (hode ℓ hℓ).2) hsup0
  have hinv0 : (ktSuperfluidX c r 0) ^ 2 - (ktSuperfluidY c r 0) ^ 2 = c ^ 2 := by
    unfold ktSuperfluidX ktSuperfluidY
    simp only [mul_zero, Real.exp_zero, mul_one]
    have hsr : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr0.le
    field_simp [hden0.ne']
    nlinarith [hsr]
  refine ⟨hy0_pos, hsup0, fun ℓ hℓ => ?_, ?_⟩
  · have hinv := kt_rg_hyperbola_invariant_Ici (fun s hs => (hode s hs).1)
      (fun s hs => (hode s hs).2) hℓ
    rw [hinv0] at hinv
    exact ⟨(hode ℓ hℓ).1, (hode ℓ hℓ).2, hinv, (hbound.2 ℓ hℓ).2.2⟩
  · have hmul : Filter.Tendsto (fun ℓ : ℝ => (2 * c) * ℓ) Filter.atTop Filter.atTop :=
      Filter.tendsto_id.const_mul_atTop (by linarith)
    have hexp0 : Filter.Tendsto (fun ℓ : ℝ => Real.exp (-2 * c * ℓ)) Filter.atTop (nhds 0) := by
      have h0 := Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul
      refine h0.congr fun ℓ => ?_
      simp only [Function.comp_apply, neg_mul]
    have hr0lim : Filter.Tendsto (fun ℓ : ℝ => r * Real.exp (-2 * c * ℓ)) Filter.atTop (nhds 0) := by
      simpa using hexp0.const_mul r
    have hnumlim : Filter.Tendsto (fun ℓ : ℝ => c * (1 + r * Real.exp (-2 * c * ℓ)))
        Filter.atTop (nhds c) := by
      have h1 : Filter.Tendsto (fun ℓ : ℝ => (1 : ℝ) + r * Real.exp (-2 * c * ℓ))
          Filter.atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hr0lim
      simpa using h1.const_mul c
    have hdenlim : Filter.Tendsto (fun ℓ : ℝ => 1 - r * Real.exp (-2 * c * ℓ))
        Filter.atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hr0lim
    have hxlim : Filter.Tendsto (ktSuperfluidX c r) Filter.atTop (nhds c) := by
      have hdiv := hnumlim.div hdenlim one_ne_zero
      rw [div_one] at hdiv
      exact hdiv
    simpa [ktStiffness] using (tendsto_const_nhds.add hxlim).div_const Real.pi

theorem ktSeparatrix_solves_rg_and_approaches_critical_stiffness {x₀ : ℝ} (hx₀ : 0 < x₀) :
    (∀ ℓ : ℝ, 0 ≤ ℓ →
      HasDerivAt (ktSeparatrix x₀) (-(ktSeparatrix x₀ ℓ) ^ 2) ℓ ∧
      HasDerivAt (ktSeparatrix x₀) (-(ktSeparatrix x₀ ℓ) * ktSeparatrix x₀ ℓ) ℓ ∧
      0 < ktSeparatrix x₀ ℓ ∧
      ktCriticalStiffness < ktStiffness (ktSeparatrix x₀ ℓ)) ∧
    Filter.Tendsto (fun ℓ : ℝ => ktStiffness (ktSeparatrix x₀ ℓ))
      Filter.atTop (nhds ktCriticalStiffness) := by
  refine ⟨fun ℓ hℓ => ?_, ?_⟩
  · have hden_pos : 0 < 1 + x₀ * ℓ := by nlinarith
    have hden_ne : 1 + x₀ * ℓ ≠ 0 := hden_pos.ne'
    have hden : HasDerivAt (fun s : ℝ => 1 + x₀ * s) x₀ ℓ := by
      simpa using (hasDerivAt_const ℓ (1 : ℝ)).fun_add ((hasDerivAt_id ℓ).const_mul x₀)
    have hq := (hasDerivAt_const ℓ x₀).fun_div hden hden_ne
    have hderiv1 : HasDerivAt (ktSeparatrix x₀) (-(ktSeparatrix x₀ ℓ) ^ 2) ℓ := by
      unfold ktSeparatrix
      convert hq using 1
      field_simp [hden_ne]
      ring
    have hderiv2 : HasDerivAt (ktSeparatrix x₀)
        (-(ktSeparatrix x₀ ℓ) * ktSeparatrix x₀ ℓ) ℓ := by
      convert hderiv1 using 1
      ring
    have hpos : 0 < ktSeparatrix x₀ ℓ := div_pos hx₀ hden_pos
    have hstiff : ktCriticalStiffness < ktStiffness (ktSeparatrix x₀ ℓ) := by
      unfold ktCriticalStiffness ktStiffness
      exact div_lt_div_of_pos_right (by linarith) Real.pi_pos
    exact ⟨hderiv1, hderiv2, hpos, hstiff⟩
  · have hmul : Filter.Tendsto (fun ℓ : ℝ => x₀ * ℓ) Filter.atTop Filter.atTop :=
      Filter.tendsto_id.const_mul_atTop hx₀
    have hden_top : Filter.Tendsto (fun ℓ : ℝ => 1 + x₀ * ℓ) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_left Filter.atTop 1 hmul
    have hsep_zero : Filter.Tendsto (ktSeparatrix x₀) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hden_top
    have hstiff : Filter.Tendsto (fun ℓ : ℝ => (2 + ktSeparatrix x₀ ℓ) / Real.pi)
        Filter.atTop (nhds ((2 + 0) / Real.pi)) :=
      (tendsto_const_nhds.add hsep_zero).div_const Real.pi
    simpa [ktStiffness, ktCriticalStiffness] using hstiff

theorem nelsonKosterlitzJump_hbar_eq_planck (hbar m kB : ℝ) (hhbar : hbar ≠ 0) :
    nelsonKosterlitzJumpFromHbar hbar m kB =
      nelsonKosterlitzJumpFromPlanck (2 * Real.pi * hbar) m kB := by
  unfold nelsonKosterlitzJumpFromHbar nelsonKosterlitzJumpFromPlanck ktCriticalStiffness
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hhbar, hpi]
  ring

theorem nelsonKosterlitzJump_eq_cm_classics (h m kB T : ℝ) (hh : h ≠ 0) :
    nelsonKosterlitzJumpFromPlanck h m kB * T =
      PhysProof.cm_classics_w5_nelsonKosterlitzJump h m kB T := by
  unfold nelsonKosterlitzJumpFromPlanck
  exact (PhysProof.cm_classics_w5_helium_lambda_and_de_broglie_matches_derived.1 h m kB T hh).symm

theorem bkt_bishop_reppy_universal_jump_bridge :
    let hbarHe4 : ℝ := (662607015 / 10 ^ 42 : ℝ) / (2 * Real.pi)
    let mHe4 : ℝ := 66464791 / 10 ^ 34
    let kBSI : ℝ := 1380649 / 10 ^ 29
    nelsonKosterlitzJumpFromHbar hbarHe4 mHe4 kBSI ∈
      Set.Icc (34912 / 10 ^ 12 : ℝ) (34914 / 10 ^ 12) ∧
    (∀ T ∈ PhysProof.bkt_universal_jump_temperature.interval,
      nelsonKosterlitzJumpFromHbar hbarHe4 mHe4 kBSI * T ∈
        Set.Icc (3945056 / 10 ^ 14 : ℝ) (4294422 / 10 ^ 14)) ∧
    PhysProof.TestablePrediction.isConsistent (alpha := PhysProof.BKTUniversalJumpTest) := by
  dsimp only
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hbar_ne : (662607015 / 10 ^ 42 : ℝ) / (2 * Real.pi) ≠ 0 :=
    div_ne_zero (by norm_num) h2pi_ne
  have heq :
      nelsonKosterlitzJumpFromHbar ((662607015 / 10 ^ 42 : ℝ) / (2 * Real.pi))
          (66464791 / 10 ^ 34) (1380649 / 10 ^ 29) =
        8 * Real.pi * (1380649 / 10 ^ 29 : ℝ) *
          ((66464791 / 10 ^ 34) / (662607015 / 10 ^ 42)) ^ 2 := by
    rw [nelsonKosterlitzJump_hbar_eq_planck _ _ _ hbar_ne,
      mul_comm (2 * Real.pi), div_mul_cancel₀ _ h2pi_ne]
    rfl
  rw [heq]
  exact ⟨PhysProof.nelson_kosterlitz_jump_constant_derived,
    PhysProof.bkt_sigma_jump_prediction_corollary,
    PhysProof.bkt_universal_jump_consistent⟩

theorem bkt_essential_singularity_superalgebraic (b : ℝ) (hb : 0 < b) (k : ℕ) :
    Filter.Tendsto (fun t : ℝ => t ^ k * bktCorrelationLength b t)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  let n : ℕ := 2 * k + 1
  let c : ℝ := b ^ n / (Nat.factorial n : ℝ)
  have hc : 0 < c := div_pos (pow_pos hb n) (Nat.cast_pos.mpr (Nat.factorial_pos n))
  let B : ℝ := max M 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  let δ : ℝ := (c / B) ^ 2
  have hδ : 0 < δ := sq_pos_of_pos (div_pos hc hB)
  have hmem : Set.Ioo (0 : ℝ) δ ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := by
    have heq : Set.Ioo (0 : ℝ) δ = Set.Ioi 0 ∩ Set.Iio δ := by
      ext t
      simp
    rw [heq]
    exact inter_mem_nhdsWithin (Set.Ioi 0) (Iio_mem_nhds hδ)
  refine Filter.mem_of_superset hmem fun t ht => ?_
  have ht_pos : 0 < t := ht.1
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
  have hsqrt_lt : Real.sqrt t < c / B := (Real.sqrt_lt' (div_pos hc hB)).mpr ht.2
  have hM_le : M ≤ c / Real.sqrt t := by
    have hB_lt : B < c / Real.sqrt t := by
      rw [lt_div_iff₀ hsqrt_pos]
      have hmul : Real.sqrt t * B < (c / B) * B := mul_lt_mul_of_pos_right hsqrt_lt hB
      rwa [div_mul_cancel₀ c hB.ne', mul_comm] at hmul
    exact le_trans (le_max_left M 1) hB_lt.le
  have hu_nonneg : 0 ≤ b / Real.sqrt t := div_nonneg hb.le hsqrt_pos.le
  have hexp : (b / Real.sqrt t) ^ n / (Nat.factorial n : ℝ) ≤
      Real.exp (b / Real.sqrt t) :=
    Real.pow_div_factorial_le_exp (b / Real.sqrt t) hu_nonneg n
  have hpow_sqrt : Real.sqrt t ^ n = t ^ k * Real.sqrt t := by
    dsimp only [n]
    rw [pow_succ, pow_mul, Real.sq_sqrt ht_pos.le]
  have halg : c / Real.sqrt t =
      t ^ k * ((b / Real.sqrt t) ^ n / (Nat.factorial n : ℝ)) := by
    dsimp only [c]
    rw [div_pow, hpow_sqrt]
    have htk_ne : t ^ k ≠ 0 := pow_ne_zero k ht_pos.ne'
    rw [div_div, div_div, ← mul_div_assoc, mul_assoc (t ^ k),
      mul_div_mul_left _ _ htk_ne, mul_comm (Real.sqrt t)]
  calc
    M ≤ c / Real.sqrt t := hM_le
    _ = t ^ k * ((b / Real.sqrt t) ^ n / (Nat.factorial n : ℝ)) := halg
    _ ≤ t ^ k * bktCorrelationLength b t :=
      mul_le_mul_of_nonneg_left hexp (pow_nonneg ht_pos.le k)

theorem powerLaw_correlation_subalgebraic_control (ν : ℕ) :
    Filter.Tendsto (fun t : ℝ => t ^ (ν + 1) * powerLawCorrelationLength ν t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hid : Filter.Tendsto (fun t : ℝ => t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
  refine hid.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht_ne : t ≠ 0 := ne_of_gt ht
  have hpow_ne : t ^ ν ≠ 0 := pow_ne_zero ν ht_ne
  symm
  unfold powerLawCorrelationLength
  rw [pow_succ, mul_assoc, mul_comm t (t ^ ν)⁻¹, ← mul_assoc, mul_inv_cancel₀ hpow_ne, one_mul]

theorem bkt_beats_every_powerLaw (b : ℝ) (hb : 0 < b) (ν : ℕ) :
    Filter.Tendsto (fun t : ℝ => bktCorrelationLength b t / powerLawCorrelationLength ν t)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  refine (bkt_essential_singularity_superalgebraic b hb ν).congr fun t => ?_
  unfold powerLawCorrelationLength
  rw [div_inv_eq_mul, mul_comm]

theorem bkt_universal_jump_and_essential_singularity :
    (∀ a b : ℝ, ∀ x y : ℝ → ℝ,
      (∀ ℓ ∈ Set.Icc a b, HasDerivAt x (-(y ℓ) ^ 2) ℓ) →
      (∀ ℓ ∈ Set.Icc a b, HasDerivAt y (-(x ℓ) * y ℓ) ℓ) →
      ∀ ℓ ∈ Set.Icc a b, (x ℓ) ^ 2 - (y ℓ) ^ 2 = (x a) ^ 2 - (y a) ^ 2) ∧
    (∀ x₀ : ℝ, 0 < x₀ →
      (∀ ℓ : ℝ, 0 ≤ ℓ →
        HasDerivAt (ktSeparatrix x₀) (-(ktSeparatrix x₀ ℓ) ^ 2) ℓ ∧
        HasDerivAt (ktSeparatrix x₀) (-(ktSeparatrix x₀ ℓ) * ktSeparatrix x₀ ℓ) ℓ) ∧
      Filter.Tendsto (fun ℓ : ℝ => ktStiffness (ktSeparatrix x₀ ℓ))
        Filter.atTop (nhds ktCriticalStiffness)) ∧
    (∀ c r : ℝ, 0 < c → 0 < r → r < 1 →
      0 < ktSuperfluidY c r 0 ∧
      |ktSuperfluidY c r 0| < ktSuperfluidX c r 0 ∧
      (∀ ℓ : ℝ, 0 ≤ ℓ →
        HasDerivAt (ktSuperfluidX c r) (-(ktSuperfluidY c r ℓ) ^ 2) ℓ ∧
        HasDerivAt (ktSuperfluidY c r) (-(ktSuperfluidX c r ℓ) * ktSuperfluidY c r ℓ) ℓ ∧
        ktCriticalStiffness < ktStiffness (ktSuperfluidX c r ℓ))) ∧
    (∀ hbar m kB : ℝ, hbar ≠ 0 →
      nelsonKosterlitzJumpFromHbar hbar m kB =
        nelsonKosterlitzJumpFromPlanck (2 * Real.pi * hbar) m kB) ∧
    PhysProof.TestablePrediction.isConsistent (alpha := PhysProof.BKTUniversalJumpTest) ∧
    (∀ b : ℝ, 0 < b → ∀ k : ℕ,
      Filter.Tendsto (fun t : ℝ => t ^ k * bktCorrelationLength b t)
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop) ∧
    (∀ ν : ℕ,
      Filter.Tendsto (fun t : ℝ => t ^ (ν + 1) * powerLawCorrelationLength ν t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :=
  ⟨fun _ _ _ _ hx hy _ hℓ => kt_rg_hyperbola_invariant hx hy hℓ,
    fun _ hx₀ =>
      let h := ktSeparatrix_solves_rg_and_approaches_critical_stiffness hx₀
      ⟨fun ℓ hℓ => ⟨(h.1 ℓ hℓ).1, (h.1 ℓ hℓ).2.1⟩, h.2⟩,
    fun _ _ hc hr0 hr1 =>
      let h := ktSuperfluid_solves_rg_nontrivial hc hr0 hr1
      ⟨h.1, h.2.1, fun ℓ hℓ => ⟨(h.2.2.1 ℓ hℓ).1, (h.2.2.1 ℓ hℓ).2.1, (h.2.2.1 ℓ hℓ).2.2.2⟩⟩,
    nelsonKosterlitzJump_hbar_eq_planck,
    bkt_bishop_reppy_universal_jump_bridge.2.2,
    bkt_essential_singularity_superalgebraic,
    powerLaw_correlation_subalgebraic_control⟩

end

end PhysProof.Physics.CondensedMatter.BKTUniversalJump

assert_no_sorry PhysProof.Physics.CondensedMatter.BKTUniversalJump.kt_rg_hyperbola_invariant
assert_pure_kernel PhysProof.Physics.CondensedMatter.BKTUniversalJump.kt_rg_hyperbola_invariant
assert_no_sorry PhysProof.Physics.CondensedMatter.BKTUniversalJump.kt_rg_hyperbola_invariant_Ici
assert_pure_kernel PhysProof.Physics.CondensedMatter.BKTUniversalJump.kt_rg_hyperbola_invariant_Ici
assert_no_sorry PhysProof.Physics.CondensedMatter.BKTUniversalJump.kt_superfluid_phase_bound
assert_pure_kernel PhysProof.Physics.CondensedMatter.BKTUniversalJump.kt_superfluid_phase_bound
assert_no_sorry PhysProof.Physics.CondensedMatter.BKTUniversalJump.ktSuperfluid_solves_rg_nontrivial
assert_pure_kernel PhysProof.Physics.CondensedMatter.BKTUniversalJump.ktSuperfluid_solves_rg_nontrivial
assert_no_sorry PhysProof.Physics.CondensedMatter.BKTUniversalJump.ktSeparatrix_solves_rg_and_approaches_critical_stiffness
assert_pure_kernel PhysProof.Physics.CondensedMatter.BKTUniversalJump.ktSeparatrix_solves_rg_and_approaches_critical_stiffness
assert_no_sorry PhysProof.Physics.CondensedMatter.BKTUniversalJump.bkt_bishop_reppy_universal_jump_bridge
assert_pure_kernel PhysProof.Physics.CondensedMatter.BKTUniversalJump.bkt_bishop_reppy_universal_jump_bridge
assert_no_sorry PhysProof.Physics.CondensedMatter.BKTUniversalJump.bkt_essential_singularity_superalgebraic
assert_pure_kernel PhysProof.Physics.CondensedMatter.BKTUniversalJump.bkt_essential_singularity_superalgebraic
assert_no_sorry PhysProof.Physics.CondensedMatter.BKTUniversalJump.bkt_beats_every_powerLaw
assert_pure_kernel PhysProof.Physics.CondensedMatter.BKTUniversalJump.bkt_beats_every_powerLaw
assert_no_sorry PhysProof.Physics.CondensedMatter.BKTUniversalJump.bkt_universal_jump_and_essential_singularity
assert_pure_kernel PhysProof.Physics.CondensedMatter.BKTUniversalJump.bkt_universal_jump_and_essential_singularity
