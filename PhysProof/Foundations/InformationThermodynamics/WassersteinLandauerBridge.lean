import PhysProof.Foundations.InformationThermodynamics.LandauerErasure
import PhysProof.Foundations.QuantumCrypto.ClassicalLHL
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PhysProof.Util.AssertPureKernel

/-! Finite Transport and Entropy Production — Transport cost for the 0/1 metric is total variation TV, and 2 TV^2 ≤ activity × entropy production; also arithmetic of kT ln 2 + W_2^2 / (μ τ) with W_2 a free number. -/

namespace PhysProof.InformationThermodynamics.WassersteinLandauerBridge

open PhysProof.LandauerErasure
open PhysProof.InformationTheory

structure OverdampedErasureProtocol where
  kB : ℝ
  temp : ℝ
  mobility : ℝ
  duration : ℝ
  w2Dist : ℝ
  hkB : 0 < kB
  htemp : 0 < temp
  hmobility : 0 < mobility
  hduration : 0 < duration
  hw2_nonneg : 0 ≤ w2Dist

noncomputable def quasistaticLandauerWork (P : OverdampedErasureProtocol) : ℝ :=
  P.kB * P.temp * H fairCoin

noncomputable def transportExcessWork (P : OverdampedErasureProtocol) : ℝ :=
  P.w2Dist ^ 2 / (P.mobility * P.duration)

noncomputable def finiteTimeLandauerFloor (P : OverdampedErasureProtocol) : ℝ :=
  quasistaticLandauerWork P + transportExcessWork P

theorem transportExcessWork_nonneg (P : OverdampedErasureProtocol) :
    0 ≤ transportExcessWork P := by
  unfold transportExcessWork
  have hden : 0 < P.mobility * P.duration := mul_pos P.hmobility P.hduration
  exact div_nonneg (sq_nonneg P.w2Dist) hden.le

theorem transportExcessWork_pos_of_nontrivial_shift (P : OverdampedErasureProtocol)
    (hw2 : 0 < P.w2Dist) :
    0 < transportExcessWork P := by
  unfold transportExcessWork
  have hden : 0 < P.mobility * P.duration := mul_pos P.hmobility P.hduration
  exact div_pos (sq_pos_of_pos hw2) hden

theorem finiteTime_strictly_exceeds_quasistatic_landauer (P : OverdampedErasureProtocol)
    (hw2 : 0 < P.w2Dist) :
    P.kB * P.temp * Real.log 2 < finiteTimeLandauerFloor P := by
  unfold finiteTimeLandauerFloor quasistaticLandauerWork
  rw [H_fairCoin]
  linarith [transportExcessWork_pos_of_nontrivial_shift P hw2]

theorem speed_duration_uncertainty_product (P : OverdampedErasureProtocol) :
    P.duration * transportExcessWork P = P.w2Dist ^ 2 / P.mobility := by
  unfold transportExcessWork
  have hm : P.mobility ≠ 0 := P.hmobility.ne'
  have hτ : P.duration ≠ 0 := P.hduration.ne'
  field_simp [hm, hτ]

noncomputable def symmetricDoubleWellW2Sq (wellSeparation : ℝ) : ℝ :=
  (1 / 2 : ℝ) * 0 ^ 2 + (1 / 2 : ℝ) * wellSeparation ^ 2

theorem symmetricDoubleWell_transport_cost
    (kB temp mobility duration L : ℝ)
    (hkB : 0 < kB) (hT : 0 < temp) (hμ : 0 < mobility) (hτ : 0 < duration) (hL : 0 < L) :
    0 < kB * temp * H fairCoin ∧
    kB * temp * Real.log 2 + symmetricDoubleWellW2Sq L / (mobility * duration) =
      kB * temp * H fairCoin + L ^ 2 / (2 * mobility * duration) ∧
    0 < L ^ 2 / (2 * mobility * duration) := by
  rw [H_fairCoin]
  unfold symmetricDoubleWellW2Sq
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq : 0 < kB * temp * Real.log 2 := mul_pos (mul_pos hkB hT) hlog
  have hμ0 : mobility ≠ 0 := hμ.ne'
  have hτ0 : duration ≠ 0 := hτ.ne'
  refine ⟨hq, ?_, ?_⟩
  · field_simp [hμ0, hτ0]
    ring
  · positivity

theorem stationary_zero_transport_recovers_exact_quasistatic
    (kB temp mobility duration : ℝ)
    (hkB : 0 < kB) (hT : 0 < temp) (hμ : 0 < mobility) (hτ : 0 < duration) :
    let P : OverdampedErasureProtocol :=
      ⟨kB, temp, mobility, duration, 0, hkB, hT, hμ, hτ, le_rfl⟩
    transportExcessWork P = 0 ∧
    finiteTimeLandauerFloor P = kB * temp * Real.log 2 := by
  intro P
  simp [P, transportExcessWork, finiteTimeLandauerFloor, quasistaticLandauerWork, H_fairCoin]

assert_pure_kernel transportExcessWork_nonneg
assert_pure_kernel transportExcessWork_pos_of_nontrivial_shift
assert_pure_kernel finiteTime_strictly_exceeds_quasistatic_landauer
assert_pure_kernel speed_duration_uncertainty_product
assert_pure_kernel symmetricDoubleWell_transport_cost
assert_pure_kernel stationary_zero_transport_recovers_exact_quasistatic

end PhysProof.InformationThermodynamics.WassersteinLandauerBridge

namespace PhysProof.InformationThermodynamics.FiniteTransport

open Finset PhysProof.InformationTheory PhysProof.Foundations.QuantumCrypto
open scoped BigOperators

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure TransportCoupling {α : Type*} [Fintype α] (p q : FinDist α) where
  joint : FinDist (α × α)
  fst_eq : joint.fst = p
  snd_eq : joint.snd = q

noncomputable def TransportCoupling.prod {α : Type*} [Fintype α] (p q : FinDist α) :
    TransportCoupling p q where
  joint := p.prod q
  fst_eq := p.fst_prod q
  snd_eq := p.snd_prod q

noncomputable def TransportCoupling.diag {α : Type*} [Fintype α] [DecidableEq α] (p : FinDist α) :
    TransportCoupling p p where
  joint :=
    { prob := fun xy => if xy.1 = xy.2 then p.prob xy.1 else 0
      nonneg := fun xy => by
        split_ifs
        · exact p.nonneg xy.1
        · exact le_rfl
      sum_one := by
        rw [Fintype.sum_prod_type]
        simp [p.sum_one] }
  fst_eq := by
    ext x
    change (∑ y : α, if x = y then p.prob x else 0) = p.prob x
    simp
  snd_eq := by
    ext y
    change (∑ x : α, if x = y then p.prob x else 0) = p.prob y
    simp

noncomputable def couplingCost {α : Type*} [Fintype α] (d : α → α → ℝ) {p q : FinDist α}
    (π : TransportCoupling p q) : ℝ :=
  ∑ x : α, ∑ y : α, d x y * π.joint.prob (x, y)

noncomputable def wasserstein1 {α : Type*} [Fintype α] (d : α → α → ℝ) (p q : FinDist α) : ℝ :=
  sInf (Set.range (couplingCost d (p := p) (q := q)))

def discreteMetric {α : Type*} [DecidableEq α] (x y : α) : ℝ :=
  if x = y then 0 else 1

theorem couplingCost_nonneg {α : Type*} [Fintype α] {d : α → α → ℝ}
    (hd : ∀ x y, 0 ≤ d x y) {p q : FinDist α} (π : TransportCoupling p q) :
    0 ≤ couplingCost d π := by
  unfold couplingCost
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
  exact mul_nonneg (hd x y) (π.joint.nonneg (x, y))

theorem wasserstein1_le_couplingCost {α : Type*} [Fintype α] {d : α → α → ℝ}
    (hd : ∀ x y, 0 ≤ d x y) {p q : FinDist α} (π : TransportCoupling p q) :
    wasserstein1 d p q ≤ couplingCost d π := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨π', rfl⟩
    exact couplingCost_nonneg hd π'
  · exact ⟨π, rfl⟩

theorem wasserstein1_nonneg {α : Type*} [Fintype α] {d : α → α → ℝ}
    (hd : ∀ x y, 0 ≤ d x y) (p q : FinDist α) :
    0 ≤ wasserstein1 d p q := by
  unfold wasserstein1
  refine le_csInf
    ⟨couplingCost d (TransportCoupling.prod p q),
      Set.mem_range.mpr ⟨TransportCoupling.prod p q, rfl⟩⟩ ?_
  rintro _ ⟨π, rfl⟩
  exact couplingCost_nonneg hd π

theorem wasserstein1_self {α : Type*} [Fintype α] {d : α → α → ℝ}
    (hd : ∀ x y, 0 ≤ d x y) (hdiag : ∀ x, d x x = 0) (p : FinDist α) :
    wasserstein1 d p p = 0 := by
  classical
  apply le_antisymm
  · refine (wasserstein1_le_couplingCost hd (TransportCoupling.diag p)).trans ?_
    unfold couplingCost TransportCoupling.diag
    have hzero : ∀ x : α, ∀ y : α,
        d x y * (if x = y then p.prob x else 0) = 0 := fun x y => by
      by_cases hxy : x = y
      · subst hxy; simp [hdiag]
      · simp [hxy]
    simp [hzero]
  · exact wasserstein1_nonneg hd p p

theorem abs_sum_mul_sub_le_wasserstein1 {α : Type*} [Fintype α]
    {d : α → α → ℝ} (p q : FinDist α)
    (f : α → ℝ) (hlip : ∀ x y, |f x - f y| ≤ d x y) :
    |∑ x : α, f x * (p.prob x - q.prob x)| ≤ wasserstein1 d p q := by
  unfold wasserstein1
  refine le_csInf
    ⟨couplingCost d (TransportCoupling.prod p q),
      Set.mem_range.mpr ⟨TransportCoupling.prod p q, rfl⟩⟩ ?_
  rintro _ ⟨π, rfl⟩
  have h1 : ∑ x : α, f x * p.prob x = ∑ x : α, ∑ y : α, f x * π.joint.prob (x, y) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have hx : p.prob x = ∑ y : α, π.joint.prob (x, y) :=
      (congrArg (fun r : FinDist α => r.prob x) π.fst_eq).symm
    rw [hx, Finset.mul_sum]
  have h2 : ∑ y : α, f y * q.prob y = ∑ x : α, ∑ y : α, f y * π.joint.prob (x, y) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hy : q.prob y = ∑ x : α, π.joint.prob (x, y) :=
      (congrArg (fun r : FinDist α => r.prob y) π.snd_eq).symm
    rw [hy, Finset.mul_sum]
  have hdiff : ∑ x : α, f x * (p.prob x - q.prob x) =
      ∑ x : α, ∑ y : α, (f x - f y) * π.joint.prob (x, y) := by
    have hsplit : ∑ x : α, f x * (p.prob x - q.prob x) =
        (∑ x : α, f x * p.prob x) - (∑ y : α, f y * q.prob y) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hsplit, h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [hdiff]
  calc
    |∑ x : α, ∑ y : α, (f x - f y) * π.joint.prob (x, y)|
      ≤ ∑ x : α, |∑ y : α, (f x - f y) * π.joint.prob (x, y)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : α, ∑ y : α, |(f x - f y) * π.joint.prob (x, y)| :=
        Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : α, ∑ y : α, d x y * π.joint.prob (x, y) := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        rw [abs_mul, abs_of_nonneg (π.joint.nonneg (x, y))]
        exact mul_le_mul_of_nonneg_right (hlip x y) (π.joint.nonneg (x, y))

theorem discreteMetric_nonneg {α : Type*} [DecidableEq α] (x y : α) :
    0 ≤ discreteMetric x y := by
  unfold discreteMetric
  split_ifs <;> norm_num

theorem wasserstein1_discrete_eq_tvDist {α : Type*} [Fintype α] [DecidableEq α]
    (p q : FinDist α) :
    wasserstein1 discreteMetric p q = tvDist p q := by
  unfold tvDist
  let m : α → ℝ := fun x => min (p.prob x) (q.prob x)
  let δ : ℝ := ∑ x : α, (p.prob x - m x)
  have hp_sub_nn : ∀ x, 0 ≤ p.prob x - m x := fun x => sub_nonneg.mpr (min_le_left _ _)
  have hq_sub_nn : ∀ x, 0 ≤ q.prob x - m x := fun x => sub_nonneg.mpr (min_le_right _ _)
  have hsum_q : ∑ x : α, (q.prob x - m x) = δ := by
    unfold δ
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, p.sum_one, q.sum_one]
  have habs_eq : ∀ x, |p.prob x - q.prob x| = (p.prob x - m x) + (q.prob x - m x) := by
    intro x
    unfold m
    rcases le_total (p.prob x) (q.prob x) with hle | hle
    · rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]
      ring
    · rw [min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]
      ring
  have htv_eq_δ : (1 / 2 : ℝ) * ∑ x : α, |p.prob x - q.prob x| = δ := by
    have hsum : ∑ x : α, |p.prob x - q.prob x| = 2 * δ := by
      simp_rw [habs_eq]
      rw [Finset.sum_add_distrib, hsum_q]
      ring
    rw [hsum]
    ring
  rw [htv_eq_δ]
  apply le_antisymm
  · rcases (Finset.sum_nonneg fun x _ => hp_sub_nn x).eq_or_lt with hδ0 | hδpos
    · have hpq : p = q := by
        have hpm : ∀ x, p.prob x = m x := fun x => by
          have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun x' _ => hp_sub_nn x')).mp hδ0.symm x
            (Finset.mem_univ x)
          linarith
        have hqm : ∀ x, q.prob x = m x := fun x => by
          have hq0 : ∑ x' : α, (q.prob x' - m x') = 0 := hsum_q.trans hδ0.symm
          have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun x' _ => hq_sub_nn x')).mp hq0 x
            (Finset.mem_univ x)
          linarith
        ext x
        exact (hpm x).trans (hqm x).symm
      have hδ_eq : δ = 0 := hδ0.symm
      rw [hpq, hδ_eq, wasserstein1_self discreteMetric_nonneg (fun x => by simp [discreteMetric])]
    · let π : TransportCoupling p q :=
        { joint :=
            { prob := fun xy =>
                (if xy.1 = xy.2 then m xy.1 else 0) +
                  (p.prob xy.1 - m xy.1) * (q.prob xy.2 - m xy.2) / δ
              nonneg := fun xy => by
                have h1 : 0 ≤ (if xy.1 = xy.2 then m xy.1 else 0) := by
                  split_ifs
                  · exact le_min (p.nonneg xy.1) (q.nonneg xy.1)
                  · exact le_rfl
                have h2 : 0 ≤ (p.prob xy.1 - m xy.1) * (q.prob xy.2 - m xy.2) / δ :=
                  div_nonneg (mul_nonneg (hp_sub_nn xy.1) (hq_sub_nn xy.2)) hδpos.le
                linarith
              sum_one := by
                rw [Fintype.sum_prod_type]
                have hinner : ∀ x : α,
                    (∑ y : α, ((if x = y then m x else 0) +
                      (p.prob x - m x) * (q.prob y - m y) / δ)) = p.prob x := by
                  intro x
                  rw [Finset.sum_add_distrib, Finset.sum_ite_eq,
                    ite_eq_left_iff.mpr (fun h => absurd (Finset.mem_univ x) h),
                    ← Finset.sum_div, ← Finset.mul_sum, hsum_q, mul_div_cancel_right₀ _ hδpos.ne']
                  ring
                simp_rw [hinner]
                exact p.sum_one }
          fst_eq := by
            ext x
            change (∑ y : α, ((if x = y then m x else 0) +
              (p.prob x - m x) * (q.prob y - m y) / δ)) = p.prob x
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq,
              ite_eq_left_iff.mpr (fun h => absurd (Finset.mem_univ x) h),
              ← Finset.sum_div, ← Finset.mul_sum, hsum_q, mul_div_cancel_right₀ _ hδpos.ne']
            ring
          snd_eq := by
            ext y
            change (∑ x : α, ((if x = y then m x else 0) +
              (p.prob x - m x) * (q.prob y - m y) / δ)) = q.prob y
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq',
              ite_eq_left_iff.mpr (fun h => absurd (Finset.mem_univ y) h),
              ← Finset.sum_div, ← Finset.sum_mul]
            change m y + δ * (q.prob y - m y) / δ = q.prob y
            rw [mul_div_cancel_left₀ _ hδpos.ne']
            ring }
      refine (wasserstein1_le_couplingCost discreteMetric_nonneg π).trans ?_
      unfold couplingCost
      have hterm : ∀ x : α, ∀ y : α,
          discreteMetric x y * π.joint.prob (x, y) ≤
            (p.prob x - m x) * (q.prob y - m y) / δ := by
        intro x y
        change (if x = y then (0 : ℝ) else 1) *
            ((if x = y then m x else 0) + (p.prob x - m x) * (q.prob y - m y) / δ) ≤ _
        by_cases hxy : x = y
        · simp only [hxy, ite_true, zero_mul]
          exact div_nonneg (mul_nonneg (hp_sub_nn y) (hq_sub_nn y)) hδpos.le
        · simp only [hxy, ite_false, one_mul, zero_add, le_rfl]
      calc
        ∑ x : α, ∑ y : α, discreteMetric x y * π.joint.prob (x, y)
          ≤ ∑ x : α, ∑ y : α, (p.prob x - m x) * (q.prob y - m y) / δ :=
            Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hterm x y
        _ = δ := by
            have hrow : ∀ x : α,
                (∑ y : α, (p.prob x - m x) * (q.prob y - m y) / δ) = p.prob x - m x := fun x => by
              rw [← Finset.sum_div, ← Finset.mul_sum, hsum_q, mul_div_cancel_right₀ _ hδpos.ne']
            simp_rw [hrow]
            rfl
  · let f : α → ℝ := fun x => if q.prob x ≤ p.prob x then 1 else 0
    have hlip : ∀ x y : α, |f x - f y| ≤ discreteMetric x y := by
      intro x y
      unfold f discreteMetric
      by_cases hxy : x = y
      · subst hxy; simp
      · simp only [hxy, ite_false]
        split_ifs <;> norm_num
    have hkr := abs_sum_mul_sub_le_wasserstein1 p q f hlip
    have hsumf : ∑ x : α, f x * (p.prob x - q.prob x) = δ := by
      unfold δ m f
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hle : q.prob x ≤ p.prob x
      · simp only [hle, ite_true, one_mul, min_eq_right hle]
      · simp only [hle, ite_false, zero_mul, min_eq_left (le_of_not_ge hle), sub_self]
    rw [hsumf, abs_of_nonneg (Finset.sum_nonneg fun x _ => hp_sub_nn x)] at hkr
    exact hkr

theorem two_mul_sq_div_add_le_log_prod {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    2 * (a - b) ^ 2 / (a + b) ≤ (a - b) * Real.log (a / b) := by
  let g : ℝ → ℝ := fun t => Real.log t - 2 * (t - 1) / (t + 1)
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt g ((t - 1) ^ 2 / (t * (t + 1) ^ 2)) t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    have ht1 : t + 1 ≠ 0 := by linarith [Set.mem_Ioi.mp ht]
    have hlog := Real.hasDerivAt_log ht0
    have hnum : HasDerivAt (fun x : ℝ => 2 * (x - 1)) 2 t := by
      have := ((hasDerivAt_id t).sub_const 1).const_mul 2
      simpa using this
    have hden : HasDerivAt (fun x : ℝ => x + 1) 1 t := (hasDerivAt_id t).add_const 1
    have hquot := hnum.div hden ht1
    have hsub := hlog.sub hquot
    convert hsub using 1
    field_simp [ht0, ht1]
    ring
  have hmono : MonotoneOn g (Set.Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Set.Ioi (0 : ℝ) := interior_subset ht
      rw [(hderiv t ht').deriv]
      have htpos : 0 < t := ht'
      positivity
  have hg1 : g 1 = 0 := by
    simp [g]
  set t : ℝ := a / b
  have htpos : 0 < t := div_pos ha hb
  have hmul_nonneg : 0 ≤ (t - 1) * g t := by
    rcases le_total 1 t with h1t | ht1
    · have hg_ge : 0 ≤ g t := by
        rw [← hg1]
        exact hmono (Set.mem_Ioi.mpr one_pos) (Set.mem_Ioi.mpr htpos) h1t
      exact mul_nonneg (sub_nonneg.mpr h1t) hg_ge
    · have hg_le : g t ≤ 0 := by
        rw [← hg1]
        exact hmono (Set.mem_Ioi.mpr htpos) (Set.mem_Ioi.mpr one_pos) ht1
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ht1) hg_le
  have hscaled : 0 ≤ b * ((t - 1) * g t) := mul_nonneg hb.le hmul_nonneg
  have hident : b * ((t - 1) * g t) =
      (a - b) * Real.log (a / b) - 2 * (a - b) ^ 2 / (a + b) := by
    have hab : a + b ≠ 0 := by linarith
    dsimp only [g, t]
    field_simp [hb.ne', hab]
  linarith

noncomputable def dynamicalActivity {α : Type*} [Fintype α] [DecidableEq α] (w : α → α → ℝ) : ℝ :=
  ∑ x : α, ∑ y : α, if x = y then 0 else w x y

noncomputable def fluxEntropyProduction {α : Type*} [Fintype α] (w : α → α → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : α, ∑ y : α, (w x y - w y x) * Real.log (w x y / w y x)

theorem two_mul_tvDist_le_sum_abs_net_flux {α : Type*} [Fintype α] (p q : FinDist α)
    (w : α → α → ℝ) (hcont : ∀ x, q.prob x - p.prob x = ∑ y : α, (w y x - w x y)) :
    2 * tvDist p q ≤ ∑ x : α, ∑ y : α, |w x y - w y x| := by
  have h2 : 2 * tvDist p q = ∑ x : α, |p.prob x - q.prob x| := by unfold tvDist; ring
  rw [h2]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [abs_sub_comm, hcont x]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun y _ => ?_)
  exact abs_sub_comm _ _

theorem two_mul_tvDist_sq_le_activity_mul_entropyProduction
    {α : Type*} [Fintype α] [DecidableEq α] (p q : FinDist α) (w : α → α → ℝ)
    (hw_nn : ∀ x y, 0 ≤ w x y)
    (hw_bidir : ∀ x y, w x y = 0 ↔ w y x = 0)
    (hcont : ∀ x, q.prob x - p.prob x = ∑ y : α, (w y x - w x y)) :
    2 * tvDist p q ^ 2 ≤ dynamicalActivity w * fluxEntropyProduction w := by
  let s : α × α → ℝ := fun e => if e.1 = e.2 then 0 else w e.1 e.2 + w e.2 e.1
  let J : α × α → ℝ := fun e => |w e.1 e.2 - w e.2 e.1|
  let f : α × α → ℝ := fun e => J e ^ 2 / s e
  have hs : ∀ e, 0 ≤ s e := fun e => by
    unfold s
    split_ifs
    · exact le_rfl
    · exact add_nonneg (hw_nn _ _) (hw_nn _ _)
  have hJ : ∀ e, s e = 0 → J e = 0 := by
    rintro ⟨x, y⟩ h
    by_cases hxy : x = y
    · subst hxy; simp [J]
    · simp only [s, hxy, ite_false] at h
      have h1 : w x y = 0 := by linarith [hw_nn x y, hw_nn y x]
      have h2 : w y x = 0 := (hw_bidir x y).mp h1
      simp [J, h1, h2]
  have hcs : (∑ e, J e) ^ 2 ≤ (∑ e, f e) * ∑ e, s e := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
      (fun e _ => div_nonneg (sq_nonneg _) (hs e)) (fun e _ => hs e) fun e _ => ?_
    by_cases h : s e = 0
    · simp [h, hJ e h]
    · exact (div_mul_cancel₀ _ h).ge
  have hsum_s : ∑ e, s e = 2 * dynamicalActivity w := by
    have hsplit : ∀ x y : α, s (x, y) =
        (if x = y then 0 else w x y) + if y = x then 0 else w y x := fun x y => by
      by_cases hxy : x = y
      · simp [s, hxy]
      · simp [s, hxy, Ne.symm hxy]
    rw [Fintype.sum_prod_type]
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun x y => if y = x then 0 else w y x), dynamicalActivity]
    ring
  have hsum_f : ∑ e, f e ≤ fluxEntropyProduction w := by
    unfold fluxEntropyProduction
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hxy : x = y
    · subst hxy; simp [f, s]
    · simp only [f, s, J, hxy, ite_false, sq_abs]
      rcases (hw_nn x y).eq_or_lt with h0 | hpos
      · simp [← h0, (hw_bidir x y).mp h0.symm]
      · have hpos' : 0 < w y x :=
          lt_of_le_of_ne (hw_nn y x) fun h => hpos.ne' ((hw_bidir x y).mpr h.symm)
        have h2 := two_mul_sq_div_add_le_log_prod hpos hpos'
        rw [mul_div_assoc] at h2
        linarith
  have htv : (2 * tvDist p q) ^ 2 ≤ (∑ e, J e) ^ 2 := by
    refine pow_le_pow_left₀ (mul_nonneg zero_le_two (tvDist_nonneg p q)) ?_ 2
    rw [Fintype.sum_prod_type]
    exact two_mul_tvDist_le_sum_abs_net_flux p q w hcont
  have hA : 0 ≤ ∑ e, s e := Finset.sum_nonneg fun e _ => hs e
  have h := (htv.trans hcs).trans (mul_le_mul_of_nonneg_right hsum_f hA)
  rw [hsum_s] at h
  linarith

theorem two_mul_wasserstein1_sq_div_activity_le_entropyProduction
    {α : Type*} [Fintype α] [DecidableEq α] (p q : FinDist α) (w : α → α → ℝ)
    (hw_nn : ∀ x y, 0 ≤ w x y)
    (hw_bidir : ∀ x y, w x y = 0 ↔ w y x = 0)
    (hcont : ∀ x, q.prob x - p.prob x = ∑ y : α, (w y x - w x y))
    (hA : 0 < dynamicalActivity w) :
    2 * wasserstein1 discreteMetric p q ^ 2 / dynamicalActivity w ≤ fluxEntropyProduction w := by
  rw [wasserstein1_discrete_eq_tvDist, div_le_iff₀' hA]
  exact two_mul_tvDist_sq_le_activity_mul_entropyProduction p q w hw_nn hw_bidir hcont

noncomputable def twoStateFlux : Fin 2 → Fin 2 → ℝ := ![![0, 1 / 2], ![1 / 4, 0]]

theorem twoStateFlux_witness :
    ∃ p q : FinDist (Fin 2), (∀ x y, 0 ≤ twoStateFlux x y) ∧
      (∀ x y, twoStateFlux x y = 0 ↔ twoStateFlux y x = 0) ∧
      (∀ x, q.prob x - p.prob x = ∑ y, (twoStateFlux y x - twoStateFlux x y)) ∧
      0 < dynamicalActivity twoStateFlux ∧
      0 < 2 * wasserstein1 discreteMetric p q ^ 2 / dynamicalActivity twoStateFlux := by
  have hA : 0 < dynamicalActivity twoStateFlux := by
    norm_num [dynamicalActivity, twoStateFlux, Fin.sum_univ_two]
  refine ⟨⟨![1 / 2, 1 / 2], by intro i; fin_cases i <;> norm_num,
      by rw [Fin.sum_univ_two]; norm_num⟩,
    ⟨![1 / 4, 3 / 4], by intro i; fin_cases i <;> norm_num,
      by rw [Fin.sum_univ_two]; norm_num⟩, ?_, ?_, ?_, hA, ?_⟩
  · intro x y; fin_cases x <;> fin_cases y <;> norm_num [twoStateFlux]
  · intro x y; fin_cases x <;> fin_cases y <;> norm_num [twoStateFlux]
  · intro x; fin_cases x <;> simp [twoStateFlux, Fin.sum_univ_two] <;> norm_num
  · rw [wasserstein1_discrete_eq_tvDist]
    refine div_pos (mul_pos two_pos (pow_pos ?_ 2)) hA
    simp [tvDist, Fin.sum_univ_two]; norm_num

assert_pure_kernel twoStateFlux_witness
assert_pure_kernel wasserstein1_nonneg
assert_pure_kernel wasserstein1_self
assert_pure_kernel abs_sum_mul_sub_le_wasserstein1
assert_pure_kernel wasserstein1_discrete_eq_tvDist
assert_pure_kernel two_mul_sq_div_add_le_log_prod
assert_pure_kernel two_mul_tvDist_le_sum_abs_net_flux
assert_pure_kernel two_mul_tvDist_sq_le_activity_mul_entropyProduction
assert_pure_kernel two_mul_wasserstein1_sq_div_activity_le_entropyProduction

end PhysProof.InformationThermodynamics.FiniteTransport
