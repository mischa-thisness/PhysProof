import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Max
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel
import PhysProof.Foundations.InformationThermodynamics.LandauerErasure
import PhysProof.Foundations.InformationThermodynamics.SpaceBoundedCellProbeThermo
import PhysProof.Foundations.InformationThermodynamics.WassersteinLandauerBridge
import PhysProof.Foundations.AlgorithmicInfo.AsymptoticTwoPartMDL
import PhysProof.Foundations.Interpretability.ParetoMDL

/-! Physical Description Length — Three-channel erasure, Wasserstein-2 layer-clock transport, and register-retention AM-GM dissipation floor with finite thermodynamic-MDL Pareto optimum. -/

set_option linter.style.longLine false

namespace PhysProof.InformationThermodynamics.PhysicalDescriptionLength

open Real Finset
open PhysProof.InformationTheory PhysProof.Interpretability
open PhysProof.LandauerErasure PhysProof.CanonicalFeedback
open PhysProof.InformationThermodynamics.SpaceBoundedCellProbeThermo
open PhysProof.InformationThermodynamics.WassersteinLandauerBridge
open PhysProof.InformationTheory.VariationalMDL
open PhysProof.AlgorithmicInfo.AsymptoticTwoPartMDL
open scoped BigOperators

structure PhysicalEncoderThermoSpec where
  vocabSize : ℕ
  kB : ℝ
  temp : ℝ
  mobility : ℝ
  wMin : ℝ
  holdPower : ℝ
  hkB : 0 < kB
  htemp : 0 < temp
  hmobility : 0 < mobility
  hwMin : 0 < wMin
  hholdPower : 0 < holdPower

noncomputable def overwriteErasureFloor (P : PhysicalEncoderThermoSpec)
    (nErase : ℕ) (ε : ℝ) : ℝ :=
  (nErase : ℝ) * (P.kB * P.temp * (Real.log 2 - Real.binEntropy ε))

noncomputable def spaceCappedErasureFloor (P : PhysicalEncoderThermoSpec)
    (histBits : ℝ) (R_s w : ℕ) : ℝ :=
  P.kB * P.temp * Real.log 2 * max 0 (histBits - ((R_s * w : ℕ) : ℝ))

noncomputable def layerProtocol (P : PhysicalEncoderThermoSpec)
    (τ_layer : ℝ) (hτ : 0 < τ_layer) : OverdampedErasureProtocol where
  kB := P.kB
  temp := P.temp
  mobility := P.mobility
  duration := τ_layer
  w2Dist := P.wMin
  hkB := P.hkB
  htemp := P.htemp
  hmobility := P.hmobility
  hduration := hτ
  hw2_nonneg := P.hwMin.le

noncomputable def layerTransportWork (P : PhysicalEncoderThermoSpec)
    (R_t : ℕ) (τ_layer : ℝ) : ℝ :=
  ((R_t + 2 : ℕ) : ℝ) * (P.wMin ^ 2 / (P.mobility * τ_layer))

theorem layerTransportWork_eq_protocol_sum (P : PhysicalEncoderThermoSpec)
    (R_t : ℕ) (τ_layer : ℝ) (hτ : 0 < τ_layer) :
    layerTransportWork P R_t τ_layer =
      ∑ _i : Fin (R_t + 2), transportExcessWork (layerProtocol P τ_layer hτ) := by
  unfold layerTransportWork transportExcessWork layerProtocol
  simp [Finset.sum_const, nsmul_eq_mul]

theorem layerTransportWork_total_latency (P : PhysicalEncoderThermoSpec)
    (R_t : ℕ) (τ_layer : ℝ) (hτ : 0 < τ_layer) :
    let τ_total := ((R_t + 2 : ℕ) : ℝ) * τ_layer
    layerTransportWork P R_t τ_layer =
      ((R_t + 2 : ℕ) : ℝ) ^ 2 * P.wMin ^ 2 / (P.mobility * τ_total) := by
  intro τ_total
  unfold layerTransportWork
  have hRt : ((R_t + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hμ : P.mobility ≠ 0 := P.hmobility.ne'
  have hτ0 : τ_layer ≠ 0 := hτ.ne'
  dsimp only [τ_total]
  field_simp [hRt, hμ, hτ0]

theorem layerTransportWork_nonuniform_cauchy_schwarz (P : PhysicalEncoderThermoSpec)
    (R_t : ℕ) (τ : Fin (R_t + 2) → ℝ) (hτ : ∀ i, 0 < τ i) :
    let τ_total := ∑ i : Fin (R_t + 2), τ i
    ((R_t + 2 : ℕ) : ℝ) ^ 2 * P.wMin ^ 2 / (P.mobility * τ_total) ≤
      ∑ i : Fin (R_t + 2), (P.wMin ^ 2 / (P.mobility * τ i)) := by
  intro τ_total
  have hτ_tot_pos : 0 < τ_total :=
    Finset.sum_pos (fun i _ => hτ i) Finset.univ_nonempty
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (R_t + 2)))
    (fun i => Real.sqrt (τ i)) (fun i => 1 / Real.sqrt (τ i))
  have hlhs : (∑ i : Fin (R_t + 2), Real.sqrt (τ i) * (1 / Real.sqrt (τ i))) =
      ((R_t + 2 : ℕ) : ℝ) := by
    have h1 : ∀ i ∈ (Finset.univ : Finset (Fin (R_t + 2))),
        Real.sqrt (τ i) * (1 / Real.sqrt (τ i)) = (1 : ℝ) := fun i _ => by
      have hs : Real.sqrt (τ i) ≠ 0 := (Real.sqrt_pos.mpr (hτ i)).ne'
      field_simp [hs]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  have hr1 : (∑ i : Fin (R_t + 2), Real.sqrt (τ i) ^ 2) = τ_total := by
    refine Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hτ i).le
  have hr2 : (∑ i : Fin (R_t + 2), (1 / Real.sqrt (τ i)) ^ 2) =
      ∑ i : Fin (R_t + 2), (1 / τ i) := by
    refine Finset.sum_congr rfl fun i _ => by
      rw [div_pow, one_pow, Real.sq_sqrt (hτ i).le]
  rw [hlhs, hr1, hr2] at hcs
  have hdiv : ((R_t + 2 : ℕ) : ℝ) ^ 2 / τ_total ≤ ∑ i : Fin (R_t + 2), (1 / τ i) :=
    (div_le_iff₀ hτ_tot_pos).mpr (by linarith)
  have hfac_nn : 0 ≤ P.wMin ^ 2 / P.mobility := div_nonneg (sq_nonneg _) P.hmobility.le
  have hmul := mul_le_mul_of_nonneg_left hdiv hfac_nn
  rw [Finset.mul_sum] at hmul
  have hleft : P.wMin ^ 2 / P.mobility * (((R_t + 2 : ℕ) : ℝ) ^ 2 / τ_total) =
      ((R_t + 2 : ℕ) : ℝ) ^ 2 * P.wMin ^ 2 / (P.mobility * τ_total) := by
    field_simp [P.hmobility.ne', hτ_tot_pos.ne']
  have hright : (∑ i : Fin (R_t + 2), P.wMin ^ 2 / P.mobility * (1 / τ i)) =
      ∑ i : Fin (R_t + 2), (P.wMin ^ 2 / (P.mobility * τ i)) := by
    refine Finset.sum_congr rfl fun i _ => by
      field_simp [P.hmobility.ne', (hτ i).ne']
  rwa [hleft, hright] at hmul

noncomputable def registerRetentionEnergy (P : PhysicalEncoderThermoSpec)
    (R_t R_s : ℕ) (τ_layer : ℝ) : ℝ :=
  ((P.vocabSize + R_s + 3 : ℕ) : ℝ) * ((R_t + 2 : ℕ) : ℝ) * P.holdPower * τ_layer

noncomputable def dynamicDissipation (P : PhysicalEncoderThermoSpec)
    (R_t R_s : ℕ) (τ_layer : ℝ) : ℝ :=
  layerTransportWork P R_t τ_layer + registerRetentionEnergy P R_t R_s τ_layer

noncomputable def threeChannelDissipation (P : PhysicalEncoderThermoSpec)
    (nErase : ℕ) (ε : ℝ) (R_t R_s : ℕ) (τ_layer : ℝ) : ℝ :=
  overwriteErasureFloor P nErase ε + dynamicDissipation P R_t R_s τ_layer

noncomputable def dynamicDissipationFloor (P : PhysicalEncoderThermoSpec)
    (R_t R_s : ℕ) : ℝ :=
  2 * ((R_t + 2 : ℕ) : ℝ) * P.wMin *
    Real.sqrt (((P.vocabSize + R_s + 3 : ℕ) : ℝ) * P.holdPower / P.mobility)

noncomputable def optimalLayerDuration (P : PhysicalEncoderThermoSpec) (R_s : ℕ) : ℝ :=
  P.wMin / Real.sqrt (((P.vocabSize + R_s + 3 : ℕ) : ℝ) * P.holdPower * P.mobility)

theorem optimalLayerDuration_pos (P : PhysicalEncoderThermoSpec) (R_s : ℕ) :
    0 < optimalLayerDuration P R_s := by
  unfold optimalLayerDuration
  have hreg : (0 : ℝ) < ((P.vocabSize + R_s + 3 : ℕ) : ℝ) := by positivity
  exact div_pos P.hwMin (Real.sqrt_pos.mpr (mul_pos (mul_pos hreg P.hholdPower) P.hmobility))

theorem bennett_reversible_channelA_zero
    {S B : Type} [Fintype S] [Fintype B]
    (E : B → ℝ) (perm : S ≃ S) (p : FinDist S) (b : FinDist B) :
    LandauerErasure.bathHeat E (perm.prodCongr (Equiv.refl B)) p b = 0 :=
  bathHeat_system_bijection E perm p b

theorem space_capped_channelA_positive_bridge
    {Hist B : Type} [Fintype Hist] [DecidableEq Hist] [Fintype B] [Nonempty B]
    (R_s w : ℕ) (β : ℝ) (hβ : 0 < β) (E : B → ℝ) (p_hist : FinDist Hist)
    (U : (Hist × B) ≃ (Hist × B)) (embed : PhysProof.LandauerSiliconBridge.BitReg (R_s * w) → Hist)
    (ε : ℝ) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2)
    (hleak : ∑ x ∈ (Finset.univ.image embed)ᶜ, (finalJoint U p_hist (gibbs β E)).fst.prob x ≤ ε)
    (hmarg : (R_s * w : ℝ) * Real.log 2 + Real.binEntropy ε +
      ε * Real.log (Fintype.card Hist : ℝ) < H p_hist) :
    LandauerErasure.bathHeat E U p_hist (gibbs β E) ≥
      (H p_hist - (R_s * w : ℝ) * Real.log 2 - Real.binEntropy ε -
        ε * Real.log (Fintype.card Hist : ℝ)) / β ∧
    0 < LandauerErasure.bathHeat E U p_hist (gibbs β E) := by
  have h := space_capped_online_landauer_floor R_s w β hβ E p_hist U embed ε hε0 hε hleak hmarg
  exact ⟨h.2.2.1, h.2.2.2⟩

theorem overwriteErasureFloor_nonneg (P : PhysicalEncoderThermoSpec)
    (nErase : ℕ) (ε : ℝ) :
    0 ≤ overwriteErasureFloor P nErase ε := by
  unfold overwriteErasureFloor
  have hbin : Real.binEntropy ε ≤ Real.log 2 := Real.binEntropy_le_log_two
  have hdiff : 0 ≤ Real.log 2 - Real.binEntropy ε := by linarith
  have hpos : 0 ≤ P.kB * P.temp * (Real.log 2 - Real.binEntropy ε) :=
    mul_nonneg (mul_nonneg P.hkB.le P.htemp.le) hdiff
  exact mul_nonneg (Nat.cast_nonneg nErase) hpos

theorem three_channel_amgm_lower_bound (P : PhysicalEncoderThermoSpec)
    (R_t R_s : ℕ) (τ_layer : ℝ) (hτ : 0 < τ_layer) :
    dynamicDissipationFloor P R_t R_s ≤ dynamicDissipation P R_t R_s τ_layer := by
  set Rreg : ℝ := ((P.vocabSize + R_s + 3 : ℕ) : ℝ)
  set Lcnt : ℝ := ((R_t + 2 : ℕ) : ℝ)
  have hRreg : 0 < Rreg := by positivity
  have hLcnt : 0 < Lcnt := by positivity
  have hμ : 0 < P.mobility := P.hmobility
  have hPh : 0 < P.holdPower := P.hholdPower
  have hw : 0 < P.wMin := P.hwMin
  set a : ℝ := P.wMin / Real.sqrt (P.mobility * τ_layer)
  set b : ℝ := Real.sqrt (Rreg * P.holdPower * τ_layer)
  have ha2 : a ^ 2 = P.wMin ^ 2 / (P.mobility * τ_layer) := by
    unfold a
    rw [div_pow, Real.sq_sqrt (mul_pos hμ hτ).le]
  have hb2 : b ^ 2 = Rreg * P.holdPower * τ_layer := by
    unfold b
    exact Real.sq_sqrt (mul_pos (mul_pos hRreg hPh) hτ).le
  have hab : a * b = P.wMin * Real.sqrt (Rreg * P.holdPower / P.mobility) := by
    unfold a b
    have hsqrt_div : Real.sqrt (Rreg * P.holdPower * τ_layer) / Real.sqrt (P.mobility * τ_layer) =
        Real.sqrt (Rreg * P.holdPower / P.mobility) := by
      rw [← Real.sqrt_div (mul_pos (mul_pos hRreg hPh) hτ).le]
      congr 1
      field_simp [hμ.ne', hτ.ne']
    rw [div_mul_eq_mul_div, mul_div_assoc, hsqrt_div]
  have hsq : 0 ≤ (a - b) ^ 2 := sq_nonneg (a - b)
  have hper : 2 * P.wMin * Real.sqrt (Rreg * P.holdPower / P.mobility) ≤
      P.wMin ^ 2 / (P.mobility * τ_layer) + Rreg * P.holdPower * τ_layer := by
    nlinarith [ha2, hb2, hab, hsq]
  have hmul := mul_le_mul_of_nonneg_left hper hLcnt.le
  unfold dynamicDissipationFloor dynamicDissipation layerTransportWork registerRetentionEnergy
  dsimp only [Rreg, Lcnt] at hmul ⊢
  nlinarith

theorem threeChannelDissipation_ge_erasure_add_floor (P : PhysicalEncoderThermoSpec)
    (nErase : ℕ) (ε : ℝ) (R_t R_s : ℕ) (τ_layer : ℝ) (hτ : 0 < τ_layer) :
    overwriteErasureFloor P nErase ε + dynamicDissipationFloor P R_t R_s ≤
      threeChannelDissipation P nErase ε R_t R_s τ_layer ∧
    dynamicDissipationFloor P R_t R_s ≤
      threeChannelDissipation P nErase ε R_t R_s τ_layer := by
  have ham := three_channel_amgm_lower_bound P R_t R_s τ_layer hτ
  have her := overwriteErasureFloor_nonneg P nErase ε
  unfold threeChannelDissipation
  exact ⟨by linarith, by linarith⟩

theorem dynamicDissipation_attained_at_optimal_duration (P : PhysicalEncoderThermoSpec)
    (R_t R_s : ℕ) :
    dynamicDissipation P R_t R_s (optimalLayerDuration P R_s) =
      dynamicDissipationFloor P R_t R_s := by
  set Rreg : ℝ := ((P.vocabSize + R_s + 3 : ℕ) : ℝ)
  set Lcnt : ℝ := ((R_t + 2 : ℕ) : ℝ)
  have hRreg : 0 < Rreg := by positivity
  have hμ : 0 < P.mobility := P.hmobility
  have hPh : 0 < P.holdPower := P.hholdPower
  have hw : 0 < P.wMin := P.hwMin
  set sProd : ℝ := Real.sqrt (Rreg * P.holdPower * P.mobility)
  have hsProd_pos : 0 < sProd := Real.sqrt_pos.mpr (mul_pos (mul_pos hRreg hPh) hμ)
  have hsProd_sq : sProd ^ 2 = Rreg * P.holdPower * P.mobility :=
    Real.sq_sqrt (mul_pos (mul_pos hRreg hPh) hμ).le
  have hsqrt_rel : Real.sqrt (Rreg * P.holdPower / P.mobility) = sProd / P.mobility := by
    have hdiv : Rreg * P.holdPower / P.mobility =
        (Rreg * P.holdPower * P.mobility) / (P.mobility ^ 2) := by
      field_simp [hμ.ne']
    rw [hdiv, Real.sqrt_div (mul_pos (mul_pos hRreg hPh) hμ).le, Real.sqrt_sq hμ.le]
  unfold dynamicDissipation layerTransportWork registerRetentionEnergy dynamicDissipationFloor
    optimalLayerDuration
  dsimp only [Rreg, Lcnt, sProd] at hsProd_pos hsProd_sq hsqrt_rel ⊢
  rw [hsqrt_rel]
  have h1 : P.wMin ^ 2 / (P.mobility * (P.wMin / sProd)) = P.wMin * (sProd / P.mobility) := by
    dsimp only [sProd]
    field_simp [hμ.ne', hw.ne', hsProd_pos.ne']
  have h2 : ((P.vocabSize + R_s + 3 : ℕ) : ℝ) * ((R_t + 2 : ℕ) : ℝ) * P.holdPower *
        (P.wMin / Real.sqrt (((P.vocabSize + R_s + 3 : ℕ) : ℝ) * P.holdPower * P.mobility)) =
      ((R_t + 2 : ℕ) : ℝ) * P.wMin *
        (Real.sqrt (((P.vocabSize + R_s + 3 : ℕ) : ℝ) * P.holdPower * P.mobility) / P.mobility) := by
    field_simp [hμ.ne', hsProd_pos.ne']
    have hsq : Real.sqrt (((P.vocabSize + R_s + 3 : ℕ) : ℝ) * P.holdPower * P.mobility) *
        Real.sqrt (((P.vocabSize + R_s + 3 : ℕ) : ℝ) * P.holdPower * P.mobility) =
        ((P.vocabSize + R_s + 3 : ℕ) : ℝ) * P.holdPower * P.mobility := by
      rw [← sq, hsProd_sq]
    nlinarith [hsq]
  dsimp only [Rreg, Lcnt, sProd] at h1
  rw [h1, h2]
  ring

theorem dynamicDissipationFloor_diverges_in_Rt (P : PhysicalEncoderThermoSpec)
    (R_s : ℕ) (B : ℝ) :
    ∃ R_t : ℕ, B < dynamicDissipationFloor P R_t R_s := by
  have hreg : (0 : ℝ) < ((P.vocabSize + R_s + 3 : ℕ) : ℝ) := by positivity
  have hc : 0 < 2 * P.wMin *
      Real.sqrt (((P.vocabSize + R_s + 3 : ℕ) : ℝ) * P.holdPower / P.mobility) :=
    mul_pos (mul_pos two_pos P.hwMin)
      (Real.sqrt_pos.mpr (div_pos (mul_pos hreg P.hholdPower) P.hmobility))
  obtain ⟨n, hn⟩ := exists_nat_gt (B / (2 * P.wMin *
      Real.sqrt (((P.vocabSize + R_s + 3 : ℕ) : ℝ) * P.holdPower / P.mobility)))
  refine ⟨n, ?_⟩
  unfold dynamicDissipationFloor
  have h1 := (div_lt_iff₀ hc).mp hn
  have h2 : (n : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ n + 2)
  nlinarith

theorem dynamicDissipationFloor_diverges_in_Rs (P : PhysicalEncoderThermoSpec)
    (R_t : ℕ) (B : ℝ) :
    ∃ R_s : ℕ, B < dynamicDissipationFloor P R_t R_s := by
  have hL : (0 : ℝ) < 2 * ((R_t + 2 : ℕ) : ℝ) * P.wMin := by
    have hw := P.hwMin
    positivity
  have hrate : 0 < P.holdPower / P.mobility := div_pos P.hholdPower P.hmobility
  set target : ℝ := (max 0 B / (2 * ((R_t + 2 : ℕ) : ℝ) * P.wMin)) ^ 2 / (P.holdPower / P.mobility)
  obtain ⟨n, hn⟩ := exists_nat_gt target
  refine ⟨n, ?_⟩
  unfold dynamicDissipationFloor
  have hreg_gt : target < ((P.vocabSize + n + 3 : ℕ) : ℝ) := by
    have hle : (n : ℝ) ≤ ((P.vocabSize + n + 3 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n ≤ P.vocabSize + n + 3)
    linarith
  have hrad_gt : (max 0 B / (2 * ((R_t + 2 : ℕ) : ℝ) * P.wMin)) ^ 2 <
      ((P.vocabSize + n + 3 : ℕ) : ℝ) * P.holdPower / P.mobility := by
    have h1 := (div_lt_iff₀ hrate).mp hreg_gt
    have heq : ((P.vocabSize + n + 3 : ℕ) : ℝ) * (P.holdPower / P.mobility) =
        ((P.vocabSize + n + 3 : ℕ) : ℝ) * P.holdPower / P.mobility := by ring
    linarith
  have hsqrt_gt : max 0 B / (2 * ((R_t + 2 : ℕ) : ℝ) * P.wMin) <
      Real.sqrt (((P.vocabSize + n + 3 : ℕ) : ℝ) * P.holdPower / P.mobility) := by
    have hnn : 0 ≤ max 0 B / (2 * ((R_t + 2 : ℕ) : ℝ) * P.wMin) :=
      div_nonneg (le_max_left 0 B) hL.le
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hrad_gt
  have hmul := (div_lt_iff₀ hL).mp hsqrt_gt
  have hB : B ≤ max 0 B := le_max_right 0 B
  linarith

theorem finite_thermo_mdl_pareto_optimum (P : PhysicalEncoderThermoSpec)
    (mdlBits : ℕ → ℕ → ℝ) (hmdl_nn : ∀ R_t R_s, 0 ≤ mdlBits R_t R_s)
    (lam : ℝ) (hlam : 0 < lam) :
    let obj : ℕ → ℕ → ℝ → ℝ := fun R_t R_s τ => mdlBits R_t R_s + lam * dynamicDissipation P R_t R_s τ
    ∃ (R_t_opt R_s_opt : ℕ) (τ_opt : ℝ),
      0 < τ_opt ∧
      (∀ (R_t R_s : ℕ) (τ : ℝ), 0 < τ → obj R_t_opt R_s_opt τ_opt ≤ obj R_t R_s τ) ∧
      let S_front : Set (ℝ × ℝ) :=
        {q | ∃ (R_t R_s : ℕ) (τ : ℝ), 0 < τ ∧ q = (dynamicDissipation P R_t R_s τ, mdlBits R_t R_s)}
      Minimal (· ∈ S_front) (dynamicDissipation P R_t_opt R_s_opt τ_opt, mdlBits R_t_opt R_s_opt) := by
  intro obj
  set M0 : ℝ := mdlBits 0 0 + lam * dynamicDissipationFloor P 0 0
  have hM0_nn : 0 ≤ M0 := by
    have h0 := hmdl_nn 0 0
    have hd : 0 ≤ dynamicDissipationFloor P 0 0 := by
      unfold dynamicDissipationFloor
      have hw := P.hwMin.le
      positivity
    nlinarith
  have hbase_rate : 0 < 2 * P.wMin * Real.sqrt (P.holdPower / P.mobility) :=
    mul_pos (mul_pos two_pos P.hwMin)
      (Real.sqrt_pos.mpr (div_pos P.hholdPower P.hmobility))
  set B_t : ℕ := ⌈M0 / (lam * (2 * P.wMin * Real.sqrt (P.holdPower / P.mobility)))⌉₊ + 1
  have hRt_bound : ∀ R_t R_s, B_t ≤ R_t → M0 < lam * dynamicDissipationFloor P R_t R_s := by
    intro R_t R_s hRt
    have hreg1 : (1 : ℝ) ≤ ((P.vocabSize + R_s + 3 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ P.vocabSize + R_s + 3)
    have hsqrt_ge : Real.sqrt (P.holdPower / P.mobility) ≤
        Real.sqrt (((P.vocabSize + R_s + 3 : ℕ) : ℝ) * P.holdPower / P.mobility) := by
      refine Real.sqrt_le_sqrt ?_
      have hdiv_nn : 0 ≤ P.holdPower / P.mobility := div_nonneg P.hholdPower.le P.hmobility.le
      calc P.holdPower / P.mobility
          = 1 * (P.holdPower / P.mobility) := (one_mul _).symm
        _ ≤ ((P.vocabSize + R_s + 3 : ℕ) : ℝ) * (P.holdPower / P.mobility) :=
            mul_le_mul_of_nonneg_right hreg1 hdiv_nn
        _ = ((P.vocabSize + R_s + 3 : ℕ) : ℝ) * P.holdPower / P.mobility := by ring
    have hfloor_ge : ((R_t + 2 : ℕ) : ℝ) * (2 * P.wMin * Real.sqrt (P.holdPower / P.mobility)) ≤
        dynamicDissipationFloor P R_t R_s := by
      unfold dynamicDissipationFloor
      have hfac_nn : 0 ≤ 2 * ((R_t + 2 : ℕ) : ℝ) * P.wMin := by
        have hw := P.hwMin.le
        positivity
      have hmul := mul_le_mul_of_nonneg_left hsqrt_ge hfac_nn
      linarith
    have hceil : M0 / (lam * (2 * P.wMin * Real.sqrt (P.holdPower / P.mobility))) < (B_t : ℝ) := by
      have h1 := Nat.le_ceil (M0 / (lam * (2 * P.wMin * Real.sqrt (P.holdPower / P.mobility))))
      push_cast [B_t]
      linarith
    have hRt_gt : M0 / (lam * (2 * P.wMin * Real.sqrt (P.holdPower / P.mobility))) <
        ((R_t + 2 : ℕ) : ℝ) := by
      have hle : (B_t : ℝ) ≤ ((R_t + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : B_t ≤ R_t + 2)
      linarith
    have hden_pos : 0 < lam * (2 * P.wMin * Real.sqrt (P.holdPower / P.mobility)) :=
      mul_pos hlam hbase_rate
    have hstrict := (div_lt_iff₀ hden_pos).mp hRt_gt
    nlinarith [mul_le_mul_of_nonneg_left hfloor_ge hlam.le]
  have hL0_pos : 0 < lam * (4 * P.wMin) := mul_pos hlam (mul_pos (by norm_num) P.hwMin)
  have hrate_pos : 0 < P.holdPower / P.mobility := div_pos P.hholdPower P.hmobility
  set B_s : ℕ := ⌈(M0 / (lam * (4 * P.wMin))) ^ 2 / (P.holdPower / P.mobility)⌉₊ + 1
  have hRs_bound : ∀ R_t R_s, B_s ≤ R_s → M0 < lam * dynamicDissipationFloor P R_t R_s := by
    intro R_t R_s hRs
    have hceil : (M0 / (lam * (4 * P.wMin))) ^ 2 / (P.holdPower / P.mobility) < (B_s : ℝ) := by
      have h1 := Nat.le_ceil ((M0 / (lam * (4 * P.wMin))) ^ 2 / (P.holdPower / P.mobility))
      push_cast [B_s]
      linarith
    have hreg_gt : (M0 / (lam * (4 * P.wMin))) ^ 2 / (P.holdPower / P.mobility) <
        ((P.vocabSize + R_s + 3 : ℕ) : ℝ) := by
      have hle : (B_s : ℝ) ≤ ((P.vocabSize + R_s + 3 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : B_s ≤ P.vocabSize + R_s + 3)
      linarith
    have hrad_gt : (M0 / (lam * (4 * P.wMin))) ^ 2 <
        ((P.vocabSize + R_s + 3 : ℕ) : ℝ) * P.holdPower / P.mobility := by
      have h1 := (div_lt_iff₀ hrate_pos).mp hreg_gt
      have heq : ((P.vocabSize + R_s + 3 : ℕ) : ℝ) * (P.holdPower / P.mobility) =
          ((P.vocabSize + R_s + 3 : ℕ) : ℝ) * P.holdPower / P.mobility := by ring
      linarith
    have hsqrt_gt : M0 / (lam * (4 * P.wMin)) <
        Real.sqrt (((P.vocabSize + R_s + 3 : ℕ) : ℝ) * P.holdPower / P.mobility) := by
      have hnn : 0 ≤ M0 / (lam * (4 * P.wMin)) := div_nonneg hM0_nn hL0_pos.le
      rw [← Real.sqrt_sq hnn]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hrad_gt
    have hstrict := (div_lt_iff₀ hL0_pos).mp hsqrt_gt
    have hRt2 : (2 : ℝ) ≤ ((R_t + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ R_t + 2)
    have hsqrt_nn : 0 ≤ Real.sqrt (((P.vocabSize + R_s + 3 : ℕ) : ℝ) * P.holdPower / P.mobility) :=
      Real.sqrt_nonneg _
    have h2 : 4 * P.wMin ≤ 2 * ((R_t + 2 : ℕ) : ℝ) * P.wMin := by nlinarith [P.hwMin]
    unfold dynamicDissipationFloor
    nlinarith [mul_le_mul_of_nonneg_right h2 hsqrt_nn,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hsqrt_nn) hlam.le]
  let box : Finset (ℕ × ℕ) := (Finset.range B_t) ×ˢ (Finset.range B_s)
  have hbox_ne : box.Nonempty := ⟨(0, 0), Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩⟩
  let g : ℕ × ℕ → ℝ := fun p => mdlBits p.1 p.2 + lam * dynamicDissipationFloor P p.1 p.2
  obtain ⟨⟨R_t_opt, R_s_opt⟩, hmem_opt, hmin_box⟩ := Finset.exists_min_image box g hbox_ne
  set τ_opt : ℝ := optimalLayerDuration P R_s_opt
  have hτ_pos : 0 < τ_opt := optimalLayerDuration_pos P R_s_opt
  have hobj_opt : obj R_t_opt R_s_opt τ_opt = g (R_t_opt, R_s_opt) := by
    simp only [obj, g, τ_opt, dynamicDissipation_attained_at_optimal_duration]
  have h00_mem : (0, 0) ∈ box := Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  have hopt_le_M0 : g (R_t_opt, R_s_opt) ≤ M0 := hmin_box (0, 0) h00_mem
  have hglobal : ∀ (R_t R_s : ℕ) (τ : ℝ), 0 < τ → obj R_t_opt R_s_opt τ_opt ≤ obj R_t R_s τ := by
    intro R_t R_s τ hτ
    have hfloor_le : g (R_t, R_s) ≤ obj R_t R_s τ := by
      dsimp only [g, obj]
      have ham := three_channel_amgm_lower_bound P R_t R_s τ hτ
      nlinarith
    rw [hobj_opt]
    by_cases ht : R_t < B_t
    · by_cases hs : R_s < B_s
      · have hmem : (R_t, R_s) ∈ box :=
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr ht, Finset.mem_range.mpr hs⟩
        exact le_trans (hmin_box (R_t, R_s) hmem) hfloor_le
      · have hgt := hRs_bound R_t R_s (not_lt.mp hs)
        have hnn := hmdl_nn R_t R_s
        dsimp only [g] at hfloor_le
        linarith
    · have hgt := hRt_bound R_t R_s (not_lt.mp ht)
      have hnn := hmdl_nn R_t R_s
      dsimp only [g] at hfloor_le
      linarith
  refine ⟨R_t_opt, R_s_opt, τ_opt, hτ_pos, hglobal, ?_⟩
  intro S_front
  refine weighted_mdl_minimizer_pareto lam hlam S_front
    (dynamicDissipation P R_t_opt R_s_opt τ_opt, mdlBits R_t_opt R_s_opt) ?_
  refine ⟨⟨R_t_opt, R_s_opt, τ_opt, hτ_pos, rfl⟩, ?_⟩
  rintro ⟨e_val, m_val⟩ ⟨R_t, R_s, τ, hτ, heq⟩ _
  cases heq
  have hcmp := hglobal R_t R_s τ hτ
  dsimp only [obj] at hcmp
  linarith

theorem finite_thermo_ereal_pareto_optimum (P : PhysicalEncoderThermoSpec)
    (mdlBits : ℕ → ℕ → EReal) (hmdl_nn : ∀ R_t R_s, (0 : EReal) ≤ mdlBits R_t R_s)
    (R_t₀ R_s₀ : ℕ) (m₀ : ℝ) (hfeas : mdlBits R_t₀ R_s₀ = (m₀ : EReal))
    (lam : ℝ) (hlam : 0 < lam) :
    let obj : ℕ → ℕ → ℝ → EReal := fun R_t R_s τ =>
      mdlBits R_t R_s + ((lam * dynamicDissipation P R_t R_s τ : ℝ) : EReal)
    ∃ (R_t_opt R_s_opt : ℕ) (τ_opt : ℝ) (m_opt : ℝ),
      0 < τ_opt ∧
      mdlBits R_t_opt R_s_opt = (m_opt : EReal) ∧
      (∀ (R_t R_s : ℕ) (τ : ℝ), 0 < τ → obj R_t_opt R_s_opt τ_opt ≤ obj R_t R_s τ) ∧
      let S_front : Set (ℝ × ℝ) :=
        {q | ∃ (R_t R_s : ℕ) (τ : ℝ) (m : ℝ), 0 < τ ∧ mdlBits R_t R_s = (m : EReal) ∧
          q = (dynamicDissipation P R_t R_s τ, m)}
      Minimal (· ∈ S_front) (dynamicDissipation P R_t_opt R_s_opt τ_opt, m_opt) := by
  intro obj
  have hm₀_nn : 0 ≤ m₀ := EReal.coe_nonneg.mp (hfeas ▸ hmdl_nn R_t₀ R_s₀)
  set M0 : ℝ := m₀ + lam * dynamicDissipationFloor P R_t₀ R_s₀
  have hM0_nn : 0 ≤ M0 := by
    have hd : 0 ≤ dynamicDissipationFloor P R_t₀ R_s₀ := by
      unfold dynamicDissipationFloor
      have hw := P.hwMin.le
      positivity
    nlinarith
  have hbase_rate : 0 < 2 * P.wMin * Real.sqrt (P.holdPower / P.mobility) :=
    mul_pos (mul_pos two_pos P.hwMin)
      (Real.sqrt_pos.mpr (div_pos P.hholdPower P.hmobility))
  set B_t : ℕ := max (R_t₀ + 1)
    (⌈M0 / (lam * (2 * P.wMin * Real.sqrt (P.holdPower / P.mobility)))⌉₊ + 1)
  have hRt_bound : ∀ R_t R_s, B_t ≤ R_t → M0 < lam * dynamicDissipationFloor P R_t R_s := by
    intro R_t R_s hRt
    have hreg1 : (1 : ℝ) ≤ ((P.vocabSize + R_s + 3 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ P.vocabSize + R_s + 3)
    have hsqrt_ge : Real.sqrt (P.holdPower / P.mobility) ≤
        Real.sqrt (((P.vocabSize + R_s + 3 : ℕ) : ℝ) * P.holdPower / P.mobility) := by
      refine Real.sqrt_le_sqrt ?_
      have hdiv_nn : 0 ≤ P.holdPower / P.mobility := div_nonneg P.hholdPower.le P.hmobility.le
      calc P.holdPower / P.mobility
          = 1 * (P.holdPower / P.mobility) := (one_mul _).symm
        _ ≤ ((P.vocabSize + R_s + 3 : ℕ) : ℝ) * (P.holdPower / P.mobility) :=
            mul_le_mul_of_nonneg_right hreg1 hdiv_nn
        _ = ((P.vocabSize + R_s + 3 : ℕ) : ℝ) * P.holdPower / P.mobility := by ring
    have hfloor_ge : ((R_t + 2 : ℕ) : ℝ) * (2 * P.wMin * Real.sqrt (P.holdPower / P.mobility)) ≤
        dynamicDissipationFloor P R_t R_s := by
      unfold dynamicDissipationFloor
      have hfac_nn : 0 ≤ 2 * ((R_t + 2 : ℕ) : ℝ) * P.wMin := by
        have hw := P.hwMin.le
        positivity
      have hmul := mul_le_mul_of_nonneg_left hsqrt_ge hfac_nn
      linarith
    have hceil_le : ⌈M0 / (lam * (2 * P.wMin * Real.sqrt (P.holdPower / P.mobility)))⌉₊ + 1 ≤ B_t :=
      le_max_right _ _
    have hceil : M0 / (lam * (2 * P.wMin * Real.sqrt (P.holdPower / P.mobility))) < (B_t : ℝ) := by
      have h1 := Nat.le_ceil (M0 / (lam * (2 * P.wMin * Real.sqrt (P.holdPower / P.mobility))))
      have h2 : ((⌈M0 / (lam * (2 * P.wMin * Real.sqrt (P.holdPower / P.mobility)))⌉₊ + 1 : ℕ) : ℝ) ≤
          (B_t : ℝ) := by exact_mod_cast hceil_le
      push_cast at h2
      linarith
    have hRt_gt : M0 / (lam * (2 * P.wMin * Real.sqrt (P.holdPower / P.mobility))) <
        ((R_t + 2 : ℕ) : ℝ) := by
      have hle : (B_t : ℝ) ≤ ((R_t + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : B_t ≤ R_t + 2)
      linarith
    have hden_pos : 0 < lam * (2 * P.wMin * Real.sqrt (P.holdPower / P.mobility)) :=
      mul_pos hlam hbase_rate
    have hstrict := (div_lt_iff₀ hden_pos).mp hRt_gt
    nlinarith [mul_le_mul_of_nonneg_left hfloor_ge hlam.le]
  have hL0_pos : 0 < lam * (4 * P.wMin) := mul_pos hlam (mul_pos (by norm_num) P.hwMin)
  have hrate_pos : 0 < P.holdPower / P.mobility := div_pos P.hholdPower P.hmobility
  set B_s : ℕ := max (R_s₀ + 1)
    (⌈(M0 / (lam * (4 * P.wMin))) ^ 2 / (P.holdPower / P.mobility)⌉₊ + 1)
  have hRs_bound : ∀ R_t R_s, B_s ≤ R_s → M0 < lam * dynamicDissipationFloor P R_t R_s := by
    intro R_t R_s hRs
    have hceil_le : ⌈(M0 / (lam * (4 * P.wMin))) ^ 2 / (P.holdPower / P.mobility)⌉₊ + 1 ≤ B_s :=
      le_max_right _ _
    have hceil : (M0 / (lam * (4 * P.wMin))) ^ 2 / (P.holdPower / P.mobility) < (B_s : ℝ) := by
      have h1 := Nat.le_ceil ((M0 / (lam * (4 * P.wMin))) ^ 2 / (P.holdPower / P.mobility))
      have h2 : ((⌈(M0 / (lam * (4 * P.wMin))) ^ 2 / (P.holdPower / P.mobility)⌉₊ + 1 : ℕ) : ℝ) ≤
          (B_s : ℝ) := by exact_mod_cast hceil_le
      push_cast at h2
      linarith
    have hreg_gt : (M0 / (lam * (4 * P.wMin))) ^ 2 / (P.holdPower / P.mobility) <
        ((P.vocabSize + R_s + 3 : ℕ) : ℝ) := by
      have hle : (B_s : ℝ) ≤ ((P.vocabSize + R_s + 3 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : B_s ≤ P.vocabSize + R_s + 3)
      linarith
    have hrad_gt : (M0 / (lam * (4 * P.wMin))) ^ 2 <
        ((P.vocabSize + R_s + 3 : ℕ) : ℝ) * P.holdPower / P.mobility := by
      have h1 := (div_lt_iff₀ hrate_pos).mp hreg_gt
      have heq : ((P.vocabSize + R_s + 3 : ℕ) : ℝ) * (P.holdPower / P.mobility) =
          ((P.vocabSize + R_s + 3 : ℕ) : ℝ) * P.holdPower / P.mobility := by ring
      linarith
    have hsqrt_gt : M0 / (lam * (4 * P.wMin)) <
        Real.sqrt (((P.vocabSize + R_s + 3 : ℕ) : ℝ) * P.holdPower / P.mobility) := by
      have hnn : 0 ≤ M0 / (lam * (4 * P.wMin)) := div_nonneg hM0_nn hL0_pos.le
      rw [← Real.sqrt_sq hnn]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hrad_gt
    have hstrict := (div_lt_iff₀ hL0_pos).mp hsqrt_gt
    have hRt2 : (2 : ℝ) ≤ ((R_t + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ R_t + 2)
    have hsqrt_nn : 0 ≤ Real.sqrt (((P.vocabSize + R_s + 3 : ℕ) : ℝ) * P.holdPower / P.mobility) :=
      Real.sqrt_nonneg _
    have h2 : 4 * P.wMin ≤ 2 * ((R_t + 2 : ℕ) : ℝ) * P.wMin := by nlinarith [P.hwMin]
    unfold dynamicDissipationFloor
    nlinarith [mul_le_mul_of_nonneg_right h2 hsqrt_nn,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hsqrt_nn) hlam.le]
  let box : Finset (ℕ × ℕ) := (Finset.range B_t) ×ˢ (Finset.range B_s)
  have h0_mem : (R_t₀, R_s₀) ∈ box := Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self R_t₀) (le_max_left _ _)),
     Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self R_s₀) (le_max_left _ _))⟩
  have hbox_ne : box.Nonempty := ⟨(R_t₀, R_s₀), h0_mem⟩
  let g : ℕ × ℕ → EReal := fun p =>
    mdlBits p.1 p.2 + ((lam * dynamicDissipationFloor P p.1 p.2 : ℝ) : EReal)
  obtain ⟨⟨R_t_opt, R_s_opt⟩, _, hmin_box⟩ := Finset.exists_min_image box g hbox_ne
  set τ_opt : ℝ := optimalLayerDuration P R_s_opt
  have hτ_pos : 0 < τ_opt := optimalLayerDuration_pos P R_s_opt
  have hopt_le_M0 : g (R_t_opt, R_s_opt) ≤ (M0 : EReal) := by
    have hle0 := hmin_box (R_t₀, R_s₀) h0_mem
    have hg0 : g (R_t₀, R_s₀) = (M0 : EReal) := by
      dsimp only [g, M0]
      rw [hfeas, EReal.coe_add]
    exact hg0 ▸ hle0
  have hopt_ne_top : mdlBits R_t_opt R_s_opt ≠ ⊤ := by
    intro htop
    have htop_g : g (R_t_opt, R_s_opt) = ⊤ := by
      dsimp only [g]
      rw [htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    rw [htop_g] at hopt_le_M0
    exact (EReal.coe_lt_top M0).not_ge hopt_le_M0
  have hopt_ne_bot : mdlBits R_t_opt R_s_opt ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (hmdl_nn R_t_opt R_s_opt))
  set m_opt : ℝ := (mdlBits R_t_opt R_s_opt).toReal
  have hm_opt_eq : mdlBits R_t_opt R_s_opt = (m_opt : EReal) :=
    (EReal.coe_toReal hopt_ne_top hopt_ne_bot).symm
  have hobj_opt : obj R_t_opt R_s_opt τ_opt = g (R_t_opt, R_s_opt) := by
    simp only [obj, g, τ_opt, dynamicDissipation_attained_at_optimal_duration]
  have hglobal : ∀ (R_t R_s : ℕ) (τ : ℝ), 0 < τ → obj R_t_opt R_s_opt τ_opt ≤ obj R_t R_s τ := by
    intro R_t R_s τ hτ
    have hfloor_le : g (R_t, R_s) ≤ obj R_t R_s τ := by
      dsimp only [g, obj]
      refine add_le_add le_rfl (EReal.coe_le_coe_iff.mpr ?_)
      exact mul_le_mul_of_nonneg_left (three_channel_amgm_lower_bound P R_t R_s τ hτ) hlam.le
    rw [hobj_opt]
    by_cases ht : R_t < B_t
    · by_cases hs : R_s < B_s
      · have hmem : (R_t, R_s) ∈ box :=
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr ht, Finset.mem_range.mpr hs⟩
        exact le_trans (hmin_box (R_t, R_s) hmem) hfloor_le
      · have hgt := hRs_bound R_t R_s (not_lt.mp hs)
        have h1 : (M0 : EReal) ≤ g (R_t, R_s) := by
          dsimp only [g]
          calc (M0 : EReal)
              = (0 : EReal) + (M0 : EReal) := (zero_add _).symm
            _ ≤ mdlBits R_t R_s + ((lam * dynamicDissipationFloor P R_t R_s : ℝ) : EReal) :=
                add_le_add (hmdl_nn R_t R_s) (EReal.coe_le_coe_iff.mpr hgt.le)
        exact le_trans (le_trans hopt_le_M0 h1) hfloor_le
    · have hgt := hRt_bound R_t R_s (not_lt.mp ht)
      have h1 : (M0 : EReal) ≤ g (R_t, R_s) := by
        dsimp only [g]
        calc (M0 : EReal)
            = (0 : EReal) + (M0 : EReal) := (zero_add _).symm
          _ ≤ mdlBits R_t R_s + ((lam * dynamicDissipationFloor P R_t R_s : ℝ) : EReal) :=
              add_le_add (hmdl_nn R_t R_s) (EReal.coe_le_coe_iff.mpr hgt.le)
      exact le_trans (le_trans hopt_le_M0 h1) hfloor_le
  refine ⟨R_t_opt, R_s_opt, τ_opt, m_opt, hτ_pos, hm_opt_eq, hglobal, ?_⟩
  intro S_front
  refine weighted_mdl_minimizer_pareto lam hlam S_front
    (dynamicDissipation P R_t_opt R_s_opt τ_opt, m_opt) ?_
  refine ⟨⟨R_t_opt, R_s_opt, τ_opt, m_opt, hτ_pos, hm_opt_eq, rfl⟩, ?_⟩
  rintro ⟨e_val, m_val⟩ ⟨R_t, R_s, τ, m, hτ, hm_eq, heq⟩ _
  cases heq
  have hcmp := hglobal R_t R_s τ hτ
  dsimp only [obj] at hcmp
  rw [hm_opt_eq, hm_eq, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hcmp
  linarith

theorem finite_thermo_twoPart_pareto_optimum {X Y : Type*}
    [Encodable X] [DecidableEq X] [Fintype Y] [Nonempty Y]
    (P : PhysicalEncoderThermoSpec) (S : Finset X)
    (decodeLogits : ℕ → Option (Y → ℚ)) (D : List (X × Y))
    (hnonempty : ∃ e₀, HaltsOnSet S decodeLogits e₀)
    (lam : ℝ) (hlam : 0 < lam) :
    let obj : ℕ → ℕ → ℝ → EReal := fun R_t R_s τ =>
      C_twoPart_TR S R_t R_s decodeLogits D + ((lam * dynamicDissipation P R_t R_s τ : ℝ) : EReal)
    ∃ (R_t_opt R_s_opt : ℕ) (τ_opt : ℝ) (m_opt : ℝ),
      0 < τ_opt ∧
      C_twoPart_TR S R_t_opt R_s_opt decodeLogits D = (m_opt : EReal) ∧
      (∀ (R_t R_s : ℕ) (τ : ℝ), 0 < τ → obj R_t_opt R_s_opt τ_opt ≤ obj R_t R_s τ) ∧
      let S_front : Set (ℝ × ℝ) :=
        {q | ∃ (R_t R_s : ℕ) (τ : ℝ) (m : ℝ), 0 < τ ∧
          C_twoPart_TR S R_t R_s decodeLogits D = (m : EReal) ∧
          q = (dynamicDissipation P R_t R_s τ, m)}
      Minimal (· ∈ S_front) (dynamicDissipation P R_t_opt R_s_opt τ_opt, m_opt) := by
  obtain ⟨R_t₀, R_s₀, hev⟩ := C_twoPart_TR_eventually_eq S decodeLogits D hnonempty
  obtain ⟨e_opt, hhalts, hopt_eq⟩ := C_twoPart_T_attained S decodeLogits D hnonempty
  have hctr_nn : ∀ R_t R_s, (0 : EReal) ≤ C_twoPart_TR S R_t R_s decodeLogits D := by
    intro R_t R_s
    unfold C_twoPart_TR twoPartOptLength
    refine le_iInf fun e => ?_
    unfold twoPartHypLength
    cases (resourceBoundedPrefixCode S R_t R_s decodeLogits).map e with
    | none => exact le_top
    | some f =>
      exact add_nonneg (negLog2EReal_nonneg_of_le_one
        ((resourceBoundedPrefixCode S R_t R_s decodeLogits).prior_le_one e))
        (negLog2EReal_nonneg_of_le_one (datasetProb_le_one f D))
  have hfin : C_twoPart_TR S R_t₀ R_s₀ decodeLogits D ≠ ⊤ := by
    rw [hev R_t₀ R_s₀ le_rfl le_rfl, ← hopt_eq]
    unfold twoPartHypLength universalPrefixCode negLog2EReal
    dsimp only
    cases hf : evalModelOnSet S decodeLogits e_opt with
    | none =>
      unfold evalModelOnSet at hf
      simp only [hhalts, ↓reduceDIte] at hf
      cases hf
    | some f =>
      simp only [sigma01PrefixPrior_pos e_opt, datasetProb_pos f D, ↓reduceIte, ← EReal.coe_add]
      exact EReal.coe_ne_top _
  have hnb : C_twoPart_TR S R_t₀ R_s₀ decodeLogits D ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (hctr_nn R_t₀ R_s₀))
  exact finite_thermo_ereal_pareto_optimum P
    (fun R_t R_s => C_twoPart_TR S R_t R_s decodeLogits D) hctr_nn
    R_t₀ R_s₀ (C_twoPart_TR S R_t₀ R_s₀ decodeLogits D).toReal
    (EReal.coe_toReal hfin hnb).symm lam hlam

theorem physical_description_length_synthesis (P : PhysicalEncoderThermoSpec)
    (nErase : ℕ) (ε : ℝ) (R_t R_s : ℕ) (τ_layer : ℝ) (hτ : 0 < τ_layer)
    (mdlBits : ℕ → ℕ → ℝ) (hmdl_nn : ∀ r_t r_s, 0 ≤ mdlBits r_t r_s)
    (lam : ℝ) (hlam : 0 < lam) :
    overwriteErasureFloor P nErase ε + dynamicDissipationFloor P R_t R_s ≤
      threeChannelDissipation P nErase ε R_t R_s τ_layer ∧
    dynamicDissipation P R_t R_s (optimalLayerDuration P R_s) =
      dynamicDissipationFloor P R_t R_s ∧
    (∀ (S B : Type) [Fintype S] [Fintype B] (E : B → ℝ) (perm : S ≃ S)
      (p : FinDist S) (b : FinDist B),
      LandauerErasure.bathHeat E (perm.prodCongr (Equiv.refl B)) p b = 0) ∧
    (∀ B : ℝ, (∃ r_t, B < dynamicDissipationFloor P r_t R_s) ∧
      (∃ r_s, B < dynamicDissipationFloor P R_t r_s)) ∧
    (∃ (R_t_opt R_s_opt : ℕ) (τ_opt : ℝ),
      0 < τ_opt ∧
      (∀ (r_t r_s : ℕ) (τ : ℝ), 0 < τ →
        mdlBits R_t_opt R_s_opt + lam * dynamicDissipation P R_t_opt R_s_opt τ_opt ≤
          mdlBits r_t r_s + lam * dynamicDissipation P r_t r_s τ) ∧
      let S_front : Set (ℝ × ℝ) :=
        {q | ∃ (r_t r_s : ℕ) (τ : ℝ), 0 < τ ∧
          q = (dynamicDissipation P r_t r_s τ, mdlBits r_t r_s)}
      Minimal (· ∈ S_front) (dynamicDissipation P R_t_opt R_s_opt τ_opt, mdlBits R_t_opt R_s_opt)) := by
  obtain ⟨R_t_opt, R_s_opt, τ_opt, hτ_opt, hmin, hpar⟩ :=
    finite_thermo_mdl_pareto_optimum P mdlBits hmdl_nn lam hlam
  exact ⟨(threeChannelDissipation_ge_erasure_add_floor P nErase ε R_t R_s τ_layer hτ).1,
    dynamicDissipation_attained_at_optimal_duration P R_t R_s,
    fun S B _ _ E perm p b => bennett_reversible_channelA_zero E perm p b,
    fun B => ⟨dynamicDissipationFloor_diverges_in_Rt P R_s B,
      dynamicDissipationFloor_diverges_in_Rs P R_t B⟩,
    ⟨R_t_opt, R_s_opt, τ_opt, hτ_opt, hmin, hpar⟩⟩

assert_no_sorry layerTransportWork_eq_protocol_sum
assert_no_sorry layerTransportWork_total_latency
assert_no_sorry layerTransportWork_nonuniform_cauchy_schwarz
assert_no_sorry optimalLayerDuration_pos
assert_no_sorry bennett_reversible_channelA_zero
assert_no_sorry space_capped_channelA_positive_bridge
assert_no_sorry three_channel_amgm_lower_bound
assert_no_sorry threeChannelDissipation_ge_erasure_add_floor
assert_no_sorry dynamicDissipation_attained_at_optimal_duration
assert_no_sorry dynamicDissipationFloor_diverges_in_Rt
assert_no_sorry dynamicDissipationFloor_diverges_in_Rs
assert_no_sorry finite_thermo_mdl_pareto_optimum
assert_no_sorry finite_thermo_ereal_pareto_optimum
assert_no_sorry finite_thermo_twoPart_pareto_optimum
assert_no_sorry physical_description_length_synthesis

assert_pure_kernel layerTransportWork_eq_protocol_sum
assert_pure_kernel layerTransportWork_total_latency
assert_pure_kernel layerTransportWork_nonuniform_cauchy_schwarz
assert_pure_kernel optimalLayerDuration_pos
assert_pure_kernel bennett_reversible_channelA_zero
assert_pure_kernel space_capped_channelA_positive_bridge
assert_pure_kernel three_channel_amgm_lower_bound
assert_pure_kernel threeChannelDissipation_ge_erasure_add_floor
assert_pure_kernel dynamicDissipation_attained_at_optimal_duration
assert_pure_kernel dynamicDissipationFloor_diverges_in_Rt
assert_pure_kernel dynamicDissipationFloor_diverges_in_Rs
assert_pure_kernel finite_thermo_mdl_pareto_optimum
assert_pure_kernel finite_thermo_ereal_pareto_optimum
assert_pure_kernel finite_thermo_twoPart_pareto_optimum
assert_pure_kernel physical_description_length_synthesis

end PhysProof.InformationThermodynamics.PhysicalDescriptionLength
