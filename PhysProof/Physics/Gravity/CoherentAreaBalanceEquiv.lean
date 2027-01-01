import PhysProof.Foundations.QuantumDarwinism.FieldCoupledClassicalityGravity
import PhysProof.Physics.Gravity.ClausiusEinsteinEquivalence
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry

/-! Coherent Area Balance Equivalence — CoherentAreaBalance iff first-order local-horizon Clausius heat rule on η + s·h with scaled coherent stress s·T; flat 4D linearized Minkowski family only, heat rule stays assumed. -/

noncomputable section

open Filter Topology Asymptotics Matrix
open PhysProof.CoordinateCurvature
open PhysProof.CurvedNullToTensor
open PhysProof.ClausiusHorizon
open PhysProof.EinsteinFromClausius
open PhysProof.LinearizedGravitationalWaves
open PhysProof.LinearizedAreaIdentity
open PhysProof.CoherentEntropyAreaEinsteinEquiv
open PhysProof.Physics.QFT.FreeField
open PhysProof.QuantumDarwinism.FieldCoupledClassicalityGravity

namespace PhysProof.CoherentAreaBalanceEquiv

section Definitions

def clausiusLeadingResidual {r t : ℝ → ℝ} {δ : ℝ} (H : Generator r t δ) (ħ κ η : ℝ) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) fun ε =>
    (heatFlux κ t ε - unruhTemperature ħ κ * H.entropyChange η ε) / ε ^ 2

def FirstOrderClausiusForFamily
    (g_fam T_fam : ℝ → Coordinates → Matrix (Fin 4) (Fin 4) ℝ) (ħ η : ℝ) : Prop :=
  ∀ (x k : Coordinates), quad (g_fam 0 x) k k = 0 →
    ∀ (κ : ℝ), 0 < κ →
      ∀ (k_s : ℝ → Coordinates), k_s 0 = k → ContinuousAt k_s 0 →
        (∀ᶠ s in 𝓝 (0 : ℝ), quad (g_fam s x) (k_s s) (k_s s) = 0) →
        ∀ (ρ : ℝ), 0 < ρ →
          ∀ (H : ∀ s : ℝ, |s| < ρ → LocalHorizon (g_fam s) (T_fam s) x (k_s s)),
            (fun s => if hs : |s| < ρ then
              clausiusLeadingResidual (H s hs).generator ħ κ η else 0)
              =o[𝓝 (0 : ℝ)] fun s => s

def FirstOrderLinearizedClausius
    (h T : Coordinates → Matrix (Fin 4) (Fin 4) ℝ) (ħ η : ℝ) : Prop :=
  FirstOrderClausiusForFamily (fun s => perturbedMetric h s) (fun s x => s • T x) ħ η

def BigOClausiusForFamily
    (g_fam T_fam : ℝ → Coordinates → Matrix (Fin 4) (Fin 4) ℝ) (ħ η : ℝ) : Prop :=
  ∀ (x k : Coordinates), quad (g_fam 0 x) k k = 0 →
    ∀ (κ : ℝ), 0 < κ →
      ∀ (k_s : ℝ → Coordinates), k_s 0 = k → ContinuousAt k_s 0 →
        (∀ᶠ s in 𝓝 (0 : ℝ), quad (g_fam s x) (k_s s) (k_s s) = 0) →
        ∀ (ρ : ℝ), 0 < ρ →
          ∀ (H : ∀ s : ℝ, |s| < ρ → LocalHorizon (g_fam s) (T_fam s) x (k_s s)),
            (fun s => if hs : |s| < ρ then
              clausiusLeadingResidual (H s hs).generator ħ κ η else 0)
              =O[𝓝 (0 : ℝ)] fun s => s

end Definitions

private theorem clausiusLeadingResidual_eq {r t : ℝ → ℝ} {δ : ℝ} (H : Generator r t δ)
    (ħ κ η : ℝ) :
    4 * Real.pi * clausiusLeadingResidual H ħ κ η =
      2 * Real.pi * κ * t 0 - ħ * κ * η * r 0 := by
  let L : ℝ := κ * t 0 / 2 - unruhTemperature ħ κ * (η * r 0 / 2)
  have hsum : (fun ε => (heatFlux κ t ε - unruhTemperature ħ κ * H.entropyChange η ε) -
      L * ε ^ 2) =o[𝓝[>] (0 : ℝ)] fun ε => ε ^ 2 := by
    refine ((H.heatFlux_isLittleO κ).sub
      ((H.entropyChange_isLittleO η).const_mul_left (unruhTemperature ħ κ))).congr_left
        fun ε => by
      dsimp only [L]
      ring
  have hdiv : Tendsto (fun ε =>
      ((heatFlux κ t ε - unruhTemperature ħ κ * H.entropyChange η ε) - L * ε ^ 2) / ε ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    hsum.tendsto_div_nhds_zero
  have hadd : Tendsto (fun ε =>
      ((heatFlux κ t ε - unruhTemperature ħ κ * H.entropyChange η ε) - L * ε ^ 2) / ε ^ 2 + L)
      (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    simpa only [zero_add] using hdiv.add_const L
  have htend : Tendsto (fun ε =>
      (heatFlux κ t ε - unruhTemperature ħ κ * H.entropyChange η ε) / ε ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    refine hadd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hε)
    rw [sub_div, mul_div_cancel_right₀ L hε2, sub_add_cancel]
  have hlim : clausiusLeadingResidual H ħ κ η = L := htend.limUnder_eq
  rw [hlim]
  dsimp only [L, unruhTemperature]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

private theorem clausiusLeadingOrder_iff_residual_eq_zero {r t : ℝ → ℝ} {δ : ℝ}
    (H : Generator r t δ) (ħ κ η : ℝ) :
    H.ClausiusLeadingOrder ħ κ η ↔ clausiusLeadingResidual H ħ κ η = 0 := by
  let L : ℝ := κ * t 0 / 2 - unruhTemperature ħ κ * (η * r 0 / 2)
  have hres : clausiusLeadingResidual H ħ κ η = L := by
    have h4 := clausiusLeadingResidual_eq H ħ κ η
    have h4L : 4 * Real.pi * L = 2 * Real.pi * κ * t 0 - ħ * κ * η * r 0 := by
      dsimp only [L, unruhTemperature]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi]
      ring
    have h4pi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
    exact mul_left_cancel₀ h4pi (h4.trans h4L.symm)
  have hsum : (fun ε => (heatFlux κ t ε - unruhTemperature ħ κ * H.entropyChange η ε) -
      L * ε ^ 2) =o[𝓝[>] (0 : ℝ)] fun ε => ε ^ 2 := by
    refine ((H.heatFlux_isLittleO κ).sub
      ((H.entropyChange_isLittleO η).const_mul_left (unruhTemperature ħ κ))).congr_left
        fun ε => by
      dsimp only [L]
      ring
  rw [hres]
  constructor
  · intro h
    refine ClausiusHorizon.not_isLittleO_sq ((h.sub hsum).congr_left fun ε => ?_)
    ring
  · intro hL
    refine hsum.congr_left fun ε => ?_
    rw [hL]
    ring

private theorem quad_minkowskiMat_expand (k : Coordinates) :
    quad (minkowskiMat (d := 4)) k k = -(k 0 ^ 2) + k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2 := by
  simp only [quad, dotProduct, Matrix.mulVec, Fin.sum_univ_four, minkowskiMat, Matrix.of_apply,
    minkowskiDiag]
  norm_num
  ring

private theorem exists_perturbed_null_curve
    (M : Matrix (Fin 4) (Fin 4) ℝ) (hMsymm : Mᵀ = M)
    (k : Coordinates) (hk : quad (minkowskiMat (d := 4)) k k = 0) :
    ∃ k_s : ℝ → Coordinates,
      k_s 0 = k ∧ ContinuousAt k_s 0 ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), quad (minkowskiMat (d := 4) + s • M) (k_s s) (k_s s) = 0) := by
  by_cases hk0 : k 0 = 0
  · have hkz : k = 0 := by
      have hexp := quad_minkowskiMat_expand k
      rw [hk, hk0] at hexp
      have h1 : k 1 = 0 := by nlinarith [sq_nonneg (k 1), sq_nonneg (k 2), sq_nonneg (k 3)]
      have h2 : k 2 = 0 := by nlinarith [sq_nonneg (k 1), sq_nonneg (k 2), sq_nonneg (k 3)]
      have h3 : k 3 = 0 := by nlinarith [sq_nonneg (k 1), sq_nonneg (k 2), sq_nonneg (k 3)]
      funext i
      fin_cases i <;> simp [hk0, h1, h2, h3]
    refine ⟨fun _ => 0, hkz.symm, continuousAt_const, Eventually.of_forall fun _ => ?_⟩
    simp [quad]
  · let e₀ : Coordinates := Pi.single (0 : Fin 4) (1 : ℝ)
    let σ : ℝ := if 0 < k 0 then -1 else 1
    let A : ℝ → ℝ := fun s => -1 + s * M 0 0
    let B : ℝ → ℝ := fun s => -(k 0) + s * quad M e₀ k
    let C : ℝ → ℝ := fun s => s * quad M k k
    let Δ : ℝ → ℝ := fun s => B s ^ 2 - A s * C s
    let D : ℝ → ℝ := fun s => B s + σ * Real.sqrt (Δ s)
    let α : ℝ → ℝ := fun s => -(C s) / D s
    let k_s : ℝ → Coordinates := fun s => k + α s • e₀
    have hσ2 : σ ^ 2 = 1 := by
      dsimp only [σ]
      split_ifs <;> norm_num
    have hΔ0 : Δ 0 = k 0 ^ 2 := by
      simp [Δ, B, C]
    have hσk : σ * |k 0| = -(k 0) := by
      dsimp only [σ]
      split_ifs with hpos
      · rw [abs_of_pos hpos]; ring
      · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hpos) hk0)]; ring
    have hD0 : D 0 = -(2 * k 0) := by
      simp only [D, B, hΔ0, Real.sqrt_sq_eq_abs, zero_mul, add_zero]
      linarith [hσk]
    have hD0_ne : D 0 ≠ 0 := by
      rw [hD0]
      exact neg_ne_zero.mpr (mul_ne_zero two_ne_zero hk0)
    have hα0 : α 0 = 0 := by
      simp [α, C]
    have hA_cont : Continuous A := continuous_const.add (continuous_id.mul continuous_const)
    have hB_cont : Continuous B := continuous_const.add (continuous_id.mul continuous_const)
    have hC_cont : Continuous C := continuous_id.mul continuous_const
    have hΔ_cont : Continuous Δ := (hB_cont.pow 2).sub (hA_cont.mul hC_cont)
    have hD_cont : Continuous D :=
      hB_cont.add (continuous_const.mul (Real.continuous_sqrt.comp hΔ_cont))
    have hα_cont : ContinuousAt α 0 :=
      (hC_cont.neg.continuousAt).div hD_cont.continuousAt hD0_ne
    have hks_cont : ContinuousAt k_s 0 :=
      continuousAt_const.add (hα_cont.smul continuousAt_const)
    have hΔ_ev : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < Δ s :=
      hΔ_cont.continuousAt.eventually (lt_mem_nhds (by rw [hΔ0]; exact sq_pos_of_ne_zero hk0))
    have hD_ev : ∀ᶠ s in 𝓝 (0 : ℝ), D s ≠ 0 :=
      hD_cont.continuousAt.eventually_ne hD0_ne
    have he₀_mink : quad (minkowskiMat (d := 4)) e₀ e₀ = -1 := by
      simp [quad, e₀, minkowskiMat, minkowskiDiag]
    have he₀_k_mink : quad (minkowskiMat (d := 4)) e₀ k = -(k 0) := by
      simp [quad, e₀, dotProduct, Matrix.mulVec, Fin.sum_univ_four, minkowskiMat, minkowskiDiag]
    have he₀_M : quad M e₀ e₀ = M 0 0 := by
      simp [quad, e₀]
    refine ⟨k_s, by simp [k_s, hα0], hks_cont, ?_⟩
    filter_upwards [hΔ_ev, hD_ev] with s hΔs hDs
    let G : Matrix (Fin 4) (Fin 4) ℝ := minkowskiMat (d := 4) + s • M
    have hGsymm : Gᵀ = G := by
      simp only [G, Matrix.transpose_add, Matrix.transpose_smul, hMsymm]
      congr 1
      ext a b
      simp [minkowskiMat, minkowskiDiag_symm]
    have hquad_symm : quad G k e₀ = quad G e₀ k := by
      unfold quad
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hGsymm, dotProduct_comm]
    have hquad_expand :
        quad G (k + α s • e₀) (k + α s • e₀) =
          quad G k k + 2 * α s * quad G e₀ k + α s ^ 2 * quad G e₀ e₀ := by
      have h1 : quad G (k + α s • e₀) (k + α s • e₀) =
          quad G k k + α s * quad G k e₀ + α s * quad G e₀ k + α s ^ 2 * quad G e₀ e₀ := by
        simp only [quad, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
          smul_dotProduct, dotProduct_smul, smul_eq_mul]
        ring
      rw [h1, hquad_symm]
      ring
    have hGkk : quad G k k = C s := by
      simp only [G, C, quad, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
      rw [← quad, hk, zero_add]
    have hGe0k : quad G e₀ k = B s := by
      simp only [G, B, quad, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
      rw [← quad, he₀_k_mink]
    have hGe0e0 : quad G e₀ e₀ = A s := by
      simp only [G, A, quad, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
      rw [← quad, ← quad, he₀_mink, he₀_M]
    change quad G (k + α s • e₀) (k + α s • e₀) = 0
    rw [hquad_expand, hGkk, hGe0k, hGe0e0]
    have hsqrt_sq : Real.sqrt (Δ s) ^ 2 = Δ s := Real.sq_sqrt hΔs.le
    have hD_id : A s * C s - 2 * B s * D s + D s ^ 2 = 0 := by
      have h1 : D s ^ 2 =
          B s ^ 2 + 2 * σ * B s * Real.sqrt (Δ s) + σ ^ 2 * Real.sqrt (Δ s) ^ 2 := by
        dsimp only [D]; ring
      rw [h1, hσ2, one_mul, hsqrt_sq]
      dsimp only [D, Δ]
      ring
    dsimp only [α]
    field_simp [hDs]
    linear_combination C s * hD_id

private theorem exists_perturbed_localHorizon_family
    {h T : Coordinates → Matrix (Fin 4) (Fin 4) ℝ}
    (hh_smooth : Smooth Set.univ h) (hh_symm : ∀ y, (h y)ᵀ = h y)
    (hT_smooth : Smooth Set.univ T) (α : ℝ → ℝ)
    (x k : Coordinates) (hk : quad (minkowskiMat (d := 4)) k k = 0) :
    ∃ (k_s : ℝ → Coordinates) (ρ : ℝ),
      0 < ρ ∧ k_s 0 = k ∧ ContinuousAt k_s 0 ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), quad (perturbedMetric h s x) (k_s s) (k_s s) = 0) ∧
      Nonempty (∀ s : ℝ, |s| < ρ →
        LocalHorizon (perturbedMetric h s) (fun y => α s • T y) x (k_s s)) := by
  obtain ⟨k_s, hk0, hkc, hnull⟩ := exists_perturbed_null_curve (h x) (hh_symm x) k hk
  obtain ⟨ρ, hρ, hdet⟩ := Metric.eventually_nhds_iff.mp (eventually_perturbed_det_ne_zero (h x))
  have hne : ∀ s : ℝ, |s| < ρ →
      Nonempty (LocalHorizon (perturbedMetric h s) (fun y => α s • T y) x (k_s s)) := by
    intro s hs
    have hds : (perturbedMetric h s x).det ≠ 0 := by
      have hball : dist s 0 < ρ := by simpa [Real.dist_eq] using hs
      exact hdet hball
    obtain ⟨V, hVU, hxV, hgV⟩ :=
      perturbedMetric_isMetricOn_local isOpen_univ hh_smooth (fun y _ => hh_symm y)
        (Set.mem_univ x) hds
    have hTs : Smooth V (fun y => α s • T y) := fun a b =>
      contDiffOn_const.mul ((hT_smooth a b).mono hVU)
    exact exists_localHorizon hgV hTs hxV (k_s s)
  exact ⟨k_s, ρ, hρ, hk0, hkc, hnull, ⟨fun s hs => Classical.choice (hne s hs)⟩⟩

private theorem hasDerivAt_quad_ricci_perturbed
    {h : Coordinates → Matrix (Fin 4) (Fin 4) ℝ}
    (hh_smooth : Smooth Set.univ h) (hh_symm : ∀ y, (h y)ᵀ = h y)
    (x : Coordinates) {k_s : ℝ → Coordinates} {k : Coordinates}
    (hk0 : k_s 0 = k) (hkc : ContinuousAt k_s 0) :
    HasDerivAt
      (fun s => quad (ricciMatrix (perturbedMetric h s) x) (k_s s) (k_s s))
      (quad (LinearizedAreaIdentity.linRicciMatrix h x) k k) 0 := by
  have hlhs : (fun s => quad (ricciMatrix (perturbedMetric h s) x) (k_s s) (k_s s)) =
      fun s => ∑ b : Fin 4, ∑ d : Fin 4,
        (k_s s b * k_s s d) * ricci (perturbedMetric h s) b d x := by
    funext s
    simp only [quad, dotProduct, Matrix.mulVec, Finset.mul_sum, ricciMatrix, Matrix.of_apply]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
    ring
  have hrhs : quad (LinearizedAreaIdentity.linRicciMatrix h x) k k =
      ∑ b : Fin 4, ∑ d : Fin 4, (k b * k d) * linRicci h b d x := by
    simp only [quad, dotProduct, Matrix.mulVec, Finset.mul_sum,
      LinearizedAreaIdentity.linRicciMatrix, Matrix.of_apply]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
    ring
  rw [hlhs, hrhs]
  refine HasDerivAt.fun_sum fun b _ => HasDerivAt.fun_sum fun d _ => ?_
  have hcb : ContinuousAt (fun s => k_s s b) 0 := (continuous_apply b).continuousAt.comp hkc
  have hcd : ContinuousAt (fun s => k_s s d) 0 := (continuous_apply d).continuousAt.comp hkc
  have hprod := hasDerivAt_continuous_mul_zero (hcb.fun_mul hcd)
    (ricci_perturbed_zero isOpen_univ hh_smooth (Set.mem_univ x) b d)
    (hasDerivAt_ricci_perturbed isOpen_univ hh_smooth (fun y _ => hh_symm y) (Set.mem_univ x) b d)
  simpa only [hk0] using hprod

private theorem hasDerivAt_quad_scaled_stress
    (M : Matrix (Fin 4) (Fin 4) ℝ)
    {α : ℝ → ℝ} {c : ℝ} (hα0 : α 0 = 0) (hαd : HasDerivAt α c 0)
    {k_s : ℝ → Coordinates} {k : Coordinates}
    (hk0 : k_s 0 = k) (hkc : ContinuousAt k_s 0) :
    HasDerivAt
      (fun s => quad (α s • M) (k_s s) (k_s s))
      (c * quad M k k) 0 := by
  have heq : (fun s => quad (α s • M) (k_s s) (k_s s)) =
      fun s => quad M (k_s s) (k_s s) * α s := by
    funext s
    simp only [quad, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    ring
  have hqcont : ContinuousAt (fun s => quad M (k_s s) (k_s s)) 0 := by
    have hexp : (fun s => quad M (k_s s) (k_s s)) =
        fun s => ∑ b : Fin 4, ∑ d : Fin 4, k_s s b * (M b d * k_s s d) := by
      funext s
      simp only [quad, dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [hexp]
    refine continuousAt_sum_fin4 fun b => continuousAt_sum_fin4 fun d => ?_
    exact ((continuous_apply b).continuousAt.comp hkc).mul
      (continuousAt_const.mul ((continuous_apply d).continuousAt.comp hkc))
  rw [heq, mul_comm c (quad M k k)]
  simpa only [hk0] using hasDerivAt_continuous_mul_zero hqcont hα0 hαd

private theorem scaled_residual_eventuallyEq_and_hasDerivAt
    {h T : Coordinates → Matrix (Fin 4) (Fin 4) ℝ}
    (hh_smooth : Smooth Set.univ h) (hh_symm : ∀ y, (h y)ᵀ = h y)
    {α : ℝ → ℝ} {c : ℝ} (hα0 : α 0 = 0) (hαd : HasDerivAt α c 0)
    (ħ κ η : ℝ) (x k : Coordinates) {k_s : ℝ → Coordinates}
    (hk0 : k_s 0 = k) (hkc : ContinuousAt k_s 0)
    {ρ : ℝ} (hρ : 0 < ρ)
    (H : ∀ s : ℝ, |s| < ρ →
      LocalHorizon (perturbedMetric h s) (fun y => α s • T y) x (k_s s)) :
    ∃ G : ℝ → ℝ,
      G 0 = 0 ∧
      HasDerivAt G
        (κ * (2 * Real.pi * c * quad (T x) k k -
          ħ * η * quad (LinearizedAreaIdentity.linRicciMatrix h x) k k)) 0 ∧
      (fun s => 4 * Real.pi *
        (if hs : |s| < ρ then clausiusLeadingResidual (H s hs).generator ħ κ η else 0))
        =ᶠ[𝓝 (0 : ℝ)] G := by
  let G : ℝ → ℝ := fun s =>
    2 * Real.pi * κ * quad (α s • T x) (k_s s) (k_s s) -
      ħ * κ * η * quad (ricciMatrix (perturbedMetric h s) x) (k_s s) (k_s s)
  have hG0 : G 0 = 0 := by
    have hr0 : ricciMatrix (perturbedMetric h 0) x = 0 := by
      ext b d
      exact ricci_perturbed_zero isOpen_univ hh_smooth (Set.mem_univ x) b d
    simp [G, hα0, hr0, quad]
  have hGd : HasDerivAt G
      (κ * (2 * Real.pi * c * quad (T x) k k -
        ħ * η * quad (LinearizedAreaIdentity.linRicciMatrix h x) k k)) 0 := by
    have h1 := (hasDerivAt_quad_scaled_stress (T x) hα0 hαd hk0 hkc).const_mul (2 * Real.pi * κ)
    have h2 := (hasDerivAt_quad_ricci_perturbed hh_smooth hh_symm x hk0 hkc).const_mul (ħ * κ * η)
    convert h1.sub h2 using 1
    ring
  have hev : (fun s => 4 * Real.pi *
      (if hs : |s| < ρ then clausiusLeadingResidual (H s hs).generator ħ κ η else 0))
      =ᶠ[𝓝 (0 : ℝ)] G := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hρ] with s hs
    have habs : |s| < ρ := by simpa [Metric.mem_ball, Real.dist_eq] using hs
    simp only [habs, ↓reduceDIte]
    rw [clausiusLeadingResidual_eq, (H s habs).start, (H s habs).direction]
  exact ⟨G, hG0, hGd, hev⟩

private theorem firstOrderClausiusForFamily_scaled_iff
    {h T : Coordinates → Matrix (Fin 4) (Fin 4) ℝ}
    (hh_smooth : Smooth Set.univ h) (hh_symm : ∀ y, (h y)ᵀ = h y)
    (hT_smooth : Smooth Set.univ T)
    {α : ℝ → ℝ} {c : ℝ} (hα0 : α 0 = 0) (hαd : HasDerivAt α c 0)
    (ħ η : ℝ) :
    FirstOrderClausiusForFamily (fun s => perturbedMetric h s) (fun s x => α s • T x) ħ η ↔
      ∀ (x k : Coordinates), quad (minkowskiMat (d := 4)) k k = 0 →
        2 * Real.pi * c * quad (T x) k k =
          ħ * η * quad (LinearizedAreaIdentity.linRicciMatrix h x) k k := by
  have h4pi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
  constructor
  · intro hC x k hk
    obtain ⟨k_s, ρ, hρ, hk0, hkc, hnull, ⟨H⟩⟩ :=
      exists_perturbed_localHorizon_family hh_smooth hh_symm hT_smooth α x k hk
    have hk_p0 : quad (perturbedMetric h 0 x) k k = 0 := by
      simpa [perturbedMetric] using hk
    have ho := hC x k hk_p0 1 one_pos k_s hk0 hkc hnull ρ hρ H
    obtain ⟨G, hG0, hGd, hev⟩ :=
      scaled_residual_eventuallyEq_and_hasDerivAt hh_smooth hh_symm hα0 hαd ħ 1 η x k hk0 hkc hρ H
    have hGo : G =o[𝓝 (0 : ℝ)] id :=
      (ho.const_mul_left (4 * Real.pi)).congr' hev (EventuallyEq.refl _ _)
    have hGd0 : HasDerivAt G 0 0 := by
      rw [hasDerivAt_iff_isLittleO_nhds_zero]
      refine hGo.congr_left fun s => ?_
      simp [hG0]
    have hzero := hGd.unique hGd0
    linarith
  · intro hEq x k hk κ _ k_s hk0 hkc _ ρ hρ H
    have hk_m : quad (minkowskiMat (d := 4)) k k = 0 := by
      simpa [perturbedMetric] using hk
    obtain ⟨G, hG0, hGd, hev⟩ :=
      scaled_residual_eventuallyEq_and_hasDerivAt hh_smooth hh_symm hα0 hαd ħ κ η x k hk0 hkc hρ H
    have hderiv0 : κ * (2 * Real.pi * c * quad (T x) k k -
        ħ * η * quad (LinearizedAreaIdentity.linRicciMatrix h x) k k) = 0 := by
      rw [hEq x k hk_m, sub_self, mul_zero]
    rw [hderiv0] at hGd
    have hGo : G =o[𝓝 (0 : ℝ)] fun s => s := by
      have ho := hasDerivAt_iff_isLittleO_nhds_zero.mp hGd
      refine ho.congr_left fun s => ?_
      simp [hG0]
    have h4o : (fun s => 4 * Real.pi *
        (if hs : |s| < ρ then clausiusLeadingResidual (H s hs).generator ħ κ η else 0))
        =o[𝓝 (0 : ℝ)] fun s => s :=
      hGo.congr' hev.symm (EventuallyEq.refl _ _)
    refine (h4o.const_mul_left (4 * Real.pi)⁻¹).congr_left fun s => ?_
    rw [← mul_assoc, inv_mul_cancel₀ h4pi, one_mul]

private theorem bigOClausiusForFamily_scaled
    {h T : Coordinates → Matrix (Fin 4) (Fin 4) ℝ}
    (hh_smooth : Smooth Set.univ h) (hh_symm : ∀ y, (h y)ᵀ = h y)
    {α : ℝ → ℝ} {c : ℝ} (hα0 : α 0 = 0) (hαd : HasDerivAt α c 0)
    (ħ η : ℝ) :
    BigOClausiusForFamily (fun s => perturbedMetric h s) (fun s x => α s • T x) ħ η := by
  have h4pi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
  intro x k _ κ _ k_s hk0 hkc _ ρ hρ H
  obtain ⟨G, hG0, hGd, hev⟩ :=
    scaled_residual_eventuallyEq_and_hasDerivAt hh_smooth hh_symm hα0 hαd ħ κ η x k hk0 hkc hρ H
  let L : ℝ := κ * (2 * Real.pi * c * quad (T x) k k -
    ħ * η * quad (LinearizedAreaIdentity.linRicciMatrix h x) k k)
  have ho : (fun s => G s - L * s) =o[𝓝 (0 : ℝ)] fun s => s := by
    have h1 := hasDerivAt_iff_isLittleO_nhds_zero.mp hGd
    refine h1.congr_left fun s => ?_
    simp only [zero_add, hG0, sub_zero, smul_eq_mul, L]
    ring
  have hGO : G =O[𝓝 (0 : ℝ)] fun s => s := by
    have hL : (fun s : ℝ => L * s) =O[𝓝 (0 : ℝ)] fun s => s :=
      (isBigO_refl (fun s : ℝ => s) (𝓝 (0 : ℝ))).const_mul_left L
    refine (ho.isBigO.add hL).congr_left fun s => ?_
    ring
  have h4O : (fun s => 4 * Real.pi *
      (if hs : |s| < ρ then clausiusLeadingResidual (H s hs).generator ħ κ η else 0))
      =O[𝓝 (0 : ℝ)] fun s => s :=
    hGO.congr' hev.symm (EventuallyEq.refl _ _)
  refine (h4O.const_mul_left (4 * Real.pi)⁻¹).congr_left fun s => ?_
  rw [← mul_assoc, inv_mul_cancel₀ h4pi, one_mul]

private theorem linRiemann_smul
    {h : Coordinates → Matrix (Fin 4) (Fin 4) ℝ} (hh : Smooth Set.univ h)
    (c : ℝ) (a b c' d : Fin 4) (x : Coordinates) :
    linRiemann (fun y => c • h y) a b c' d x = c * linRiemann h a b c' d x := by
  have hc_smooth : Smooth Set.univ (fun y => c • h y) := fun i j =>
    contDiffOn_const.mul (hh i j)
  have hpd2 : ∀ i j u v : Fin 4,
      pd u (pd v (fun y => (c • h y) i j)) x = c * pd u (pd v (fun y => h y i j)) x := by
    intro i j u v
    have h1 : pd v (fun y => c * h y i j) = fun y => c * pd v (fun y => h y i j) y :=
      funext fun y => pd_const_mul c (hh.apply_differentiableAt isOpen_univ (Set.mem_univ y) i j) v
    change pd u (pd v (fun y => c * h y i j)) x = _
    rw [h1, pd_const_mul c
      (differentiableAt_of_smoothOn isOpen_univ (smooth_pd isOpen_univ (hh i j) v)
        (Set.mem_univ x)) u]
  rw [linRiemann_formula isOpen_univ hc_smooth (Set.mem_univ x),
    linRiemann_formula isOpen_univ hh (Set.mem_univ x)]
  simp only [hpd2]
  ring

private theorem linRicci_smul
    {h : Coordinates → Matrix (Fin 4) (Fin 4) ℝ} (hh : Smooth Set.univ h)
    (c : ℝ) (b d : Fin 4) (x : Coordinates) :
    linRicci (fun y => c • h y) b d x = c * linRicci h b d x := by
  unfold linRicci
  simp_rw [linRiemann_smul hh c _ b _ d x]
  rw [Finset.mul_sum]

private theorem linEinstein_smul
    {h : Coordinates → Matrix (Fin 4) (Fin 4) ℝ} (hh : Smooth Set.univ h)
    (c : ℝ) (b d : Fin 4) (x : Coordinates) :
    linEinstein (fun y => c • h y) b d x = c * linEinstein h b d x := by
  unfold linEinstein linScalarCurvature
  simp_rw [linRicci_smul hh c]
  have hsum : ∑ i : Fin 4, ∑ j : Fin 4, minkowskiMat i j * (c * linRicci h i j x) =
      c * ∑ i : Fin 4, ∑ j : Fin 4, minkowskiMat i j * linRicci h i j x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]
  ring

private theorem admissible_smul
    {h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : LinearizedAreaIdentity.AdmissiblePerturbation h) (c : ℝ) :
    LinearizedAreaIdentity.AdmissiblePerturbation (fun x => c • h x) where
  smooth := fun a b => contDiffOn_const.mul (hh.smooth a b)
  symm := fun x => by rw [Matrix.transpose_smul, hh.symm x]
  plane_deriv_decay := fun g s => by
    obtain ⟨C, hC⟩ := hh.plane_deriv_decay g s
    refine ⟨|c| * C, fun y a b u v => ?_⟩
    let x := LinearizedAreaIdentity.poincareEdgeParam g s y
    have hpd1 : pd u (fun z => (c • h z) a b) x = c * pd u (fun z => h z a b) x :=
      pd_const_mul c (hh.smooth.apply_differentiableAt isOpen_univ (Set.mem_univ x) a b) u
    have hpd2 : pd u (pd v (fun z => (c • h z) a b)) x =
        c * pd u (pd v (fun z => h z a b)) x := by
      have h1 : pd v (fun z => c * h z a b) = fun z => c * pd v (fun z => h z a b) z :=
        funext fun z =>
          pd_const_mul c (hh.smooth.apply_differentiableAt isOpen_univ (Set.mem_univ z) a b) v
      change pd u (pd v (fun z => c * h z a b)) x = _
      rw [h1, pd_const_mul c
        (differentiableAt_of_smoothOn isOpen_univ (smooth_pd isOpen_univ (hh.smooth a b) v)
          (Set.mem_univ x)) u]
    obtain ⟨h1, h2⟩ := hC y a b u v
    refine ⟨?_, ?_⟩
    · change |pd u (fun z => (c • h z) a b) x| ≤ |c| * C / (1 + ‖y‖) ^ 2
      rw [hpd1, abs_mul, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left h1 (abs_nonneg c)
    · change |pd u (pd v (fun z => (c • h z) a b)) x| ≤ |c| * C / (1 + ‖y‖) ^ 3
      rw [hpd2, abs_mul, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left h2 (abs_nonneg c)
  ricci_null_hyperplane_integrable := fun g => by
    have heq : (fun z : ℝ × (Fin 2 → ℝ) =>
        quad (LinearizedAreaIdentity.linRicciMatrix (fun x => c • h x)
            (LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2))
          (LinearizedAreaIdentity.poincareNullDir g)
          (LinearizedAreaIdentity.poincareNullDir g)) =
        fun z => c * quad (LinearizedAreaIdentity.linRicciMatrix h
            (LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2))
          (LinearizedAreaIdentity.poincareNullDir g)
          (LinearizedAreaIdentity.poincareNullDir g) := by
      funext z
      have hmat : LinearizedAreaIdentity.linRicciMatrix (fun x => c • h x)
          (LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2) =
          c • LinearizedAreaIdentity.linRicciMatrix h
            (LinearizedAreaIdentity.poincareEdgeParam g z.1 z.2) := by
        ext b d
        exact linRicci_smul hh.smooth c b d _
      rw [hmat]
      simp only [quad, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [heq]
    exact (hh.ricci_null_hyperplane_integrable g).const_mul c

private theorem quad_linRicci_of_linEinstein_eq
    {h T : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ} {c : ℝ}
    (hEin : ∀ (x : MinkowskiSpace) (a b : Fin 4), linEinstein h a b x = c * T x a b)
    (x k : Coordinates) (hk : quad (minkowskiMat (d := 4)) k k = 0) :
    quad (LinearizedAreaIdentity.linRicciMatrix h x) k k = c * quad (T x) k k := by
  have hR_eq : ∀ a b : Fin 4,
      linRicci h a b x = c * T x a b +
        (linScalarCurvature h x / 2) * minkowskiMat (d := 4) a b := by
    intro a b
    have he := hEin x a b
    unfold linEinstein at he
    linarith
  have h1 : quad (LinearizedAreaIdentity.linRicciMatrix h x) k k =
      c * quad (T x) k k +
        (linScalarCurvature h x / 2) * quad (minkowskiMat (d := 4)) k k := by
    simp only [quad, dotProduct, Matrix.mulVec, LinearizedAreaIdentity.linRicciMatrix,
      Matrix.of_apply, Finset.mul_sum, hR_eq]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [h1, hk, mul_zero, add_zero]

private theorem exists_null_contraction_of_pos_T00
    {m : ℝ} (hm : 0 < m) (f : SchwartzSpace4)
    (hT00 : ∃ x : MinkowskiSpace,
      0 < ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x 0 0) :
    ∃ (x k : Coordinates),
      quad (minkowskiMat (d := 4)) k k = 0 ∧
      quad (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x) k k ≠ 0 := by
  obtain ⟨x₀, hx₀⟩ := hT00
  by_contra hno
  push Not at hno
  have hpd_zero : ∀ (x : MinkowskiSpace) (a : Fin 4),
      pd a (ClassicalWaveModularEnergy.classicalWave m hm f) x = 0 := by
    intro x
    have hlin : ∀ k : Coordinates, quad (minkowskiMat (d := 4)) k k = 0 →
        ∑ a : Fin 4, k a * pd a (ClassicalWaveModularEnergy.classicalWave m hm f) x = 0 := by
      intro k hk
      have hTk := hno x k hk
      have hk_m : k ⬝ᵥ (minkowskiMat (d := 4) *ᵥ k) = 0 := hk
      rw [quad, ClassicalWaveModularEnergy.classicalWaveStressEnergy_null_contraction m hm f x k
        hk_m] at hTk
      exact sq_eq_zero_iff.mp hTk
    have hnull_vec : ∀ a b c d : ℝ, -a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 0 →
        quad (minkowskiMat (d := 4)) ![a, b, c, d] ![a, b, c, d] = 0 := fun a b c d h => by
      rw [quad_minkowskiMat_expand]
      simpa [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using h
    have hp01p := hlin ![1, 1, 0, 0] (hnull_vec 1 1 0 0 (by norm_num))
    have hp01m := hlin ![1, -1, 0, 0] (hnull_vec 1 (-1) 0 0 (by norm_num))
    have hp02p := hlin ![1, 0, 1, 0] (hnull_vec 1 0 1 0 (by norm_num))
    have hp03p := hlin ![1, 0, 0, 1] (hnull_vec 1 0 0 1 (by norm_num))
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      one_mul, zero_mul, neg_one_mul, add_zero] at hp01p hp01m hp02p hp03p
    intro a
    fin_cases a
    · change pd 0 (ClassicalWaveModularEnergy.classicalWave m hm f) x = 0; linarith
    · change pd 1 (ClassicalWaveModularEnergy.classicalWave m hm f) x = 0; linarith
    · change pd 2 (ClassicalWaveModularEnergy.classicalWave m hm f) x = 0; linarith
    · change pd 3 (ClassicalWaveModularEnergy.classicalWave m hm f) x = 0; linarith
  have hpd2_zero : ∀ (a : Fin 4) (x : MinkowskiSpace),
      pd a (pd a (ClassicalWaveModularEnergy.classicalWave m hm f)) x = 0 := by
    intro a x
    have hfn : pd a (ClassicalWaveModularEnergy.classicalWave m hm f) = fun _ => 0 :=
      funext fun y => hpd_zero y a
    rw [hfn, pd_const]
  have hwave_zero : ClassicalWaveModularEnergy.classicalWave m hm f x₀ = 0 := by
    have hkg := ClassicalWaveModularEnergy.classicalWave_kleinGordon m hm f x₀
    simp_rw [hpd2_zero] at hkg
    simp only [Finset.sum_const_zero, sub_self, zero_add] at hkg
    have hmp : (2 * Real.pi * m) ^ 2 ≠ 0 := by positivity
    exact (mul_eq_zero.mp hkg).resolve_left hmp
  have hT0 : ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x₀ 0 0 = 0 := by
    rw [ClassicalWaveModularEnergy.classicalWaveStressEnergy_zero_zero, hwave_zero]
    simp [hpd_zero]
  linarith

section MainStatements

theorem coherentAreaBalance_iff_firstOrder_clausius
    {m G ħ : ℝ} (hm : 0 < m) (hG : 0 < G) (hħ : 0 < ħ)
    {h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : LinearizedAreaIdentity.AdmissiblePerturbation h) (f : SchwartzSpace4) :
    (∀ (x k : Coordinates), quad (minkowskiMat (d := 4)) k k = 0 →
      ∃ (k_s : ℝ → Coordinates) (ρ : ℝ),
        0 < ρ ∧ k_s 0 = k ∧ ContinuousAt k_s 0 ∧
        (∀ᶠ s in 𝓝 (0 : ℝ), quad (perturbedMetric h s x) (k_s s) (k_s s) = 0) ∧
        Nonempty (∀ s : ℝ, |s| < ρ →
          LocalHorizon (perturbedMetric h s)
            (fun y => s • ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f y)
            x (k_s s))) ∧
    (∀ (s : ℝ) (x k : Coordinates) (κ : ℝ)
      (H : LocalHorizon (perturbedMetric h s)
        (fun y => s • ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f y) x k),
      H.generator.ClausiusLeadingOrder ħ κ (1 / (4 * G * ħ)) ↔
        clausiusLeadingResidual H.generator ħ κ (1 / (4 * G * ħ)) = 0) ∧
    (FirstOrderLinearizedClausius h
        (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f)
        ħ (1 / (4 * G * ħ)) ↔
      CoherentAreaBalance m hm G h f) ∧
    (FirstOrderLinearizedClausius h
        (ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f)
        ħ (1 / (4 * G * ħ)) ↔
      (∀ (x : MinkowskiSpace) (a b : Fin 4),
        linEinstein h a b x =
          8 * Real.pi * G *
            ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f x a b)) := by
  let T := ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f
  have hT_smooth : Smooth Set.univ T :=
    ClassicalWaveModularEnergy.classicalWaveStressEnergy_smooth m hm f
  have hFirst_iff :
      FirstOrderLinearizedClausius h T ħ (1 / (4 * G * ħ)) ↔
        ∀ (x k : Coordinates), quad (minkowskiMat (d := 4)) k k = 0 →
          quad (LinearizedAreaIdentity.linRicciMatrix h x) k k =
            8 * Real.pi * G * quad (T x) k k := by
    refine (firstOrderClausiusForFamily_scaled_iff hh.smooth hh.symm hT_smooth
      rfl (hasDerivAt_id (0 : ℝ)) ħ (1 / (4 * G * ħ))).trans ?_
    refine forall₃_congr fun x k _ => ?_
    have h4G : (4 * G : ℝ) ≠ 0 := by positivity
    have hħne : ħ ≠ 0 := hħ.ne'
    have hη_eq : ħ * (1 / (4 * G * ħ)) = 1 / (4 * G) := by
      field_simp [h4G, hħne]
    rw [mul_one, hη_eq]
    constructor
    · intro heq
      have hmul := congrArg (fun u => 4 * G * u) heq
      field_simp [h4G] at hmul
      linarith
    · intro heq
      rw [heq]
      field_simp [h4G]
      ring
  have hBal_iff_Ein :
      CoherentAreaBalance m hm G h f ↔
        ∀ (x : MinkowskiSpace) (a b : Fin 4),
          linEinstein h a b x = 8 * Real.pi * G * T x a b := by
    have hbase :=
      coherent_araki_entropy_areaAccel_secondDeriv_iff_linearized_einstein hm hG hh f
    constructor
    · intro hbal
      exact hbase.mp hbal.2
    · intro hEin
      exact ⟨hG, hbase.mpr hEin⟩
  have hFirst_to_Bal :
      FirstOrderLinearizedClausius h T ħ (1 / (4 * G * ħ)) →
        CoherentAreaBalance m hm G h f := by
    intro hF
    have hnull := hFirst_iff.mp hF
    refine ⟨hG, fun p s => ?_⟩
    have hp_null :
        quad (minkowskiMat (d := 4))
          (LinearizedAreaIdentity.poincareNullDir p)
          (LinearizedAreaIdentity.poincareNullDir p) = 0 := by
      change quad (minkowskiMat (d := 4))
        (PlanesToLinearizedEinstein.poincareNullDir p)
        (PlanesToLinearizedEinstein.poincareNullDir p) = 0
      rw [PlanesToLinearizedEinstein.quad_minkowskiMat_eq_lorentzInner]
      exact (PlanesToLinearizedEinstein.poincareEdgeParam_tangent_orthonormal p).1
    have hA := LinearizedAreaIdentity.integral_linRicci_poincare_eq_neg_areaAccel hh p s
    have hS := (wedgeArakiEntropy_hasDerivAt_second hm f p s).2.2.2.1
    have hpt :
        (fun y : Fin 2 → ℝ =>
          quad (LinearizedAreaIdentity.linRicciMatrix h
              (LinearizedAreaIdentity.poincareEdgeParam p s y))
            (LinearizedAreaIdentity.poincareNullDir p)
            (LinearizedAreaIdentity.poincareNullDir p)) =
        fun y : Fin 2 → ℝ =>
          (8 * Real.pi * G) *
            quad (T (LinearizedAreaIdentity.poincareEdgeParam p s y))
              (LinearizedAreaIdentity.poincareNullDir p)
              (LinearizedAreaIdentity.poincareNullDir p) :=
      funext fun y => hnull (LinearizedAreaIdentity.poincareEdgeParam p s y)
        (LinearizedAreaIdentity.poincareNullDir p) hp_null
    rw [hpt, MeasureTheory.integral_const_mul] at hA
    have h4G : (4 * G : ℝ) ≠ 0 := by positivity
    rw [hS]
    have harea : LinearizedAreaIdentity.areaAccel h p s =
        -(8 * Real.pi * G * ∫ y : Fin 2 → ℝ,
          quad (T (LinearizedAreaIdentity.poincareEdgeParam p s y))
            (LinearizedAreaIdentity.poincareNullDir p)
            (LinearizedAreaIdentity.poincareNullDir p)) := by
      linarith
    rw [harea]
    field_simp [h4G]
    ring
  have hEin_to_First :
      (∀ (x : MinkowskiSpace) (a b : Fin 4),
        linEinstein h a b x = 8 * Real.pi * G * T x a b) →
      FirstOrderLinearizedClausius h T ħ (1 / (4 * G * ħ)) := fun hEin =>
    hFirst_iff.mpr fun x k hk => quad_linRicci_of_linEinstein_eq hEin x k hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x k hk
    exact exists_perturbed_localHorizon_family hh.smooth hh.symm hT_smooth (fun s => s) x k hk
  · intro _ _ _ κ H
    exact clausiusLeadingOrder_iff_residual_eq_zero H.generator ħ κ (1 / (4 * G * ħ))
  · exact ⟨hFirst_to_Bal, fun hbal => hEin_to_First (hBal_iff_Ein.mp hbal)⟩
  · exact ⟨fun hF => hBal_iff_Ein.mp (hFirst_to_Bal hF), hEin_to_First⟩

theorem coherentAreaBalance_equiv_witness_and_controls
    {m G ħ : ℝ} (hm : 0 < m) (hG : 0 < G) (hħ : 0 < ħ) :
    ∃ (f : SchwartzSpace4) (h : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ),
      let T := ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f
      let hScaled : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ := fun x => (2 : ℝ) • h x
      let hNeg : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ := fun x => -(h x)
      let hZero : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ := 0
      f ≠ 0 ∧
      (∃ x : MinkowskiSpace, ClassicalWaveModularEnergy.classicalWave m hm f x ≠ 0) ∧
      (∃ x : MinkowskiSpace, 0 < T x 0 0) ∧
      LinearizedAreaIdentity.AdmissiblePerturbation h ∧
      (∃ x : MinkowskiSpace, h x ≠ 0) ∧
      (∃ x : MinkowskiSpace, 0 < linEinstein h 0 0 x) ∧
      FirstOrderLinearizedClausius h T ħ (1 / (4 * G * ħ)) ∧
      CoherentAreaBalance m hm G h f ∧
      (∀ (x : MinkowskiSpace) (a b : Fin 4),
        linEinstein h a b x = 8 * Real.pi * G * T x a b) ∧
      (LinearizedAreaIdentity.AdmissiblePerturbation hScaled ∧
        ¬ FirstOrderLinearizedClausius hScaled T ħ (1 / (4 * G * ħ)) ∧
        ¬ CoherentAreaBalance m hm G hScaled f ∧
        ¬ (∀ (x : MinkowskiSpace) (a b : Fin 4),
          linEinstein hScaled a b x = 8 * Real.pi * G * T x a b)) ∧
      (¬ FirstOrderLinearizedClausius h T ħ (-(1 / (4 * G * ħ))) ∧
        LinearizedAreaIdentity.AdmissiblePerturbation hNeg ∧
        FirstOrderLinearizedClausius hNeg T ħ (-(1 / (4 * G * ħ))) ∧
        ¬ CoherentAreaBalance m hm G hNeg f) ∧
      (¬ FirstOrderClausiusForFamily
          (fun s => perturbedMetric h s) (fun s x => (s ^ 2) • T x) ħ (1 / (4 * G * ħ)) ∧
        LinearizedAreaIdentity.AdmissiblePerturbation hZero ∧
        FirstOrderClausiusForFamily
          (fun s => perturbedMetric hZero s) (fun s x => (s ^ 2) • T x) ħ (1 / (4 * G * ħ)) ∧
        ¬ CoherentAreaBalance m hm G hZero f) ∧
      BigOClausiusForFamily
        (fun s => perturbedMetric hScaled s) (fun s x => s • T x) ħ (1 / (4 * G * ħ)) := by
  obtain ⟨f, h, hf_ne, hwave, hT00, hadm, _, hG00, hh_ne, hEin, _, _⟩ :=
    exists_nonzero_wave_admissible_araki_einstein_witness hm hG
  let T := ClassicalWaveModularEnergy.classicalWaveStressEnergy m hm f
  let hScaled : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ := fun x => (2 : ℝ) • h x
  let hNeg : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ := fun x => -(h x)
  let hZero : MinkowskiSpace → Matrix (Fin 4) (Fin 4) ℝ := 0
  have hT_smooth : Smooth Set.univ T :=
    ClassicalWaveModularEnergy.classicalWaveStressEnergy_smooth m hm f
  have hNeg_eq : hNeg = fun x => (-1 : ℝ) • h x := by
    funext x; simp [hNeg]
  have hZero_eq : hZero = fun x => (0 : ℝ) • h x := by
    funext x; simp [hZero]
  obtain ⟨_, _, hEquiv_bal, hEquiv_ein⟩ :=
    coherentAreaBalance_iff_firstOrder_clausius hm hG hħ hadm f
  have hFirst : FirstOrderLinearizedClausius h T ħ (1 / (4 * G * ħ)) :=
    hEquiv_ein.mpr hEin
  have hBal : CoherentAreaBalance m hm G h f := hEquiv_bal.mp hFirst
  obtain ⟨x₀, hx₀⟩ := hT00
  obtain ⟨xn, kn, hkn, hTkn_ne⟩ := exists_null_contraction_of_pos_T00 hm f ⟨x₀, hx₀⟩
  have hRkn : quad (LinearizedAreaIdentity.linRicciMatrix h xn) kn kn =
      8 * Real.pi * G * quad (T xn) kn kn :=
    quad_linRicci_of_linEinstein_eq hEin xn kn hkn
  have h8piG_pos : 0 < 8 * Real.pi * G := by positivity
  have h4G : (4 * G : ℝ) ≠ 0 := by positivity
  have hħne : ħ ≠ 0 := hħ.ne'
  have hadm_scaled : LinearizedAreaIdentity.AdmissiblePerturbation hScaled :=
    admissible_smul hadm 2
  have hNotEin_scaled : ¬ (∀ (x : MinkowskiSpace) (a b : Fin 4),
      linEinstein hScaled a b x = 8 * Real.pi * G * T x a b) := by
    intro hEs
    have h0 := hEs x₀ 0 0
    have hsm : linEinstein hScaled 0 0 x₀ = 2 * linEinstein h 0 0 x₀ :=
      linEinstein_smul hadm.smooth 2 0 0 x₀
    rw [hsm, hEin x₀ 0 0] at h0
    nlinarith [mul_pos h8piG_pos hx₀]
  obtain ⟨_, _, hScaled_bal, hScaled_ein⟩ :=
    coherentAreaBalance_iff_firstOrder_clausius hm hG hħ hadm_scaled f
  have hNotFirst_scaled : ¬ FirstOrderLinearizedClausius hScaled T ħ (1 / (4 * G * ħ)) :=
    fun hF => hNotEin_scaled (hScaled_ein.mp hF)
  have hNotBal_scaled : ¬ CoherentAreaBalance m hm G hScaled f :=
    fun hB => hNotFirst_scaled (hScaled_bal.mpr hB)
  have hadm_neg : LinearizedAreaIdentity.AdmissiblePerturbation hNeg := by
    rw [hNeg_eq]
    exact admissible_smul hadm (-1)
  have hNotFirst_h_negEta : ¬ FirstOrderLinearizedClausius h T ħ (-(1 / (4 * G * ħ))) := by
    intro hF
    have hnull := (firstOrderClausiusForFamily_scaled_iff hadm.smooth hadm.symm hT_smooth
      rfl (hasDerivAt_id (0 : ℝ)) ħ (-(1 / (4 * G * ħ)))).mp hF xn kn hkn
    rw [mul_one, hRkn] at hnull
    have hsimp : ħ * -(1 / (4 * G * ħ)) * (8 * Real.pi * G * quad (T xn) kn kn) =
        -(2 * Real.pi * quad (T xn) kn kn) := by
      field_simp [h4G, hħne]
      ring
    rw [hsimp] at hnull
    have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hzero : 2 * Real.pi * quad (T xn) kn kn = 0 := by linarith
    exact hTkn_ne ((mul_eq_zero.mp hzero).resolve_left hpi_ne)
  have hFirst_hNeg_negEta : FirstOrderLinearizedClausius hNeg T ħ (-(1 / (4 * G * ħ))) := by
    refine (firstOrderClausiusForFamily_scaled_iff hadm_neg.smooth hadm_neg.symm hT_smooth
      rfl (hasDerivAt_id (0 : ℝ)) ħ (-(1 / (4 * G * ħ)))).mpr fun x k hk => ?_
    have hRneg : quad (LinearizedAreaIdentity.linRicciMatrix hNeg x) k k =
        -(quad (LinearizedAreaIdentity.linRicciMatrix h x) k k) := by
      have hmat : LinearizedAreaIdentity.linRicciMatrix hNeg x =
          (-1 : ℝ) • LinearizedAreaIdentity.linRicciMatrix h x := by
        ext b d
        rw [hNeg_eq]
        exact linRicci_smul hadm.smooth (-1) b d x
      rw [hmat]
      simp only [quad, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      ring
    rw [mul_one, hRneg, quad_linRicci_of_linEinstein_eq hEin x k hk]
    field_simp [h4G, hħne]
    ring
  have hNotBal_hNeg : ¬ CoherentAreaBalance m hm G hNeg f := by
    intro hB
    obtain ⟨_, _, hNeg_bal, hNeg_ein⟩ :=
      coherentAreaBalance_iff_firstOrder_clausius hm hG hħ hadm_neg f
    have h0 := (hNeg_ein.mp (hNeg_bal.mpr hB)) x₀ 0 0
    have hsm : linEinstein hNeg 0 0 x₀ = -(linEinstein h 0 0 x₀) := by
      rw [hNeg_eq]
      simpa using linEinstein_smul hadm.smooth (-1) 0 0 x₀
    rw [hsm, hEin x₀ 0 0] at h0
    nlinarith [mul_pos h8piG_pos hx₀]
  have hSq0 : ((0 : ℝ) ^ 2) = 0 := by norm_num
  have hSqd : HasDerivAt (fun s : ℝ => s ^ 2) 0 0 := by
    simpa using hasDerivAt_pow 2 (0 : ℝ)
  have hNotFirst_sq_h : ¬ FirstOrderClausiusForFamily
      (fun s => perturbedMetric h s) (fun s x => (s ^ 2) • T x) ħ (1 / (4 * G * ħ)) := by
    intro hF
    have hnull := (firstOrderClausiusForFamily_scaled_iff hadm.smooth hadm.symm hT_smooth
      hSq0 hSqd ħ (1 / (4 * G * ħ))).mp hF xn kn hkn
    rw [hRkn] at hnull
    have hsimp : ħ * (1 / (4 * G * ħ)) * (8 * Real.pi * G * quad (T xn) kn kn) =
        2 * Real.pi * quad (T xn) kn kn := by
      field_simp [h4G, hħne]
      ring
    rw [mul_zero, zero_mul, hsimp] at hnull
    have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    exact hTkn_ne ((mul_eq_zero.mp hnull.symm).resolve_left hpi_ne)
  have hadm_zero : LinearizedAreaIdentity.AdmissiblePerturbation hZero := by
    rw [hZero_eq]
    exact admissible_smul hadm 0
  have hFirst_sq_zero : FirstOrderClausiusForFamily
      (fun s => perturbedMetric hZero s) (fun s x => (s ^ 2) • T x) ħ (1 / (4 * G * ħ)) := by
    refine (firstOrderClausiusForFamily_scaled_iff hadm_zero.smooth hadm_zero.symm hT_smooth
      hSq0 hSqd ħ (1 / (4 * G * ħ))).mpr fun x k _ => ?_
    have hmat : LinearizedAreaIdentity.linRicciMatrix hZero x = 0 := by
      ext b d
      rw [hZero_eq]
      change linRicci (fun y => (0 : ℝ) • h y) b d x = 0
      rw [linRicci_smul hadm.smooth 0 b d x, zero_mul]
    rw [hmat]
    simp [quad]
  have hNotBal_zero : ¬ CoherentAreaBalance m hm G hZero f := by
    intro hB
    obtain ⟨_, _, hZero_bal, hZero_ein⟩ :=
      coherentAreaBalance_iff_firstOrder_clausius hm hG hħ hadm_zero f
    have h0 := (hZero_ein.mp (hZero_bal.mpr hB)) x₀ 0 0
    have hsm : linEinstein hZero 0 0 x₀ = 0 := by
      rw [hZero_eq]
      simpa using linEinstein_smul hadm.smooth 0 0 0 x₀
    rw [hsm] at h0
    nlinarith [mul_pos h8piG_pos hx₀]
  have hBigO_scaled : BigOClausiusForFamily
      (fun s => perturbedMetric hScaled s) (fun s x => s • T x) ħ (1 / (4 * G * ħ)) :=
    bigOClausiusForFamily_scaled hadm_scaled.smooth hadm_scaled.symm
      rfl (hasDerivAt_id (0 : ℝ)) ħ (1 / (4 * G * ħ))
  exact ⟨f, h, hf_ne, hwave, ⟨x₀, hx₀⟩, hadm, hh_ne, hG00, hFirst, hBal, hEin,
    ⟨hadm_scaled, hNotFirst_scaled, hNotBal_scaled, hNotEin_scaled⟩,
    ⟨hNotFirst_h_negEta, hadm_neg, hFirst_hNeg_negEta, hNotBal_hNeg⟩,
    ⟨hNotFirst_sq_h, hadm_zero, hFirst_sq_zero, hNotBal_zero⟩,
    hBigO_scaled⟩

end MainStatements

assert_pure_kernel clausiusLeadingResidual
assert_pure_kernel FirstOrderClausiusForFamily
assert_pure_kernel FirstOrderLinearizedClausius
assert_pure_kernel BigOClausiusForFamily

assert_no_sorry coherentAreaBalance_iff_firstOrder_clausius
assert_no_sorry coherentAreaBalance_equiv_witness_and_controls

assert_pure_kernel coherentAreaBalance_iff_firstOrder_clausius
assert_pure_kernel coherentAreaBalance_equiv_witness_and_controls

assert_statement_coupled coherentAreaBalance_iff_firstOrder_clausius
  [LinearizedAreaIdentity.AdmissiblePerturbation, quad, minkowskiMat, perturbedMetric,
    LocalHorizon, ClassicalWaveModularEnergy.classicalWaveStressEnergy,
    Generator.ClausiusLeadingOrder, clausiusLeadingResidual,
    FirstOrderLinearizedClausius, CoherentAreaBalance, linEinstein]
assert_statement_coupled coherentAreaBalance_equiv_witness_and_controls
  [ClassicalWaveModularEnergy.classicalWave, ClassicalWaveModularEnergy.classicalWaveStressEnergy,
    LinearizedAreaIdentity.AdmissiblePerturbation, linEinstein, FirstOrderLinearizedClausius,
    CoherentAreaBalance, FirstOrderClausiusForFamily, perturbedMetric, BigOClausiusForFamily]

end PhysProof.CoherentAreaBalanceEquiv
