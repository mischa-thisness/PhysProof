import PhysProof.Foundations.Holography.AreaTheorem
import Mathlib.Analysis.Real.Pi.Bounds
import PhysProof.Util.AssertPureKernel

/-! Spinning Kerr Area and Disjoint Gate Bridge — Exact physical-unit A_Kerr(M, chi), spin anti-monotonicity, disjoint inspiral-ringdown gate contract, Malmquist P_det reweighting, and negative mutants. -/

set_option linter.style.longLine false
set_option linter.unusedFintypeInType false
namespace PhysProof
namespace Holography
namespace KerrAreaSpinBridge

open scoped BigOperators

noncomputable def kerrAreaPhysical (G c M χ : ℝ) : ℝ :=
  8 * Real.pi * (G * M / c ^ 2) ^ 2 * (1 + Real.sqrt (1 - χ ^ 2))

noncomputable def kerrAreaDelta (G c M₁ χ₁ M₂ χ₂ Mf χf : ℝ) : ℝ :=
  kerrAreaPhysical G c Mf χf - (kerrAreaPhysical G c M₁ χ₁ + kerrAreaPhysical G c M₂ χ₂)

theorem kerrAreaPhysical_unit_eq_kerrHorizonArea (M χ : ℝ) :
    kerrAreaPhysical 1 1 M χ = kerrHorizonArea M χ := by
  unfold kerrAreaPhysical kerrHorizonArea schwarzschildHorizonArea schwarzschildRadius
    kerrHorizonAreaFactor
  ring

theorem kerrAreaPhysical_zero_spin (G c M : ℝ) :
    kerrAreaPhysical G c M 0 = 16 * Real.pi * (G * M / c ^ 2) ^ 2 := by
  unfold kerrAreaPhysical
  norm_num
  ring

theorem kerrAreaPhysical_extremal_spin (G c M : ℝ) :
    kerrAreaPhysical G c M 1 = 8 * Real.pi * (G * M / c ^ 2) ^ 2 := by
  unfold kerrAreaPhysical
  norm_num

theorem kerrAreaPhysical_nonneg (G c M χ : ℝ) :
    0 ≤ kerrAreaPhysical G c M χ := by
  unfold kerrAreaPhysical
  have hpi : 0 < Real.pi := Real.pi_pos
  have hfac : 0 ≤ 1 + Real.sqrt (1 - χ ^ 2) := by linarith [Real.sqrt_nonneg (1 - χ ^ 2)]
  positivity

theorem kerrAreaPhysical_pos {G c M χ : ℝ} (hG : G ≠ 0) (hc : c ≠ 0) (hM : M ≠ 0) :
    0 < kerrAreaPhysical G c M χ := by
  unfold kerrAreaPhysical
  have hpi : 0 < Real.pi := Real.pi_pos
  have hGM : G * M / c ^ 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero hG hM) (pow_ne_zero 2 hc)
  have hsq : 0 < (G * M / c ^ 2) ^ 2 := sq_pos_of_ne_zero hGM
  have hfac : 0 < 1 + Real.sqrt (1 - χ ^ 2) := by linarith [Real.sqrt_nonneg (1 - χ ^ 2)]
  positivity

theorem kerrAreaPhysical_bounds (G c M χ : ℝ) :
    8 * Real.pi * (G * M / c ^ 2) ^ 2 ≤ kerrAreaPhysical G c M χ ∧
    kerrAreaPhysical G c M χ ≤ 16 * Real.pi * (G * M / c ^ 2) ^ 2 := by
  unfold kerrAreaPhysical
  have hbase : 0 ≤ 8 * Real.pi * (G * M / c ^ 2) ^ 2 := by
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  have hlo : 1 ≤ 1 + Real.sqrt (1 - χ ^ 2) := by linarith [Real.sqrt_nonneg (1 - χ ^ 2)]
  have hhi : 1 + Real.sqrt (1 - χ ^ 2) ≤ 2 := by
    have hrt : Real.sqrt (1 - χ ^ 2) ≤ 1 := by
      rw [Real.sqrt_le_one]
      nlinarith [sq_nonneg χ]
    linarith
  constructor <;> nlinarith

theorem kerrAreaPhysical_strictAnti_spin {G c M χ₁ χ₂ : ℝ}
    (hG : G ≠ 0) (hc : c ≠ 0) (hM : M ≠ 0) (hlt : |χ₁| < |χ₂|) (hle : |χ₂| ≤ 1) :
    kerrAreaPhysical G c M χ₂ < kerrAreaPhysical G c M χ₁ := by
  unfold kerrAreaPhysical
  have hpi : 0 < Real.pi := Real.pi_pos
  have hGM : G * M / c ^ 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero hG hM) (pow_ne_zero 2 hc)
  have hbase : 0 < 8 * Real.pi * (G * M / c ^ 2) ^ 2 := by
    have hsq : 0 < (G * M / c ^ 2) ^ 2 := sq_pos_of_ne_zero hGM
    positivity
  have hsq_lt : χ₁ ^ 2 < χ₂ ^ 2 := by
    rw [← sq_abs χ₁, ← sq_abs χ₂]
    exact sq_lt_sq' (by linarith [abs_nonneg χ₁]) hlt
  have hsq_le : χ₂ ^ 2 ≤ 1 := by
    rw [← sq_abs χ₂]
    nlinarith [abs_nonneg χ₂]
  have hrt : Real.sqrt (1 - χ₂ ^ 2) < Real.sqrt (1 - χ₁ ^ 2) :=
    Real.sqrt_lt_sqrt (by linarith) (by linarith)
  nlinarith

theorem kerrAreaPhysical_strictMono_mass {G c M₁ M₂ χ : ℝ}
    (hG : G ≠ 0) (hc : c ≠ 0) (hM1 : 0 ≤ M₁) (hMlt : M₁ < M₂) :
    kerrAreaPhysical G c M₁ χ < kerrAreaPhysical G c M₂ χ := by
  unfold kerrAreaPhysical
  have hpi : 0 < Real.pi := Real.pi_pos
  have hfac : 0 < 1 + Real.sqrt (1 - χ ^ 2) := by linarith [Real.sqrt_nonneg (1 - χ ^ 2)]
  have hgc : 0 < (G / c ^ 2) ^ 2 := sq_pos_of_ne_zero (div_ne_zero hG (pow_ne_zero 2 hc))
  have hm : M₁ ^ 2 < M₂ ^ 2 := by nlinarith
  have h1 : (G * M₁ / c ^ 2) ^ 2 = (G / c ^ 2) ^ 2 * M₁ ^ 2 := by ring
  have h2 : (G * M₂ / c ^ 2) ^ 2 = (G / c ^ 2) ^ 2 * M₂ ^ 2 := by ring
  have hpos : 0 < 8 * Real.pi * (G / c ^ 2) ^ 2 * (1 + Real.sqrt (1 - χ ^ 2)) := by positivity
  rw [h1, h2]
  nlinarith

theorem schwarzschild_proxy_passes_while_spinning_kerr_fails {G c : ℝ}
    (hG : G ≠ 0) (hc : c ≠ 0) :
    (1 : ℝ) ^ 2 + (1 : ℝ) ^ 2 < (15 / 10 : ℝ) ^ 2 ∧
    kerrAreaDelta G c 1 0 1 0 (15 / 10) 1 < 0 := by
  refine ⟨by norm_num, ?_⟩
  unfold kerrAreaDelta
  rw [kerrAreaPhysical_zero_spin, kerrAreaPhysical_extremal_spin]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hgc : 0 < (G / c ^ 2) ^ 2 := sq_pos_of_ne_zero (div_ne_zero hG (pow_ne_zero 2 hc))
  have h1 : (G * (15 / 10) / c ^ 2) ^ 2 = (225 / 100) * (G / c ^ 2) ^ 2 := by ring
  have h2 : (G * 1 / c ^ 2) ^ 2 = (G / c ^ 2) ^ 2 := by ring
  rw [h1, h2]
  nlinarith

theorem gw250114_like_spinning_merger_positive_delta_area :
    0 < kerrAreaDelta 1 1 (336 / 10) (5 / 100) (322 / 10) (5 / 100) (627 / 10) (68 / 100) ∧
    (15 / 10 : ℝ) * (kerrAreaPhysical 1 1 (336 / 10) (5 / 100) +
        kerrAreaPhysical 1 1 (322 / 10) (5 / 100)) <
      kerrAreaPhysical 1 1 (627 / 10) (68 / 100) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 := (kerrAreaPhysical_bounds 1 1 (336 / 10) (5 / 100)).2
  have h2 := (kerrAreaPhysical_bounds 1 1 (322 / 10) (5 / 100)).2
  have hrt : (733 / 1000 : ℝ) < Real.sqrt (1 - (68 / 100 : ℝ) ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hf : 8 * Real.pi * (627 / 10 : ℝ) ^ 2 * (1733 / 1000) <
      kerrAreaPhysical 1 1 (627 / 10) (68 / 100) := by
    unfold kerrAreaPhysical
    have hbase : 0 < 8 * Real.pi * (1 * (627 / 10 : ℝ) / 1 ^ 2) ^ 2 := by positivity
    have hsimp : (1 * (627 / 10 : ℝ) / 1 ^ 2) ^ 2 = (627 / 10 : ℝ) ^ 2 := by norm_num
    nlinarith
  have hinit_pos : 0 < kerrAreaPhysical 1 1 (336 / 10) (5 / 100) +
      kerrAreaPhysical 1 1 (322 / 10) (5 / 100) :=
    add_pos (kerrAreaPhysical_pos one_ne_zero one_ne_zero (by norm_num))
      (kerrAreaPhysical_pos one_ne_zero one_ne_zero (by norm_num))
  have hhi1 : kerrAreaPhysical 1 1 (336 / 10) (5 / 100) ≤ 16 * Real.pi * (336 / 10 : ℝ) ^ 2 := by
    simpa using h1
  have hhi2 : kerrAreaPhysical 1 1 (322 / 10) (5 / 100) ≤ 16 * Real.pi * (322 / 10 : ℝ) ^ 2 := by
    simpa using h2
  have hratio : (15 / 10 : ℝ) * (kerrAreaPhysical 1 1 (336 / 10) (5 / 100) +
      kerrAreaPhysical 1 1 (322 / 10) (5 / 100)) <
      kerrAreaPhysical 1 1 (627 / 10) (68 / 100) := by
    nlinarith
  refine ⟨?_, hratio⟩
  unfold kerrAreaDelta
  linarith

structure TimeWindow where
  tStart : ℝ
  tEnd : ℝ
  valid : tStart < tEnd

def TimeWindow.interval (w : TimeWindow) : Set ℝ :=
  Set.Icc w.tStart w.tEnd

structure DisjointInspiralRingdownGate where
  inspiral : TimeWindow
  ringdown : TimeWindow
  postTransientGap : ℝ
  gapNonneg : 0 ≤ postTransientGap
  strictSeparation : inspiral.tEnd + postTransientGap < ringdown.tStart

theorem disjoint_gate_zero_shared_samples (g : DisjointInspiralRingdownGate) :
    Disjoint g.inspiral.interval g.ringdown.interval ∧
    ∀ t₁ ∈ g.inspiral.interval, ∀ t₂ ∈ g.ringdown.interval,
      g.postTransientGap < t₂ - t₁ := by
  constructor
  · rw [Set.disjoint_left]
    intro t ht1 ht2
    simp only [TimeWindow.interval, Set.mem_Icc] at ht1 ht2
    linarith [g.gapNonneg, g.strictSeparation]
  · intro t₁ ht1 t₂ ht2
    simp only [TimeWindow.interval, Set.mem_Icc] at ht1 ht2
    linarith [g.strictSeparation]

theorem full_imr_shared_window_refutes_disjoint_gate (w₁ w₂ : TimeWindow)
    (hoverlap : ∃ t, t ∈ w₁.interval ∧ t ∈ w₂.interval) :
    ¬ ∃ g : DisjointInspiralRingdownGate, g.inspiral = w₁ ∧ g.ringdown = w₂ := by
  rintro ⟨g, rfl, rfl⟩
  obtain ⟨t, ht1, ht2⟩ := hoverlap
  exact Set.disjoint_left.mp (disjoint_gate_zero_shared_samples g).1 ht1 ht2

theorem full_imr_identical_window_refutes_disjoint_gate (w : TimeWindow) :
    ¬ ∃ g : DisjointInspiralRingdownGate, g.inspiral = w ∧ g.ringdown = w :=
  full_imr_shared_window_refutes_disjoint_gate w w
    ⟨w.tStart, ⟨le_rfl, w.valid.le⟩, ⟨le_rfl, w.valid.le⟩⟩

noncomputable def gw250114NominalDisjointGate : DisjointInspiralRingdownGate where
  inspiral := { tStart := -2, tEnd := -1 / 1000, valid := by norm_num }
  ringdown := { tStart := 6 / 1000, tEnd := 1 / 10, valid := by norm_num }
  postTransientGap := 6 / 1000
  gapNonneg := by norm_num
  strictSeparation := by norm_num

noncomputable def malmquistWeight {ι : Type*} (w pDet : ι → ℝ) (i : ι) : ℝ :=
  w i / pDet i

noncomputable def malmquistPosterior {ι : Type*} [Fintype ι] (w pDet : ι → ℝ) (i : ι) : ℝ :=
  malmquistWeight w pDet i / ∑ j : ι, malmquistWeight w pDet j

theorem malmquist_denom_pos {ι : Type*} [Fintype ι] (w pDet : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : 0 < ∑ i : ι, w i)
    (hp0 : ∀ i, 0 < pDet i) (hp1 : ∀ i, pDet i ≤ 1) :
    ∑ i : ι, w i ≤ ∑ i : ι, malmquistWeight w pDet i ∧
    0 < ∑ i : ι, malmquistWeight w pDet i := by
  have hle : ∑ i : ι, w i ≤ ∑ i : ι, malmquistWeight w pDet i := by
    refine Finset.sum_le_sum fun i _ => ?_
    unfold malmquistWeight
    rw [le_div_iff₀ (hp0 i)]
    nlinarith [hw i, hp1 i]
  exact ⟨hle, lt_of_lt_of_le hsum hle⟩

theorem malmquistPosterior_nonneg_and_sum_one {ι : Type*} [Fintype ι] (w pDet : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : 0 < ∑ i : ι, w i)
    (hp0 : ∀ i, 0 < pDet i) (hp1 : ∀ i, pDet i ≤ 1) :
    (∀ i, 0 ≤ malmquistPosterior w pDet i) ∧
    ∑ i : ι, malmquistPosterior w pDet i = 1 := by
  have hZ : 0 < ∑ j : ι, malmquistWeight w pDet j :=
    (malmquist_denom_pos w pDet hw hsum hp0 hp1).2
  constructor
  · intro i
    unfold malmquistPosterior malmquistWeight
    exact div_nonneg (div_nonneg (hw i) (hp0 i).le) hZ.le
  · unfold malmquistPosterior
    rw [← Finset.sum_div, div_self hZ.ne']

theorem malmquist_constant_pDet_invariant {ι : Type*} [Fintype ι] (w : ι → ℝ) (c : ℝ)
    (hc : c ≠ 0) (i : ι) :
    malmquistPosterior w (fun _ => c) i = w i / ∑ j : ι, w j := by
  unfold malmquistPosterior malmquistWeight
  rw [← Finset.sum_div, div_div_div_cancel_right₀ hc]

theorem malmquist_nonuniform_pDet_shifts_odds {ι : Type*} [Fintype ι] (w pDet : ι → ℝ)
    (hw : ∀ k, 0 ≤ w k) (hp0 : ∀ k, 0 < pDet k) {i j : ι}
    (hwi : 0 < w i) (hwj : 0 < w j) (hpij : pDet i < pDet j) :
    w i / w j < malmquistPosterior w pDet i / malmquistPosterior w pDet j := by
  have hZpos : 0 < ∑ k : ι, malmquistWeight w pDet k := by
    have hterm : 0 < malmquistWeight w pDet i := div_pos hwi (hp0 i)
    have hle : malmquistWeight w pDet i ≤ ∑ k : ι, malmquistWeight w pDet k :=
      Finset.single_le_sum (fun k _ => div_nonneg (hw k) (hp0 k).le) (Finset.mem_univ i)
    linarith
  have hratio : malmquistPosterior w pDet i / malmquistPosterior w pDet j =
      (w i / w j) * (pDet j / pDet i) := by
    unfold malmquistPosterior malmquistWeight
    unfold malmquistWeight at hZpos
    field_simp [hZpos.ne', (hp0 i).ne', (hp0 j).ne', hwj.ne']
  rw [hratio]
  have hgt1 : 1 < pDet j / pDet i := (one_lt_div (hp0 i)).mpr hpij
  have hpos : 0 < w i / w j := div_pos hwi hwj
  nlinarith

theorem zero_pDet_blind_region_mutant :
    let w : Fin 2 → ℝ := fun _ => 1
    let pDet : Fin 2 → ℝ := fun i => if i = 0 then 0 else 1
    malmquistWeight w pDet 0 = 0 ∧
    (∑ i : Fin 2, malmquistWeight w pDet i) < ∑ i : Fin 2, w i := by
  dsimp only
  refine ⟨by simp [malmquistWeight], ?_⟩
  simp [malmquistWeight, Fin.sum_univ_two]

noncomputable def solarGeomKm : ℝ := 1476625 / 1000000

theorem c2_gw250114_premerger_benchmark_area_bounds :
    kerrAreaPhysical solarGeomKm 1 (336 / 10) (5 / 100) +
        kerrAreaPhysical solarGeomKm 1 (322 / 10) (5 / 100) <
      237400 ∧
    237100 < kerrAreaPhysical solarGeomKm 1 (336 / 10) (5 / 100) +
        kerrAreaPhysical solarGeomKm 1 (322 / 10) (5 / 100) := by
  have hpi_lo := Real.pi_gt_d4
  have hpi_hi := Real.pi_lt_d4
  have h1_hi := (kerrAreaPhysical_bounds solarGeomKm 1 (336 / 10) (5 / 100)).2
  have h2_hi := (kerrAreaPhysical_bounds solarGeomKm 1 (322 / 10) (5 / 100)).2
  have hrt : (9987 / 10000 : ℝ) < Real.sqrt (1 - (5 / 100 : ℝ) ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h1_lo : 8 * Real.pi * (solarGeomKm * (336 / 10) / 1 ^ 2) ^ 2 * (19987 / 10000) <
      kerrAreaPhysical solarGeomKm 1 (336 / 10) (5 / 100) := by
    unfold kerrAreaPhysical solarGeomKm
    have hbase : 0 < 8 * Real.pi * ((1476625 / 1000000 : ℝ) * (336 / 10) / 1 ^ 2) ^ 2 := by
      have hpi : 0 < Real.pi := Real.pi_pos
      positivity
    nlinarith
  have h2_lo : 8 * Real.pi * (solarGeomKm * (322 / 10) / 1 ^ 2) ^ 2 * (19987 / 10000) <
      kerrAreaPhysical solarGeomKm 1 (322 / 10) (5 / 100) := by
    unfold kerrAreaPhysical solarGeomKm
    have hbase : 0 < 8 * Real.pi * ((1476625 / 1000000 : ℝ) * (322 / 10) / 1 ^ 2) ^ 2 := by
      have hpi : 0 < Real.pi := Real.pi_pos
      positivity
    nlinarith
  simp only [solarGeomKm] at h1_hi h2_hi h1_lo h2_lo ⊢
  constructor <;> nlinarith

theorem c2_gw250114_stabilized_t0_sweeps_positive_area_increase :
    375000 < kerrAreaPhysical solarGeomKm 1 (63707 / 1000) (3621 / 5000) ∧
    360000 < kerrAreaPhysical solarGeomKm 1 (61487 / 1000) (6699 / 10000) ∧
    345000 < kerrAreaPhysical solarGeomKm 1 (59296 / 1000) (3039 / 5000) ∧
    408000 < kerrAreaPhysical solarGeomKm 1 (67489 / 1000) (963 / 1250) ∧
    345000 < kerrAreaPhysical solarGeomKm 1 (59260 / 1000) (3043 / 5000) ∧
    107000 < kerrAreaDelta solarGeomKm 1 (336 / 10) (5 / 100) (322 / 10) (5 / 100)
      (59260 / 1000) (3043 / 5000) ∧
    137000 < kerrAreaDelta solarGeomKm 1 (336 / 10) (5 / 100) (322 / 10) (5 / 100)
      (63707 / 1000) (3621 / 5000) := by
  have hpi_lo := Real.pi_gt_d4
  have hinit := c2_gw250114_premerger_benchmark_area_bounds.1
  have h6M : 375000 < kerrAreaPhysical solarGeomKm 1 (63707 / 1000) (3621 / 5000) := by
    have hrt : (6895 / 10000 : ℝ) < Real.sqrt (1 - (3621 / 5000 : ℝ) ^ 2) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    unfold kerrAreaPhysical solarGeomKm
    have hbase : 0 < 8 * Real.pi * ((1476625 / 1000000 : ℝ) * (63707 / 1000) / 1 ^ 2) ^ 2 := by
      have hpi : 0 < Real.pi := Real.pi_pos; positivity
    nlinarith
  have h9M : 360000 < kerrAreaPhysical solarGeomKm 1 (61487 / 1000) (6699 / 10000) := by
    have hrt : (7424 / 10000 : ℝ) < Real.sqrt (1 - (6699 / 10000 : ℝ) ^ 2) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    unfold kerrAreaPhysical solarGeomKm
    have hbase : 0 < 8 * Real.pi * ((1476625 / 1000000 : ℝ) * (61487 / 1000) / 1 ^ 2) ^ 2 := by
      have hpi : 0 < Real.pi := Real.pi_pos; positivity
    nlinarith
  have h12M2 : 345000 < kerrAreaPhysical solarGeomKm 1 (59296 / 1000) (3039 / 5000) := by
    have hrt : (7940 / 10000 : ℝ) < Real.sqrt (1 - (3039 / 5000 : ℝ) ^ 2) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    unfold kerrAreaPhysical solarGeomKm
    have hbase : 0 < 8 * Real.pi * ((1476625 / 1000000 : ℝ) * (59296 / 1000) / 1 ^ 2) ^ 2 := by
      have hpi : 0 < Real.pi := Real.pi_pos; positivity
    nlinarith
  have h12M1 : 408000 < kerrAreaPhysical solarGeomKm 1 (67489 / 1000) (963 / 1250) := by
    have hrt : (6375 / 10000 : ℝ) < Real.sqrt (1 - (963 / 1250 : ℝ) ^ 2) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    unfold kerrAreaPhysical solarGeomKm
    have hbase : 0 < 8 * Real.pi * ((1476625 / 1000000 : ℝ) * (67489 / 1000) / 1 ^ 2) ^ 2 := by
      have hpi : 0 < Real.pi := Real.pi_pos; positivity
    nlinarith
  have h15M1 : 345000 < kerrAreaPhysical solarGeomKm 1 (59260 / 1000) (3043 / 5000) := by
    have hrt : (7934 / 10000 : ℝ) < Real.sqrt (1 - (3043 / 5000 : ℝ) ^ 2) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    unfold kerrAreaPhysical solarGeomKm
    have hbase : 0 < 8 * Real.pi * ((1476625 / 1000000 : ℝ) * (59260 / 1000) / 1 ^ 2) ^ 2 := by
      have hpi : 0 < Real.pi := Real.pi_pos; positivity
    nlinarith
  refine ⟨h6M, h9M, h12M2, h12M1, h15M1, ?_, ?_⟩ <;> (unfold kerrAreaDelta; linarith)

theorem c2_gw250114_schwarzschild_proxy_overestimates_by_18pct_at_6M :
    (118 / 100 : ℝ) * kerrAreaPhysical solarGeomKm 1 (63707 / 1000) (3621 / 5000) <
      kerrAreaPhysical solarGeomKm 1 (63707 / 1000) 0 ∧
    kerrAreaDelta solarGeomKm 1 1 0 1 0 (15 / 10) 1 < -95 := by
  have hpi_lo := Real.pi_gt_d4
  constructor
  · have hrt : Real.sqrt (1 - (3621 / 5000 : ℝ) ^ 2) < 6896 / 10000 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    unfold kerrAreaPhysical solarGeomKm
    have hbase : 0 < 8 * Real.pi * ((1476625 / 1000000 : ℝ) * (63707 / 1000) / 1 ^ 2) ^ 2 := by
      have hpi : 0 < Real.pi := Real.pi_pos; positivity
    have hzero : Real.sqrt (1 - (0 : ℝ) ^ 2) = 1 := by norm_num
    rw [hzero]
    nlinarith
  · unfold kerrAreaDelta
    rw [kerrAreaPhysical_zero_spin, kerrAreaPhysical_extremal_spin]
    unfold solarGeomKm
    nlinarith

noncomputable def gw250114LiveDisjointGateT0_0M : DisjointInspiralRingdownGate where
  inspiral := {
    tStart := 1420878139220459 / 1000000
    tEnd := 1420878141220459 / 1000000
    valid := by norm_num
  }
  ringdown := {
    tStart := 1420878141235932 / 1000000
    tEnd := 1420878141835932 / 1000000
    valid := by norm_num
  }
  postTransientGap := 15 / 1000
  gapNonneg := by norm_num
  strictSeparation := by norm_num

noncomputable def gw250114LiveDisjointGateT0_15M : DisjointInspiralRingdownGate where
  inspiral := {
    tStart := 1420878139220459 / 1000000
    tEnd := 1420878141220459 / 1000000
    valid := by norm_num
  }
  ringdown := {
    tStart := 1420878141240986 / 1000000
    tEnd := 1420878141840986 / 1000000
    valid := by norm_num
  }
  postTransientGap := 20 / 1000
  gapNonneg := by norm_num
  strictSeparation := by norm_num

theorem c2_o4a_malmquist_gw250114_reweighting :
    let w : Fin 2 → ℝ := fun _ => 1
    let pDet : Fin 2 → ℝ := fun i => if i = 0 then 652104 / 1000000 else 9 / 10
    (153 / 100 : ℝ) < malmquistWeight w pDet 0 ∧
    (∀ i, 0 ≤ malmquistPosterior w pDet i) ∧
    (∑ i : Fin 2, malmquistPosterior w pDet i) = 1 ∧
    w 0 / w 1 < malmquistPosterior w pDet 0 / malmquistPosterior w pDet 1 := by
  dsimp only
  have hw : ∀ i : Fin 2, (0 : ℝ) ≤ (fun _ : Fin 2 => (1 : ℝ)) i := fun _ => by norm_num
  have hsum : (0 : ℝ) < ∑ i : Fin 2, (fun _ : Fin 2 => (1 : ℝ)) i := by simp
  have hp0 : ∀ i : Fin 2, (0 : ℝ) < (if i = 0 then 652104 / 1000000 else 9 / 10) := by
    intro i; fin_cases i <;> norm_num
  have hp1 : ∀ i : Fin 2, (if i = 0 then (652104 / 1000000 : ℝ) else 9 / 10) ≤ 1 := by
    intro i; fin_cases i <;> norm_num
  have hpost := malmquistPosterior_nonneg_and_sum_one _ _ hw hsum hp0 hp1
  have hodds := malmquist_nonuniform_pDet_shifts_odds _ _ hw hp0
    (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨by norm_num [malmquistWeight], hpost.1, hpost.2, hodds⟩

theorem c2_gw250114_campaign_bridge_verdict :
    107000 < kerrAreaDelta solarGeomKm 1 (336 / 10) (5 / 100) (322 / 10) (5 / 100)
      (59260 / 1000) (3043 / 5000) ∧
    137000 < kerrAreaDelta solarGeomKm 1 (336 / 10) (5 / 100) (322 / 10) (5 / 100)
      (63707 / 1000) (3621 / 5000) ∧
    (118 / 100 : ℝ) * kerrAreaPhysical solarGeomKm 1 (63707 / 1000) (3621 / 5000) <
      kerrAreaPhysical solarGeomKm 1 (63707 / 1000) 0 ∧
    kerrAreaDelta solarGeomKm 1 1 0 1 0 (15 / 10) 1 < -95 ∧
    Disjoint gw250114LiveDisjointGateT0_0M.inspiral.interval
      gw250114LiveDisjointGateT0_0M.ringdown.interval ∧
    Disjoint gw250114LiveDisjointGateT0_15M.inspiral.interval
      gw250114LiveDisjointGateT0_15M.ringdown.interval ∧
    (let w : Fin 2 → ℝ := fun _ => 1
     let pDet : Fin 2 → ℝ := fun i => if i = 0 then 652104 / 1000000 else 9 / 10
     (153 / 100 : ℝ) < malmquistWeight w pDet 0 ∧
     (∀ i, 0 ≤ malmquistPosterior w pDet i) ∧
     (∑ i : Fin 2, malmquistPosterior w pDet i) = 1 ∧
     w 0 / w 1 < malmquistPosterior w pDet 0 / malmquistPosterior w pDet 1) :=
  ⟨c2_gw250114_stabilized_t0_sweeps_positive_area_increase.2.2.2.2.2.1,
   c2_gw250114_stabilized_t0_sweeps_positive_area_increase.2.2.2.2.2.2,
   c2_gw250114_schwarzschild_proxy_overestimates_by_18pct_at_6M.1,
   c2_gw250114_schwarzschild_proxy_overestimates_by_18pct_at_6M.2,
   (disjoint_gate_zero_shared_samples gw250114LiveDisjointGateT0_0M).1,
   (disjoint_gate_zero_shared_samples gw250114LiveDisjointGateT0_15M).1,
   c2_o4a_malmquist_gw250114_reweighting⟩

theorem kerr_area_spin_bridge_verdict :
    (∀ M χ : ℝ, kerrAreaPhysical 1 1 M χ = kerrHorizonArea M χ) ∧
    (∀ G c M χ₁ χ₂ : ℝ, G ≠ 0 → c ≠ 0 → M ≠ 0 → |χ₁| < |χ₂| → |χ₂| ≤ 1 →
      kerrAreaPhysical G c M χ₂ < kerrAreaPhysical G c M χ₁) ∧
    ((1 : ℝ) ^ 2 + (1 : ℝ) ^ 2 < (15 / 10 : ℝ) ^ 2 ∧ kerrAreaDelta 1 1 1 0 1 0 (15 / 10) 1 < 0) ∧
    0 < kerrAreaDelta 1 1 (336 / 10) (5 / 100) (322 / 10) (5 / 100) (627 / 10) (68 / 100) ∧
    Disjoint gw250114NominalDisjointGate.inspiral.interval
      gw250114NominalDisjointGate.ringdown.interval ∧
    (∀ w : TimeWindow, ¬ ∃ g : DisjointInspiralRingdownGate, g.inspiral = w ∧ g.ringdown = w) :=
  ⟨kerrAreaPhysical_unit_eq_kerrHorizonArea,
   fun _ _ _ _ _ hG hc hM hlt hle => kerrAreaPhysical_strictAnti_spin hG hc hM hlt hle,
   schwarzschild_proxy_passes_while_spinning_kerr_fails one_ne_zero one_ne_zero,
   gw250114_like_spinning_merger_positive_delta_area.1,
   (disjoint_gate_zero_shared_samples gw250114NominalDisjointGate).1,
   full_imr_identical_window_refutes_disjoint_gate⟩

assert_pure_kernel kerrAreaPhysical_unit_eq_kerrHorizonArea
assert_pure_kernel kerrAreaPhysical_zero_spin
assert_pure_kernel kerrAreaPhysical_extremal_spin
assert_pure_kernel kerrAreaPhysical_nonneg
assert_pure_kernel kerrAreaPhysical_pos
assert_pure_kernel kerrAreaPhysical_bounds
assert_pure_kernel kerrAreaPhysical_strictAnti_spin
assert_pure_kernel kerrAreaPhysical_strictMono_mass
assert_pure_kernel schwarzschild_proxy_passes_while_spinning_kerr_fails
assert_pure_kernel gw250114_like_spinning_merger_positive_delta_area
assert_pure_kernel disjoint_gate_zero_shared_samples
assert_pure_kernel full_imr_shared_window_refutes_disjoint_gate
assert_pure_kernel full_imr_identical_window_refutes_disjoint_gate
assert_pure_kernel malmquist_denom_pos
assert_pure_kernel malmquistPosterior_nonneg_and_sum_one
assert_pure_kernel malmquist_constant_pDet_invariant
assert_pure_kernel malmquist_nonuniform_pDet_shifts_odds
assert_pure_kernel zero_pDet_blind_region_mutant
assert_pure_kernel c2_gw250114_premerger_benchmark_area_bounds
assert_pure_kernel c2_gw250114_stabilized_t0_sweeps_positive_area_increase
assert_pure_kernel c2_gw250114_schwarzschild_proxy_overestimates_by_18pct_at_6M
assert_pure_kernel c2_o4a_malmquist_gw250114_reweighting
assert_pure_kernel c2_gw250114_campaign_bridge_verdict
assert_pure_kernel kerr_area_spin_bridge_verdict

end KerrAreaSpinBridge
end Holography
end PhysProof
