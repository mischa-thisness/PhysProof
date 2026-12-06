import PhysProof.Physics.QFT.Constructive.WilsonTemporalVacuum
import PhysProof.Algebra.LieGroup.SpecialUnitaryBlock
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! The temporal slice on every side `L ≠ 0` and for every `SU(N)`, `N ≥ 2` — Formalizes `embedTwo`, `trace_embedTwo`, `realOne_eigen_iff_fails_at_zero_coupling_side_one`. -/

noncomputable section

namespace PhysProof.WilsonTemporalSideOne

open MeasureTheory WilsonConfiguration WilsonGibbs LatticeRectangle WilsonPlaquetteGraph
open WilsonTorusSymmetry WilsonTorusGauge WilsonTemporalTransfer WilsonTemporalGroundState
open WilsonTemporalGaugeCovariance WilsonTemporalConstantState WilsonTemporalVacuum
open PhysProof.Analysis PhysProof.Analysis.RealComplexL2
open scoped InnerProductSpace

section Commutator

def embedTwo : (k : ℕ) → GaugeGroup 2 →* GaugeGroup (k + 2)
  | 0 => MonoidHom.id _
  | k + 1 => (SpecialUnitaryBlock.embed (k + 2)).comp (embedTwo k)

theorem trace_embedTwo (k : ℕ) (a : GaugeGroup 2) :
    ((embedTwo k a : GaugeGroup (k + 2)) : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ).trace =
      k + ((a : GaugeGroup 2) : Matrix (Fin 2) (Fin 2) ℂ).trace := by
  induction k with
  | zero => simp [embedTwo]
  | succ k ih =>
    change (SpecialUnitaryBlock.block ((embedTwo k a : GaugeGroup (k + 2)) :
      Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ)).trace = _
    rw [Matrix.trace, Fin.sum_univ_succ]
    simp only [Matrix.diag_apply, SpecialUnitaryBlock.block_zero_zero,
      SpecialUnitaryBlock.block_succ_succ]
    have h : ∑ i, ((embedTwo k a : GaugeGroup (k + 2)) :
        Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ) i i =
        ((embedTwo k a : GaugeGroup (k + 2)) : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ).trace :=
      rfl
    rw [h, ih]
    push_cast
    ring

theorem commutator_dElt_jElt :
    ((dElt * jElt * dElt⁻¹ * jElt⁻¹ : GaugeGroup 2) : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
  have hd : ((dElt⁻¹ : GaugeGroup 2) : Matrix (Fin 2) (Fin 2) ℂ) = star dMat := rfl
  have hj : ((jElt⁻¹ : GaugeGroup 2) : Matrix (Fin 2) (Fin 2) ℂ) = star jMat := rfl
  simp only [Submonoid.coe_mul, hd, hj]
  have hds : star dMat = !![-Complex.I, 0; 0, Complex.I] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [dMat, Matrix.star_apply]
  have hjs : star jMat = !![0, -1; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [jMat, Matrix.star_apply]
  change dMat * jMat * star dMat * star jMat = -1
  rw [hds, hjs]
  simp only [dMat, jMat, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem exists_normalizedTrace_commutator {N : ℕ} (hN : 2 ≤ N) :
    ∃ a b : GaugeGroup N, normalizedTrace (a * b * a⁻¹ * b⁻¹) = ((N : ℝ) - 4) / N := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 2 := ⟨N - 2, by omega⟩
  refine ⟨embedTwo k dElt, embedTwo k jElt, ?_⟩
  rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul]
  unfold normalizedTrace
  rw [trace_embedTwo, commutator_dElt_jElt]
  simp [Matrix.trace_neg, Matrix.trace_one]
  ring

end Commutator

section Action

variable {N ds L : ℕ} [NeZero L]

theorem plaqHolonomy_side_one (U : Slice N ds 1) (p : TorusPlaq ds 1) :
    plaqHolonomy U (plaqTuple p) =
      U (p.1, p.2.1.1) * U (p.1, p.2.1.2) * (U (p.1, p.2.1.1))⁻¹ * (U (p.1, p.2.1.2))⁻¹ := by
  have hs : ∀ (x : Site ds 1) (μ : Fin ds), shift x μ = p.1 := fun _ _ => Subsingleton.elim _ _
  simp [plaqHolonomy, plaqTuple, edgeFactor, hs]

theorem exists_spatialAction_pos_of_ne_zero (hN : 2 ≤ N) (hds : 2 ≤ ds) :
    ∃ U₀ : Slice N ds L, 0 < spatialAction U₀ := by
  obtain ⟨a, b, hab⟩ := exists_normalizedTrace_commutator hN
  let U₀ : Slice N ds L := fun e => if e.2.val = 0 then a else b
  refine ⟨U₀, ?_⟩
  have hhol : plaqHolonomy U₀ (plaqTuple (WilsonFiniteTorusSign.originPlaquette (L := L) hds)) =
      a * b * a⁻¹ * b⁻¹ := by
    simp [U₀, plaqHolonomy, plaqTuple, edgeFactor, WilsonFiniteTorusSign.originPlaquette]
  unfold spatialAction
  refine WilsonTransferL2Strict.wilsonGibbsAction_pos_of_mem _ U₀
    (plaqTuple (WilsonFiniteTorusSign.originPlaquette (L := L) hds))
    (WilsonTransferL2Strict.plaqTuple_mem_torusPlaquettes _) ?_
  unfold plaqAction plaqObservable
  rw [hhol]
  change 0 < 1 - normalizedTrace (a * b * a⁻¹ * b⁻¹)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [hab, sub_pos, div_lt_one hNpos]
  linarith

theorem exists_spatialAction_pos_side_one (hN : 2 ≤ N) (hds : 2 ≤ ds) :
    ∃ U₀ : Slice N ds 1, 0 < spatialAction U₀ :=
  exists_spatialAction_pos_of_ne_zero hN hds

theorem spatialAction_side_one_eq_zero_of_commute (hN : N ≠ 0) (U : Slice N ds 1)
    (hU : ∀ e e' : Edge ds 1, Commute (U e) (U e')) : spatialAction U = 0 := by
  unfold spatialAction
  rw [wilsonGibbsAction_eq_sum_plaqAction]
  refine Finset.sum_eq_zero fun t ht => ?_
  obtain ⟨p, rfl⟩ := (mem_torusPlaquettes t).mp ht
  unfold plaqAction plaqObservable
  rw [plaqHolonomy_side_one, (hU _ _).eq, mul_inv_cancel_right, mul_inv_cancel]
  change 1 - normalizedTrace (1 : GaugeGroup N) = 0
  rw [normalizedTrace_one_of_ne_zero hN, sub_self]

end Action

section Decision

variable {N ds L : ℕ} [NeZero L]

theorem groundState_ne_realOne_of_ne_zero (hN : 2 ≤ N) (hds : 2 ≤ ds) {β : ℝ} (hβ : β ≠ 0) :
    (∀ r : ℝ, realTemporalTransfer N ds L β (realOne N ds L) ≠ r • realOne N ds L) ∧
      ∀ v₀ : RealSliceState N ds L,
        realTemporalTransfer N ds L β v₀ = ‖realTemporalTransfer N ds L β‖ • v₀ →
          v₀ ≠ realOne N ds L := by
  have hne := realTemporalTransfer_realOne_ne_smul N ds L (by omega) hβ
    (exists_spatialAction_pos_of_ne_zero hN hds)
  exact ⟨hne, fun v₀ hv h => hne _ (h ▸ hv)⟩

theorem realOne_eigen_iff_of_ne_zero (hN : 2 ≤ N) {β : ℝ} (hβ : β ≠ 0) :
    (∃ r : ℝ, realTemporalTransfer N ds L β (realOne N ds L) = r • realOne N ds L) ↔
      ds < 2 := by
  constructor
  · rintro ⟨r, hr⟩
    by_contra hds
    exact (groundState_ne_realOne_of_ne_zero hN (not_lt.mp hds) hβ).1 r hr
  · intro hds
    exact ⟨_, realTemporalTransfer_realOne_of_lt_two N ds L hds β⟩

theorem groundState_eq_realOne_iff_of_ne_zero (hN : 2 ≤ N) {β : ℝ} (hβ : β ≠ 0)
    {v₀ : RealSliceState N ds L} (h1 : ‖v₀‖ = 1)
    (hv : realTemporalTransfer N ds L β v₀ = ‖realTemporalTransfer N ds L β‖ • v₀)
    (hpos : ∀ᵐ U ∂configMeasure N (Edge ds L), 0 < v₀ U) :
    v₀ = realOne N ds L ↔ ds < 2 := by
  constructor
  · intro h
    by_contra hds
    exact (groundState_ne_realOne_of_ne_zero hN (not_lt.mp hds) hβ).2 v₀ hv h
  · intro hds
    exact groundState_eq_realOne_of_lt_two N ds L hds β h1 hv hpos

theorem temporalTransfer_unitState_eigen_iff_of_ne_zero (hN : 2 ≤ N) {β : ℝ} (hβ : 0 < β) :
    (∃ c : ℂ, temporalTransfer N ds L hβ.le (unitState N ds L) = c • unitState N ds L) ↔
      ds < 2 := by
  constructor
  · rintro ⟨c, hc⟩
    by_contra hds
    exact temporalTransfer_unitState_ne_smul (by omega) hβ
      (exists_spatialAction_pos_of_ne_zero hN (not_lt.mp hds)) c hc
  · intro hds
    exact ⟨_, temporalTransfer_unitState_eq_smul_of_lt_two hds hβ.le⟩

theorem temporalTransfer_hasEigenvector_unitState_iff_of_ne_zero (hN : 2 ≤ N) {β : ℝ}
    (hβ : 0 < β) :
    (∃ μ : ℂ, Module.End.HasEigenvector (temporalTransfer N ds L hβ.le).toLinearMap μ
      (unitState N ds L)) ↔ ds < 2 := by
  rw [← temporalTransfer_unitState_eigen_iff_of_ne_zero (L := L) hN hβ]
  constructor
  · rintro ⟨μ, hμ⟩
    exact ⟨μ, Module.End.mem_eigenspace_iff.mp (Module.End.hasEigenvector_iff.mp hμ).1⟩
  · rintro ⟨μ, hμ⟩
    exact ⟨μ, Module.End.hasEigenvector_iff.mpr
      ⟨Module.End.mem_eigenspace_iff.mpr hμ, unitState_ne_zero⟩⟩

end Decision

section NonDegeneracy

variable {N ds L : ℕ} [NeZero L] [NeZero ds]

theorem realSliceState_not_line_of_two_le (hN : 2 ≤ N) :
    ¬ ∃ v : RealSliceState N ds L, ∀ w : RealSliceState N ds L, ∃ a : ℝ, w = a • v := by
  rintro ⟨v, hdecomp⟩
  have : (suHaar N).IsOpenPosMeasure := by unfold suHaar; infer_instance
  have hne : (1 : Slice N ds L) ≠ fun _ => WilsonTransferL2Strict.flipTwo hN := by
    intro h
    obtain ⟨e⟩ : Nonempty (Edge ds L) := inferInstance
    have h1 := normalizedTrace_flipTwo_lt_one hN
    rw [← congrFun h e, Pi.one_apply, normalizedTrace_one_of_ne_zero (by omega)] at h1
    exact lt_irrefl _ h1
  obtain ⟨u, u', hu, hu', h1u, hcu', huu'⟩ := t2_separation hne
  have hμu : configMeasure N (Edge ds L) u ≠ 0 :=
    (hu.measure_pos (configMeasure N (Edge ds L)) ⟨_, h1u⟩).ne'
  have hμu' : configMeasure N (Edge ds L) u' ≠ 0 :=
    (hu'.measure_pos (configMeasure N (Edge ds L)) ⟨_, hcu'⟩).ne'
  let fA : RealSliceState N ds L :=
    indicatorConstLp 2 hu.measurableSet (measure_ne_top _ u) (1 : ℝ)
  let fB : RealSliceState N ds L :=
    indicatorConstLp 2 hu'.measurableSet (measure_ne_top _ u') (1 : ℝ)
  have eA : (fA : Slice N ds L → ℝ) =ᵐ[configMeasure N (Edge ds L)]
      u.indicator fun _ => (1 : ℝ) := indicatorConstLp_coeFn
  have eB : (fB : Slice N ds L → ℝ) =ᵐ[configMeasure N (Edge ds L)]
      u'.indicator fun _ => (1 : ℝ) := indicatorConstLp_coeFn
  obtain ⟨a, ha⟩ := hdecomp fA
  obtain ⟨b, hb⟩ := hdecomp fB
  have hAB : b • fA = a • fB := by rw [ha, hb, smul_smul, smul_smul, mul_comm]
  have hae : ∀ᵐ U ∂configMeasure N (Edge ds L),
      b * u.indicator (fun _ => (1 : ℝ)) U = a * u'.indicator (fun _ => (1 : ℝ)) U := by
    filter_upwards [Lp.coeFn_smul b fA, Lp.coeFn_smul a fB, eA, eB] with U h1 h2 h3 h4
    have hU := congrArg (fun g : RealSliceState N ds L => (g : Slice N ds L → ℝ) U) hAB
    rw [h1, h2, Pi.smul_apply, Pi.smul_apply, h3, h4, smul_eq_mul, smul_eq_mul] at hU
    exact hU
  obtain ⟨W, hWu', hW⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hμu' (ae_restrict_of_ae hae)
  have hWu : W ∉ u := Set.disjoint_right.mp huu' hWu'
  rw [Set.indicator_of_mem hWu', Set.indicator_of_notMem hWu, mul_one, mul_zero] at hW
  have hfA : fA = 0 := by rw [ha, ← hW, zero_smul]
  have hz : ∀ᵐ U ∂configMeasure N (Edge ds L), u.indicator (fun _ => (1 : ℝ)) U = 0 := by
    filter_upwards [eA, Lp.coeFn_zero ℝ 2 (configMeasure N (Edge ds L))] with U h3 h0
    rw [← h3, hfA, h0]
    rfl
  obtain ⟨X, hXu, hX⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hμu (ae_restrict_of_ae hz)
  rw [Set.indicator_of_mem hXu] at hX
  exact one_ne_zero hX

theorem exists_ne_zero_inner_eq_zero_of_two_le (hN : 2 ≤ N) (v₀ : RealSliceState N ds L) :
    ∃ w : RealSliceState N ds L, w ≠ 0 ∧ ⟪v₀, w⟫_ℝ = 0 := by
  by_contra hcon
  push Not at hcon
  apply realSliceState_not_line_of_two_le (ds := ds) (L := L) hN
  refine ⟨v₀, fun w => ⟨⟪v₀, w⟫_ℝ / ‖v₀‖ ^ 2, ?_⟩⟩
  by_contra hne
  apply hcon _ (sub_ne_zero.mpr hne)
  rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
  rcases eq_or_ne v₀ 0 with rfl | hv
  · simp
  · have : ‖v₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
    field_simp
    ring

theorem temporalSlice_groundState_gap_nonvacuous_of_two_le (hN : 2 ≤ N) (β : ℝ) :
    ∃ v₀ : RealSliceState N ds L, ‖v₀‖ = 1 ∧
      realTemporalTransfer N ds L β v₀ = ‖realTemporalTransfer N ds L β‖ • v₀ ∧
      (∀ᵐ U ∂configMeasure N (Edge ds L), 0 < v₀ U) ∧
      ∃ w : RealSliceState N ds L, w ≠ 0 ∧ ⟪v₀, w⟫_ℝ = 0 ∧
        ‖realTemporalTransfer N ds L β w‖ < ‖realTemporalTransfer N ds L β‖ * ‖w‖ := by
  obtain ⟨v₀, h1, hv, hpos, -, δ, -, hδ, hw⟩ := temporalSlice_groundState N ds L β
  obtain ⟨w, hw0, horth⟩ := exists_ne_zero_inner_eq_zero_of_two_le hN v₀
  exact ⟨v₀, h1, hv, hpos, w, hw0, horth,
    (hw w horth).trans_lt (mul_lt_mul_of_pos_right hδ (norm_pos_iff.mpr hw0))⟩

theorem not_negative_gapBound_of_two_le (hN : 2 ≤ N) (β : ℝ) :
    ¬ ∃ v₀ : RealSliceState N ds L, ∃ δ : ℝ, δ < 0 ∧
      ∀ w : RealSliceState N ds L, ⟪v₀, w⟫_ℝ = 0 →
        ‖realTemporalTransfer N ds L β w‖ ≤ δ * ‖w‖ := by
  rintro ⟨v₀, δ, hδ, hw⟩
  obtain ⟨w, hw0, horth⟩ := exists_ne_zero_inner_eq_zero_of_two_le hN v₀
  have h := hw w horth
  have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  nlinarith [norm_nonneg (realTemporalTransfer N ds L β w)]

end NonDegeneracy

theorem realSliceState_line_of_subsingleton {N ds L : ℕ} [NeZero L]
    [Subsingleton (GaugeGroup N)] :
    ∃ v : RealSliceState N ds L, ∀ w : RealSliceState N ds L, ∃ a : ℝ, w = a • v := by
  refine ⟨realOne N ds L, fun w => ⟨w 1, ?_⟩⟩
  have hconst : ∀ U : Slice N ds L, w U = w 1 := fun U =>
    congrArg _ (Subsingleton.elim U 1)
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul (w 1) (realOne N ds L), realOne_ae_eq N ds L] with U h1 h2
  rw [hconst U, h1, Pi.smul_apply, h2, smul_eq_mul, mul_one]

section Gauge

variable {N ds L : ℕ} [NeZero L]

theorem gaugeInvariantSubspace_ne_top_of_two_le (hN : 2 ≤ N) (hds : 0 < ds) :
    gaugeInvariantSubspace N ds L ≠ ⊤ := by
  obtain ⟨a, b, hab⟩ := exists_normalizedTrace_commutator hN
  have hF : Continuous fun U : Slice N ds L => (normalizedTrace (a * U (originLink hds)) : ℂ) :=
    Complex.continuous_ofReal.comp
      (continuous_normalizedTrace.comp (continuous_const.mul (continuous_apply _)))
  intro htop
  have hmem := (toLp_mem_gaugeInvariantSubspace_iff hF).mp (htop ▸ Submodule.mem_top)
    (fun _ => b) (fun _ => a⁻¹)
  simp only [siteGauge] at hmem
  have hr := Complex.ofReal_injective hmem
  rw [mul_inv_cancel, normalizedTrace_one_of_ne_zero (by omega), ← mul_assoc, ← mul_assoc,
    hab] at hr
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [div_eq_one_iff_eq hNpos.ne'] at hr
  linarith

theorem vacuum_gaugeInvariance_nonvacuous_of_two_le (hN : 2 ≤ N) (hds : 0 < ds) (β : ℝ) :
    ∃ v₀ : RealSliceState N ds L, ‖v₀‖ = 1 ∧
      realTemporalTransfer N ds L β v₀ = ‖realTemporalTransfer N ds L β‖ • v₀ ∧
      (∀ᵐ U ∂configMeasure N (Edge ds L), 0 < v₀ U) ∧
      ofRealL2 (configMeasure N (Edge ds L)) v₀ ∈ gaugeInvariantSubspace N ds L ∧
      gaugeInvariantSubspace N ds L ≠ ⊤ := by
  obtain ⟨v₀, h1, hv, hpos, -, -, hmem⟩ := exists_gaugeInvariant_groundState N ds L β
  exact ⟨v₀, h1, hv, hpos, hmem, gaugeInvariantSubspace_ne_top_of_two_le hN hds⟩

end Gauge

section Controls

theorem realOne_eigen_iff_fails_at_zero_coupling_side_one :
    ¬ ((∃ r : ℝ, realTemporalTransfer 2 2 1 0 (realOne 2 2 1) = r • realOne 2 2 1) ↔
      2 < 2) := by
  intro h
  have hlt := h.mp ⟨1, by rw [one_smul]; exact (realTemporalTransfer_zero_groundState 2 2 1).2.1⟩
  omega

theorem realOne_eigen_iff_fails_at_N_one_side_one :
    ¬ ((∃ r : ℝ, realTemporalTransfer 1 2 1 1 (realOne 1 2 1) = r • realOne 1 2 1) ↔
      2 < 2) := by
  have := WilsonTransferL2Real.gaugeGroup_one_subsingleton
  intro h
  have hlt := h.mp (realOne_eigen_of_subsingleton 1 2 1 1)
  omega

end Controls

example : ¬ ∃ c : ℂ, temporalTransfer 3 2 1 (show (0 : ℝ) ≤ 1 by norm_num)
    (unitState 3 2 1) = c • unitState 3 2 1 := by
  rw [temporalTransfer_unitState_eigen_iff_of_ne_zero (by norm_num) (by norm_num : (0 : ℝ) < 1)]
  omega

example : ¬ ∃ r : ℝ, realTemporalTransfer 4 3 1 (-1) (realOne 4 3 1) = r • realOne 4 3 1 := by
  rw [realOne_eigen_iff_of_ne_zero (by norm_num) (by norm_num)]
  omega

example : ∃ r : ℝ, realTemporalTransfer 3 1 1 2 (realOne 3 1 1) = r • realOne 3 1 1 :=
  (realOne_eigen_iff_of_ne_zero (by norm_num) (by norm_num)).mpr (by norm_num)

example : spatialAction
    (fun _ => WilsonTransferL2Strict.flipTwo (by norm_num) : Slice 3 2 1) = 0 :=
  spatialAction_side_one_eq_zero_of_commute (by norm_num) _ fun _ _ => Commute.refl _

example : gaugeInvariantSubspace 3 1 1 ≠ ⊤ :=
  gaugeInvariantSubspace_ne_top_of_two_le (by norm_num) one_pos
example : gaugeInvariantSubspace 1 1 1 = ⊤ := gaugeInvariantSubspace_N_one

example : ∃ v : RealSliceState 1 2 1, ∀ w : RealSliceState 1 2 1, ∃ a : ℝ, w = a • v := by
  have := WilsonTransferL2Real.gaugeGroup_one_subsingleton
  exact realSliceState_line_of_subsingleton

example : temporalTransfer 2 2 1 (le_refl (0 : ℝ)) (unitState 2 2 1) = unitState 2 2 1 :=
  temporalTransfer_zero_unitState
example : ∃ c : ℂ, temporalTransfer 1 2 1 (show (0 : ℝ) ≤ 1 by norm_num) (unitState 1 2 1) =
    c • unitState 1 2 1 := by
  have := WilsonTransferL2Real.gaugeGroup_one_subsingleton
  exact temporalTransfer_unitState_eigen_of_subsingleton _

example : ¬ ∃ U₀ : Slice 2 1 1, 0 < spatialAction U₀ := by
  rintro ⟨U₀, hU₀⟩
  rw [spatialAction_eq_zero_of_lt_two (by norm_num)] at hU₀
  exact lt_irrefl 0 hU₀

assert_no_sorry trace_embedTwo
assert_no_sorry commutator_dElt_jElt
assert_no_sorry exists_normalizedTrace_commutator
assert_no_sorry plaqHolonomy_side_one
assert_no_sorry exists_spatialAction_pos_of_ne_zero
assert_no_sorry exists_spatialAction_pos_side_one
assert_no_sorry spatialAction_side_one_eq_zero_of_commute
assert_no_sorry groundState_ne_realOne_of_ne_zero
assert_no_sorry realOne_eigen_iff_of_ne_zero
assert_no_sorry groundState_eq_realOne_iff_of_ne_zero
assert_no_sorry temporalTransfer_unitState_eigen_iff_of_ne_zero
assert_no_sorry temporalTransfer_hasEigenvector_unitState_iff_of_ne_zero
assert_no_sorry realSliceState_not_line_of_two_le
assert_no_sorry exists_ne_zero_inner_eq_zero_of_two_le
assert_no_sorry temporalSlice_groundState_gap_nonvacuous_of_two_le
assert_no_sorry not_negative_gapBound_of_two_le
assert_no_sorry realSliceState_line_of_subsingleton
assert_no_sorry gaugeInvariantSubspace_ne_top_of_two_le
assert_no_sorry vacuum_gaugeInvariance_nonvacuous_of_two_le
assert_no_sorry realOne_eigen_iff_fails_at_zero_coupling_side_one
assert_no_sorry realOne_eigen_iff_fails_at_N_one_side_one

assert_pure_kernel embedTwo
assert_pure_kernel trace_embedTwo
assert_pure_kernel commutator_dElt_jElt
assert_pure_kernel exists_normalizedTrace_commutator
assert_pure_kernel plaqHolonomy_side_one
assert_pure_kernel exists_spatialAction_pos_of_ne_zero
assert_pure_kernel exists_spatialAction_pos_side_one
assert_pure_kernel spatialAction_side_one_eq_zero_of_commute
assert_pure_kernel groundState_ne_realOne_of_ne_zero
assert_pure_kernel realOne_eigen_iff_of_ne_zero
assert_pure_kernel groundState_eq_realOne_iff_of_ne_zero
assert_pure_kernel temporalTransfer_unitState_eigen_iff_of_ne_zero
assert_pure_kernel temporalTransfer_hasEigenvector_unitState_iff_of_ne_zero
assert_pure_kernel realSliceState_not_line_of_two_le
assert_pure_kernel exists_ne_zero_inner_eq_zero_of_two_le
assert_pure_kernel temporalSlice_groundState_gap_nonvacuous_of_two_le
assert_pure_kernel not_negative_gapBound_of_two_le
assert_pure_kernel realSliceState_line_of_subsingleton
assert_pure_kernel gaugeInvariantSubspace_ne_top_of_two_le
assert_pure_kernel vacuum_gaugeInvariance_nonvacuous_of_two_le
assert_pure_kernel realOne_eigen_iff_fails_at_zero_coupling_side_one
assert_pure_kernel realOne_eigen_iff_fails_at_N_one_side_one

end PhysProof.WilsonTemporalSideOne
