import PhysProof.Physics.QFT.Constructive.WilsonTemporalGaugeCovariance
import PhysProof.Physics.QFT.Constructive.WilsonGaugeAveraging
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Wilson Gauge Projection Average — `WilsonTemporalGaugeCovariance` defines `gaugeProjection N ds L` as the orthogonal projection of complex `L²` of the spatial `SU(N)` links of the periodic torus `(ZMod L)^ds`. -/

noncomputable section

namespace PhysProof.WilsonGaugeProjectionAverage

open MeasureTheory WilsonConfiguration WilsonGibbs LatticeRectangle WilsonPlaquetteGraph
open WilsonTorusGauge WilsonTorusGaugeMeasure WilsonTemporalTransfer
open WilsonTemporalGaugeCovariance WilsonGaugeAveraging
open scoped ComplexConjugate InnerProductSpace

section Operator

variable {N ds L : ℕ} [NeZero L]

theorem continuous_gaugeOp_apply (f : State N ds L) :
    Continuous fun g : Site ds L → GaugeGroup N => gaugeOp N ds L g f := by
  have hg : Continuous fun g : Site ds L → GaugeGroup N =>
      (⟨siteGauge g, continuous_siteGauge g⟩ : C(Slice N ds L, Slice N ds L)) :=
    ContinuousMap.continuous_of_continuous_uncurry _
      (continuous_siteGauge_joint (N := N) (d := ds) (L := L))
  exact continuous_const.compMeasurePreservingLp hg
    (fun g => measurePreserving_siteGauge_haar g) (by norm_num)

theorem integrable_gaugeOp_apply (f : State N ds L) :
    Integrable (fun g : Site ds L → GaugeGroup N => gaugeOp N ds L g f)
      (configMeasure N (Site ds L)) :=
  (continuous_gaugeOp_apply f).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem gaugeProjection_eq_integral (f : State N ds L) :
    gaugeProjection N ds L f =
      ∫ g : Site ds L → GaugeGroup N, gaugeOp N ds L g f ∂configMeasure N (Site ds L) := by
  unfold gaugeProjection
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · rw [mem_gaugeInvariantSubspace]
    intro h
    have := siteHaar_right_invariant (N := N) (d := ds) (L := L)
    rw [← LinearIsometry.integral_comp_comm]
    simp_rw [← gaugeOp_mul_apply]
    exact integral_mul_right_eq_self (fun g => gaugeOp N ds L g f) h
  · refine (Submodule.mem_orthogonal _ _).mpr fun v hv => ?_
    rw [inner_sub_right, ← integral_inner (integrable_gaugeOp_apply f)]
    have h3 : ∀ g : Site ds L → GaugeGroup N,
        ⟪v, gaugeOp N ds L g f⟫_ℂ = ⟪v, f⟫_ℂ := fun g => by
      conv_lhs => rw [← (mem_gaugeInvariantSubspace.mp hv) g]
      exact (gaugeOp N ds L g).inner_map_map _ _
    simp_rw [h3]
    simp

end Operator

section OrbitAverage

variable {N ds L : ℕ} [NeZero L]

def orbitAverage (F : Slice N ds L → ℂ) (U : Slice N ds L) : ℂ :=
  ∫ g : Site ds L → GaugeGroup N, F (siteGauge g U) ∂configMeasure N (Site ds L)

theorem continuous_orbitAverage {F : Slice N ds L → ℂ} (hF : Continuous F) :
    Continuous (orbitAverage F) := by
  have hc : Continuous (fun p : Slice N ds L × (Site ds L → GaugeGroup N) =>
      F (siteGauge p.2 p.1)) := by
    apply hF.comp
    apply continuous_pi
    intro e
    exact (((continuous_apply e.1).comp continuous_snd).mul
      ((continuous_apply e).comp continuous_fst)).mul
        (((continuous_apply (shift e.1 e.2)).comp continuous_snd).inv)
  simpa only [orbitAverage, Measure.restrict_univ] using!
    (continuous_parametric_integral_of_continuous
      (μ := configMeasure N (Site ds L)) hc isCompact_univ)

theorem orbitAverage_siteGauge (F : Slice N ds L → ℂ) (h : Site ds L → GaugeGroup N)
    (U : Slice N ds L) : orbitAverage F (siteGauge h U) = orbitAverage F U := by
  have := siteHaar_right_invariant (N := N) (d := ds) (L := L)
  unfold orbitAverage
  simp_rw [← siteGauge_mul]
  exact integral_mul_right_eq_self (fun g => F (siteGauge g U)) h

theorem orbitAverage_ofReal (F : Slice N ds L → ℝ) :
    orbitAverage (fun U => (F U : ℂ)) = fun U => (gaugeAverage F U : ℂ) := by
  funext U
  exact integral_ofReal

theorem toLp_orbitAverage_mem_gaugeInvariantSubspace {F : Slice N ds L → ℂ}
    (hF : Continuous F) :
    (memLp_of_continuous (continuous_orbitAverage hF)).toLp (orbitAverage F) ∈
      gaugeInvariantSubspace N ds L :=
  (toLp_mem_gaugeInvariantSubspace_iff (continuous_orbitAverage hF)).mpr
    fun g U => orbitAverage_siteGauge F g U

end OrbitAverage

section Orthogonality

variable {N ds L : ℕ} [NeZero L]

theorem inner_toLp_orbitAverage_eq_integral {F : Slice N ds L → ℂ} (hF : Continuous F)
    (h : State N ds L) :
    ⟪h, (memLp_of_continuous (continuous_orbitAverage hF)).toLp (orbitAverage F)⟫_ℂ =
      ∫ g, ⟪h, gaugeOp N ds L g ((memLp_of_continuous hF).toLp F)⟫_ℂ
        ∂configMeasure N (Site ds L) := by
  have h1 : ⟪h, (memLp_of_continuous (continuous_orbitAverage hF)).toLp (orbitAverage F)⟫_ℂ =
      ∫ U, ∫ g, conj (h U) * F (siteGauge g U) ∂configMeasure N (Site ds L)
        ∂configMeasure N (Edge ds L) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(memLp_of_continuous (continuous_orbitAverage hF)).coeFn_toLp] with U hU
    rw [hU, orbitAverage, integral_const_mul, RCLike.inner_apply']
  obtain ⟨C, hC⟩ := (isCompact_range hF).isBounded.exists_norm_le
  have hint : Integrable (Function.uncurry fun (U : Slice N ds L)
      (g : Site ds L → GaugeGroup N) => conj (h U) * F (siteGauge g U))
      ((configMeasure N (Edge ds L)).prod (configMeasure N (Site ds L))) := by
    have hh1 : Integrable (fun p : Slice N ds L × (Site ds L → GaugeGroup N) => conj (h p.1))
        ((configMeasure N (Edge ds L)).prod (configMeasure N (Site ds L))) := by
      have := (Complex.conjCLE.toContinuousLinearMap.integrable_comp
        (state_integrable N ds L h)).comp_fst (configMeasure N (Site ds L))
      simpa [Complex.conjCLE_apply] using this
    refine hh1.mul_bdd (c := C) ?_ (Filter.Eventually.of_forall fun p => hC _ ⟨_, rfl⟩)
    exact (hF.comp (continuous_siteGauge_joint.comp continuous_swap)).aestronglyMeasurable
  rw [h1, integral_integral_swap hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  have hq := (measurePreserving_siteGauge_haar (N := N) (d := ds) (L := L)
    g).quasiMeasurePreserving
  change ∫ U, conj (h U) * F (siteGauge g U) ∂configMeasure N (Edge ds L) =
    ⟪h, gaugeOp N ds L g ((memLp_of_continuous hF).toLp F)⟫_ℂ
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [gaugeOp_coeFn N ds L g ((memLp_of_continuous hF).toLp F),
    hq.ae_eq_comp (memLp_of_continuous hF).coeFn_toLp] with U a b
  rw [a, RCLike.inner_apply']
  exact congrArg _ b.symm

theorem inner_toLp_orbitAverage {F : Slice N ds L → ℂ} (hF : Continuous F)
    {h : State N ds L} (hh : h ∈ gaugeInvariantSubspace N ds L) :
    ⟪h, (memLp_of_continuous (continuous_orbitAverage hF)).toLp (orbitAverage F)⟫_ℂ =
      ⟪h, (memLp_of_continuous hF).toLp F⟫_ℂ := by
  rw [inner_toLp_orbitAverage_eq_integral hF h]
  have h3 : ∀ g : Site ds L → GaugeGroup N,
      ⟪h, gaugeOp N ds L g ((memLp_of_continuous hF).toLp F)⟫_ℂ =
        ⟪h, (memLp_of_continuous hF).toLp F⟫_ℂ := fun g => by
    conv_lhs => rw [← (mem_gaugeInvariantSubspace.mp hh) g]
    exact (gaugeOp N ds L g).inner_map_map _ _
  simp_rw [h3]
  simp

theorem inner_fluctuation_eq_zero {F : Slice N ds L → ℂ} (hF : Continuous F)
    {h : State N ds L} (hh : h ∈ gaugeInvariantSubspace N ds L) :
    ⟪h, (memLp_of_continuous hF).toLp F -
      (memLp_of_continuous (continuous_orbitAverage hF)).toLp (orbitAverage F)⟫_ℂ = 0 := by
  rw [inner_sub_right, inner_toLp_orbitAverage hF hh, sub_self]

end Orthogonality

section Projection

variable {N ds L : ℕ} [NeZero L]

theorem gaugeProjection_toLp_complex {F : Slice N ds L → ℂ} (hF : Continuous F) :
    gaugeProjection N ds L ((memLp_of_continuous hF).toLp F) =
      (memLp_of_continuous (continuous_orbitAverage hF)).toLp (orbitAverage F) := by
  unfold gaugeProjection
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · exact toLp_orbitAverage_mem_gaugeInvariantSubspace hF
  · exact (Submodule.mem_orthogonal _ _).mpr fun h hh => inner_fluctuation_eq_zero hF hh

theorem toLp_orbitAverage_eq_integral {F : Slice N ds L → ℂ} (hF : Continuous F) :
    (memLp_of_continuous (continuous_orbitAverage hF)).toLp (orbitAverage F) =
      ∫ g : Site ds L → GaugeGroup N, gaugeOp N ds L g ((memLp_of_continuous hF).toLp F)
        ∂configMeasure N (Site ds L) := by
  rw [← gaugeProjection_toLp_complex hF, gaugeProjection_eq_integral]

theorem gaugeProjection_toLp_eq_gaugeAverage {F : Slice N ds L → ℝ} (hF : Continuous F) :
    gaugeProjection N ds L
        ((memLp_of_continuous (Complex.continuous_ofReal.comp hF)).toLp fun U => (F U : ℂ)) =
      (memLp_of_continuous (Complex.continuous_ofReal.comp (continuous_gaugeAverage hF))).toLp
        fun U => (gaugeAverage F U : ℂ) := by
  refine (gaugeProjection_toLp_complex (F := fun U => (F U : ℂ))
    (Complex.continuous_ofReal.comp hF)).trans ?_
  exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun U =>
    congrFun (orbitAverage_ofReal F) U)

end Projection

section Controls

variable {N ds L : ℕ} [NeZero L]

theorem gaugeProjection_plaquetteState (p : TorusPlaq ds L) :
    gaugeProjection N ds L (plaquetteState (N := N) p) = plaquetteState p := by
  refine (gaugeProjection_toLp_eq_gaugeAverage
    (continuous_plaqObservable (N := N) (plaqTuple p))).trans
    (MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun U => ?_))
  rw [gaugeAverage_eq_self _ fun g V => plaqObservable_siteGauge g p V]
  rfl

omit [NeZero L] in
private theorem linkEntryFn_const_dElt_neg (e : Edge ds L) (U : Slice 2 ds L) :
    linkEntryFn e (siteGauge (fun _ => dElt) U) = -linkEntryFn e U := by
  have hinv : ((dElt⁻¹ : GaugeGroup 2) : Matrix (Fin 2) (Fin 2) ℂ) = star dMat := rfl
  simp only [linkEntryFn, siteGauge, Submonoid.coe_mul, hinv]
  change (dMat * ((U e : GaugeGroup 2) : Matrix (Fin 2) (Fin 2) ℂ) * star dMat) 0 1 =
    -(((U e : GaugeGroup 2) : Matrix (Fin 2) (Fin 2) ℂ) 0 1)
  simp [dMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.vecMul,
    dotProduct]
  ring_nf
  simp [Complex.I_sq]

theorem orbitAverage_linkEntryFn (e : Edge ds L) : orbitAverage (linkEntryFn e) = 0 := by
  funext U
  refine integral_eq_zero_of_mul_left_eq_neg (g := fun _ => dElt) fun g => ?_
  rw [siteGauge_mul, linkEntryFn_const_dElt_neg]

theorem gaugeProjection_linkEntryState (e : Edge ds L) :
    gaugeProjection 2 ds L (linkEntryState e) = 0 := by
  refine (gaugeProjection_toLp_complex (continuous_linkEntryFn e)).trans ?_
  rw [MemLp.toLp_congr _ (MemLp.zero : MemLp (0 : Slice 2 ds L → ℂ) 2 _)
    (Filter.Eventually.of_forall fun U => congrFun (orbitAverage_linkEntryFn e) U)]
  exact MemLp.toLp_zero _

theorem linkEntryState_ne_zero (e : Edge ds L) : linkEntryState e ≠ 0 := fun h0 =>
  linkEntryState_not_mem_gaugeInvariantSubspace e (by rw [h0]; exact Submodule.zero_mem _)

theorem not_forall_gaugeProjection_toLp_eq_self (hds : 0 < ds) :
    ¬ ∀ (F : Slice 2 ds L → ℂ) (hF : Continuous F),
      gaugeProjection 2 ds L ((memLp_of_continuous hF).toLp F) =
        (memLp_of_continuous hF).toLp F := fun H =>
  linkEntryState_ne_zero (originLink hds)
    ((H _ (continuous_linkEntryFn (originLink hds))).symm.trans
      (gaugeProjection_linkEntryState _))

theorem inner_linkEntry_fluctuation_ne_zero (e : Edge ds L) :
    ⟪linkEntryState e, linkEntryState e -
      (memLp_of_continuous (continuous_orbitAverage (continuous_linkEntryFn e))).toLp
        (orbitAverage (linkEntryFn e))⟫_ℂ ≠ 0 := by
  rw [← gaugeProjection_toLp_complex (continuous_linkEntryFn e)]
  change ⟪linkEntryState e, linkEntryState e - gaugeProjection 2 ds L (linkEntryState e)⟫_ℂ ≠ 0
  rw [gaugeProjection_linkEntryState, sub_zero, inner_self_ne_zero]
  exact linkEntryState_ne_zero e

end Controls

example (f : State 3 2 2) :
    gaugeProjection 3 2 2 f = ∫ g : Site 2 2 → GaugeGroup 3, gaugeOp 3 2 2 g f
      ∂configMeasure 3 (Site 2 2) :=
  gaugeProjection_eq_integral f

example {F : Slice 2 3 4 → ℝ} (hF : Continuous F) :
    gaugeProjection 2 3 4
        ((memLp_of_continuous (Complex.continuous_ofReal.comp hF)).toLp fun U => (F U : ℂ)) =
      (memLp_of_continuous (Complex.continuous_ofReal.comp (continuous_gaugeAverage hF))).toLp
        fun U => (gaugeAverage F U : ℂ) :=
  gaugeProjection_toLp_eq_gaugeAverage hF

example : gaugeProjection 3 1 2 (unitState 3 1 2) = unitState 3 1 2 := by
  have hc : Continuous fun _ : Slice 3 1 2 => (1 : ℂ) := continuous_const
  have hu : unitState 3 1 2 = (memLp_of_continuous hc).toLp fun _ => (1 : ℂ) := rfl
  rw [hu, gaugeProjection_toLp_complex hc]
  exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun U => by simp [orbitAverage])

example (e : Edge 2 1) :
    (∀ g, gaugeOp 2 2 1 g (gaugeProjection 2 2 1 (linkEntryState e)) =
        gaugeProjection 2 2 1 (linkEntryState e)) ∧
      ¬ ∀ g, gaugeOp 2 2 1 g (linkEntryState e) = linkEntryState e :=
  ⟨mem_gaugeInvariantSubspace.mp
      ((gaugeProjection_toLp_complex (continuous_linkEntryFn e)).symm ▸
        toLp_orbitAverage_mem_gaugeInvariantSubspace (continuous_linkEntryFn e)),
    fun H => linkEntryState_not_mem_gaugeInvariantSubspace e (mem_gaugeInvariantSubspace.mpr H)⟩

example : ¬ ∀ (F : Slice 2 3 4 → ℂ) (hF : Continuous F),
    gaugeProjection 2 3 4 ((memLp_of_continuous hF).toLp F) = (memLp_of_continuous hF).toLp F :=
  not_forall_gaugeProjection_toLp_eq_self (by norm_num)

assert_no_sorry gaugeProjection_toLp_complex
assert_no_sorry gaugeProjection_toLp_eq_gaugeAverage
assert_no_sorry gaugeProjection_eq_integral
assert_no_sorry toLp_orbitAverage_eq_integral
assert_no_sorry inner_fluctuation_eq_zero
assert_no_sorry gaugeProjection_linkEntryState
assert_no_sorry not_forall_gaugeProjection_toLp_eq_self
assert_no_sorry inner_linkEntry_fluctuation_ne_zero

assert_pure_kernel continuous_gaugeOp_apply
assert_pure_kernel integrable_gaugeOp_apply
assert_pure_kernel gaugeProjection_eq_integral
assert_pure_kernel orbitAverage
assert_pure_kernel continuous_orbitAverage
assert_pure_kernel orbitAverage_siteGauge
assert_pure_kernel orbitAverage_ofReal
assert_pure_kernel toLp_orbitAverage_mem_gaugeInvariantSubspace
assert_pure_kernel inner_toLp_orbitAverage_eq_integral
assert_pure_kernel inner_toLp_orbitAverage
assert_pure_kernel inner_fluctuation_eq_zero
assert_pure_kernel gaugeProjection_toLp_complex
assert_pure_kernel toLp_orbitAverage_eq_integral
assert_pure_kernel gaugeProjection_toLp_eq_gaugeAverage
assert_pure_kernel gaugeProjection_plaquetteState
assert_pure_kernel orbitAverage_linkEntryFn
assert_pure_kernel gaugeProjection_linkEntryState
assert_pure_kernel linkEntryState_ne_zero
assert_pure_kernel not_forall_gaugeProjection_toLp_eq_self
assert_pure_kernel inner_linkEntry_fluctuation_ne_zero

end PhysProof.WilsonGaugeProjectionAverage
