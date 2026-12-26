/- Adapted for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
copies of declarations of that project with changed hypotheses. SPDX-License-Identifier: Apache-2.0 -/
module

public import OSReconstruction.PhysProofBridge.Generators
public import OSReconstruction.SCV.TotallyRealIdentity
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

@[expose] public section

/-! Time Derivatives of a Stage — The derivatives in the time gaps of the continued spatial distributions, and integration by parts on the real gaps and on Wick slices. -/

noncomputable section
open Complex Filter MeasureTheory Set Topology OSReconstruction OSReconstruction.OSIIChapterV OSReconstruction.OSIIChapterVI
open scoped Classical LineDeriv

set_option backward.isDefEq.respectTransparency false

namespace PhysProof.Bridge

variable {d k : Nat}

def timePairingPartial (A : OSIITimeContinuationStage d k)
    (chi : SchwartzMap (Section43SpatialSpace d k) Complex) (j : Fin k)
    (z : OSIITimeGapSpace k) : Complex :=
  fderiv Complex (fun w => A.distribution w chi) z
    (Pi.single j (1 : Complex))

theorem differentiableOn_timePairingPartial (A : OSIITimeContinuationStage d k)
    (chi : SchwartzMap (Section43SpatialSpace d k) Complex) (j : Fin k) :
    DifferentiableOn Complex (timePairingPartial A chi j) A.carrier := by
  exact ((A.weaklyHolomorphic chi).analyticOnNhd_of_finiteDimensional_osr
    A.carrier_open).fderiv.differentiableOn.clm_apply (differentiableOn_const _)

def realTimeEmbedCLM (k : Nat) :
    (Fin k -> Real) →L[Real] OSIITimeGapSpace k :=
  ContinuousLinearMap.pi fun j =>
    Complex.ofRealCLM.comp (ContinuousLinearMap.proj j)

theorem realTimeEmbedCLM_single (j : Fin k) :
    realTimeEmbedCLM k (Pi.single j (1 : Real)) = Pi.single j (1 : Complex) := by
  ext i
  by_cases h : i = j <;> simp [realTimeEmbedCLM, h]

theorem positiveReal_mem {A : OSIITimeContinuationStage d k}
    (H : A.carrier = osiiTimeRightHalfPlane k) {t : Fin k -> Real}
    (ht : t ∈ section43TimeStrictPositiveRegion k) : osiiPositiveRealTimeEmbed t ∈ A.carrier := by
  rw [H]
  exact (osiiPositiveRealTimeEmbed_mem_rightHalfPlane_iff t).mpr ht

variable {A : OSIITimeContinuationStage d k}

theorem realTrace_hasFDerivAt
    (H : A.carrier = osiiTimeRightHalfPlane k)
    (chi : SchwartzMap (Section43SpatialSpace d k) Complex)
    (t : Fin k -> Real) (ht : t ∈ section43TimeStrictPositiveRegion k) :
    HasFDerivAt (fun s => A.distribution (osiiPositiveRealTimeEmbed s) chi)
      (((fderiv Complex (fun z => A.distribution z chi)
        (osiiPositiveRealTimeEmbed t)).restrictScalars Real).comp
          (realTimeEmbedCLM k)) t := by
  have hz := positiveReal_mem H ht
  exact (((A.weaklyHolomorphic chi _ hz).differentiableAt
    (A.carrier_open.mem_nhds hz)).hasFDerivAt.restrictScalars Real).comp t
      (realTimeEmbedCLM k).hasFDerivAt

theorem realTrace_fderiv_apply
    (H : A.carrier = osiiTimeRightHalfPlane k)
    (chi : SchwartzMap (Section43SpatialSpace d k) Complex) (j : Fin k)
    (t : Fin k -> Real) (ht : t ∈ section43TimeStrictPositiveRegion k) :
    fderiv Real (fun s => A.distribution (osiiPositiveRealTimeEmbed s) chi) t
        (Pi.single j (1 : Real)) =
      timePairingPartial A chi j (osiiPositiveRealTimeEmbed t) := by
  rw [(realTrace_hasFDerivAt H chi t ht).fderiv]
  change fderiv Complex (fun z => A.distribution z chi)
    (osiiPositiveRealTimeEmbed t) (realTimeEmbedCLM k (Pi.single j (1 : Real))) = _
  rw [realTimeEmbedCLM_single]
  rfl

theorem integral_realTrace_mul_lineDeriv
    (H : A.carrier = osiiTimeRightHalfPlane k)
    (chi : SchwartzMap (Section43SpatialSpace d k) Complex) (j : Fin k)
    (phi : SchwartzMap (Fin k -> Real) Complex)
    (hphi : SCV.SupportsInOpen (phi : (Fin k -> Real) -> Complex)
      (section43TimeStrictPositiveRegion k)) :
    (∫ t, A.distribution (osiiPositiveRealTimeEmbed t) chi *
        (∂_{(Pi.single j (1 : Real) : Fin k -> Real)} phi) t) =
      -(∫ t, timePairingPartial A chi j (osiiPositiveRealTimeEmbed t) * phi t) := by
  let f := fun t => A.distribution (osiiPositiveRealTimeEmbed t) chi
  let v : Fin k -> Real := Pi.single j 1
  have hfc : ContinuousOn f (section43TimeStrictPositiveRegion k) :=
    (A.weaklyHolomorphic chi).continuousOn.comp
      continuous_osiiPositiveRealTimeEmbed.continuousOn
      (fun t ht => positiveReal_mem H ht)
  have hdc : ContinuousOn
      (fun t => timePairingPartial A chi j (osiiPositiveRealTimeEmbed t))
      (section43TimeStrictPositiveRegion k) :=
    (differentiableOn_timePairingPartial A chi j).continuousOn.comp
      continuous_osiiPositiveRealTimeEmbed.continuousOn
      (fun t ht => positiveReal_mem H ht)
  have heq : (fun t => fderiv Real f t v * phi t) =
      (fun t => timePairingPartial A chi j (osiiPositiveRealTimeEmbed t) * phi t) := by
    funext t
    by_cases ht : t ∈ tsupport (phi : (Fin k -> Real) -> Complex)
    · rw [realTrace_fderiv_apply H chi j t (hphi.2 ht)]
    · simp [image_eq_zero_of_notMem_tsupport ht]
  have hdphi : SCV.SupportsInOpen
      ((∂_{v} phi : SchwartzMap (Fin k -> Real) Complex) :
        (Fin k -> Real) -> Complex) (section43TimeStrictPositiveRegion k) :=
    ⟨hphi.1.isCompact.of_isClosed_subset (isClosed_tsupport _)
        (SchwartzMap.tsupport_lineDerivOp_subset v phi),
      (SchwartzMap.tsupport_lineDerivOp_subset v phi).trans hphi.2⟩
  have hf'g : Integrable (fun t => fderiv Real f t v * phi t) := by
    rw [heq]
    exact SCV.integrable_continuousOn_mul_schwartz_of_supportsInOpen
      (isOpen_section43TimeStrictPositiveRegion k) hdc hphi
  have hfg' : Integrable (fun t => f t * fderiv Real phi t v) := by
    have h1 := SCV.integrable_continuousOn_mul_schwartz_of_supportsInOpen
      (isOpen_section43TimeStrictPositiveRegion k) hfc hdphi
    simpa only [SchwartzMap.lineDerivOp_apply_eq_fderiv] using h1
  have hfg : Integrable (fun t => f t * phi t) :=
    SCV.integrable_continuousOn_mul_schwartz_of_supportsInOpen
      (isOpen_section43TimeStrictPositiveRegion k) hfc hphi
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hf'g hfg' hfg
    (fun t ht => (realTrace_hasFDerivAt H chi t (hphi.2 ht)).differentiableAt)
    (fun t _ => phi.differentiableAt)
  simpa only [heq, SchwartzMap.lineDerivOp_apply_eq_fderiv] using h

def wickTimeLinearPartCLM (k : Nat) :
    (Fin k -> Real) →L[Real] OSIITimeGapSpace k :=
  ContinuousLinearMap.pi fun j =>
    ((-I) • Complex.ofRealCLM).comp (ContinuousLinearMap.proj j)

theorem wickTimeLinearPartCLM_single (j : Fin k) :
    wickTimeLinearPartCLM k (Pi.single j (1 : Real)) =
      (-I) • (Pi.single j (1 : Complex) : OSIITimeGapSpace k) := by
  ext i
  by_cases h : i = j <;> simp [wickTimeLinearPartCLM, h]

theorem wickTimeApproach_hasFDerivAt
    (y x : Fin k -> Real) :
    HasFDerivAt (fun t => osiiMinkowskiTimeApproach y t 1)
      (wickTimeLinearPartCLM k) x := by
  have hfun : (fun t => osiiMinkowskiTimeApproach y t 1) =
      fun t => osiiPositiveRealTimeEmbed y + wickTimeLinearPartCLM k t := by
    funext t
    ext j
    simp [osiiMinkowskiTimeApproach, osiiPositiveRealTimeEmbed,
      wickTimeLinearPartCLM, mul_comm, sub_eq_add_neg]
  rw [hfun]
  exact (wickTimeLinearPartCLM k).hasFDerivAt.const_add _

theorem continuous_wickRestriction
    (hfull : A.carrier = osiiTimeRightHalfPlane k)
    {F : OSIITimeGapSpace k -> Complex} (hF : ContinuousOn F A.carrier)
    (y : Fin k -> Real) (hy : y ∈ osiiTimePositiveCone k) :
    Continuous (fun x => F (osiiMinkowskiTimeApproach y x 1)) := by
  apply continuousOn_univ.mp
  apply hF.comp
    (show Continuous (fun x => osiiMinkowskiTimeApproach y x 1) from
      by unfold osiiMinkowskiTimeApproach; fun_prop).continuousOn
  intro x _
  rw [hfull]
  exact osiiMinkowskiTimeApproach_mem hy zero_lt_one

theorem wickTrace_hasFDerivAt
    (hfull : A.carrier = osiiTimeRightHalfPlane k)
    (chi : SchwartzMap (Section43SpatialSpace d k) Complex)
    (y : Fin k -> Real) (hy : y ∈ osiiTimePositiveCone k) (x : Fin k -> Real) :
    HasFDerivAt (fun t => A.distribution (osiiMinkowskiTimeApproach y t 1) chi)
      (((fderiv Complex (fun z => A.distribution z chi)
        (osiiMinkowskiTimeApproach y x 1)).restrictScalars Real).comp
          (wickTimeLinearPartCLM k)) x := by
  have hz : osiiMinkowskiTimeApproach y x 1 ∈ A.carrier := by
    rw [hfull]
    exact osiiMinkowskiTimeApproach_mem hy zero_lt_one
  exact (((A.weaklyHolomorphic chi _ hz).differentiableAt
    (A.carrier_open.mem_nhds hz)).hasFDerivAt.restrictScalars Real).comp x
      (wickTimeApproach_hasFDerivAt y x)

theorem wickTrace_fderiv_apply
    (hfull : A.carrier = osiiTimeRightHalfPlane k)
    (chi : SchwartzMap (Section43SpatialSpace d k) Complex)
    (y : Fin k -> Real) (hy : y ∈ osiiTimePositiveCone k)
    (j : Fin k) (x : Fin k -> Real) :
    fderiv Real (fun t => A.distribution (osiiMinkowskiTimeApproach y t 1) chi) x
        (Pi.single j (1 : Real)) =
      (-I) * timePairingPartial A chi j (osiiMinkowskiTimeApproach y x 1) := by
  rw [(wickTrace_hasFDerivAt hfull chi y hy x).fderiv]
  change fderiv Complex (fun z => A.distribution z chi)
    (osiiMinkowskiTimeApproach y x 1) (wickTimeLinearPartCLM k (Pi.single j (1 : Real))) = _
  rw [wickTimeLinearPartCLM_single, map_smul]
  rfl

theorem integral_wickTrace_mul_lineDeriv
    (hfull : A.carrier = osiiTimeRightHalfPlane k)
    (chi : SchwartzMap (Section43SpatialSpace d k) Complex)
    (y : Fin k -> Real) (hy : y ∈ osiiTimePositiveCone k) (j : Fin k)
    (phi : SchwartzMap (Fin k -> Real) Complex)
    (hphi : HasCompactSupport (phi : (Fin k -> Real) -> Complex)) :
    (∫ x, A.distribution (osiiMinkowskiTimeApproach y x 1) chi *
        (∂_{(Pi.single j (1 : Real) : Fin k -> Real)} phi) x) =
      I * (∫ x, timePairingPartial A chi j (osiiMinkowskiTimeApproach y x 1) * phi x) := by
  let f := fun x => A.distribution (osiiMinkowskiTimeApproach y x 1) chi
  let v : Fin k -> Real := Pi.single j 1
  have hfc : Continuous f :=
    continuous_wickRestriction hfull (A.weaklyHolomorphic chi).continuousOn y hy
  have hdc := continuous_wickRestriction hfull
    (differentiableOn_timePairingPartial A chi j).continuousOn y hy
  have hsource : SCV.SupportsInOpen (phi : (Fin k -> Real) -> Complex) Set.univ :=
    ⟨hphi, Set.subset_univ _⟩
  have hdsource : SCV.SupportsInOpen
      ((∂_{v} phi : SchwartzMap (Fin k -> Real) Complex) :
        (Fin k -> Real) -> Complex) Set.univ :=
    ⟨hphi.isCompact.of_isClosed_subset (isClosed_tsupport _)
      (SchwartzMap.tsupport_lineDerivOp_subset v phi), Set.subset_univ _⟩
  have hder (x : Fin k -> Real) : fderiv Real f x v =
      (-I) * timePairingPartial A chi j (osiiMinkowskiTimeApproach y x 1) :=
    wickTrace_fderiv_apply hfull chi y hy j x
  have hf'g : Integrable (fun x => fderiv Real f x v * phi x) := by
    simp_rw [hder]
    exact SCV.integrable_continuousOn_mul_schwartz_of_supportsInOpen
      isOpen_univ (continuous_const.mul hdc).continuousOn hsource
  have hfg' : Integrable (fun x => f x * fderiv Real phi x v) := by
    have h1 := SCV.integrable_continuousOn_mul_schwartz_of_supportsInOpen
      isOpen_univ hfc.continuousOn hdsource
    simpa only [SchwartzMap.lineDerivOp_apply_eq_fderiv] using h1
  have hfg : Integrable (fun x => f x * phi x) :=
    SCV.integrable_continuousOn_mul_schwartz_of_supportsInOpen
      isOpen_univ hfc.continuousOn hsource
  have hibp : (∫ x, f x * fderiv Real phi x v) = -(∫ x, fderiv Real f x v * phi x) :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hf'g hfg' hfg
    (fun x _ => (wickTrace_hasFDerivAt hfull chi y hy x).differentiableAt)
    (fun x _ => phi.differentiableAt)
  calc
    _ = -(∫ x, fderiv Real f x v * phi x) := by
      simpa only [SchwartzMap.lineDerivOp_apply_eq_fderiv] using hibp
    _ = -(∫ x, (-I) *
        (timePairingPartial A chi j (osiiMinkowskiTimeApproach y x 1) * phi x)) := by
      congr 1
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        change fderiv Real f x v * phi x =
          (-I) * (timePairingPartial A chi j (osiiMinkowskiTimeApproach y x 1) * phi x)
        rw [hder]
        ring
    _ = _ := by rw [integral_const_mul]; ring

end PhysProof.Bridge
