/- Adapted for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
copies of declarations of that project with changed hypotheses. SPDX-License-Identifier: Apache-2.0 -/
module

public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVICanonicalFrequencyTransport
public import OSReconstruction.Wightman.Reconstruction.WickRotation.ReducedSpectralGeometry
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVISchwartzSupport

@[expose] public section

/-! Support in the Dual Cone — A distribution supported in the product of the closed forward cones annihilates every Schwartz function vanishing there. -/

noncomputable section
open Complex Filter MeasureTheory Set Topology OSReconstruction
open scoped Classical

namespace PhysProof.Bridge

variable {d k : Nat} [NeZero d]

theorem osiiReducedForwardFlatCone_subset_productForwardCone :
    osiiReducedForwardFlatCone d k ⊆
      osiiCanonicalFrequencyProductForwardCone d k := by
  intro p hp j
  have hBHW : BHW.InOpenForwardCone d
      (osiiCanonicalFrequencyParticleBlock d k p j) := hp j
  have hpublic : InOpenForwardCone d
      (osiiCanonicalFrequencyParticleBlock d k p j) := by
    rw [InOpenForwardCone]
    exact
      (inOpenForwardCone_iff (d := d)
        (osiiCanonicalFrequencyParticleBlock d k p j)).mp hBHW
  change MinkowskiSpace.minkowskiNormSq d
      (osiiCanonicalFrequencyParticleBlock d k p j) ≤ 0 ∧
    0 ≤ osiiCanonicalFrequencyParticleBlock d k p j 0
  exact ⟨hpublic.2.le, hpublic.1.le⟩

def osiiCanonicalFrequencyFutureTimeVector (d k : Nat) :
    Fin (k * (d + 1)) -> Real :=
  fun i => if (finProdFinEquiv.symm i).2 = 0 then 1 else 0

theorem osiiCanonicalFrequency_add_futureTime_mem_openCone
    (p : Fin (k * (d + 1)) -> Real)
    (hp : p ∈ osiiCanonicalFrequencyProductForwardCone d k)
    {t : Real} (ht : 0 < t) :
    p + t • osiiCanonicalFrequencyFutureTimeVector d k ∈
      osiiReducedForwardFlatCone d k := by
  intro j
  let q := osiiCanonicalFrequencyParticleBlock d k p j
  have hq : MinkowskiSpace.minkowskiNormSq d q ≤ 0 ∧ 0 ≤ q 0 := hp j
  have htime :
      0 < osiiCanonicalFrequencyParticleBlock d k
        (p + t • osiiCanonicalFrequencyFutureTimeVector d k) j 0 := by
    simp [osiiCanonicalFrequencyParticleBlock,
      osiiCanonicalFrequencyFutureTimeVector, q] at hq ⊢
    linarith
  have hquad :
      MinkowskiSpace.minkowskiNormSq d
        (osiiCanonicalFrequencyParticleBlock d k
          (p + t • osiiCanonicalFrequencyFutureTimeVector d k) j) =
        MinkowskiSpace.minkowskiNormSq d q -
          2 * t * q 0 - t ^ 2 := by
    rw [MinkowskiSpace.minkowskiNormSq_decomp,
      MinkowskiSpace.minkowskiNormSq_decomp]
    simp [MinkowskiSpace.spatialNormSq,
      osiiCanonicalFrequencyParticleBlock,
      osiiCanonicalFrequencyFutureTimeVector, q, Fin.succ_ne_zero]
    ring
  have hnorm :
      MinkowskiSpace.minkowskiNormSq d
        (osiiCanonicalFrequencyParticleBlock d k
          (p + t • osiiCanonicalFrequencyFutureTimeVector d k) j) < 0 := by
    rw [hquad]
    nlinarith [mul_nonneg ht.le hq.2, sq_pos_of_pos ht]
  apply (inOpenForwardCone_iff (d := d)
    (osiiCanonicalFrequencyParticleBlock d k
      (p + t • osiiCanonicalFrequencyFutureTimeVector d k) j)).mpr
  exact ⟨htime, hnorm⟩

theorem osiiCanonicalFrequency_futureTranslate_tsupport_subset_cone_compl
    (phi : SchwartzMap (Fin (k * (d + 1)) -> Real) Complex)
    (hphi : ∀ p ∈ Function.support
      (phi : (Fin (k * (d + 1)) -> Real) -> Complex),
      p ∉ osiiCanonicalFrequencyProductForwardCone d k)
    {t : Real} (ht : 0 < t) :
    tsupport
        ((SCV.translateSchwartz
          (t • osiiCanonicalFrequencyFutureTimeVector d k) phi :
            SchwartzMap (Fin (k * (d + 1)) -> Real) Complex) :
              (Fin (k * (d + 1)) -> Real) -> Complex) ⊆
      (osiiCanonicalFrequencyProductForwardCone d k)ᶜ := by
  intro p hp hpcone
  let V : Set (Fin (k * (d + 1)) -> Real) :=
    (fun q => q + t • osiiCanonicalFrequencyFutureTimeVector d k) ⁻¹'
      osiiReducedForwardFlatCone d k
  have hVopen : IsOpen V :=
    isOpen_osiiReducedForwardFlatCone.preimage
      (continuous_id.add continuous_const)
  have hpV : p ∈ V :=
    osiiCanonicalFrequency_add_futureTime_mem_openCone p hpcone ht
  have heventually :
      ((SCV.translateSchwartz
        (t • osiiCanonicalFrequencyFutureTimeVector d k) phi :
          SchwartzMap (Fin (k * (d + 1)) -> Real) Complex) :
            (Fin (k * (d + 1)) -> Real) -> Complex) =ᶠ[nhds p] 0 := by
    filter_upwards [hVopen.mem_nhds hpV] with q hq
    rw [SCV.translateSchwartz_apply]
    have hqcone :
        q + t • osiiCanonicalFrequencyFutureTimeVector d k ∈
          osiiCanonicalFrequencyProductForwardCone d k :=
      osiiReducedForwardFlatCone_subset_productForwardCone hq
    by_contra hnonzero
    exact hphi _ (Function.mem_support.mpr hnonzero) hqcone
  exact (notMem_tsupport_iff_eventuallyEq.mpr heventually) hp

theorem hasFourierSupportInDualCone_osiiReducedForwardFlatCone_of_dsupport_subset
    {T : SchwartzMap (Fin (k * (d + 1)) -> Real) Complex →L[Complex] Complex}
    (hT : Distribution.dsupport T ⊆
      osiiCanonicalFrequencyProductForwardCone d k) :
    HasFourierSupportInDualCone (osiiReducedForwardFlatCone d k) T := by
  apply (hasFourierSupportInDualCone_osiiReducedForwardFlatCone_iff T).mpr
  intro phi hphi
  have hvanishing : Distribution.IsVanishingOn T
      (osiiCanonicalFrequencyProductForwardCone d k)ᶜ := by
    exact (osiiSchwartzDistribution_isVanishingOn_compl_dsupport T).mono
      (Set.compl_subset_compl.mpr hT)
  let v := osiiCanonicalFrequencyFutureTimeVector d k
  have hcontinuous :
      Continuous (fun t : Real => T (SCV.translateSchwartz (t • v) phi)) :=
    T.continuous.comp
      ((continuous_translateSchwartz_unrestricted phi).comp
        (continuous_id.smul continuous_const))
  let Z : Set Real :=
    {t | T (SCV.translateSchwartz (t • v) phi) = 0}
  have hZclosed : IsClosed Z :=
    isClosed_eq hcontinuous continuous_const
  have hpositive : Set.Ioi (0 : Real) ⊆ Z := by
    intro t ht
    apply hvanishing
    exact
      osiiCanonicalFrequency_futureTranslate_tsupport_subset_cone_compl
        phi hphi ht
  have hzero_closure : (0 : Real) ∈ closure (Set.Ioi (0 : Real)) := by
    rw [closure_Ioi]
    simp
  have hzero : (0 : Real) ∈ Z :=
    closure_minimal hpositive hZclosed hzero_closure
  change T (SCV.translateSchwartz ((0 : Real) • v) phi) = 0 at hzero
  have htranslate : SCV.translateSchwartz ((0 : Real) • v) phi = phi := by
    ext p
    simp
  rwa [htranslate] at hzero

end PhysProof.Bridge
