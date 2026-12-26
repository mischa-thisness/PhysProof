/- Adapted for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
copies of declarations of that project with changed hypotheses. SPDX-License-Identifier: Apache-2.0 -/
module

public import OSReconstruction.PhysProofBridge.BoostFrequency
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVICanonicalFrequencyTransport
public import OSReconstruction.Wightman.Reconstruction.WickRotation.ReducedSpectralGeometry
public import Mathlib.Analysis.SpecialFunctions.Artanh

@[expose] public section

/-! Words of Boosts — Finite sequences of boosts carry every timelike covector to the time axis, and transport the halfspaces of its pairing to the temporal cylinder. -/

noncomputable section
open Complex MeasureTheory Set Topology OSReconstruction OSReconstruction.OSIIChapterVI
open scoped Classical

set_option backward.isDefEq.respectTransparency false

namespace PhysProof.Bridge

variable {d k : Nat}

def osiiBoostWordCLE (d : Nat) : List (Fin d × Real) ->
    (Fin (d + 1) -> Real) ≃L[Real] (Fin (d + 1) -> Real)
  | [] => ContinuousLinearEquiv.refl Real _
  | b :: w => (osiiPlanarBoostCLE d b.1 b.2).trans (osiiBoostWordCLE d w)

def osiiFlatBoostWordCLE (d k : Nat) : List (Fin d × Real) ->
    (Fin (k * (d + 1)) -> Real) ≃L[Real] (Fin (k * (d + 1)) -> Real)
  | [] => ContinuousLinearEquiv.refl Real _
  | b :: w => (osiiFlatBoostCLE d k b.1 b.2).trans (osiiFlatBoostWordCLE d k w)

def osiiDualBoostWord (w : List (Fin d × Real)) : List (Fin d × Real) :=
  w.map (fun b => (b.1, -b.2))

theorem osiiBoostWordCLE_append (w v : List (Fin d × Real)) :
    osiiBoostWordCLE d (w ++ v) = (osiiBoostWordCLE d w).trans (osiiBoostWordCLE d v) := by
  apply ContinuousLinearEquiv.ext
  funext x
  induction w generalizing x with
  | nil => rfl
  | cons b w ih => simp only [List.cons_append, osiiBoostWordCLE,
      ContinuousLinearEquiv.trans_apply, ih]

theorem osiiFlatBoostWordCLE_block (w : List (Fin d × Real))
    (p : Fin (k * (d + 1)) -> Real) (j : Fin k) (mu : Fin (d + 1)) :
    osiiFlatBoostWordCLE d k w p (finProdFinEquiv (j, mu)) =
      osiiBoostWordCLE d w (fun nu => p (finProdFinEquiv (j, nu))) mu := by
  induction w generalizing p with
  | nil => rfl
  | cons b w ih =>
    change osiiFlatBoostWordCLE d k w (osiiFlatBoostCLE d k b.1 b.2 p)
        (finProdFinEquiv (j, mu)) = _
    rw [ih]
    simp only [osiiFlatBoostCLE_block, osiiBoostWordCLE, ContinuousLinearEquiv.trans_apply]

theorem osiiBoostWordCLE_dual_pair (w : List (Fin d × Real))
    (x y : Fin (d + 1) -> Real) :
    dotProduct (osiiBoostWordCLE d w x) (osiiBoostWordCLE d (osiiDualBoostWord w) y) =
      dotProduct x y := by
  induction w generalizing x y with
  | nil => rfl
  | cons b w ih =>
    change dotProduct
        (osiiBoostWordCLE d w (osiiPlanarBoostCLE d b.1 b.2 x))
        (osiiBoostWordCLE d (osiiDualBoostWord w) (osiiPlanarBoostCLE d b.1 (-b.2) y)) = _
    rw [ih, osiiPlanarBoostCLE_dotProduct, ← osiiPlanarBoostCLE_symm,
      ContinuousLinearEquiv.apply_symm_apply]

variable [NeZero d]

theorem planarBoost_mem_forwardCone (a : Fin d) (t : Real)
    {y : Fin (d + 1) -> Real} (hy : InOpenForwardCone d y) :
    InOpenForwardCone d (osiiPlanarBoostCLE d a t y) := by
  exact (inOpenForwardCone_iff _).mp
    (BHW.real_lorentz_preserves_forwardCone (LorentzLieGroup.boostElement d a t) y
      ((inOpenForwardCone_iff y).mpr hy))

theorem exists_planarBoost_zero_axis (a : Fin d)
    {y : Fin (d + 1) -> Real} (hy : InOpenForwardCone d y) :
    ∃ t : Real, osiiPlanarBoostCLE d a t y a.succ = 0 := by
  have hsum : (y a.succ) ^ 2 ≤ ∑ b : Fin d, (y b.succ) ^ 2 :=
    Finset.single_le_sum (fun b _ => sq_nonneg (y b.succ)) (Finset.mem_univ a)
  have hsq : (y a.succ) ^ 2 < (y 0) ^ 2 := by
    have h := hy.2
    rw [MinkowskiSpace.minkowskiNormSq_decomp] at h
    change -(y 0) ^ 2 + ∑ b : Fin d, (y b.succ) ^ 2 < 0 at h
    linarith
  have habs : |y a.succ| < y 0 :=
    (sq_lt_sq₀ (abs_nonneg _) hy.1.le).mp (by simpa only [sq_abs] using hsq)
  obtain ⟨hlo, hhi⟩ := abs_lt.mp habs
  have hr : -y a.succ / y 0 ∈ Ioo (-1 : Real) 1 := by
    constructor
    · apply (lt_div_iff₀ hy.1).mpr
      linarith
    · apply (div_lt_iff₀ hy.1).mpr
      linarith
  let t := Real.artanh (-y a.succ / y 0)
  have hratio : Real.sinh t / Real.cosh t = -y a.succ / y 0 := by
    simpa only [Real.tanh_eq_sinh_div_cosh] using Real.tanh_artanh hr
  have heq := (div_eq_div_iff (ne_of_gt (Real.cosh_pos t)) (ne_of_gt hy.1)).mp hratio
  refine ⟨t, ?_⟩
  rw [osiiPlanarBoostCLE_axis]
  linear_combination heq

theorem exists_boostWord_zero_on (s : Finset (Fin d))
    {y : Fin (d + 1) -> Real} (hy : InOpenForwardCone d y) :
    ∃ w : List (Fin d × Real), InOpenForwardCone d (osiiBoostWordCLE d w y) ∧
      ∀ a ∈ s, osiiBoostWordCLE d w y a.succ = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨[], hy, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨w, hw, hz⟩ := ih
    obtain ⟨t, ht⟩ := exists_planarBoost_zero_axis a hw
    refine ⟨w ++ [(a, t)], ?_, ?_⟩
    · simpa [osiiBoostWordCLE_append, osiiBoostWordCLE] using planarBoost_mem_forwardCone a t hw
    · intro b hb
      rw [osiiBoostWordCLE_append]
      change osiiPlanarBoostCLE d a t (osiiBoostWordCLE d w y) b.succ = 0
      rcases Finset.mem_insert.mp hb with hba | hbs
      · subst b
        exact ht
      · rw [osiiPlanarBoostCLE_other a b (by intro h; subst b; exact ha hbs)]
        exact hz b hbs

theorem exists_boostWord_timeAxis {y : Fin (d + 1) -> Real}
    (hy : InOpenForwardCone d y) :
    ∃ (w : List (Fin d × Real)) (r : Real), 0 < r ∧
      osiiBoostWordCLE d w y = Fin.cons r (fun _ : Fin d => 0) := by
  obtain ⟨w, hw, hz⟩ := exists_boostWord_zero_on Finset.univ hy
  refine ⟨w, osiiBoostWordCLE d w y 0, hw.1, ?_⟩
  ext mu
  refine Fin.cases ?_ (fun b => ?_) mu
  · rfl
  · exact hz b (Finset.mem_univ b)

theorem osiiFullFlatToTimeSpatialCLE_time
    (p : Fin (k * (d + 1)) -> Real) (j : Fin k) :
    (osiiFullFlatToTimeSpatialCLE d k p).1 j = p (finProdFinEquiv (j, 0)) := by
  let z := osiiFullFlatTimeSpatialReindexCLE d k p
  have hs := section43TimeSpatialFlatCLE_splitFirst d k
    ((section43TimeSpatialFlatCLE d k).symm z).1
    ((section43TimeSpatialFlatCLE d k).symm z).2
  simp only [Prod.mk.eta, ContinuousLinearEquiv.apply_symm_apply] at hs
  change ((section43TimeSpatialFlatCLE d k).symm z).1 j = _
  rw [← hs]
  change (osiiFullFlatTimeSpatialReindexCLE d k p) (Fin.castAdd (k * d) j) = _
  rw [← osiiFullFlatTimeSpatialIndexEquiv_time j]
  exact Equiv.piCongrLeft_apply_apply (fun _ : Fin (k + k * d) => Real)
    (osiiFullFlatTimeSpatialIndexEquiv d k) p (finProdFinEquiv (j, 0))

theorem mem_osiiCanonicalFrequencyTemporalCylinder_iff
    (p : Fin (k * (d + 1)) -> Real) :
    p ∈ osiiCanonicalFrequencyTemporalCylinder d k ↔
      ∀ j : Fin k, 0 ≤ p (finProdFinEquiv (j, 0)) := by
  change (osiiFullFlatToTimeSpatialCLE d k p).1 ∈ DualConeFlat (osiiTimePositiveCone k) ↔ _
  rw [dualConeFlat_osiiTimePositiveCone]
  change (∀ j : Fin k, 0 ≤ (osiiFullFlatToTimeSpatialCLE d k p).1 j) ↔ _
  simp only [osiiFullFlatToTimeSpatialCLE_time]

theorem osiiFlatBoostWordCLE_mem_compl (j : Fin k) {y : Fin (d + 1) -> Real}
    (hy : InOpenForwardCone d y) : ∃ w : List (Fin d × Real), ∀ p,
      p ∈ (osiiCanonicalFrequencyForwardPairingHalfspace d k j y)ᶜ ->
        osiiFlatBoostWordCLE d k w p ∈ (osiiCanonicalFrequencyTemporalCylinder d k)ᶜ := by
  obtain ⟨w, r, hr, hwy⟩ := exists_boostWord_timeAxis hy
  refine ⟨osiiDualBoostWord w, fun p hp hep => ?_⟩
  have ht := (mem_osiiCanonicalFrequencyTemporalCylinder_iff _).mp hep j
  have hd := osiiBoostWordCLE_dual_pair w y (osiiCanonicalFrequencyParticleBlock d k p j)
  rw [hwy] at hd
  have hd' : r * osiiBoostWordCLE d (osiiDualBoostWord w)
      (osiiCanonicalFrequencyParticleBlock d k p j) 0 =
      dotProduct y (osiiCanonicalFrequencyParticleBlock d k p j) := by
    simpa [dotProduct, Fin.sum_univ_succ] using hd
  change ¬ 0 ≤ dotProduct y (osiiCanonicalFrequencyParticleBlock d k p j) at hp
  apply hp
  rw [← hd']
  apply mul_nonneg hr.le
  change 0 ≤ osiiBoostWordCLE d (osiiDualBoostWord w)
    (fun nu => p (finProdFinEquiv (j, nu))) 0
  simpa only [osiiFlatBoostWordCLE_block] using ht

theorem tsupport_boostWord_subset (w : List (Fin d × Real))
    {K : Set (Fin (k * (d + 1)) -> Real)}
    (hw : ∀ p ∈ K, osiiFlatBoostWordCLE d k w p ∈ (osiiCanonicalFrequencyTemporalCylinder d k)ᶜ)
    (phi : SchwartzMap (Fin (k * (d + 1)) -> Real) Complex)
    (hphi : tsupport (phi : (Fin (k * (d + 1)) -> Real) -> Complex) ⊆ K) :
    tsupport (SchwartzMap.compCLMOfContinuousLinearEquiv Complex
      (osiiFlatBoostWordCLE d k w).symm phi : (Fin (k * (d + 1)) -> Real) -> Complex) ⊆
      (osiiCanonicalFrequencyTemporalCylinder d k)ᶜ := fun p hp => by
  have hpre := tsupport_comp_subset_preimage
    (phi : (Fin (k * (d + 1)) -> Real) -> Complex) (osiiFlatBoostWordCLE d k w).symm.continuous hp
  have h := hw _ (hphi hpre)
  rwa [ContinuousLinearEquiv.apply_symm_apply] at h

end PhysProof.Bridge
