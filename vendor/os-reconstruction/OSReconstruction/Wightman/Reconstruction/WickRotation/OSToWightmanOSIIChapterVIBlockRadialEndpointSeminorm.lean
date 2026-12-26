/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
module

public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIBlockRadialPositiveSource

@[expose] public section

noncomputable section

open Complex Metric Set
open scoped Classical

namespace OSReconstruction

def osiiStep4ComplexBlockRadialGJointRealSlice
    (q : Nat) (rho : Real)
    (p : (Fin q -> Real) × (Fin q -> Real)) : Complex :=
  osiiStep4ComplexBlockRadialG q rho
    (osiiStep4ComplexOfRealImag p.1 p.2)

theorem osiiStep4ComplexBlockRadialGJointRealSlice_contDiff
    (q : Nat) {rho : Real} (hrho : 0 < rho) :
    ContDiff Real (⊤ : ℕ∞)
      (osiiStep4ComplexBlockRadialGJointRealSlice q rho) := by
  have harg : ContDiff Real (⊤ : ℕ∞)
      (fun p : (Fin q -> Real) × (Fin q -> Real) =>
        osiiStep4ComplexOfRealImag p.1 p.2) := by
    rw [contDiff_pi]
    intro a
    have hreReal : ContDiff Real (⊤ : ℕ∞)
        (fun p : (Fin q -> Real) × (Fin q -> Real) => p.1 a) := by
      fun_prop
    have hre : ContDiff Real (⊤ : ℕ∞)
        (fun p : (Fin q -> Real) × (Fin q -> Real) =>
          (p.1 a : Complex)) := by
      exact Complex.ofRealCLM.contDiff.comp hreReal
    have himReal : ContDiff Real (⊤ : ℕ∞)
        (fun p : (Fin q -> Real) × (Fin q -> Real) => p.2 a) := by
      fun_prop
    have him : ContDiff Real (⊤ : ℕ∞)
        (fun p : (Fin q -> Real) × (Fin q -> Real) =>
          (p.2 a : Complex) * I) := by
      exact (Complex.ofRealCLM.contDiff.comp himReal).mul contDiff_const
    simpa only [osiiStep4ComplexOfRealImag] using hre.add him
  exact Complex.ofRealCLM.contDiff.comp
    ((osiiStep4ComplexBlockRadialG_contDiff q hrho).comp harg)

theorem
    osiiStep4ComplexBlockRadialGJointRealSlice_support_subset_closedBall
    (q : Nat) {rho : Real} (hrho : 0 < rho) :
    Function.support
        (osiiStep4ComplexBlockRadialGJointRealSlice q rho) <=
      Metric.closedBall
        (0 : (Fin q -> Real) × (Fin q -> Real)) (rho / 8) := by
  intro p hp
  let z : Fin q -> Complex := osiiStep4ComplexOfRealImag p.1 p.2
  have hz : z ∈ Function.support (osiiStep4ComplexBlockRadialG q rho) := by
    simpa [osiiStep4ComplexBlockRadialGJointRealSlice, z,
      Function.mem_support] using hp
  have hzball := osiiStep4ComplexBlockRadialG_support_subset q hrho hz
  have hfull :
      norm (osiiStep4ComplexBlockToEuclideanCLE q z) < rho / 8 := by
    simpa [osiiStep4ComplexBlockBall] using hzball
  have hreal : norm p.1 <= rho / 8 := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro a
    calc
      norm (p.1 a) = abs (z a).re := by
        simp [z, osiiStep4ComplexOfRealImag, Real.norm_eq_abs]
      _ <= norm (z a) := Complex.abs_re_le_norm _
      _ <= norm (osiiStep4ComplexBlockToEuclideanCLE q z) := by
        simpa using
          PiLp.norm_apply_le (osiiStep4ComplexBlockToEuclideanCLE q z) a
      _ <= rho / 8 := hfull.le
  have himag : norm p.2 <= rho / 8 := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro a
    calc
      norm (p.2 a) = abs (z a).im := by
        simp [z, osiiStep4ComplexOfRealImag, Real.norm_eq_abs]
      _ <= norm (z a) := Complex.abs_im_le_norm _
      _ <= norm (osiiStep4ComplexBlockToEuclideanCLE q z) := by
        simpa using
          PiLp.norm_apply_le (osiiStep4ComplexBlockToEuclideanCLE q z) a
      _ <= rho / 8 := hfull.le
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
  exact max_le hreal himag

theorem
    osiiStep4ComplexBlockRadialGJointRealSlice_hasCompactSupport
    (q : Nat) {rho : Real} (hrho : 0 < rho) :
    HasCompactSupport
      (osiiStep4ComplexBlockRadialGJointRealSlice q rho) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall
      (0 : (Fin q -> Real) × (Fin q -> Real)) (rho / 8))
  exact
    osiiStep4ComplexBlockRadialGJointRealSlice_support_subset_closedBall
      q hrho

/-- The normalized block bump, jointly in its real and imaginary blocks, as a
Schwartz test. -/
noncomputable def osiiStep4ComplexBlockRadialGJointRealSchwartz
    (q : Nat) {rho : Real} (hrho : 0 < rho) :
    SchwartzMap ((Fin q -> Real) × (Fin q -> Real)) Complex :=
  (osiiStep4ComplexBlockRadialGJointRealSlice_hasCompactSupport
      q hrho).toSchwartzMap
    (osiiStep4ComplexBlockRadialGJointRealSlice_contDiff q hrho)

@[simp] theorem osiiStep4ComplexBlockRadialGJointRealSchwartz_apply
    (q : Nat) {rho : Real} (hrho : 0 < rho)
    (x imag : Fin q -> Real) :
    osiiStep4ComplexBlockRadialGJointRealSchwartz q hrho (x, imag) =
      osiiStep4ComplexBlockRadialG q rho
        (osiiStep4ComplexOfRealImag x imag) := by
  rfl

/-- Translating the endpoint bump costs a polynomial power in its real
center, with no change to the inverse-radius exponent. -/
theorem osiiStep4CenteredComplexBlockRadialGRealSchwartz_seminorm_le
    (q : Nat) {rho : Real} (hrho : 0 < rho)
    (p l : Nat) (center imag : Fin q -> Real) :
    SchwartzMap.seminorm Real p l
        (osiiStep4CenteredComplexBlockRadialGRealSchwartz
          q hrho center imag) <=
      2 ^ (p - 1) *
        (SchwartzMap.seminorm Real p l
            (osiiStep4ComplexBlockRadialGRealSchwartz q hrho imag) +
          SchwartzMap.seminorm Real 0 l
            (osiiStep4ComplexBlockRadialGRealSchwartz q hrho imag)) *
        (1 + norm center) ^ p := by
  let G : SchwartzMap (Fin q -> Real) Complex :=
    osiiStep4ComplexBlockRadialGRealSchwartz q hrho imag
  rw [show
      osiiStep4CenteredComplexBlockRadialGRealSchwartz
          q hrho center imag = SCV.translateSchwartz (-center) G by
      rfl]
  refine SchwartzMap.seminorm_le_bound Real p l
    (SCV.translateSchwartz (-center) G) (by positivity) ?_
  intro x
  have hcoe :
      (⇑(SCV.translateSchwartz (-center) G) : (Fin q -> Real) -> Complex) =
        fun z => G (z + (-center)) := by
    rfl
  rw [hcoe, iteratedFDeriv_comp_add_right]
  have hnorm_x : norm x <= norm (x + (-center)) + norm center := by
    calc
      norm x = norm ((x + (-center)) - (-center)) := by simp
      _ <= norm (x + (-center)) + norm (-center) := norm_sub_le _ _
      _ = norm (x + (-center)) + norm center := by rw [norm_neg]
  have hp :
      norm (x + (-center)) ^ p *
          norm (iteratedFDeriv Real l (⇑G) (x + (-center))) <=
        SchwartzMap.seminorm Real p l G :=
    SchwartzMap.le_seminorm Real p l G (x + (-center))
  have h0 :
      norm (iteratedFDeriv Real l (⇑G) (x + (-center))) <=
        SchwartzMap.seminorm Real 0 l G := by
    simpa using SchwartzMap.le_seminorm Real 0 l G (x + (-center))
  have hbase : 1 <= 1 + norm center := by
    linarith [norm_nonneg center]
  have hconstants :
      SchwartzMap.seminorm Real p l G +
          norm center ^ p * SchwartzMap.seminorm Real 0 l G <=
        (1 + norm center) ^ p *
          (SchwartzMap.seminorm Real p l G +
            SchwartzMap.seminorm Real 0 l G) := by
    rw [mul_add]
    apply add_le_add
    · exact le_mul_of_one_le_left
        (apply_nonneg (SchwartzMap.seminorm Real p l) G)
        (one_le_pow₀ hbase)
    · exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg center)
          (le_add_of_nonneg_left zero_le_one) p)
        (apply_nonneg (SchwartzMap.seminorm Real 0 l) G)
  calc
    norm x ^ p *
        norm (iteratedFDeriv Real l (⇑G) (x + (-center))) <=
      (norm (x + (-center)) + norm center) ^ p *
        norm (iteratedFDeriv Real l (⇑G) (x + (-center))) := by
      gcongr
    _ <=
      (2 ^ (p - 1) *
          (norm (x + (-center)) ^ p + norm center ^ p)) *
        norm (iteratedFDeriv Real l (⇑G) (x + (-center))) := by
      gcongr
      exact add_pow_le (norm_nonneg _) (norm_nonneg _) p
    _ =
      2 ^ (p - 1) *
        (norm (x + (-center)) ^ p *
            norm (iteratedFDeriv Real l (⇑G) (x + (-center))) +
          norm center ^ p *
            norm (iteratedFDeriv Real l (⇑G) (x + (-center)))) := by
      ring
    _ <=
      2 ^ (p - 1) *
        (SchwartzMap.seminorm Real p l G +
          norm center ^ p * SchwartzMap.seminorm Real 0 l G) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add hp
          (mul_le_mul_of_nonneg_left h0
            (pow_nonneg (norm_nonneg center) p)))
        (by positivity)
    _ <=
      2 ^ (p - 1) *
        ((1 + norm center) ^ p *
          (SchwartzMap.seminorm Real p l G +
            SchwartzMap.seminorm Real 0 l G)) := by
      exact mul_le_mul_of_nonneg_left hconstants (by positivity)
    _ =
      2 ^ (p - 1) *
        (SchwartzMap.seminorm Real p l
            (osiiStep4ComplexBlockRadialGRealSchwartz q hrho imag) +
          SchwartzMap.seminorm Real 0 l
            (osiiStep4ComplexBlockRadialGRealSchwartz q hrho imag)) *
        (1 + norm center) ^ p := by
      dsimp only [G]
      ring

end OSReconstruction
