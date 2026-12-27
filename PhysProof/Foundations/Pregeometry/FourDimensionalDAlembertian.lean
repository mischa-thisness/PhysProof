import PhysProof.Foundations.Pregeometry.FourDimensionalConeIntegral
import PhysProof.Foundations.Pregeometry.FourDimensionalNullLimit
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Util.AssertNoSorry

/-! Flat 3+1D only: the mean-field expression of the Benincasa–Dowker operator (layer integrals with coefficients 1, -9, 16, -8 over the full past cone) tends to `-∂t² + Δ` at the origin for every smooth compactly supported field. The link from Poisson sprinkling to this expression is not proved here. -/

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff

namespace PhysProof.Pregeometry.FourDimensionalLayer

def intervalVol4 (y : Mink4) : ℝ := Real.pi / 24 * (y.1 ^ 2 - ‖y.2‖ ^ 2) ^ 2

def flatMean4 (f : Mink4 → ℝ) (ρ : ℝ) : ℝ :=
  4 * √ρ / √6 * (-f 0 + ρ * ∫ y in pastCone4, f y * layerK4 (ρ * intervalVol4 y))

def secondDir (f : Mink4 → ℝ) (v : Mink4) : ℝ := fderiv ℝ (fun y => fderiv ℝ f y v) 0 v

def spaceDir (i : Fin 3) : Mink4 := (0, EuclideanSpace.single i 1)

def minkowskiBox4 (f : Mink4 → ℝ) : ℝ := -secondDir f (1, 0) + ∑ i : Fin 3, secondDir f (spaceDir i)

def along (v : Mink4) (f : Mink4 → ℝ) (y : Mink4) : ℝ := fderiv ℝ f y v

theorem contDiff_along (v : Mink4) {f : Mink4 → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (along v f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem dP_comp {f : Mink4 → ℝ} (hf : ContDiff ℝ ∞ f) (L : (ℝ × ℝ) →L[ℝ] Mink4) :
    dP (f ∘ L) = along (L (1, 0)) f ∘ L := by
  funext x
  have h := ((hf.differentiable (by simp)) (L x)).hasFDerivAt.comp x L.hasFDerivAt
  simp only [dP, h.fderiv]
  rfl

theorem dQ_comp {f : Mink4 → ℝ} (hf : ContDiff ℝ ∞ f) (L : (ℝ × ℝ) →L[ℝ] Mink4) :
    dQ (f ∘ L) = along (L (0, 1)) f ∘ L := by
  funext x
  have h := ((hf.differentiable (by simp)) (L x)).hasFDerivAt.comp x L.hasFDerivAt
  simp only [dQ, h.fderiv]
  rfl

theorem fderiv_apply_const {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G : Mink4 → Mink4 →L[ℝ] V} {y : Mink4} (hG : DifferentiableAt ℝ G y) (a b : Mink4) :
    fderiv ℝ (fun z => G z a) y b = fderiv ℝ G y b a := by
  have h := hG.hasFDerivAt.clm_apply (hasFDerivAt_const a y)
  rw [h.fderiv]
  simp

theorem along_along {f : Mink4 → ℝ} (hf : ContDiff ℝ ∞ f) (a b y : Mink4) :
    along b (along a f) y = fderiv ℝ (fderiv ℝ f) y b a :=
  fderiv_apply_const (((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) y) a b

theorem along_along_along {f : Mink4 → ℝ} (hf : ContDiff ℝ ∞ f) (a b c y : Mink4) :
    along c (along b (along a f)) y = fderiv ℝ (fderiv ℝ (fderiv ℝ f)) y c b a := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (m := ∞) (by simp)
  have h2 : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ f)) := h1.fderiv_right (m := ∞) (by simp)
  have hfun : along b (along a f) = fun z => fderiv ℝ (fderiv ℝ f) z b a :=
    funext fun z => along_along hf a b z
  rw [along, hfun, fderiv_apply_const
    (G := fun z => fderiv ℝ (fderiv ℝ f) z b)
    ((h2.clm_apply contDiff_const).differentiable (by simp) y) a c,
    fderiv_apply_const (h2.differentiable (by simp) y) b c]

theorem coneMap_left (ω : Space3) : coneMap ω (1, 0) = (-(1 / 2), (1 / 2 : ℝ) • ω) := by
  rw [coneMap_apply]
  norm_num

theorem coneMap_right (ω : Space3) : coneMap ω (0, 1) = (-(1 / 2), (-(1 / 2) : ℝ) • ω) := by
  rw [coneMap_apply]
  norm_num

theorem norm_coneMap_left_le (ω : Dir3) : ‖coneMap ω (1, 0)‖ ≤ 1 := by
  have hω : ‖(ω : Space3)‖ = 1 := by simpa using ω.property
  rw [coneMap_left, Prod.norm_def, norm_smul, hω]
  norm_num

theorem norm_coneMap_right_le (ω : Dir3) : ‖coneMap ω (0, 1)‖ ≤ 1 := by
  have hω : ‖(ω : Space3)‖ = 1 := by simpa using ω.property
  rw [coneMap_right, Prod.norm_def, norm_smul, hω]
  norm_num

theorem exists_third_bound {f : Mink4 → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ C : ℝ, ∀ a b c y : Mink4, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ‖c‖ ≤ 1 →
      |along c (along b (along a f)) y| ≤ C := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (m := ∞) (by simp)
  have h2 : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ f)) := h1.fderiv_right (m := ∞) (by simp)
  have h3 : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) := h2.fderiv_right (m := ∞) (by simp)
  obtain ⟨C, hC⟩ := h3.continuous.bounded_above_of_compact_support
    (((hc.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ))
  refine ⟨C, fun a b c y ha hb hcc => ?_⟩
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC y)
  rw [along_along_along hf, ← Real.norm_eq_abs]
  have s1 := (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) y).le_of_opNorm_le_of_le (hC y) hcc
  have s2 := (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) y c).le_of_opNorm_le_of_le s1 hb
  have s3 := (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) y c b).le_of_opNorm_le_of_le s2 ha
  simpa using s3

theorem exists_cone_radius {f : Mink4 → ℝ} (hc : HasCompactSupport f) :
    ∃ R : ℝ, 0 < R ∧ ∀ ω : Dir3, VanishBeyond R (f ∘ coneMap ω) := by
  obtain ⟨r, hr⟩ := hc.isCompact.isBounded.subset_closedBall 0
  refine ⟨2 * |r| + 2, by positivity, fun ω p q hp hq hor => ?_⟩
  have hnot : coneMap ω (p, q) ∉ tsupport f := fun hmem => by
    have h1 := hr hmem
    rw [mem_closedBall_zero_iff, coneMap_apply, Prod.norm_def] at h1
    have h2 := (le_max_left _ _).trans h1
    simp only [Real.norm_eq_abs] at h2
    have h3 := (abs_le.1 h2).1
    have h4 := le_abs_self r
    rcases hor with h | h <;> linarith
  have hev := notMem_tsupport_iff_eventuallyEq.1 hnot
  exact ((coneMap ω).continuous.tendsto (p, q)).eventually hev

def dirLimit (f : Mink4 → ℝ) (ω : Dir3) : ℝ :=
  2 * dQ (dQ (f ∘ coneMap ω)) (0, 0) + 2 * dP (dP (f ∘ coneMap ω)) (0, 0) -
    8 * dP (dQ (f ∘ coneMap ω)) (0, 0)

theorem spatial_decomp (x : Space3) :
    ((0 : ℝ), x) = x 0 • spaceDir 0 + x 1 • spaceDir 1 + x 2 • spaceDir 2 := by
  refine Prod.ext (by simp [spaceDir]) ?_
  ext k
  fin_cases k <;> simp [spaceDir]

theorem dirLimit_eq {f : Mink4 → ℝ} (hf : ContDiff ℝ ∞ f) (ω : Dir3) :
    dirLimit f ω = -secondDir f (1, 0) + 3 * ∑ i : Fin 3, ∑ j : Fin 3,
      (ω : Space3) i * (ω : Space3) j *
        fderiv ℝ (fderiv ℝ f) 0 (spaceDir i) (spaceDir j) := by
  set B := fderiv ℝ (fderiv ℝ f) (0 : Mink4) with hB
  have hz : coneMap (ω : Space3) (0, 0) = 0 := (coneMap (ω : Space3)).map_zero
  have hT : secondDir f (1, 0) = B (1, 0) (1, 0) := along_along hf (1, 0) (1, 0) 0
  have hsymm : ∀ v w : Mink4, B v w = B w v := fun v w =>
    (hf.contDiffAt (x := (0 : Mink4))).isSymmSndFDerivAt (by simp) v w
  have ha : coneMap (ω : Space3) (1, 0) =
      (-(1 / 2) : ℝ) • ((1, 0) : Mink4) + (1 / 2 : ℝ) • ((0, (ω : Space3)) : Mink4) := by
    rw [coneMap_left]
    ext <;> simp
  have hb : coneMap (ω : Space3) (0, 1) =
      (-(1 / 2) : ℝ) • ((1, 0) : Mink4) + (-(1 / 2) : ℝ) • ((0, (ω : Space3)) : Mink4) := by
    rw [coneMap_right]
    ext <;> simp
  have hW : B (0, (ω : Space3)) (0, (ω : Space3)) = ∑ i : Fin 3, ∑ j : Fin 3,
      (ω : Space3) i * (ω : Space3) j * B (spaceDir i) (spaceDir j) := by
    rw [spatial_decomp (ω : Space3)]
    simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, Fin.sum_univ_three]
    ring
  rw [← hW, hT, dirLimit, dQ_comp hf, dP_comp hf, dQ_comp (contDiff_along _ hf),
    dP_comp (contDiff_along _ hf), dP_comp (contDiff_along _ hf)]
  simp only [Function.comp_apply, hz, along_along hf, ← hB, ha, hb, map_add, map_smul,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [hsymm (0, (ω : Space3)) (1, 0)]
  ring

theorem integral_dirLimit {f : Mink4 → ℝ} (hf : ContDiff ℝ ∞ f) :
    (∫ ω, dirLimit f ω ∂dirLaw) = 4 * Real.pi * minkowskiBox4 f := by
  have hterm : ∀ i j : Fin 3, Integrable (fun ω : Dir3 => (ω : Space3) i * (ω : Space3) j *
      fderiv ℝ (fderiv ℝ f) 0 (spaceDir i) (spaceDir j)) dirLaw := fun i j =>
    integrable_dir (by fun_prop)
  have hmom : ∀ i j : Fin 3, (∫ ω : Dir3, (ω : Space3) i * (ω : Space3) j *
      fderiv ℝ (fderiv ℝ f) 0 (spaceDir i) (spaceDir j) ∂dirLaw) =
      dirMoment i j * fderiv ℝ (fderiv ℝ f) 0 (spaceDir i) (spaceDir j) := fun i j =>
    integral_mul_const _ _
  have hs : ∀ i : Fin 3, secondDir f (spaceDir i) =
      fderiv ℝ (fderiv ℝ f) 0 (spaceDir i) (spaceDir i) := fun i =>
    along_along hf (spaceDir i) (spaceDir i) 0
  have hin : ∀ i : Fin 3, (∫ ω : Dir3, ∑ j : Fin 3, (ω : Space3) i * (ω : Space3) j *
      fderiv ℝ (fderiv ℝ f) 0 (spaceDir i) (spaceDir j) ∂dirLaw) =
      4 * Real.pi / 3 * secondDir f (spaceDir i) := fun i => by
    rw [integral_finsetSum _ fun j _ => hterm i j]
    simp only [hmom]
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [dirMoment_offDiag hj.symm, zero_mul])
      (fun h => (h (Finset.mem_univ i)).elim), dirMoment_self, hs]
  simp only [dirLimit_eq hf]
  rw [integral_add (integrable_const _) ((integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => hterm i j).const_mul 3), integral_const, integral_const_mul,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hterm i j]
  simp only [hin]
  rw [← Finset.mul_sum, dirLaw_real_univ, minkowskiBox4, smul_eq_mul]
  ring

theorem flatMean4_eq {f : Mink4 → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) {R : ℝ}
    (hR : 0 < R) (hz : ∀ ω : Dir3, VanishBeyond R (f ∘ coneMap ω)) {N : ℝ} (hN : 0 < N) :
    flatMean4 f (24 / Real.pi * N ^ 2) =
      1 / (4 * Real.pi) * ∫ ω : Dir3, 8 / √Real.pi * (N * nullMean (f ∘ coneMap ω) R N) ∂dirLaw := by
  have hπ := Real.pi_pos
  have hpt : ∀ y : Mink4, layerK4 (24 / Real.pi * N ^ 2 * intervalVol4 y) =
      nullK (N * (y.1 ^ 2 - ‖y.2‖ ^ 2)) := fun y => by
    rw [nullK, intervalVol4]
    congr 1
    field_simp
  have hFc : Continuous fun y : Mink4 => f y * nullK (N * (y.1 ^ 2 - ‖y.2‖ ^ 2)) :=
    hf.continuous.mul (continuous_nullK.comp (by fun_prop))
  have hval : ∀ (ω : Dir3) (p q : ℝ), nullK (N * ((coneMap ω (p, q)).1 ^ 2 -
      ‖(coneMap ω (p, q)).2‖ ^ 2)) = nullK (N * p * q) := fun ω p q => by
    have hω : ‖(ω : Space3)‖ = 1 := by simpa using ω.property
    rw [coneMap_apply]
    dsimp only
    rw [norm_smul, hω, mul_one, Real.norm_eq_abs, sq_abs]
    congr 1
    ring
  have hcone := cone_integral hFc hc.mul_right hR.le fun ω p q hp hq hor => by
    have h0 := (hz ω).eq_zero hp hq hor
    simp only [Function.comp_apply] at h0
    rw [h0, zero_mul]
  simp only [hval] at hcone
  have hQ : Continuous fun ω : Dir3 => ∫ p in (0 : ℝ)..R, ∫ q in (0 : ℝ)..R,
      (p - q) ^ 2 * (f (coneMap ω (p, q)) * nullK (N * p * q)) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 R
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (z : Dir3 × ℝ) q => (z.2 - q) ^ 2 *
        (f (coneMap z.1 (z.2, q)) * nullK (N * z.2 * q))) ?_ 0 R
    change Continuous fun z : (Dir3 × ℝ) × ℝ => (z.1.2 - z.2) ^ 2 *
      (f (-(1 / 2) * (z.1.2 + z.2), (1 / 2 * (z.1.2 - z.2)) • (z.1.1 : Space3)) *
        nullK (N * z.1.2 * z.2))
    exact (by fun_prop : Continuous fun z : (Dir3 × ℝ) × ℝ => (z.1.2 - z.2) ^ 2).mul
      ((hf.continuous.comp (by fun_prop)).mul (continuous_nullK.comp (by fun_prop)))
  have hmean : ∀ ω : Dir3, 8 / √Real.pi * (N * nullMean (f ∘ coneMap ω) R N) =
      -(8 / √Real.pi * N * f 0) + 48 / √Real.pi * N ^ 3 * ∫ p in (0 : ℝ)..R, ∫ q in (0 : ℝ)..R,
        (p - q) ^ 2 * (f (coneMap ω (p, q)) * nullK (N * p * q)) := fun ω => by
    have hzero : coneMap (ω : Space3) (0, 0) = 0 := (coneMap (ω : Space3)).map_zero
    simp only [nullMean, Function.comp_apply, hzero, mul_assoc]
    ring
  simp only [hmean]
  rw [integral_add (integrable_const _) ((integrable_dir hQ).const_mul _), integral_const,
    integral_const_mul, dirLaw_real_univ, flatMean4]
  simp only [hpt]
  rw [hcone]
  have hs : 4 * √(24 / Real.pi * N ^ 2) / √6 = 8 / √Real.pi * N := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hN.le, Real.sqrt_div (by norm_num),
      show (24 : ℝ) = 2 ^ 2 * 6 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
    have h6 : √(6 : ℝ) ≠ 0 := by positivity
    have hp : √Real.pi ≠ 0 := by positivity
    field_simp
    ring
  rw [hs, smul_eq_mul]
  have hp : √Real.pi ≠ 0 := by positivity
  field_simp
  ring

theorem tendsto_flatMean4 {f : Mink4 → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Tendsto (flatMean4 f) atTop (𝓝 (minkowskiBox4 f)) := by
  have hπ := Real.pi_pos
  obtain ⟨R, hR, hz⟩ := exists_cone_radius hc
  obtain ⟨C, hC⟩ := exists_third_bound hf hc
  have hsm : ∀ ω : Dir3, ContDiff ℝ ∞ (f ∘ coneMap ω) := fun ω =>
    hf.comp (coneMap (ω : Space3)).contDiff
  have hmeas : ∀ N : ℝ, Continuous fun ω : Dir3 =>
      8 / √Real.pi * (N * nullMean (f ∘ coneMap ω) R N) := fun N => by
    have hQ : Continuous fun ω : Dir3 => ∫ p in (0 : ℝ)..R, ∫ q in (0 : ℝ)..R,
        (p - q) ^ 2 * f (coneMap ω (p, q)) * nullK (N * p * q) := by
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 R
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (z : Dir3 × ℝ) q => (z.2 - q) ^ 2 *
          f (coneMap z.1 (z.2, q)) * nullK (N * z.2 * q)) ?_ 0 R
      change Continuous fun z : (Dir3 × ℝ) × ℝ => (z.1.2 - z.2) ^ 2 *
        f (-(1 / 2) * (z.1.2 + z.2), (1 / 2 * (z.1.2 - z.2)) • (z.1.1 : Space3)) *
          nullK (N * z.1.2 * z.2)
      exact ((by fun_prop : Continuous fun z : (Dir3 × ℝ) × ℝ => (z.1.2 - z.2) ^ 2).mul
        (hf.continuous.comp (by fun_prop))).mul (continuous_nullK.comp (by fun_prop))
    have hzero : ∀ ω : Dir3, coneMap (ω : Space3) (0, 0) = 0 := fun ω =>
      (coneMap (ω : Space3)).map_zero
    simp only [nullMean, Function.comp_apply, hzero]
    fun_prop
  have hdir : Tendsto (fun N : ℝ => ∫ ω : Dir3,
      8 / √Real.pi * (N * nullMean (f ∘ coneMap ω) R N) ∂dirLaw) atTop
      (𝓝 (∫ ω, dirLimit f ω ∂dirLaw)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ => 8 / √Real.pi * (3 / 2 * √Real.pi * C * R)) ?_ ?_ (integrable_const _) ?_
    · exact Eventually.of_forall fun N => (hmeas N).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
      refine Eventually.of_forall fun ω => ?_
      have ha := norm_coneMap_left_le ω
      have hb := norm_coneMap_right_le ω
      have h := abs_mul_nullMean_le (hsm ω) hR.le hN (hz ω) (B := C)
        (fun p q _ _ _ _ => by
          rw [dQ_comp hf, dP_comp (contDiff_along _ hf),
            dQ_comp (contDiff_along _ (contDiff_along _ hf))]
          exact hC _ _ _ _ hb ha hb)
        (fun p q _ _ _ _ => by
          rw [dQ_comp hf, dQ_comp (contDiff_along _ hf),
            dQ_comp (contDiff_along _ (contDiff_along _ hf))]
          exact hC _ _ _ _ hb hb hb)
        (fun p q _ _ _ _ => by
          rw [dP_comp hf, dP_comp (contDiff_along _ hf),
            dP_comp (contDiff_along _ (contDiff_along _ hf))]
          exact hC _ _ _ _ ha ha ha)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 8 / √Real.pi)]
      exact mul_le_mul_of_nonneg_left h (by positivity)
    · exact Eventually.of_forall fun ω => tendsto_nullMean (hsm ω) hR (hz ω)
  have hlim : Tendsto (fun N : ℝ => flatMean4 f (24 / Real.pi * N ^ 2)) atTop
      (𝓝 (minkowskiBox4 f)) := by
    have h := hdir.const_mul (1 / (4 * Real.pi))
    rw [integral_dirLimit hf] at h
    have hv : 1 / (4 * Real.pi) * (4 * Real.pi * minkowskiBox4 f) = minkowskiBox4 f := by
      field_simp
    rw [hv] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
    exact (flatMean4_eq hf hc hR hz hN).symm
  have hscale : Tendsto (fun ρ : ℝ => √(Real.pi / 24 * ρ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_id.const_mul_atTop (by positivity))
  refine (hlim.comp hscale).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with ρ hρ
  simp only [Function.comp_apply]
  rw [Real.sq_sqrt (by positivity)]
  congr 1
  field_simp

end PhysProof.Pregeometry.FourDimensionalLayer

assert_no_sorry PhysProof.Pregeometry.FourDimensionalLayer.tendsto_flatMean4
