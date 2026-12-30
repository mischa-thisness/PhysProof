import PhysProof.Linter
import PhysProof.Physics.Gravity.CurvedNullToTensor
import PhysProof.Util.AssertPureKernel
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Util.AssertNoSorry

/-! Linearized Gravitational Waves — Harmonic-gauge wave equation and TT modes from GR. -/

noncomputable section

open Set Filter Topology Matrix
open PhysProof.CoordinateCurvature
open PhysProof.CurvedNullToTensor
open scoped ContDiff

namespace PhysProof.LinearizedGravitationalWaves

section LinearizationCore

def perturbedMetric (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (ε : ℝ)
    (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  minkowskiMat + ε • h x

def einsteinMatrix (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ricciMatrix g x - (scalarCurvature g x / 2) • g x

def loweredRiemann (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (a b c d : Fin 4)
    (x : Fin 4 → ℝ) : ℝ :=
  ∑ e : Fin 4, g x a e * riemann g e b c d x

def metricDerivComb (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (e b c : Fin 4)
    (x : Fin 4 → ℝ) : ℝ :=
  pd b (fun y => h y c e) x + pd c (fun y => h y b e) x - pd e (fun y => h y b c) x

def linChristoffel (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (a b c : Fin 4)
    (x : Fin 4 → ℝ) : ℝ :=
  1 / 2 * ∑ e : Fin 4, minkowskiMat a e * metricDerivComb h e b c x

def linRiemann (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (a b c d : Fin 4)
    (x : Fin 4 → ℝ) : ℝ :=
  pd c (linChristoffel h a d b) x - pd d (linChristoffel h a c b) x

def linRicci (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (b d : Fin 4)
    (x : Fin 4 → ℝ) : ℝ :=
  ∑ a : Fin 4, linRiemann h a b a d x

def linScalarCurvature (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (x : Fin 4 → ℝ) : ℝ :=
  ∑ b : Fin 4, ∑ d : Fin 4, minkowskiMat b d * linRicci h b d x

def linEinstein (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (b d : Fin 4)
    (x : Fin 4 → ℝ) : ℝ :=
  linRicci h b d x - (linScalarCurvature h x / 2) * minkowskiMat b d

def flatDalembertian (f : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  ∑ a : Fin 4, minkowskiMat a a * pd a (pd a f) x

def metricTraceFlat (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) : ℝ :=
  ∑ a : Fin 4, ∑ b : Fin 4, minkowskiMat a b * h x a b

def traceReversed (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  h x - (1 / 2 * metricTraceFlat h x) • minkowskiMat

def lorenzDiv (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (d : Fin 4)
    (x : Fin 4 → ℝ) : ℝ :=
  ∑ a : Fin 4, ∑ ρ : Fin 4, minkowskiMat a ρ * pd ρ (fun y => traceReversed h y a d) x

theorem minkowskiMat_inv_four : (minkowskiMat (d := 4))⁻¹ = minkowskiMat :=
  Matrix.inv_eq_right_inv minkowskiMat_mul_self

theorem minkowskiMat_det_four : (minkowskiMat (d := 4)).det = -1 := by
  have hdiag : minkowskiMat (d := 4) =
      Matrix.diagonal (fun i : Fin 4 => if i = 0 then (-1 : ℝ) else 1) := by
    ext i j
    simp only [minkowskiMat, Matrix.of_apply, minkowskiDiag, Matrix.diagonal_apply]
  rw [hdiag, Matrix.det_diagonal]
  simp

theorem minkowskiMat_diag_mul (a : Fin 4) :
    minkowskiMat (d := 4) a a * minkowskiMat (d := 4) a a = 1 := by
  fin_cases a <;> simp [minkowskiMat, minkowskiDiag]

theorem minkowskiMat_offdiag {a b : Fin 4} (hab : a ≠ b) :
    minkowskiMat (d := 4) a b = 0 := by
  simp [minkowskiMat, minkowskiDiag, hab]

theorem hasDerivAt_mul_continuousAt_zero {F : ℝ → ℝ} (hF : ContinuousAt F 0) :
    HasDerivAt (fun ε => ε * F ε) (F 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have heq : (fun t : ℝ => t⁻¹ • ((0 + t) * F (0 + t) - 0 * F 0)) =ᶠ[𝓝[≠] 0] F := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht
    rw [zero_add, smul_eq_mul, zero_mul, sub_zero, ← mul_assoc, inv_mul_cancel₀ ht, one_mul]
  exact (hF.tendsto.mono_left nhdsWithin_le_nhds).congr' heq.symm

theorem hasDerivAt_sq_mul_continuousAt_zero {G : ℝ → ℝ} (hG : ContinuousAt G 0) :
    HasDerivAt (fun ε => ε ^ 2 * G ε) 0 0 := by
  have h : (fun ε : ℝ => ε ^ 2 * G ε) = fun ε => ε * (ε * G ε) := by
    ext ε; ring
  have hcont : ContinuousAt (fun ε : ℝ => ε * G ε) 0 := continuousAt_id.fun_mul hG
  rw [h]
  simpa only [zero_mul] using hasDerivAt_mul_continuousAt_zero hcont

theorem continuousAt_sum_fin4 {F : Fin 4 → ℝ → ℝ} (hF : ∀ i : Fin 4, ContinuousAt (F i) 0) :
    ContinuousAt (fun ε => ∑ i : Fin 4, F i ε) 0 := by
  simp only [Fin.sum_univ_four]
  exact (((hF 0).fun_add (hF 1)).fun_add (hF 2)).fun_add (hF 3)

theorem hasDerivAt_continuous_mul_zero {u v : ℝ → ℝ} {v' : ℝ}
    (hu : ContinuousAt u 0) (hv0 : v 0 = 0) (hv : HasDerivAt v v' 0) :
    HasDerivAt (fun ε => u ε * v ε) (u 0 * v') 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hv ⊢
  have hmul := (hu.tendsto.mono_left nhdsWithin_le_nhds).mul hv
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  simp only [zero_add, smul_eq_mul, hv0, mul_zero, sub_zero]
  ring

theorem hasDerivAt_real_sub {f g : ℝ → ℝ} {f' g' : ℝ}
    (hf : HasDerivAt f f' 0) (hg : HasDerivAt g g' 0) :
    HasDerivAt (fun ε => f ε - g ε) (f' - g') 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf hg ⊢
  have hsub := hf.sub hg
  refine hsub.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  simp only [smul_eq_mul]
  ring

theorem hasDerivAt_real_div_two {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' 0) :
    HasDerivAt (fun ε => f ε / 2) (f' / 2) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
  have hd := hf.div_const (2 : ℝ)
  refine hd.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  simp only [smul_eq_mul]
  ring

theorem hasDerivAt_sub_half_mul {R S g : ℝ → ℝ} {R' S' : ℝ}
    (hR : HasDerivAt R R' 0) (hS : HasDerivAt S S' 0) (hS0 : S 0 = 0)
    (hg : ContinuousAt g 0) :
    HasDerivAt (fun ε => R ε - (S ε / 2) * g ε) (R' - (S' / 2) * g 0) 0 := by
  have hS2 : HasDerivAt (fun ε => S ε / 2) (S' / 2) 0 := hasDerivAt_real_div_two hS
  have hS20 : S 0 / 2 = 0 := by rw [hS0, zero_div]
  have hprod := hasDerivAt_continuous_mul_zero hg hS20 hS2
  have hprod' : HasDerivAt (fun ε => (S ε / 2) * g ε) ((S' / 2) * g 0) 0 := by
    have heq : (fun ε => (S ε / 2) * g ε) = fun ε => g ε * (S ε / 2) :=
      funext fun ε => mul_comm _ _
    rw [heq, mul_comm (S' / 2) (g 0)]
    exact hprod
  exact hasDerivAt_real_sub hR hprod'

theorem einsteinMatrix_apply (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (x : Fin 4 → ℝ) (b d : Fin 4) :
    einsteinMatrix g x b d = ricci g b d x - (scalarCurvature g x / 2) * g x b d := rfl

theorem continuous_matrix_det_four :
    Continuous (fun M : Matrix (Fin 4) (Fin 4) ℝ => M.det) := by
  have hdet : (fun N : Matrix (Fin 4) (Fin 4) ℝ => N.det) =
      fun N => ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin 4, N (σ i) i := by
    ext N
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  fun_prop

theorem continuous_perturbed_matrix (M : Matrix (Fin 4) (Fin 4) ℝ) :
    Continuous (fun ε : ℝ => minkowskiMat + ε • M) :=
  continuous_const.add (continuous_id.smul continuous_const)

theorem continuousAt_perturbed_inv (M : Matrix (Fin 4) (Fin 4) ℝ) (a b : Fin 4) :
    ContinuousAt (fun ε : ℝ => (minkowskiMat (d := 4) + ε • M)⁻¹ a b) 0 := by
  have hdet_cont : Continuous (fun ε : ℝ => (minkowskiMat (d := 4) + ε • M).det) :=
    continuous_matrix_det_four.comp (continuous_perturbed_matrix M)
  have hdet0 : (minkowskiMat (d := 4) + (0 : ℝ) • M).det ≠ 0 := by
    rw [zero_smul, add_zero, minkowskiMat_det_four]
    norm_num
  have hadj_cont : Continuous (fun ε : ℝ => (minkowskiMat (d := 4) + ε • M).adjugate a b) := by
    have heq : (fun ε : ℝ => (minkowskiMat (d := 4) + ε • M).adjugate a b) =
        fun ε => ((minkowskiMat (d := 4) + ε • M).updateRow b (Pi.single a 1)).det := by
      ext ε; simp [Matrix.adjugate_apply]
    rw [heq]
    refine continuous_matrix_det_four.comp ?_
    refine continuous_pi fun i => continuous_pi fun j => ?_
    by_cases hib : i = b
    · subst hib
      simp only [Matrix.updateRow_self]
      exact continuous_const
    · simp only [Matrix.updateRow_ne hib]
      exact continuous_const.add (continuous_id.mul continuous_const)
  have hinv_eq : (fun ε : ℝ => (minkowskiMat (d := 4) + ε • M)⁻¹ a b) =
      fun ε => ((minkowskiMat (d := 4) + ε • M).det)⁻¹ *
        (minkowskiMat (d := 4) + ε • M).adjugate a b := by
    ext ε
    rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  rw [hinv_eq]
  exact (hdet_cont.continuousAt.inv₀ hdet0).mul hadj_cont.continuousAt

theorem eventually_perturbed_det_ne_zero (M : Matrix (Fin 4) (Fin 4) ℝ) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), (minkowskiMat + ε • M).det ≠ 0 := by
  have hdet_cont : Continuous (fun ε : ℝ => (minkowskiMat + ε • M).det) :=
    continuous_matrix_det_four.comp (continuous_perturbed_matrix M)
  have hdet0 : (minkowskiMat + (0 : ℝ) • M).det ≠ 0 := by
    rw [zero_smul, add_zero, minkowskiMat_det_four]
    norm_num
  exact hdet_cont.continuousAt.eventually_ne hdet0

theorem pd_perturbedMetric {U : Set (Fin 4 → ℝ)}
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hU : IsOpen U) (hh : Smooth U h) {x : Fin 4 → ℝ} (hx : x ∈ U)
    (ε : ℝ) (c a b : Fin 4) :
    pd c (fun y => perturbedMetric h ε y a b) x = ε * pd c (fun y => h y a b) x := by
  have hd := hh.apply_differentiableAt hU hx a b
  change pd c (fun y => minkowskiMat a b + ε * h y a b) x = _
  rw [pd_add (differentiableAt_const _) (hd.const_mul ε), pd_const, zero_add, pd_const_mul ε hd]

theorem mpd_perturbedMetric {U : Set (Fin 4 → ℝ)}
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hU : IsOpen U) (hh : Smooth U h) {x : Fin 4 → ℝ} (hx : x ∈ U)
    (ε : ℝ) (c : Fin 4) :
    mpd c (perturbedMetric h ε) x = ε • mpd c h x := by
  ext a b
  exact pd_perturbedMetric hU hh hx ε c a b

theorem smooth_metricDerivComb {U : Set (Fin 4 → ℝ)}
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hU : IsOpen U) (hh : Smooth U h) (e b c : Fin 4) :
    ContDiffOn ℝ ∞ (metricDerivComb h e b c) U :=
  ((smooth_pd hU (hh c e) b).add (smooth_pd hU (hh b e) c)).sub (smooth_pd hU (hh b c) e)

theorem christoffel_perturbed_eq {U : Set (Fin 4 → ℝ)}
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hU : IsOpen U) (hh : Smooth U h) {x : Fin 4 → ℝ} (hx : x ∈ U)
    (ε : ℝ) (a b c : Fin 4) :
    christoffel (perturbedMetric h ε) a b c x =
      ε * (1 / 2 * ∑ e : Fin 4, (perturbedMetric h ε x)⁻¹ a e * metricDerivComb h e b c x) := by
  unfold christoffel metricDerivComb
  simp only [pd_perturbedMetric hU hh hx]
  have hsum : ∑ e : Fin 4, (perturbedMetric h ε x)⁻¹ a e *
      (ε * pd b (fun y => h y c e) x + ε * pd c (fun y => h y b e) x -
        ε * pd e (fun y => h y b c) x) =
      ε * ∑ e : Fin 4, (perturbedMetric h ε x)⁻¹ a e *
        (pd b (fun y => h y c e) x + pd c (fun y => h y b e) x -
          pd e (fun y => h y b c) x) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring
  rw [hsum]
  ring

theorem christoffel_perturbed_zero {U : Set (Fin 4 → ℝ)}
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hU : IsOpen U) (hh : Smooth U h) {x : Fin 4 → ℝ} (hx : x ∈ U)
    (a b c : Fin 4) :
    christoffel (perturbedMetric h 0) a b c x = 0 := by
  rw [christoffel_perturbed_eq hU hh hx, zero_mul]

theorem perturbedMetric_isMetricOn_local {U : Set (Fin 4 → ℝ)}
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hU : IsOpen U) (hh : Smooth U h) (hsymm : ∀ y ∈ U, (h y)ᵀ = h y)
    {x : Fin 4 → ℝ} (hx : x ∈ U) {ε : ℝ} (hdet : (perturbedMetric h ε x).det ≠ 0) :
    ∃ V : Set (Fin 4 → ℝ), V ⊆ U ∧ x ∈ V ∧ IsMetricOn (perturbedMetric h ε) V := by
  let V : Set (Fin 4 → ℝ) := U ∩ {y | (perturbedMetric h ε y).det ≠ 0}
  have hsmooth_g : Smooth U (perturbedMetric h ε) := fun a b =>
    contDiffOn_const.add (contDiffOn_const.mul (hh a b))
  have hdet_cont : ContinuousOn (fun y => (perturbedMetric h ε y).det) U :=
    (smoothOn_det hsmooth_g).continuousOn
  have hVopen : IsOpen V := hdet_cont.isOpen_inter_preimage hU isOpen_ne
  refine ⟨V, inter_subset_left, ⟨hx, hdet⟩, ?_⟩
  refine ⟨hVopen, fun a b => (hsmooth_g a b).mono inter_subset_left, fun y hy => ?_,
    fun y hy => hy.2⟩
  simp only [perturbedMetric, Matrix.transpose_add, Matrix.transpose_smul, hsymm y hy.1]
  congr 1
  ext a b
  simp [minkowskiMat, minkowskiDiag_symm]

theorem mpd_inv_perturbed {U : Set (Fin 4 → ℝ)}
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hU : IsOpen U) (hh : Smooth U h) (hsymm : ∀ y ∈ U, (h y)ᵀ = h y)
    {x : Fin 4 → ℝ} (hx : x ∈ U) {ε : ℝ} (hdet : (perturbedMetric h ε x).det ≠ 0)
    (c : Fin 4) :
    mpd c (fun y => (perturbedMetric h ε y)⁻¹) x =
      -ε • ((perturbedMetric h ε x)⁻¹ * mpd c h x * (perturbedMetric h ε x)⁻¹) := by
  obtain ⟨V, hVU, hxV, hgV⟩ := perturbedMetric_isMetricOn_local hU hh hsymm hx hdet
  have h0 : mpd c (perturbedMetric h ε) x * (perturbedMetric h ε x)⁻¹ +
      perturbedMetric h ε x * mpd c (fun y => (perturbedMetric h ε y)⁻¹) x = 0 := by
    rw [← mpd_mul hgV.isOpen hgV.smooth hgV.smooth_inv hxV,
      mpd_congr hgV.isOpen (fun y hy => hgV.mul_inv hy) hxV, mpd_const]
  have h1 := congrArg (fun A => (perturbedMetric h ε x)⁻¹ * A) h0
  simp only [Matrix.mul_add, Matrix.mul_zero, ← Matrix.mul_assoc] at h1
  rw [hgV.inv_mul hxV, Matrix.one_mul] at h1
  rw [eq_neg_of_add_eq_zero_right h1, mpd_perturbedMetric hU hh hx ε c,
    Matrix.mul_smul, Matrix.smul_mul, neg_smul]

theorem hasDerivAt_christoffel_perturbed {U : Set (Fin 4 → ℝ)}
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hU : IsOpen U) (hh : Smooth U h) {x : Fin 4 → ℝ} (hx : x ∈ U)
    (a b c : Fin 4) :
    HasDerivAt (fun ε => christoffel (perturbedMetric h ε) a b c x)
      (linChristoffel h a b c x) 0 := by
  have heq : (fun ε => christoffel (perturbedMetric h ε) a b c x) =
      fun ε => ε * (1 / 2 * ∑ e : Fin 4,
        (perturbedMetric h ε x)⁻¹ a e * metricDerivComb h e b c x) := by
    ext ε; exact christoffel_perturbed_eq hU hh hx ε a b c
  rw [heq]
  have hcont : ContinuousAt (fun ε : ℝ => 1 / 2 * ∑ e : Fin 4,
      (perturbedMetric h ε x)⁻¹ a e * metricDerivComb h e b c x) 0 :=
    continuousAt_const.fun_mul (continuousAt_sum_fin4 fun e =>
      (continuousAt_perturbed_inv (h x) a e).fun_mul continuousAt_const)
  have hval := hasDerivAt_mul_continuousAt_zero hcont
  simpa only [perturbedMetric, zero_smul, add_zero, minkowskiMat_inv_four, linChristoffel]
    using hval

theorem pd_linChristoffel_eq {U : Set (Fin 4 → ℝ)}
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hU : IsOpen U) (hh : Smooth U h) {x : Fin 4 → ℝ} (hx : x ∈ U)
    (c a d b : Fin 4) :
    pd c (linChristoffel h a d b) x =
      1 / 2 * ∑ e : Fin 4, minkowskiMat a e * pd c (metricDerivComb h e d b) x := by
  have hdiff : ∀ e : Fin 4, DifferentiableAt ℝ (metricDerivComb h e d b) x := fun e =>
    differentiableAt_of_smoothOn hU (smooth_metricDerivComb hU hh e d b) hx
  unfold linChristoffel
  rw [pd_const_mul (1 / 2) (DifferentiableAt.fun_sum fun e _ => (hdiff e).const_mul _),
    pd_sum Finset.univ fun e _ => (hdiff e).const_mul _]
  congr 1
  exact Finset.sum_congr rfl fun e _ => pd_const_mul _ (hdiff e) c

theorem hasDerivAt_pd_christoffel_perturbed {U : Set (Fin 4 → ℝ)}
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hU : IsOpen U) (hh : Smooth U h) (hsymm : ∀ y ∈ U, (h y)ᵀ = h y)
    {x : Fin 4 → ℝ} (hx : x ∈ U) (c a d b : Fin 4) :
    HasDerivAt (fun ε => pd c (christoffel (perturbedMetric h ε) a d b) x)
      (pd c (linChristoffel h a d b) x) 0 := by
  let F : ℝ → ℝ := fun ε =>
    1 / 2 * ∑ e : Fin 4, (perturbedMetric h ε x)⁻¹ a e * pd c (metricDerivComb h e d b) x
  let G : ℝ → ℝ := fun ε =>
    1 / 2 * ∑ e : Fin 4,
      ((perturbedMetric h ε x)⁻¹ * mpd c h x * (perturbedMetric h ε x)⁻¹) a e *
        metricDerivComb h e d b x
  have hEv : (fun ε => pd c (christoffel (perturbedMetric h ε) a d b) x) =ᶠ[𝓝 (0 : ℝ)]
      fun ε => ε * F ε - ε ^ 2 * G ε := by
    filter_upwards [eventually_perturbed_det_ne_zero (h x)] with ε hdet
    obtain ⟨V, hVU, hxV, hgV⟩ := perturbedMetric_isMetricOn_local hU hh hsymm hx hdet
    have hcongr : ∀ y ∈ V, christoffel (perturbedMetric h ε) a d b y =
        ε * (1 / 2 * ∑ e : Fin 4,
          (perturbedMetric h ε y)⁻¹ a e * metricDerivComb h e d b y) := fun y hy =>
      christoffel_perturbed_eq hU hh (hVU hy) ε a d b
    have hdiff_L : ∀ e : Fin 4, DifferentiableAt ℝ (metricDerivComb h e d b) x := fun e =>
      differentiableAt_of_smoothOn hU (smooth_metricDerivComb hU hh e d b) hx
    have hdiff_inv : ∀ e : Fin 4, DifferentiableAt ℝ (fun y => (perturbedMetric h ε y)⁻¹ a e) x :=
      fun e => hgV.smooth_inv.apply_differentiableAt hgV.isOpen hxV a e
    rw [pd_congr hgV.isOpen hcongr hxV c,
      pd_const_mul ε ((DifferentiableAt.fun_sum fun e _ =>
        (hdiff_inv e).fun_mul (hdiff_L e)).const_mul _),
      pd_const_mul (1 / 2) (DifferentiableAt.fun_sum fun e _ =>
        (hdiff_inv e).fun_mul (hdiff_L e)),
      pd_sum Finset.univ fun e _ => (hdiff_inv e).fun_mul (hdiff_L e)]
    have hterm : ∀ e : Fin 4, pd c (fun y => (perturbedMetric h ε y)⁻¹ a e *
        metricDerivComb h e d b y) x =
        -ε * ((perturbedMetric h ε x)⁻¹ * mpd c h x * (perturbedMetric h ε x)⁻¹) a e *
          metricDerivComb h e d b x +
        (perturbedMetric h ε x)⁻¹ a e * pd c (metricDerivComb h e d b) x := by
      intro e
      rw [pd_mul (hdiff_inv e) (hdiff_L e)]
      have hminv : pd c (fun y => (perturbedMetric h ε y)⁻¹ a e) x =
          -ε * ((perturbedMetric h ε x)⁻¹ * mpd c h x * (perturbedMetric h ε x)⁻¹) a e := by
        have h1 := congrFun (congrFun (mpd_inv_perturbed hU hh hsymm hx hdet c) a) e
        simp only [Matrix.smul_apply, smul_eq_mul] at h1
        exact h1
      rw [hminv]
    simp only [hterm, Finset.sum_add_distrib, F, G]
    have hpull : ∑ e : Fin 4,
        -ε * ((perturbedMetric h ε x)⁻¹ * mpd c h x * (perturbedMetric h ε x)⁻¹) a e *
          metricDerivComb h e d b x =
        -ε * ∑ e : Fin 4,
          ((perturbedMetric h ε x)⁻¹ * mpd c h x * (perturbedMetric h ε x)⁻¹) a e *
            metricDerivComb h e d b x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ => by ring
    rw [hpull]
    ring
  have hF_cont : ContinuousAt F 0 :=
    continuousAt_const.fun_mul (continuousAt_sum_fin4 fun e =>
      (continuousAt_perturbed_inv (h x) a e).fun_mul continuousAt_const)
  have hG_cont : ContinuousAt G 0 := by
    refine continuousAt_const.fun_mul (continuousAt_sum_fin4 fun e => ?_)
    refine ContinuousAt.fun_mul ?_ continuousAt_const
    simp only [Matrix.mul_apply]
    exact continuousAt_sum_fin4 fun k =>
      (continuousAt_sum_fin4 fun m =>
        (continuousAt_perturbed_inv (h x) a m).fun_mul continuousAt_const).fun_mul
        (continuousAt_perturbed_inv (h x) k e)
  have hd := (hasDerivAt_mul_continuousAt_zero hF_cont).fun_sub
    (hasDerivAt_sq_mul_continuousAt_zero hG_cont)
  have hd' := hd.congr_of_eventuallyEq hEv
  rw [sub_zero] at hd'
  have hF0 : F 0 = pd c (linChristoffel h a d b) x := by
    simp only [F, perturbedMetric, zero_smul, add_zero, minkowskiMat_inv_four]
    exact (pd_linChristoffel_eq hU hh hx c a d b).symm
  rwa [hF0] at hd'

theorem hasDerivAt_riemann_perturbed {U : Set (Fin 4 → ℝ)}
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hU : IsOpen U) (hh : Smooth U h) (hsymm : ∀ y ∈ U, (h y)ᵀ = h y)
    {x : Fin 4 → ℝ} (hx : x ∈ U) (a b c d : Fin 4) :
    HasDerivAt (fun ε => riemann (perturbedMetric h ε) a b c d x)
      (linRiemann h a b c d x) 0 := by
  have hd1 := hasDerivAt_pd_christoffel_perturbed hU hh hsymm hx c a d b
  have hd2 := hasDerivAt_pd_christoffel_perturbed hU hh hsymm hx d a c b
  have hquad : ∀ e : Fin 4,
      HasDerivAt (fun ε =>
        christoffel (perturbedMetric h ε) a c e x * christoffel (perturbedMetric h ε) e d b x -
        christoffel (perturbedMetric h ε) a d e x * christoffel (perturbedMetric h ε) e c b x)
        0 0 := by
    intro e
    have h1 : HasDerivAt (fun ε =>
        christoffel (perturbedMetric h ε) a c e x * christoffel (perturbedMetric h ε) e d b x)
        (0 * linChristoffel h e d b x) 0 := by
      have hc1 := hasDerivAt_christoffel_perturbed hU hh hx a c e
      have hc2 := hasDerivAt_christoffel_perturbed hU hh hx e d b
      simpa only [christoffel_perturbed_zero hU hh hx] using
        hasDerivAt_continuous_mul_zero hc1.continuousAt
          (christoffel_perturbed_zero hU hh hx e d b) hc2
    have h2 : HasDerivAt (fun ε =>
        christoffel (perturbedMetric h ε) a d e x * christoffel (perturbedMetric h ε) e c b x)
        (0 * linChristoffel h e c b x) 0 := by
      have hc1 := hasDerivAt_christoffel_perturbed hU hh hx a d e
      have hc2 := hasDerivAt_christoffel_perturbed hU hh hx e c b
      simpa only [christoffel_perturbed_zero hU hh hx] using
        hasDerivAt_continuous_mul_zero hc1.continuousAt
          (christoffel_perturbed_zero hU hh hx e c b) hc2
    simpa only [zero_mul, sub_zero] using h1.fun_sub h2
  have hsum : HasDerivAt (fun ε => ∑ e : Fin 4,
      (christoffel (perturbedMetric h ε) a c e x * christoffel (perturbedMetric h ε) e d b x -
        christoffel (perturbedMetric h ε) a d e x * christoffel (perturbedMetric h ε) e c b x))
      0 0 := by
    simpa only [Finset.sum_const_zero] using HasDerivAt.fun_sum fun e _ => hquad e
  have hall := (hd1.fun_sub hd2).fun_add hsum
  simpa only [riemann, linRiemann, add_zero] using hall

theorem riemann_perturbed_zero {U : Set (Fin 4 → ℝ)}
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hU : IsOpen U) (hh : Smooth U h) {x : Fin 4 → ℝ} (hx : x ∈ U)
    (a b c d : Fin 4) :
    riemann (perturbedMetric h 0) a b c d x = 0 := by
  have hcz : ∀ u v w, pd u (christoffel (perturbedMetric h 0) a v w) x = 0 := fun u v w => by
    rw [pd_congr hU (fun y hy => christoffel_perturbed_zero hU hh hy a v w) hx u, pd_const]
  simp [riemann, hcz, christoffel_perturbed_zero hU hh hx]

theorem hasDerivAt_loweredRiemann_perturbed {U : Set (Fin 4 → ℝ)}
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hU : IsOpen U) (hh : Smooth U h) (hsymm : ∀ y ∈ U, (h y)ᵀ = h y)
    {x : Fin 4 → ℝ} (hx : x ∈ U) (a b c d : Fin 4) :
    HasDerivAt (fun ε => loweredRiemann (perturbedMetric h ε) a b c d x)
      (minkowskiMat a a * linRiemann h a b c d x) 0 := by
  have hterm : ∀ e : Fin 4, HasDerivAt
      (fun ε => perturbedMetric h ε x a e * riemann (perturbedMetric h ε) e b c d x)
      (minkowskiMat a e * linRiemann h e b c d x) 0 := fun e => by
    have hcont : ContinuousAt (fun ε : ℝ => perturbedMetric h ε x a e) 0 :=
      continuousAt_const.add (continuousAt_id.mul continuousAt_const)
    have h := hasDerivAt_continuous_mul_zero hcont
      (riemann_perturbed_zero hU hh hx e b c d)
      (hasDerivAt_riemann_perturbed hU hh hsymm hx e b c d)
    simpa only [perturbedMetric, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      zero_mul, add_zero] using h
  have hsum := HasDerivAt.fun_sum fun e (_ : e ∈ Finset.univ) => hterm e
  have hdiag : ∑ e : Fin 4, minkowskiMat a e * linRiemann h e b c d x =
      minkowskiMat a a * linRiemann h a b c d x := by
    rw [Finset.sum_eq_single a]
    · intro e _ hea; rw [minkowskiMat_offdiag (Ne.symm hea), zero_mul]
    · simp
  simpa only [loweredRiemann, hdiag] using hsum

theorem hasDerivAt_ricci_perturbed {U : Set (Fin 4 → ℝ)}
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hU : IsOpen U) (hh : Smooth U h) (hsymm : ∀ y ∈ U, (h y)ᵀ = h y)
    {x : Fin 4 → ℝ} (hx : x ∈ U) (b d : Fin 4) :
    HasDerivAt (fun ε => ricci (perturbedMetric h ε) b d x) (linRicci h b d x) 0 := by
  simpa only [ricci, linRicci] using HasDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) =>
    hasDerivAt_riemann_perturbed hU hh hsymm hx a b a d

theorem ricci_perturbed_zero {U : Set (Fin 4 → ℝ)}
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hU : IsOpen U) (hh : Smooth U h) {x : Fin 4 → ℝ} (hx : x ∈ U) (b d : Fin 4) :
    ricci (perturbedMetric h 0) b d x = 0 := by
  simp [ricci, riemann_perturbed_zero hU hh hx]

theorem hasDerivAt_scalarCurvature_perturbed {U : Set (Fin 4 → ℝ)}
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hU : IsOpen U) (hh : Smooth U h) (hsymm : ∀ y ∈ U, (h y)ᵀ = h y)
    {x : Fin 4 → ℝ} (hx : x ∈ U) :
    HasDerivAt (fun ε => scalarCurvature (perturbedMetric h ε) x)
      (linScalarCurvature h x) 0 := by
  have hterm : ∀ b d : Fin 4, HasDerivAt
      (fun ε => (perturbedMetric h ε x)⁻¹ b d * ricci (perturbedMetric h ε) b d x)
      (minkowskiMat b d * linRicci h b d x) 0 := fun b d => by
    have h := hasDerivAt_continuous_mul_zero (continuousAt_perturbed_inv (h x) b d)
      (ricci_perturbed_zero hU hh hx b d)
      (hasDerivAt_ricci_perturbed hU hh hsymm hx b d)
    simpa only [perturbedMetric, zero_smul, add_zero, minkowskiMat_inv_four] using h
  have hsum := HasDerivAt.fun_sum fun b (_ : b ∈ Finset.univ) =>
    HasDerivAt.fun_sum fun d (_ : d ∈ Finset.univ) => hterm b d
  simpa only [scalarCurvature, linScalarCurvature] using hsum

theorem scalarCurvature_perturbed_zero {U : Set (Fin 4 → ℝ)}
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hU : IsOpen U) (hh : Smooth U h) {x : Fin 4 → ℝ} (hx : x ∈ U) :
    scalarCurvature (perturbedMetric h 0) x = 0 := by
  simp [scalarCurvature, ricci_perturbed_zero hU hh hx]

theorem hasDerivAt_einsteinMatrix_perturbed {U : Set (Fin 4 → ℝ)}
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hU : IsOpen U) (hh : Smooth U h) (hsymm : ∀ y ∈ U, (h y)ᵀ = h y)
    {x : Fin 4 → ℝ} (hx : x ∈ U) (b d : Fin 4) :
    HasDerivAt (fun ε => einsteinMatrix (perturbedMetric h ε) x b d)
      (linEinstein h b d x) 0 := by
  have hcont : ContinuousAt (fun ε : ℝ => perturbedMetric h ε x b d) 0 := by
    have hfun : (fun ε : ℝ => perturbedMetric h ε x b d) =
        fun ε => minkowskiMat b d + ε * h x b d := rfl
    rw [hfun]
    exact continuousAt_const.fun_add (continuousAt_id.fun_mul continuousAt_const)
  have h0 : perturbedMetric h 0 x b d = minkowskiMat b d := by
    simp only [perturbedMetric, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      zero_mul, add_zero]
  have heq : (fun ε => einsteinMatrix (perturbedMetric h ε) x b d) =
      fun ε => ricci (perturbedMetric h ε) b d x -
        (scalarCurvature (perturbedMetric h ε) x / 2) * perturbedMetric h ε x b d :=
    funext fun ε => einsteinMatrix_apply (perturbedMetric h ε) x b d
  rw [heq, linEinstein, ← h0]
  exact hasDerivAt_sub_half_mul
    (hasDerivAt_ricci_perturbed hU hh hsymm hx b d)
    (hasDerivAt_scalarCurvature_perturbed hU hh hsymm hx)
    (scalarCurvature_perturbed_zero hU hh hx)
    hcont

end LinearizationCore

section HarmonicGaugeWaveEquation

theorem linRiemann_formula {U : Set (Fin 4 → ℝ)}
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hU : IsOpen U) (hh : Smooth U h) {x : Fin 4 → ℝ} (hx : x ∈ U)
    (a b c d : Fin 4) :
    linRiemann h a b c d x =
      1 / 2 * minkowskiMat a a *
        (pd c (pd b (fun y => h y d a)) x - pd c (pd a (fun y => h y d b)) x -
          pd d (pd b (fun y => h y c a)) x + pd d (pd a (fun y => h y c b)) x) := by
  have hpdL : ∀ u v w e : Fin 4, pd u (metricDerivComb h e v w) x =
      pd u (pd v (fun y => h y w e)) x + pd u (pd w (fun y => h y v e)) x -
        pd u (pd e (fun y => h y v w)) x := by
    intro u v w e
    have h1 := differentiableAt_of_smoothOn hU (smooth_pd hU (hh w e) v) hx
    have h2 := differentiableAt_of_smoothOn hU (smooth_pd hU (hh v e) w) hx
    have h3 := differentiableAt_of_smoothOn hU (smooth_pd hU (hh v w) e) hx
    unfold metricDerivComb
    rw [pd_sub (h1.fun_add h2) h3, pd_add h1 h2]
  have hsum : ∀ u v w : Fin 4, pd u (linChristoffel h a v w) x =
      1 / 2 * minkowskiMat a a * pd u (metricDerivComb h a v w) x := fun u v w => by
    rw [pd_linChristoffel_eq hU hh hx u a v w, Finset.sum_eq_single a]
    · ring
    · intro e _ hea; rw [minkowskiMat_offdiag (Ne.symm hea), zero_mul]
    · simp
  rw [linRiemann, hsum c d b, hsum d c b, hpdL c d b a, hpdL d c b a,
    pd_comm hU (hh b a) hx c d]
  ring

theorem metricTraceFlat_eq_diag (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (x : Fin 4 → ℝ) :
    metricTraceFlat h x = ∑ a : Fin 4, minkowskiMat a a * h x a a := by
  unfold metricTraceFlat
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · intro b _ hba; rw [minkowskiMat_offdiag (Ne.symm hba), zero_mul]
  · simp

theorem smooth_metricTraceFlat {U : Set (Fin 4 → ℝ)}
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} (hh : Smooth U h) :
    ContDiffOn ℝ ∞ (metricTraceFlat h) U :=
  ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => contDiffOn_const.mul (hh a b)

theorem smooth_traceReversed {U : Set (Fin 4 → ℝ)}
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} (hh : Smooth U h) :
    Smooth U (traceReversed h) := fun a b =>
  (hh a b).sub ((contDiffOn_const.mul (smooth_metricTraceFlat hh)).mul contDiffOn_const)

theorem lorenzDiv_eq_diag (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (d : Fin 4) (x : Fin 4 → ℝ) :
    lorenzDiv h d x = ∑ a : Fin 4, minkowskiMat a a * pd a (fun y => traceReversed h y a d) x := by
  unfold lorenzDiv
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · intro ρ _ hρa; rw [minkowskiMat_offdiag (Ne.symm hρa), zero_mul]
  · simp

theorem lorenzDiv_eq_h_sub_trace {U : Set (Fin 4 → ℝ)}
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hU : IsOpen U) (hh : Smooth U h) {x : Fin 4 → ℝ} (hx : x ∈ U) (d : Fin 4) :
    lorenzDiv h d x =
      (∑ a : Fin 4, minkowskiMat a a * pd a (fun y => h y a d) x) -
        1 / 2 * pd d (metricTraceFlat h) x := by
  rw [lorenzDiv_eq_diag]
  have htrd := differentiableAt_of_smoothOn hU (smooth_metricTraceFlat hh) hx
  have hterm : ∀ a : Fin 4, minkowskiMat a a * pd a (fun y => traceReversed h y a d) x =
      minkowskiMat a a * pd a (fun y => h y a d) x -
        1 / 2 * (minkowskiMat a a * minkowskiMat a d) * pd a (metricTraceFlat h) x := by
    intro a
    have hha := hh.apply_differentiableAt hU hx a d
    have hfun : (fun y => traceReversed h y a d) =
        fun y => h y a d - (1 / 2 * minkowskiMat a d) * metricTraceFlat h y := by
      ext y
      simp only [traceReversed, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hfun, pd_sub hha (htrd.const_mul _), pd_const_mul _ htrd]
    ring
  simp only [hterm, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_eq_single d]
  · rw [minkowskiMat_diag_mul d, mul_one]
  · intro a _ had; rw [minkowskiMat_offdiag had, mul_zero, mul_zero, zero_mul]
  · simp

theorem pd_lorenzDiv_eq {U : Set (Fin 4 → ℝ)}
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hU : IsOpen U) (hh : Smooth U h) {x : Fin 4 → ℝ} (hx : x ∈ U) (b d : Fin 4) :
    pd b (lorenzDiv h d) x =
      (∑ a : Fin 4, minkowskiMat a a * pd b (pd a (fun y => h y a d)) x) -
        1 / 2 * ∑ a : Fin 4, minkowskiMat a a * pd b (pd d (fun y => h y a a)) x := by
  have h1 : ContDiffOn ℝ ∞ (fun y => ∑ a : Fin 4, minkowskiMat a a * pd a (fun z => h z a d) y) U :=
    ContDiffOn.sum fun a _ => contDiffOn_const.mul (smooth_pd hU (hh a d) a)
  have h2 : ContDiffOn ℝ ∞ (fun y => 1 / 2 * pd d (metricTraceFlat h) y) U :=
    contDiffOn_const.mul (smooth_pd hU (smooth_metricTraceFlat hh) d)
  rw [pd_congr hU (fun y hy => lorenzDiv_eq_h_sub_trace hU hh hy d) hx b,
    pd_sub (differentiableAt_of_smoothOn hU h1 hx) (differentiableAt_of_smoothOn hU h2 hx),
    pd_sum Finset.univ (fun a _ =>
      (differentiableAt_of_smoothOn hU (smooth_pd hU (hh a d) a) hx).const_mul _),
    pd_const_mul (1 / 2) (differentiableAt_of_smoothOn hU
      (smooth_pd hU (smooth_metricTraceFlat hh) d) hx)]
  have hfirst : ∀ a : Fin 4, pd b (fun y => minkowskiMat a a * pd a (fun z => h z a d) y) x =
      minkowskiMat a a * pd b (pd a (fun y => h y a d)) x := fun a =>
    pd_const_mul _ (differentiableAt_of_smoothOn hU (smooth_pd hU (hh a d) a) hx) b
  have htr : pd d (metricTraceFlat h) =ᶠ[𝓝 x]
      fun y => ∑ a : Fin 4, minkowskiMat a a * pd d (fun z => h z a a) y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [pd_congr hU (fun z _ => metricTraceFlat_eq_diag h z) hy d,
      pd_sum Finset.univ fun a _ => (hh.apply_differentiableAt hU hy a a).const_mul _]
    exact Finset.sum_congr rfl fun a _ =>
      pd_const_mul _ (hh.apply_differentiableAt hU hy a a) d
  have hpdtr : pd b (pd d (metricTraceFlat h)) x =
      ∑ a : Fin 4, minkowskiMat a a * pd b (pd d (fun y => h y a a)) x := by
    rw [pd, htr.fderiv_eq]
    change pd b (fun y => ∑ a : Fin 4, minkowskiMat a a * pd d (fun z => h z a a) y) x = _
    rw [pd_sum Finset.univ fun a _ =>
      (differentiableAt_of_smoothOn hU (smooth_pd hU (hh a a) d) hx).const_mul _]
    exact Finset.sum_congr rfl fun a _ =>
      pd_const_mul _ (differentiableAt_of_smoothOn hU (smooth_pd hU (hh a a) d) hx) b
  simp only [hfirst, hpdtr]

theorem linRicci_eq_dalembertian_add_lorenz {U : Set (Fin 4 → ℝ)}
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hU : IsOpen U) (hh : Smooth U h) (hsymm : ∀ y ∈ U, (h y)ᵀ = h y)
    {x : Fin 4 → ℝ} (hx : x ∈ U) (b d : Fin 4) :
    linRicci h b d x =
      -(1 / 2) * flatDalembertian (fun y => h y b d) x +
        1 / 2 * (pd b (lorenzDiv h d) x + pd d (lorenzDiv h b) x) := by
  have hsymm_apply : ∀ y ∈ U, ∀ u v, h y u v = h y v u := fun y hy u v =>
    congrFun (congrFun (hsymm y hy) v) u
  have hpd_symm : ∀ u v i j, pd u (pd v (fun y => h y i j)) x =
      pd u (pd v (fun y => h y j i)) x := fun u v i j => by
    refine pd_congr hU (fun y hy => ?_) hx u
    exact pd_congr hU (fun z hz => hsymm_apply z hz i j) hy v
  have hric : linRicci h b d x =
      1 / 2 * ∑ a : Fin 4, minkowskiMat a a *
        (pd a (pd b (fun y => h y d a)) x - pd a (pd a (fun y => h y d b)) x -
          pd d (pd b (fun y => h y a a)) x + pd d (pd a (fun y => h y a b)) x) := by
    unfold linRicci
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [linRiemann_formula hU hh hx a b a d]
    ring
  rw [hric, pd_lorenzDiv_eq hU hh hx b d, pd_lorenzDiv_eq hU hh hx d b, flatDalembertian]
  have hcomm1 : ∀ a : Fin 4, pd a (pd b (fun y => h y d a)) x =
      pd b (pd a (fun y => h y a d)) x := fun a => by
    rw [hpd_symm a b d a, pd_comm hU (hh a d) hx a b]
  have hcomm2 : ∀ a : Fin 4, pd a (pd a (fun y => h y d b)) x =
      pd a (pd a (fun y => h y b d)) x := fun a => hpd_symm a a d b
  have hcomm3 : ∀ a : Fin 4, pd d (pd b (fun y => h y a a)) x =
      pd b (pd d (fun y => h y a a)) x := fun a => pd_comm hU (hh a a) hx d b
  simp only [hcomm1, hcomm2, hcomm3, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  ring

theorem flatDalembertian_traceReversed {U : Set (Fin 4 → ℝ)}
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hU : IsOpen U) (hh : Smooth U h) {x : Fin 4 → ℝ} (hx : x ∈ U) (b d : Fin 4) :
    flatDalembertian (fun y => traceReversed h y b d) x =
      flatDalembertian (fun y => h y b d) x -
        1 / 2 * minkowskiMat b d *
          ∑ c : Fin 4, minkowskiMat c c * flatDalembertian (fun y => h y c c) x := by
  have hterm : ∀ a : Fin 4, pd a (pd a (fun y => traceReversed h y b d)) x =
      pd a (pd a (fun y => h y b d)) x -
        1 / 2 * minkowskiMat b d *
          ∑ c : Fin 4, minkowskiMat c c * pd a (pd a (fun y => h y c c)) x := by
    intro a
    have h1 : pd a (fun y => traceReversed h y b d) =ᶠ[𝓝 x]
        fun y => pd a (fun z => h z b d) y -
          (1 / 2 * minkowskiMat b d) *
            ∑ c : Fin 4, minkowskiMat c c * pd a (fun z => h z c c) y := by
      filter_upwards [hU.mem_nhds hx] with y hy
      have hfun : (fun z => traceReversed h z b d) =
          fun z => h z b d - (1 / 2 * minkowskiMat b d) *
            ∑ c : Fin 4, minkowskiMat c c * h z c c := by
        ext z
        rw [traceReversed, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          metricTraceFlat_eq_diag]
        ring
      have hs : DifferentiableAt ℝ (fun z => ∑ c : Fin 4, minkowskiMat c c * h z c c) y :=
        DifferentiableAt.fun_sum fun c _ => (hh.apply_differentiableAt hU hy c c).const_mul _
      rw [hfun, pd_sub (hh.apply_differentiableAt hU hy b d) (hs.const_mul _),
        pd_const_mul _ hs, pd_sum Finset.univ fun c _ =>
          (hh.apply_differentiableAt hU hy c c).const_mul _]
      congr 2
      exact Finset.sum_congr rfl fun c _ =>
        pd_const_mul _ (hh.apply_differentiableAt hU hy c c) a
    rw [pd, h1.fderiv_eq]
    change pd a (fun y => pd a (fun z => h z b d) y -
        (1 / 2 * minkowskiMat b d) *
          ∑ c : Fin 4, minkowskiMat c c * pd a (fun z => h z c c) y) x = _
    have hs2 : DifferentiableAt ℝ
        (fun y => ∑ c : Fin 4, minkowskiMat c c * pd a (fun z => h z c c) y) x :=
      DifferentiableAt.fun_sum fun c _ =>
        (differentiableAt_of_smoothOn hU (smooth_pd hU (hh c c) a) hx).const_mul _
    rw [pd_sub (differentiableAt_of_smoothOn hU (smooth_pd hU (hh b d) a) hx) (hs2.const_mul _),
      pd_const_mul _ hs2, pd_sum Finset.univ fun c _ =>
        (differentiableAt_of_smoothOn hU (smooth_pd hU (hh c c) a) hx).const_mul _]
    congr 2
    exact Finset.sum_congr rfl fun c _ =>
      pd_const_mul _ (differentiableAt_of_smoothOn hU (smooth_pd hU (hh c c) a) hx) a
  unfold flatDalembertian
  simp only [hterm, mul_sub, Finset.sum_sub_distrib]
  congr 1
  calc ∑ a : Fin 4, minkowskiMat a a * (1 / 2 * minkowskiMat b d *
        ∑ c : Fin 4, minkowskiMat c c * pd a (pd a (fun y => h y c c)) x)
      = 1 / 2 * minkowskiMat b d * ∑ a : Fin 4, ∑ c : Fin 4,
          minkowskiMat a a * (minkowskiMat c c * pd a (pd a (fun y => h y c c)) x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        conv_lhs => rw [Finset.mul_sum, Finset.mul_sum]
        conv_rhs => rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => by ring
    _ = 1 / 2 * minkowskiMat b d * ∑ c : Fin 4, minkowskiMat c c *
          ∑ a : Fin 4, minkowskiMat a a * pd a (pd a (fun y => h y c c)) x := by
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring

theorem linEinstein_eq_dalembertian_add_lorenz {U : Set (Fin 4 → ℝ)}
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hU : IsOpen U) (hh : Smooth U h) (hsymm : ∀ y ∈ U, (h y)ᵀ = h y)
    {x : Fin 4 → ℝ} (hx : x ∈ U) (b d : Fin 4) :
    linEinstein h b d x =
      -(1 / 2) * flatDalembertian (fun y => traceReversed h y b d) x +
        1 / 2 * (pd b (lorenzDiv h d) x + pd d (lorenzDiv h b) x -
          minkowskiMat b d * ∑ a : Fin 4, minkowskiMat a a * pd a (lorenzDiv h a) x) := by
  have hR : linScalarCurvature h x =
      -(1 / 2) * (∑ c : Fin 4, minkowskiMat c c * flatDalembertian (fun y => h y c c) x) +
        ∑ c : Fin 4, minkowskiMat c c * pd c (lorenzDiv h c) x := by
    unfold linScalarCurvature
    have hdiag : ∀ c : Fin 4, ∑ e : Fin 4, minkowskiMat c e * linRicci h c e x =
        minkowskiMat c c * linRicci h c c x := fun c => by
      rw [Finset.sum_eq_single c]
      · intro e _ hec; rw [minkowskiMat_offdiag (Ne.symm hec), zero_mul]
      · simp
    rw [Finset.sum_congr rfl fun c _ => hdiag c]
    simp only [linRicci_eq_dalembertian_add_lorenz hU hh hsymm hx, mul_add,
      Finset.sum_add_distrib]
    have h1 : ∑ c : Fin 4, minkowskiMat c c * (-(1 / 2) * flatDalembertian (fun y => h y c c) x) =
        -(1 / 2) * ∑ c : Fin 4, minkowskiMat c c * flatDalembertian (fun y => h y c c) x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
    have h2 : ∑ c : Fin 4, minkowskiMat c c * (1 / 2 * pd c (lorenzDiv h c) x) +
        ∑ c : Fin 4, minkowskiMat c c * (1 / 2 * pd c (lorenzDiv h c) x) =
        ∑ c : Fin 4, minkowskiMat c c * pd c (lorenzDiv h c) x := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ => by ring
    rw [h1, h2]
  rw [linEinstein, linRicci_eq_dalembertian_add_lorenz hU hh hsymm hx b d, hR,
    flatDalembertian_traceReversed hU hh hx b d]
  ring

theorem hasDerivAt_einsteinMatrix_harmonic_gauge {U : Set (Fin 4 → ℝ)}
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hU : IsOpen U) (hh : Smooth U h) (hsymm : ∀ y ∈ U, (h y)ᵀ = h y)
    (hharm : ∀ y ∈ U, ∀ μ : Fin 4, lorenzDiv h μ y = 0)
    {x : Fin 4 → ℝ} (hx : x ∈ U) (b d : Fin 4) :
    HasDerivAt (fun ε => einsteinMatrix (perturbedMetric h ε) x b d)
      (-(1 / 2) * flatDalembertian (fun y => traceReversed h y b d) x) 0 := by
  have hpd0 : ∀ a μ : Fin 4, pd a (lorenzDiv h μ) x = 0 := fun a μ => by
    rw [pd_congr hU (fun y hy => hharm y hy μ) hx a, pd_const]
  have hlin : linEinstein h b d x =
      -(1 / 2) * flatDalembertian (fun y => traceReversed h y b d) x := by
    rw [linEinstein_eq_dalembertian_add_lorenz hU hh hsymm hx b d]
    simp [hpd0]
  rw [← hlin]
  exact hasDerivAt_einsteinMatrix_perturbed hU hh hsymm hx b d

theorem linearized_vacuum_einstein_iff_wave_eq_harmonic_gauge {U : Set (Fin 4 → ℝ)}
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hU : IsOpen U) (hh : Smooth U h) (hsymm : ∀ y ∈ U, (h y)ᵀ = h y)
    (hharm : ∀ y ∈ U, ∀ μ : Fin 4, lorenzDiv h μ y = 0)
    {x : Fin 4 → ℝ} (hx : x ∈ U) (b d : Fin 4) :
    deriv (fun ε => einsteinMatrix (perturbedMetric h ε) x b d) 0 = 0 ↔
      flatDalembertian (fun y => traceReversed h y b d) x = 0 := by
  rw [(hasDerivAt_einsteinMatrix_harmonic_gauge hU hh hsymm hharm hx b d).deriv]
  constructor
  · intro h0; linarith
  · intro h0; rw [h0, mul_zero]

theorem hasDerivAt_ricci_harmonic_gauge {U : Set (Fin 4 → ℝ)}
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hU : IsOpen U) (hh : Smooth U h) (hsymm : ∀ y ∈ U, (h y)ᵀ = h y)
    (hharm : ∀ y ∈ U, ∀ μ : Fin 4, lorenzDiv h μ y = 0)
    {x : Fin 4 → ℝ} (hx : x ∈ U) (b d : Fin 4) :
    HasDerivAt (fun ε => ricci (perturbedMetric h ε) b d x)
      (-(1 / 2) * flatDalembertian (fun y => h y b d) x) 0 := by
  have hpd0 : ∀ a μ : Fin 4, pd a (lorenzDiv h μ) x = 0 := fun a μ => by
    rw [pd_congr hU (fun y hy => hharm y hy μ) hx a, pd_const]
  have hlin : linRicci h b d x = -(1 / 2) * flatDalembertian (fun y => h y b d) x := by
    rw [linRicci_eq_dalembertian_add_lorenz hU hh hsymm hx b d]
    simp [hpd0]
  rw [← hlin]
  exact hasDerivAt_ricci_perturbed hU hh hsymm hx b d

theorem hasDerivAt_tt_tidal_riemann {U : Set (Fin 4 → ℝ)}
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hU : IsOpen U) (hh : Smooth U h) (hsymm : ∀ y ∈ U, (h y)ᵀ = h y)
    (hspatial : ∀ y ∈ U, ∀ μ : Fin 4, h y 0 μ = 0)
    {x : Fin 4 → ℝ} (hx : x ∈ U) {i j : Fin 4} (hi : i ≠ 0) :
    HasDerivAt (fun ε => riemann (perturbedMetric h ε) i 0 j 0 x)
      (-(1 / 2) * pd 0 (pd 0 (fun y => h y i j)) x) 0 ∧
    HasDerivAt (fun ε => loweredRiemann (perturbedMetric h ε) 0 i 0 j x)
      (-(1 / 2) * pd 0 (pd 0 (fun y => h y i j)) x) 0 := by
  have hsymm_apply : ∀ y ∈ U, ∀ u v, h y u v = h y v u := fun y hy u v =>
    congrFun (congrFun (hsymm y hy) v) u
  have hz0 : ∀ a b μ, pd a (pd b (fun y => h y 0 μ)) x = 0 := fun a b μ => by
    have h1 : pd b (fun y => h y 0 μ) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hU.mem_nhds hx] with y hy
      rw [pd_congr hU (fun z hz => hspatial z hz μ) hy b, pd_const]
    rw [pd, h1.fderiv_eq]; exact pd_const 0 a
  have hz0' : ∀ a b μ, pd a (pd b (fun y => h y μ 0)) x = 0 := fun a b μ => by
    have h1 : pd b (fun y => h y μ 0) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hU.mem_nhds hx] with y hy
      rw [pd_congr hU (fun z hz => (hsymm_apply z hz μ 0).trans (hspatial z hz μ)) hy b, pd_const]
    rw [pd, h1.fderiv_eq]; exact pd_const 0 a
  have hji : pd 0 (pd 0 (fun y => h y j i)) x = pd 0 (pd 0 (fun y => h y i j)) x := by
    refine pd_congr hU (fun y hy => ?_) hx 0
    exact pd_congr hU (fun z hz => hsymm_apply z hz j i) hy 0
  have hηi : minkowskiMat (d := 4) i i = 1 := by simp [minkowskiMat, minkowskiDiag, hi]
  have hη0 : minkowskiMat (d := 4) 0 0 = -1 := by simp [minkowskiMat, minkowskiDiag]
  constructor
  · have hlin : linRiemann h i 0 j 0 x = -(1 / 2) * pd 0 (pd 0 (fun y => h y i j)) x := by
      rw [linRiemann_formula hU hh hx i 0 j 0, hηi, hz0, hz0, hz0', hji]
      ring
    rw [← hlin]
    exact hasDerivAt_riemann_perturbed hU hh hsymm hx i 0 j 0
  · have hlin : minkowskiMat (d := 4) 0 0 * linRiemann h 0 i 0 j x =
        -(1 / 2) * pd 0 (pd 0 (fun y => h y i j)) x := by
      rw [linRiemann_formula hU hh hx 0 i 0 j, hη0, hz0', hz0, hz0, hji]
      ring
    rw [← hlin]
    exact hasDerivAt_loweredRiemann_perturbed hU hh hsymm hx 0 i 0 j

end HarmonicGaugeWaveEquation

section TTPlaneWaves

def plusPol : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j =>
    if i = 1 ∧ j = 1 then 1 else if i = 2 ∧ j = 2 then -1 else 0

def crossPol : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j =>
    if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0

def ttPlaneWave (fPlus fCross : ℝ → ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fPlus (x 0 - x 3) • plusPol + fCross (x 0 - x 3) • crossPol

def waveWithSpeed (f : ℝ → ℝ) (v : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  f (v * x 0 - x 3) • plusPol

theorem plusPol_crossPol_linearIndependent (a b : ℝ)
    (h : a • plusPol + b • crossPol = 0) : a = 0 ∧ b = 0 := by
  have h11 := congrFun (congrFun h 1) 1
  have h12 := congrFun (congrFun h 1) 2
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
    plusPol, crossPol, Matrix.of_apply] at h11 h12
  norm_num at h11 h12
  exact ⟨h11, h12⟩

theorem contDiff_deriv_infty_gw {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) := by
  have heq : deriv f = fun t => fderiv ℝ f t 1 := by
    ext t
    have h := ((hf.differentiable (by simp) t).hasDerivAt.hasFDerivAt).fderiv
    rw [h]
    simp
  rw [heq]
  exact (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem pd_wavePhase (v : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (e : Fin 4) (x : Fin 4 → ℝ) :
    pd e (fun y : Fin 4 → ℝ => f (v * y 0 - y 3)) x =
      (if e = 0 then v else if e = 3 then -1 else 0) * deriv f (v * x 0 - x 3) := by
  let L : (Fin 4 → ℝ) →L[ℝ] ℝ :=
    v • (ContinuousLinearMap.proj (0 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ) -
      (ContinuousLinearMap.proj (3 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ)
  have hL : HasFDerivAt (fun y : Fin 4 → ℝ => v * y 0 - y 3) L x :=
    ((ContinuousLinearMap.proj (0 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).hasFDerivAt.const_mul v).sub
      (ContinuousLinearMap.proj (3 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).hasFDerivAt
  have hf' : HasDerivAt f (deriv f (v * x 0 - x 3)) (v * x 0 - x 3) :=
    (hf.differentiable (by simp) _).hasDerivAt
  have hcomp : HasFDerivAt (fun y : Fin 4 → ℝ => f (v * y 0 - y 3))
      (deriv f (v * x 0 - x 3) • L) x :=
    hf'.comp_hasFDerivAt x hL
  rw [pd, hcomp.fderiv]
  change deriv f (v * x 0 - x 3) *
      (v * (Pi.single e (1 : ℝ) : Fin 4 → ℝ) 0 - (Pi.single e (1 : ℝ) : Fin 4 → ℝ) 3) = _
  fin_cases e <;> simp [mul_comm]

theorem pd2_wavePhase (v : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (a b : Fin 4) (x : Fin 4 → ℝ) :
    pd a (pd b (fun y : Fin 4 → ℝ => f (v * y 0 - y 3))) x =
      (if a = 0 then v else if a = 3 then -1 else 0) *
        (if b = 0 then v else if b = 3 then -1 else 0) *
        deriv (deriv f) (v * x 0 - x 3) := by
  have h1 : pd b (fun y : Fin 4 → ℝ => f (v * y 0 - y 3)) =
      fun y => (if b = 0 then v else if b = 3 then -1 else 0) * deriv f (v * y 0 - y 3) := by
    ext y; exact pd_wavePhase v hf b y
  have hfd : ContDiff ℝ ∞ (deriv f) := contDiff_deriv_infty_gw hf
  have hdiff : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => deriv f (v * y 0 - y 3)) x := by
    have hL : ContDiff ℝ ∞ (fun y : Fin 4 → ℝ => v * y 0 - y 3) :=
      (contDiff_const.mul
        (ContinuousLinearMap.proj (0 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff).sub
        (ContinuousLinearMap.proj (3 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff
    exact (hfd.comp hL).differentiable (by simp) x
  rw [h1, pd_const_mul _ hdiff, pd_wavePhase v hfd a x]
  ring

theorem flatDalembertian_wavePhase (v : ℝ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (x : Fin 4 → ℝ) :
    flatDalembertian (fun y : Fin 4 → ℝ => f (v * y 0 - y 3)) x =
      (1 - v ^ 2) * deriv (deriv f) (v * x 0 - x 3) := by
  unfold flatDalembertian
  simp only [Fin.sum_univ_four, pd2_wavePhase v hf, minkowskiMat, Matrix.of_apply, minkowskiDiag]
  norm_num
  ring

theorem smooth_ttPlaneWave {fPlus fCross : ℝ → ℝ}
    (hfP : ContDiff ℝ ∞ fPlus) (hfC : ContDiff ℝ ∞ fCross) :
    Smooth univ (ttPlaneWave fPlus fCross) := by
  have hph : ContDiff ℝ ∞ (fun y : Fin 4 → ℝ => y 0 - y 3) :=
    (ContinuousLinearMap.proj (0 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff.sub
      (ContinuousLinearMap.proj (3 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff
  intro a b
  exact (((hfP.comp hph).mul contDiff_const).add ((hfC.comp hph).mul contDiff_const)).contDiffOn

theorem ttPlaneWave_symm (fPlus fCross : ℝ → ℝ) (x : Fin 4 → ℝ) :
    (ttPlaneWave fPlus fCross x)ᵀ = ttPlaneWave fPlus fCross x := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [ttPlaneWave, plusPol, crossPol]

theorem ttPlaneWave_tt_and_harmonic {fPlus fCross : ℝ → ℝ}
    (hfP : ContDiff ℝ ∞ fPlus) (hfC : ContDiff ℝ ∞ fCross) (x : Fin 4 → ℝ) :
    (∀ μ : Fin 4, ttPlaneWave fPlus fCross x 0 μ = 0) ∧
    (∀ μ : Fin 4, ttPlaneWave fPlus fCross x 3 μ = 0) ∧
    metricTraceFlat (ttPlaneWave fPlus fCross) x = 0 ∧
    traceReversed (ttPlaneWave fPlus fCross) x = ttPlaneWave fPlus fCross x ∧
    (∀ μ : Fin 4, lorenzDiv (ttPlaneWave fPlus fCross) μ x = 0) := by
  have h0 : ∀ y μ, ttPlaneWave fPlus fCross y 0 μ = 0 := fun y μ => by
    fin_cases μ <;> simp [ttPlaneWave, plusPol, crossPol]
  have h3 : ∀ y μ, ttPlaneWave fPlus fCross y 3 μ = 0 := fun y μ => by
    fin_cases μ <;> simp [ttPlaneWave, plusPol, crossPol]
  have htr : ∀ y, metricTraceFlat (ttPlaneWave fPlus fCross) y = 0 := fun y => by
    rw [metricTraceFlat_eq_diag]
    simp [Fin.sum_univ_four, ttPlaneWave, plusPol, crossPol, minkowskiMat, minkowskiDiag]
  have hrev : ∀ y, traceReversed (ttPlaneWave fPlus fCross) y = ttPlaneWave fPlus fCross y :=
    fun y => by simp [traceReversed, htr y]
  have hph1 : ∀ (f : ℝ → ℝ), ContDiff ℝ ∞ f →
      (fun y : Fin 4 → ℝ => f (y 0 - y 3)) = fun y => f (1 * y 0 - y 3) := fun f _ => by
    ext y; simp
  have hpd_space : ∀ a μ : Fin 4, a = 1 ∨ a = 2 →
      pd a (fun y => ttPlaneWave fPlus fCross y a μ) x = 0 := by
    intro a μ ha
    have hL : ContDiff ℝ ∞ (fun y : Fin 4 → ℝ => y 0 - y 3) :=
      (ContinuousLinearMap.proj (0 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff.sub
        (ContinuousLinearMap.proj (3 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff
    have hdP : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => fPlus (y 0 - y 3)) x :=
      (hfP.comp hL).differentiable (by simp) x
    have hdC : DifferentiableAt ℝ (fun y : Fin 4 → ℝ => fCross (y 0 - y 3)) x :=
      (hfC.comp hL).differentiable (by simp) x
    have hpa : pd a (fun y : Fin 4 → ℝ => fPlus (y 0 - y 3)) x = 0 := by
      rw [hph1 fPlus hfP, pd_wavePhase 1 hfP a x]
      rcases ha with rfl | rfl <;> simp
    have hca : pd a (fun y : Fin 4 → ℝ => fCross (y 0 - y 3)) x = 0 := by
      rw [hph1 fCross hfC, pd_wavePhase 1 hfC a x]
      rcases ha with rfl | rfl <;> simp
    change pd a (fun y => fPlus (y 0 - y 3) * plusPol a μ + fCross (y 0 - y 3) * crossPol a μ) x = 0
    rw [pd_add (hdP.fun_mul (differentiableAt_const _)) (hdC.fun_mul (differentiableAt_const _)),
      pd_mul hdP (differentiableAt_const _), pd_mul hdC (differentiableAt_const _),
      pd_const, pd_const, hpa, hca]
    ring
  refine ⟨h0 x, h3 x, htr x, hrev x, fun μ => ?_⟩
  rw [lorenzDiv_eq_diag]
  simp only [hrev, Fin.sum_univ_four]
  have hp0 : pd 0 (fun y => ttPlaneWave fPlus fCross y 0 μ) x = 0 := by
    rw [pd_congr isOpen_univ (fun y _ => h0 y μ) (mem_univ x) 0, pd_const]
  have hp3 : pd 3 (fun y => ttPlaneWave fPlus fCross y 3 μ) x = 0 := by
    rw [pd_congr isOpen_univ (fun y _ => h3 y μ) (mem_univ x) 3, pd_const]
  rw [hp0, hp3, hpd_space 1 μ (Or.inl rfl), hpd_space 2 μ (Or.inr rfl)]
  ring

theorem ttPlaneWave_linearized_vacuum_einstein {fPlus fCross : ℝ → ℝ}
    (hfP : ContDiff ℝ ∞ fPlus) (hfC : ContDiff ℝ ∞ fCross) (x : Fin 4 → ℝ) (b d : Fin 4) :
    HasDerivAt (fun ε => ricci (perturbedMetric (ttPlaneWave fPlus fCross) ε) b d x) 0 0 ∧
    HasDerivAt (fun ε => einsteinMatrix (perturbedMetric (ttPlaneWave fPlus fCross) ε) x b d)
      0 0 := by
  have hh := smooth_ttPlaneWave hfP hfC
  have hsymm : ∀ y ∈ (univ : Set (Fin 4 → ℝ)),
      (ttPlaneWave fPlus fCross y)ᵀ = ttPlaneWave fPlus fCross y :=
    fun y _ => ttPlaneWave_symm fPlus fCross y
  have hharm : ∀ y ∈ (univ : Set (Fin 4 → ℝ)), ∀ μ : Fin 4,
      lorenzDiv (ttPlaneWave fPlus fCross) μ y = 0 :=
    fun y _ => (ttPlaneWave_tt_and_harmonic hfP hfC y).2.2.2.2
  have hbox_ph : ∀ (f : ℝ → ℝ), ContDiff ℝ ∞ f →
      flatDalembertian (fun y : Fin 4 → ℝ => f (y 0 - y 3)) x = 0 := fun f hf => by
    have h1 : (fun y : Fin 4 → ℝ => f (y 0 - y 3)) = fun y => f (1 * y 0 - y 3) := by
      ext y; simp
    rw [h1, flatDalembertian_wavePhase 1 hf x]
    ring
  have hbox_entry : flatDalembertian (fun y => ttPlaneWave fPlus fCross y b d) x = 0 := by
    have hL : ContDiff ℝ ∞ (fun y : Fin 4 → ℝ => y 0 - y 3) :=
      (ContinuousLinearMap.proj (0 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff.sub
        (ContinuousLinearMap.proj (3 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff
    have hpd2 : ∀ a : Fin 4, pd a (pd a (fun y => ttPlaneWave fPlus fCross y b d)) x =
        plusPol b d * pd a (pd a (fun y : Fin 4 → ℝ => fPlus (y 0 - y 3))) x +
          crossPol b d * pd a (pd a (fun y : Fin 4 → ℝ => fCross (y 0 - y 3))) x := by
      intro a
      have h1 : pd a (fun y => ttPlaneWave fPlus fCross y b d) =
          fun y => plusPol b d * pd a (fun z : Fin 4 → ℝ => fPlus (z 0 - z 3)) y +
            crossPol b d * pd a (fun z : Fin 4 → ℝ => fCross (z 0 - z 3)) y := by
        ext y
        have hdP : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => fPlus (z 0 - z 3)) y :=
          (hfP.comp hL).differentiable (by simp) y
        have hdC : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => fCross (z 0 - z 3)) y :=
          (hfC.comp hL).differentiable (by simp) y
        change pd a (fun z => fPlus (z 0 - z 3) * plusPol b d +
            fCross (z 0 - z 3) * crossPol b d) y = _
        rw [pd_add (hdP.fun_mul (differentiableAt_const _))
            (hdC.fun_mul (differentiableAt_const _)),
          pd_mul hdP (differentiableAt_const _), pd_mul hdC (differentiableAt_const _),
          pd_const, pd_const]
        ring
      have hdpP : DifferentiableAt ℝ (pd a (fun z : Fin 4 → ℝ => fPlus (z 0 - z 3))) x :=
        differentiableAt_of_smoothOn isOpen_univ
          (smooth_pd isOpen_univ (hfP.comp hL).contDiffOn a) (mem_univ x)
      have hdpC : DifferentiableAt ℝ (pd a (fun z : Fin 4 → ℝ => fCross (z 0 - z 3))) x :=
        differentiableAt_of_smoothOn isOpen_univ
          (smooth_pd isOpen_univ (hfC.comp hL).contDiffOn a) (mem_univ x)
      rw [h1, pd_add (hdpP.const_mul _) (hdpC.const_mul _),
        pd_const_mul _ hdpP, pd_const_mul _ hdpC]
    unfold flatDalembertian
    simp only [hpd2, mul_add, Finset.sum_add_distrib]
    have hP0 : ∑ a : Fin 4, minkowskiMat a a *
        (plusPol b d * pd a (pd a (fun y : Fin 4 → ℝ => fPlus (y 0 - y 3))) x) = 0 := by
      have : ∑ a : Fin 4, minkowskiMat a a *
          (plusPol b d * pd a (pd a (fun y : Fin 4 → ℝ => fPlus (y 0 - y 3))) x) =
          plusPol b d * flatDalembertian (fun y : Fin 4 → ℝ => fPlus (y 0 - y 3)) x := by
        unfold flatDalembertian
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring
      rw [this, hbox_ph fPlus hfP, mul_zero]
    have hC0 : ∑ a : Fin 4, minkowskiMat a a *
        (crossPol b d * pd a (pd a (fun y : Fin 4 → ℝ => fCross (y 0 - y 3))) x) = 0 := by
      have : ∑ a : Fin 4, minkowskiMat a a *
          (crossPol b d * pd a (pd a (fun y : Fin 4 → ℝ => fCross (y 0 - y 3))) x) =
          crossPol b d * flatDalembertian (fun y : Fin 4 → ℝ => fCross (y 0 - y 3)) x := by
        unfold flatDalembertian
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring
      rw [this, hbox_ph fCross hfC, mul_zero]
    rw [hP0, hC0, add_zero]
  have hrev_eq : (fun y => traceReversed (ttPlaneWave fPlus fCross) y b d) =
      fun y => ttPlaneWave fPlus fCross y b d := by
    ext y
    rw [(ttPlaneWave_tt_and_harmonic hfP hfC y).2.2.2.1]
  constructor
  · have h := hasDerivAt_ricci_harmonic_gauge isOpen_univ hh hsymm hharm (mem_univ x) b d
    rwa [hbox_entry, mul_zero] at h
  · have h := hasDerivAt_einsteinMatrix_harmonic_gauge isOpen_univ hh hsymm hharm (mem_univ x) b d
    rwa [hrev_eq, hbox_entry, mul_zero] at h

theorem ttPlaneWave_tidal_quadrupole {fPlus fCross : ℝ → ℝ}
    (hfP : ContDiff ℝ ∞ fPlus) (hfC : ContDiff ℝ ∞ fCross) (x : Fin 4 → ℝ) :
    HasDerivAt (fun ε => loweredRiemann (perturbedMetric (ttPlaneWave fPlus fCross) ε) 0 1 0 1 x)
      (-(1 / 2) * deriv (deriv fPlus) (x 0 - x 3)) 0 ∧
    HasDerivAt (fun ε => loweredRiemann (perturbedMetric (ttPlaneWave fPlus fCross) ε) 0 2 0 2 x)
      ((1 / 2) * deriv (deriv fPlus) (x 0 - x 3)) 0 ∧
    HasDerivAt (fun ε => loweredRiemann (perturbedMetric (ttPlaneWave fPlus fCross) ε) 0 1 0 2 x)
      (-(1 / 2) * deriv (deriv fCross) (x 0 - x 3)) 0 ∧
    HasDerivAt (fun ε => loweredRiemann (perturbedMetric (ttPlaneWave fPlus fCross) ε) 0 2 0 1 x)
      (-(1 / 2) * deriv (deriv fCross) (x 0 - x 3)) 0 ∧
    (∀ j : Fin 4, HasDerivAt
      (fun ε => loweredRiemann (perturbedMetric (ttPlaneWave fPlus fCross) ε) 0 3 0 j x) 0 0) := by
  have hh := smooth_ttPlaneWave hfP hfC
  have hsymm : ∀ y ∈ (univ : Set (Fin 4 → ℝ)),
      (ttPlaneWave fPlus fCross y)ᵀ = ttPlaneWave fPlus fCross y :=
    fun y _ => ttPlaneWave_symm fPlus fCross y
  have hsp : ∀ y ∈ (univ : Set (Fin 4 → ℝ)), ∀ μ : Fin 4,
      ttPlaneWave fPlus fCross y 0 μ = 0 :=
    fun y _ => (ttPlaneWave_tt_and_harmonic hfP hfC y).1
  have hpd2 : ∀ (f : ℝ → ℝ), ContDiff ℝ ∞ f →
      pd 0 (pd 0 (fun y : Fin 4 → ℝ => f (y 0 - y 3))) x = deriv (deriv f) (x 0 - x 3) := by
    intro f hf
    have h1 : (fun y : Fin 4 → ℝ => f (y 0 - y 3)) = fun y => f (1 * y 0 - y 3) := by
      ext y; simp
    rw [h1, pd2_wavePhase 1 hf 0 0 x]
    simp
  have h11 : (fun y => ttPlaneWave fPlus fCross y 1 1) = fun y => fPlus (y 0 - y 3) := by
    ext y; simp [ttPlaneWave, plusPol, crossPol]
  have h22 : (fun y => ttPlaneWave fPlus fCross y 2 2) = fun y => -(fPlus (y 0 - y 3)) := by
    ext y; simp [ttPlaneWave, plusPol, crossPol]
  have h12 : (fun y => ttPlaneWave fPlus fCross y 1 2) = fun y => fCross (y 0 - y 3) := by
    ext y; simp [ttPlaneWave, plusPol, crossPol]
  have h21 : (fun y => ttPlaneWave fPlus fCross y 2 1) = fun y => fCross (y 0 - y 3) := by
    ext y; simp [ttPlaneWave, plusPol, crossPol]
  have h3j : ∀ j : Fin 4, (fun y => ttPlaneWave fPlus fCross y 3 j) = fun _ => 0 := fun j => by
    ext y; exact (ttPlaneWave_tt_and_harmonic hfP hfC y).2.1 j
  refine ⟨?_, ?_, ?_, ?_, fun j => ?_⟩
  · have h := (hasDerivAt_tt_tidal_riemann isOpen_univ hh hsymm hsp (mem_univ x) (i := 1) (j := 1)
      (by decide)).2
    rwa [h11, hpd2 fPlus hfP] at h
  · have h := (hasDerivAt_tt_tidal_riemann isOpen_univ hh hsymm hsp (mem_univ x) (i := 2) (j := 2)
      (by decide)).2
    have hneg : pd 0 (pd 0 (fun y : Fin 4 → ℝ => -(fPlus (y 0 - y 3)))) x =
        -deriv (deriv fPlus) (x 0 - x 3) := by
      have hL : ContDiff ℝ ∞ (fun y : Fin 4 → ℝ => y 0 - y 3) :=
        (ContinuousLinearMap.proj (0 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff.sub
          (ContinuousLinearMap.proj (3 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff
      have hinner : pd 0 (fun y : Fin 4 → ℝ => -(fPlus (y 0 - y 3))) =
          fun y => (-1 : ℝ) * pd 0 (fun z : Fin 4 → ℝ => fPlus (z 0 - z 3)) y := by
        ext y
        have hd : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => fPlus (z 0 - z 3)) y :=
          (hfP.comp hL).differentiable (by simp) y
        have : (fun z : Fin 4 → ℝ => -(fPlus (z 0 - z 3))) =
            fun z => (-1 : ℝ) * fPlus (z 0 - z 3) := by ext z; ring
        rw [this, pd_const_mul (-1) hd]
      have hdp : DifferentiableAt ℝ (pd 0 (fun z : Fin 4 → ℝ => fPlus (z 0 - z 3))) x :=
        differentiableAt_of_smoothOn isOpen_univ
          (smooth_pd isOpen_univ (hfP.comp hL).contDiffOn 0) (mem_univ x)
      rw [hinner, pd_const_mul (-1) hdp, hpd2 fPlus hfP]
      ring
    rw [h22, hneg] at h
    convert h using 1
    ring
  · have h := (hasDerivAt_tt_tidal_riemann isOpen_univ hh hsymm hsp (mem_univ x) (i := 1) (j := 2)
      (by decide)).2
    rwa [h12, hpd2 fCross hfC] at h
  · have h := (hasDerivAt_tt_tidal_riemann isOpen_univ hh hsymm hsp (mem_univ x) (i := 2) (j := 1)
      (by decide)).2
    rwa [h21, hpd2 fCross hfC] at h
  · have h := (hasDerivAt_tt_tidal_riemann isOpen_univ hh hsymm hsp (mem_univ x) (i := 3) (j := j)
      (by decide)).2
    have hz : pd 0 (pd 0 (fun _ : Fin 4 → ℝ => (0 : ℝ))) x = 0 := by
      have : pd 0 (fun _ : Fin 4 → ℝ => (0 : ℝ)) = fun _ => 0 := by ext y; exact pd_const 0 0
      rw [this, pd_const]
    rw [h3j j, hz, mul_zero] at h
    exact h

theorem linearized_gw_speed_of_light {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (v : ℝ) (x : Fin 4 → ℝ) :
    (∀ y μ, lorenzDiv (waveWithSpeed f v) μ y = 0) ∧
    HasDerivAt (fun ε => einsteinMatrix (perturbedMetric (waveWithSpeed f v) ε) x 1 1)
      (-(1 / 2) * (1 - v ^ 2) * deriv (deriv f) (v * x 0 - x 3)) 0 ∧
    (deriv (deriv f) (v * x 0 - x 3) ≠ 0 →
      (deriv (fun ε => einsteinMatrix (perturbedMetric (waveWithSpeed f v) ε) x 1 1) 0 = 0 ↔
        v = 1 ∨ v = -1)) := by
  have hL : ContDiff ℝ ∞ (fun y : Fin 4 → ℝ => v * y 0 - y 3) :=
    (contDiff_const.mul
      (ContinuousLinearMap.proj (0 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff).sub
      (ContinuousLinearMap.proj (3 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff
  have hh : Smooth univ (waveWithSpeed f v) := fun a b =>
    ((hf.comp hL).mul contDiff_const).contDiffOn
  have hsymm : ∀ y ∈ (univ : Set (Fin 4 → ℝ)), (waveWithSpeed f v y)ᵀ = waveWithSpeed f v y := by
    intro y _
    ext a b
    fin_cases a <;> fin_cases b <;> simp [waveWithSpeed, plusPol]
  have htr : ∀ y, metricTraceFlat (waveWithSpeed f v) y = 0 := fun y => by
    rw [metricTraceFlat_eq_diag]
    simp [Fin.sum_univ_four, waveWithSpeed, plusPol, minkowskiMat, minkowskiDiag]
  have hrev : ∀ y, traceReversed (waveWithSpeed f v) y = waveWithSpeed f v y := fun y => by
    simp [traceReversed, htr y]
  have hharm : ∀ y μ, lorenzDiv (waveWithSpeed f v) μ y = 0 := by
    intro y μ
    rw [lorenzDiv_eq_diag]
    simp only [hrev, Fin.sum_univ_four]
    have h0 : pd 0 (fun z => waveWithSpeed f v z 0 μ) y = 0 := by
      have : (fun z => waveWithSpeed f v z 0 μ) = fun _ => 0 := by
        ext z; fin_cases μ <;> simp [waveWithSpeed, plusPol]
      rw [this, pd_const]
    have h3 : pd 3 (fun z => waveWithSpeed f v z 3 μ) y = 0 := by
      have : (fun z => waveWithSpeed f v z 3 μ) = fun _ => 0 := by
        ext z; fin_cases μ <;> simp [waveWithSpeed, plusPol]
      rw [this, pd_const]
    have hsp : ∀ a : Fin 4, a = 1 ∨ a = 2 → pd a (fun z => waveWithSpeed f v z a μ) y = 0 := by
      intro a ha
      have hd : DifferentiableAt ℝ (fun z : Fin 4 → ℝ => f (v * z 0 - z 3)) y :=
        (hf.comp hL).differentiable (by simp) y
      have hpa : pd a (fun z : Fin 4 → ℝ => f (v * z 0 - z 3)) y = 0 := by
        rw [pd_wavePhase v hf a y]
        rcases ha with rfl | rfl <;> simp
      change pd a (fun z => f (v * z 0 - z 3) * plusPol a μ) y = 0
      rw [pd_mul hd (differentiableAt_const _), pd_const, hpa]
      ring
    rw [h0, h3, hsp 1 (Or.inl rfl), hsp 2 (Or.inr rfl)]
    ring
  have h11 : (fun y => traceReversed (waveWithSpeed f v) y 1 1) =
      fun y => f (v * y 0 - y 3) := by
    ext y; rw [hrev y]; simp [waveWithSpeed, plusPol]
  have hd : HasDerivAt (fun ε => einsteinMatrix (perturbedMetric (waveWithSpeed f v) ε) x 1 1)
      (-(1 / 2) * (1 - v ^ 2) * deriv (deriv f) (v * x 0 - x 3)) 0 := by
    have h := hasDerivAt_einsteinMatrix_harmonic_gauge isOpen_univ hh hsymm
      (fun y _ => hharm y) (mem_univ x) 1 1
    rw [h11, flatDalembertian_wavePhase v hf x] at h
    convert h using 1
    ring
  refine ⟨hharm, hd, fun hne => ?_⟩
  rw [hd.deriv]
  constructor
  · intro h0
    have hv : 1 - v ^ 2 = 0 := by
      have h1 : -(1 / 2) * (1 - v ^ 2) = 0 := (mul_eq_zero.1 h0).resolve_right hne
      linarith
    have hsq : v ^ 2 = 1 := by linarith
    exact sq_eq_one_iff.1 hsq
  · rintro (rfl | rfl) <;> ring

theorem sinusoidal_gw_polarizations_witness {A k : ℝ} (hA : A ≠ 0) (hk : k ≠ 0) :
    let f : ℝ → ℝ := fun u => A * Real.cos (k * u)
    let hPlus := ttPlaneWave f (fun _ => 0)
    let hCross := ttPlaneWave (fun _ => 0) f
    (∀ x μ ν, HasDerivAt (fun ε => einsteinMatrix (perturbedMetric hPlus ε) x μ ν) 0 0) ∧
    (∀ x μ ν, HasDerivAt (fun ε => einsteinMatrix (perturbedMetric hCross ε) x μ ν) 0 0) ∧
    (∀ x, HasDerivAt (fun ε => loweredRiemann (perturbedMetric hPlus ε) 0 1 0 1 x)
        (1 / 2 * A * k ^ 2 * Real.cos (k * (x 0 - x 3))) 0 ∧
      HasDerivAt (fun ε => loweredRiemann (perturbedMetric hPlus ε) 0 2 0 2 x)
        (-(1 / 2) * A * k ^ 2 * Real.cos (k * (x 0 - x 3))) 0 ∧
      HasDerivAt (fun ε => loweredRiemann (perturbedMetric hPlus ε) 0 1 0 2 x) 0 0) ∧
    (∀ x, HasDerivAt (fun ε => loweredRiemann (perturbedMetric hCross ε) 0 1 0 1 x) 0 0 ∧
      HasDerivAt (fun ε => loweredRiemann (perturbedMetric hCross ε) 0 2 0 2 x) 0 0 ∧
      HasDerivAt (fun ε => loweredRiemann (perturbedMetric hCross ε) 0 1 0 2 x)
        (1 / 2 * A * k ^ 2 * Real.cos (k * (x 0 - x 3))) 0) ∧
    deriv (fun ε => loweredRiemann (perturbedMetric hPlus ε) 0 1 0 1 0) 0 ≠ 0 ∧
    deriv (fun ε => loweredRiemann (perturbedMetric hCross ε) 0 1 0 2 0) 0 ≠ 0 ∧
    (∀ c₁ c₂ : ℝ, (∀ x, c₁ • hPlus x + c₂ • hCross x = 0) → c₁ = 0 ∧ c₂ = 0) := by
  intro f hPlus hCross
  have hf : ContDiff ℝ ∞ f :=
    contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  have hdf : ∀ u, deriv f u = -(A * k * Real.sin (k * u)) := fun u => by
    have h1 : HasDerivAt (fun t => k * t) (k * 1) u := (hasDerivAt_id u).const_mul k
    have h2 := (h1.cos).const_mul A
    rw [h2.deriv]; ring
  have hddf : ∀ u, deriv (deriv f) u = -(A * k ^ 2 * Real.cos (k * u)) := fun u => by
    have hfun : deriv f = fun t => -(A * k * Real.sin (k * t)) := funext hdf
    rw [hfun]
    have h1 : HasDerivAt (fun t => k * t) (k * 1) u := (hasDerivAt_id u).const_mul k
    have h2 := ((h1.sin).const_mul (A * k)).fun_neg
    rw [h2.deriv]; ring
  have hd0 : ∀ u, deriv (deriv (fun _ : ℝ => (0 : ℝ))) u = 0 := fun u => by
    have : deriv (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := funext fun _ => deriv_const _ _
    rw [this, deriv_const]
  have hP_tid : ∀ x,
      HasDerivAt (fun ε => loweredRiemann (perturbedMetric hPlus ε) 0 1 0 1 x)
        (1 / 2 * A * k ^ 2 * Real.cos (k * (x 0 - x 3))) 0 ∧
      HasDerivAt (fun ε => loweredRiemann (perturbedMetric hPlus ε) 0 2 0 2 x)
        (-(1 / 2) * A * k ^ 2 * Real.cos (k * (x 0 - x 3))) 0 ∧
      HasDerivAt (fun ε => loweredRiemann (perturbedMetric hPlus ε) 0 1 0 2 x) 0 0 := by
    intro x
    obtain ⟨h11, h22, h12, -, -⟩ := ttPlaneWave_tidal_quadrupole hf contDiff_const x
    rw [hddf] at h11 h22
    rw [hd0, mul_zero] at h12
    exact ⟨by convert h11 using 1; ring, by convert h22 using 1; ring, h12⟩
  have hC_tid : ∀ x,
      HasDerivAt (fun ε => loweredRiemann (perturbedMetric hCross ε) 0 1 0 1 x) 0 0 ∧
      HasDerivAt (fun ε => loweredRiemann (perturbedMetric hCross ε) 0 2 0 2 x) 0 0 ∧
      HasDerivAt (fun ε => loweredRiemann (perturbedMetric hCross ε) 0 1 0 2 x)
        (1 / 2 * A * k ^ 2 * Real.cos (k * (x 0 - x 3))) 0 := by
    intro x
    obtain ⟨h11, h22, h12, -, -⟩ := ttPlaneWave_tidal_quadrupole contDiff_const hf x
    rw [hd0, mul_zero] at h11 h22
    rw [hddf] at h12
    exact ⟨h11, h22, by convert h12 using 1; ring⟩
  have hne : 1 / 2 * A * k ^ 2 * Real.cos (k * ((0 : Fin 4 → ℝ) 0 - (0 : Fin 4 → ℝ) 3)) ≠ 0 := by
    simp only [Pi.zero_apply, sub_self, mul_zero, Real.cos_zero, mul_one]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hA) (pow_ne_zero 2 hk)
  refine ⟨fun x μ ν => (ttPlaneWave_linearized_vacuum_einstein hf contDiff_const x μ ν).2,
    fun x μ ν => (ttPlaneWave_linearized_vacuum_einstein contDiff_const hf x μ ν).2,
    hP_tid, hC_tid,
    by rw [(hP_tid 0).1.deriv]; exact hne,
    by rw [(hC_tid 0).2.2.deriv]; exact hne,
    fun c₁ c₂ hlin => ?_⟩
  have h0 := hlin 0
  simp only [hPlus, hCross, ttPlaneWave, Pi.zero_apply, sub_self, zero_smul, add_zero, zero_add,
    smul_smul, f, mul_zero, Real.cos_zero, mul_one] at h0
  obtain ⟨h1, h2⟩ := plusPol_crossPol_linearIndependent (c₁ * A) (c₂ * A) h0
  exact ⟨(mul_eq_zero.1 h1).resolve_right hA, (mul_eq_zero.1 h2).resolve_right hA⟩

end TTPlaneWaves

end PhysProof.LinearizedGravitationalWaves

namespace PhysProof.LinearizedGravitationalWaves
assert_no_sorry hasDerivAt_christoffel_perturbed
assert_no_sorry hasDerivAt_riemann_perturbed
assert_no_sorry hasDerivAt_loweredRiemann_perturbed
assert_no_sorry hasDerivAt_ricci_perturbed
assert_no_sorry hasDerivAt_scalarCurvature_perturbed
assert_no_sorry hasDerivAt_einsteinMatrix_perturbed
assert_no_sorry linRicci_eq_dalembertian_add_lorenz
assert_no_sorry linEinstein_eq_dalembertian_add_lorenz
assert_no_sorry hasDerivAt_einsteinMatrix_harmonic_gauge
assert_no_sorry linearized_vacuum_einstein_iff_wave_eq_harmonic_gauge
assert_no_sorry hasDerivAt_tt_tidal_riemann
assert_no_sorry plusPol_crossPol_linearIndependent
assert_no_sorry ttPlaneWave_tt_and_harmonic
assert_no_sorry ttPlaneWave_linearized_vacuum_einstein
assert_no_sorry ttPlaneWave_tidal_quadrupole
assert_no_sorry linearized_gw_speed_of_light
assert_no_sorry sinusoidal_gw_polarizations_witness
assert_pure_kernel hasDerivAt_christoffel_perturbed
assert_pure_kernel hasDerivAt_riemann_perturbed
assert_pure_kernel hasDerivAt_loweredRiemann_perturbed
assert_pure_kernel hasDerivAt_ricci_perturbed
assert_pure_kernel hasDerivAt_scalarCurvature_perturbed
assert_pure_kernel hasDerivAt_einsteinMatrix_perturbed
assert_pure_kernel linRicci_eq_dalembertian_add_lorenz
assert_pure_kernel linEinstein_eq_dalembertian_add_lorenz
assert_pure_kernel hasDerivAt_einsteinMatrix_harmonic_gauge
assert_pure_kernel linearized_vacuum_einstein_iff_wave_eq_harmonic_gauge
assert_pure_kernel hasDerivAt_tt_tidal_riemann
assert_pure_kernel plusPol_crossPol_linearIndependent
assert_pure_kernel ttPlaneWave_tt_and_harmonic
assert_pure_kernel ttPlaneWave_linearized_vacuum_einstein
assert_pure_kernel ttPlaneWave_tidal_quadrupole
assert_pure_kernel linearized_gw_speed_of_light
assert_pure_kernel sinusoidal_gw_polarizations_witness
end PhysProof.LinearizedGravitationalWaves
