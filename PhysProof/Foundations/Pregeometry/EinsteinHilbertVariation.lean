import PhysProof.Linter
import PhysProof.Physics.Gravity.ContractedBianchi
import PhysProof.Physics.Gravity.CurvedDivergenceTheorem
import PhysProof.Physics.Gravity.CurvedNullToTensor
import PhysProof.Physics.Gravity.LinearizedGravitationalWaves
import PhysProof.Physics.Gravity.SchwarzschildVacuum
import PhysProof.Physics.Gravity.ChargedAndDeSitterBlackHoles
import PhysProof.Foundations.Pregeometry.CurvedVolumeMetricRecovery
import PhysProof.Util.AssertPureKernel
import PhysProof.Foundations.Metatheory.StatementCoupling
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Util.AssertNoSorry

/-! Einstein-Hilbert Variation — First variation of ∫ R√|det g| and ∫ (R - 2Λ)√|det g| matches G = 0 and G + Λg = 0 on one patch of arbitrary signature; classical vacuum/Λ action only, no boundary or matter terms. -/

noncomputable section

open Set Filter Topology Matrix MeasureTheory
open PhysProof.CoordinateCurvature
open PhysProof.CurvedDivergenceTheorem
open scoped ContDiff

namespace PhysProof.Pregeometry.EinsteinHilbertVariation

section GeneralMetricLinearization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def metricPerturb (g v : (ι → ℝ) → Matrix ι ι ℝ) (ε : ℝ) (x : ι → ℝ) : Matrix ι ι ℝ :=
  g x + ε • v x

def einsteinTensor (g : (ι → ℝ) → Matrix ι ι ℝ) (x : ι → ℝ) : Matrix ι ι ℝ :=
  ricciMatrix g x - (scalarCurvature g x / 2) • g x

def raisedEinstein (g : (ι → ℝ) → Matrix ι ι ℝ) (x : ι → ℝ) : Matrix ι ι ℝ :=
  raise2 g (einsteinTensor g) x

def varInv (g v : (ι → ℝ) → Matrix ι ι ℝ) (x : ι → ℝ) : Matrix ι ι ℝ :=
  -((g x)⁻¹ * v x * (g x)⁻¹)

def covDerivSymm2 (g v : (ι → ℝ) → Matrix ι ι ℝ) (c a b : ι) (x : ι → ℝ) : ℝ :=
  pd c (fun y => v y a b) x -
    ∑ e, christoffel g e c a x * v x e b -
    ∑ e, christoffel g e c b x * v x a e

def varChristoffel (g v : (ι → ℝ) → Matrix ι ι ℝ) (a b c : ι) (x : ι → ℝ) : ℝ :=
  1 / 2 * ∑ d, (g x)⁻¹ a d *
    (covDerivSymm2 g v b c d x + covDerivSymm2 g v c b d x - covDerivSymm2 g v d b c x)

def covDerivVarChristoffel (g v : (ι → ℝ) → Matrix ι ι ℝ) (c a d b : ι) (x : ι → ℝ) : ℝ :=
  pd c (varChristoffel g v a d b) x +
    ∑ e, christoffel g a c e x * varChristoffel g v e d b x -
    ∑ e, christoffel g e c d x * varChristoffel g v a e b x -
    ∑ e, christoffel g e c b x * varChristoffel g v a d e x

def varRiemann (g v : (ι → ℝ) → Matrix ι ι ℝ) (a b c d : ι) (x : ι → ℝ) : ℝ :=
  covDerivVarChristoffel g v c a d b x - covDerivVarChristoffel g v d a c b x

def varRicci (g v : (ι → ℝ) → Matrix ι ι ℝ) (b d : ι) (x : ι → ℝ) : ℝ :=
  ∑ a, varRiemann g v a b a d x

def palatiniVector (g v : (ι → ℝ) → Matrix ι ι ℝ) (x : ι → ℝ) (a : ι) : ℝ :=
  ∑ b, ∑ d, ((g x)⁻¹ b d * varChristoffel g v a d b x -
    (g x)⁻¹ b a * varChristoffel g v d d b x)

private theorem continuous_matrix_det_gen :
    Continuous (fun M : Matrix ι ι ℝ => M.det) := by
  have hdet : (fun N : Matrix ι ι ℝ => N.det) =
      fun N => ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) * ∏ i : ι, N (σ i) i := by
    ext N
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  fun_prop

private theorem continuous_matrix_adjugate_entry (a b : ι) :
    Continuous (fun M : Matrix ι ι ℝ => M.adjugate a b) := by
  have heq : (fun M : Matrix ι ι ℝ => M.adjugate a b) =
      fun M => (M.updateRow b (Pi.single a 1)).det := by
    ext M; simp [Matrix.adjugate_apply]
  rw [heq]
  refine continuous_matrix_det_gen.comp ?_
  refine continuous_pi fun i => continuous_pi fun j => ?_
  by_cases hib : i = b
  · subst hib
    simp only [Matrix.updateRow_self]
    exact continuous_const
  · simp only [Matrix.updateRow_ne hib]
    exact (continuous_apply j).comp (continuous_apply i)

omit [Fintype ι] [DecidableEq ι] in
private theorem continuous_add_smul_mat (A B : Matrix ι ι ℝ) :
    Continuous (fun ε : ℝ => A + ε • B) :=
  continuous_const.add (continuous_id.smul continuous_const)

private theorem eventually_det_add_smul_ne_zero {A B : Matrix ι ι ℝ} (hdet : A.det ≠ 0) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), (A + ε • B).det ≠ 0 := by
  have hcont : Continuous (fun ε : ℝ => (A + ε • B).det) :=
    continuous_matrix_det_gen.comp (continuous_add_smul_mat A B)
  have h0 : (A + (0 : ℝ) • B).det ≠ 0 := by simpa using hdet
  exact hcont.continuousAt.eventually_ne h0

private theorem continuousAt_inv_add_smul {A B : Matrix ι ι ℝ} (hdet : A.det ≠ 0) (a b : ι) :
    ContinuousAt (fun ε : ℝ => (A + ε • B)⁻¹ a b) 0 := by
  have hdet_cont : Continuous (fun ε : ℝ => (A + ε • B).det) :=
    continuous_matrix_det_gen.comp (continuous_add_smul_mat A B)
  have h0 : (A + (0 : ℝ) • B).det ≠ 0 := by simpa using hdet
  have hadj_cont : Continuous (fun ε : ℝ => (A + ε • B).adjugate a b) :=
    (continuous_matrix_adjugate_entry a b).comp (continuous_add_smul_mat A B)
  have hinv_eq : (fun ε : ℝ => (A + ε • B)⁻¹ a b) =
      fun ε => ((A + ε • B).det)⁻¹ * (A + ε • B).adjugate a b := by
    ext ε
    rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  rw [hinv_eq]
  exact (hdet_cont.continuousAt.inv₀ h0).mul hadj_cont.continuousAt

private theorem inv_add_smul_sub_eq {A B : Matrix ι ι ℝ} {ε : ℝ}
    (hdet : A.det ≠ 0) (hdetε : (A + ε • B).det ≠ 0) :
    (A + ε • B)⁻¹ - A⁻¹ = -ε • ((A + ε • B)⁻¹ * B * A⁻¹) := by
  have hA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet)
  have hεL : (A + ε • B)⁻¹ * (A + ε • B) = 1 :=
    Matrix.nonsing_inv_mul (A + ε • B) (isUnit_iff_ne_zero.mpr hdetε)
  have hεR : (A + ε • B) * (A + ε • B)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (A + ε • B) (isUnit_iff_ne_zero.mpr hdetε)
  have h0 : (A + ε • B) * ((A + ε • B)⁻¹ - A⁻¹) = -(ε • (B * A⁻¹)) := by
    rw [Matrix.mul_sub, hεR, Matrix.add_mul, hA, Matrix.smul_mul]
    abel
  have h1 := congrArg (fun M => (A + ε • B)⁻¹ * M) h0
  rw [← Matrix.mul_assoc, hεL, Matrix.one_mul, Matrix.mul_neg, Matrix.mul_smul,
    ← Matrix.mul_assoc, ← neg_smul] at h1
  exact h1

private theorem hasDerivAt_affine_zero (a b : ℝ) :
    HasDerivAt (fun ε : ℝ => a + ε * b) b 0 := by
  have h := (hasDerivAt_const (0 : ℝ) a).fun_add ((hasDerivAt_id' (0 : ℝ)).mul_const b)
  exact h.congr_deriv (by ring)

theorem hasDerivAt_inv_metricPerturb {U : Set (ι → ℝ)} {g v : (ι → ℝ) → Matrix ι ι ℝ}
    {x : ι → ℝ} (hg : IsMetricOn g U) (hx : x ∈ U) (a b : ι) :
    HasDerivAt (fun ε => (metricPerturb g v ε x)⁻¹ a b) (varInv g v x a b) 0 := by
  have hdet : (g x).det ≠ 0 := hg.det_ne_zero x hx
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hev : (fun t : ℝ => t⁻¹ • ((metricPerturb g v (0 + t) x)⁻¹ a b -
      (metricPerturb g v 0 x)⁻¹ a b)) =ᶠ[𝓝[≠] 0]
      fun t => -(((g x + t • v x)⁻¹ * v x * (g x)⁻¹) a b) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (eventually_det_add_smul_ne_zero (B := v x) hdet)] with t ht hdet_t
    have ht0 : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht
    have hsub := congrFun (congrFun (inv_add_smul_sub_eq hdet hdet_t) a) b
    simp only [metricPerturb, zero_add, zero_smul, add_zero, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul] at hsub ⊢
    rw [hsub]
    field_simp [ht0]
  have hcont : ContinuousAt (fun t : ℝ => -(((g x + t • v x)⁻¹ * v x * (g x)⁻¹) a b)) 0 := by
    have h1 : (fun t : ℝ => -(((g x + t • v x)⁻¹ * v x * (g x)⁻¹) a b)) =
        fun t => -∑ k, (∑ m, (g x + t • v x)⁻¹ a m * v x m k) * (g x)⁻¹ k b := by
      ext t; simp [Matrix.mul_apply]
    rw [h1]
    refine ContinuousAt.neg ?_
    refine tendsto_finsetSum Finset.univ fun k _ => ?_
    refine ContinuousAt.mul ?_ continuousAt_const
    exact tendsto_finsetSum Finset.univ fun m _ =>
      (continuousAt_inv_add_smul hdet a m).mul continuousAt_const
  have hlim := (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm
  simpa only [zero_smul, add_zero, varInv, Matrix.neg_apply] using hlim

private theorem hasDerivAt_det_add_smul {A B : Matrix ι ι ℝ} (hdet : A.det ≠ 0) :
    HasDerivAt (fun ε : ℝ => (A + ε • B).det) (A.det * (A⁻¹ * B).trace) 0 := by
  have hmul : ∀ ε : ℝ, (A + ε • B).det = A.det * (1 + ε • (A⁻¹ * B)).det := fun ε => by
    rw [← Matrix.det_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mul]
  simpa only [hmul] using (Matrix.hasDerivAt_det_one_add_smul (A⁻¹ * B)).const_mul A.det

theorem hasDerivAt_volDensity_metricPerturb {U : Set (ι → ℝ)} {g v : (ι → ℝ) → Matrix ι ι ℝ}
    {x : ι → ℝ} (hg : IsMetricOn g U) (hx : x ∈ U) :
    HasDerivAt (fun ε => volDensity (metricPerturb g v ε) x)
      (1 / 2 * volDensity g x * matrixPairing (g x)⁻¹ (v x)) 0 := by
  have hdet : (g x).det ≠ 0 := hg.det_ne_zero x hx
  have hd : HasDerivAt (fun ε : ℝ => (metricPerturb g v ε x).det)
      ((g x).det * ((g x)⁻¹ * v x).trace) 0 := hasDerivAt_det_add_smul hdet
  have habs : HasDerivAt (fun ε : ℝ => |(metricPerturb g v ε x).det|)
      (|(g x).det| * ((g x)⁻¹ * v x).trace) 0 := by
    rcases lt_or_gt_of_ne hdet with hneg | hpos
    · have hev : (fun ε : ℝ => |(metricPerturb g v ε x).det|) =ᶠ[𝓝 0]
          fun ε => -(metricPerturb g v ε x).det := by
        have hlt : ∀ᶠ ε in 𝓝 (0 : ℝ), (metricPerturb g v ε x).det < 0 :=
          hd.continuousAt.eventually (gt_mem_nhds (by simpa [metricPerturb] using hneg))
        exact hlt.mono fun ε hε => abs_of_neg hε
      have hd' := hd.fun_neg.congr_of_eventuallyEq hev
      rw [abs_of_neg hneg]
      exact hd'.congr_deriv (by ring)
    · have hev : (fun ε : ℝ => |(metricPerturb g v ε x).det|) =ᶠ[𝓝 0]
          fun ε => (metricPerturb g v ε x).det := by
        have hgt : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < (metricPerturb g v ε x).det :=
          hd.continuousAt.eventually (lt_mem_nhds (by simpa [metricPerturb] using hpos))
        exact hgt.mono fun ε hε => abs_of_pos hε
      rw [abs_of_pos hpos]
      exact hd.congr_of_eventuallyEq hev
  have hne_abs : |(metricPerturb g v 0 x).det| ≠ 0 := by
    simpa [metricPerturb] using abs_ne_zero.mpr hdet
  have hsqrt := habs.sqrt hne_abs
  have htr : ((g x)⁻¹ * v x).trace = matrixPairing (g x)⁻¹ (v x) := by
    rw [Matrix.trace, matrixPairing]
    simp only [Matrix.diag, Matrix.mul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    have hinv_sym : (g x)⁻¹ a b = (g x)⁻¹ b a :=
      congrFun (congrFun (hg.inv_transpose hx) b) a
    rw [hinv_sym]
  have hsq : Real.sqrt |(g x).det| * Real.sqrt |(g x).det| = |(g x).det| :=
    Real.mul_self_sqrt (abs_nonneg _)
  have hsq_ne : Real.sqrt |(g x).det| ≠ 0 := (Real.sqrt_pos.2 (abs_pos.2 hdet)).ne'
  refine hsqrt.congr_deriv ?_
  simp only [metricPerturb, zero_smul, add_zero, volDensity, htr]
  field_simp [hsq_ne]
  linear_combination -(matrixPairing (g x)⁻¹ (v x)) * hsq

private theorem pd_metricPerturb {U : Set (ι → ℝ)} {g v : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : IsMetricOn g U) (hv : Smooth U v) {x : ι → ℝ} (hx : x ∈ U)
    (ε : ℝ) (c a b : ι) :
    pd c (fun y => metricPerturb g v ε y a b) x =
      pd c (fun y => g y a b) x + ε * pd c (fun y => v y a b) x := by
  have hgd := differentiableAt_of_smoothOn hg.isOpen (hg.smooth a b) hx
  have hvd := differentiableAt_of_smoothOn hg.isOpen (hv a b) hx
  change pd c (fun y => g y a b + ε * v y a b) x = _
  rw [pd_add hgd (hvd.const_mul ε), pd_const_mul ε hvd]

private theorem mpd_metricPerturb {U : Set (ι → ℝ)} {g v : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : IsMetricOn g U) (hv : Smooth U v) {x : ι → ℝ} (hx : x ∈ U) (ε : ℝ) (c : ι) :
    mpd c (metricPerturb g v ε) x = mpd c g x + ε • mpd c v x := by
  ext a b
  exact pd_metricPerturb hg hv hx ε c a b

private theorem metricPerturb_isMetricOn_local {U : Set (ι → ℝ)} {g v : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : IsMetricOn g U) (hv : Smooth U v) (hvsym : ∀ y ∈ U, (v y)ᵀ = v y)
    {x : ι → ℝ} (hx : x ∈ U) {ε : ℝ} (hdet : (metricPerturb g v ε x).det ≠ 0) :
    ∃ V : Set (ι → ℝ), V ⊆ U ∧ x ∈ V ∧ IsMetricOn (metricPerturb g v ε) V := by
  let V : Set (ι → ℝ) := U ∩ {y | (metricPerturb g v ε y).det ≠ 0}
  have hsmooth : Smooth U (metricPerturb g v ε) := fun a b =>
    (hg.smooth a b).add (contDiffOn_const.mul (hv a b))
  have hdet_cont : ContinuousOn (fun y => (metricPerturb g v ε y).det) U :=
    (smoothOn_det hsmooth).continuousOn
  have hVopen : IsOpen V := hdet_cont.isOpen_inter_preimage hg.isOpen isOpen_ne
  refine ⟨V, inter_subset_left, ⟨hx, hdet⟩, ?_⟩
  refine ⟨hVopen, fun a b => (hsmooth a b).mono inter_subset_left, fun y hy => ?_,
    fun y hy => hy.2⟩
  simp only [metricPerturb, Matrix.transpose_add, Matrix.transpose_smul, hg.symm y hy.1,
    hvsym y hy.1]

private theorem mpd_inv_metricPerturb {U : Set (ι → ℝ)} {g v : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : IsMetricOn g U) (hv : Smooth U v) (hvsym : ∀ y ∈ U, (v y)ᵀ = v y)
    {x : ι → ℝ} (hx : x ∈ U) {ε : ℝ} (hdet : (metricPerturb g v ε x).det ≠ 0) (c : ι) :
    mpd c (fun y => (metricPerturb g v ε y)⁻¹) x =
      -((metricPerturb g v ε x)⁻¹ * (mpd c g x + ε • mpd c v x) *
        (metricPerturb g v ε x)⁻¹) := by
  obtain ⟨V, _, hxV, hgV⟩ := metricPerturb_isMetricOn_local hg hv hvsym hx hdet
  have h0 : mpd c (metricPerturb g v ε) x * (metricPerturb g v ε x)⁻¹ +
      metricPerturb g v ε x * mpd c (fun y => (metricPerturb g v ε y)⁻¹) x = 0 := by
    rw [← mpd_mul hgV.isOpen hgV.smooth hgV.smooth_inv hxV,
      mpd_congr hgV.isOpen (fun y hy => hgV.mul_inv hy) hxV, mpd_const]
  have h1 := congrArg (fun A => (metricPerturb g v ε x)⁻¹ * A) h0
  simp only [Matrix.mul_add, Matrix.mul_zero, ← Matrix.mul_assoc] at h1
  rw [hgV.inv_mul hxV, Matrix.one_mul] at h1
  rw [eq_neg_of_add_eq_zero_right h1, mpd_metricPerturb hg hv hx ε c]

private theorem mpd_inv_eq_neg_mul {U : Set (ι → ℝ)} {g : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : IsMetricOn g U) {x : ι → ℝ} (hx : x ∈ U) (c : ι) :
    mpd c (fun y => (g y)⁻¹) x = -((g x)⁻¹ * mpd c g x * (g x)⁻¹) := by
  have h0 : mpd c g x * (g x)⁻¹ + g x * mpd c (fun y => (g y)⁻¹) x = 0 := by
    rw [← mpd_mul hg.isOpen hg.smooth hg.smooth_inv hx,
      mpd_congr hg.isOpen (fun y hy => hg.mul_inv hy) hx, mpd_const]
  have h1 := congrArg (fun A => (g x)⁻¹ * A) h0
  simp only [Matrix.mul_add, Matrix.mul_zero, ← Matrix.mul_assoc] at h1
  rw [hg.inv_mul hx, Matrix.one_mul] at h1
  exact eq_neg_of_add_eq_zero_right h1

private theorem varChristoffel_eq_direct {U : Set (ι → ℝ)} {g v : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : IsMetricOn g U) {x : ι → ℝ} (hvsym : (v x)ᵀ = v x) (hx : x ∈ U) (a b c : ι) :
    varChristoffel g v a b c x =
      1 / 2 * ∑ d,
        (varInv g v x a d *
          (pd b (fun y => g y c d) x + pd c (fun y => g y b d) x - pd d (fun y => g y b c) x) +
        (g x)⁻¹ a d *
          (pd b (fun y => v y c d) x + pd c (fun y => v y b d) x - pd d (fun y => v y b c) x)) := by
  have hv_sym : ∀ p q, v x p q = v x q p := fun p q => congrFun (congrFun hvsym q) p
  have hcov : ∀ d, covDerivSymm2 g v b c d x + covDerivSymm2 g v c b d x -
      covDerivSymm2 g v d b c x =
      (pd b (fun y => v y c d) x + pd c (fun y => v y b d) x - pd d (fun y => v y b c) x) -
        2 * ∑ e, christoffel g e b c x * v x e d := by
    intro d
    unfold covDerivSymm2
    have h1 : ∑ e, christoffel g e b d x * v x c e = ∑ e, christoffel g e d b x * v x e c :=
      Finset.sum_congr rfl fun e _ => by rw [hg.christoffel_symm hx e b d, hv_sym c e]
    have h2 : ∑ e, christoffel g e c d x * v x b e = ∑ e, christoffel g e d c x * v x b e :=
      Finset.sum_congr rfl fun e _ => by rw [hg.christoffel_symm hx e c d]
    have h3 : ∑ e, christoffel g e c b x * v x e d = ∑ e, christoffel g e b c x * v x e d :=
      Finset.sum_congr rfl fun e _ => by rw [hg.christoffel_symm hx e c b]
    rw [h1, h2, h3]
    ring
  have hterm : 1 / 2 * ∑ d, varInv g v x a d *
      (pd b (fun y => g y c d) x + pd c (fun y => g y b d) x - pd d (fun y => g y b c) x) =
      -(∑ d, (g x)⁻¹ a d * ∑ e, christoffel g e b c x * v x e d) := by
    have hvi : ∀ d, varInv g v x a d =
        -∑ e, (∑ k, (g x)⁻¹ a k * v x k e) * (g x)⁻¹ e d := fun d => by
      simp [varInv, Matrix.mul_apply]
    simp only [hvi, neg_mul, Finset.sum_neg_distrib]
    rw [mul_neg]
    congr 1
    calc 1 / 2 * ∑ d, (∑ e, (∑ k, (g x)⁻¹ a k * v x k e) * (g x)⁻¹ e d) *
          (pd b (fun y => g y c d) x + pd c (fun y => g y b d) x - pd d (fun y => g y b c) x)
        = ∑ e, (∑ k, (g x)⁻¹ a k * v x k e) *
            (1 / 2 * ∑ d, (g x)⁻¹ e d *
              (pd b (fun y => g y c d) x + pd c (fun y => g y b d) x -
                pd d (fun y => g y b c) x)) := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun d _ =>
            Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ e, (∑ k, (g x)⁻¹ a k * v x k e) * christoffel g e b c x := by
          refine Finset.sum_congr rfl fun e _ => rfl
      _ = ∑ d, (g x)⁻¹ a d * ∑ e, christoffel g e b c x * v x e d := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => by
            rw [hv_sym d e]; ring
  unfold varChristoffel
  simp_rw [hcov]
  have hsplit : 1 / 2 * ∑ d, (g x)⁻¹ a d *
      ((pd b (fun y => v y c d) x + pd c (fun y => v y b d) x - pd d (fun y => v y b c) x) -
        2 * ∑ e, christoffel g e b c x * v x e d) =
      1 / 2 * ∑ d, (g x)⁻¹ a d *
        (pd b (fun y => v y c d) x + pd c (fun y => v y b d) x - pd d (fun y => v y b c) x) -
      ∑ d, (g x)⁻¹ a d * ∑ e, christoffel g e b c x * v x e d := by
    have hstep : ∑ d, (g x)⁻¹ a d *
        ((pd b (fun y => v y c d) x + pd c (fun y => v y b d) x - pd d (fun y => v y b c) x) -
          2 * ∑ e, christoffel g e b c x * v x e d) =
        (∑ d, (g x)⁻¹ a d *
          (pd b (fun y => v y c d) x + pd c (fun y => v y b d) x - pd d (fun y => v y b c) x)) -
        ∑ d, (g x)⁻¹ a d * (2 * ∑ e, christoffel g e b c x * v x e d) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun d _ => mul_sub _ _ _
    rw [hstep, mul_sub]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by ring
  have hrhs : 1 / 2 * ∑ d,
      (varInv g v x a d *
        (pd b (fun y => g y c d) x + pd c (fun y => g y b d) x - pd d (fun y => g y b c) x) +
      (g x)⁻¹ a d *
        (pd b (fun y => v y c d) x + pd c (fun y => v y b d) x - pd d (fun y => v y b c) x)) =
      1 / 2 * ∑ d, varInv g v x a d *
        (pd b (fun y => g y c d) x + pd c (fun y => g y b d) x - pd d (fun y => g y b c) x) +
      1 / 2 * ∑ d, (g x)⁻¹ a d *
        (pd b (fun y => v y c d) x + pd c (fun y => v y b d) x - pd d (fun y => v y b c) x) := by
    rw [Finset.sum_add_distrib, mul_add]
  rw [hsplit, hrhs, hterm]
  ring

theorem hasDerivAt_christoffel_metricPerturb {U : Set (ι → ℝ)} {g v : (ι → ℝ) → Matrix ι ι ℝ}
    {x : ι → ℝ} (hg : IsMetricOn g U) (hv : Smooth U v) (hvsym : (v x)ᵀ = v x)
    (hx : x ∈ U) (a b c : ι) :
    HasDerivAt (fun ε => christoffel (metricPerturb g v ε) a b c x)
      (varChristoffel g v a b c x) 0 := by
  let Lg : ι → ℝ := fun d =>
    pd b (fun y => g y c d) x + pd c (fun y => g y b d) x - pd d (fun y => g y b c) x
  let Lv : ι → ℝ := fun d =>
    pd b (fun y => v y c d) x + pd c (fun y => v y b d) x - pd d (fun y => v y b c) x
  have heq : (fun ε => christoffel (metricPerturb g v ε) a b c x) =
      fun ε => 1 / 2 * ∑ d, (metricPerturb g v ε x)⁻¹ a d * (Lg d + ε * Lv d) := by
    ext ε
    unfold christoffel
    congr 1
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [pd_metricPerturb hg hv hx, Lg, Lv]
    ring
  rw [heq, varChristoffel_eq_direct hg hvsym hx a b c]
  have hterm : ∀ d, HasDerivAt
      (fun ε => (metricPerturb g v ε x)⁻¹ a d * (Lg d + ε * Lv d))
      (varInv g v x a d * Lg d + (g x)⁻¹ a d * Lv d) 0 := fun d => by
    have hm := (hasDerivAt_inv_metricPerturb (v := v) hg hx a d).fun_mul
      (hasDerivAt_affine_zero (Lg d) (Lv d))
    refine hm.congr_deriv ?_
    simp only [metricPerturb, zero_smul, add_zero, zero_mul]
  have hsum := HasDerivAt.fun_sum fun d (_ : d ∈ Finset.univ) => hterm d
  exact hsum.const_mul (1 / 2)

private theorem mpd_varInv {U : Set (ι → ℝ)} {g v : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : IsMetricOn g U) (hv : Smooth U v) {x : ι → ℝ} (hx : x ∈ U) (c : ι) :
    mpd c (varInv g v) x =
      (g x)⁻¹ * mpd c g x * (g x)⁻¹ * v x * (g x)⁻¹ -
        (g x)⁻¹ * mpd c v x * (g x)⁻¹ +
        (g x)⁻¹ * v x * (g x)⁻¹ * mpd c g x * (g x)⁻¹ := by
  have hzero : Smooth U (fun _ : ι → ℝ => (0 : Matrix ι ι ℝ)) := fun _ _ => contDiffOn_const
  have hprod : Smooth U (fun y => (g y)⁻¹ * v y * (g y)⁻¹) :=
    (hg.smooth_inv.mul hv).mul hg.smooth_inv
  have hneg : mpd c (varInv g v) x = -mpd c (fun y => (g y)⁻¹ * v y * (g y)⁻¹) x := by
    have h1 := mpd_congr hg.isOpen (M := varInv g v)
      (N := fun y => 0 - (g y)⁻¹ * v y * (g y)⁻¹) (fun y _ => by simp [varInv]) hx c
    rw [h1, mpd_sub hg.isOpen hzero hprod hx c, mpd_const, zero_sub]
  rw [hneg, mpd_mul hg.isOpen (hg.smooth_inv.mul hv) hg.smooth_inv hx c,
    mpd_mul hg.isOpen hg.smooth_inv hv hx c, mpd_inv_eq_neg_mul hg hx c]
  noncomm_ring

private theorem hasDerivAt_pd_inv_metricPerturb {U : Set (ι → ℝ)} {g v : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : IsMetricOn g U) (hv : Smooth U v) (hvsym : ∀ y ∈ U, (v y)ᵀ = v y)
    {x : ι → ℝ} (hx : x ∈ U) (c a k : ι) :
    HasDerivAt (fun ε => pd c (fun y => (metricPerturb g v ε y)⁻¹ a k) x)
      (pd c (fun y => varInv g v y a k) x) 0 := by
  have hdet : (g x).det ≠ 0 := hg.det_ne_zero x hx
  have hev : (fun ε => pd c (fun y => (metricPerturb g v ε y)⁻¹ a k) x) =ᶠ[𝓝 (0 : ℝ)]
      fun ε => -∑ q, (∑ p, (metricPerturb g v ε x)⁻¹ a p *
        (pd c (fun y => g y p q) x + ε * pd c (fun y => v y p q) x)) *
          (metricPerturb g v ε x)⁻¹ q k := by
    filter_upwards [eventually_det_add_smul_ne_zero (B := v x) hdet] with ε hdetε
    have hm := congrFun (congrFun (mpd_inv_metricPerturb hg hv hvsym hx hdetε c) a) k
    simpa only [mpd, Matrix.of_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul] using hm
  have hterm : ∀ q, HasDerivAt
      (fun ε => (∑ p, (metricPerturb g v ε x)⁻¹ a p *
        (pd c (fun y => g y p q) x + ε * pd c (fun y => v y p q) x)) *
          (metricPerturb g v ε x)⁻¹ q k)
      ((∑ p, (varInv g v x a p * pd c (fun y => g y p q) x +
        (g x)⁻¹ a p * pd c (fun y => v y p q) x)) * (g x)⁻¹ q k +
        (∑ p, (g x)⁻¹ a p * pd c (fun y => g y p q) x) * varInv g v x q k) 0 := by
    intro q
    have hinner : ∀ p, HasDerivAt
        (fun ε => (metricPerturb g v ε x)⁻¹ a p *
          (pd c (fun y => g y p q) x + ε * pd c (fun y => v y p q) x))
        (varInv g v x a p * pd c (fun y => g y p q) x +
          (g x)⁻¹ a p * pd c (fun y => v y p q) x) 0 := fun p => by
      have hm := (hasDerivAt_inv_metricPerturb (v := v) hg hx a p).fun_mul
        (hasDerivAt_affine_zero (pd c (fun y => g y p q) x) (pd c (fun y => v y p q) x))
      refine hm.congr_deriv ?_
      simp only [metricPerturb, zero_smul, add_zero, zero_mul]
    have hsum := HasDerivAt.fun_sum fun p (_ : p ∈ Finset.univ) => hinner p
    have hm := hsum.fun_mul (hasDerivAt_inv_metricPerturb (v := v) hg hx q k)
    refine hm.congr_deriv ?_
    simp only [metricPerturb, zero_smul, add_zero, zero_mul]
  have hderiv := (HasDerivAt.fun_sum fun q (_ : q ∈ Finset.univ) => hterm q).fun_neg
  have hderiv' := hderiv.congr_of_eventuallyEq hev
  refine hderiv'.congr_deriv ?_
  have hm := congrFun (congrFun (mpd_varInv hg hv hx c) a) k
  change _ = mpd c (varInv g v) x a k
  rw [hm]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, mpd, Matrix.of_apply, varInv,
    Matrix.neg_apply, neg_mul, mul_neg, add_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    Finset.sum_mul, Finset.mul_sum]
  have h2 : ∑ q, ∑ r, ∑ s, ∑ p,
      (g x)⁻¹ a p * pd c (fun y => g y p q) x * ((g x)⁻¹ q s * v x s r * (g x)⁻¹ r k) =
      ∑ r, ∑ s, ∑ q, ∑ p,
        (g x)⁻¹ a p * pd c (fun y => g y p q) x * (g x)⁻¹ q s * v x s r * (g x)⁻¹ r k := by
    calc ∑ q, ∑ r, ∑ s, ∑ p,
          (g x)⁻¹ a p * pd c (fun y => g y p q) x * ((g x)⁻¹ q s * v x s r * (g x)⁻¹ r k)
        = ∑ r, ∑ q, ∑ s, ∑ p,
          (g x)⁻¹ a p * pd c (fun y => g y p q) x * ((g x)⁻¹ q s * v x s r * (g x)⁻¹ r k) :=
          Finset.sum_comm
      _ = ∑ r, ∑ s, ∑ q, ∑ p,
          (g x)⁻¹ a p * pd c (fun y => g y p q) x * (g x)⁻¹ q s * v x s r * (g x)⁻¹ r k := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun q _ =>
            Finset.sum_congr rfl fun p _ => by ring
  rw [h2]
  ring

private theorem smooth_varInv {U : Set (ι → ℝ)} {g v : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : IsMetricOn g U) (hv : Smooth U v) : Smooth U (varInv g v) := by
  have h : Smooth U (fun y => (g y)⁻¹ * v y * (g y)⁻¹) :=
    (hg.smooth_inv.mul hv).mul hg.smooth_inv
  intro a b
  exact (h a b).neg

private theorem hasDerivAt_pd_christoffel_metricPerturb {U : Set (ι → ℝ)}
    {g v : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : IsMetricOn g U) (hv : Smooth U v) (hvsym : ∀ y ∈ U, (v y)ᵀ = v y)
    {x : ι → ℝ} (hx : x ∈ U) (c a d b : ι) :
    HasDerivAt (fun ε => pd c (christoffel (metricPerturb g v ε) a d b) x)
      (pd c (varChristoffel g v a d b) x) 0 := by
  let Lg : ι → (ι → ℝ) → ℝ := fun k y =>
    pd d (fun z => g z b k) y + pd b (fun z => g z d k) y - pd k (fun z => g z d b) y
  let Lv : ι → (ι → ℝ) → ℝ := fun k y =>
    pd d (fun z => v z b k) y + pd b (fun z => v z d k) y - pd k (fun z => v z d b) y
  have hLg_sm : ∀ k, ContDiffOn ℝ ∞ (Lg k) U := fun k =>
    ((smooth_pd hg.isOpen (hg.smooth b k) d).add (smooth_pd hg.isOpen (hg.smooth d k) b)).sub
      (smooth_pd hg.isOpen (hg.smooth d b) k)
  have hLv_sm : ∀ k, ContDiffOn ℝ ∞ (Lv k) U := fun k =>
    ((smooth_pd hg.isOpen (hv b k) d).add (smooth_pd hg.isOpen (hv d k) b)).sub
      (smooth_pd hg.isOpen (hv d b) k)
  have hLg_diff : ∀ k, DifferentiableAt ℝ (Lg k) x := fun k =>
    differentiableAt_of_smoothOn hg.isOpen (hLg_sm k) hx
  have hLv_diff : ∀ k, DifferentiableAt ℝ (Lv k) x := fun k =>
    differentiableAt_of_smoothOn hg.isOpen (hLv_sm k) hx
  have hdet : (g x).det ≠ 0 := hg.det_ne_zero x hx
  have hev : (fun ε => pd c (christoffel (metricPerturb g v ε) a d b) x) =ᶠ[𝓝 (0 : ℝ)]
      fun ε => 1 / 2 * ∑ k,
        (pd c (fun y => (metricPerturb g v ε y)⁻¹ a k) x * (Lg k x + ε * Lv k x) +
          (metricPerturb g v ε x)⁻¹ a k * (pd c (Lg k) x + ε * pd c (Lv k) x)) := by
    filter_upwards [eventually_det_add_smul_ne_zero (B := v x) hdet] with ε hdetε
    obtain ⟨V, hVU, hxV, hgV⟩ := metricPerturb_isMetricOn_local hg hv hvsym hx hdetε
    have hcongr : ∀ y ∈ V, christoffel (metricPerturb g v ε) a d b y =
        1 / 2 * ∑ k, (metricPerturb g v ε y)⁻¹ a k * (Lg k y + ε * Lv k y) := fun y hy => by
      unfold christoffel
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [pd_metricPerturb hg hv (hVU hy), Lg, Lv]
      ring
    have hinv_diff : ∀ k, DifferentiableAt ℝ (fun y => (metricPerturb g v ε y)⁻¹ a k) x :=
      fun k => differentiableAt_of_smoothOn hgV.isOpen (hgV.smooth_inv a k) hxV
    have hL_diff : ∀ k, DifferentiableAt ℝ (fun y => Lg k y + ε * Lv k y) x := fun k =>
      (hLg_diff k).fun_add ((hLv_diff k).const_mul ε)
    rw [pd_congr hgV.isOpen hcongr hxV c,
      pd_const_mul (1 / 2) (DifferentiableAt.fun_sum fun k _ => (hinv_diff k).fun_mul (hL_diff k)),
      pd_sum Finset.univ fun k _ => (hinv_diff k).fun_mul (hL_diff k)]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pd_mul (hinv_diff k) (hL_diff k), pd_add (hLg_diff k) ((hLv_diff k).const_mul ε),
      pd_const_mul ε (hLv_diff k)]
  have hterm : ∀ k, HasDerivAt
      (fun ε => pd c (fun y => (metricPerturb g v ε y)⁻¹ a k) x * (Lg k x + ε * Lv k x) +
        (metricPerturb g v ε x)⁻¹ a k * (pd c (Lg k) x + ε * pd c (Lv k) x))
      ((pd c (fun y => varInv g v y a k) x * Lg k x +
          pd c (fun y => (g y)⁻¹ a k) x * Lv k x) +
        (varInv g v x a k * pd c (Lg k) x + (g x)⁻¹ a k * pd c (Lv k) x)) 0 := by
    intro k
    have h1 := (hasDerivAt_pd_inv_metricPerturb hg hv hvsym hx c a k).fun_mul
      (hasDerivAt_affine_zero (Lg k x) (Lv k x))
    have h2 := (hasDerivAt_inv_metricPerturb (v := v) hg hx a k).fun_mul
      (hasDerivAt_affine_zero (pd c (Lg k) x) (pd c (Lv k) x))
    have h0_pd : pd c (fun y => (metricPerturb g v 0 y)⁻¹ a k) x =
        pd c (fun y => (g y)⁻¹ a k) x := by
      refine pd_congr hg.isOpen (fun y _ => ?_) hx c
      simp [metricPerturb]
    have h1' : HasDerivAt
        (fun ε => pd c (fun y => (metricPerturb g v ε y)⁻¹ a k) x * (Lg k x + ε * Lv k x))
        (pd c (fun y => varInv g v y a k) x * Lg k x +
          pd c (fun y => (g y)⁻¹ a k) x * Lv k x) 0 :=
      h1.congr_deriv (by simp only [h0_pd, zero_mul, add_zero])
    have h2' : HasDerivAt
        (fun ε => (metricPerturb g v ε x)⁻¹ a k * (pd c (Lg k) x + ε * pd c (Lv k) x))
        (varInv g v x a k * pd c (Lg k) x + (g x)⁻¹ a k * pd c (Lv k) x) 0 :=
      h2.congr_deriv (by simp only [metricPerturb, zero_smul, add_zero, zero_mul])
    exact h1'.fun_add h2'
  have hderiv := ((HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) => hterm k).const_mul (1 / 2))
    |>.congr_of_eventuallyEq hev
  refine hderiv.congr_deriv ?_
  have hcongr_vc : ∀ y ∈ U, varChristoffel g v a d b y =
      1 / 2 * ∑ k, (varInv g v y a k * Lg k y + (g y)⁻¹ a k * Lv k y) := fun y hy =>
    varChristoffel_eq_direct hg (hvsym y hy) hy a d b
  have hvi_diff : ∀ k, DifferentiableAt ℝ (fun y => varInv g v y a k) x := fun k =>
    differentiableAt_of_smoothOn hg.isOpen (smooth_varInv hg hv a k) hx
  have hgi_diff : ∀ k, DifferentiableAt ℝ (fun y => (g y)⁻¹ a k) x := fun k =>
    differentiableAt_of_smoothOn hg.isOpen (hg.smooth_inv a k) hx
  rw [pd_congr hg.isOpen hcongr_vc hx c,
    pd_const_mul (1 / 2) (DifferentiableAt.fun_sum fun k _ =>
      ((hvi_diff k).fun_mul (hLg_diff k)).fun_add ((hgi_diff k).fun_mul (hLv_diff k))),
    pd_sum Finset.univ fun k _ =>
      ((hvi_diff k).fun_mul (hLg_diff k)).fun_add ((hgi_diff k).fun_mul (hLv_diff k))]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pd_add ((hvi_diff k).fun_mul (hLg_diff k)) ((hgi_diff k).fun_mul (hLv_diff k)),
    pd_mul (hvi_diff k) (hLg_diff k), pd_mul (hgi_diff k) (hLv_diff k)]
  ring

theorem hasDerivAt_riemann_metricPerturb {U : Set (ι → ℝ)} {g v : (ι → ℝ) → Matrix ι ι ℝ}
    {x : ι → ℝ} (hg : IsMetricOn g U) (hv : Smooth U v) (hvsym : ∀ y ∈ U, (v y)ᵀ = v y)
    (hx : x ∈ U) (a b c d : ι) :
    HasDerivAt (fun ε => riemann (metricPerturb g v ε) a b c d x)
      (varRiemann g v a b c d x) 0 := by
  have hd1 := hasDerivAt_pd_christoffel_metricPerturb hg hv hvsym hx c a d b
  have hd2 := hasDerivAt_pd_christoffel_metricPerturb hg hv hvsym hx d a c b
  have hchr0 : ∀ p q r, christoffel (metricPerturb g v 0) p q r x = christoffel g p q r x :=
    fun p q r => by
      unfold christoffel
      simp only [metricPerturb, zero_smul, add_zero]
  have hquad : ∀ e, HasDerivAt
      (fun ε => christoffel (metricPerturb g v ε) a c e x *
          christoffel (metricPerturb g v ε) e d b x -
        christoffel (metricPerturb g v ε) a d e x *
          christoffel (metricPerturb g v ε) e c b x)
      ((varChristoffel g v a c e x * christoffel g e d b x +
          christoffel g a c e x * varChristoffel g v e d b x) -
        (varChristoffel g v a d e x * christoffel g e c b x +
          christoffel g a d e x * varChristoffel g v e c b x)) 0 := fun e => by
    have h1 := (hasDerivAt_christoffel_metricPerturb hg hv (hvsym x hx) hx a c e).fun_mul
      (hasDerivAt_christoffel_metricPerturb hg hv (hvsym x hx) hx e d b)
    have h2 := (hasDerivAt_christoffel_metricPerturb hg hv (hvsym x hx) hx a d e).fun_mul
      (hasDerivAt_christoffel_metricPerturb hg hv (hvsym x hx) hx e c b)
    exact (h1.fun_sub h2).congr_deriv (by simp only [hchr0])
  have hsum := HasDerivAt.fun_sum fun e (_ : e ∈ Finset.univ) => hquad e
  have hall := (hd1.fun_sub hd2).fun_add hsum
  refine hall.congr_deriv ?_
  unfold varRiemann covDerivVarChristoffel
  have hcancel : ∑ e, christoffel g e c d x * varChristoffel g v a e b x =
      ∑ e, christoffel g e d c x * varChristoffel g v a e b x :=
    Finset.sum_congr rfl fun e _ => by rw [hg.christoffel_symm hx e c d]
  have hsym1 : ∑ e, christoffel g e c b x * varChristoffel g v a d e x =
      ∑ e, varChristoffel g v a d e x * christoffel g e c b x :=
    Finset.sum_congr rfl fun e _ => mul_comm _ _
  have hsym2 : ∑ e, christoffel g e d b x * varChristoffel g v a c e x =
      ∑ e, varChristoffel g v a c e x * christoffel g e d b x :=
    Finset.sum_congr rfl fun e _ => mul_comm _ _
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hcancel, hsym1, hsym2]
  ring

theorem hasDerivAt_ricci_metricPerturb {U : Set (ι → ℝ)} {g v : (ι → ℝ) → Matrix ι ι ℝ}
    {x : ι → ℝ} (hg : IsMetricOn g U) (hv : Smooth U v) (hvsym : ∀ y ∈ U, (v y)ᵀ = v y)
    (hx : x ∈ U) (b d : ι) :
    HasDerivAt (fun ε => ricci (metricPerturb g v ε) b d x) (varRicci g v b d x) 0 := by
  simpa only [ricci, varRicci] using
    HasDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) =>
      hasDerivAt_riemann_metricPerturb hg hv hvsym hx a b a d

private theorem smooth_varChristoffel {U : Set (ι → ℝ)} {g v : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : IsMetricOn g U) (hv : Smooth U v) (a b c : ι) :
    ContDiffOn ℝ ∞ (varChristoffel g v a b c) U := by
  have hcov : ∀ u p q, ContDiffOn ℝ ∞ (covDerivSymm2 g v u p q) U := fun u p q =>
    ((smooth_pd hg.isOpen (hv p q) u).sub
      (ContDiffOn.sum fun e _ => (hg.smooth_christoffel e u p).mul (hv e q))).sub
      (ContDiffOn.sum fun e _ => (hg.smooth_christoffel e u q).mul (hv p e))
  unfold varChristoffel
  exact contDiffOn_const.mul (ContDiffOn.sum fun d _ =>
    (hg.smooth_inv a d).mul (((hcov b c d).add (hcov c b d)).sub (hcov d b c)))

private theorem mpd_inv_christoffel_apply {U : Set (ι → ℝ)} {g : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : IsMetricOn g U) {x : ι → ℝ} (hx : x ∈ U) (c a b : ι) :
    pd c (fun y => (g y)⁻¹ a b) x =
      -(∑ k, christoffel g a c k x * (g x)⁻¹ k b) -
        ∑ k, (g x)⁻¹ a k * christoffel g b c k x := by
  have h := congrFun (congrFun (hg.mpd_inv hx c) a) b
  simpa only [mpd, Matrix.of_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply,
    Matrix.transpose_apply, conn] using h

theorem contracted_varRicci_eq_vectorDivergence {U : Set (ι → ℝ)}
    {g v : (ι → ℝ) → Matrix ι ι ℝ} {x : ι → ℝ}
    (hg : IsMetricOn g U) (hv : Smooth U v) (hx : x ∈ U) :
    ∑ b, ∑ d, (g x)⁻¹ b d * varRicci g v b d x =
      vectorDivergence g (palatiniVector g v) x := by
  set I : ι → ι → ℝ := fun p q => (g x)⁻¹ p q
  set dI : ι → ι → ι → ℝ := fun c p q => pd c (fun y => (g y)⁻¹ p q) x
  set Γ : ι → ι → ι → ℝ := fun a b c => christoffel g a b c x
  set δΓ : ι → ι → ι → ℝ := fun a b c => varChristoffel g v a b c x
  set dδΓ : ι → ι → ι → ι → ℝ := fun c a d b => pd c (varChristoffel g v a d b) x
  have hdI_eq : ∀ c p q, dI c p q = -(∑ k, Γ p c k * I k q) - ∑ k, I p k * Γ q c k :=
    fun c p q => mpd_inv_christoffel_apply hg hx c p q
  have hpd_pal : ∀ a, pd a (fun y => palatiniVector g v y a) x =
      ∑ b, ∑ d,
        ((dI a b d * δΓ a d b + I b d * dδΓ a a d b) -
          (dI a b a * δΓ d d b + I b a * dδΓ a d d b)) := by
    intro a
    unfold palatiniVector
    have hdI_diff : ∀ p q, DifferentiableAt ℝ (fun y => (g y)⁻¹ p q) x := fun p q =>
      differentiableAt_of_smoothOn hg.isOpen (hg.smooth_inv p q) hx
    have hdV_diff : ∀ p q r, DifferentiableAt ℝ (varChristoffel g v p q r) x := fun p q r =>
      differentiableAt_of_smoothOn hg.isOpen (smooth_varChristoffel hg hv p q r) hx
    have hdiff_inner : ∀ b d, DifferentiableAt ℝ
        (fun y => (g y)⁻¹ b d * varChristoffel g v a d b y -
          (g y)⁻¹ b a * varChristoffel g v d d b y) x := fun b d =>
      ((hdI_diff b d).fun_mul (hdV_diff a d b)).fun_sub
        ((hdI_diff b a).fun_mul (hdV_diff d d b))
    rw [pd_sum Finset.univ fun b _ => DifferentiableAt.fun_sum fun d _ => hdiff_inner b d]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [pd_sum Finset.univ fun d _ => hdiff_inner b d]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [pd_sub ((hdI_diff b d).fun_mul (hdV_diff a d b)) ((hdI_diff b a).fun_mul (hdV_diff d d b)),
      pd_mul (hdI_diff b d) (hdV_diff a d b),
      pd_mul (hdI_diff b a) (hdV_diff d d b)]
  have hpart1 : ∑ a, ∑ b, ∑ d, I b d * (dδΓ a a d b + ∑ e, Γ a a e * δΓ e d b -
        ∑ e, Γ e a d * δΓ a e b - ∑ e, Γ e a b * δΓ a d e) =
      (∑ a, ∑ b, ∑ d, (dI a b d * δΓ a d b + I b d * dδΓ a a d b)) +
        ∑ a, ∑ e, Γ a a e * ∑ b, ∑ d, I b d * δΓ e d b := by
    simp only [hdI_eq, mul_sub, mul_add, sub_mul, neg_mul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_neg_distrib]
    have hA : ∑ a, ∑ b, ∑ d, I b d * ∑ e, Γ a a e * δΓ e d b =
        ∑ a, ∑ e, Γ a a e * ∑ b, ∑ d, I b d * δΓ e d b := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Finset.mul_sum]
      calc ∑ b, ∑ d, ∑ e, I b d * (Γ a a e * δΓ e d b)
          = ∑ b, ∑ e, ∑ d, I b d * (Γ a a e * δΓ e d b) :=
            Finset.sum_congr rfl fun b _ => Finset.sum_comm
        _ = ∑ e, ∑ b, ∑ d, Γ a a e * (I b d * δΓ e d b) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun b _ =>
              Finset.sum_congr rfl fun d _ => by ring
    have hB : ∑ a, ∑ b, ∑ d, I b d * ∑ e, Γ e a d * δΓ a e b =
        ∑ a, ∑ b, ∑ d, (∑ k, I b k * Γ d a k) * δΓ a d b := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun k _ => by ring
    have hC : ∑ a, ∑ b, ∑ d, I b d * ∑ e, Γ e a b * δΓ a d e =
        ∑ a, ∑ b, ∑ d, (∑ k, Γ b a k * I k d) * δΓ a d b := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Finset.mul_sum, Finset.sum_mul]
      calc ∑ b, ∑ d, ∑ e, I b d * (Γ e a b * δΓ a d e)
          = ∑ b, ∑ e, ∑ d, I b d * (Γ e a b * δΓ a d e) :=
            Finset.sum_congr rfl fun b _ => Finset.sum_comm
        _ = ∑ e, ∑ b, ∑ d, I b d * (Γ e a b * δΓ a d e) := Finset.sum_comm
        _ = ∑ e, ∑ d, ∑ b, Γ e a b * I b d * δΓ a d e := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hA, hB, hC]
    ring
  have hpart2 : ∑ a, ∑ b, ∑ d, I b d * (dδΓ d a a b + ∑ e, Γ a d e * δΓ e a b -
        ∑ e, Γ e d a * δΓ a e b - ∑ e, Γ e d b * δΓ a a e) =
      (∑ a, ∑ b, ∑ d, (dI a b a * δΓ d d b + I b a * dδΓ a d d b)) +
        ∑ a, ∑ e, Γ a a e * ∑ b, ∑ d, I b e * δΓ d d b := by
    simp only [hdI_eq, mul_sub, mul_add, sub_mul, neg_mul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_neg_distrib]
    have hcancel : ∑ a, ∑ b, ∑ d, I b d * ∑ e, Γ a d e * δΓ e a b =
        ∑ a, ∑ b, ∑ d, I b d * ∑ e, Γ e d a * δΓ a e b := by
      simp only [Finset.mul_sum]
      calc ∑ a, ∑ b, ∑ d, ∑ e, I b d * (Γ a d e * δΓ e a b)
          = ∑ b, ∑ a, ∑ d, ∑ e, I b d * (Γ a d e * δΓ e a b) := Finset.sum_comm
        _ = ∑ b, ∑ d, ∑ a, ∑ e, I b d * (Γ a d e * δΓ e a b) :=
            Finset.sum_congr rfl fun b _ => Finset.sum_comm
        _ = ∑ b, ∑ d, ∑ e, ∑ a, I b d * (Γ a d e * δΓ e a b) :=
            Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => Finset.sum_comm
        _ = ∑ b, ∑ e, ∑ d, ∑ a, I b d * (Γ a d e * δΓ e a b) :=
            Finset.sum_congr rfl fun b _ => Finset.sum_comm
        _ = ∑ e, ∑ b, ∑ d, ∑ a, I b d * (Γ a d e * δΓ e a b) := Finset.sum_comm
    have hpd_swap : ∑ a, ∑ b, ∑ d, I b d * dδΓ d a a b =
        ∑ a, ∑ b, ∑ d, I b a * dδΓ a d d b := by
      calc ∑ a, ∑ b, ∑ d, I b d * dδΓ d a a b
          = ∑ b, ∑ a, ∑ d, I b d * dδΓ d a a b := Finset.sum_comm
        _ = ∑ b, ∑ d, ∑ a, I b d * dδΓ d a a b :=
            Finset.sum_congr rfl fun b _ => Finset.sum_comm
        _ = ∑ d, ∑ b, ∑ a, I b d * dδΓ d a a b := Finset.sum_comm
    have h1 : ∑ a, ∑ b, ∑ d, I b d * ∑ e, Γ e d b * δΓ a a e =
        ∑ a, ∑ b, ∑ d, (∑ k, Γ b a k * I k a) * δΓ d d b := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      calc ∑ a, ∑ b, ∑ d, ∑ e, I b d * (Γ e d b * δΓ a a e)
          = ∑ a, ∑ d, ∑ b, ∑ e, I b d * (Γ e d b * δΓ a a e) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ d, ∑ a, ∑ b, ∑ e, I b d * (Γ e d b * δΓ a a e) := Finset.sum_comm
        _ = ∑ d, ∑ a, ∑ e, ∑ b, I b d * (Γ e d b * δΓ a a e) :=
            Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ d, ∑ e, ∑ a, ∑ b, Γ e d b * I b d * δΓ a a e := by
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ =>
              Finset.sum_congr rfl fun b _ => by ring
    have h2 : ∑ a, ∑ b, ∑ d, (∑ k, I b k * Γ a a k) * δΓ d d b =
        ∑ a, ∑ e, Γ a a e * ∑ b, ∑ d, I b e * δΓ d d b := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Finset.sum_mul, Finset.mul_sum]
      calc ∑ b, ∑ d, ∑ k, I b k * Γ a a k * δΓ d d b
          = ∑ b, ∑ k, ∑ d, I b k * Γ a a k * δΓ d d b :=
            Finset.sum_congr rfl fun b _ => Finset.sum_comm
        _ = ∑ k, ∑ b, ∑ d, Γ a a k * (I b k * δΓ d d b) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ =>
              Finset.sum_congr rfl fun d _ => by ring
    rw [hcancel, hpd_swap, h1, h2]
    ring
  have hlhs : ∑ b, ∑ d, (g x)⁻¹ b d * varRicci g v b d x =
      (∑ a, ∑ b, ∑ d, I b d * (dδΓ a a d b + ∑ e, Γ a a e * δΓ e d b -
        ∑ e, Γ e a d * δΓ a e b - ∑ e, Γ e a b * δΓ a d e)) -
      ∑ a, ∑ b, ∑ d, I b d * (dδΓ d a a b + ∑ e, Γ a d e * δΓ e a b -
        ∑ e, Γ e d a * δΓ a e b - ∑ e, Γ e d b * δΓ a a e) := by
    have hstep : ∑ b, ∑ d, (g x)⁻¹ b d * varRicci g v b d x =
        ∑ b, ∑ d, ∑ a,
          (I b d * (dδΓ a a d b + ∑ e, Γ a a e * δΓ e d b -
            ∑ e, Γ e a d * δΓ a e b - ∑ e, Γ e a b * δΓ a d e) -
          I b d * (dδΓ d a a b + ∑ e, Γ a d e * δΓ e a b -
            ∑ e, Γ e d a * δΓ a e b - ∑ e, Γ e d b * δΓ a a e)) :=
      Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => by
        unfold varRicci varRiemann covDerivVarChristoffel
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => mul_sub _ _ _
    have hsplit3 : ∀ f₁ f₂ : ι → ι → ι → ℝ,
        ∑ b, ∑ d, ∑ a, (f₁ b d a - f₂ b d a) =
          (∑ a, ∑ b, ∑ d, f₁ b d a) - ∑ a, ∑ b, ∑ d, f₂ b d a := fun f₁ f₂ => by
      simp only [Finset.sum_sub_distrib]
      exact congrArg₂ (· - ·)
        ((Finset.sum_congr rfl fun b _ => Finset.sum_comm).trans Finset.sum_comm)
        ((Finset.sum_congr rfl fun b _ => Finset.sum_comm).trans Finset.sum_comm)
    rw [hstep]
    exact hsplit3 _ _
  have hpal_eq : ∀ e, palatiniVector g v x e =
      (∑ b, ∑ d, I b d * δΓ e d b) - ∑ b, ∑ d, I b e * δΓ d d b := fun e => by
    change ∑ b, ∑ d, (I b d * δΓ e d b - I b e * δΓ d d b) = _
    simp only [Finset.sum_sub_distrib]
  have hdiv1 : ∑ a, pd a (fun y => palatiniVector g v y a) x =
      (∑ a, ∑ b, ∑ d, (dI a b d * δΓ a d b + I b d * dδΓ a a d b)) -
      ∑ a, ∑ b, ∑ d, (dI a b a * δΓ d d b + I b a * dδΓ a d d b) := by
    simp only [hpd_pal, Finset.sum_sub_distrib]
  have hdiv2 : ∑ a, ∑ b, christoffel g a a b x * palatiniVector g v x b =
      (∑ a, ∑ e, Γ a a e * ∑ b, ∑ d, I b d * δΓ e d b) -
      ∑ a, ∑ e, Γ a a e * ∑ b, ∑ d, I b e * δΓ d d b := by
    change ∑ a, ∑ e, Γ a a e * palatiniVector g v x e = _
    simp only [hpal_eq, mul_sub, Finset.sum_sub_distrib]
  rw [hlhs, hpart1, hpart2, vectorDivergence, hdiv1, hdiv2]
  ring

theorem hasDerivAt_scalarCurvature_metricPerturb {U : Set (ι → ℝ)}
    {g v : (ι → ℝ) → Matrix ι ι ℝ} {x : ι → ℝ}
    (hg : IsMetricOn g U) (hv : Smooth U v) (hvsym : ∀ y ∈ U, (v y)ᵀ = v y) (hx : x ∈ U) :
    HasDerivAt (fun ε => scalarCurvature (metricPerturb g v ε) x)
      (-matrixPairing (raise2 g (ricciMatrix g) x) (v x) +
        vectorDivergence g (palatiniVector g v) x) 0 := by
  have hric0 : ∀ b d, ricci (metricPerturb g v 0) b d x = ricci g b d x := fun b d => by
    have hchr0 : ∀ p q r y, christoffel (metricPerturb g v 0) p q r y =
        christoffel g p q r y := fun p q r y => by
      unfold christoffel
      simp only [metricPerturb, zero_smul, add_zero]
    unfold ricci riemann
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [pd_congr hg.isOpen (fun y _ => hchr0 a d b y) hx a,
      pd_congr hg.isOpen (fun y _ => hchr0 a a b y) hx d]
    simp only [hchr0]
  have hterm : ∀ b d, HasDerivAt
      (fun ε => (metricPerturb g v ε x)⁻¹ b d * ricci (metricPerturb g v ε) b d x)
      (varInv g v x b d * ricci g b d x + (g x)⁻¹ b d * varRicci g v b d x) 0 := fun b d => by
    have hm := (hasDerivAt_inv_metricPerturb (v := v) hg hx b d).fun_mul
      (hasDerivAt_ricci_metricPerturb hg hv hvsym hx b d)
    exact hm.congr_deriv (by simp only [metricPerturb, zero_smul, add_zero, hric0])
  have hsum := HasDerivAt.fun_sum fun b (_ : b ∈ Finset.univ) =>
    HasDerivAt.fun_sum fun d (_ : d ∈ Finset.univ) => hterm b d
  refine hsum.congr_deriv ?_
  simp only [Finset.sum_add_distrib, contracted_varRicci_eq_vectorDivergence hg hv hx]
  congr 1
  have hinv_sym : ∀ p q, (g x)⁻¹ p q = (g x)⁻¹ q p := fun p q =>
    congrFun (congrFun (hg.inv_transpose hx) q) p
  unfold varInv matrixPairing raise2 ricciMatrix
  simp only [Matrix.neg_apply, Matrix.mul_apply, Matrix.of_apply, neg_mul,
    Finset.sum_neg_distrib, Finset.sum_mul]
  congr 1
  calc ∑ b, ∑ d, ∑ r, ∑ s, (g x)⁻¹ b s * v x s r * (g x)⁻¹ r d * ricci g b d x
      = ∑ s, ∑ r, ∑ b, ∑ d, (g x)⁻¹ s b * ricci g b d x * (g x)⁻¹ d r * v x s r := by
        calc ∑ b, ∑ d, ∑ r, ∑ s, (g x)⁻¹ b s * v x s r * (g x)⁻¹ r d * ricci g b d x
            = ∑ b, ∑ r, ∑ s, ∑ d, (g x)⁻¹ b s * v x s r * (g x)⁻¹ r d * ricci g b d x := by
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
          _ = ∑ r, ∑ s, ∑ b, ∑ d, (g x)⁻¹ b s * v x s r * (g x)⁻¹ r d * ricci g b d x := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
          _ = ∑ s, ∑ r, ∑ b, ∑ d, (g x)⁻¹ s b * ricci g b d x * (g x)⁻¹ d r * v x s r := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ =>
                Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
              rw [hinv_sym b s, hinv_sym r d]
              ring
    _ = ∑ s, ∑ r, ∑ d, ∑ b, (g x)⁻¹ s b * ricci g b d x * (g x)⁻¹ d r * v x s r := by
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => Finset.sum_comm

private theorem raisedEinstein_eq {U : Set (ι → ℝ)} {g : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : IsMetricOn g U) {x : ι → ℝ} (hx : x ∈ U) :
    raisedEinstein g x =
      raise2 g (ricciMatrix g) x - (scalarCurvature g x / 2) • (g x)⁻¹ := by
  unfold raisedEinstein einsteinTensor raise2
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hg.inv_mul hx,
    Matrix.one_mul]

private theorem scalarCurvature_metricPerturb_zero {U : Set (ι → ℝ)}
    {g v : (ι → ℝ) → Matrix ι ι ℝ} (hg : IsMetricOn g U) {x : ι → ℝ} (hx : x ∈ U) :
    scalarCurvature (metricPerturb g v 0) x = scalarCurvature g x := by
  have hchr0 : ∀ p q r y, christoffel (metricPerturb g v 0) p q r y =
      christoffel g p q r y := fun p q r y => by
    unfold christoffel
    simp only [metricPerturb, zero_smul, add_zero]
  unfold scalarCurvature ricci riemann
  simp only [metricPerturb, zero_smul, add_zero]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [pd_congr hg.isOpen (fun y _ => hchr0 a d b y) hx a,
    pd_congr hg.isOpen (fun y _ => hchr0 a a b y) hx d]
  simp only [hchr0]

theorem hasDerivAt_ehLagrangeDensity {U : Set (ι → ℝ)}
    {g v : (ι → ℝ) → Matrix ι ι ℝ} {x : ι → ℝ}
    (hg : IsMetricOn g U) (hv : Smooth U v) (hvsym : ∀ y ∈ U, (v y)ᵀ = v y) (hx : x ∈ U) :
    HasDerivAt
      (fun ε => scalarCurvature (metricPerturb g v ε) x * volDensity (metricPerturb g v ε) x)
      (-matrixPairing (raisedEinstein g x) (v x) * volDensity g x +
        vectorDivergence g (palatiniVector g v) x * volDensity g x) 0 := by
  have hm := (hasDerivAt_scalarCurvature_metricPerturb hg hv hvsym hx).fun_mul
    (hasDerivAt_volDensity_metricPerturb (v := v) hg hx)
  refine hm.congr_deriv ?_
  have hv0 : volDensity (metricPerturb g v 0) x = volDensity g x := by
    simp [volDensity, metricPerturb]
  rw [hv0, scalarCurvature_metricPerturb_zero hg hx, raisedEinstein_eq hg hx]
  have hpair : matrixPairing (raise2 g (ricciMatrix g) x - (scalarCurvature g x / 2) • (g x)⁻¹)
      (v x) =
      matrixPairing (raise2 g (ricciMatrix g) x) (v x) -
        (scalarCurvature g x / 2) * matrixPairing (g x)⁻¹ (v x) := by
    unfold matrixPairing
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
      mul_assoc, ← Finset.mul_sum]
  rw [hpair]
  ring

theorem hasDerivAt_ehLambdaLagrangeDensity (Λ : ℝ) {U : Set (ι → ℝ)}
    {g v : (ι → ℝ) → Matrix ι ι ℝ} {x : ι → ℝ}
    (hg : IsMetricOn g U) (hv : Smooth U v) (hvsym : ∀ y ∈ U, (v y)ᵀ = v y) (hx : x ∈ U) :
    HasDerivAt
      (fun ε => (scalarCurvature (metricPerturb g v ε) x - 2 * Λ) *
        volDensity (metricPerturb g v ε) x)
      (-matrixPairing (raisedEinstein g x + Λ • (g x)⁻¹) (v x) * volDensity g x +
        vectorDivergence g (palatiniVector g v) x * volDensity g x) 0 := by
  have h1 := hasDerivAt_ehLagrangeDensity hg hv hvsym hx
  have h2 := (hasDerivAt_volDensity_metricPerturb (v := v) hg hx).const_mul (2 * Λ)
  have hfun : (fun ε => (scalarCurvature (metricPerturb g v ε) x - 2 * Λ) *
      volDensity (metricPerturb g v ε) x) =
      fun ε => scalarCurvature (metricPerturb g v ε) x * volDensity (metricPerturb g v ε) x -
        (2 * Λ) * volDensity (metricPerturb g v ε) x := by
    ext ε; ring
  rw [hfun]
  refine (h1.fun_sub h2).congr_deriv ?_
  have hpair : matrixPairing (raisedEinstein g x + Λ • (g x)⁻¹) (v x) =
      matrixPairing (raisedEinstein g x) (v x) + Λ * matrixPairing (g x)⁻¹ (v x) := by
    unfold matrixPairing
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum]
  rw [hpair]
  ring

end GeneralMetricLinearization

section FlatCoupling

private theorem christoffel_minkowski_four (a b c : Fin 4) (x : Fin 4 → ℝ) :
    christoffel (fun _ => PhysProof.CurvedNullToTensor.minkowskiMat) a b c x = 0 := by
  unfold christoffel
  simp [pd_const]

theorem metricPerturb_minkowski_eq (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (ε : ℝ) :
    metricPerturb (fun _ => PhysProof.CurvedNullToTensor.minkowskiMat) h ε =
      PhysProof.LinearizedGravitationalWaves.perturbedMetric h ε := rfl

theorem einsteinTensor_eq_linearized_einsteinMatrix
    (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) :
    einsteinTensor g x = PhysProof.LinearizedGravitationalWaves.einsteinMatrix g x := rfl

theorem varChristoffel_minkowski_eq_linChristoffel
    (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (a b c : Fin 4) (x : Fin 4 → ℝ) :
    varChristoffel (fun _ => PhysProof.CurvedNullToTensor.minkowskiMat) h a b c x =
      PhysProof.LinearizedGravitationalWaves.linChristoffel h a b c x := by
  unfold varChristoffel covDerivSymm2 PhysProof.LinearizedGravitationalWaves.linChristoffel
    PhysProof.LinearizedGravitationalWaves.metricDerivComb
  simp [christoffel_minkowski_four, PhysProof.LinearizedGravitationalWaves.minkowskiMat_inv_four]

theorem varRiemann_minkowski_eq_linRiemann
    (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (a b c d : Fin 4) (x : Fin 4 → ℝ) :
    varRiemann (fun _ => PhysProof.CurvedNullToTensor.minkowskiMat) h a b c d x =
      PhysProof.LinearizedGravitationalWaves.linRiemann h a b c d x := by
  unfold varRiemann covDerivVarChristoffel PhysProof.LinearizedGravitationalWaves.linRiemann
  have hfn1 : varChristoffel (fun _ => PhysProof.CurvedNullToTensor.minkowskiMat) h a d b =
      PhysProof.LinearizedGravitationalWaves.linChristoffel h a d b :=
    funext fun y => varChristoffel_minkowski_eq_linChristoffel h a d b y
  have hfn2 : varChristoffel (fun _ => PhysProof.CurvedNullToTensor.minkowskiMat) h a c b =
      PhysProof.LinearizedGravitationalWaves.linChristoffel h a c b :=
    funext fun y => varChristoffel_minkowski_eq_linChristoffel h a c b y
  simp [christoffel_minkowski_four, hfn1, hfn2]

theorem varRicci_minkowski_eq_linRicci
    (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (b d : Fin 4) (x : Fin 4 → ℝ) :
    varRicci (fun _ => PhysProof.CurvedNullToTensor.minkowskiMat) h b d x =
      PhysProof.LinearizedGravitationalWaves.linRicci h b d x := by
  unfold varRicci PhysProof.LinearizedGravitationalWaves.linRicci
  exact Finset.sum_congr rfl fun a _ => varRiemann_minkowski_eq_linRiemann h a b a d x

theorem volDensity_eq_curvedVolumeMetricRecovery {d : ℕ} [NeZero d]
    (g : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) :
    volDensity g x = PhysProof.Pregeometry.CurvedVolumeMetricRecovery.volDensity g x := rfl

end FlatCoupling

section EinsteinHilbertAction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def ehActionOn (S : Set (ι → ℝ)) (g : (ι → ℝ) → Matrix ι ι ℝ) : ℝ :=
  ∫ x in S, scalarCurvature g x * volDensity g x

def ehLambdaActionOn (Λ : ℝ) (S : Set (ι → ℝ)) (g : (ι → ℝ) → Matrix ι ι ℝ) : ℝ :=
  ∫ x in S, (scalarCurvature g x - 2 * Λ) * volDensity g x

def ehActionDiff (U : Set (ι → ℝ)) (g v : (ι → ℝ) → Matrix ι ι ℝ) (ε : ℝ) : ℝ :=
  ∫ x in U,
    (scalarCurvature (metricPerturb g v ε) x * volDensity (metricPerturb g v ε) x -
      scalarCurvature g x * volDensity g x)

def ehLambdaActionDiff (Λ : ℝ) (U : Set (ι → ℝ)) (g v : (ι → ℝ) → Matrix ι ι ℝ) (ε : ℝ) : ℝ :=
  ∫ x in U,
    ((scalarCurvature (metricPerturb g v ε) x - 2 * Λ) * volDensity (metricPerturb g v ε) x -
      (scalarCurvature g x - 2 * Λ) * volDensity g x)

private def ehLambdaIntegrand (Λ : ℝ) (g : (ι → ℝ) → Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  (scalarCurvature g x - 2 * Λ) * volDensity g x

private def ehLambdaDerivIntegrand (Λ : ℝ) (g v : (ι → ℝ) → Matrix ι ι ℝ)
    (ε : ℝ) (x : ι → ℝ) : ℝ :=
  -matrixPairing (raisedEinstein (metricPerturb g v ε) x +
    Λ • (metricPerturb g v ε x)⁻¹) (v x) * volDensity (metricPerturb g v ε) x +
  vectorDivergence (metricPerturb g v ε) (palatiniVector (metricPerturb g v ε) v) x *
    volDensity (metricPerturb g v ε) x

omit [Fintype ι] [DecidableEq ι] in
private theorem metricPerturb_shift (g v : (ι → ℝ) → Matrix ι ι ℝ) (ε₀ t : ℝ) :
    metricPerturb g v (ε₀ + t) = metricPerturb (metricPerturb g v ε₀) v t := by
  ext x a b
  simp only [metricPerturb, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem exists_delta_isMetricOn_compact {U K : Set (ι → ℝ)}
    {g v : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : IsMetricOn g U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hv : Smooth U v) (hvsym : ∀ x ∈ U, (v x)ᵀ = v x) (hsub : tsupport v ⊆ K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Metric.closedBall (0 : ℝ) δ, IsMetricOn (metricPerturb g v ε) U := by
  let D : ℝ × (ι → ℝ) → ℝ := fun p => (metricPerturb g v p.1 p.2).det
  have hD_cont : ContinuousOn D (univ ×ˢ U) := by
    refine continuous_matrix_det_gen.comp_continuousOn ?_
    refine continuousOn_pi.mpr fun a => continuousOn_pi.mpr fun b => ?_
    have h1 : ContinuousOn (fun p : ℝ × (ι → ℝ) => g p.2 a b) (univ ×ˢ U) :=
      (hg.smooth a b).continuousOn.comp continuousOn_snd fun p hp => hp.2
    have h2 : ContinuousOn (fun p : ℝ × (ι → ℝ) => v p.2 a b) (univ ×ˢ U) :=
      (hv a b).continuousOn.comp continuousOn_snd fun p hp => hp.2
    exact h1.add (continuousOn_fst.mul h2)
  let N : Set (ℝ × (ι → ℝ)) := (univ ×ˢ U) ∩ D ⁻¹' {t | t ≠ 0}
  have hN_open : IsOpen N :=
    hD_cont.isOpen_inter_preimage (isOpen_univ.prod hg.isOpen) isOpen_ne
  have hsubN : ({(0 : ℝ)} : Set ℝ) ×ˢ K ⊆ N := by
    rintro ⟨ε, x⟩ ⟨hε, hx⟩
    simp only [mem_singleton_iff] at hε
    subst hε
    refine ⟨⟨trivial, hKU hx⟩, ?_⟩
    simpa [D, metricPerturb] using hg.det_ne_zero x (hKU hx)
  obtain ⟨u, w, huo, _, h0u, hKw, huw⟩ :=
    generalized_tube_lemma isCompact_singleton hK hN_open hsubN
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp huo 0 (h0u rfl)
  refine ⟨r / 2, half_pos hr_pos, fun ε hε => ?_⟩
  have hεu : ε ∈ u := hball (lt_of_le_of_lt hε (half_lt_self hr_pos))
  refine ⟨hg.isOpen, fun a b => (hg.smooth a b).add (contDiffOn_const.mul (hv a b)),
    fun y hy => by simp [metricPerturb, hg.symm y hy, hvsym y hy], fun y hy => ?_⟩
  by_cases hyK : y ∈ K
  · have hmem : (ε, y) ∈ N := huw ⟨hεu, hKw hyK⟩
    exact hmem.2
  · have hyv : v y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hyK (hsub h))
    simpa [metricPerturb, hyv] using hg.det_ne_zero y hy

private theorem continuousOn_ehLambda_deriv_joint (Λ : ℝ) {U K : Set (ι → ℝ)}
    {g v : (ι → ℝ) → Matrix ι ι ℝ} {δ : ℝ}
    (hg : IsMetricOn g U) (hKU : K ⊆ U) (hv : Smooth U v) (hvsym : ∀ x ∈ U, (v x)ᵀ = v x)
    (hmet : ∀ ε ∈ Metric.closedBall (0 : ℝ) δ, IsMetricOn (metricPerturb g v ε) U) :
    ContinuousOn
      (fun p : ℝ × (ι → ℝ) => ehLambdaDerivIntegrand Λ g v p.1 p.2)
      (Metric.closedBall (0 : ℝ) δ ×ˢ K) := by
  let S : Set (ℝ × (ι → ℝ)) := Metric.closedBall (0 : ℝ) δ ×ˢ K
  have hS_U : ∀ p ∈ S, p.2 ∈ U := fun p hp => hKU hp.2
  have hS_met : ∀ p ∈ S, IsMetricOn (metricPerturb g v p.1) U := fun p hp => hmet p.1 hp.1
  have hc_g : ∀ a b, ContinuousOn (fun p : ℝ × (ι → ℝ) => g p.2 a b) S := fun a b =>
    (hg.smooth a b).continuousOn.comp continuousOn_snd fun p hp => hS_U p hp
  have hc_v : ∀ a b, ContinuousOn (fun p : ℝ × (ι → ℝ) => v p.2 a b) S := fun a b =>
    (hv a b).continuousOn.comp continuousOn_snd fun p hp => hS_U p hp
  have hc_pdg : ∀ c a b, ContinuousOn (fun p : ℝ × (ι → ℝ) => pd c (fun y => g y a b) p.2) S :=
    fun c a b => (smooth_pd hg.isOpen (hg.smooth a b) c).continuousOn.comp continuousOn_snd
      fun p hp => hS_U p hp
  have hc_pdv : ∀ c a b, ContinuousOn (fun p : ℝ × (ι → ℝ) => pd c (fun y => v y a b) p.2) S :=
    fun c a b => (smooth_pd hg.isOpen (hv a b) c).continuousOn.comp continuousOn_snd
      fun p hp => hS_U p hp
  have hc_pd2g : ∀ c d a b, ContinuousOn
      (fun p : ℝ × (ι → ℝ) => pd c (pd d (fun y => g y a b)) p.2) S := fun c d a b =>
    (smooth_pd hg.isOpen (smooth_pd hg.isOpen (hg.smooth a b) d) c).continuousOn.comp
      continuousOn_snd fun p hp => hS_U p hp
  have hc_pd2v : ∀ c d a b, ContinuousOn
      (fun p : ℝ × (ι → ℝ) => pd c (pd d (fun y => v y a b)) p.2) S := fun c d a b =>
    (smooth_pd hg.isOpen (smooth_pd hg.isOpen (hv a b) d) c).continuousOn.comp
      continuousOn_snd fun p hp => hS_U p hp
  have hc_mat : ContinuousOn (fun p : ℝ × (ι → ℝ) => metricPerturb g v p.1 p.2) S :=
    continuousOn_pi.mpr fun a => continuousOn_pi.mpr fun b =>
      (hc_g a b).add (continuousOn_fst.mul (hc_v a b))
  have hc_det : ContinuousOn (fun p : ℝ × (ι → ℝ) => (metricPerturb g v p.1 p.2).det) S :=
    continuous_matrix_det_gen.comp_continuousOn hc_mat
  have hc_inv : ∀ a b, ContinuousOn (fun p : ℝ × (ι → ℝ) => (metricPerturb g v p.1 p.2)⁻¹ a b) S := by
    intro a b
    have hinv_eq : (fun p : ℝ × (ι → ℝ) => (metricPerturb g v p.1 p.2)⁻¹ a b) =
        fun p => ((metricPerturb g v p.1 p.2).det)⁻¹ *
          (metricPerturb g v p.1 p.2).adjugate a b := by
      ext p; rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
    rw [hinv_eq]
    exact (hc_det.inv₀ fun p hp => (hS_met p hp).det_ne_zero p.2 (hS_U p hp)).mul
      ((continuous_matrix_adjugate_entry a b).comp_continuousOn hc_mat)
  have hc_vol : ContinuousOn (fun p : ℝ × (ι → ℝ) => volDensity (metricPerturb g v p.1) p.2) S :=
    Real.continuous_sqrt.comp_continuousOn (continuous_abs.comp_continuousOn hc_det)
  have hc_pd1 : ∀ c a b, ContinuousOn
      (fun p : ℝ × (ι → ℝ) => pd c (fun y => metricPerturb g v p.1 y a b) p.2) S := fun c a b =>
    ((hc_pdg c a b).add (continuousOn_fst.mul (hc_pdv c a b))).congr fun p hp =>
      pd_metricPerturb hg hv (hS_U p hp) p.1 c a b
  have hc_pd2 : ∀ c d a b, ContinuousOn
      (fun p : ℝ × (ι → ℝ) => pd c (pd d (fun y => metricPerturb g v p.1 y a b)) p.2) S := by
    intro c d a b
    refine ((hc_pd2g c d a b).add (continuousOn_fst.mul (hc_pd2v c d a b))).congr fun p hp => ?_
    have hcongr : ∀ y ∈ U, pd d (fun z => metricPerturb g v p.1 z a b) y =
        pd d (fun z => g z a b) y + p.1 * pd d (fun z => v z a b) y := fun y hy =>
      pd_metricPerturb hg hv hy p.1 d a b
    rw [pd_congr hg.isOpen hcongr (hS_U p hp) c,
      pd_add (differentiableAt_of_smoothOn hg.isOpen (smooth_pd hg.isOpen (hg.smooth a b) d)
          (hS_U p hp))
        ((differentiableAt_of_smoothOn hg.isOpen (smooth_pd hg.isOpen (hv a b) d)
          (hS_U p hp)).const_mul p.1),
      pd_const_mul p.1 (differentiableAt_of_smoothOn hg.isOpen (smooth_pd hg.isOpen (hv a b) d)
        (hS_U p hp))]
    rfl
  have hc_pdinv : ∀ c a b, ContinuousOn
      (fun p : ℝ × (ι → ℝ) => pd c (fun y => (metricPerturb g v p.1 y)⁻¹ a b) p.2) S := by
    intro c a b
    have hcont : ContinuousOn (fun p : ℝ × (ι → ℝ) =>
        -∑ q, (∑ r, (metricPerturb g v p.1 p.2)⁻¹ a r *
          (pd c (fun y => g y r q) p.2 + p.1 * pd c (fun y => v y r q) p.2)) *
            (metricPerturb g v p.1 p.2)⁻¹ q b) S :=
      (continuousOn_finsetSum Finset.univ fun q _ =>
        (continuousOn_finsetSum Finset.univ fun r _ =>
          (hc_inv a r).mul ((hc_pdg c r q).add (continuousOn_fst.mul (hc_pdv c r q)))).mul
          (hc_inv q b)).neg
    refine hcont.congr fun p hp => ?_
    have hm := congrFun (congrFun (mpd_inv_metricPerturb hg hv hvsym (hS_U p hp)
      ((hS_met p hp).det_ne_zero p.2 (hS_U p hp)) c) a) b
    simpa only [mpd, Matrix.of_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul] using hm
  have hc_chr : ∀ a b c, ContinuousOn
      (fun p : ℝ × (ι → ℝ) => christoffel (metricPerturb g v p.1) a b c p.2) S := fun a b c =>
    continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun d _ =>
      (hc_inv a d).mul (((hc_pd1 b c d).add (hc_pd1 c b d)).sub (hc_pd1 d b c)))
  have hc_pdchr : ∀ c a d b, ContinuousOn
      (fun p : ℝ × (ι → ℝ) => pd c (christoffel (metricPerturb g v p.1) a d b) p.2) S := by
    intro c a d b
    have hcont : ContinuousOn (fun p : ℝ × (ι → ℝ) =>
        1 / 2 * ∑ k,
          (pd c (fun y => (metricPerturb g v p.1 y)⁻¹ a k) p.2 *
            (pd d (fun y => metricPerturb g v p.1 y b k) p.2 +
              pd b (fun y => metricPerturb g v p.1 y d k) p.2 -
              pd k (fun y => metricPerturb g v p.1 y d b) p.2) +
          (metricPerturb g v p.1 p.2)⁻¹ a k *
            (pd c (pd d (fun y => metricPerturb g v p.1 y b k)) p.2 +
              pd c (pd b (fun y => metricPerturb g v p.1 y d k)) p.2 -
              pd c (pd k (fun y => metricPerturb g v p.1 y d b)) p.2))) S :=
      continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun k _ =>
        ((hc_pdinv c a k).mul (((hc_pd1 d b k).add (hc_pd1 b d k)).sub (hc_pd1 k d b))).add
        ((hc_inv a k).mul (((hc_pd2 c d b k).add (hc_pd2 c b d k)).sub (hc_pd2 c k d b))))
    refine hcont.congr fun p hp => ?_
    have hmp := hS_met p hp
    have hxU := hS_U p hp
    have hsmL : ∀ k, ContDiffOn ℝ ∞ (fun y =>
        pd d (fun z => metricPerturb g v p.1 z b k) y +
          pd b (fun z => metricPerturb g v p.1 z d k) y -
          pd k (fun z => metricPerturb g v p.1 z d b) y) U := fun k =>
      ((smooth_pd hmp.isOpen (hmp.smooth b k) d).add
        (smooth_pd hmp.isOpen (hmp.smooth d k) b)).sub
        (smooth_pd hmp.isOpen (hmp.smooth d b) k)
    have hdiffL : ∀ k, DifferentiableAt ℝ (fun y =>
        pd d (fun z => metricPerturb g v p.1 z b k) y +
          pd b (fun z => metricPerturb g v p.1 z d k) y -
          pd k (fun z => metricPerturb g v p.1 z d b) y) p.2 := fun k =>
      differentiableAt_of_smoothOn hmp.isOpen (hsmL k) hxU
    have hdiffI : ∀ k, DifferentiableAt ℝ (fun y => (metricPerturb g v p.1 y)⁻¹ a k) p.2 :=
      fun k => differentiableAt_of_smoothOn hmp.isOpen (hmp.smooth_inv a k) hxU
    unfold christoffel
    rw [pd_const_mul (1 / 2) (DifferentiableAt.fun_sum fun k _ => (hdiffI k).fun_mul (hdiffL k)),
      pd_sum Finset.univ fun k _ => (hdiffI k).fun_mul (hdiffL k)]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pd_mul (hdiffI k) (hdiffL k),
      pd_sub
        ((differentiableAt_of_smoothOn hmp.isOpen (smooth_pd hmp.isOpen (hmp.smooth b k) d) hxU).fun_add
          (differentiableAt_of_smoothOn hmp.isOpen (smooth_pd hmp.isOpen (hmp.smooth d k) b) hxU))
        (differentiableAt_of_smoothOn hmp.isOpen (smooth_pd hmp.isOpen (hmp.smooth d b) k) hxU),
      pd_add
        (differentiableAt_of_smoothOn hmp.isOpen (smooth_pd hmp.isOpen (hmp.smooth b k) d) hxU)
        (differentiableAt_of_smoothOn hmp.isOpen (smooth_pd hmp.isOpen (hmp.smooth d k) b) hxU)]
  have hc_riem : ∀ a b c d, ContinuousOn
      (fun p : ℝ × (ι → ℝ) => riemann (metricPerturb g v p.1) a b c d p.2) S := fun a b c d =>
    ((hc_pdchr c a d b).sub (hc_pdchr d a c b)).add (continuousOn_finsetSum Finset.univ fun e _ =>
      ((hc_chr a c e).mul (hc_chr e d b)).sub ((hc_chr a d e).mul (hc_chr e c b)))
  have hc_ric : ∀ b d, ContinuousOn
      (fun p : ℝ × (ι → ℝ) => ricci (metricPerturb g v p.1) b d p.2) S := fun b d =>
    continuousOn_finsetSum Finset.univ fun a _ => hc_riem a b a d
  have hc_scal : ContinuousOn
      (fun p : ℝ × (ι → ℝ) => scalarCurvature (metricPerturb g v p.1) p.2) S :=
    continuousOn_finsetSum Finset.univ fun b _ =>
      continuousOn_finsetSum Finset.univ fun d _ => (hc_inv b d).mul (hc_ric b d)
  have hc_ein : ∀ a b, ContinuousOn
      (fun p : ℝ × (ι → ℝ) => einsteinTensor (metricPerturb g v p.1) p.2 a b) S := fun a b =>
    (hc_ric a b).sub ((hc_scal.div_const 2).mul
      ((hc_g a b).add (continuousOn_fst.mul (hc_v a b))))
  have hc_raisedEin : ∀ a b, ContinuousOn
      (fun p : ℝ × (ι → ℝ) => raisedEinstein (metricPerturb g v p.1) p.2 a b) S := fun a b => by
    have hfun : (fun p : ℝ × (ι → ℝ) => raisedEinstein (metricPerturb g v p.1) p.2 a b) =
        fun p => ∑ d, (∑ c, (metricPerturb g v p.1 p.2)⁻¹ a c *
          einsteinTensor (metricPerturb g v p.1) p.2 c d) *
            (metricPerturb g v p.1 p.2)⁻¹ d b := by
      ext p; simp [raisedEinstein, raise2, Matrix.mul_apply]
    rw [hfun]
    exact continuousOn_finsetSum Finset.univ fun d _ =>
      (continuousOn_finsetSum Finset.univ fun c _ => (hc_inv a c).mul (hc_ein c d)).mul
        (hc_inv d b)
  have hc_varInv : ∀ a b, ContinuousOn
      (fun p : ℝ × (ι → ℝ) => varInv (metricPerturb g v p.1) v p.2 a b) S := fun a b => by
    have hfun : (fun p : ℝ × (ι → ℝ) => varInv (metricPerturb g v p.1) v p.2 a b) =
        fun p => -∑ d, (∑ c, (metricPerturb g v p.1 p.2)⁻¹ a c * v p.2 c d) *
          (metricPerturb g v p.1 p.2)⁻¹ d b := by
      ext p; simp [varInv, Matrix.mul_apply]
    rw [hfun]
    exact (continuousOn_finsetSum Finset.univ fun d _ =>
      (continuousOn_finsetSum Finset.univ fun c _ => (hc_inv a c).mul (hc_v c d)).mul
        (hc_inv d b)).neg
  have hc_pd_varInv : ∀ c a b, ContinuousOn
      (fun p : ℝ × (ι → ℝ) => pd c (fun y => varInv (metricPerturb g v p.1) v y a b) p.2) S := by
    intro c a b
    have hmul_c : ∀ (F G : ℝ × (ι → ℝ) → Matrix ι ι ℝ),
        (∀ i j, ContinuousOn (fun p => F p i j) S) →
        (∀ i j, ContinuousOn (fun p => G p i j) S) →
        ∀ i j, ContinuousOn (fun p => (F p * G p) i j) S := fun F G hF hG i j =>
      continuousOn_finsetSum Finset.univ fun k _ => (hF i k).mul (hG k j)
    let M_inv : ℝ × (ι → ℝ) → Matrix ι ι ℝ := fun p => (metricPerturb g v p.1 p.2)⁻¹
    let M_pdg : ℝ × (ι → ℝ) → Matrix ι ι ℝ := fun p => mpd c (metricPerturb g v p.1) p.2
    let M_v : ℝ × (ι → ℝ) → Matrix ι ι ℝ := fun p => v p.2
    let M_pdv : ℝ × (ι → ℝ) → Matrix ι ι ℝ := fun p => mpd c v p.2
    have hcont : ContinuousOn (fun p =>
        (M_inv p * M_pdg p * M_inv p * M_v p * M_inv p -
          M_inv p * M_pdv p * M_inv p +
          M_inv p * M_v p * M_inv p * M_pdg p * M_inv p) a b) S :=
      ((hmul_c _ _ (hmul_c _ _ (hmul_c _ _ (hmul_c _ _ hc_inv (hc_pd1 c)) hc_inv)
          hc_v) hc_inv a b).sub
        (hmul_c _ _ (hmul_c _ _ hc_inv (hc_pdv c)) hc_inv a b)).add
        (hmul_c _ _ (hmul_c _ _ (hmul_c _ _ (hmul_c _ _ hc_inv hc_v) hc_inv) (hc_pd1 c)) hc_inv a b)
    refine hcont.congr fun p hp => ?_
    exact congrFun (congrFun (mpd_varInv (hS_met p hp) hv (hS_U p hp) c) a) b
  have hc_varChr : ∀ a b c, ContinuousOn
      (fun p : ℝ × (ι → ℝ) => varChristoffel (metricPerturb g v p.1) v a b c p.2) S := by
    intro a b c
    have hcont : ContinuousOn (fun p : ℝ × (ι → ℝ) =>
        1 / 2 * ∑ d,
          (varInv (metricPerturb g v p.1) v p.2 a d *
            (pd b (fun y => metricPerturb g v p.1 y c d) p.2 +
              pd c (fun y => metricPerturb g v p.1 y b d) p.2 -
              pd d (fun y => metricPerturb g v p.1 y b c) p.2) +
          (metricPerturb g v p.1 p.2)⁻¹ a d *
            (pd b (fun y => v y c d) p.2 + pd c (fun y => v y b d) p.2 -
              pd d (fun y => v y b c) p.2))) S :=
      continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun d _ =>
        ((hc_varInv a d).mul (((hc_pd1 b c d).add (hc_pd1 c b d)).sub (hc_pd1 d b c))).add
        ((hc_inv a d).mul (((hc_pdv b c d).add (hc_pdv c b d)).sub (hc_pdv d b c))))
    exact hcont.congr fun p hp =>
      varChristoffel_eq_direct (hS_met p hp) (hvsym p.2 (hS_U p hp)) (hS_U p hp) a b c
  have hc_pd_varChr : ∀ c a d b, ContinuousOn
      (fun p : ℝ × (ι → ℝ) => pd c (varChristoffel (metricPerturb g v p.1) v a d b) p.2) S := by
    intro c a d b
    have hcont : ContinuousOn (fun p : ℝ × (ι → ℝ) =>
        1 / 2 * ∑ k,
          ((pd c (fun y => varInv (metricPerturb g v p.1) v y a k) p.2 *
              (pd d (fun y => metricPerturb g v p.1 y b k) p.2 +
                pd b (fun y => metricPerturb g v p.1 y d k) p.2 -
                pd k (fun y => metricPerturb g v p.1 y d b) p.2) +
            varInv (metricPerturb g v p.1) v p.2 a k *
              (pd c (pd d (fun y => metricPerturb g v p.1 y b k)) p.2 +
                pd c (pd b (fun y => metricPerturb g v p.1 y d k)) p.2 -
                pd c (pd k (fun y => metricPerturb g v p.1 y d b)) p.2)) +
          (pd c (fun y => (metricPerturb g v p.1 y)⁻¹ a k) p.2 *
              (pd d (fun y => v y b k) p.2 + pd b (fun y => v y d k) p.2 -
                pd k (fun y => v y d b) p.2) +
            (metricPerturb g v p.1 p.2)⁻¹ a k *
              (pd c (pd d (fun y => v y b k)) p.2 + pd c (pd b (fun y => v y d k)) p.2 -
                pd c (pd k (fun y => v y d b)) p.2)))) S :=
      continuousOn_const.mul (continuousOn_finsetSum Finset.univ fun k _ =>
        (((hc_pd_varInv c a k).mul (((hc_pd1 d b k).add (hc_pd1 b d k)).sub (hc_pd1 k d b))).add
          ((hc_varInv a k).mul (((hc_pd2 c d b k).add (hc_pd2 c b d k)).sub
            (hc_pd2 c k d b)))).add
        (((hc_pdinv c a k).mul (((hc_pdv d b k).add (hc_pdv b d k)).sub (hc_pdv k d b))).add
          ((hc_inv a k).mul (((hc_pd2v c d b k).add (hc_pd2v c b d k)).sub (hc_pd2v c k d b)))))
    refine hcont.congr fun p hp => ?_
    have hmp := hS_met p hp
    have hxU := hS_U p hp
    let Lg : ι → (ι → ℝ) → ℝ := fun k y =>
      pd d (fun z => metricPerturb g v p.1 z b k) y +
        pd b (fun z => metricPerturb g v p.1 z d k) y -
        pd k (fun z => metricPerturb g v p.1 z d b) y
    let Lv : ι → (ι → ℝ) → ℝ := fun k y =>
      pd d (fun z => v z b k) y + pd b (fun z => v z d k) y - pd k (fun z => v z d b) y
    have hLg_sm : ∀ k, ContDiffOn ℝ ∞ (Lg k) U := fun k =>
      ((smooth_pd hmp.isOpen (hmp.smooth b k) d).add
        (smooth_pd hmp.isOpen (hmp.smooth d k) b)).sub
        (smooth_pd hmp.isOpen (hmp.smooth d b) k)
    have hLv_sm : ∀ k, ContDiffOn ℝ ∞ (Lv k) U := fun k =>
      ((smooth_pd hg.isOpen (hv b k) d).add (smooth_pd hg.isOpen (hv d k) b)).sub
        (smooth_pd hg.isOpen (hv d b) k)
    have hLg_diff : ∀ k, DifferentiableAt ℝ (Lg k) p.2 := fun k =>
      differentiableAt_of_smoothOn hmp.isOpen (hLg_sm k) hxU
    have hLv_diff : ∀ k, DifferentiableAt ℝ (Lv k) p.2 := fun k =>
      differentiableAt_of_smoothOn hg.isOpen (hLv_sm k) hxU
    have hvi_diff : ∀ k, DifferentiableAt ℝ (fun y => varInv (metricPerturb g v p.1) v y a k) p.2 :=
      fun k => differentiableAt_of_smoothOn hmp.isOpen (smooth_varInv hmp hv a k) hxU
    have hgi_diff : ∀ k, DifferentiableAt ℝ (fun y => (metricPerturb g v p.1 y)⁻¹ a k) p.2 :=
      fun k => differentiableAt_of_smoothOn hmp.isOpen (hmp.smooth_inv a k) hxU
    have hcongr : ∀ y ∈ U, varChristoffel (metricPerturb g v p.1) v a d b y =
        1 / 2 * ∑ k, (varInv (metricPerturb g v p.1) v y a k * Lg k y +
          (metricPerturb g v p.1 y)⁻¹ a k * Lv k y) := fun y hy =>
      varChristoffel_eq_direct hmp (hvsym y hy) hy a d b
    rw [pd_congr hmp.isOpen hcongr hxU c,
      pd_const_mul (1 / 2) (DifferentiableAt.fun_sum fun k _ =>
        ((hvi_diff k).fun_mul (hLg_diff k)).fun_add ((hgi_diff k).fun_mul (hLv_diff k))),
      pd_sum Finset.univ fun k _ =>
        ((hvi_diff k).fun_mul (hLg_diff k)).fun_add ((hgi_diff k).fun_mul (hLv_diff k))]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pd_add ((hvi_diff k).fun_mul (hLg_diff k)) ((hgi_diff k).fun_mul (hLv_diff k)),
      pd_mul (hvi_diff k) (hLg_diff k), pd_mul (hgi_diff k) (hLv_diff k)]
    have hpdLg : pd c (Lg k) p.2 =
        pd c (pd d (fun y => metricPerturb g v p.1 y b k)) p.2 +
          pd c (pd b (fun y => metricPerturb g v p.1 y d k)) p.2 -
          pd c (pd k (fun y => metricPerturb g v p.1 y d b)) p.2 := by
      rw [pd_sub
        ((differentiableAt_of_smoothOn hmp.isOpen (smooth_pd hmp.isOpen (hmp.smooth b k) d) hxU).fun_add
          (differentiableAt_of_smoothOn hmp.isOpen (smooth_pd hmp.isOpen (hmp.smooth d k) b) hxU))
        (differentiableAt_of_smoothOn hmp.isOpen (smooth_pd hmp.isOpen (hmp.smooth d b) k) hxU),
        pd_add
          (differentiableAt_of_smoothOn hmp.isOpen (smooth_pd hmp.isOpen (hmp.smooth b k) d) hxU)
          (differentiableAt_of_smoothOn hmp.isOpen (smooth_pd hmp.isOpen (hmp.smooth d k) b) hxU)]
    have hpdLv : pd c (Lv k) p.2 =
        pd c (pd d (fun y => v y b k)) p.2 + pd c (pd b (fun y => v y d k)) p.2 -
          pd c (pd k (fun y => v y d b)) p.2 := by
      rw [pd_sub
        ((differentiableAt_of_smoothOn hg.isOpen (smooth_pd hg.isOpen (hv b k) d) hxU).fun_add
          (differentiableAt_of_smoothOn hg.isOpen (smooth_pd hg.isOpen (hv d k) b) hxU))
        (differentiableAt_of_smoothOn hg.isOpen (smooth_pd hg.isOpen (hv d b) k) hxU),
        pd_add
          (differentiableAt_of_smoothOn hg.isOpen (smooth_pd hg.isOpen (hv b k) d) hxU)
          (differentiableAt_of_smoothOn hg.isOpen (smooth_pd hg.isOpen (hv d k) b) hxU)]
    rw [hpdLg, hpdLv]
  have hc_covVarChr : ∀ c a d b, ContinuousOn
      (fun p : ℝ × (ι → ℝ) => covDerivVarChristoffel (metricPerturb g v p.1) v c a d b p.2) S :=
    fun c a d b =>
      (((hc_pd_varChr c a d b).add
        (continuousOn_finsetSum Finset.univ fun e _ => (hc_chr a c e).mul (hc_varChr e d b))).sub
        (continuousOn_finsetSum Finset.univ fun e _ => (hc_chr e c d).mul (hc_varChr a e b))).sub
        (continuousOn_finsetSum Finset.univ fun e _ => (hc_chr e c b).mul (hc_varChr a d e))
  have hc_varRic : ∀ b d, ContinuousOn
      (fun p : ℝ × (ι → ℝ) => varRicci (metricPerturb g v p.1) v b d p.2) S := fun b d =>
    continuousOn_finsetSum Finset.univ fun a _ =>
      (hc_covVarChr a a d b).sub (hc_covVarChr d a a b)
  have hc_divPal : ContinuousOn
      (fun p : ℝ × (ι → ℝ) => vectorDivergence (metricPerturb g v p.1)
        (palatiniVector (metricPerturb g v p.1) v) p.2) S := by
    have hcont : ContinuousOn (fun p : ℝ × (ι → ℝ) =>
        ∑ b, ∑ d, (metricPerturb g v p.1 p.2)⁻¹ b d *
          varRicci (metricPerturb g v p.1) v b d p.2) S :=
      continuousOn_finsetSum Finset.univ fun b _ =>
        continuousOn_finsetSum Finset.univ fun d _ => (hc_inv b d).mul (hc_varRic b d)
    exact hcont.congr fun p hp =>
      (contracted_varRicci_eq_vectorDivergence (hS_met p hp) hv (hS_U p hp)).symm
  have hc_pair : ContinuousOn
      (fun p : ℝ × (ι → ℝ) =>
        matrixPairing (raisedEinstein (metricPerturb g v p.1) p.2 +
          Λ • (metricPerturb g v p.1 p.2)⁻¹) (v p.2)) S :=
    continuousOn_finsetSum Finset.univ fun a _ =>
      continuousOn_finsetSum Finset.univ fun b _ =>
        ((hc_raisedEin a b).add (continuousOn_const.mul (hc_inv a b))).mul (hc_v a b)
  exact ((hc_pair.neg).mul hc_vol).add (hc_divPal.mul hc_vol)

private theorem palatiniVector_support_subset {g v : (ι → ℝ) → Matrix ι ι ℝ} :
    tsupport (palatiniVector g v) ⊆ tsupport v := by
  refine closure_minimal ?_ (isClosed_tsupport v)
  intro x hx
  by_contra hnot
  apply hx
  have hv0 : v =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
  have hvx : v x = 0 := hv0.eq_of_nhds
  have hpd0 : ∀ c a b, pd c (fun y => v y a b) x = 0 := fun c a b => by
    have h1 : (fun y => v y a b) =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      hv0.mono fun y hy => by simp [hy]
    rw [pd, h1.fderiv_eq]; simp
  ext a
  simp [palatiniVector, varChristoffel, covDerivSymm2, hvx, hpd0]

private theorem smooth_palatiniVector {U : Set (ι → ℝ)} {g v : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : IsMetricOn g U) (hv : Smooth U v) (a : ι) :
    ContDiffOn ℝ 1 (fun y => palatiniVector g v y a) U := by
  have hinf : ContDiffOn ℝ ∞ (fun y => palatiniVector g v y a) U :=
    ContDiffOn.sum fun b _ => ContDiffOn.sum fun d _ =>
      ((hg.smooth_inv b d).mul (smooth_varChristoffel hg hv a d b)).sub
        ((hg.smooth_inv b a).mul (smooth_varChristoffel hg hv d d b))
  exact hinf.of_le (by simp)

private theorem smooth_ehLambdaIntegrand (Λ : ℝ) {U : Set (ι → ℝ)} {g : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : IsMetricOn g U) :
    ContDiffOn ℝ ∞ (fun x => ehLambdaIntegrand Λ g x) U :=
  (hg.smooth_scalarCurvature.sub contDiffOn_const).mul (smooth_volDensity hg)

theorem hasDerivAt_ehLambdaActionOn_compact (Λ : ℝ) {U K : Set (ι → ℝ)}
    {g v : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : IsMetricOn g U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hv : Smooth U v) (hvsym : ∀ x ∈ U, (v x)ᵀ = v x) (hsub : tsupport v ⊆ K) :
    HasDerivAt (fun ε => ehLambdaActionOn Λ K (metricPerturb g v ε))
      (-∫ x in U, matrixPairing (raisedEinstein g x + Λ • (g x)⁻¹) (v x) *
        volDensity g x) 0 := by
  obtain ⟨δ, hδ_pos, hmet⟩ := exists_delta_isMetricOn_compact hg hK hKU hv hvsym hsub
  have hcont_F' := continuousOn_ehLambda_deriv_joint Λ hg hKU hv hvsym hmet
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℝ) δ |>.prod hK).exists_bound_of_continuousOn hcont_F'
  have hF_meas : ∀ᶠ ε in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (fun x => ehLambdaIntegrand Λ (metricPerturb g v ε) x)
        (volume.restrict K) := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hδ_pos] with ε hε
    exact ((smooth_ehLambdaIntegrand Λ (hmet ε hε)).continuousOn.mono hKU).aestronglyMeasurable
      hK.isClosed.measurableSet
  have hF_int : Integrable (fun x => ehLambdaIntegrand Λ (metricPerturb g v 0) x)
      (volume.restrict K) :=
    ((smooth_ehLambdaIntegrand Λ (hmet 0 (Metric.mem_closedBall_self hδ_pos.le))).continuousOn.mono
      hKU).integrableOn_compact hK
  have hF'_0_cont : ContinuousOn (fun x => ehLambdaDerivIntegrand Λ g v 0 x) K := by
    have hcomp : ContinuousOn (fun x : ι → ℝ => ((0 : ℝ), x)) K :=
      continuousOn_const.prodMk continuousOn_id
    have hc := hcont_F'.comp hcomp fun x hx => ⟨Metric.mem_closedBall_self hδ_pos.le, hx⟩
    exact hc.congr fun _ _ => rfl
  have hF'_meas : AEStronglyMeasurable (fun x => ehLambdaDerivIntegrand Λ g v 0 x)
      (volume.restrict K) :=
    hF'_0_cont.aestronglyMeasurable hK.isClosed.measurableSet
  have hbound : ∀ᵐ x ∂(volume.restrict K), ∀ ε ∈ Metric.ball (0 : ℝ) δ,
      ‖ehLambdaDerivIntegrand Λ g v ε x‖ ≤ M := by
    filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with x hx ε hε
    exact hM (ε, x) ⟨Metric.ball_subset_closedBall hε, hx⟩
  have hbound_int : Integrable (fun _ : ι → ℝ => M) (volume.restrict K) :=
    integrableOn_const hK.measure_lt_top.ne
  have hdiff : ∀ᵐ x ∂(volume.restrict K), ∀ ε ∈ Metric.ball (0 : ℝ) δ,
      HasDerivAt (fun t => ehLambdaIntegrand Λ (metricPerturb g v t) x)
        (ehLambdaDerivIntegrand Λ g v ε x) ε := by
    filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with x hx ε hε
    have hεm : IsMetricOn (metricPerturb g v ε) U := hmet ε (Metric.ball_subset_closedBall hε)
    have hd0 : HasDerivAt (fun t => ehLambdaIntegrand Λ (metricPerturb (metricPerturb g v ε) v t) x)
        (ehLambdaDerivIntegrand Λ g v ε x) 0 :=
      hasDerivAt_ehLambdaLagrangeDensity Λ hεm hv hvsym (hKU hx)
    have hshift : HasDerivAt (fun t : ℝ => t - ε) 1 ε := by
      simpa using (hasDerivAt_id' ε).sub_const ε
    have hcomp := hd0.comp_of_eq ε hshift (sub_self ε).symm
    have hfun : (fun t : ℝ => ehLambdaIntegrand Λ (metricPerturb (metricPerturb g v ε) v (t - ε)) x) =
        fun t => ehLambdaIntegrand Λ (metricPerturb g v t) x := by
      ext t
      rw [← metricPerturb_shift, add_sub_cancel]
    have hcomp' : HasDerivAt (fun t => ehLambdaIntegrand Λ (metricPerturb g v t) x)
        (ehLambdaDerivIntegrand Λ g v ε x * 1) ε := by
      simpa only [Function.comp_def, hfun] using hcomp
    exact hcomp'.congr_deriv (mul_one _)
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds 0 hδ_pos)
    hF_meas hF_int hF'_meas hbound hbound_int hdiff).2
  have hF0_eq : ∀ x ∈ K, ehLambdaDerivIntegrand Λ g v 0 x =
      -matrixPairing (raisedEinstein g x + Λ • (g x)⁻¹) (v x) * volDensity g x +
      vectorDivergence g (palatiniVector g v) x * volDensity g x := by
    intro x _
    have hmp0 : metricPerturb g v 0 = g := by ext y a b; simp [metricPerturb]
    unfold ehLambdaDerivIntegrand
    rw [hmp0]
  have hterm1_cont : ContinuousOn
      (fun x => -matrixPairing (raisedEinstein g x + Λ • (g x)⁻¹) (v x) * volDensity g x) K := by
    have hc_ric : ∀ a b, ContinuousOn (fun y => ricci g a b y) U := fun a b =>
      (ContDiffOn.sum fun c _ => (hg.smooth_curv c b c a).congr fun y _ =>
        (curv_apply c a c b).symm).continuousOn
    have hc_ein : ∀ a b, ContinuousOn (fun y => einsteinTensor g y a b) U := fun a b =>
      (hc_ric a b).sub ((hg.smooth_scalarCurvature.div_const 2).mul (hg.smooth a b)).continuousOn
    have hc_rE : ∀ a b, ContinuousOn (fun y => raisedEinstein g y a b) U := fun a b => by
      have hfun : (fun y => raisedEinstein g y a b) =
          fun y => ∑ d, (∑ c, (g y)⁻¹ a c * einsteinTensor g y c d) * (g y)⁻¹ d b := by
        ext y; simp [raisedEinstein, raise2, Matrix.mul_apply]
      rw [hfun]
      exact continuousOn_finsetSum Finset.univ fun d _ =>
        (continuousOn_finsetSum Finset.univ fun c _ =>
          (hg.smooth_inv a c).continuousOn.mul (hc_ein c d)).mul (hg.smooth_inv d b).continuousOn
    have hc_pair : ContinuousOn
        (fun y => matrixPairing (raisedEinstein g y + Λ • (g y)⁻¹) (v y)) U :=
      continuousOn_finsetSum Finset.univ fun a _ =>
        continuousOn_finsetSum Finset.univ fun b _ =>
          ((hc_rE a b).add (continuousOn_const.mul (hg.smooth_inv a b).continuousOn)).mul
            (hv a b).continuousOn
    exact ((hc_pair.neg).mul (smooth_volDensity hg).continuousOn).mono hKU
  have hterm2_cont : ContinuousOn
      (fun x => vectorDivergence g (palatiniVector g v) x * volDensity g x) K := by
    have hcont : ContinuousOn (fun x => ehLambdaDerivIntegrand Λ g v 0 x -
        (-matrixPairing (raisedEinstein g x + Λ • (g x)⁻¹) (v x) * volDensity g x)) K :=
      hF'_0_cont.sub hterm1_cont
    exact hcont.congr fun x hx => by dsimp only; rw [hF0_eq x hx]; ring
  have hpal_supp : HasCompactSupport (palatiniVector g v) :=
    hK.of_isClosed_subset (isClosed_tsupport (palatiniVector g v))
      (palatiniVector_support_subset.trans hsub)
  have hdiv0 : ∫ x in K, vectorDivergence g (palatiniVector g v) x * volDensity g x = 0 :=
    curved_divergence_theorem_set hg (smooth_palatiniVector hg hv) hpal_supp
      (palatiniVector_support_subset.trans (hsub.trans hKU))
      (palatiniVector_support_subset.trans hsub)
  have hint_eq : ∫ x in K, ehLambdaDerivIntegrand Λ g v 0 x =
      -∫ x in U, matrixPairing (raisedEinstein g x + Λ • (g x)⁻¹) (v x) * volDensity g x := by
    rw [setIntegral_congr_fun hK.isClosed.measurableSet hF0_eq,
      integral_add (hterm1_cont.integrableOn_compact hK) (hterm2_cont.integrableOn_compact hK),
      hdiv0, add_zero]
    have hneg_pull : (fun x => -matrixPairing (raisedEinstein g x + Λ • (g x)⁻¹) (v x) *
        volDensity g x) =
        fun x => -(matrixPairing (raisedEinstein g x + Λ • (g x)⁻¹) (v x) * volDensity g x) := by
      ext x; ring
    rw [hneg_pull, integral_neg]
    congr 1
    have hzero_out : ∀ S : Set (ι → ℝ), tsupport v ⊆ S →
        ∫ x in S, matrixPairing (raisedEinstein g x + Λ • (g x)⁻¹) (v x) * volDensity g x =
          ∫ x, matrixPairing (raisedEinstein g x + Λ • (g x)⁻¹) (v x) * volDensity g x := by
      intro S hS
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      have hvx : v x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hS h))
      simp [matrixPairing, hvx]
    rw [hzero_out K hsub, hzero_out U (hsub.trans hKU)]
  change HasDerivAt (fun ε => ∫ x in K, ehLambdaIntegrand Λ (metricPerturb g v ε) x) _ 0
  exact hmain.congr_deriv hint_eq

theorem hasDerivAt_ehActionOn_compact {U K : Set (ι → ℝ)} {g v : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : IsMetricOn g U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hv : Smooth U v) (hvsym : ∀ x ∈ U, (v x)ᵀ = v x) (hsub : tsupport v ⊆ K) :
    HasDerivAt (fun ε => ehActionOn K (metricPerturb g v ε))
      (-∫ x in U, matrixPairing (raisedEinstein g x) (v x) * volDensity g x) 0 := by
  have h := hasDerivAt_ehLambdaActionOn_compact (0 : ℝ) hg hK hKU hv hvsym hsub
  simpa only [ehLambdaActionOn, ehActionOn, mul_zero, sub_zero, zero_smul, add_zero] using h

private theorem ehLambdaIntegrand_eq_outside_tsupport (Λ : ℝ)
    {g v : (ι → ℝ) → Matrix ι ι ℝ} (ε : ℝ) {x : ι → ℝ} (hx : x ∉ tsupport v) :
    (scalarCurvature (metricPerturb g v ε) x - 2 * Λ) * volDensity (metricPerturb g v ε) x =
      (scalarCurvature g x - 2 * Λ) * volDensity g x := by
  have hv0 : v =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  have hg_ev : metricPerturb g v ε =ᶠ[𝓝 x] g := hv0.mono fun y hy => by simp [metricPerturb, hy]
  have hchr_ev : ∀ a b c, christoffel (metricPerturb g v ε) a b c =ᶠ[𝓝 x] christoffel g a b c := by
    intro a b c
    obtain ⟨W, hWeq, hWopen, hWx⟩ := eventually_nhds_iff.mp hg_ev
    refine Filter.eventually_of_mem (hWopen.mem_nhds hWx) fun y hy => ?_
    unfold christoffel
    rw [hWeq y hy]
    congr 1
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [pd_congr hWopen (fun z hz => by rw [hWeq z hz]) hy b,
      pd_congr hWopen (fun z hz => by rw [hWeq z hz]) hy c,
      pd_congr hWopen (fun z hz => by rw [hWeq z hz]) hy d]
  have hsc : scalarCurvature (metricPerturb g v ε) x = scalarCurvature g x := by
    unfold scalarCurvature ricci riemann
    rw [hg_ev.eq_of_nhds]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [pd, pd, (hchr_ev a d b).fderiv_eq, pd, pd, (hchr_ev a a b).fderiv_eq]
    simp only [(hchr_ev _ _ _).eq_of_nhds]
  have hvol : volDensity (metricPerturb g v ε) x = volDensity g x := by
    unfold volDensity
    rw [hg_ev.eq_of_nhds]
  rw [hsc, hvol]

theorem hasDerivAt_ehLambdaActionDiff (Λ : ℝ) {U : Set (ι → ℝ)}
    {g v : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : IsMetricOn g U) (hv : Smooth U v) (hvsym : ∀ x ∈ U, (v x)ᵀ = v x)
    (hsupp : HasCompactSupport v) (hsub : tsupport v ⊆ U) :
    HasDerivAt (fun ε => ehLambdaActionDiff Λ U g v ε)
      (-∫ x in U, matrixPairing (raisedEinstein g x + Λ • (g x)⁻¹) (v x) *
        volDensity g x) 0 := by
  let K := tsupport v
  have hK : IsCompact K := hsupp
  obtain ⟨δ, hδ_pos, hmet⟩ := exists_delta_isMetricOn_compact hg hK hsub hv hvsym Subset.rfl
  have hev : (fun ε => ehLambdaActionDiff Λ U g v ε) =ᶠ[𝓝 (0 : ℝ)]
      fun ε => ehLambdaActionOn Λ K (metricPerturb g v ε) - ehLambdaActionOn Λ K g := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hδ_pos] with ε hε
    have hzero_out : ∀ S : Set (ι → ℝ), K ⊆ S →
        ∫ x in S, ((scalarCurvature (metricPerturb g v ε) x - 2 * Λ) *
            volDensity (metricPerturb g v ε) x -
          (scalarCurvature g x - 2 * Λ) * volDensity g x) =
        ∫ x, ((scalarCurvature (metricPerturb g v ε) x - 2 * Λ) *
            volDensity (metricPerturb g v ε) x -
          (scalarCurvature g x - 2 * Λ) * volDensity g x) := by
      intro S hS
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      rw [ehLambdaIntegrand_eq_outside_tsupport Λ ε (fun h => hx (hS h)), sub_self]
    unfold ehLambdaActionDiff ehLambdaActionOn
    rw [hzero_out U hsub, ← hzero_out K Subset.rfl]
    have hi1 : IntegrableOn (fun x => (scalarCurvature (metricPerturb g v ε) x - 2 * Λ) *
        volDensity (metricPerturb g v ε) x) K :=
      ((smooth_ehLambdaIntegrand Λ (hmet ε hε)).continuousOn.mono hsub).integrableOn_compact hK
    have hi2 : IntegrableOn (fun x => (scalarCurvature g x - 2 * Λ) * volDensity g x) K :=
      ((smooth_ehLambdaIntegrand Λ hg).continuousOn.mono hsub).integrableOn_compact hK
    exact integral_sub hi1 hi2
  exact ((hasDerivAt_ehLambdaActionOn_compact Λ hg hK hsub hv hvsym Subset.rfl).sub_const
    (ehLambdaActionOn Λ K g)).congr_of_eventuallyEq hev

theorem hasDerivAt_ehActionDiff {U : Set (ι → ℝ)} {g v : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : IsMetricOn g U) (hv : Smooth U v) (hvsym : ∀ x ∈ U, (v x)ᵀ = v x)
    (hsupp : HasCompactSupport v) (hsub : tsupport v ⊆ U) :
    HasDerivAt (fun ε => ehActionDiff U g v ε)
      (-∫ x in U, matrixPairing (raisedEinstein g x) (v x) * volDensity g x) 0 := by
  have h := hasDerivAt_ehLambdaActionDiff (0 : ℝ) hg hv hvsym hsupp hsub
  simpa only [ehLambdaActionDiff, ehActionDiff, mul_zero, sub_zero, zero_smul, add_zero] using h

theorem hasDerivAt_ehLambdaActionOn_of_integrable (Λ : ℝ) {U : Set (ι → ℝ)}
    {g v : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : IsMetricOn g U)
    (hint : IntegrableOn (fun x => (scalarCurvature g x - 2 * Λ) * volDensity g x) U)
    (hv : Smooth U v) (hvsym : ∀ x ∈ U, (v x)ᵀ = v x)
    (hsupp : HasCompactSupport v) (hsub : tsupport v ⊆ U) :
    HasDerivAt (fun ε => ehLambdaActionOn Λ U (metricPerturb g v ε))
      (-∫ x in U, matrixPairing (raisedEinstein g x + Λ • (g x)⁻¹) (v x) *
        volDensity g x) 0 := by
  obtain ⟨δ, hδ_pos, hmet⟩ := exists_delta_isMetricOn_compact hg hsupp hsub hv hvsym Subset.rfl
  have hev : (fun ε => ehLambdaActionOn Λ U (metricPerturb g v ε)) =ᶠ[𝓝 (0 : ℝ)]
      fun ε => ehLambdaActionOn Λ U g + ehLambdaActionDiff Λ U g v ε := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hδ_pos] with ε hε
    let d : (ι → ℝ) → ℝ := fun x =>
      (scalarCurvature (metricPerturb g v ε) x - 2 * Λ) * volDensity (metricPerturb g v ε) x -
        (scalarCurvature g x - 2 * Λ) * volDensity g x
    have hd_cont : Continuous d := by
      refine continuous_iff_continuousAt.mpr fun x => ?_
      by_cases hx : x ∈ U
      · have h1 := ((smooth_ehLambdaIntegrand Λ (hmet ε hε)).continuousOn.sub
          (smooth_ehLambdaIntegrand Λ hg).continuousOn).continuousAt (hg.isOpen.mem_nhds hx)
        exact h1
      · have hnot : x ∉ tsupport v := fun h => hx (hsub h)
        have hzero : d =ᶠ[𝓝 x] 0 := by
          filter_upwards [(isClosed_tsupport v).isOpen_compl.mem_nhds hnot] with y hy
          simp only [d, Pi.zero_apply]
          rw [ehLambdaIntegrand_eq_outside_tsupport Λ ε hy, sub_self]
        exact continuousAt_const.congr hzero.symm
    have hd_supp : HasCompactSupport d := by
      refine hsupp.mono' ?_
      intro x hx
      by_contra hnot
      apply hx
      simp only [d]
      rw [ehLambdaIntegrand_eq_outside_tsupport Λ ε hnot, sub_self]
    have hd_int : IntegrableOn d U := (hd_cont.integrable_of_hasCompactSupport hd_supp).integrableOn
    unfold ehLambdaActionOn ehLambdaActionDiff
    have hsplit : (fun x => (scalarCurvature (metricPerturb g v ε) x - 2 * Λ) *
        volDensity (metricPerturb g v ε) x) =
        fun x => (scalarCurvature g x - 2 * Λ) * volDensity g x + d x := by
      ext x; simp [d]
    rw [hsplit, integral_add hint hd_int]
  exact ((hasDerivAt_ehLambdaActionDiff Λ hg hv hvsym hsupp hsub).const_add
    (ehLambdaActionOn Λ U g)).congr_of_eventuallyEq hev

theorem hasDerivAt_ehActionOn_of_integrable {U : Set (ι → ℝ)} {g v : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : IsMetricOn g U)
    (hint : IntegrableOn (fun x => scalarCurvature g x * volDensity g x) U)
    (hv : Smooth U v) (hvsym : ∀ x ∈ U, (v x)ᵀ = v x)
    (hsupp : HasCompactSupport v) (hsub : tsupport v ⊆ U) :
    HasDerivAt (fun ε => ehActionOn U (metricPerturb g v ε))
      (-∫ x in U, matrixPairing (raisedEinstein g x) (v x) * volDensity g x) 0 := by
  have hint' : IntegrableOn (fun x => (scalarCurvature g x - 2 * (0 : ℝ)) * volDensity g x) U := by
    simpa only [mul_zero, sub_zero] using hint
  have h := hasDerivAt_ehLambdaActionOn_of_integrable (0 : ℝ) hg hint' hv hvsym hsupp hsub
  simpa only [ehLambdaActionOn, ehActionOn, mul_zero, sub_zero, zero_smul, add_zero] using h

private theorem raisedEinstein_add_lambda_eq_zero_iff (Λ : ℝ) {U : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} (hg : IsMetricOn g U) {x : ι → ℝ} (hx : x ∈ U) :
    raisedEinstein g x + Λ • (g x)⁻¹ = 0 ↔ einsteinTensor g x + Λ • g x = 0 := by
  have hfac : raisedEinstein g x + Λ • (g x)⁻¹ =
      (g x)⁻¹ * (einsteinTensor g x + Λ • g x) * (g x)⁻¹ := by
    unfold raisedEinstein raise2
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hg.inv_mul hx,
      Matrix.one_mul]
  rw [hfac]
  constructor
  · intro h0
    have h1 := congrArg (fun M => g x * M * g x) h0
    simp only [Matrix.mul_zero, Matrix.zero_mul] at h1
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hg.inv_mul hx, Matrix.mul_one, ← Matrix.mul_assoc,
      hg.mul_inv hx, Matrix.one_mul] at h1
    exact h1
  · intro h0
    rw [h0, Matrix.mul_zero, Matrix.zero_mul]

private theorem continuousOn_raisedEinstein_add_lambda (Λ : ℝ) {U : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} (hg : IsMetricOn g U) (a b : ι) :
    ContinuousOn (fun x => (raisedEinstein g x + Λ • (g x)⁻¹) a b) U := by
  have hc_ric : ∀ p q, ContinuousOn (fun y => ricci g p q y) U := fun p q =>
    (ContDiffOn.sum fun c _ => (hg.smooth_curv c q c p).congr fun y _ =>
      (curv_apply c p c q).symm).continuousOn
  have hc_ein : ∀ p q, ContinuousOn (fun y => einsteinTensor g y p q) U := fun p q =>
    (hc_ric p q).sub ((hg.smooth_scalarCurvature.div_const 2).mul (hg.smooth p q)).continuousOn
  have hc_rE : ContinuousOn (fun y => raisedEinstein g y a b) U := by
    have hfun : (fun y => raisedEinstein g y a b) =
        fun y => ∑ d, (∑ c, (g y)⁻¹ a c * einsteinTensor g y c d) * (g y)⁻¹ d b := by
      ext y; simp [raisedEinstein, raise2, Matrix.mul_apply]
    rw [hfun]
    exact continuousOn_finsetSum Finset.univ fun d _ =>
      (continuousOn_finsetSum Finset.univ fun c _ =>
        (hg.smooth_inv a c).continuousOn.mul (hc_ein c d)).mul (hg.smooth_inv d b).continuousOn
  exact hc_rE.add (continuousOn_const.mul (hg.smooth_inv a b).continuousOn)

private theorem raisedEinstein_add_lambda_symm (Λ : ℝ) {U : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} (hg : IsMetricOn g U) {x : ι → ℝ} (hx : x ∈ U) :
    (raisedEinstein g x + Λ • (g x)⁻¹)ᵀ = raisedEinstein g x + Λ • (g x)⁻¹ := by
  have hric_sym : (ricciMatrix g x)ᵀ = ricciMatrix g x := by
    ext a b; exact hg.ricci_symm hx b a
  have hein_sym : (einsteinTensor g x)ᵀ = einsteinTensor g x := by
    unfold einsteinTensor
    rw [Matrix.transpose_sub, Matrix.transpose_smul, hric_sym, hg.symm x hx]
  unfold raisedEinstein raise2
  rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
    hg.inv_transpose hx, hein_sym, Matrix.mul_assoc]

theorem ehLambdaActionDiff_stationary_iff_einstein_lambda_eq_zero (Λ : ℝ) {U : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} (hg : IsMetricOn g U) :
    (∀ (v : (ι → ℝ) → Matrix ι ι ℝ),
      Smooth U v → (∀ x ∈ U, (v x)ᵀ = v x) → HasCompactSupport v → tsupport v ⊆ U →
      deriv (fun ε => ehLambdaActionDiff Λ U g v ε) 0 = 0) ↔
      (∀ x ∈ U, einsteinTensor g x + Λ • g x = 0) := by
  constructor
  · intro hstat x hx
    have hzero : ∀ y ∈ U, raisedEinstein g y + Λ • (g y)⁻¹ = 0 :=
      symm_matrix_eq_zero_of_integral_pairing_volDensity_eq_zero hg
        (continuousOn_raisedEinstein_add_lambda Λ hg)
        (fun y hy => raisedEinstein_add_lambda_symm Λ hg hy)
        (fun v hv hvsym hsupp hsub => by
          have hd := (hasDerivAt_ehLambdaActionDiff Λ hg (fun a b => (hv a b).contDiffOn)
            hvsym hsupp hsub).deriv
          have h0 := hstat v (fun a b => (hv a b).contDiffOn) hvsym hsupp hsub
          linarith)
    exact (raisedEinstein_add_lambda_eq_zero_iff Λ hg hx).mp (hzero x hx)
  · intro hein v hv hvsym hsupp hsub
    rw [(hasDerivAt_ehLambdaActionDiff Λ hg hv hvsym hsupp hsub).deriv]
    have h0 : ∀ x ∈ U, matrixPairing (raisedEinstein g x + Λ • (g x)⁻¹) (v x) * volDensity g x = 0 :=
      fun x hx => by
        rw [(raisedEinstein_add_lambda_eq_zero_iff Λ hg hx).mpr (hein x hx)]
        simp [matrixPairing]
    rw [setIntegral_congr_fun hg.isOpen.measurableSet h0, integral_zero, neg_zero]

theorem ehActionDiff_stationary_iff_einstein_eq_zero {U : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} (hg : IsMetricOn g U) :
    (∀ (v : (ι → ℝ) → Matrix ι ι ℝ),
      Smooth U v → (∀ x ∈ U, (v x)ᵀ = v x) → HasCompactSupport v → tsupport v ⊆ U →
      deriv (fun ε => ehActionDiff U g v ε) 0 = 0) ↔
      (∀ x ∈ U, einsteinTensor g x = 0) := by
  have h := ehLambdaActionDiff_stationary_iff_einstein_lambda_eq_zero (0 : ℝ) hg
  simpa only [ehLambdaActionDiff, ehActionDiff, mul_zero, sub_zero, zero_smul, add_zero] using h

theorem ehLambdaActionOn_stationary_iff_einstein_lambda_eq_zero (Λ : ℝ) {U : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} (hg : IsMetricOn g U) :
    (∀ (K : Set (ι → ℝ)), IsCompact K → K ⊆ U →
      ∀ (v : (ι → ℝ) → Matrix ι ι ℝ),
        Smooth U v → (∀ x ∈ U, (v x)ᵀ = v x) → tsupport v ⊆ K →
        deriv (fun ε => ehLambdaActionOn Λ K (metricPerturb g v ε)) 0 = 0) ↔
      (∀ x ∈ U, einsteinTensor g x + Λ • g x = 0) := by
  constructor
  · intro hstat x hx
    have hzero : ∀ y ∈ U, raisedEinstein g y + Λ • (g y)⁻¹ = 0 :=
      symm_matrix_eq_zero_of_integral_pairing_volDensity_eq_zero hg
        (continuousOn_raisedEinstein_add_lambda Λ hg)
        (fun y hy => raisedEinstein_add_lambda_symm Λ hg hy)
        (fun v hv hvsym hsupp hsub => by
          have hd := (hasDerivAt_ehLambdaActionOn_compact Λ hg hsupp hsub
            (fun a b => (hv a b).contDiffOn) hvsym Subset.rfl).deriv
          have h0 := hstat (tsupport v) hsupp hsub v (fun a b => (hv a b).contDiffOn)
            hvsym Subset.rfl
          linarith)
    exact (raisedEinstein_add_lambda_eq_zero_iff Λ hg hx).mp (hzero x hx)
  · intro hein K hK hKU v hv hvsym hsub
    rw [(hasDerivAt_ehLambdaActionOn_compact Λ hg hK hKU hv hvsym hsub).deriv]
    have h0 : ∀ x ∈ U, matrixPairing (raisedEinstein g x + Λ • (g x)⁻¹) (v x) * volDensity g x = 0 :=
      fun x hx => by
        rw [(raisedEinstein_add_lambda_eq_zero_iff Λ hg hx).mpr (hein x hx)]
        simp [matrixPairing]
    rw [setIntegral_congr_fun hg.isOpen.measurableSet h0, integral_zero, neg_zero]

theorem ehActionOn_stationary_iff_einstein_eq_zero {U : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} (hg : IsMetricOn g U) :
    (∀ (K : Set (ι → ℝ)), IsCompact K → K ⊆ U →
      ∀ (v : (ι → ℝ) → Matrix ι ι ℝ),
        Smooth U v → (∀ x ∈ U, (v x)ᵀ = v x) → tsupport v ⊆ K →
        deriv (fun ε => ehActionOn K (metricPerturb g v ε)) 0 = 0) ↔
      (∀ x ∈ U, einsteinTensor g x = 0) := by
  have h := ehLambdaActionOn_stationary_iff_einstein_lambda_eq_zero (0 : ℝ) hg
  simpa only [ehLambdaActionOn, ehActionOn, mul_zero, sub_zero, zero_smul, add_zero] using h

theorem ehLambdaActionOn_stationary_iff_einstein_lambda_eq_zero_of_integrable (Λ : ℝ)
    {U : Set (ι → ℝ)} {g : (ι → ℝ) → Matrix ι ι ℝ} (hg : IsMetricOn g U)
    (hint : IntegrableOn (fun x => (scalarCurvature g x - 2 * Λ) * volDensity g x) U) :
    (∀ (v : (ι → ℝ) → Matrix ι ι ℝ),
      Smooth U v → (∀ x ∈ U, (v x)ᵀ = v x) → HasCompactSupport v → tsupport v ⊆ U →
      deriv (fun ε => ehLambdaActionOn Λ U (metricPerturb g v ε)) 0 = 0) ↔
      (∀ x ∈ U, einsteinTensor g x + Λ • g x = 0) := by
  constructor
  · intro hstat x hx
    have hzero : ∀ y ∈ U, raisedEinstein g y + Λ • (g y)⁻¹ = 0 :=
      symm_matrix_eq_zero_of_integral_pairing_volDensity_eq_zero hg
        (continuousOn_raisedEinstein_add_lambda Λ hg)
        (fun y hy => raisedEinstein_add_lambda_symm Λ hg hy)
        (fun v hv hvsym hsupp hsub => by
          have hd := (hasDerivAt_ehLambdaActionOn_of_integrable Λ hg hint
            (fun a b => (hv a b).contDiffOn) hvsym hsupp hsub).deriv
          have h0 := hstat v (fun a b => (hv a b).contDiffOn) hvsym hsupp hsub
          linarith)
    exact (raisedEinstein_add_lambda_eq_zero_iff Λ hg hx).mp (hzero x hx)
  · intro hein v hv hvsym hsupp hsub
    rw [(hasDerivAt_ehLambdaActionOn_of_integrable Λ hg hint hv hvsym hsupp hsub).deriv]
    have h0 : ∀ x ∈ U, matrixPairing (raisedEinstein g x + Λ • (g x)⁻¹) (v x) * volDensity g x = 0 :=
      fun x hx => by
        rw [(raisedEinstein_add_lambda_eq_zero_iff Λ hg hx).mpr (hein x hx)]
        simp [matrixPairing]
    rw [setIntegral_congr_fun hg.isOpen.measurableSet h0, integral_zero, neg_zero]

theorem ehActionOn_stationary_iff_einstein_eq_zero_of_integrable {U : Set (ι → ℝ)}
    {g : (ι → ℝ) → Matrix ι ι ℝ} (hg : IsMetricOn g U)
    (hint : IntegrableOn (fun x => scalarCurvature g x * volDensity g x) U) :
    (∀ (v : (ι → ℝ) → Matrix ι ι ℝ),
      Smooth U v → (∀ x ∈ U, (v x)ᵀ = v x) → HasCompactSupport v → tsupport v ⊆ U →
      deriv (fun ε => ehActionOn U (metricPerturb g v ε)) 0 = 0) ↔
      (∀ x ∈ U, einsteinTensor g x = 0) := by
  have hint' : IntegrableOn (fun x => (scalarCurvature g x - 2 * (0 : ℝ)) * volDensity g x) U := by
    simpa only [mul_zero, sub_zero] using hint
  have h := ehLambdaActionOn_stationary_iff_einstein_lambda_eq_zero_of_integrable (0 : ℝ) hg hint'
  simpa only [ehLambdaActionOn, ehActionOn, mul_zero, sub_zero, zero_smul, add_zero] using h

end EinsteinHilbertAction

section CurvedWitnesses

def conformalEuclid3 (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Real.exp (2 * x 0) • (1 : Matrix (Fin 3) (Fin 3) ℝ)

theorem sdsMetric_isMetricOn (M Λ : ℝ) :
    IsMetricOn (PhysProof.ChargedAndDeSitterBlackHoles.sdsMetric M Λ)
      (PhysProof.ChargedAndDeSitterBlackHoles.sdsDomain M Λ) := by
  have hhyp := PhysProof.ChargedAndDeSitterBlackHoles.sdsDomain_sphericalHyp M Λ
  refine ⟨hhyp.isOpen, fun a b => ?_, fun y _ => ?_, fun y hy => ?_⟩
  · have hr_cd : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ => x 1)
        (PhysProof.ChargedAndDeSitterBlackHoles.sdsDomain M Λ) :=
      (ContinuousLinearMap.proj (1 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff.contDiffOn
    have hθ_cd : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ => x 2)
        (PhysProof.ChargedAndDeSitterBlackHoles.sdsDomain M Λ) :=
      (ContinuousLinearMap.proj (2 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff.contDiffOn
    have hF_cd : ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ =>
        PhysProof.ChargedAndDeSitterBlackHoles.sdsF M Λ (x 1))
        (PhysProof.ChargedAndDeSitterBlackHoles.sdsDomain M Λ) :=
      (contDiffOn_const.sub (contDiffOn_const.div hr_cd fun y hy => hhyp.r_ne_zero y hy)).sub
        (contDiffOn_const.mul (hr_cd.pow 2))
    fin_cases a <;> fin_cases b <;>
      simp only [PhysProof.ChargedAndDeSitterBlackHoles.sdsMetric,
        PhysProof.ChargedAndDeSitterBlackHoles.sphericalMetric, Matrix.diagonal]
    · exact hF_cd.neg
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact hF_cd.inv fun y hy => hhyp.f_ne_zero y hy
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact hr_cd.pow 2
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact (hr_cd.pow 2).mul ((Real.contDiff_sin.comp_contDiffOn hθ_cd).pow 2)
  · unfold PhysProof.ChargedAndDeSitterBlackHoles.sdsMetric
      PhysProof.ChargedAndDeSitterBlackHoles.sphericalMetric
    exact Matrix.diagonal_transpose _
  · unfold PhysProof.ChargedAndDeSitterBlackHoles.sdsMetric
      PhysProof.ChargedAndDeSitterBlackHoles.sphericalMetric
    rw [Matrix.det_diagonal, Fin.prod_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hr := hhyp.r_ne_zero y hy
    have hf := hhyp.f_ne_zero y hy
    have hs := hhyp.sin_ne_zero y hy
    have hval : -(PhysProof.ChargedAndDeSitterBlackHoles.sdsF M Λ (y 1)) *
        (PhysProof.ChargedAndDeSitterBlackHoles.sdsF M Λ (y 1))⁻¹ * y 1 ^ 2 *
        (y 1 ^ 2 * Real.sin (y 2) ^ 2) = -(y 1 ^ 4 * Real.sin (y 2) ^ 2) := by
      field_simp [hf]
    rw [hval]
    exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 4 hr) (pow_ne_zero 2 hs))

private theorem exists_nonstationary_compact {ι : Type*} [Fintype ι] [DecidableEq ι] (Λ : ℝ)
    {U : Set (ι → ℝ)} {g : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : IsMetricOn g U) {x₀ : ι → ℝ} (hx₀ : x₀ ∈ U)
    (hne : einsteinTensor g x₀ + Λ • g x₀ ≠ 0) :
    ∃ K, IsCompact K ∧ K ⊆ U ∧
      ∃ v : (ι → ℝ) → Matrix ι ι ℝ,
        Smooth U v ∧ (∀ x ∈ U, (v x)ᵀ = v x) ∧ tsupport v ⊆ K ∧
        deriv (fun ε => ehLambdaActionOn Λ K (metricPerturb g v ε)) 0 ≠ 0 := by
  by_contra h
  push Not at h
  have hein := (ehLambdaActionOn_stationary_iff_einstein_lambda_eq_zero Λ hg).mp h x₀ hx₀
  exact hne hein

private theorem exists_nonstationary_on_closedBall {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : IsMetricOn g univ) (hne : einsteinTensor g 0 ≠ 0) :
    ∃ v : (ι → ℝ) → Matrix ι ι ℝ,
      Smooth univ v ∧ (∀ x, (v x)ᵀ = v x) ∧ tsupport v ⊆ Metric.closedBall 0 2 ∧
      deriv (fun ε => ehActionOn (Metric.closedBall 0 2) (metricPerturb g v ε)) 0 ≠ 0 := by
  have hgB : IsMetricOn g (Metric.ball (0 : ι → ℝ) 2) :=
    ⟨Metric.isOpen_ball, fun a b => (hg.smooth a b).mono (subset_univ _),
      fun x _ => hg.symm x (mem_univ x), fun x _ => hg.det_ne_zero x (mem_univ x)⟩
  have h0B : (0 : ι → ℝ) ∈ Metric.ball (0 : ι → ℝ) 2 := Metric.mem_ball_self (by norm_num)
  have hne0 : einsteinTensor g 0 + (0 : ℝ) • g 0 ≠ 0 := by simpa only [zero_smul, add_zero] using hne
  obtain ⟨K, hK, hKB, v, hvB, hvsymB, hsubK, hderiv⟩ :=
    exists_nonstationary_compact (0 : ℝ) hgB h0B hne0
  have hsubB : tsupport v ⊆ Metric.ball (0 : ι → ℝ) 2 := hsubK.trans hKB
  have hsubCB : tsupport v ⊆ Metric.closedBall (0 : ι → ℝ) 2 :=
    hsubB.trans Metric.ball_subset_closedBall
  have hv_univ : Smooth univ v := fun a b => by
    refine (contDiff_iff_contDiffAt.mpr fun x => ?_).contDiffOn
    by_cases hx : x ∈ Metric.ball (0 : ι → ℝ) 2
    · exact (hvB a b).contDiffAt (Metric.isOpen_ball.mem_nhds hx)
    · have hnot : x ∉ tsupport v := fun h => hx (hsubB h)
      have hz : (fun y => v y a b) =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport v).isOpen_compl.mem_nhds hnot] with y hy
        simp [image_eq_zero_of_notMem_tsupport hy]
      exact contDiffAt_const.congr_of_eventuallyEq hz
  have hvsym_univ : ∀ x, (v x)ᵀ = v x := fun x => by
    by_cases hx : x ∈ Metric.ball (0 : ι → ℝ) 2
    · exact hvsymB x hx
    · have hnot : x ∉ tsupport v := fun h => hx (hsubB h)
      simp [image_eq_zero_of_notMem_tsupport hnot]
  refine ⟨v, hv_univ, hvsym_univ, hsubCB, ?_⟩
  have hd1 := (hasDerivAt_ehLambdaActionOn_compact (0 : ℝ) hgB hK hKB hvB hvsymB hsubK).deriv
  have hd2 := (hasDerivAt_ehActionOn_compact hg (isCompact_closedBall 0 2) (subset_univ _)
    hv_univ (fun x _ => hvsym_univ x) hsubCB).deriv
  have hint_eq : ∫ x in Metric.ball (0 : ι → ℝ) 2,
      matrixPairing (raisedEinstein g x + (0 : ℝ) • (g x)⁻¹) (v x) * volDensity g x =
      ∫ x in (univ : Set (ι → ℝ)), matrixPairing (raisedEinstein g x) (v x) * volDensity g x := by
    simp only [zero_smul, add_zero]
    rw [Measure.restrict_univ]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have hvx : v x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hsubB h))
    simp [matrixPairing, hvx]
  rw [hd2, ← hint_eq, ← hd1]
  exact hderiv

theorem schwarzschild_eh_stationary_and_lambda_nonstationary_witness :
    let g := PhysProof.Physics.Gravity.SchwarzschildVacuum.schwarzschildMetric 2
    let U := PhysProof.Physics.Gravity.SchwarzschildVacuum.U_ext 2
    IsMetricOn g U ∧
    (∃ x ∈ U, riemann g 2 3 2 3 x ≠ 0) ∧
    (∀ (v : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ),
      Smooth U v → (∀ x ∈ U, (v x)ᵀ = v x) → HasCompactSupport v → tsupport v ⊆ U →
      deriv (fun ε => ehActionOn U (metricPerturb g v ε)) 0 = 0) ∧
    (∃ K, IsCompact K ∧ K ⊆ U ∧
      ∃ v : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ,
        Smooth U v ∧ (∀ x ∈ U, (v x)ᵀ = v x) ∧ tsupport v ⊆ K ∧
        deriv (fun ε => ehLambdaActionOn 1 K (metricPerturb g v ε)) 0 ≠ 0) := by
  intro g U
  have hg : IsMetricOn g U :=
    PhysProof.Physics.Gravity.SchwarzschildVacuum.schwarzschild_isMetricOn (by norm_num)
  have hx0 : PhysProof.Physics.Gravity.SchwarzschildVacuum.witnessPoint ∈ U :=
    PhysProof.Physics.Gravity.SchwarzschildVacuum.schwarzschild_witness_at_r4.1
  have hcurv : riemann g 2 3 2 3 PhysProof.Physics.Gravity.SchwarzschildVacuum.witnessPoint ≠ 0 :=
    PhysProof.Physics.Gravity.SchwarzschildVacuum.schwarzschild_curved_of_pos (by norm_num) hx0
  have hint : IntegrableOn (fun x => scalarCurvature g x * volDensity g x) U := by
    have h0 : IntegrableOn (fun _ : Fin 4 → ℝ => (0 : ℝ)) U := integrableOn_zero
    refine h0.congr_fun (fun x hx => ?_) hg.isOpen.measurableSet
    rw [PhysProof.Physics.Gravity.SchwarzschildVacuum.schwarzschild_scalarCurvature_eq_zero
      (by norm_num) x hx, zero_mul]
  have hsw : ∀ x ∈ U, einsteinTensor g x = 0 :=
    PhysProof.Physics.Gravity.SchwarzschildVacuum.schwarzschild_solves_vacuum_einstein (by norm_num)
  have hstat := (ehActionOn_stationary_iff_einstein_eq_zero_of_integrable hg hint).mpr hsw
  have hne : einsteinTensor g PhysProof.Physics.Gravity.SchwarzschildVacuum.witnessPoint +
      (1 : ℝ) • g PhysProof.Physics.Gravity.SchwarzschildVacuum.witnessPoint ≠ 0 := by
    rw [hsw _ hx0, zero_add, one_smul]
    intro h0
    have hd := hg.det_ne_zero _ hx0
    rw [h0, Matrix.det_zero] at hd
    exact hd rfl
  exact ⟨hg, ⟨_, hx0, hcurv⟩, hstat, exists_nonstationary_compact 1 hg hx0 hne⟩

theorem deSitter_lambda_stationary_and_vacuum_nonstationary_witness :
    let g := PhysProof.ChargedAndDeSitterBlackHoles.sdsMetric 0 1
    let U := PhysProof.ChargedAndDeSitterBlackHoles.sdsDomain 0 1
    IsMetricOn g U ∧
    (∀ x ∈ U, scalarCurvature g x = 4) ∧
    (∀ (K : Set (Fin 4 → ℝ)), IsCompact K → K ⊆ U →
      ∀ (v : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ),
        Smooth U v → (∀ x ∈ U, (v x)ᵀ = v x) → tsupport v ⊆ K →
        deriv (fun ε => ehLambdaActionOn 1 K (metricPerturb g v ε)) 0 = 0) ∧
    (∃ K, IsCompact K ∧ K ⊆ U ∧
      ∃ v : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ,
        Smooth U v ∧ (∀ x ∈ U, (v x)ᵀ = v x) ∧ tsupport v ⊆ K ∧
        deriv (fun ε => ehActionOn K (metricPerturb g v ε)) 0 ≠ 0) := by
  intro g U
  have hg : IsMetricOn g U := sdsMetric_isMetricOn 0 1
  have hsc : ∀ x ∈ U, scalarCurvature g x = 4 := fun x hx => by
    have h := (PhysProof.ChargedAndDeSitterBlackHoles.schwarzschildDeSitter_einstein_lambda 0 1 hx).1
    linarith
  have hein1 : ∀ x ∈ U, einsteinTensor g x + (1 : ℝ) • g x = 0 := fun x hx =>
    (PhysProof.ChargedAndDeSitterBlackHoles.schwarzschildDeSitter_einstein_lambda 0 1 hx).2.2
  have hstat := (ehLambdaActionOn_stationary_iff_einstein_lambda_eq_zero 1 hg).mpr hein1
  let x₀ : Fin 4 → ℝ := ![0, 1, Real.pi / 2, 0]
  have hx₀ : x₀ ∈ U := by
    refine ⟨by simp [x₀], ?_, ?_⟩
    · simp only [x₀, Matrix.cons_val_one,
        PhysProof.ChargedAndDeSitterBlackHoles.sdsF]
      norm_num
    · simp only [x₀, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Real.sin_pi_div_two]
      norm_num
  have hne : einsteinTensor g x₀ + (0 : ℝ) • g x₀ ≠ 0 := by
    rw [zero_smul, add_zero]
    intro h0
    have h1 := hein1 x₀ hx₀
    rw [h0, zero_add, one_smul] at h1
    have hd := hg.det_ne_zero x₀ hx₀
    rw [h1, Matrix.det_zero] at hd
    exact hd rfl
  obtain ⟨K, hK, hKU, v, hv, hvsym, hsub, hderiv⟩ := exists_nonstationary_compact 0 hg hx₀ hne
  refine ⟨hg, hsc, hstat, K, hK, hKU, v, hv, hvsym, hsub, ?_⟩
  simpa only [ehLambdaActionOn, ehActionOn, mul_zero, sub_zero] using hderiv

theorem expFLRW_nonstationary_witness :
    let g := PhysProof.CurvedNullToTensor.expFLRW (d := 4) 1
    IsMetricOn g univ ∧
    (∀ x : Fin 4 → ℝ, scalarCurvature g x ≠ 0) ∧
    (∃ v : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ,
      Smooth univ v ∧ (∀ x, (v x)ᵀ = v x) ∧ tsupport v ⊆ Metric.closedBall 0 2 ∧
      deriv (fun ε => ehActionOn (Metric.closedBall 0 2) (metricPerturb g v ε)) 0 ≠ 0) := by
  intro g
  have hg : IsMetricOn g univ := PhysProof.CurvedNullToTensor.expFLRW_isMetricOn 1
  have hsc : ∀ x : Fin 4 → ℝ, scalarCurvature g x ≠ 0 :=
    (PhysProof.CurvedNullToTensor.expFLRW_curved_null_to_tensor_witness (d := 4) (by omega)
      (α := 1) (c := 1) one_ne_zero one_ne_zero).2.1
  have hne : einsteinTensor g 0 ≠ 0 := by
    intro h0
    have he := PhysProof.CurvedNullToTensor.expFLRW_einstein_tensor_eq (d := 4) (α := 1) (c := 1)
      one_ne_zero (0 : Fin 4 → ℝ)
    change einsteinTensor g 0 = (1 : ℝ) • PhysProof.CurvedNullToTensor.coastingFluid (d := 4) 1 1 at he
    rw [h0] at he
    have h00 := congrFun (congrFun he 0) 0
    simp [PhysProof.CurvedNullToTensor.coastingFluid] at h00
    norm_num at h00
  exact ⟨hg, hsc, exists_nonstationary_on_closedBall hg hne⟩

private theorem pd_conformalEuclid3 (e a b : Fin 3) (x : Fin 3 → ℝ) :
    pd e (fun y => conformalEuclid3 y a b) x =
      (if e = 0 then 2 else 0) * conformalEuclid3 x a b := by
  have hproj : HasFDerivAt (fun y : Fin 3 → ℝ => y 0)
      (ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ) x :=
    (ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ).hasFDerivAt
  have h2 : HasFDerivAt (fun y : Fin 3 → ℝ => 2 * y 0)
      ((2 : ℝ) • (ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ)) x :=
    hproj.const_mul 2
  have hexp : HasFDerivAt (fun y : Fin 3 → ℝ => Real.exp (2 * y 0))
      (Real.exp (2 * x 0) • ((2 : ℝ) •
        (ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ))) x :=
    h2.exp
  have hfun : (fun y : Fin 3 → ℝ => conformalEuclid3 y a b) =
      fun y => Real.exp (2 * y 0) * (1 : Matrix (Fin 3) (Fin 3) ℝ) a b := by
    ext y; simp [conformalEuclid3]
  rw [hfun, pd, (hexp.mul_const _).fderiv]
  change (1 : Matrix (Fin 3) (Fin 3) ℝ) a b *
      (Real.exp (2 * x 0) * (2 * (Pi.single e (1 : ℝ) : Fin 3 → ℝ) 0)) = _
  by_cases he : e = 0
  · subst he; simp [conformalEuclid3]; ring
  · simp [conformalEuclid3, he, Ne.symm he]

private theorem conformalEuclid3_inv (x : Fin 3 → ℝ) :
    (conformalEuclid3 x)⁻¹ = Real.exp (-(2 * x 0)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  unfold conformalEuclid3
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← Real.exp_add, add_neg_cancel,
    Real.exp_zero, one_smul]

private theorem christoffel_conformalEuclid3 (a b c : Fin 3) (x : Fin 3 → ℝ) :
    christoffel conformalEuclid3 a b c x =
      (if b = 0 ∧ c = a then 1 else 0) + (if c = 0 ∧ b = a then 1 else 0) -
        (if a = 0 ∧ b = c then 1 else 0) := by
  unfold christoffel
  rw [conformalEuclid3_inv]
  have hexp : Real.exp (-(2 * x 0)) * Real.exp (2 * x 0) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  simp only [Matrix.smul_apply, smul_eq_mul, pd_conformalEuclid3]
  rw [Finset.sum_eq_single a]
  · simp only [conformalEuclid3, Matrix.one_apply, ↓reduceIte, mul_one, Matrix.smul_apply,
      smul_eq_mul]
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp <;> linarith [hexp]
  · intro d _ hda
    simp [Ne.symm hda]
  · simp

theorem positive_definite_3d_signature_witness :
    let gFlat : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun _ => 1
    IsMetricOn gFlat univ ∧
    (∀ x, (gFlat x).det = 1) ∧
    (∀ (v : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ),
      Smooth univ v → (∀ x, (v x)ᵀ = v x) → HasCompactSupport v →
      deriv (fun ε => ehActionOn univ (metricPerturb gFlat v ε)) 0 = 0) ∧
    IsMetricOn conformalEuclid3 univ ∧
    (∀ x, 0 < (conformalEuclid3 x).det) ∧
    (∀ x, scalarCurvature conformalEuclid3 x = -2 * Real.exp (-(2 * x 0))) ∧
    (∃ v : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ,
      Smooth univ v ∧ (∀ x, (v x)ᵀ = v x) ∧ tsupport v ⊆ Metric.closedBall 0 2 ∧
      deriv (fun ε => ehActionOn (Metric.closedBall 0 2)
        (metricPerturb conformalEuclid3 v ε)) 0 ≠ 0) := by
  intro gFlat
  have hflat_met : IsMetricOn gFlat univ :=
    ⟨isOpen_univ, fun _ _ => contDiffOn_const, fun _ _ => Matrix.transpose_one,
      fun _ _ => by simp [gFlat]⟩
  have hflat_chr : ∀ a b c x, christoffel gFlat a b c x = 0 := fun a b c x => by
    unfold christoffel; simp [gFlat, pd_const]
  have hflat_ric : ∀ b d x, ricci gFlat b d x = 0 := fun b d x => by
    unfold ricci riemann
    refine Finset.sum_eq_zero fun a _ => ?_
    have hc : ∀ p q r, pd p (christoffel gFlat a q r) x = 0 := fun p q r => by
      have : christoffel gFlat a q r = fun _ => 0 := funext fun y => hflat_chr a q r y
      rw [this, pd_const]
    simp [hc, hflat_chr]
  have hflat_sc : ∀ x, scalarCurvature gFlat x = 0 := fun x => by
    unfold scalarCurvature; simp [hflat_ric]
  have hflat_ein : ∀ x ∈ (univ : Set (Fin 3 → ℝ)), einsteinTensor gFlat x = 0 := fun x _ => by
    ext a b; simp [einsteinTensor, ricciMatrix, hflat_ric, hflat_sc]
  have hflat_int : IntegrableOn (fun x => scalarCurvature gFlat x * volDensity gFlat x) univ := by
    have : (fun x => scalarCurvature gFlat x * volDensity gFlat x) = fun _ => 0 := by
      ext x; simp [hflat_sc]
    rw [this]; exact integrableOn_zero
  have hflat_stat : ∀ (v : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ),
      Smooth univ v → (∀ x, (v x)ᵀ = v x) → HasCompactSupport v →
      deriv (fun ε => ehActionOn univ (metricPerturb gFlat v ε)) 0 = 0 := fun v hv hvsym hsupp =>
    (ehActionOn_stationary_iff_einstein_eq_zero_of_integrable hflat_met hflat_int).mpr hflat_ein
      v hv (fun x _ => hvsym x) hsupp (subset_univ _)
  have hconf_det : ∀ x, (conformalEuclid3 x).det = Real.exp (6 * x 0) := fun x => by
    unfold conformalEuclid3
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, ← Real.exp_natCast_mul]
    congr 1; ring
  have hconf_det_pos : ∀ x, 0 < (conformalEuclid3 x).det := fun x => by
    rw [hconf_det x]; exact Real.exp_pos _
  have hconf_met : IsMetricOn conformalEuclid3 univ := by
    refine ⟨isOpen_univ, fun a b => ?_, fun x _ => ?_, fun x _ => (hconf_det_pos x).ne'⟩
    · have hexp : ContDiff ℝ ∞ (fun y : Fin 3 → ℝ => Real.exp (2 * y 0)) :=
        Real.contDiff_exp.comp (contDiff_const.mul
          (ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ).contDiff)
      exact (hexp.mul contDiff_const).contDiffOn
    · unfold conformalEuclid3
      rw [Matrix.transpose_smul, Matrix.transpose_one]
  have hconf_ric : ∀ b d x, ricci conformalEuclid3 b d x =
      if b = d ∧ b ≠ 0 then -1 else 0 := fun b d x => by
    have hpd0 : ∀ c a p q, pd c (christoffel conformalEuclid3 a p q) x = 0 := fun c a p q => by
      have : christoffel conformalEuclid3 a p q = fun _ =>
          (if p = 0 ∧ q = a then 1 else 0) + (if q = 0 ∧ p = a then 1 else 0) -
            (if a = 0 ∧ p = q then 1 else 0) :=
        funext fun y => christoffel_conformalEuclid3 a p q y
      rw [this, pd_const]
    unfold ricci riemann
    simp only [hpd0, sub_self, zero_add, christoffel_conformalEuclid3, Fin.sum_univ_three]
    fin_cases b <;> fin_cases d <;> norm_num
  have hconf_sc : ∀ x, scalarCurvature conformalEuclid3 x = -2 * Real.exp (-(2 * x 0)) := fun x => by
    unfold scalarCurvature
    rw [conformalEuclid3_inv]
    simp only [hconf_ric, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.sum_univ_three]
    norm_num
    ring
  have hconf_ne : einsteinTensor conformalEuclid3 0 ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp only [einsteinTensor, ricciMatrix, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.zero_apply, hconf_ric, hconf_sc, conformalEuclid3,
      Matrix.one_apply, ↓reduceIte, Pi.zero_apply, mul_zero, neg_zero, Real.exp_zero] at h00
    norm_num at h00
  exact ⟨hflat_met, fun x => by simp [gFlat], hflat_stat, hconf_met, hconf_det_pos, hconf_sc,
    exists_nonstationary_on_closedBall hconf_met hconf_ne⟩

end CurvedWitnesses

assert_no_sorry hasDerivAt_inv_metricPerturb
assert_pure_kernel hasDerivAt_inv_metricPerturb
assert_statement_coupled hasDerivAt_inv_metricPerturb [IsMetricOn, metricPerturb, varInv]

assert_no_sorry hasDerivAt_volDensity_metricPerturb
assert_pure_kernel hasDerivAt_volDensity_metricPerturb
assert_statement_coupled hasDerivAt_volDensity_metricPerturb
  [IsMetricOn, volDensity, metricPerturb, matrixPairing]

assert_no_sorry hasDerivAt_christoffel_metricPerturb
assert_pure_kernel hasDerivAt_christoffel_metricPerturb
assert_statement_coupled hasDerivAt_christoffel_metricPerturb
  [IsMetricOn, Smooth, christoffel, metricPerturb, varChristoffel]

assert_no_sorry hasDerivAt_riemann_metricPerturb
assert_pure_kernel hasDerivAt_riemann_metricPerturb
assert_statement_coupled hasDerivAt_riemann_metricPerturb
  [IsMetricOn, Smooth, riemann, metricPerturb, varRiemann]

assert_no_sorry hasDerivAt_ricci_metricPerturb
assert_pure_kernel hasDerivAt_ricci_metricPerturb
assert_statement_coupled hasDerivAt_ricci_metricPerturb
  [IsMetricOn, Smooth, ricci, metricPerturb, varRicci]

assert_no_sorry contracted_varRicci_eq_vectorDivergence
assert_pure_kernel contracted_varRicci_eq_vectorDivergence
assert_statement_coupled contracted_varRicci_eq_vectorDivergence
  [IsMetricOn, Smooth, varRicci, vectorDivergence, palatiniVector]

assert_no_sorry hasDerivAt_scalarCurvature_metricPerturb
assert_pure_kernel hasDerivAt_scalarCurvature_metricPerturb
assert_statement_coupled hasDerivAt_scalarCurvature_metricPerturb
  [IsMetricOn, Smooth, scalarCurvature, metricPerturb, matrixPairing, raise2, ricciMatrix,
    vectorDivergence, palatiniVector]

assert_no_sorry hasDerivAt_ehLagrangeDensity
assert_pure_kernel hasDerivAt_ehLagrangeDensity
assert_statement_coupled hasDerivAt_ehLagrangeDensity
  [IsMetricOn, Smooth, scalarCurvature, metricPerturb, volDensity, matrixPairing, raisedEinstein,
    vectorDivergence, palatiniVector]

assert_no_sorry hasDerivAt_ehLambdaLagrangeDensity
assert_pure_kernel hasDerivAt_ehLambdaLagrangeDensity
assert_statement_coupled hasDerivAt_ehLambdaLagrangeDensity
  [IsMetricOn, Smooth, scalarCurvature, metricPerturb, volDensity, matrixPairing, raisedEinstein,
    vectorDivergence, palatiniVector]

assert_no_sorry metricPerturb_minkowski_eq
assert_pure_kernel metricPerturb_minkowski_eq
assert_statement_coupled metricPerturb_minkowski_eq
  [metricPerturb, PhysProof.CurvedNullToTensor.minkowskiMat,
    PhysProof.LinearizedGravitationalWaves.perturbedMetric]

assert_no_sorry einsteinTensor_eq_linearized_einsteinMatrix
assert_pure_kernel einsteinTensor_eq_linearized_einsteinMatrix
assert_statement_coupled einsteinTensor_eq_linearized_einsteinMatrix
  [einsteinTensor, PhysProof.LinearizedGravitationalWaves.einsteinMatrix]

assert_no_sorry varChristoffel_minkowski_eq_linChristoffel
assert_pure_kernel varChristoffel_minkowski_eq_linChristoffel
assert_statement_coupled varChristoffel_minkowski_eq_linChristoffel
  [varChristoffel, PhysProof.CurvedNullToTensor.minkowskiMat,
    PhysProof.LinearizedGravitationalWaves.linChristoffel]

assert_no_sorry varRiemann_minkowski_eq_linRiemann
assert_pure_kernel varRiemann_minkowski_eq_linRiemann
assert_statement_coupled varRiemann_minkowski_eq_linRiemann
  [varRiemann, PhysProof.CurvedNullToTensor.minkowskiMat,
    PhysProof.LinearizedGravitationalWaves.linRiemann]

assert_no_sorry varRicci_minkowski_eq_linRicci
assert_pure_kernel varRicci_minkowski_eq_linRicci
assert_statement_coupled varRicci_minkowski_eq_linRicci
  [varRicci, PhysProof.CurvedNullToTensor.minkowskiMat,
    PhysProof.LinearizedGravitationalWaves.linRicci]

assert_no_sorry volDensity_eq_curvedVolumeMetricRecovery
assert_pure_kernel volDensity_eq_curvedVolumeMetricRecovery
assert_statement_coupled volDensity_eq_curvedVolumeMetricRecovery
  [volDensity, PhysProof.Pregeometry.CurvedVolumeMetricRecovery.volDensity]

assert_no_sorry hasDerivAt_ehLambdaActionOn_compact
assert_pure_kernel hasDerivAt_ehLambdaActionOn_compact
assert_statement_coupled hasDerivAt_ehLambdaActionOn_compact
  [IsMetricOn, Smooth, ehLambdaActionOn, metricPerturb, matrixPairing, raisedEinstein, volDensity]

assert_no_sorry hasDerivAt_ehActionOn_compact
assert_pure_kernel hasDerivAt_ehActionOn_compact
assert_statement_coupled hasDerivAt_ehActionOn_compact
  [IsMetricOn, Smooth, ehActionOn, metricPerturb, matrixPairing, raisedEinstein, volDensity]

assert_no_sorry hasDerivAt_ehLambdaActionDiff
assert_pure_kernel hasDerivAt_ehLambdaActionDiff
assert_statement_coupled hasDerivAt_ehLambdaActionDiff
  [IsMetricOn, Smooth, ehLambdaActionDiff, matrixPairing, raisedEinstein, volDensity]

assert_no_sorry hasDerivAt_ehActionDiff
assert_pure_kernel hasDerivAt_ehActionDiff
assert_statement_coupled hasDerivAt_ehActionDiff
  [IsMetricOn, Smooth, ehActionDiff, matrixPairing, raisedEinstein, volDensity]

assert_no_sorry hasDerivAt_ehLambdaActionOn_of_integrable
assert_pure_kernel hasDerivAt_ehLambdaActionOn_of_integrable
assert_statement_coupled hasDerivAt_ehLambdaActionOn_of_integrable
  [IsMetricOn, scalarCurvature, volDensity, Smooth, ehLambdaActionOn, metricPerturb, matrixPairing,
    raisedEinstein]

assert_no_sorry hasDerivAt_ehActionOn_of_integrable
assert_pure_kernel hasDerivAt_ehActionOn_of_integrable
assert_statement_coupled hasDerivAt_ehActionOn_of_integrable
  [IsMetricOn, scalarCurvature, volDensity, Smooth, ehActionOn, metricPerturb, matrixPairing,
    raisedEinstein]

assert_no_sorry ehLambdaActionDiff_stationary_iff_einstein_lambda_eq_zero
assert_pure_kernel ehLambdaActionDiff_stationary_iff_einstein_lambda_eq_zero
assert_statement_coupled ehLambdaActionDiff_stationary_iff_einstein_lambda_eq_zero
  [IsMetricOn, Smooth, ehLambdaActionDiff, einsteinTensor]

assert_no_sorry ehActionDiff_stationary_iff_einstein_eq_zero
assert_pure_kernel ehActionDiff_stationary_iff_einstein_eq_zero
assert_statement_coupled ehActionDiff_stationary_iff_einstein_eq_zero
  [IsMetricOn, Smooth, ehActionDiff, einsteinTensor]

assert_no_sorry ehLambdaActionOn_stationary_iff_einstein_lambda_eq_zero
assert_pure_kernel ehLambdaActionOn_stationary_iff_einstein_lambda_eq_zero
assert_statement_coupled ehLambdaActionOn_stationary_iff_einstein_lambda_eq_zero
  [IsMetricOn, Smooth, ehLambdaActionOn, metricPerturb, einsteinTensor]

assert_no_sorry ehActionOn_stationary_iff_einstein_eq_zero
assert_pure_kernel ehActionOn_stationary_iff_einstein_eq_zero
assert_statement_coupled ehActionOn_stationary_iff_einstein_eq_zero
  [IsMetricOn, Smooth, ehActionOn, metricPerturb, einsteinTensor]

assert_no_sorry ehLambdaActionOn_stationary_iff_einstein_lambda_eq_zero_of_integrable
assert_pure_kernel ehLambdaActionOn_stationary_iff_einstein_lambda_eq_zero_of_integrable
assert_statement_coupled ehLambdaActionOn_stationary_iff_einstein_lambda_eq_zero_of_integrable
  [IsMetricOn, scalarCurvature, volDensity, Smooth, ehLambdaActionOn, metricPerturb, einsteinTensor]

assert_no_sorry ehActionOn_stationary_iff_einstein_eq_zero_of_integrable
assert_pure_kernel ehActionOn_stationary_iff_einstein_eq_zero_of_integrable
assert_statement_coupled ehActionOn_stationary_iff_einstein_eq_zero_of_integrable
  [IsMetricOn, scalarCurvature, volDensity, Smooth, ehActionOn, metricPerturb, einsteinTensor]

assert_no_sorry sdsMetric_isMetricOn
assert_pure_kernel sdsMetric_isMetricOn
assert_statement_coupled sdsMetric_isMetricOn
  [IsMetricOn, PhysProof.ChargedAndDeSitterBlackHoles.sdsMetric,
    PhysProof.ChargedAndDeSitterBlackHoles.sdsDomain]

assert_no_sorry schwarzschild_eh_stationary_and_lambda_nonstationary_witness
assert_pure_kernel schwarzschild_eh_stationary_and_lambda_nonstationary_witness
assert_statement_coupled schwarzschild_eh_stationary_and_lambda_nonstationary_witness
  [PhysProof.Physics.Gravity.SchwarzschildVacuum.schwarzschildMetric,
    PhysProof.Physics.Gravity.SchwarzschildVacuum.U_ext, IsMetricOn, riemann, Smooth, ehActionOn,
    ehLambdaActionOn, metricPerturb]

assert_no_sorry deSitter_lambda_stationary_and_vacuum_nonstationary_witness
assert_pure_kernel deSitter_lambda_stationary_and_vacuum_nonstationary_witness
assert_statement_coupled deSitter_lambda_stationary_and_vacuum_nonstationary_witness
  [PhysProof.ChargedAndDeSitterBlackHoles.sdsMetric,
    PhysProof.ChargedAndDeSitterBlackHoles.sdsDomain, IsMetricOn, scalarCurvature, Smooth,
    ehLambdaActionOn, ehActionOn, metricPerturb]

assert_no_sorry expFLRW_nonstationary_witness
assert_pure_kernel expFLRW_nonstationary_witness
assert_statement_coupled expFLRW_nonstationary_witness
  [PhysProof.CurvedNullToTensor.expFLRW, IsMetricOn, scalarCurvature, Smooth, ehActionOn,
    metricPerturb]

assert_no_sorry positive_definite_3d_signature_witness
assert_pure_kernel positive_definite_3d_signature_witness
assert_statement_coupled positive_definite_3d_signature_witness
  [IsMetricOn, Smooth, ehActionOn, metricPerturb, conformalEuclid3, scalarCurvature]

end PhysProof.Pregeometry.EinsteinHilbertVariation
