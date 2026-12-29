import PhysProof.Linter
import PhysProof.Foundations.Pregeometry.AlexandrovZeeman
import PhysProof.Physics.Gravity.CurvedNullToTensor
import PhysProof.Util.AssertPureKernel
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Util.AssertNoSorry

/-! Curved Volume-Metric Recovery — Light cones and Lorentzian volume fix the metric in d ≥ 3. -/

noncomputable section

namespace PhysProof.Pregeometry.CurvedVolumeMetricRecovery

open Set Filter Topology Matrix MeasureTheory
open PhysProof.Pregeometry.AlexandrovZeeman
open PhysProof.CurvedNullToTensor
open PhysProof.CoordinateCurvature
open scoped ContDiff ENNReal

section PointwiseRecovery

theorem eq_one_of_pos_pow_eq_one {c : ℝ} (hc : 0 < c) {d : ℕ} (hd : d ≠ 0) (h : c ^ d = 1) :
    c = 1 :=
  (pow_eq_one_iff_of_nonneg hc.le hd).1 h

theorem minkowskiMat_eq_diagonal {d : ℕ} [NeZero d] :
    minkowskiMat (d := d) = Matrix.diagonal (fun i : Fin d => if i = 0 then (-1 : ℝ) else 1) := by
  ext i j
  simp only [minkowskiMat, Matrix.of_apply, minkowskiDiag, Matrix.diagonal_apply]

theorem minkowskiMat_det {d : ℕ} [NeZero d] :
    (minkowskiMat (d := d)).det = -1 := by
  rw [minkowskiMat_eq_diagonal, Matrix.det_diagonal]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin d)), ite_eq_left rfl]
  have hrest : ∏ i ∈ Finset.univ.erase (0 : Fin d), (if i = 0 then (-1 : ℝ) else 1) = 1 :=
    Finset.prod_eq_one fun i hi => ite_eq_right (Finset.mem_erase.1 hi).1
  rw [hrest, mul_one]

theorem minkowskiInner_eq_matrixBilin {d : ℕ} [NeZero d] (u v : Fin d → ℝ) :
    minkowskiInner u v = matrixBilin (minkowskiMat (d := d)) u v := by
  rw [matrixBilin_apply, minkowskiMat_eq_diagonal]
  unfold minkowskiInner dotProduct
  simp only [Matrix.mulVec_diagonal]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin d))]
  congr 1
  · simp
  · exact Finset.sum_congr rfl fun i hi => by
      simp [ite_eq_right (Finset.mem_erase.1 hi).1]

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def basisGram {d : ℕ} (b : Module.Basis (Fin d) ℝ V) (g : LinearMap.BilinForm ℝ V) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => g (b i) (b j)

theorem basisGram_smul {d : ℕ} (b : Module.Basis (Fin d) ℝ V) (c : ℝ)
    (g : LinearMap.BilinForm ℝ V) :
    basisGram b (c • g) = c • basisGram b g := by
  ext i j
  simp [basisGram]

theorem basisGram_congr {d : ℕ} (b₁ b₂ : Module.Basis (Fin d) ℝ V)
    (g : LinearMap.BilinForm ℝ V) :
    basisGram b₂ g =
      (b₁.toMatrix b₂)ᵀ * basisGram b₁ g * (b₁.toMatrix b₂) := by
  ext i j
  simp only [basisGram, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
  have hrep : ∀ k : Fin d, b₂ k = ∑ m : Fin d, (b₁.toMatrix b₂ m k) • b₁ m := fun k => by
    conv_lhs => rw [← b₁.sum_repr (b₂ k)]
    exact Finset.sum_congr rfl fun m _ => by rw [Module.Basis.toMatrix_apply]
  conv_lhs => rw [hrep i, hrep j]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  ring

theorem basisGram_det_ne_zero [FiniteDimensional ℝ V] {d : ℕ}
    (b : Module.Basis (Fin d) ℝ V) {g : LinearMap.BilinForm ℝ V}
    (hg : HasLorentzianSignature g) : (basisGram b g).det ≠ 0 := by
  obtain ⟨-, d', hne', _, ⟨ob⟩⟩ := hg
  have hdd' : d = d' := by
    have h1 := Module.finrank_eq_card_basis b
    have h2 := ob.finrank_eq
    rw [Fintype.card_fin] at h1
    omega
  subst hdd'
  have hob_gram : basisGram ob.basis g = minkowskiMat := by
    ext i j
    simp [basisGram, ob.orthonormal, minkowskiMat]
  rw [basisGram_congr ob.basis b g, hob_gram, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, minkowskiMat_det]
  have hP : (ob.basis.toMatrix b).det ≠ 0 := by
    have hmul : ob.basis.toMatrix b * b.toMatrix ob.basis = 1 :=
      Module.Basis.toMatrix_mul_toMatrix_flip ob.basis b
    have hdet := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact left_ne_zero_of_mul_eq_one hdet
  exact mul_ne_zero (mul_ne_zero hP (by norm_num)) hP

theorem lorentzian_metric_recovery_intrinsic [FiniteDimensional ℝ V]
    (hd3 : 3 ≤ Module.finrank ℝ V) {g₁ g₂ : LinearMap.BilinForm ℝ V}
    (hg₁ : HasLorentzianSignature g₁) (hg₂ : HasLorentzianSignature g₂)
    (hnull : ∀ k : V, g₁ k k = 0 → g₂ k k = 0)
    (hdet : |LinearMap.det (raiseOp g₁ hg₁.nondegenerate g₂)| = 1) :
    g₂ = g₁ := by
  obtain ⟨f, hfpos, hf⟩ := dim_ge_three_lorentzian_scale_pos hg₁ hg₂ hd3 hnull
  have hg2 : g₂ = f • g₁ := LinearMap.ext fun u => LinearMap.ext fun v => hf u v
  have hraise : raiseOp g₁ hg₁.nondegenerate g₂ = f • LinearMap.id := by
    rw [hg2, raiseOp_smul, raiseOp_self]
  rw [hraise, LinearMap.det_smul, LinearMap.det_id, mul_one,
    abs_of_pos (pow_pos hfpos _)] at hdet
  have hf1 : f = 1 := eq_one_of_pos_pow_eq_one hfpos (by omega) hdet
  rw [hg2, hf1, one_smul]

theorem lorentzian_metric_recovery_basis [FiniteDimensional ℝ V] {d : ℕ} (hd3 : 3 ≤ d)
    (b : Module.Basis (Fin d) ℝ V) {g₁ g₂ : LinearMap.BilinForm ℝ V}
    (hg₁ : HasLorentzianSignature g₁) (hg₂ : HasLorentzianSignature g₂)
    (hnull : ∀ k : V, g₁ k k = 0 → g₂ k k = 0)
    (hvol : |(basisGram b g₁).det| = |(basisGram b g₂).det|) :
    g₂ = g₁ := by
  have hfin : 3 ≤ Module.finrank ℝ V := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
    exact hd3
  obtain ⟨f, hfpos, hf⟩ := dim_ge_three_lorentzian_scale_pos hg₁ hg₂ hfin hnull
  have hg2 : g₂ = f • g₁ := LinearMap.ext fun u => LinearMap.ext fun v => hf u v
  rw [hg2, basisGram_smul, Matrix.det_smul, Fintype.card_fin, abs_mul,
    abs_of_pos (pow_pos hfpos d)] at hvol
  have hdet1 : |(basisGram b g₁).det| ≠ 0 :=
    abs_ne_zero.2 (basisGram_det_ne_zero b hg₁)
  have hpow : f ^ d = 1 := mul_right_cancel₀ hdet1 (by rw [one_mul]; exact hvol.symm)
  have hf1 : f = 1 := eq_one_of_pos_pow_eq_one hfpos (by omega) hpow
  rw [hg2, hf1, one_smul]

theorem lorentzian_matrix_recovery {d : ℕ} (hd3 : 3 ≤ d)
    {G₁ G₂ : Matrix (Fin d) (Fin d) ℝ}
    (hg₁ : HasLorentzianSignature (matrixBilin G₁))
    (hg₂ : HasLorentzianSignature (matrixBilin G₂))
    (hnull : ∀ k : Fin d → ℝ, k ⬝ᵥ (G₁ *ᵥ k) = 0 → k ⬝ᵥ (G₂ *ᵥ k) = 0)
    (hvol : |G₁.det| = |G₂.det|) :
    G₂ = G₁ := by
  let std : Module.Basis (Fin d) ℝ (Fin d → ℝ) := Pi.basisFun ℝ (Fin d)
  have hgram : ∀ M : Matrix (Fin d) (Fin d) ℝ, basisGram std (matrixBilin M) = M := fun M => by
    ext i j
    simp [basisGram, std, matrixBilin_apply, Pi.basisFun_apply]
  have hnull' : ∀ k : Fin d → ℝ, matrixBilin G₁ k k = 0 → matrixBilin G₂ k k = 0 := fun k hk => by
    rw [matrixBilin_apply] at hk ⊢
    exact hnull k hk
  have hvol' : |(basisGram std (matrixBilin G₁)).det| =
      |(basisGram std (matrixBilin G₂)).det| := by
    rw [hgram G₁, hgram G₂]
    exact hvol
  have heq := lorentzian_metric_recovery_basis hd3 std hg₁ hg₂ hnull' hvol'
  ext i j
  have hij := LinearMap.congr_fun (LinearMap.congr_fun heq (Pi.single i 1)) (Pi.single j 1)
  simpa only [matrixBilin_apply, single_dot_mulVec_single] using hij

theorem dim_two_volume_null_sign_ambiguity :
    let G : Matrix (Fin 2) (Fin 2) ℝ := minkowskiMat
    let g : LinearMap.BilinForm ℝ (Fin 2 → ℝ) := matrixBilin G
    ∃ (hg : HasLorentzianSignature g),
      HasLorentzianSignature (-g) ∧
      (∀ k : Fin 2 → ℝ, g k k = 0 ↔ (-g) k k = 0) ∧
      |G.det| = |(-G).det| ∧
      |LinearMap.det (raiseOp g hg.nondegenerate (-g))| = 1 ∧
      -g ≠ g := by
  intro G g
  obtain ⟨hg₀, hng₀, -, -⟩ := dim_two_null_cone_sign_ambiguity
  have hg : HasLorentzianSignature g := hg₀
  have hng : HasLorentzianSignature (-g) := hng₀
  refine ⟨hg, hng, fun k => by simp, ?_, ?_, ?_⟩
  · rw [Matrix.det_neg, Fintype.card_fin]
    norm_num
  · have hraise : raiseOp g hg.nondegenerate (-g) = (-1 : ℝ) • LinearMap.id := by
      have hneg : -g = (-1 : ℝ) • g := by ext u v; simp
      rw [hneg, raiseOp_smul, raiseOp_self]
    rw [hraise, LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_pi, Fintype.card_fin]
    norm_num
  · intro heq
    have h00 := LinearMap.congr_fun (LinearMap.congr_fun heq (Pi.single 0 1)) (Pi.single 0 1)
    simp only [g, G, LinearMap.neg_apply, matrixBilin_apply, single_dot_mulVec_single,
      minkowskiMat, Matrix.of_apply, minkowskiDiag, ↓reduceIte] at h00
    norm_num at h00

end PointwiseRecovery

section CurvedPatchIsometry

variable {d : ℕ} [NeZero d]

def volDensity (g : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) : ℝ :=
  Real.sqrt |(g x).det|

def lorentzianVolume (g : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (S : Set (Fin d → ℝ)) :
    ENNReal :=
  ∫⁻ x in S, ENNReal.ofReal (volDensity g x)

def pullbackMatrix (A : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (G : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  let M := LinearMap.toMatrix (Pi.basisFun ℝ (Fin d)) (Pi.basisFun ℝ (Fin d)) A
  Mᵀ * G * M

omit [NeZero d] in
theorem pullbackMatrix_apply (A : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (G : Matrix (Fin d) (Fin d) ℝ) (u v : Fin d → ℝ) :
    u ⬝ᵥ (pullbackMatrix A G *ᵥ v) = (A u) ⬝ᵥ (G *ᵥ (A v)) := by
  let std : Module.Basis (Fin d) ℝ (Fin d → ℝ) := Pi.basisFun ℝ (Fin d)
  let M := LinearMap.toMatrix std std A
  have hM : ∀ w : Fin d → ℝ, M *ᵥ w = A w := fun w => by
    simp [std, M]
  change u ⬝ᵥ ((Mᵀ * G * M) *ᵥ v) = (A u) ⬝ᵥ (G *ᵥ (A v))
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, hM u, hM v]

omit [NeZero d] in
theorem pullbackMatrix_det (A : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (G : Matrix (Fin d) (Fin d) ℝ) :
    (pullbackMatrix A G).det = (LinearMap.det A) ^ 2 * G.det := by
  let std : Module.Basis (Fin d) ℝ (Fin d → ℝ) := Pi.basisFun ℝ (Fin d)
  unfold pullbackMatrix
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, LinearMap.det_toMatrix std A]
  ring

omit [NeZero d] in
theorem sqrt_abs_pullbackMatrix_det (A : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (G : Matrix (Fin d) (Fin d) ℝ) :
    Real.sqrt |(pullbackMatrix A G).det| = |LinearMap.det A| * Real.sqrt |G.det| := by
  rw [pullbackMatrix_det, abs_mul, abs_pow, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (abs_nonneg _)]

omit [NeZero d] in
theorem pullbackMatrix_hasLorentzianSignature {A : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)}
    (hA : LinearMap.det A ≠ 0) {G : Matrix (Fin d) (Fin d) ℝ}
    (hG : HasLorentzianSignature (matrixBilin G)) :
    HasLorentzianSignature (matrixBilin (pullbackMatrix A G)) := by
  let std : Module.Basis (Fin d) ℝ (Fin d → ℝ) := Pi.basisFun ℝ (Fin d)
  let M := LinearMap.toMatrix std std A
  have hMdet : M.det ≠ 0 := by
    rw [LinearMap.det_toMatrix std A]
    exact hA
  have hMinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.2 hMdet)
  have hbij : Function.Bijective A := by
    have hinj : Function.Injective A := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      have hMv : M *ᵥ v = 0 := by
        simp [std, M, LinearMap.mem_ker.1 hv]
      have h1 := congrArg (M⁻¹ *ᵥ ·) hMv
      rw [Matrix.mulVec_mulVec, hMinv, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      exact h1
    exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  let e : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) := LinearEquiv.ofBijective A hbij
  obtain ⟨hsym, d', hne', hd2, ⟨ob⟩⟩ := hG
  refine ⟨fun u v => ?_, d', hne', hd2, ⟨⟨ob.basis.map e.symm, fun i j => ?_⟩⟩⟩
  · rw [matrixBilin_apply, matrixBilin_apply, pullbackMatrix_apply, pullbackMatrix_apply,
      ← matrixBilin_apply, ← matrixBilin_apply]
    exact hsym (A u) (A v)
  · simp only [Module.Basis.map_apply, matrixBilin_apply, pullbackMatrix_apply]
    have hAe : ∀ w, A (e.symm w) = w := fun w => e.apply_symm_apply w
    rw [hAe, hAe, ← matrixBilin_apply]
    exact ob.orthonormal i j

theorem curved_conformal_volume_density_isometry
    {g₁ g₂ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {U : Set (Fin d → ℝ)}
    {f : (Fin d → ℝ) → (Fin d → ℝ)} {Φ : (Fin d → ℝ) → ℝ}
    (hdet : ∀ x ∈ U, (g₁ x).det ≠ 0) (hΦ : ∀ x ∈ U, 0 < Φ x)
    (hconf : ∀ x ∈ U, ∀ u v : Fin d → ℝ,
      (fderiv ℝ f x u) ⬝ᵥ (g₂ (f x) *ᵥ (fderiv ℝ f x v)) = Φ x * (u ⬝ᵥ (g₁ x *ᵥ v)))
    (hvol : ∀ x ∈ U,
      |LinearMap.det (fderiv ℝ f x).toLinearMap| * volDensity g₂ (f x) = volDensity g₁ x) :
    ∀ x ∈ U, Φ x = 1 ∧
      ∀ u v : Fin d → ℝ,
        (fderiv ℝ f x u) ⬝ᵥ (g₂ (f x) *ᵥ (fderiv ℝ f x v)) = u ⬝ᵥ (g₁ x *ᵥ v) := by
  intro x hx
  have hmat : pullbackMatrix (fderiv ℝ f x).toLinearMap (g₂ (f x)) = Φ x • g₁ x := by
    ext i j
    have hij := hconf x hx (Pi.single i 1) (Pi.single j 1)
    have hpb := pullbackMatrix_apply (fderiv ℝ f x).toLinearMap (g₂ (f x))
      (Pi.single i 1) (Pi.single j 1)
    change (Pi.single i (1 : ℝ) : Fin d → ℝ) ⬝ᵥ
        (pullbackMatrix (fderiv ℝ f x).toLinearMap (g₂ (f x)) *ᵥ Pi.single j 1) =
        (fderiv ℝ f x (Pi.single i 1)) ⬝ᵥ (g₂ (f x) *ᵥ (fderiv ℝ f x (Pi.single j 1))) at hpb
    rw [← hpb] at hij
    simpa only [single_dot_mulVec_single, Matrix.smul_apply, smul_eq_mul] using hij
  have hsq : |LinearMap.det (fderiv ℝ f x).toLinearMap| ^ 2 * |(g₂ (f x)).det| = |(g₁ x).det| := by
    have h := congrArg (fun t => t ^ 2) (hvol x hx)
    dsimp only [volDensity] at h
    rw [mul_pow, Real.sq_sqrt (abs_nonneg _), Real.sq_sqrt (abs_nonneg _)] at h
    exact h
  have hdet_eq : |(pullbackMatrix (fderiv ℝ f x).toLinearMap (g₂ (f x))).det| = |(g₁ x).det| := by
    rw [pullbackMatrix_det, abs_mul, abs_pow]
    exact hsq
  rw [hmat, Matrix.det_smul, Fintype.card_fin, abs_mul,
    abs_of_pos (pow_pos (hΦ x hx) d)] at hdet_eq
  have hpow : (Φ x) ^ d = 1 :=
    mul_right_cancel₀ (abs_ne_zero.2 (hdet x hx)) (by rw [one_mul]; exact hdet_eq)
  have hΦ1 : Φ x = 1 := eq_one_of_pos_pow_eq_one (hΦ x hx) (NeZero.ne d) hpow
  refine ⟨hΦ1, fun u v => ?_⟩
  rw [hconf x hx u v, hΦ1, one_mul]

omit [NeZero d] in
theorem curved_null_cone_volume_density_isometry (hd3 : 3 ≤ d)
    {g₁ g₂ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {U : Set (Fin d → ℝ)}
    {f : (Fin d → ℝ) → (Fin d → ℝ)}
    (hsig₁ : ∀ x ∈ U, IsLorentzianMetricAt g₁ x)
    (hsig₂ : ∀ x ∈ U, IsLorentzianMetricAt g₂ (f x))
    (hinv : ∀ x ∈ U, LinearMap.det (fderiv ℝ f x).toLinearMap ≠ 0)
    (hnull : ∀ x ∈ U, ∀ k : Fin d → ℝ,
      k ⬝ᵥ (g₁ x *ᵥ k) = 0 →
        (fderiv ℝ f x k) ⬝ᵥ (g₂ (f x) *ᵥ (fderiv ℝ f x k)) = 0)
    (hvol : ∀ x ∈ U,
      |LinearMap.det (fderiv ℝ f x).toLinearMap| * volDensity g₂ (f x) = volDensity g₁ x) :
    ∀ x ∈ U, ∀ u v : Fin d → ℝ,
      (fderiv ℝ f x u) ⬝ᵥ (g₂ (f x) *ᵥ (fderiv ℝ f x v)) = u ⬝ᵥ (g₁ x *ᵥ v) := by
  intro x hx
  have hpb_sig : HasLorentzianSignature
      (matrixBilin (pullbackMatrix (fderiv ℝ f x).toLinearMap (g₂ (f x)))) :=
    pullbackMatrix_hasLorentzianSignature (hinv x hx) (hsig₂ x hx)
  have hpb_det : |(pullbackMatrix (fderiv ℝ f x).toLinearMap (g₂ (f x))).det| = |(g₁ x).det| := by
    have h := congrArg (fun t => t ^ 2) (hvol x hx)
    dsimp only [volDensity] at h
    rw [mul_pow, Real.sq_sqrt (abs_nonneg _), Real.sq_sqrt (abs_nonneg _)] at h
    rw [pullbackMatrix_det, abs_mul, abs_pow]
    exact h
  have hpb_eq : pullbackMatrix (fderiv ℝ f x).toLinearMap (g₂ (f x)) = g₁ x :=
    lorentzian_matrix_recovery hd3 (hsig₁ x hx) hpb_sig
      (fun k hk => by rw [pullbackMatrix_apply]; exact hnull x hx k hk) hpb_det.symm
  intro u v
  have hpb := pullbackMatrix_apply (fderiv ℝ f x).toLinearMap (g₂ (f x)) u v
  rw [hpb_eq] at hpb
  exact hpb.symm

omit [NeZero d] in
theorem continuous_matrix_det :
    Continuous (fun M : Matrix (Fin d) (Fin d) ℝ => M.det) := by
  have hdet : (fun N : Matrix (Fin d) (Fin d) ℝ => N.det) =
      fun N => ∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin d, N (σ i) i := by
    ext N
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  fun_prop

omit [NeZero d] in
theorem continuous_clm_det :
    Continuous (fun A : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) => LinearMap.det A.toLinearMap) := by
  let std : Module.Basis (Fin d) ℝ (Fin d → ℝ) := Pi.basisFun ℝ (Fin d)
  have hdet : (fun A : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) => LinearMap.det A.toLinearMap) =
      fun A => (Matrix.of fun i j : Fin d => A (Pi.single j 1) i).det := by
    ext A
    rw [← LinearMap.det_toMatrix std A.toLinearMap]
    refine congrArg Matrix.det ?_
    ext i j
    simp [std]
  rw [hdet]
  refine continuous_matrix_det.comp ?_
  exact continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply i).comp (ContinuousLinearMap.apply ℝ (Fin d → ℝ) (Pi.single j 1)).continuous

omit [NeZero d] in
theorem le_of_lintegral_eq_on_open {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    {p q : (Fin d → ℝ) → ℝ} (hp : ContinuousOn p U) (hq : ContinuousOn q U)
    (hpn : ∀ x ∈ U, 0 ≤ p x)
    (heq : ∀ S ⊆ U, MeasurableSet S →
      ∫⁻ x in S, ENNReal.ofReal (p x) = ∫⁻ x in S, ENNReal.ofReal (q x))
    {x : Fin d → ℝ} (hx : x ∈ U) : q x ≤ p x := by
  by_contra hlt
  have hlt' : p x < q x := not_le.1 hlt
  set m := (p x + q x) / 2 with hm
  set δ := (q x - p x) / 4 with hδdef
  have hδ : 0 < δ := by linarith
  have hpm : p x < m - δ := by linarith
  have hqm : m + δ < q x := by linarith
  have hp_at : ContinuousAt p x := hp.continuousAt (hU.mem_nhds hx)
  have hq_at : ContinuousAt q x := hq.continuousAt (hU.mem_nhds hx)
  have hnhds : {y | y ∈ U ∧ p y < m - δ ∧ m + δ < q y} ∈ 𝓝 x :=
    Filter.inter_mem (hU.mem_nhds hx)
      (Filter.inter_mem (hp_at.eventually (gt_mem_nhds hpm))
        (hq_at.eventually (lt_mem_nhds hqm)))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hnhds
  let B := Metric.ball x r
  have hBU : B ⊆ U := fun y hy => (hball hy).1
  have hBmeas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hBpos : 0 < volume B := Metric.measure_ball_pos volume x hr
  have hBfin : volume B < ⊤ := measure_ball_lt_top
  have hle_p : ∫⁻ y in B, ENNReal.ofReal (p y) ≤ ENNReal.ofReal (m - δ) * volume B := by
    calc ∫⁻ y in B, ENNReal.ofReal (p y)
        ≤ ∫⁻ _ in B, ENNReal.ofReal (m - δ) :=
          setLIntegral_mono' hBmeas fun y hy => ENNReal.ofReal_le_ofReal (hball hy).2.1.le
      _ = ENNReal.ofReal (m - δ) * volume B := by rw [setLIntegral_const]
  have hge_q : ENNReal.ofReal (m + δ) * volume B ≤ ∫⁻ y in B, ENNReal.ofReal (q y) := by
    calc ENNReal.ofReal (m + δ) * volume B
        = ∫⁻ _ in B, ENNReal.ofReal (m + δ) := by rw [setLIntegral_const]
      _ ≤ ∫⁻ y in B, ENNReal.ofReal (q y) :=
          setLIntegral_mono' hBmeas fun y hy => ENNReal.ofReal_le_ofReal (hball hy).2.2.le
  rw [heq B hBU hBmeas] at hle_p
  have hmul : volume B * ENNReal.ofReal (m + δ) ≤ volume B * ENNReal.ofReal (m - δ) := by
    rw [mul_comm (volume B), mul_comm (volume B)]
    exact hge_q.trans hle_p
  have hof : ENNReal.ofReal (m + δ) ≤ ENNReal.ofReal (m - δ) := by
    have hinv : (volume B)⁻¹ * (volume B * ENNReal.ofReal (m + δ)) ≤
        (volume B)⁻¹ * (volume B * ENNReal.ofReal (m - δ)) := by gcongr
    rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hBpos.ne' hBfin.ne,
      one_mul, one_mul] at hinv
  have hm_pos : 0 < m + δ := by linarith [hpn x hx]
  have hle_real : m + δ ≤ m - δ := by
    rcases le_or_gt (m - δ) 0 with hneg | hpos
    · rw [ENNReal.ofReal_of_nonpos hneg] at hof
      have h0 : ENNReal.ofReal (m + δ) = 0 := le_antisymm hof bot_le
      have : m + δ ≤ 0 := ENNReal.ofReal_eq_zero.1 h0
      linarith
    · exact (ENNReal.ofReal_le_ofReal_iff hpos.le).1 hof
  linarith

omit [NeZero d] in
theorem eq_of_lintegral_eq_on_open {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    {p q : (Fin d → ℝ) → ℝ} (hp : ContinuousOn p U) (hq : ContinuousOn q U)
    (hpn : ∀ x ∈ U, 0 ≤ p x) (hqn : ∀ x ∈ U, 0 ≤ q x)
    (heq : ∀ S ⊆ U, MeasurableSet S →
      ∫⁻ x in S, ENNReal.ofReal (p x) = ∫⁻ x in S, ENNReal.ofReal (q x))
    {x : Fin d → ℝ} (hx : x ∈ U) : p x = q x :=
  le_antisymm
    (le_of_lintegral_eq_on_open hU hq hp hqn (fun S hS hM => (heq S hS hM).symm) hx)
    (le_of_lintegral_eq_on_open hU hp hq hpn heq hx)

omit [NeZero d] in
theorem lorentzianVolume_preserved_iff_volDensity
    {g₁ g₂ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {U V : Set (Fin d → ℝ)}
    (hU : IsOpen U) {f : (Fin d → ℝ) → (Fin d → ℝ)} (hmaps : MapsTo f U V)
    (hf_inj : Set.InjOn f U) (hf_c1 : ContDiffOn ℝ 1 f U)
    (hg₁ : ContinuousOn g₁ U) (hg₂ : ContinuousOn g₂ V) :
    (∀ S ⊆ U, MeasurableSet S → lorentzianVolume g₂ (f '' S) = lorentzianVolume g₁ S) ↔
      ∀ x ∈ U,
        |LinearMap.det (fderiv ℝ f x).toLinearMap| * volDensity g₂ (f x) = volDensity g₁ x := by
  have hderiv : ∀ x ∈ U, HasFDerivAt f (fderiv ℝ f x) x := fun x hx =>
    ((hf_c1.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  have hcov : ∀ S ⊆ U, MeasurableSet S →
      lorentzianVolume g₂ (f '' S) =
        ∫⁻ x in S, ENNReal.ofReal
          (|LinearMap.det (fderiv ℝ f x).toLinearMap| * volDensity g₂ (f x)) := by
    intro S hSU hSm
    unfold lorentzianVolume
    have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hSm
      (fun x hx => (hderiv x (hSU hx)).hasFDerivWithinAt) (hf_inj.mono hSU)
      (fun y => ENNReal.ofReal (volDensity g₂ y))
    rw [h]
    refine setLIntegral_congr_fun hSm fun x _ => ?_
    rw [← ENNReal.ofReal_mul (abs_nonneg _)]
  constructor
  · intro hvol x hx
    have hcont_df : ContinuousOn (fun y => |LinearMap.det (fderiv ℝ f y).toLinearMap|) U :=
      continuous_abs.comp_continuousOn
        (continuous_clm_det.comp_continuousOn (hf_c1.continuousOn_fderiv_of_isOpen hU le_rfl))
    have hcont_v1 : ContinuousOn (volDensity g₁) U :=
      Real.continuous_sqrt.comp_continuousOn
        (continuous_abs.comp_continuousOn (continuous_matrix_det.comp_continuousOn hg₁))
    have hcont_v2 : ContinuousOn (fun y => volDensity g₂ (f y)) U :=
      Real.continuous_sqrt.comp_continuousOn
        (continuous_abs.comp_continuousOn
          (continuous_matrix_det.comp_continuousOn (hg₂.comp hf_c1.continuousOn hmaps)))
    refine eq_of_lintegral_eq_on_open hU (hcont_df.mul hcont_v2) hcont_v1
      (fun y _ => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
      (fun y _ => Real.sqrt_nonneg _) (fun S hSU hSm => ?_) hx
    change ∫⁻ y in S, ENNReal.ofReal
        (|LinearMap.det (fderiv ℝ f y).toLinearMap| * volDensity g₂ (f y)) = _
    rw [← hcov S hSU hSm]
    exact hvol S hSU hSm
  · intro hden S hSU hSm
    rw [hcov S hSU hSm]
    unfold lorentzianVolume
    exact setLIntegral_congr_fun hSm fun x hx => by rw [hden x (hSU hx)]

theorem curved_conformal_lorentzian_measure_isometry
    {g₁ g₂ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {U V : Set (Fin d → ℝ)}
    (hU : IsOpen U) {f : (Fin d → ℝ) → (Fin d → ℝ)} {Φ : (Fin d → ℝ) → ℝ}
    (hmaps : MapsTo f U V) (hf_inj : Set.InjOn f U) (hf_c1 : ContDiffOn ℝ 1 f U)
    (hg₁ : ContinuousOn g₁ U) (hg₂ : ContinuousOn g₂ V)
    (hdet : ∀ x ∈ U, (g₁ x).det ≠ 0) (hΦ : ∀ x ∈ U, 0 < Φ x)
    (hconf : ∀ x ∈ U, ∀ u v : Fin d → ℝ,
      (fderiv ℝ f x u) ⬝ᵥ (g₂ (f x) *ᵥ (fderiv ℝ f x v)) = Φ x * (u ⬝ᵥ (g₁ x *ᵥ v)))
    (hvol : ∀ S ⊆ U, MeasurableSet S → lorentzianVolume g₂ (f '' S) = lorentzianVolume g₁ S) :
    ∀ x ∈ U, Φ x = 1 ∧
      ∀ u v : Fin d → ℝ,
        (fderiv ℝ f x u) ⬝ᵥ (g₂ (f x) *ᵥ (fderiv ℝ f x v)) = u ⬝ᵥ (g₁ x *ᵥ v) :=
  curved_conformal_volume_density_isometry hdet hΦ hconf
    ((lorentzianVolume_preserved_iff_volDensity hU hmaps hf_inj hf_c1 hg₁ hg₂).1 hvol)

omit [NeZero d] in
theorem curved_null_cone_lorentzian_measure_isometry (hd3 : 3 ≤ d)
    {g₁ g₂ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {U V : Set (Fin d → ℝ)}
    (hU : IsOpen U) {f : (Fin d → ℝ) → (Fin d → ℝ)}
    (hmaps : MapsTo f U V) (hf_inj : Set.InjOn f U) (hf_c1 : ContDiffOn ℝ 1 f U)
    (hg₁ : ContinuousOn g₁ U) (hg₂ : ContinuousOn g₂ V)
    (hsig₁ : ∀ x ∈ U, IsLorentzianMetricAt g₁ x)
    (hsig₂ : ∀ x ∈ U, IsLorentzianMetricAt g₂ (f x))
    (hinv : ∀ x ∈ U, LinearMap.det (fderiv ℝ f x).toLinearMap ≠ 0)
    (hnull : ∀ x ∈ U, ∀ k : Fin d → ℝ,
      k ⬝ᵥ (g₁ x *ᵥ k) = 0 →
        (fderiv ℝ f x k) ⬝ᵥ (g₂ (f x) *ᵥ (fderiv ℝ f x k)) = 0)
    (hvol : ∀ S ⊆ U, MeasurableSet S → lorentzianVolume g₂ (f '' S) = lorentzianVolume g₁ S) :
    ∀ x ∈ U, ∀ u v : Fin d → ℝ,
      (fderiv ℝ f x u) ⬝ᵥ (g₂ (f x) *ᵥ (fderiv ℝ f x v)) = u ⬝ᵥ (g₁ x *ᵥ v) :=
  curved_null_cone_volume_density_isometry hd3 hsig₁ hsig₂ hinv hnull
    ((lorentzianVolume_preserved_iff_volDensity hU hmaps hf_inj hf_c1 hg₁ hg₂).1 hvol)

end CurvedPatchIsometry

section NonsmoothConformallyFlat

variable {d : ℕ} [NeZero d]

theorem conformally_flat_order_and_volume_isometry_no_smoothness (hd3 : 3 ≤ d)
    {Ω₁ Ω₂ : (Fin d → ℝ) → ℝ} (hΩ₁_cont : Continuous Ω₁) (hΩ₂_cont : Continuous Ω₂)
    (hΩ₁ : ∀ x, 0 < Ω₁ x) (hΩ₂ : ∀ y, 0 < Ω₂ y)
    {f : (Fin d → ℝ) → (Fin d → ℝ)} (hb : Function.Bijective f)
    (hchr : ∀ x y,
      CurvedChronological (fun z u v => Ω₁ z * minkowskiInner u v) x y ↔
      CurvedChronological (fun z u v => Ω₂ z * minkowskiInner u v) (f x) (f y))
    (hvol : ∀ S : Set (Fin d → ℝ), MeasurableSet S →
      lorentzianVolume (fun y => Ω₂ y • minkowskiMat) (f '' S) =
        lorentzianVolume (fun x => Ω₁ x • minkowskiMat) S) :
    ContDiff ℝ ∞ f ∧ IsHomeomorph f ∧
      (∀ x, 0 < fderiv ℝ f x (Pi.single 0 1) 0) ∧
      (∀ x u v, Ω₂ (f x) * minkowskiInner (fderiv ℝ f x u) (fderiv ℝ f x v) =
        Ω₁ x * minkowskiInner u v) ∧
      (∀ x, |LinearMap.det (fderiv ℝ f x).toLinearMap| *
        volDensity (fun y => Ω₂ y • minkowskiMat) (f x) =
        volDensity (fun x => Ω₁ x • minkowskiMat) x) := by
  obtain ⟨hsmooth, hhomeo, hfut, Φ, hΦpos, hconf, -⟩ :=
    conformally_flat_malament_no_smoothness hd3 hΩ₁ hΩ₂ hb hchr
  let g₁ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ := fun x => Ω₁ x • minkowskiMat
  let g₂ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ := fun y => Ω₂ y • minkowskiMat
  have hg₁_cont : ContinuousOn g₁ univ :=
    (hΩ₁_cont.smul continuous_const).continuousOn
  have hg₂_cont : ContinuousOn g₂ univ :=
    (hΩ₂_cont.smul continuous_const).continuousOn
  have hf_c1 : ContDiffOn ℝ 1 f univ := (hsmooth.of_le (by simp)).contDiffOn
  have hden := (lorentzianVolume_preserved_iff_volDensity isOpen_univ (mapsTo_univ f univ)
    hb.1.injOn hf_c1 hg₁_cont hg₂_cont).1 (fun S _ hSm => hvol S hSm)
  have hdet1 : ∀ x ∈ (univ : Set (Fin d → ℝ)), (g₁ x).det ≠ 0 := by
    intro x _
    simp only [g₁, Matrix.det_smul, Fintype.card_fin, minkowskiMat_det, mul_neg, mul_one,
      neg_ne_zero]
    exact (pow_pos (hΩ₁ x) d).ne'
  have hconf_mat : ∀ x ∈ (univ : Set (Fin d → ℝ)), ∀ u v : Fin d → ℝ,
      (fderiv ℝ f x u) ⬝ᵥ (g₂ (f x) *ᵥ (fderiv ℝ f x v)) = Φ x * (u ⬝ᵥ (g₁ x *ᵥ v)) := by
    intro x _ u v
    have h1 := hconf x u v
    have hsm : ∀ (c : ℝ) (a b : Fin d → ℝ),
        a ⬝ᵥ ((c • minkowskiMat) *ᵥ b) = c * minkowskiInner a b := fun c a b => by
      rw [minkowskiInner_eq_matrixBilin, matrixBilin_apply, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul]
    rw [hsm (Ω₂ (f x)), hsm (Ω₁ x)]
    exact h1
  have hiso := curved_conformal_volume_density_isometry hdet1 (fun x _ => hΦpos x)
    hconf_mat hden
  refine ⟨hsmooth, hhomeo, hfut, fun x u v => ?_, fun x => hden x (mem_univ x)⟩
  rw [hconf x u v, (hiso x (mem_univ x)).1, one_mul]

end NonsmoothConformallyFlat

section Curved4DWitness

theorem isOrthochronousLorentz_abs_det {d : ℕ} [NeZero d]
    {L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)} (hL : IsOrthochronousLorentz L) :
    |LinearMap.det L| = 1 := by
  have hpb : pullbackMatrix L minkowskiMat = minkowskiMat := by
    ext i j
    have h1 := hL.1 (Pi.single i 1) (Pi.single j 1)
    rw [minkowskiInner_eq_matrixBilin, minkowskiInner_eq_matrixBilin, matrixBilin_apply,
      matrixBilin_apply, ← pullbackMatrix_apply] at h1
    simpa only [single_dot_mulVec_single] using h1
  have hdet := congrArg Matrix.det hpb
  rw [pullbackMatrix_det, minkowskiMat_det] at hdet
  have hsq : (LinearMap.det L) ^ 2 = 1 := by linarith
  rw [← sq_abs] at hsq
  exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).1 hsq

theorem curved_4d_order_volume_isometry_witness :
    let Ω₁ : (Fin 4 → ℝ) → ℝ := fun x => Real.exp (2 * x 0)
    let Λ := (boost01_isOrthochronousLorentz 1).toLinearEquiv
    let f : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun x => (2 : ℝ) • Λ x + ![1, 2, 3, 4]
    let fInv : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun y => Λ.symm ((2 : ℝ)⁻¹ • (y - ![1, 2, 3, 4]))
    let Ω₂ : (Fin 4 → ℝ) → ℝ := fun y => (1 / 4 : ℝ) * Ω₁ (fInv y)
    (∀ x, 0 < Ω₁ x) ∧ (∀ y, 0 < Ω₂ y) ∧
    ContDiff ℝ ∞ Ω₁ ∧ ContDiff ℝ ∞ Ω₂ ∧
    Ω₁ 0 ≠ Ω₁ (Pi.single 0 1) ∧ Ω₂ (f 0) ≠ Ω₂ (f (Pi.single 0 1)) ∧
    (∀ x, scalarCurvature (fun z => Ω₁ z • minkowskiMat) x ≠ 0) ∧
    Function.Bijective f ∧
    (∀ x y, CurvedChronological (fun z u v => Ω₁ z * minkowskiInner u v) x y ↔
      CurvedChronological (fun z u v => Ω₂ z * minkowskiInner u v) (f x) (f y)) ∧
    (∀ S : Set (Fin 4 → ℝ), MeasurableSet S →
      lorentzianVolume (fun y => Ω₂ y • minkowskiMat) (f '' S) =
        lorentzianVolume (fun x => Ω₁ x • minkowskiMat) S) ∧
    (∀ x u v, Ω₂ (f x) * minkowskiInner (fderiv ℝ f x u) (fderiv ℝ f x v) =
      Ω₁ x * minkowskiInner u v) := by
  intro Ω₁ Λ f fInv Ω₂
  have hL := boost01_isOrthochronousLorentz 1
  have hΩ₁ : ∀ x, 0 < Ω₁ x := fun x => Real.exp_pos _
  have hΩ₂ : ∀ y, 0 < Ω₂ y := fun y => mul_pos (by norm_num) (Real.exp_pos _)
  have hleft : ∀ x, fInv (f x) = x := fun x => by
    simp only [fInv, f, add_sub_cancel_right, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0),
      LinearEquiv.symm_apply_apply]
  have hright : ∀ y, f (fInv y) = y := fun y => by
    simp only [fInv, f, LinearEquiv.apply_symm_apply, smul_inv_smul₀ (by norm_num : (2 : ℝ) ≠ 0),
      sub_add_cancel]
  have hbij : Function.Bijective f :=
    Function.bijective_iff_has_inverse.2 ⟨fInv, hleft, hright⟩
  have hΩ₁_smooth : ContDiff ℝ ∞ Ω₁ :=
    Real.contDiff_exp.comp
      (contDiff_const.mul
        (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff)
  have hfInv_smooth : ContDiff ℝ ∞ fInv := by
    let B : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
      ((2 : ℝ)⁻¹ • Λ.symm.toLinearMap).toContinuousLinearMap
    have hEq : fInv = fun y => B (y - ![1, 2, 3, 4]) := by
      funext y
      change Λ.symm ((2 : ℝ)⁻¹ • (y - ![1, 2, 3, 4])) = (2 : ℝ)⁻¹ • Λ.symm (y - ![1, 2, 3, 4])
      exact map_smul Λ.symm (2 : ℝ)⁻¹ (y - ![1, 2, 3, 4])
    rw [hEq]
    exact B.contDiff.comp (contDiff_id.sub contDiff_const)
  have hΩ₂_smooth : ContDiff ℝ ∞ Ω₂ := contDiff_const.mul (hΩ₁_smooth.comp hfInv_smooth)
  have hΩ₁_nc : Ω₁ 0 ≠ Ω₁ (Pi.single 0 1) := by
    intro h
    have heq := Real.exp_injective h
    simp at heq
  have hΩ₂_nc : Ω₂ (f 0) ≠ Ω₂ (f (Pi.single 0 1)) := by
    intro h
    simp only [Ω₂, hleft] at h
    exact hΩ₁_nc (mul_left_cancel₀ (by norm_num : (1 / 4 : ℝ) ≠ 0) h)
  have hcurv : ∀ x, scalarCurvature (fun z => Ω₁ z • minkowskiMat) x ≠ 0 := by
    intro x
    have h := (expFLRW_curved_null_to_tensor_witness (d := 4) (by omega)
      (α := 1) (c := 1) one_ne_zero one_ne_zero).2.1 x
    have hmet : expFLRW (d := 4) 1 = fun z => Ω₁ z • minkowskiMat := by
      ext z a b
      simp [expFLRW, Ω₁]
    rwa [hmet] at h
  have hchr : ∀ x y, CurvedChronological (fun z u v => Ω₁ z * minkowskiInner u v) x y ↔
      CurvedChronological (fun z u v => Ω₂ z * minkowskiInner u v) (f x) (f y) := by
    intro x y
    rw [curvedChronological_conformallyFlat_iff hΩ₁, curvedChronological_conformallyFlat_iff hΩ₂]
    have hc := isCausalIso_of_lorentz_dilation (f := f) (lam := 2) (by norm_num) hL
      (a := ![1, 2, 3, 4]) (fun z => rfl)
    exact (isCausalIso_iff_chronological (by omega) (Equiv.ofBijective f hc.1)).1 hc.2 x y
  let A : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) := ((2 : ℝ) • Λ.toLinearMap).toContinuousLinearMap
  have hf_eq : f = fun x => A x + ![1, 2, 3, 4] := rfl
  have hfderiv : ∀ x, fderiv ℝ f x = A := fun x => by
    rw [hf_eq]
    exact (A.hasFDerivAt.add_const _).fderiv
  have hf_c1 : ContDiffOn ℝ 1 f univ := by
    rw [hf_eq]
    exact (A.contDiff.add contDiff_const).contDiffOn
  have hdetA : |LinearMap.det A.toLinearMap| = 16 := by
    have hA : A.toLinearMap = (2 : ℝ) • Λ.toLinearMap := rfl
    have hΛL : Λ.toLinearMap = boost01 1 := rfl
    rw [hA, LinearMap.det_smul, abs_mul, hΛL, isOrthochronousLorentz_abs_det hL, mul_one,
      Module.finrank_pi, Fintype.card_fin]
    norm_num
  have hden : ∀ x ∈ (univ : Set (Fin 4 → ℝ)),
      |LinearMap.det (fderiv ℝ f x).toLinearMap| *
        volDensity (fun y => Ω₂ y • minkowskiMat) (f x) =
      volDensity (fun x => Ω₁ x • minkowskiMat) x := by
    intro x _
    rw [hfderiv x, hdetA]
    unfold volDensity
    simp only [Ω₂, hleft, Matrix.det_smul, Fintype.card_fin, minkowskiMat_det, mul_neg, mul_one,
      abs_neg]
    have h1 : 0 < Ω₁ x := hΩ₁ x
    rw [abs_of_pos (pow_pos (mul_pos (by norm_num) h1) 4), abs_of_pos (pow_pos h1 4)]
    have hpow : ((1 / 4 : ℝ) * Ω₁ x) ^ 4 = ((1 / 16 : ℝ) * (Ω₁ x) ^ 2) ^ 2 := by ring
    have hpow1 : (Ω₁ x) ^ 4 = ((Ω₁ x) ^ 2) ^ 2 := by ring
    rw [hpow, hpow1, Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
    ring
  have hvol : ∀ S : Set (Fin 4 → ℝ), MeasurableSet S →
      lorentzianVolume (fun y => Ω₂ y • minkowskiMat) (f '' S) =
        lorentzianVolume (fun x => Ω₁ x • minkowskiMat) S := by
    have hg₁c : ContinuousOn (fun x => Ω₁ x • minkowskiMat (d := 4)) univ :=
      (hΩ₁_smooth.continuous.smul continuous_const).continuousOn
    have hg₂c : ContinuousOn (fun y => Ω₂ y • minkowskiMat (d := 4)) univ :=
      (hΩ₂_smooth.continuous.smul continuous_const).continuousOn
    have hiff := lorentzianVolume_preserved_iff_volDensity isOpen_univ (mapsTo_univ f univ)
      hbij.1.injOn hf_c1 hg₁c hg₂c
    exact fun S hSm => hiff.2 hden S (subset_univ S) hSm
  have hiso := (conformally_flat_order_and_volume_isometry_no_smoothness (d := 4) (by omega)
    hΩ₁_smooth.continuous hΩ₂_smooth.continuous hΩ₁ hΩ₂ hbij hchr hvol).2.2.2.1
  exact ⟨hΩ₁, hΩ₂, hΩ₁_smooth, hΩ₂_smooth, hΩ₁_nc, hΩ₂_nc, hcurv, hbij, hchr, hvol, hiso⟩

end Curved4DWitness

end PhysProof.Pregeometry.CurvedVolumeMetricRecovery

namespace PhysProof.Pregeometry.CurvedVolumeMetricRecovery
assert_no_sorry lorentzian_metric_recovery_intrinsic
assert_no_sorry lorentzian_metric_recovery_basis
assert_no_sorry lorentzian_matrix_recovery
assert_no_sorry dim_two_volume_null_sign_ambiguity
assert_no_sorry curved_conformal_volume_density_isometry
assert_no_sorry curved_null_cone_volume_density_isometry
assert_no_sorry lorentzianVolume_preserved_iff_volDensity
assert_no_sorry curved_conformal_lorentzian_measure_isometry
assert_no_sorry curved_null_cone_lorentzian_measure_isometry
assert_no_sorry conformally_flat_order_and_volume_isometry_no_smoothness
assert_no_sorry curved_4d_order_volume_isometry_witness
assert_pure_kernel lorentzian_metric_recovery_intrinsic
assert_pure_kernel lorentzian_metric_recovery_basis
assert_pure_kernel lorentzian_matrix_recovery
assert_pure_kernel dim_two_volume_null_sign_ambiguity
assert_pure_kernel curved_conformal_volume_density_isometry
assert_pure_kernel curved_null_cone_volume_density_isometry
assert_pure_kernel lorentzianVolume_preserved_iff_volDensity
assert_pure_kernel curved_conformal_lorentzian_measure_isometry
assert_pure_kernel curved_null_cone_lorentzian_measure_isometry
assert_pure_kernel conformally_flat_order_and_volume_isometry_no_smoothness
assert_pure_kernel curved_4d_order_volume_isometry_witness
end PhysProof.Pregeometry.CurvedVolumeMetricRecovery
