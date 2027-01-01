import PhysProof.Linter
import PhysProof.Physics.Gravity.PointSplitStressEnergyConservation
import PhysProof.Physics.Gravity.ChainObservationalEquivalence
import PhysProof.Physics.QFT.FreeField.NormalOrderedStressTensor

/-! Point-Split Clausius-Einstein Bridge — Smooth symmetric on-shell biscalar differences join the local Clausius step & match flat coherent T; reference-state energy, Hadamard smoothness & semiclassical backreaction stay open. -/

noncomputable section

open Set Filter Topology Matrix
open PhysProof
open PhysProof.CoordinateCurvature
open PhysProof.CurvedNullToTensor
open PhysProof.CurvedFieldConservation
open PhysProof.EinsteinFromClausius
open PhysProof.PointSplitStressEnergyConservation
open PhysProof.ChainObservationalEquivalence
open PhysProof.Physics.QFT.FreeField
open PhysProof.Physics.QFT.FreeField.ClassicalWaveModularEnergy
open PhysProof.Physics.QFT.FreeField.NormalOrderedStressTensor
open scoped ContDiff

namespace PhysProof.PointSplitClausiusEinsteinBridge

private theorem minkowskiMat4_eq_eta : minkowskiMat (d := 4) = eta := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [minkowskiMat, minkowskiDiag, eta, Matrix.diagonal]

private theorem expFLRW_zero_eq_minkowski :
    expFLRW (d := 4) 0 = fun _ => minkowskiMat (d := 4) := by
  funext x
  simp [expFLRW]

private theorem expFLRW_isLorentzianAt (c : ℝ) (x : Coordinates) :
    IsLorentzianAt (expFLRW (d := 4) c) x := by
  let P : Matrix (Fin 4) (Fin 4) ℝ := Real.exp (-(c * x 0)) • (1 : Matrix (Fin 4) (Fin 4) ℝ)
  refine ⟨P, ?_, ?_⟩
  · have hmul : P * (Real.exp (c * x 0) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) = 1 := by
      simp only [P, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, ← Real.exp_add,
        add_neg_cancel, Real.exp_zero, one_smul]
    have hdet := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact left_ne_zero_of_mul_eq_one hdet
  · simp only [P, expFLRW, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
    have hexp : Real.exp (-(c * x 0)) * (Real.exp (2 * c * x 0) * Real.exp (-(c * x 0))) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add]
      have h0 : -(c * x 0) + (2 * c * x 0 + -(c * x 0)) = 0 := by ring
      rw [h0, Real.exp_zero]
    rw [hexp, one_smul, minkowskiMat4_eq_eta]

private theorem not_mem_nonlinearGR_of_divergence_ne_zero
    {U : Set Coordinates} {g : MetricField} {T : StressField} {G : ℝ}
    {x : Coordinates} (hx : x ∈ U) {e : Fin 4}
    (hdiv : divergence g T e x ≠ 0) :
    (g, T) ∉ NonlinearGRSolutions U G := by
  rintro ⟨hG, hadm, Λ, hE⟩
  have hc : (8 * Real.pi * G : ℝ) ≠ 0 := by
    have := Real.pi_pos
    positivity
  exact hdiv (conservation_of_einstein_equation hadm.1 hc hE x hx e)

private theorem clausius_flat_smul_metric
    {f : Coordinates → ℝ} (hf : ContDiffOn ℝ ∞ f univ)
    {ħ G : ℝ} (hħ : 0 < ħ) (hG : 0 < G) :
    ClausiusOnEveryLocalHorizon (expFLRW (d := 4) 0)
      (fun x => f x • expFLRW (d := 4) 0 x) univ ħ (1 / (4 * G * ħ)) := by
  have hg : IsMetricOn (expFLRW (d := 4) 0) univ := expFLRW_isMetricOn 0
  have hT : Smooth univ (fun x => f x • expFLRW (d := 4) 0 x) :=
    fun a b => hf.mul (hg.smooth a b)
  have hη : 0 < 1 / (4 * G * ħ) := by positivity
  rw [clausius_on_every_localHorizon_iff_null_equation hg hT hħ hη]
  intro x _ k hk
  have hric : ricciMatrix (expFLRW (d := 4) 0) x = 0 := by
    ext a b
    rw [ricciMatrix_expFLRW]
    simp
  have hqR : quad (ricciMatrix (expFLRW (d := 4) 0) x) k k = 0 := by
    simp [quad, hric]
  have hqT : quad (f x • expFLRW (d := 4) 0 x) k k = 0 := by
    simp only [quad, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    change f x * quad (expFLRW (d := 4) 0 x) k k = 0
    rw [hk, mul_zero]
  rw [hqR, hqT, mul_zero]

private theorem positiveFreqEval_I_restriction_aux (m : ℝ) (hm : 0 < m)
    (x : MinkowskiSpace) (f : SchwartzSpace4) :
    positiveFreqEval m hm x (Complex.I • massShellRestriction m hm f) =
      (canonicalWaveScale : ℂ) * Complex.I *
        starRingEnd ℂ (classicalWaveFourier m hm f x) := by
  let toLp1 : OneParticleSpace m hm → MeasureTheory.Lp ℂ 2 (massShellMeasure m hm) := fun w => w
  unfold positiveFreqEval classicalWaveFourier
  rw [← integral_conj, mul_assoc]
  congr 1
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [MeasureTheory.Lp.coeFn_smul Complex.I
      (toLp1 (massShellRestriction m hm f)),
    (massShellRestrictionFn_memLp m hm f).coeFn_toLp] with p hsmul hf
  have hval : (toLp1 (Complex.I • massShellRestriction m hm f)) p =
      Complex.I * massShellRestrictionFn m hm f p := by
    change (Complex.I • toLp1 (massShellRestriction m hm f)) p = _
    rw [hsmul, Pi.smul_apply, smul_eq_mul]
    exact congrArg (Complex.I * ·) hf
  change modePlaneWave m hm x p *
      (toLp1 (Complex.I • massShellRestriction m hm f)) p =
    Complex.I * starRingEnd ℂ (Complex.exp ((2 * Real.pi *
      inner ℝ (WithLp.toLp 2 x) (massShellEmbed m hm p) : ℝ) * Complex.I) *
      starRingEnd ℂ (massShellRestrictionFn m hm f p))
  rw [hval, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, ← Complex.exp_conj]
  unfold modePlaneWave
  have hexp : starRingEnd ℂ (((2 * Real.pi *
      inner ℝ (WithLp.toLp 2 x) (massShellEmbed m hm p) : ℝ) : ℂ) * Complex.I) =
      ((-(2 * Real.pi *
      inner ℝ (WithLp.toLp 2 x) (massShellEmbed m hm p)) : ℝ) : ℂ) * Complex.I := by
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  rw [hexp]
  ring

private theorem coherentTransitionField_diag_aux (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (x : MinkowskiSpace) :
    coherentTransitionField m hm f f x = (classicalWave m hm f x : ℂ) := by
  unfold coherentTransitionField classicalWave
  rw [positiveFreqEval_I_restriction_aux]
  set z : ℂ := classicalWaveFourier m hm f x
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, RingHomCompTriple.comp_apply,
    RingHom.id_apply]
  have hsub : z - starRingEnd ℂ z = 2 * (z.im : ℂ) * Complex.I := by
    rw [Complex.sub_conj]
    push_cast
    ring
  push_cast
  linear_combination -Complex.I * (canonicalWaveScale : ℂ) * hsub -
    2 * (canonicalWaveScale : ℂ) * (z.im : ℂ) * Complex.I_sq

private theorem wedgeWeylState_inner_self_aux (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    @inner ℂ (ScalarFockSpace m hm) _
      (WedgeRelativeEntropy.wedgeWeylState m hm f)
      (WedgeRelativeEntropy.wedgeWeylState m hm f) = 1 := by
  let u : OneParticleSpace m hm := massShellRestriction m hm f
  have hw : WedgeRelativeEntropy.wedgeWeylState m hm f =
      Complex.exp ((-(‖u‖ ^ 2 / 2) : ℝ)) • CoherentStatesWeyl.expVec (Complex.I • u) :=
    WedgeRelativeEntropy.wedgeWeylState_eq_expVec m hm f
  change @inner ℂ (BoseFockSpace (OneParticleSpace m hm)) _
    (WedgeRelativeEntropy.wedgeWeylState m hm f)
    (WedgeRelativeEntropy.wedgeWeylState m hm f) = 1
  rw [hw, inner_smul_left, inner_smul_right, CoherentStatesWeyl.inner_expVec,
    inner_smul_left, inner_smul_right, Complex.conj_I, inner_self_eq_norm_sq_to_K,
    ← Complex.exp_conj, Complex.conj_ofReal, ← mul_assoc, ← Complex.exp_add,
    ← Complex.exp_add, ← Complex.exp_zero]
  congr 1
  push_cast
  linear_combination -((‖u‖ : ℂ) ^ 2) * Complex.I_sq

private theorem normalOrderedFieldProd_wedgeWeylVec_diag (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4) (x y : MinkowskiSpace) :
    normalOrderedFieldProd m hm x y (wedgeWeylVec m hm f) (wedgeWeylVec m hm f) =
      ((classicalWave m hm f x * classicalWave m hm f y : ℝ) : ℂ) := by
  have hpair :
      normalOrderedFieldProd m hm x y (wedgeWeylVec m hm f) (wedgeWeylVec m hm f) =
        coherentTransitionField m hm f f x * coherentTransitionField m hm f f y *
          @inner ℂ (ScalarFockSpace m hm) _
            (WedgeRelativeEntropy.wedgeWeylState m hm f)
            (WedgeRelativeEntropy.wedgeWeylState m hm f) := by
    unfold normalOrderedFieldProd normalOrderedBilinear coherentTransitionField
    simp only [LinearMap.coe_mk, AddHom.coe_mk, fieldAnnihilateOp_wedgeWeylVec, map_smul,
      SetLike.val_smul, inner_smul_left, inner_smul_right]
    dsimp only [wedgeWeylVec]
    ring
  rw [hpair, wedgeWeylState_inner_self_aux, mul_one,
    coherentTransitionField_diag_aux, coherentTransitionField_diag_aux, Complex.ofReal_mul]

private theorem pd_coord (k e : Fin 4) (x : Coordinates) :
    pd e (fun y : Coordinates => y k) x = if e = k then 1 else 0 := by
  have h : HasFDerivAt (fun y : Coordinates => y k)
      (ContinuousLinearMap.proj k : Coordinates →L[ℝ] ℝ) x :=
    (ContinuousLinearMap.proj k : Coordinates →L[ℝ] ℝ).hasFDerivAt
  rw [pd, h.fderiv, ContinuousLinearMap.proj_apply, Pi.single_apply]
  simp [eq_comm]

private theorem pd_coord_sq (k e : Fin 4) (x : Coordinates) :
    pd e (fun y : Coordinates => y k ^ 2) x = if e = k then 2 * x k else 0 := by
  have hfun : (fun y : Coordinates => y k ^ 2) = fun y => y k * y k := funext fun y => sq (y k)
  have hd : DifferentiableAt ℝ (fun y : Coordinates => y k) x :=
    (ContinuousLinearMap.proj k : Coordinates →L[ℝ] ℝ).differentiableAt
  rw [hfun, pd_mul hd hd e, pd_coord]
  split_ifs <;> ring

private theorem pd_linear_fn (c0 c1 c2 c3 : ℝ) (e : Fin 4) (x : Coordinates) :
    pd e (fun y : Coordinates => c0 * y 0 + c1 * y 1 + c2 * y 2 + c3 * y 3) x =
      match e with
      | 0 => c0
      | 1 => c1
      | 2 => c2
      | 3 => c3 := by
  have hd : ∀ k : Fin 4, DifferentiableAt ℝ (fun y : Coordinates => y k) x := fun k =>
    (ContinuousLinearMap.proj k : Coordinates →L[ℝ] ℝ).differentiableAt
  have hd0 : DifferentiableAt ℝ (fun y : Coordinates => c0 * y 0) x := (hd 0).const_mul c0
  have hd1 : DifferentiableAt ℝ (fun y : Coordinates => c1 * y 1) x := (hd 1).const_mul c1
  have hd2 : DifferentiableAt ℝ (fun y : Coordinates => c2 * y 2) x := (hd 2).const_mul c2
  have hd3 : DifferentiableAt ℝ (fun y : Coordinates => c3 * y 3) x := (hd 3).const_mul c3
  have hd01 : DifferentiableAt ℝ (fun y : Coordinates => c0 * y 0 + c1 * y 1) x := hd0.add hd1
  have hd012 : DifferentiableAt ℝ (fun y : Coordinates => c0 * y 0 + c1 * y 1 + c2 * y 2) x :=
    hd01.add hd2
  rw [pd_add hd012 hd3 e, pd_add hd01 hd2 e, pd_add hd0 hd1 e,
    pd_const_mul c0 (hd 0) e, pd_const_mul c1 (hd 1) e,
    pd_const_mul c2 (hd 2) e, pd_const_mul c3 (hd 3) e,
    pd_coord 0 e x, pd_coord 1 e x, pd_coord 2 e x, pd_coord 3 e x]
  fin_cases e <;> simp

private theorem covariantDalembertian_flat_of_linear (c0 c1 c2 c3 cconst : ℝ) (x : Coordinates) :
    covariantDalembertian (expFLRW (d := 4) 0)
      (fun y : Coordinates => c0 * y 0 + c1 * y 1 + c2 * y 2 + c3 * y 3 + cconst) x = 0 := by
  have hpd1 : ∀ b : Fin 4,
      pd b (fun y : Coordinates => c0 * y 0 + c1 * y 1 + c2 * y 2 + c3 * y 3 + cconst) =
        fun _ => match b with | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 := by
    intro b
    ext z
    have hd : ∀ k : Fin 4, DifferentiableAt ℝ (fun y : Coordinates => y k) z := fun k =>
      (ContinuousLinearMap.proj k : Coordinates →L[ℝ] ℝ).differentiableAt
    have hlin : DifferentiableAt ℝ
        (fun y : Coordinates => c0 * y 0 + c1 * y 1 + c2 * y 2 + c3 * y 3) z :=
      (((hd 0).const_mul c0).add ((hd 1).const_mul c1)).add ((hd 2).const_mul c2) |>.add
        ((hd 3).const_mul c3)
    rw [pd_add hlin (differentiableAt_const cconst) b, pd_const, add_zero, pd_linear_fn]
  unfold covariantDalembertian
  have hterm : ∀ a b : Fin 4,
      pd a (pd b (fun y : Coordinates => c0 * y 0 + c1 * y 1 + c2 * y 2 + c3 * y 3 + cconst)) x -
        ∑ c : Fin 4, christoffel (expFLRW (d := 4) 0) c a b x *
          pd c (fun y : Coordinates => c0 * y 0 + c1 * y 1 + c2 * y 2 + c3 * y 3 + cconst) x =
        0 := by
    intro a b
    rw [hpd1 b, pd_const]
    have hchr : ∀ c : Fin 4, christoffel (expFLRW (d := 4) 0) c a b x = 0 := fun c => by
      rw [christoffel_expFLRW]
      simp [expFLRWChristoffel]
    simp [hchr]
  simp [hterm]

private theorem partialY_w_asym (d : Fin 4) (x y : Coordinates) :
    partialY d
      (fun u v : Coordinates =>
        -u 0 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) +
          2 * v 0 * (u 1 * v 1 + u 2 * v 2 + u 3 * v 3))
      x y =
      match d with
      | 0 => (-2 * y 0) * x 0 + (2 * y 1) * x 1 + (2 * y 2) * x 2 + (2 * y 3) * x 3
      | 1 => (-2 * y 1) * x 0 + (2 * y 0) * x 1 + 0 * x 2 + 0 * x 3
      | 2 => (-2 * y 2) * x 0 + 0 * x 1 + (2 * y 0) * x 2 + 0 * x 3
      | 3 => (-2 * y 3) * x 0 + 0 * x 1 + 0 * x 2 + (2 * y 0) * x 3 := by
  unfold partialY
  have hd : ∀ k : Fin 4, DifferentiableAt ℝ (fun z : Coordinates => z k) y := fun k =>
    (ContinuousLinearMap.proj k : Coordinates →L[ℝ] ℝ).differentiableAt
  have hdsq : ∀ k : Fin 4, DifferentiableAt ℝ (fun z : Coordinates => z k ^ 2) y := fun k =>
    (hd k).pow 2
  have hdsq01 : DifferentiableAt ℝ (fun z : Coordinates => z 0 ^ 2 + z 1 ^ 2) y :=
    (hdsq 0).add (hdsq 1)
  have hdsq012 : DifferentiableAt ℝ (fun z : Coordinates => z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) y :=
    hdsq01.add (hdsq 2)
  have hsum_sq : DifferentiableAt ℝ
      (fun z : Coordinates => z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2) y :=
    hdsq012.add (hdsq 3)
  have hl1 : DifferentiableAt ℝ (fun z : Coordinates => x 1 * z 1) y := (hd 1).const_mul (x 1)
  have hl2 : DifferentiableAt ℝ (fun z : Coordinates => x 2 * z 2) y := (hd 2).const_mul (x 2)
  have hl3 : DifferentiableAt ℝ (fun z : Coordinates => x 3 * z 3) y := (hd 3).const_mul (x 3)
  have hl12 : DifferentiableAt ℝ (fun z : Coordinates => x 1 * z 1 + x 2 * z 2) y := hl1.add hl2
  have hlin_s : DifferentiableAt ℝ
      (fun z : Coordinates => x 1 * z 1 + x 2 * z 2 + x 3 * z 3) y :=
    hl12.add hl3
  have hterm1 : DifferentiableAt ℝ
      (fun z : Coordinates => -x 0 * (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2)) y :=
    hsum_sq.const_mul (-x 0)
  have h2z0 : DifferentiableAt ℝ (fun z : Coordinates => 2 * z 0) y := (hd 0).const_mul 2
  have hterm2 : DifferentiableAt ℝ
      (fun z : Coordinates => 2 * z 0 * (x 1 * z 1 + x 2 * z 2 + x 3 * z 3)) y :=
    h2z0.mul hlin_s
  rw [pd_add hterm1 hterm2 d,
    pd_const_mul (-x 0) hsum_sq d,
    pd_add hdsq012 (hdsq 3) d,
    pd_add hdsq01 (hdsq 2) d,
    pd_add (hdsq 0) (hdsq 1) d,
    pd_coord_sq 0 d y, pd_coord_sq 1 d y, pd_coord_sq 2 d y, pd_coord_sq 3 d y,
    pd_mul h2z0 hlin_s d,
    pd_const_mul 2 (hd 0) d, pd_coord 0 d y,
    pd_add hl12 hl3 d,
    pd_add hl1 hl2 d,
    pd_const_mul (x 1) (hd 1) d, pd_const_mul (x 2) (hd 2) d, pd_const_mul (x 3) (hd 3) d,
    pd_coord 1 d y, pd_coord 2 d y, pd_coord 3 d y]
  fin_cases d <;> simp <;> ring

private theorem partialX_partialY_w_asym (c d : Fin 4) (x : Coordinates) :
    partialX c (partialY d
      (fun u v : Coordinates =>
        -u 0 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) +
          2 * v 0 * (u 1 * v 1 + u 2 * v 2 + u 3 * v 3)))
      x x =
      match c, d with
      | 0, 0 => -2 * x 0
      | 1, 0 => 2 * x 1
      | 2, 0 => 2 * x 2
      | 3, 0 => 2 * x 3
      | 0, 1 => -2 * x 1
      | 1, 1 => 2 * x 0
      | 0, 2 => -2 * x 2
      | 2, 2 => 2 * x 0
      | 0, 3 => -2 * x 3
      | 3, 3 => 2 * x 0
      | _, _ => 0 := by
  unfold partialX
  have hfun : (fun z => partialY d
      (fun u v : Coordinates =>
        -u 0 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) +
          2 * v 0 * (u 1 * v 1 + u 2 * v 2 + u 3 * v 3)) z x) =
      fun z =>
        match d with
        | 0 => (-2 * x 0) * z 0 + (2 * x 1) * z 1 + (2 * x 2) * z 2 + (2 * x 3) * z 3
        | 1 => (-2 * x 1) * z 0 + (2 * x 0) * z 1 + 0 * z 2 + 0 * z 3
        | 2 => (-2 * x 2) * z 0 + 0 * z 1 + (2 * x 0) * z 2 + 0 * z 3
        | 3 => (-2 * x 3) * z 0 + 0 * z 1 + 0 * z 2 + (2 * x 0) * z 3 := by
    funext z
    exact partialY_w_asym d z x
  rw [hfun]
  fin_cases d <;> dsimp only <;> rw [pd_linear_fn] <;> fin_cases c <;> rfl

theorem pointSplit_clausius_iff_einstein_on_curved_patch
    {U : Set Coordinates} {V : Set (Coordinates × Coordinates)}
    {g : MetricField} {m ħ G : ℝ}
    {w : Coordinates → Coordinates → ℝ}
    (hg : IsMetricOn g U) (hconn : IsPreconnected U)
    (hsig : ∀ x ∈ U, IsLorentzianAt g x)
    (hV : IsOpen V) (hdiag : ∀ x ∈ U, (x, x) ∈ V)
    (hw : ContDiffOn ℝ ∞ (Function.uncurry w) V)
    (hsymm : ∀ x ∈ U, ∀ᶠ p : Coordinates × Coordinates in 𝓝 (x, x), w p.1 p.2 = w p.2 p.1)
    (hkg : ∀ x ∈ U, ∀ᶠ y in 𝓝 x, kleinGordonX g m w x y = 0)
    (hħ : 0 < ħ) (hG : 0 < G) :
    AdmissibleSpacetime U g (pointSplitStressEnergy g m w) ∧
    (∀ x ∈ U, ∀ e : Fin 4, divergence g (pointSplitStressEnergy g m w) e x = 0) ∧
    (ClausiusOnEveryLocalHorizon g (pointSplitStressEnergy g m w) U ħ (1 / (4 * G * ħ)) ↔
      ∃ Λ : ℝ, ∀ x ∈ U,
        ricciMatrix g x - (scalarCurvature g x / 2) • g x + Λ • g x =
          (8 * Real.pi * G) • pointSplitStressEnergy g m w x) ∧
    (ClausiusOnEveryLocalHorizon g (pointSplitStressEnergy g m w) U ħ (1 / (4 * G * ħ)) ↔
      (g, pointSplitStressEnergy g m w) ∈ NonlinearGRSolutions U G) ∧
    ((g, pointSplitStressEnergy g m w) ∈ NonlinearChainSolutions U ħ G ↔
      ClausiusOnEveryLocalHorizon g (pointSplitStressEnergy g m w) U ħ (1 / (4 * G * ħ))) := by
  obtain ⟨hTsmooth, hTsymm, _, hdiv_symm⟩ :=
    pointSplit_stressEnergy_divergence_and_conservation hg hV hdiag hw
  have hadm : AdmissibleSpacetime U g (pointSplitStressEnergy g m w) :=
    ⟨hg, hsig, hTsmooth, hTsymm⟩
  have hcons : ∀ x ∈ U, ∀ e : Fin 4, divergence g (pointSplitStressEnergy g m w) e x = 0 :=
    fun x hx => (hdiv_symm x hx (hsymm x hx)).2 (hkg x hx)
  have hiff_full :=
    einstein_equation_iff_clausius_and_conservation hg hconn hsig hTsmooth hTsymm hħ hG
  have hCE : ClausiusOnEveryLocalHorizon g (pointSplitStressEnergy g m w) U ħ (1 / (4 * G * ħ)) ↔
      ∃ Λ : ℝ, ∀ x ∈ U,
        ricciMatrix g x - (scalarCurvature g x / 2) • g x + Λ • g x =
          (8 * Real.pi * G) • pointSplitStressEnergy g m w x :=
    ⟨fun hC => hiff_full.mpr ⟨hC, hcons⟩, fun hE => (hiff_full.mp hE).1⟩
  refine ⟨hadm, hcons, hCE, ?_, ?_⟩
  · refine hCE.trans ?_
    simp only [NonlinearGRSolutions, Set.mem_ofPred_eq, SatisfiesNonlinearGR, einsteinEqAt]
    exact ⟨fun hE => ⟨hG, hadm, hE⟩, fun ⟨_, _, hE⟩ => hE⟩
  · simp only [NonlinearChainSolutions, Set.mem_ofPred_eq, SatisfiesNonlinearChain]
    exact ⟨fun ⟨_, _, _, hC, _⟩ => hC, fun hC => ⟨hħ, hG, hadm, hC, hcons⟩⟩

private theorem flat_product_reduction_bridge :
    let g₀ : MetricField := fun _ => minkowskiMat (d := 4)
    ∀ (m ħ G : ℝ), 0 < ħ → 0 < G →
      ∀ φ : Coordinates → ℝ, ContDiffOn ℝ ∞ φ univ →
        (∀ x : Coordinates, covariantDalembertian g₀ φ x = m ^ 2 * φ x) →
        let w : Coordinates → Coordinates → ℝ := fun x y => φ x * φ y
        (∀ x : Coordinates,
          pointSplitStressEnergy g₀ m w x =
            scalarStressEnergy g₀ φ (fun s => 1 / 2 * m ^ 2 * s ^ 2) x) ∧
        (∀ x : Coordinates, ∀ e : Fin 4,
          divergence g₀ (pointSplitStressEnergy g₀ m w) e x = 0) ∧
        (ClausiusOnEveryLocalHorizon g₀ (pointSplitStressEnergy g₀ m w) univ ħ
            (1 / (4 * G * ħ)) ↔
          (g₀, pointSplitStressEnergy g₀ m w) ∈ NonlinearGRSolutions univ G) := by
  have hprod := pointSplit_stressEnergy_product_reduction_and_witnesses (ι := Fin 4)
  have hg₀_eq : (fun _ : Coordinates => minkowskiMat (d := 4)) = expFLRW (d := 4) 0 :=
    expFLRW_zero_eq_minkowski.symm
  have hg₀_metric : IsMetricOn (fun _ : Coordinates => minkowskiMat (d := 4)) univ := by
    rw [hg₀_eq]
    exact expFLRW_isMetricOn 0
  have hg₀_lor : ∀ x : Coordinates,
      IsLorentzianAt (fun _ : Coordinates => minkowskiMat (d := 4)) x := by
    intro x
    rw [hg₀_eq]
    exact expFLRW_isLorentzianAt 0 x
  intro g₀ m ħ G hħ hG φ hφ heom w
  have hw_smooth : ContDiffOn ℝ ∞ (Function.uncurry w) univ :=
    (hφ.comp contDiffOn_fst (mapsTo_univ _ _)).mul (hφ.comp contDiffOn_snd (mapsTo_univ _ _))
  have hw_symm : ∀ x ∈ (univ : Set Coordinates),
      ∀ᶠ p : Coordinates × Coordinates in 𝓝 (x, x), w p.1 p.2 = w p.2 p.1 :=
    fun _ _ => Filter.Eventually.of_forall fun p => mul_comm (φ p.1) (φ p.2)
  have hw_kg : ∀ x ∈ (univ : Set Coordinates), ∀ᶠ y in 𝓝 x, kleinGordonX g₀ m w x y = 0 :=
    fun x _ => Filter.Eventually.of_forall fun y => by
      rw [hprod.2.1 g₀ m φ x y, heom x, sub_self, zero_mul]
  have hbr := pointSplit_clausius_iff_einstein_on_curved_patch
    hg₀_metric isPreconnected_univ (fun x _ => hg₀_lor x)
    isOpen_univ (fun _ _ => mem_univ _) hw_smooth hw_symm hw_kg hħ hG
  exact ⟨fun x => hprod.1 g₀ m φ x, fun x e => hbr.2.1 x (mem_univ x) e, hbr.2.2.2.1⟩

private theorem flat_coherent_match_bridge :
    let g₀ : MetricField := fun _ => minkowskiMat (d := 4)
    ∀ (m ħ G : ℝ) (hm : 0 < m), 0 < ħ → 0 < G →
      ∀ f : SchwartzSpace4,
        let w_coh : Coordinates → Coordinates → ℝ := fun x y =>
          (normalOrderedFieldProd m hm x y
            (wedgeWeylVec m hm f) (wedgeWeylVec m hm f)).re
        (∀ x y : Coordinates,
          normalOrderedFieldProd m hm x y
              (wedgeWeylVec m hm f) (wedgeWeylVec m hm f) =
            ((classicalWave m hm f x * classicalWave m hm f y : ℝ) : ℂ)) ∧
        (∀ x y : Coordinates, w_coh x y = classicalWave m hm f x * classicalWave m hm f y) ∧
        (∀ x : Coordinates,
          pointSplitStressEnergy g₀ (2 * Real.pi * m) w_coh x =
            normalOrderedStressAvg m hm f x ∧
          pointSplitStressEnergy g₀ (2 * Real.pi * m) w_coh x =
            classicalWaveStressEnergy m hm f x) ∧
        (∀ x : Coordinates, ∀ e : Fin 4,
          divergence g₀ (pointSplitStressEnergy g₀ (2 * Real.pi * m) w_coh) e x = 0) ∧
        (ClausiusOnEveryLocalHorizon g₀ (pointSplitStressEnergy g₀ (2 * Real.pi * m) w_coh)
            univ ħ (1 / (4 * G * ħ)) ↔
          (g₀, pointSplitStressEnergy g₀ (2 * Real.pi * m) w_coh) ∈
            NonlinearGRSolutions univ G) ∧
        (∀ h : Coordinates → Matrix (Fin 4) (Fin 4) ℝ,
          LinearizedAreaIdentity.AdmissiblePerturbation h →
            ((∀ (g : PoincareCover) (s : ℝ),
              deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g)) s +
                LinearizedAreaIdentity.areaAccel h g s / (4 * G) = 0) ↔
            (∀ (x : Coordinates) (a b : Fin 4),
              LinearizedGravitationalWaves.linEinstein h a b x =
                8 * Real.pi * G *
                  pointSplitStressEnergy g₀ (2 * Real.pi * m) w_coh x a b))) := by
  intro g₀ m ħ G hm hħ hG f w_coh
  have hfp : ∀ x y : Coordinates,
      normalOrderedFieldProd m hm x y (wedgeWeylVec m hm f) (wedgeWeylVec m hm f) =
        ((classicalWave m hm f x * classicalWave m hm f y : ℝ) : ℂ) :=
    fun x y => normalOrderedFieldProd_wedgeWeylVec_diag m hm f x y
  have hw_eq : ∀ x y : Coordinates,
      w_coh x y = classicalWave m hm f x * classicalWave m hm f y := fun x y => by
    dsimp only [w_coh]
    rw [hfp x y, Complex.ofReal_re]
  have hw_fun : w_coh = fun x y => classicalWave m hm f x * classicalWave m hm f y := by
    funext x y
    exact hw_eq x y
  have hpot : (fun s : ℝ => 1 / 2 * (2 * Real.pi * m) ^ 2 * s ^ 2) =
      classicalMassPotential m := by
    funext s
    unfold classicalMassPotential
    ring
  have heom_cw : ∀ x : Coordinates,
      covariantDalembertian g₀ (classicalWave m hm f) x =
        (2 * Real.pi * m) ^ 2 * classicalWave m hm f x := by
    intro x
    have hderiv : deriv (classicalMassPotential m) (classicalWave m hm f x) =
        (2 * Real.pi * m) ^ 2 * classicalWave m hm f x := by
      have hd : HasDerivAt (classicalMassPotential m)
          ((2 * Real.pi * m) ^ 2 * classicalWave m hm f x) (classicalWave m hm f x) := by
        unfold classicalMassPotential
        have hp := ((hasDerivAt_pow 2 (classicalWave m hm f x)).const_mul
          ((2 * Real.pi * m) ^ 2)).div_const 2
        refine hp.congr_deriv ?_
        push_cast
        ring
      exact hd.deriv
    rw [← hderiv]
    exact classicalWave_covariantDalembertian m hm f x
  have hA1 := flat_product_reduction_bridge (2 * Real.pi * m) ħ G hħ hG (classicalWave m hm f)
    (contDiff_classicalWave m hm f).contDiffOn heom_cw
  have hT_eq : ∀ x : Coordinates,
      pointSplitStressEnergy g₀ (2 * Real.pi * m) w_coh x =
        classicalWaveStressEnergy m hm f x := fun x => by
    rw [hw_fun, hA1.1 x, hpot]
    rfl
  have hT_avg : ∀ x : Coordinates,
      pointSplitStressEnergy g₀ (2 * Real.pi * m) w_coh x =
        normalOrderedStressAvg m hm f x := fun x => by
    rw [hT_eq x, normalOrderedStressAvg_eq_classicalWaveStressEnergy m hm f x]
  refine ⟨hfp, hw_eq, fun x => ⟨hT_avg x, hT_eq x⟩, ?_, ?_, ?_⟩
  · intro x e
    rw [hw_fun]
    exact hA1.2.1 x e
  · rw [hw_fun]
    exact hA1.2.2
  · intro h hh
    refine (coherent_araki_entropy_areaAccel_iff_linearized_einstein_normalOrdered
      hm hG hh f).trans ?_
    refine forall₃_congr fun x a b => ?_
    rw [hT_avg x]

private theorem flat_vacuum_bridge :
    let g₀ : MetricField := fun _ => minkowskiMat (d := 4)
    ∀ (ħ G : ℝ), 0 < ħ → 0 < G →
      let w_vac : Coordinates → Coordinates → ℝ := fun x y =>
        (normalOrderedFieldProd 1 one_pos x y
          (wedgeWeylVec 1 one_pos 0) (wedgeWeylVec 1 one_pos 0)).re
      ClausiusOnEveryLocalHorizon g₀ (pointSplitStressEnergy g₀ (2 * Real.pi * 1) w_vac)
        univ ħ (1 / (4 * G * ħ)) ∧
      (g₀, pointSplitStressEnergy g₀ (2 * Real.pi * 1) w_vac) ∈
        NonlinearGRSolutions univ G := by
  intro g₀ ħ G hħ hG w_vac
  have hg₀_eq : (fun _ : Coordinates => minkowskiMat (d := 4)) = expFLRW (d := 4) 0 :=
    expFLRW_zero_eq_minkowski.symm
  have hg₀_metric : IsMetricOn (fun _ : Coordinates => minkowskiMat (d := 4)) univ := by
    rw [hg₀_eq]
    exact expFLRW_isMetricOn 0
  have hg₀_lor : ∀ x : Coordinates,
      IsLorentzianAt (fun _ : Coordinates => minkowskiMat (d := 4)) x := by
    intro x
    rw [hg₀_eq]
    exact expFLRW_isLorentzianAt 0 x
  have hA2 := flat_coherent_match_bridge 1 ħ G one_pos hħ hG 0
  have hTzero : pointSplitStressEnergy g₀ (2 * Real.pi * 1) w_vac =
      fun _ => (0 : Matrix (Fin 4) (Fin 4) ℝ) := by
    funext x
    rw [(hA2.2.2.1 x).1, vacuum_normalOrderedStress_zero_witness.2 x]
  have hGR : (g₀, pointSplitStressEnergy g₀ (2 * Real.pi * 1) w_vac) ∈
      NonlinearGRSolutions univ G := by
    refine ⟨hG, ⟨hg₀_metric, fun x _ => hg₀_lor x, ?_, ?_⟩, 0, fun x _ => ?_⟩
    · rw [hTzero]
      exact fun _ _ => contDiffOn_const
    · intro x _
      rw [hTzero]
      simp
    · unfold einsteinEqAt
      rw [hTzero]
      dsimp only [g₀]
      rw [hg₀_eq]
      have hric : ricciMatrix (expFLRW (d := 4) 0) x = 0 := by
        ext a b
        rw [ricciMatrix_expFLRW]
        simp
      have hR : scalarCurvature (expFLRW (d := 4) 0) x = 0 := by
        rw [scalarCurvature_expFLRW]
        simp
      simp [hric, hR]
  exact ⟨hA2.2.2.2.2.1.mpr hGR, hGR⟩

private theorem flat_linearized_coherent_witness_bridge :
    let g₀ : MetricField := fun _ => minkowskiMat (d := 4)
    ∀ (G : ℝ), 0 < G →
      ∃ (f : SchwartzSpace4) (h : Coordinates → Matrix (Fin 4) (Fin 4) ℝ),
        let w_coh : Coordinates → Coordinates → ℝ := fun x y =>
          (normalOrderedFieldProd 1 one_pos x y
            (wedgeWeylVec 1 one_pos f) (wedgeWeylVec 1 one_pos f)).re
        (∃ x : Coordinates,
          0 < pointSplitStressEnergy g₀ (2 * Real.pi * 1) w_coh x 0 0) ∧
        LinearizedAreaIdentity.AdmissiblePerturbation h ∧
        (∀ (g : PoincareCover) (s : ℝ),
          deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy 1 one_pos f g)) s +
            LinearizedAreaIdentity.areaAccel h g s / (4 * G) = 0) ∧
        (∀ (x : Coordinates) (a b : Fin 4),
          LinearizedGravitationalWaves.linEinstein h a b x =
            8 * Real.pi * G *
              pointSplitStressEnergy g₀ (2 * Real.pi * 1) w_coh x a b) := by
  intro g₀ G hG
  obtain ⟨f, h, _, ⟨x₀, hx₀⟩, hh, _, haraki⟩ :=
    exists_nonzero_wave_admissible_araki_einstein_normalOrdered_witness one_pos hG
  have hA2 := flat_coherent_match_bridge 1 1 G one_pos one_pos hG f
  have hbal : ∀ (g : PoincareCover) (s : ℝ),
      deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy 1 one_pos f g)) s +
        LinearizedAreaIdentity.areaAccel h g s / (4 * G) = 0 :=
    fun g s => (haraki g s).2.2
  refine ⟨f, h, ?_, hh, hbal, (hA2.2.2.2.2.2 h hh).mp hbal⟩
  refine ⟨x₀, ?_⟩
  rwa [(hA2.2.2.1 x₀).1]

private theorem flat_offShell_control_bridge :
    let g₀ : MetricField := expFLRW 0
    let w_off : Coordinates → Coordinates → ℝ := fun x y => x 0 + y 0
    IsMetricOn g₀ univ ∧
    (∀ x : Coordinates, IsLorentzianAt g₀ x) ∧
    ContDiffOn ℝ ∞ (Function.uncurry w_off) univ ∧
    (∀ x y : Coordinates, w_off x y = w_off y x) ∧
    (∀ x y : Coordinates, kleinGordonX g₀ 1 w_off x y = -(x 0 + y 0)) ∧
    kleinGordonX g₀ 1 w_off (Pi.single 0 1) (Pi.single 0 1) ≠ 0 ∧
    (∀ x : Coordinates,
      pointSplitStressEnergy g₀ 1 w_off x = -(x 0) • g₀ x ∧
      divergence g₀ (pointSplitStressEnergy g₀ 1 w_off) 0 x = -1 ∧
      divergence g₀ (pointSplitStressEnergy g₀ 1 w_off) 0 x ≠ 0) ∧
    (∀ (ħ G : ℝ), 0 < ħ → 0 < G →
      ClausiusOnEveryLocalHorizon g₀ (pointSplitStressEnergy g₀ 1 w_off) univ ħ
        (1 / (4 * G * ħ)) ∧
      (g₀, pointSplitStressEnergy g₀ 1 w_off) ∉ NonlinearGRSolutions univ G) := by
  intro g₀ w_off
  have hg0 : IsMetricOn g₀ univ := expFLRW_isMetricOn 0
  have hlor0 : ∀ x : Coordinates, IsLorentzianAt g₀ x := expFLRW_isLorentzianAt 0
  have hproj0 : ContDiff ℝ ∞ (fun y : Coordinates => y 0) :=
    (ContinuousLinearMap.proj 0 : Coordinates →L[ℝ] ℝ).contDiff
  have hwoff_sm : ContDiffOn ℝ ∞ (Function.uncurry w_off) univ :=
    ((hproj0.comp contDiff_fst).add (hproj0.comp contDiff_snd)).contDiffOn
  have hwoff_sy : ∀ x y : Coordinates, w_off x y = w_off y x :=
    fun x y => add_comm (x 0) (y 0)
  have hwoff_kg : ∀ x y : Coordinates, kleinGordonX g₀ 1 w_off x y = -(x 0 + y 0) := by
    intro x y
    unfold kleinGordonX
    have hfun : (fun z : Coordinates => w_off z y) =
        fun z => 1 * z 0 + 0 * z 1 + 0 * z 2 + 0 * z 3 + y 0 := by
      funext z
      simp [w_off]
    rw [hfun, covariantDalembertian_flat_of_linear]
    simp [w_off]
  have hwoff_kg_ne : kleinGordonX g₀ 1 w_off (Pi.single 0 1) (Pi.single 0 1) ≠ 0 := by
    rw [hwoff_kg]
    simp
  have hwoff_T : ∀ x : Coordinates,
      pointSplitStressEnergy g₀ 1 w_off x = -(x 0) • g₀ x := by
    intro x
    have hpxy : ∀ c d : Fin 4, partialX c (partialY d w_off) x x = 0 := by
      intro c d
      unfold partialX partialY
      have hpy : (fun z : Coordinates => pd d (fun u => w_off z u) x) =
          fun _ => if d = 0 then (1 : ℝ) else 0 := by
        funext z
        have hdu0 : DifferentiableAt ℝ (fun u : Coordinates => u 0) x :=
          (ContinuousLinearMap.proj 0 : Coordinates →L[ℝ] ℝ).differentiableAt
        rw [pd_add (differentiableAt_const (z 0)) hdu0 d, pd_const, zero_add, pd_coord]
      rw [hpy, pd_const]
    ext a b
    simp only [pointSplitStressEnergy, Matrix.of_apply, hpxy, add_zero, mul_zero, zero_sub,
      Finset.sum_const_zero, zero_add, w_off, Matrix.smul_apply, smul_eq_mul]
    ring
  have hwoff_div : ∀ x : Coordinates,
      divergence g₀ (pointSplitStressEnergy g₀ 1 w_off) 0 x = -1 := by
    intro x
    have hTfun : pointSplitStressEnergy g₀ 1 w_off = fun y => (-(y 0)) • g₀ y :=
      funext hwoff_T
    rw [hTfun, divergence_smul_metric hg0 (mem_univ x) (f := fun y => -(y 0)) 0]
    have hneg : (fun y : Coordinates => -(y 0)) = fun y => (-1 : ℝ) * y 0 := by
      funext y; ring
    have hd0 : DifferentiableAt ℝ (fun y : Coordinates => y 0) x :=
      (ContinuousLinearMap.proj 0 : Coordinates →L[ℝ] ℝ).differentiableAt
    rw [hneg, pd_const_mul (-1) hd0 0, pd_coord]
    simp
  refine ⟨hg0, hlor0, hwoff_sm, hwoff_sy, hwoff_kg, hwoff_kg_ne,
    fun x => ⟨hwoff_T x, hwoff_div x, by rw [hwoff_div x]; norm_num⟩, ?_⟩
  intro ħ G hħ hG
  refine ⟨?_, not_mem_nonlinearGR_of_divergence_ne_zero (mem_univ 0)
    (by rw [hwoff_div 0]; norm_num)⟩
  have hTfun : pointSplitStressEnergy g₀ 1 w_off = fun y => (-(y 0)) • g₀ y :=
    funext hwoff_T
  rw [hTfun]
  exact clausius_flat_smul_metric hproj0.neg.contDiffOn hħ hG

private theorem flat_asym_control_bridge :
    let g₀ : MetricField := expFLRW 0
    let w_asym : Coordinates → Coordinates → ℝ := fun x y =>
      -x 0 * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) +
        2 * y 0 * (x 1 * y 1 + x 2 * y 2 + x 3 * y 3)
    ContDiffOn ℝ ∞ (Function.uncurry w_asym) univ ∧
    (∀ x y : Coordinates, kleinGordonX g₀ 0 w_asym x y = 0) ∧
    (∃ x y : Coordinates, w_asym x y ≠ w_asym y x) ∧
    (∀ x : Coordinates,
      pointSplitStressEnergy g₀ 0 w_asym x = -(2 * x 0) • g₀ x ∧
      divergence g₀ (pointSplitStressEnergy g₀ 0 w_asym) 0 x = -2 ∧
      divergence g₀ (pointSplitStressEnergy g₀ 0 w_asym) 0 x ≠ 0) ∧
    (∀ (ħ G : ℝ), 0 < ħ → 0 < G →
      ClausiusOnEveryLocalHorizon g₀ (pointSplitStressEnergy g₀ 0 w_asym) univ ħ
        (1 / (4 * G * ħ)) ∧
      (g₀, pointSplitStressEnergy g₀ 0 w_asym) ∉ NonlinearGRSolutions univ G) := by
  intro g₀ w_asym
  have hg0 : IsMetricOn g₀ univ := expFLRW_isMetricOn 0
  have hproj_cd : ∀ k : Fin 4, ContDiff ℝ ∞ (fun y : Coordinates => y k) := fun k =>
    (ContinuousLinearMap.proj k : Coordinates →L[ℝ] ℝ).contDiff
  have hfst_cd : ∀ k : Fin 4, ContDiff ℝ ∞ (fun p : Coordinates × Coordinates => p.1 k) :=
    fun k => (hproj_cd k).comp contDiff_fst
  have hsnd_cd : ∀ k : Fin 4, ContDiff ℝ ∞ (fun p : Coordinates × Coordinates => p.2 k) :=
    fun k => (hproj_cd k).comp contDiff_snd
  have hwasym_sm : ContDiffOn ℝ ∞ (Function.uncurry w_asym) univ := by
    have h1 : ContDiff ℝ ∞ (fun p : Coordinates × Coordinates =>
        -p.1 0 * (p.2 0 ^ 2 + p.2 1 ^ 2 + p.2 2 ^ 2 + p.2 3 ^ 2)) :=
      (hfst_cd 0).neg.mul
        (((((hsnd_cd 0).pow 2).add ((hsnd_cd 1).pow 2)).add ((hsnd_cd 2).pow 2)).add
          ((hsnd_cd 3).pow 2))
    have h2 : ContDiff ℝ ∞ (fun p : Coordinates × Coordinates =>
        2 * p.2 0 * (p.1 1 * p.2 1 + p.1 2 * p.2 2 + p.1 3 * p.2 3)) :=
      (contDiff_const.mul (hsnd_cd 0)).mul
        ((((hfst_cd 1).mul (hsnd_cd 1)).add ((hfst_cd 2).mul (hsnd_cd 2))).add
          ((hfst_cd 3).mul (hsnd_cd 3)))
    exact (h1.add h2).contDiffOn
  have hwasym_kg : ∀ x y : Coordinates, kleinGordonX g₀ 0 w_asym x y = 0 := by
    intro x y
    unfold kleinGordonX
    have hfun : (fun z : Coordinates => w_asym z y) =
        fun z =>
          (-(y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2)) * z 0 +
          (2 * y 0 * y 1) * z 1 + (2 * y 0 * y 2) * z 2 + (2 * y 0 * y 3) * z 3 + 0 := by
      funext z
      dsimp only [w_asym]
      ring
    rw [hfun, covariantDalembertian_flat_of_linear]
    simp
  have hwasym_ne : ∃ x y : Coordinates, w_asym x y ≠ w_asym y x := by
    refine ⟨Pi.single 0 1, Pi.single 1 1, ?_⟩
    simp [w_asym]
  have hwasym_T : ∀ x : Coordinates,
      pointSplitStressEnergy g₀ 0 w_asym x = -(2 * x 0) • g₀ x := by
    intro x
    have hinv : (g₀ x)⁻¹ = minkowskiMat (d := 4) := by
      rw [show g₀ = expFLRW (d := 4) 0 from rfl, expFLRW_inv]
      simp [expFLRWInv]
    have htr : ∑ c : Fin 4, ∑ d : Fin 4,
        (g₀ x)⁻¹ c d * partialX c (partialY d w_asym) x x = 8 * x 0 := by
      rw [hinv, Fin.sum_univ_four]
      dsimp only [w_asym]
      simp only [Fin.sum_univ_four, minkowskiMat, Matrix.of_apply, minkowskiDiag,
        partialX_partialY_w_asym]
      simp
      ring
    ext a b
    rw [pointSplitStressEnergy]
    dsimp only [Matrix.of_apply]
    rw [htr]
    dsimp only [w_asym]
    rw [partialX_partialY_w_asym a b x, partialX_partialY_w_asym b a x]
    simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero, Matrix.smul_apply, smul_eq_mul,
      g₀, expFLRW, minkowskiMat, Matrix.of_apply, minkowskiDiag]
    fin_cases a <;> fin_cases b <;> simp <;> ring
  have hwasym_div : ∀ x : Coordinates,
      divergence g₀ (pointSplitStressEnergy g₀ 0 w_asym) 0 x = -2 := by
    intro x
    have hTfun : pointSplitStressEnergy g₀ 0 w_asym = fun y => (-(2 * y 0)) • g₀ y :=
      funext hwasym_T
    rw [hTfun, divergence_smul_metric hg0 (mem_univ x) (f := fun y => -(2 * y 0)) 0]
    have hneg : (fun y : Coordinates => -(2 * y 0)) = fun y => (-2 : ℝ) * y 0 := by
      funext y; ring
    have hd0 : DifferentiableAt ℝ (fun y : Coordinates => y 0) x :=
      (ContinuousLinearMap.proj 0 : Coordinates →L[ℝ] ℝ).differentiableAt
    rw [hneg, pd_const_mul (-2) hd0 0, pd_coord]
    simp
  refine ⟨hwasym_sm, hwasym_kg, hwasym_ne,
    fun x => ⟨hwasym_T x, hwasym_div x, by rw [hwasym_div x]; norm_num⟩, ?_⟩
  intro ħ G hħ hG
  refine ⟨?_, not_mem_nonlinearGR_of_divergence_ne_zero (mem_univ 0)
    (by rw [hwasym_div 0]; norm_num)⟩
  have hTfun : pointSplitStressEnergy g₀ 0 w_asym = fun y => (-(2 * y 0)) • g₀ y :=
    funext hwasym_T
  rw [hTfun]
  exact clausius_flat_smul_metric (contDiff_const.mul (hproj_cd 0)).neg.contDiffOn hħ hG

theorem pointSplit_coherent_match_and_controls :
    (let g₀ : MetricField := fun _ => minkowskiMat (d := 4)
     (∀ (m ħ G : ℝ), 0 < ħ → 0 < G →
       ∀ φ : Coordinates → ℝ, ContDiffOn ℝ ∞ φ univ →
         (∀ x : Coordinates, covariantDalembertian g₀ φ x = m ^ 2 * φ x) →
         let w : Coordinates → Coordinates → ℝ := fun x y => φ x * φ y
         (∀ x : Coordinates,
           pointSplitStressEnergy g₀ m w x =
             scalarStressEnergy g₀ φ (fun s => 1 / 2 * m ^ 2 * s ^ 2) x) ∧
         (∀ x : Coordinates, ∀ e : Fin 4,
           divergence g₀ (pointSplitStressEnergy g₀ m w) e x = 0) ∧
         (ClausiusOnEveryLocalHorizon g₀ (pointSplitStressEnergy g₀ m w) univ ħ
             (1 / (4 * G * ħ)) ↔
           (g₀, pointSplitStressEnergy g₀ m w) ∈ NonlinearGRSolutions univ G)) ∧
     (∀ (m ħ G : ℝ) (hm : 0 < m), 0 < ħ → 0 < G →
       ∀ f : SchwartzSpace4,
         let w_coh : Coordinates → Coordinates → ℝ := fun x y =>
           (normalOrderedFieldProd m hm x y
             (wedgeWeylVec m hm f) (wedgeWeylVec m hm f)).re
         (∀ x y : Coordinates,
           normalOrderedFieldProd m hm x y
               (wedgeWeylVec m hm f) (wedgeWeylVec m hm f) =
             ((classicalWave m hm f x * classicalWave m hm f y : ℝ) : ℂ)) ∧
         (∀ x y : Coordinates, w_coh x y = classicalWave m hm f x * classicalWave m hm f y) ∧
         (∀ x : Coordinates,
           pointSplitStressEnergy g₀ (2 * Real.pi * m) w_coh x =
             normalOrderedStressAvg m hm f x ∧
           pointSplitStressEnergy g₀ (2 * Real.pi * m) w_coh x =
             classicalWaveStressEnergy m hm f x) ∧
         (∀ x : Coordinates, ∀ e : Fin 4,
           divergence g₀ (pointSplitStressEnergy g₀ (2 * Real.pi * m) w_coh) e x = 0) ∧
         (ClausiusOnEveryLocalHorizon g₀ (pointSplitStressEnergy g₀ (2 * Real.pi * m) w_coh)
             univ ħ (1 / (4 * G * ħ)) ↔
           (g₀, pointSplitStressEnergy g₀ (2 * Real.pi * m) w_coh) ∈
             NonlinearGRSolutions univ G) ∧
         (∀ h : Coordinates → Matrix (Fin 4) (Fin 4) ℝ,
           LinearizedAreaIdentity.AdmissiblePerturbation h →
             ((∀ (g : PoincareCover) (s : ℝ),
               deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g)) s +
                 LinearizedAreaIdentity.areaAccel h g s / (4 * G) = 0) ↔
             (∀ (x : Coordinates) (a b : Fin 4),
               LinearizedGravitationalWaves.linEinstein h a b x =
                 8 * Real.pi * G *
                   pointSplitStressEnergy g₀ (2 * Real.pi * m) w_coh x a b)))) ∧
     (∀ (ħ G : ℝ), 0 < ħ → 0 < G →
       let w_vac : Coordinates → Coordinates → ℝ := fun x y =>
         (normalOrderedFieldProd 1 one_pos x y
           (wedgeWeylVec 1 one_pos 0) (wedgeWeylVec 1 one_pos 0)).re
       ClausiusOnEveryLocalHorizon g₀ (pointSplitStressEnergy g₀ (2 * Real.pi * 1) w_vac)
         univ ħ (1 / (4 * G * ħ)) ∧
       (g₀, pointSplitStressEnergy g₀ (2 * Real.pi * 1) w_vac) ∈
         NonlinearGRSolutions univ G) ∧
     (∀ (G : ℝ), 0 < G →
       ∃ (f : SchwartzSpace4) (h : Coordinates → Matrix (Fin 4) (Fin 4) ℝ),
         let w_coh : Coordinates → Coordinates → ℝ := fun x y =>
           (normalOrderedFieldProd 1 one_pos x y
             (wedgeWeylVec 1 one_pos f) (wedgeWeylVec 1 one_pos f)).re
         (∃ x : Coordinates,
           0 < pointSplitStressEnergy g₀ (2 * Real.pi * 1) w_coh x 0 0) ∧
         LinearizedAreaIdentity.AdmissiblePerturbation h ∧
         (∀ (g : PoincareCover) (s : ℝ),
           deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy 1 one_pos f g)) s +
             LinearizedAreaIdentity.areaAccel h g s / (4 * G) = 0) ∧
         (∀ (x : Coordinates) (a b : Fin 4),
           LinearizedGravitationalWaves.linEinstein h a b x =
             8 * Real.pi * G *
               pointSplitStressEnergy g₀ (2 * Real.pi * 1) w_coh x a b))) ∧
    (let g : MetricField := expFLRW 1
     let w : Coordinates → Coordinates → ℝ :=
       fun x y => Real.exp (-(x 0 + y 0)) * Real.cos (x 1 - y 1)
     IsMetricOn g univ ∧
     IsPreconnected (univ : Set Coordinates) ∧
     (∀ x : Coordinates, IsLorentzianAt g x) ∧
     (∀ x : Coordinates, scalarCurvature g x ≠ 0) ∧
     ContDiffOn ℝ ∞ (Function.uncurry w) univ ∧
     (∀ x y : Coordinates, w x y = w y x) ∧
     (¬ ∃ φ ψ : Coordinates → ℝ, ∀ x y : Coordinates, w x y = φ x * ψ y) ∧
     (∀ x y : Coordinates, kleinGordonX g 0 w x y = 0) ∧
     (∀ x : Coordinates,
       pointSplitStressEnergy g 0 w x 0 0 = Real.exp (-(2 * x 0)) ∧
       pointSplitStressEnergy g 0 w x 0 0 ≠ 0) ∧
     AdmissibleSpacetime univ g (pointSplitStressEnergy g 0 w) ∧
     (∀ (ħ G : ℝ), 0 < ħ → 0 < G →
       (ClausiusOnEveryLocalHorizon g (pointSplitStressEnergy g 0 w) univ ħ (1 / (4 * G * ħ)) ↔
         (g, pointSplitStressEnergy g 0 w) ∈ NonlinearGRSolutions univ G)) ∧
     (∀ x : Coordinates,
       kleinGordonX g 1 w x x ≠ 0 ∧
       divergence g (pointSplitStressEnergy g 1 w) 0 x ≠ 0) ∧
     (∀ G : ℝ,
       (g, pointSplitStressEnergy g 1 w) ∉ NonlinearGRSolutions univ G)) ∧
    (let g₀ : MetricField := expFLRW 0
     let w_off : Coordinates → Coordinates → ℝ := fun x y => x 0 + y 0
     let w_asym : Coordinates → Coordinates → ℝ := fun x y =>
       -x 0 * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) +
         2 * y 0 * (x 1 * y 1 + x 2 * y 2 + x 3 * y 3)
     (IsMetricOn g₀ univ ∧
      (∀ x : Coordinates, IsLorentzianAt g₀ x) ∧
      ContDiffOn ℝ ∞ (Function.uncurry w_off) univ ∧
      (∀ x y : Coordinates, w_off x y = w_off y x) ∧
      (∀ x y : Coordinates, kleinGordonX g₀ 1 w_off x y = -(x 0 + y 0)) ∧
      kleinGordonX g₀ 1 w_off (Pi.single 0 1) (Pi.single 0 1) ≠ 0 ∧
      (∀ x : Coordinates,
        pointSplitStressEnergy g₀ 1 w_off x = -(x 0) • g₀ x ∧
        divergence g₀ (pointSplitStressEnergy g₀ 1 w_off) 0 x = -1 ∧
        divergence g₀ (pointSplitStressEnergy g₀ 1 w_off) 0 x ≠ 0) ∧
      (∀ (ħ G : ℝ), 0 < ħ → 0 < G →
        ClausiusOnEveryLocalHorizon g₀ (pointSplitStressEnergy g₀ 1 w_off) univ ħ
          (1 / (4 * G * ħ)) ∧
        (g₀, pointSplitStressEnergy g₀ 1 w_off) ∉ NonlinearGRSolutions univ G)) ∧
     (ContDiffOn ℝ ∞ (Function.uncurry w_asym) univ ∧
      (∀ x y : Coordinates, kleinGordonX g₀ 0 w_asym x y = 0) ∧
      (∃ x y : Coordinates, w_asym x y ≠ w_asym y x) ∧
      (∀ x : Coordinates,
        pointSplitStressEnergy g₀ 0 w_asym x = -(2 * x 0) • g₀ x ∧
        divergence g₀ (pointSplitStressEnergy g₀ 0 w_asym) 0 x = -2 ∧
        divergence g₀ (pointSplitStressEnergy g₀ 0 w_asym) 0 x ≠ 0) ∧
      (∀ (ħ G : ℝ), 0 < ħ → 0 < G →
        ClausiusOnEveryLocalHorizon g₀ (pointSplitStressEnergy g₀ 0 w_asym) univ ħ
          (1 / (4 * G * ħ)) ∧
        (g₀, pointSplitStressEnergy g₀ 0 w_asym) ∉ NonlinearGRSolutions univ G))) := by
  refine ⟨⟨flat_product_reduction_bridge, flat_coherent_match_bridge,
      flat_vacuum_bridge, flat_linearized_coherent_witness_bridge⟩,
    ?_, ⟨flat_offShell_control_bridge, flat_asym_control_bridge⟩⟩
  dsimp only
  let g : MetricField := expFLRW 1
  let w : Coordinates → Coordinates → ℝ :=
    fun x y => Real.exp (-(x 0 + y 0)) * Real.cos (x 1 - y 1)
  obtain ⟨hg_m, hR_ne, hw_sm, hw_sy, hw_np, hkg0, hT00, _, hkg1⟩ :=
    (pointSplit_stressEnergy_product_reduction_and_witnesses (ι := Fin 4)).2.2.1
  have hlor : ∀ x : Coordinates, IsLorentzianAt g x := expFLRW_isLorentzianAt 1
  have hw_symm_ev : ∀ x ∈ (univ : Set Coordinates),
      ∀ᶠ p : Coordinates × Coordinates in 𝓝 (x, x), w p.1 p.2 = w p.2 p.1 :=
    fun _ _ => Filter.Eventually.of_forall fun p => hw_sy p.1 p.2
  have hkg0_ev : ∀ x ∈ (univ : Set Coordinates), ∀ᶠ y in 𝓝 x, kleinGordonX g 0 w x y = 0 :=
    fun x _ => Filter.Eventually.of_forall fun y => hkg0 x y
  have hbr1 := pointSplit_clausius_iff_einstein_on_curved_patch
    hg_m isPreconnected_univ (fun x _ => hlor x)
    isOpen_univ (fun _ _ => mem_univ _) hw_sm hw_symm_ev hkg0_ev one_pos one_pos
  refine ⟨hg_m, isPreconnected_univ, hlor, hR_ne, hw_sm, hw_sy, hw_np, hkg0, hT00, hbr1.1,
    ?_, fun x => ⟨(hkg1 x).2.1, (hkg1 x).2.2.2⟩, fun G =>
      not_mem_nonlinearGR_of_divergence_ne_zero (mem_univ 0) (hkg1 0).2.2.2⟩
  intro ħ G hħ hG
  exact (pointSplit_clausius_iff_einstein_on_curved_patch
    hg_m isPreconnected_univ (fun x _ => hlor x)
    isOpen_univ (fun _ _ => mem_univ _) hw_sm hw_symm_ev hkg0_ev hħ hG).2.2.2.1

assert_no_sorry pointSplit_clausius_iff_einstein_on_curved_patch
assert_no_sorry pointSplit_coherent_match_and_controls
assert_pure_kernel pointSplit_clausius_iff_einstein_on_curved_patch
assert_pure_kernel pointSplit_coherent_match_and_controls
assert_statement_coupled pointSplit_clausius_iff_einstein_on_curved_patch
  [IsMetricOn, IsLorentzianAt, pointSplitStressEnergy, kleinGordonX,
   AdmissibleSpacetime, ClausiusOnEveryLocalHorizon, NonlinearGRSolutions]
assert_statement_coupled pointSplit_coherent_match_and_controls
  [pointSplitStressEnergy, normalOrderedFieldProd, normalOrderedStressAvg,
   classicalWaveStressEnergy, ClausiusOnEveryLocalHorizon, NonlinearGRSolutions,
   expFLRW, kleinGordonX, divergence]

end PhysProof.PointSplitClausiusEinsteinBridge
