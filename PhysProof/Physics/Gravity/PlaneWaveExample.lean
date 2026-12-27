import PhysProof.Physics.Gravity.ClausiusEinsteinEquivalence

/-! Plane Wave as an Example for the Clausius Relation — A curved exact solution: light of constant density ρ in one null direction and its plane wave meet every hypothesis of the derivation, with Ricci tensor 8πGρ k⊗k. -/

noncomputable section

open Set Filter Topology Matrix
open scoped ContDiff

namespace PhysProof.EinsteinFromClausius

open CoordinateCurvature ClausiusHorizon

def waveCovector : Fin 4 → ℝ := ![1, -1, 0, 0]

def waveVector : Fin 4 → ℝ := ![-1, -1, 0, 0]

def transverse (b : Fin 4) (x : Coordinates) : ℝ := ![0, 0, x 2, x 3] b

def transverseDelta : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![0, 0, 1, 1]

def waveProfile (a : ℝ) (x : Coordinates) : ℝ := a * (x 2 ^ 2 + x 3 ^ 2)

def nullDust (ρ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun b c => ρ * (waveCovector b * waveCovector c)

def planeWave (a : ℝ) (x : Coordinates) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun b c => eta b c + waveProfile a x * (waveCovector b * waveCovector c)

def planeWaveInverse (a : ℝ) (x : Coordinates) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun b c => eta b c - waveProfile a x * (waveVector b * waveVector c)

def planeWaveChristoffel (a : ℝ) (i b c : Fin 4) (x : Coordinates) : ℝ :=
  a * ((transverse b x * waveCovector c + transverse c x * waveCovector b) * waveVector i -
    waveCovector b * waveCovector c * transverse i x)

theorem planeWave_mul_inverse (a : ℝ) (x : Coordinates) :
    planeWave a x * planeWaveInverse a x = 1 := by
  ext b c
  fin_cases b <;> fin_cases c <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, planeWave, planeWaveInverse, eta, waveCovector,
      waveVector, Matrix.diagonal] <;> ring

theorem planeWave_inv (a : ℝ) (x : Coordinates) : (planeWave a x)⁻¹ = planeWaveInverse a x :=
  Matrix.inv_eq_right_inv (planeWave_mul_inverse a x)

theorem contDiff_coordinate (c : Fin 4) : ContDiff ℝ ∞ (fun x : Coordinates => x c) :=
  (ContinuousLinearMap.proj c : Coordinates →L[ℝ] ℝ).contDiff

theorem contDiff_waveProfile (a : ℝ) : ContDiff ℝ ∞ (waveProfile a) :=
  contDiff_const.mul (((contDiff_coordinate 2).pow 2).add ((contDiff_coordinate 3).pow 2))

theorem planeWave_isMetricOn (a : ℝ) : IsMetricOn (planeWave a) univ where
  isOpen := isOpen_univ
  smooth b c := (contDiff_const.add ((contDiff_waveProfile a).mul contDiff_const)).contDiffOn
  symm x _ := by
    ext b c
    fin_cases b <;> fin_cases c <;> simp [planeWave, eta, waveCovector, Matrix.diagonal]
  det_ne_zero x _ := by
    have h := congrArg Matrix.det (planeWave_mul_inverse a x)
    rw [Matrix.det_mul, Matrix.det_one] at h
    exact left_ne_zero_of_mul_eq_one h

theorem planeWave_isLorentzianAt (a : ℝ) (x : Coordinates) :
    IsLorentzianAt (planeWave a) x := by
  refine ⟨Matrix.of fun b c => (1 : Matrix (Fin 4) (Fin 4) ℝ) b c -
    waveProfile a x / 2 * (waveVector b * waveCovector c), ?_, ?_⟩
  · have h : (Matrix.of fun b c => (1 : Matrix (Fin 4) (Fin 4) ℝ) b c -
        waveProfile a x / 2 * (waveVector b * waveCovector c)) *
        (Matrix.of fun b c => (1 : Matrix (Fin 4) (Fin 4) ℝ) b c +
          waveProfile a x / 2 * (waveVector b * waveCovector c)) = 1 := by
      ext b c
      fin_cases b <;> fin_cases c <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, waveCovector, waveVector,
          Matrix.one_apply] <;> ring
    have h' := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_one] at h'
    exact left_ne_zero_of_mul_eq_one h'
  · ext b c
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_four]
    fin_cases b <;> fin_cases c <;>
      simp [planeWave, eta, waveCovector, waveVector,
        Matrix.one_apply, Matrix.diagonal] <;> ring

theorem pd_coordinate (e c : Fin 4) (x : Coordinates) :
    pd e (fun y : Coordinates => y c) x = if e = c then 1 else 0 := by
  have h : HasFDerivAt (fun y : Coordinates => y c)
      (ContinuousLinearMap.proj c : Coordinates →L[ℝ] ℝ) x :=
    (ContinuousLinearMap.proj c : Coordinates →L[ℝ] ℝ).hasFDerivAt
  rw [pd, h.fderiv, ContinuousLinearMap.proj_apply, Pi.single_apply]
  simp [eq_comm]

theorem pd_transverse (e b : Fin 4) (x : Coordinates) :
    pd e (transverse b) x = transverseDelta e b := by
  fin_cases b
  · exact (pd_const 0 e).trans (by fin_cases e <;> simp [transverseDelta, Matrix.diagonal])
  · exact (pd_const 0 e).trans (by fin_cases e <;> simp [transverseDelta, Matrix.diagonal])
  · exact (pd_coordinate e 2 x).trans
      (by fin_cases e <;> simp [transverseDelta, Matrix.diagonal])
  · exact (pd_coordinate e 3 x).trans
      (by fin_cases e <;> simp [transverseDelta, Matrix.diagonal])

theorem differentiable_transverse (b : Fin 4) (x : Coordinates) :
    DifferentiableAt ℝ (transverse b) x := by
  fin_cases b
  · exact differentiableAt_const _
  · exact differentiableAt_const _
  · exact differentiableAt_apply 2 x
  · exact differentiableAt_apply 3 x

theorem pd_waveProfile (a : ℝ) (e : Fin 4) (x : Coordinates) :
    pd e (waveProfile a) x = 2 * a * transverse e x := by
  have h2 : DifferentiableAt ℝ (fun y : Coordinates => y 2) x := differentiableAt_apply 2 x
  have h3 : DifferentiableAt ℝ (fun y : Coordinates => y 3) x := differentiableAt_apply 3 x
  have h : waveProfile a = fun y : Coordinates => a * (y 2 * y 2 + y 3 * y 3) := by
    ext y
    simp [waveProfile, pow_two]
  have h22 : DifferentiableAt ℝ (fun y : Coordinates => y 2 * y 2) x := h2.mul h2
  have h33 : DifferentiableAt ℝ (fun y : Coordinates => y 3 * y 3) x := h3.mul h3
  have hs : DifferentiableAt ℝ (fun y : Coordinates => y 2 * y 2 + y 3 * y 3) x := h22.add h33
  rw [h, pd_const_mul a hs, pd_add h22 h33, pd_mul h2 h2, pd_mul h3 h3,
    pd_coordinate, pd_coordinate]
  fin_cases e <;> simp [transverse] <;> ring

theorem pd_planeWave (a : ℝ) (e b c : Fin 4) (x : Coordinates) :
    pd e (fun y => planeWave a y b c) x =
      2 * a * transverse e x * (waveCovector b * waveCovector c) := by
  have hp : DifferentiableAt ℝ (waveProfile a) x :=
    (contDiff_waveProfile a).differentiable (by simp) x
  change pd e (fun y => eta b c + waveProfile a y * (waveCovector b * waveCovector c)) x = _
  have hq : DifferentiableAt ℝ
      (fun y => waveProfile a y * (waveCovector b * waveCovector c)) x :=
    hp.mul (differentiableAt_const _)
  rw [pd_add (differentiableAt_const _) hq, pd_const, pd_mul hp (differentiableAt_const _),
    pd_const, pd_waveProfile]
  ring

theorem christoffel_planeWave (a : ℝ) (i b c : Fin 4) :
    christoffel (planeWave a) i b c = planeWaveChristoffel a i b c := by
  ext x
  simp only [christoffel, planeWave_inv, pd_planeWave]
  fin_cases i <;> fin_cases b <;> fin_cases c <;>
    simp [Fin.sum_univ_four, planeWaveInverse, planeWaveChristoffel, eta, waveCovector,
      waveVector, transverse, Matrix.diagonal] <;> ring

theorem pd_planeWaveChristoffel (a : ℝ) (e i b c : Fin 4) (x : Coordinates) :
    pd e (planeWaveChristoffel a i b c) x =
      a * ((transverseDelta e b * waveCovector c + transverseDelta e c * waveCovector b) *
        waveVector i - waveCovector b * waveCovector c * transverseDelta e i) := by
  have hb := differentiable_transverse b x
  have hc := differentiable_transverse c x
  have hi := differentiable_transverse i x
  have h : planeWaveChristoffel a i b c = fun y =>
      a * waveCovector c * waveVector i * transverse b y +
        a * waveCovector b * waveVector i * transverse c y -
          a * waveCovector b * waveCovector c * transverse i y := by
    ext y
    simp only [planeWaveChristoffel]
    ring
  have h1 : DifferentiableAt ℝ (fun y => a * waveCovector c * waveVector i * transverse b y) x :=
    hb.const_mul _
  have h2 : DifferentiableAt ℝ (fun y => a * waveCovector b * waveVector i * transverse c y) x :=
    hc.const_mul _
  have h3 : DifferentiableAt ℝ
      (fun y => a * waveCovector b * waveCovector c * transverse i y) x := hi.const_mul _
  have h12 : DifferentiableAt ℝ (fun y => a * waveCovector c * waveVector i * transverse b y +
      a * waveCovector b * waveVector i * transverse c y) x := h1.add h2
  rw [h, pd_sub h12 h3, pd_add h1 h2, pd_const_mul _ hb, pd_const_mul _ hc,
    pd_const_mul _ hi, pd_transverse, pd_transverse, pd_transverse]
  ring

theorem ricciMatrix_planeWave (a : ℝ) (x : Coordinates) :
    ricciMatrix (planeWave a) x = nullDust (-2 * a) := by
  ext b d
  simp only [ricciMatrix, Matrix.of_apply, ricci, riemann, christoffel_planeWave,
    pd_planeWaveChristoffel, nullDust]
  fin_cases b <;> fin_cases d <;>
    simp [Fin.sum_univ_four, planeWaveChristoffel, transverseDelta, transverse, waveCovector,
      waveVector, Matrix.diagonal] <;> ring

theorem scalarCurvature_planeWave (a : ℝ) (x : Coordinates) :
    scalarCurvature (planeWave a) x = 0 := by
  have h : ∀ b d, ricci (planeWave a) b d x = nullDust (-2 * a) b d := fun b d =>
    congrFun (congrFun (ricciMatrix_planeWave a x) b) d
  simp only [scalarCurvature, planeWave_inv, h]
  simp [Fin.sum_univ_four, planeWaveInverse, nullDust, eta, waveCovector, waveVector,
    Matrix.diagonal]
  ring

theorem divergence_nullDust (a ρ : ℝ) (e : Fin 4) (x : Coordinates) :
    divergence (planeWave a) (fun _ => nullDust ρ) e x = 0 := by
  have h : ∀ y b c, raise (planeWave a) (fun _ => nullDust ρ) y b c =
      ρ * (waveVector b * waveCovector c) := by
    intro y b c
    rw [raise, planeWave_inv]
    fin_cases b <;> fin_cases c <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four, planeWaveInverse, nullDust, eta, waveCovector,
        waveVector, Matrix.diagonal] <;> ring
  simp only [divergence, h, pd_const, christoffel_planeWave]
  fin_cases e <;>
    simp [Fin.sum_univ_four, planeWaveChristoffel, transverse, waveCovector, waveVector]

theorem planeWave_einstein_equation {G : ℝ} (ρ : ℝ) (x : Coordinates) :
    ricciMatrix (planeWave (-4 * Real.pi * G * ρ)) x -
        (scalarCurvature (planeWave (-4 * Real.pi * G * ρ)) x / 2) •
          planeWave (-4 * Real.pi * G * ρ) x + (0 : ℝ) • planeWave (-4 * Real.pi * G * ρ) x =
      (8 * Real.pi * G) • nullDust ρ := by
  rw [ricciMatrix_planeWave, scalarCurvature_planeWave]
  ext b c
  simp only [zero_div, zero_smul, sub_zero, add_zero, nullDust, Matrix.of_apply,
    Matrix.smul_apply, smul_eq_mul]
  ring

seal ricciMatrix scalarCurvature in
theorem planeWave_satisfies_clausius {ħ G : ℝ} (hħ : 0 < ħ) (hG : 0 < G) (ρ : ℝ) :
    ClausiusOnLocalHorizons (planeWave (-4 * Real.pi * G * ρ)) (fun _ => nullDust ρ) univ ħ
      (1 / (4 * G * ħ)) := by
  have hT : Smooth univ (fun _ : Coordinates => nullDust ρ) := fun _ _ => contDiffOn_const
  have hsymm : (nullDust ρ)ᵀ = nullDust ρ := by
    ext b c
    simp only [Matrix.transpose_apply, nullDust, Matrix.of_apply]
    ring
  have h := einstein_equation_iff_clausius (g := planeWave (-4 * Real.pi * G * ρ))
    (T := fun _ => nullDust ρ) (planeWave_isMetricOn _) isPreconnected_univ
    (fun x _ => planeWave_isLorentzianAt _ x) hT (fun _ _ => hsymm)
    (fun x _ e => divergence_nullDust _ ρ e x) hħ hG
  exact h.mp ⟨0, fun x _ => planeWave_einstein_equation ρ x⟩

theorem planeWave_curved {G ρ : ℝ} (hG : 0 < G) (hρ : ρ ≠ 0) (x : Coordinates) :
    ricciMatrix (planeWave (-4 * Real.pi * G * ρ)) x ≠ 0 := by
  rw [ricciMatrix_planeWave]
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [nullDust, waveCovector, hρ, hG.ne', Real.pi_ne_zero] at h00

end PhysProof.EinsteinFromClausius

assert_no_sorry PhysProof.EinsteinFromClausius.planeWave_satisfies_clausius
assert_pure_kernel PhysProof.EinsteinFromClausius.planeWave_satisfies_clausius
assert_no_sorry PhysProof.EinsteinFromClausius.planeWave_curved
assert_pure_kernel PhysProof.EinsteinFromClausius.planeWave_curved
