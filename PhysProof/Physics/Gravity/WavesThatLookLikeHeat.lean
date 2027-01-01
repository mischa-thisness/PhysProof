import PhysProof.Physics.Gravity.LightBeamHorizon
import PhysProof.Physics.Gravity.PlaneWaveExample

/-! Waves That Look Like Heat — High-frequency plane waves in empty space narrow a light beam over a fixed stretch as null dust with Ric(K,K) = 1 does, within 3/N², but not to order ε² at the point. Their metrics tend to the dust's. -/

noncomputable section

open Set Filter Topology Matrix MeasureTheory
open scoped ContDiff

namespace PhysProof.EinsteinFromClausius

open CoordinateCurvature ClausiusHorizon

def rosenWave (P Q : ℝ → ℝ) (x : Coordinates) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-1, 1, P (x 0 - x 1) ^ 2, Q (x 0 - x 1) ^ 2]

def waveSlab (R : ℝ) : Set Coordinates := {x | x 0 - x 1 ∈ Ioo (-R) R}

def axisTwo : Fin 4 → ℝ := ![0, 0, 1, 0]

def axisThree : Fin 4 → ℝ := ![0, 0, 0, 1]

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure IsWaveProfile (R : ℝ) (P p r : ℝ → ℝ) : Prop where
  deriv_one : ∀ u ∈ Ioo (-R) R, HasDerivAt P (p u * P u) u
  deriv_two : ∀ u ∈ Ioo (-R) R, HasDerivAt p (-(r u + p u ^ 2)) u
  ne_zero : ∀ u ∈ Ioo (-R) R, P u ≠ 0
  smooth : ContDiffOn ℝ ∞ P (Ioo (-R) R)

theorem contDiff_wavePhase : ContDiff ℝ ∞ (fun x : Coordinates => x 0 - x 1) :=
  (contDiff_coordinate 0).sub (contDiff_coordinate 1)

theorem isOpen_waveSlab (R : ℝ) : IsOpen (waveSlab R) :=
  isOpen_Ioo.preimage contDiff_wavePhase.continuous

theorem hasFDerivAt_wavePhase (x : Coordinates) :
    HasFDerivAt (fun y : Coordinates => y 0 - y 1)
      ((ContinuousLinearMap.proj 0 : Coordinates →L[ℝ] ℝ) - ContinuousLinearMap.proj 1) x :=
  (ContinuousLinearMap.proj 0 : Coordinates →L[ℝ] ℝ).hasFDerivAt.sub
    (ContinuousLinearMap.proj 1 : Coordinates →L[ℝ] ℝ).hasFDerivAt

theorem hasFDerivAt_phaseFun {F : ℝ → ℝ} {F' : ℝ} {x : Coordinates}
    (hF : HasDerivAt F F' (x 0 - x 1)) :
    HasFDerivAt (fun y : Coordinates => F (y 0 - y 1))
      (F' • ((ContinuousLinearMap.proj 0 : Coordinates →L[ℝ] ℝ) - ContinuousLinearMap.proj 1)) x :=
  hF.comp_hasFDerivAt x (hasFDerivAt_wavePhase x)

theorem pd_phaseFun {F : ℝ → ℝ} {F' : ℝ} {x : Coordinates} (hF : HasDerivAt F F' (x 0 - x 1))
    (e : Fin 4) : pd e (fun y : Coordinates => F (y 0 - y 1)) x = F' * waveCovector e := by
  rw [pd, (hasFDerivAt_phaseFun hF).fderiv]
  fin_cases e <;> simp [waveCovector]

theorem rosenWave_apply (P Q : ℝ → ℝ) (x : Coordinates) (b c : Fin 4) :
    rosenWave P Q x b c = Matrix.diagonal ![-1, 1, 0, 0] b c +
      (P (x 0 - x 1) ^ 2 * (axisTwo b * axisTwo c) +
        Q (x 0 - x 1) ^ 2 * (axisThree b * axisThree c)) := by
  fin_cases b <;> fin_cases c <;> simp [rosenWave, axisTwo, axisThree, Matrix.diagonal]

variable {R : ℝ} {P p r Q q s : ℝ → ℝ} {x : Coordinates}

theorem pd_rosenWave (hP : IsWaveProfile R P p r) (hQ : IsWaveProfile R Q q s)
    (hx : x ∈ waveSlab R) (e b c : Fin 4) :
    pd e (fun y => rosenWave P Q y b c) x =
      2 * (p (x 0 - x 1) * P (x 0 - x 1) ^ 2 * (axisTwo b * axisTwo c) +
        q (x 0 - x 1) * Q (x 0 - x 1) ^ 2 * (axisThree b * axisThree c)) * waveCovector e := by
  simp only [rosenWave_apply]
  have h := (((hP.deriv_one _ hx).pow 2).mul_const (axisTwo b * axisTwo c)).add
    (((hQ.deriv_one _ hx).pow 2).mul_const (axisThree b * axisThree c))
  have h' := h.const_add ((Matrix.diagonal ![-1, 1, 0, 0] : Matrix (Fin 4) (Fin 4) ℝ) b c)
  refine (pd_phaseFun h' e).trans ?_
  push_cast
  ring

theorem rosenWave_inv (hP : P (x 0 - x 1) ≠ 0) (hQ : Q (x 0 - x 1) ≠ 0) :
    (rosenWave P Q x)⁻¹ =
      Matrix.diagonal ![-1, 1, (P (x 0 - x 1) ^ 2)⁻¹, (Q (x 0 - x 1) ^ 2)⁻¹] := by
  refine Matrix.inv_eq_right_inv ?_
  rw [rosenWave, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext i
  fin_cases i <;> simp [hP, hQ]

def rosenChristoffel (P p Q q : ℝ → ℝ) (i b c : Fin 4) (u : ℝ) : ℝ :=
  p u * (axisTwo i * (axisTwo b * waveCovector c + axisTwo c * waveCovector b)) -
    p u * P u ^ 2 * (axisTwo b * axisTwo c * waveVector i) +
  (q u * (axisThree i * (axisThree b * waveCovector c + axisThree c * waveCovector b)) -
    q u * Q u ^ 2 * (axisThree b * axisThree c * waveVector i))

theorem christoffel_rosenWave (hP : IsWaveProfile R P p r) (hQ : IsWaveProfile R Q q s)
    (hx : x ∈ waveSlab R) (i b c : Fin 4) :
    christoffel (rosenWave P Q) i b c x = rosenChristoffel P p Q q i b c (x 0 - x 1) := by
  have hP0 := hP.ne_zero _ hx
  have hQ0 := hQ.ne_zero _ hx
  simp only [christoffel, rosenWave_inv hP0 hQ0, pd_rosenWave hP hQ hx]
  fin_cases i <;> fin_cases b <;> fin_cases c <;>
    simp [rosenChristoffel, waveCovector, waveVector, axisTwo, axisThree,
      Matrix.diagonal] <;> field_simp

theorem hasDerivAt_rosenChristoffel (hP : IsWaveProfile R P p r) (hQ : IsWaveProfile R Q q s)
    {u : ℝ} (hu : u ∈ Ioo (-R) R) (i b c : Fin 4) :
    HasDerivAt (rosenChristoffel P p Q q i b c)
      (-(r u + p u ^ 2) * (axisTwo i * (axisTwo b * waveCovector c + axisTwo c * waveCovector b)) -
        (p u ^ 2 - r u) * P u ^ 2 * (axisTwo b * axisTwo c * waveVector i) +
        (-(s u + q u ^ 2) *
          (axisThree i * (axisThree b * waveCovector c + axisThree c * waveCovector b)) -
        (q u ^ 2 - s u) * Q u ^ 2 * (axisThree b * axisThree c * waveVector i))) u := by
  refine (((hP.deriv_two u hu).mul_const _).sub
    (((hP.deriv_two u hu).mul ((hP.deriv_one u hu).pow 2)).mul_const _)).add
    (((hQ.deriv_two u hu).mul_const _).sub
    (((hQ.deriv_two u hu).mul ((hQ.deriv_one u hu).pow 2)).mul_const _)) |>.congr_deriv ?_
  simp only [Pi.pow_apply]
  push_cast
  ring

theorem ricciMatrix_rosenWave (hP : IsWaveProfile R P p r) (hQ : IsWaveProfile R Q q s)
    (hx : x ∈ waveSlab R) :
    ricciMatrix (rosenWave P Q) x =
      nullDust (r (x 0 - x 1) + s (x 0 - x 1)) := by
  have hpd : ∀ e i b c, pd e (christoffel (rosenWave P Q) i b c) x = _ := fun e i b c =>
    (pd_congr (isOpen_waveSlab R) (fun y hy => christoffel_rosenWave hP hQ hy i b c) hx e).trans
      (pd_phaseFun (hasDerivAt_rosenChristoffel hP hQ hx i b c) e)
  ext b d
  simp only [ricciMatrix, Matrix.of_apply, ricci, riemann, hpd, christoffel_rosenWave hP hQ hx,
    nullDust]
  fin_cases b <;> fin_cases d <;>
    simp [Fin.sum_univ_four, rosenChristoffel, waveCovector, waveVector, axisTwo, axisThree] <;>
      ring


theorem riemann_rosenWave_tidal (hP : IsWaveProfile R P p r) (hQ : IsWaveProfile R Q q s)
    (hx : x ∈ waveSlab R) :
    riemann (rosenWave P Q) 2 0 2 0 x = r (x 0 - x 1) := by
  have hpd : ∀ e i b c, pd e (christoffel (rosenWave P Q) i b c) x = _ := fun e i b c =>
    (pd_congr (isOpen_waveSlab R) (fun y hy => christoffel_rosenWave hP hQ hy i b c) hx e).trans
      (pd_phaseFun (hasDerivAt_rosenChristoffel hP hQ hx i b c) e)
  simp only [riemann, hpd, christoffel_rosenWave hP hQ hx]
  simp [Fin.sum_univ_four, rosenChristoffel, waveCovector, waveVector, axisTwo, axisThree]
  ring

theorem rosenWave_isMetricOn (hP : IsWaveProfile R P p r) (hQ : IsWaveProfile R Q q s) :
    IsMetricOn (rosenWave P Q) (waveSlab R) where
  isOpen := isOpen_waveSlab R
  smooth b c := by
    simp only [rosenWave_apply]
    exact contDiffOn_const.add
      ((((hP.smooth.comp contDiff_wavePhase.contDiffOn fun _ h => h).pow 2).mul
        contDiffOn_const).add
      (((hQ.smooth.comp contDiff_wavePhase.contDiffOn fun _ h => h).pow 2).mul contDiffOn_const))
  symm y _ := Matrix.diagonal_transpose _
  det_ne_zero y hy := by
    simp [rosenWave, Matrix.det_diagonal, Fin.prod_univ_four, hP.ne_zero _ hy, hQ.ne_zero _ hy]

theorem rosenWave_isLorentzianAt (hP : IsWaveProfile R P p r) (hQ : IsWaveProfile R Q q s)
    (hx : x ∈ waveSlab R) : IsLorentzianAt (rosenWave P Q) x := by
  have h1 := hP.ne_zero _ hx
  have h2 := hQ.ne_zero _ hx
  refine ⟨Matrix.diagonal ![1, 1, (P (x 0 - x 1))⁻¹, (Q (x 0 - x 1))⁻¹], ?_, ?_⟩
  · simp [Matrix.det_diagonal, Fin.prod_univ_four, h1, h2]
  · rw [Matrix.diagonal_transpose, rosenWave, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal, eta]
    congr 1
    ext i
    fin_cases i <;> simp <;> field_simp

def crossingRay : Coordinates := ![1 / 2, -1 / 2, 0, 0]

theorem covDeriv_crossingRay (hP : IsWaveProfile R P p r) (hQ : IsWaveProfile R Q q s)
    (hx : x ∈ waveSlab R) (a b : Fin 4) :
    covDeriv (rosenWave P Q) (fun _ => crossingRay) a b x =
      p (x 0 - x 1) * (axisTwo a * axisTwo b) + q (x 0 - x 1) * (axisThree a * axisThree b) := by
  simp only [covDeriv, pd_const, christoffel_rosenWave hP hQ hx, Fin.sum_univ_four, zero_add]
  fin_cases a <;> fin_cases b <;>
    simp [rosenChristoffel, crossingRay, waveCovector, waveVector, axisTwo, axisThree] <;> ring

theorem fieldExpansion_crossingRay (hP : IsWaveProfile R P p r)
    (hQ : IsWaveProfile R Q q s) (hx : x ∈ waveSlab R) :
    fieldExpansion (rosenWave P Q) (fun _ => crossingRay) x =
      p (x 0 - x 1) + q (x 0 - x 1) := by
  simp [fieldExpansion, covDeriv_crossingRay hP hQ hx, Fin.sum_univ_four, axisTwo, axisThree]

def crossingBeam (hP : IsWaveProfile R P p r) (hQ : IsWaveProfile R Q q s) (hR : 0 < R)
    (hp : p 0 = 0) (hq : q 0 = 0) :
    LightBeam (rosenWave P Q) (waveSlab R) 0 crossingRay where
  domain := waveSlab R
  field _ := crossingRay
  isOpen := isOpen_waveSlab R
  subset := subset_rfl
  mem := by simp [waveSlab, hR]
  smooth _ := contDiffOn_const
  null y _ := by
    simp [quad, rosenWave, crossingRay, dotProduct, Matrix.mulVec, Fin.sum_univ_four,
      Matrix.diagonal]
    norm_num
  geodesic y hy a := by
    simp only [covDeriv_crossingRay hP hQ hy, Fin.sum_univ_four]
    simp [crossingRay, axisTwo, axisThree]
  direction := rfl
  expansion_zero := by
    rw [fieldExpansion_crossingRay hP hQ (by simp [waveSlab, hR])]
    simp [hp, hq]
  gradient_zero := by
    have h0 : (0 : Coordinates) ∈ waveSlab R := by simp [waveSlab, hR]
    simp [gradientTraceSq, covDeriv_crossingRay hP hQ h0, hp, hq]

def crossingHorizon (hP : IsWaveProfile R P p r) (hQ : IsWaveProfile R Q q s) (hR : 0 < R)
    (hp : p 0 = 0) (hq : q 0 = 0) : (crossingBeam hP hQ hR hp hq).Horizon where
  δ := R
  path l := l • crossingRay
  area l := P l * Q l / (P 0 * Q 0)
  pos := hR
  start := zero_smul ℝ _
  stays l hl := by
    have h : (l • crossingRay) 0 - (l • crossingRay) 1 = l := by simp [crossingRay]; ring
    change (l • crossingRay) 0 - (l • crossingRay) 1 ∈ Ioo (-R) R
    rwa [h]
  path_deriv l _ := ((hasDerivAt_id l).smul_const crossingRay).congr_deriv (one_smul ℝ _)
  area_zero := div_self (mul_ne_zero (hP.ne_zero 0 (by simp [hR])) (hQ.ne_zero 0 (by simp [hR])))
  area_deriv l hl := by
    have h : (l • crossingRay) 0 - (l • crossingRay) 1 = l := by simp [crossingRay]; ring
    have hy : l • crossingRay ∈ waveSlab R := by
      change (l • crossingRay) 0 - (l • crossingRay) 1 ∈ Ioo (-R) R
      rwa [h]
    refine (((hP.deriv_one l hl).mul (hQ.deriv_one l hl)).div_const (P 0 * Q 0)).congr_deriv ?_
    change _ = fieldExpansion (rosenWave P Q) (fun _ => crossingRay) (l • crossingRay) * _
    rw [fieldExpansion_crossingRay hP hQ hy, h]
    ring

def bendRate : ℝ := √2 / 2

theorem bendRate_sq : bendRate ^ 2 = 1 / 2 := by
  rw [bendRate, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem bendRate_pos : 0 < bendRate := by
  rw [bendRate]
  positivity

theorem bendRate_lt_one : bendRate < 1 := by
  nlinarith [bendRate_sq, bendRate_pos]

def calmSize (N u : ℝ) : ℝ :=
  Real.cos (bendRate * u) -
    (Real.cos ((2 * N + bendRate) * u) / (2 * N + bendRate) ^ 2 +
      Real.cos ((2 * N - bendRate) * u) / (2 * N - bendRate) ^ 2) / 4

def calmSizeDeriv (N u : ℝ) : ℝ :=
  -(bendRate * Real.sin (bendRate * u)) +
    (Real.sin ((2 * N + bendRate) * u) / (2 * N + bendRate) +
      Real.sin ((2 * N - bendRate) * u) / (2 * N - bendRate)) / 4

theorem hasDerivAt_cos_mul (m u : ℝ) :
    HasDerivAt (fun u => Real.cos (m * u)) (-(m * Real.sin (m * u))) u :=
  (((hasDerivAt_id u).const_mul m).cos).congr_deriv (by simp; ring)

theorem hasDerivAt_sin_mul (m u : ℝ) :
    HasDerivAt (fun u => Real.sin (m * u)) (m * Real.cos (m * u)) u :=
  (((hasDerivAt_id u).const_mul m).sin).congr_deriv (by simp; ring)

variable {N u : ℝ}

theorem hasDerivAt_calmSize (hN : 1 ≤ N) (u : ℝ) :
    HasDerivAt (calmSize N) (calmSizeDeriv N u) u := by
  have h1 : 2 * N + bendRate ≠ 0 := by linarith [bendRate_pos]
  have h2 : 2 * N - bendRate ≠ 0 := by linarith [bendRate_lt_one]
  refine ((hasDerivAt_cos_mul bendRate u).sub
    ((((hasDerivAt_cos_mul (2 * N + bendRate) u).div_const _).add
      ((hasDerivAt_cos_mul (2 * N - bendRate) u).div_const _)).div_const 4)).congr_deriv ?_
  rw [calmSizeDeriv]
  field_simp
  ring

theorem hasDerivAt_calmSizeDeriv (hN : 1 ≤ N) (u : ℝ) :
    HasDerivAt (calmSizeDeriv N) (-(Real.sin (N * u) ^ 2 * Real.cos (bendRate * u))) u := by
  have h1 : 2 * N + bendRate ≠ 0 := by linarith [bendRate_pos]
  have h2 : 2 * N - bendRate ≠ 0 := by linarith [bendRate_lt_one]
  refine (((hasDerivAt_sin_mul bendRate u).const_mul bendRate).neg.add
    ((((hasDerivAt_sin_mul (2 * N + bendRate) u).div_const _).add
      ((hasDerivAt_sin_mul (2 * N - bendRate) u).div_const _)).div_const 4)).congr_deriv ?_
  have h3 : Real.cos ((2 * N + bendRate) * u) + Real.cos ((2 * N - bendRate) * u) =
      2 * Real.cos (2 * (N * u)) * Real.cos (bendRate * u) := by
    rw [show (2 * N + bendRate) * u = 2 * (N * u) + bendRate * u by ring,
      show (2 * N - bendRate) * u = 2 * (N * u) - bendRate * u by ring, Real.cos_add, Real.cos_sub]
    ring
  have h4 : bendRate * (bendRate * Real.cos (bendRate * u)) = 1 / 2 * Real.cos (bendRate * u) := by
    rw [← bendRate_sq]
    ring
  rw [mul_div_cancel_left₀ _ h1, mul_div_cancel_left₀ _ h2, h3, h4, Real.cos_two_mul,
    Real.cos_sq']
  ring

theorem contDiff_calmSize (N : ℝ) : ContDiff ℝ ∞ (calmSize N) := by
  have h : ∀ m : ℝ, ContDiff ℝ ∞ fun u : ℝ => Real.cos (m * u) := fun m =>
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  exact (h _).sub ((((h _).div_const _).add ((h _).div_const _)).div_const _)

theorem abs_calmSize_sub_le (hN : 2 ≤ N) (u : ℝ) :
    |calmSize N u - Real.cos (bendRate * u)| ≤ 1 / (2 * N ^ 2) := by
  have h : ∀ m : ℝ, N ≤ m → |Real.cos (m * u) / m ^ 2| ≤ 1 / N ^ 2 := fun m hm => by
    rw [abs_div, abs_of_nonneg (sq_nonneg m)]
    exact div_le_div₀ zero_le_one (Real.abs_cos_le_one _) (by positivity)
      (pow_le_pow_left₀ (by linarith) hm 2)
  have h1 := h (2 * N + bendRate) (by linarith [bendRate_pos])
  have h2 := h (2 * N - bendRate) (by linarith [bendRate_lt_one])
  rw [calmSize, show ∀ a b : ℝ, a - b / 4 - a = -(b / 4) by intros; ring, abs_neg, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 4), show 1 / (2 * N ^ 2) = (1 / N ^ 2 + 1 / N ^ 2) / 4 by
      field_simp; norm_num]
  gcongr
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

theorem one_div_two_mul_sq_le (hN : 2 ≤ N) : 1 / (2 * N ^ 2) ≤ 1 / 8 := by
  apply one_div_le_one_div_of_le (by norm_num)
  nlinarith

theorem le_cos_bendRate (hu : u ∈ Ioo (-(3 / 2)) (3 / 2)) : 7 / 16 ≤ Real.cos (bendRate * u) := by
  have h := Real.one_sub_sq_div_two_le_cos (x := bendRate * u)
  have h1 : u ^ 2 ≤ 9 / 4 := by nlinarith [hu.1, hu.2]
  rw [mul_pow, bendRate_sq] at h
  linarith

theorem le_calmSize (hN : 2 ≤ N) (hu : u ∈ Ioo (-(3 / 2)) (3 / 2)) : 1 / 4 ≤ calmSize N u := by
  have h := (abs_le.mp (abs_calmSize_sub_le hN u)).1
  linarith [le_cos_bendRate hu, one_div_two_mul_sq_le hN]

def tiltFactor (N u : ℝ) : ℝ := √(Real.cos (bendRate * u) / calmSize N u)

def tiltRate (N u : ℝ) : ℝ := Real.sin (N * u) * tiltFactor N u

def tiltAngle (N u : ℝ) : ℝ := ∫ s in (0 : ℝ)..u, tiltRate N s

theorem calmSize_mul_tiltRate_sq (hN : 2 ≤ N) (hu : u ∈ Ioo (-(3 / 2)) (3 / 2)) :
    calmSize N u * tiltRate N u ^ 2 = Real.sin (N * u) ^ 2 * Real.cos (bendRate * u) := by
  have h := le_calmSize hN hu
  rw [tiltRate, tiltFactor, mul_pow, Real.sq_sqrt
    (div_nonneg (by linarith [le_cos_bendRate hu]) (by linarith)), mul_left_comm,
    mul_div_cancel₀ _ (by linarith : calmSize N u ≠ 0)]

theorem contDiffOn_tiltFactor (hN : 2 ≤ N) :
    ContDiffOn ℝ ∞ (tiltFactor N) (Ioo (-(3 / 2)) (3 / 2)) := by
  refine ContDiffOn.sqrt ((Real.contDiff_cos.comp
    (contDiff_const.mul contDiff_id)).contDiffOn.div (contDiff_calmSize N).contDiffOn
      fun u hu => ?_) fun u hu => ?_
  · linarith [le_calmSize hN hu]
  · exact (div_pos (by linarith [le_cos_bendRate hu]) (by linarith [le_calmSize hN hu])).ne'

theorem contDiffOn_tiltRate (hN : 2 ≤ N) :
    ContDiffOn ℝ ∞ (tiltRate N) (Ioo (-(3 / 2)) (3 / 2)) :=
  (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).contDiffOn.mul
    (contDiffOn_tiltFactor hN)

theorem hasDerivAt_tiltRate (hN : 2 ≤ N) (hu : u ∈ Ioo (-(3 / 2)) (3 / 2)) :
    HasDerivAt (tiltRate N) (deriv (tiltRate N) u) u :=
  (((contDiffOn_tiltRate hN).differentiableOn (by simp)).differentiableAt
    (isOpen_Ioo.mem_nhds hu)).hasDerivAt

theorem uIcc_subset_slab (hu : u ∈ Ioo (-(3 / 2) : ℝ) (3 / 2)) :
    uIcc 0 u ⊆ Ioo (-(3 / 2)) (3 / 2) :=
  ordConnected_Ioo.uIcc_subset (by norm_num) hu

theorem intervalIntegrable_tiltRate (hN : 2 ≤ N) (hu : u ∈ Ioo (-(3 / 2)) (3 / 2)) :
    IntervalIntegrable (tiltRate N) volume 0 u :=
  ((contDiffOn_tiltRate hN).continuousOn.mono (uIcc_subset_slab hu)).intervalIntegrable

theorem hasDerivAt_tiltAngle (hN : 2 ≤ N) (hu : u ∈ Ioo (-(3 / 2)) (3 / 2)) :
    HasDerivAt (tiltAngle N) (tiltRate N u) u :=
  intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_tiltRate hN hu)
    ((contDiffOn_tiltRate hN).continuousOn.stronglyMeasurableAtFilter isOpen_Ioo u hu)
    (hasDerivAt_tiltRate hN hu).continuousAt

theorem contDiffOn_tiltAngle (hN : 2 ≤ N) :
    ContDiffOn ℝ ∞ (tiltAngle N) (Ioo (-(3 / 2)) (3 / 2)) := by
  rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo]
  exact ⟨fun u hu => (hasDerivAt_tiltAngle hN hu).differentiableAt.differentiableWithinAt,
    (contDiffOn_tiltRate hN).congr fun u hu => (hasDerivAt_tiltAngle hN hu).deriv⟩

def waveSize (N σ u : ℝ) : ℝ := calmSize N u * Real.exp (σ * tiltAngle N u)

def waveBend (N σ u : ℝ) : ℝ := calmSizeDeriv N u / calmSize N u + σ * tiltRate N u

def waveTide (N σ u : ℝ) : ℝ :=
  -(σ * (2 * (calmSizeDeriv N u / calmSize N u) * tiltRate N u + deriv (tiltRate N) u))

theorem waveSize_isWaveProfile (hN : 2 ≤ N) {σ : ℝ} (hσ : σ ^ 2 = 1) :
    IsWaveProfile (3 / 2) (waveSize N σ) (waveBend N σ) (waveTide N σ) where
  deriv_one u hu := by
    have h : calmSize N u ≠ 0 := by linarith [le_calmSize hN hu]
    refine ((hasDerivAt_calmSize (by linarith) u).mul
      ((hasDerivAt_tiltAngle hN hu).const_mul σ).exp).congr_deriv ?_
    rw [waveBend, waveSize]
    field_simp
  deriv_two u hu := by
    have h : calmSize N u ≠ 0 := by linarith [le_calmSize hN hu]
    refine (((hasDerivAt_calmSizeDeriv (by linarith) u).div
      (hasDerivAt_calmSize (by linarith) u) h).add
      ((hasDerivAt_tiltRate hN hu).const_mul σ)).congr_deriv ?_
    rw [← calmSize_mul_tiltRate_sq hN hu, waveTide, waveBend]
    field_simp
    linear_combination (calmSize N u ^ 2 * tiltRate N u ^ 2) * hσ
  ne_zero u hu := mul_ne_zero (by linarith [le_calmSize hN hu]) (Real.exp_ne_zero _)
  smooth := (contDiff_calmSize N).contDiffOn.mul
    (contDiffOn_const.mul (contDiffOn_tiltAngle hN)).exp

theorem waveTide_add (N u : ℝ) : waveTide N 1 u + waveTide N (-1) u = 0 := by
  rw [waveTide, waveTide]
  ring

theorem waveBend_zero (N σ : ℝ) : waveBend N σ 0 = 0 := by
  simp [waveBend, calmSizeDeriv, tiltRate]

theorem waveSize_zero (N σ : ℝ) : waveSize N σ 0 = calmSize N 0 := by
  simp [waveSize, tiltAngle]

theorem waveSize_mul (N u : ℝ) : waveSize N 1 u * waveSize N (-1) u = calmSize N u ^ 2 := by
  rw [waveSize, waveSize, mul_mul_mul_comm, ← Real.exp_add]
  simp [pow_two]

def dustSize (u : ℝ) : ℝ := Real.cos (bendRate * u)

def dustBend (u : ℝ) : ℝ := -(bendRate * Real.sin (bendRate * u) / dustSize u)

theorem dustSize_ne_zero (hu : u ∈ Ioo (-(3 / 2)) (3 / 2)) : dustSize u ≠ 0 := by
  rw [dustSize]
  linarith [le_cos_bendRate hu]

theorem dustSize_isWaveProfile :
    IsWaveProfile (3 / 2) dustSize dustBend (fun _ => 1 / 2) where
  deriv_one u hu := (hasDerivAt_cos_mul bendRate u).congr_deriv (by
    have h := dustSize_ne_zero hu
    rw [dustBend]
    field_simp)
  deriv_two u hu := by
    have h := dustSize_ne_zero hu
    refine (((hasDerivAt_sin_mul bendRate u).const_mul bendRate).div
      (hasDerivAt_cos_mul bendRate u) h).neg.congr_deriv ?_
    rw [dustBend, ← bendRate_sq]
    simp only [dustSize] at h ⊢
    field_simp
    ring
  ne_zero _ := dustSize_ne_zero
  smooth := (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).contDiffOn

theorem abs_tiltFactor_sub_one_le (hN : 2 ≤ N) (hu : u ∈ Ioo (-(3 / 2)) (3 / 2)) :
    |tiltFactor N u - 1| ≤ 2 / N ^ 2 := by
  have h1 := le_calmSize hN hu
  have h2 := abs_calmSize_sub_le hN u
  have h3 := le_cos_bendRate hu
  have hr : 0 ≤ Real.cos (bendRate * u) / calmSize N u := div_nonneg (by linarith) (by linarith)
  have h4 : |√(Real.cos (bendRate * u) / calmSize N u) - 1| ≤
      |Real.cos (bendRate * u) / calmSize N u - 1| := by
    have h5 := Real.sqrt_nonneg (Real.cos (bendRate * u) / calmSize N u)
    have h6 : Real.cos (bendRate * u) / calmSize N u - 1 =
        (√(Real.cos (bendRate * u) / calmSize N u) - 1) *
          (√(Real.cos (bendRate * u) / calmSize N u) + 1) := by
      nth_rw 1 [← Real.sq_sqrt hr]
      ring
    rw [h6, abs_mul]
    exact le_mul_of_one_le_right (abs_nonneg _) (by rw [abs_of_nonneg] <;> linarith)
  rw [tiltFactor]
  refine h4.trans ?_
  rw [div_sub_one (by linarith), abs_div, abs_of_pos (by linarith : 0 < calmSize N u), abs_sub_comm,
    div_le_iff₀ (by linarith)]
  refine h2.trans ?_
  calc 1 / (2 * N ^ 2) = 2 / N ^ 2 * (1 / 4) := by field_simp; norm_num
    _ ≤ 2 / N ^ 2 * calmSize N u := by gcongr

theorem abs_tiltAngle_le (hN : 2 ≤ N) (hu : u ∈ Ioo (-(3 / 2)) (3 / 2)) :
    |tiltAngle N u| ≤ 5 / N := by
  have hN0 : 0 < N := by linarith
  have hsin : IntervalIntegrable (fun s => Real.sin (N * s)) volume 0 u :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hsplit : tiltAngle N u = (∫ s in (0 : ℝ)..u, (tiltRate N s - Real.sin (N * s))) +
      ∫ s in (0 : ℝ)..u, Real.sin (N * s) := by
    rw [intervalIntegral.integral_sub (intervalIntegrable_tiltRate hN hu) hsin, sub_add_cancel]
    rfl
  have h1 : |∫ s in (0 : ℝ)..u, (tiltRate N s - Real.sin (N * s))| ≤ 2 / N ^ 2 * |u - 0| := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    have hs' := uIcc_subset_slab hu (uIoc_subset_uIcc hs)
    rw [tiltRate, show ∀ a b : ℝ, a * b - a = a * (b - 1) by intros; ring, Real.norm_eq_abs,
      abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans
      (abs_tiltFactor_sub_one_le hN hs')
  have h2 : |∫ s in (0 : ℝ)..u, Real.sin (N * s)| ≤ 2 / N := by
    rw [intervalIntegral.integral_comp_mul_left (fun s => Real.sin s) hN0.ne', integral_sin,
      smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hN0), div_eq_inv_mul]
    gcongr
    refine (abs_sub (Real.cos (N * 0)) (Real.cos (N * u))).trans ?_
    linarith [Real.abs_cos_le_one (N * 0), Real.abs_cos_le_one (N * u)]
  have h3 : |u - 0| ≤ 3 / 2 := by
    rw [sub_zero, abs_le]
    exact ⟨hu.1.le, hu.2.le⟩
  have h4 : 2 / N ^ 2 * |u - 0| ≤ 3 / N := by
    calc 2 / N ^ 2 * |u - 0| ≤ 2 / N ^ 2 * (3 / 2) := by gcongr
      _ = 3 / N * (1 / N) := by field_simp
      _ ≤ 3 / N * 1 := by
        gcongr
        rw [div_le_one hN0]
        linarith
      _ = 3 / N := mul_one _
  rw [hsplit]
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ 3 / N + 2 / N := add_le_add (h1.trans h4) h2
    _ = 5 / N := by ring

theorem abs_calmSize_sq_sub_le (hN : 2 ≤ N) (u : ℝ) :
    |calmSize N u ^ 2 - dustSize u ^ 2| ≤ 17 / 16 / N ^ 2 := by
  have h1 := abs_calmSize_sub_le hN u
  have h2 := h1.trans (one_div_two_mul_sq_le hN)
  have h3 : |calmSize N u + dustSize u| ≤ 17 / 8 := by
    have h4 := Real.neg_one_le_cos (bendRate * u)
    have h5 := Real.cos_le_one (bendRate * u)
    rw [abs_le] at h2 ⊢
    rw [dustSize]
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  rw [show calmSize N u ^ 2 - dustSize u ^ 2 =
    (calmSize N u - dustSize u) * (calmSize N u + dustSize u) by ring, abs_mul]
  calc _ ≤ 1 / (2 * N ^ 2) * (17 / 8) := mul_le_mul h1 h3 (abs_nonneg _) (by positivity)
    _ = 17 / 16 / N ^ 2 := by field_simp; norm_num

theorem dustSize_sq_le_one (u : ℝ) : dustSize u ^ 2 ≤ 1 := Real.cos_sq_le_one _

def areaKept (N u : ℝ) : ℝ := calmSize N u ^ 2 / calmSize N 0 ^ 2

theorem abs_areaKept_sub_le (hN : 2 ≤ N) (u : ℝ) :
    |areaKept N u - dustSize u ^ 2| ≤ 3 / N ^ 2 := by
  have h0 : dustSize 0 = 1 := by simp [dustSize]
  have h1 := abs_calmSize_sq_sub_le hN u
  have h2 := abs_calmSize_sq_sub_le hN 0
  have h3 : 17 / 16 / N ^ 2 ≤ 17 / 64 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  rw [h0] at h2
  have h4 : 47 / 64 ≤ calmSize N 0 ^ 2 := by linarith [(abs_le.mp h2).1]
  have h5 : 0 < calmSize N 0 ^ 2 := by linarith
  rw [areaKept, div_sub' h5.ne', abs_div, abs_of_pos h5, div_le_iff₀ h5]
  have h6 : calmSize N u ^ 2 - calmSize N 0 ^ 2 * dustSize u ^ 2 =
      (calmSize N u ^ 2 - dustSize u ^ 2) -
        dustSize u ^ 2 * (calmSize N 0 ^ 2 - 1 ^ 2) := by ring
  rw [h6]
  have h7 : |dustSize u ^ 2 * (calmSize N 0 ^ 2 - 1 ^ 2)| ≤ 17 / 16 / N ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (dustSize u))]
    exact (mul_le_of_le_one_left (abs_nonneg _) (dustSize_sq_le_one u)).trans h2
  calc _ ≤ _ := abs_sub _ _
    _ ≤ 17 / 16 / N ^ 2 + 17 / 16 / N ^ 2 := add_le_add h1 h7
    _ ≤ 3 / N ^ 2 * (47 / 64) := by
      rw [← add_div, div_mul_eq_mul_div]
      gcongr
      norm_num
    _ ≤ _ := by gcongr

theorem abs_waveSize_sq_sub_le (hN : 10 ≤ N) {σ : ℝ} (hσ : |σ| ≤ 1)
    (hu : u ∈ Ioo (-(3 / 2)) (3 / 2)) :
    |waveSize N σ u ^ 2 - dustSize u ^ 2| ≤ 24 / N := by
  have hN0 : 0 < N := by linarith
  have h1 := abs_calmSize_sq_sub_le (by linarith : 2 ≤ N) u
  have h2 : |2 * (σ * tiltAngle N u)| ≤ 10 / N := by
    rw [abs_mul, abs_mul, abs_two]
    calc _ ≤ 2 * (1 * (5 / N)) := by
          gcongr
          exact abs_tiltAngle_le (by linarith) hu
      _ = 10 / N := by ring
  have h3 : 10 / N ≤ 1 := (div_le_one hN0).mpr hN
  have h4 := Real.abs_exp_sub_one_le (h2.trans h3)
  have h5 : Real.exp (2 * (σ * tiltAngle N u)) ≤ 3 := by linarith [(abs_le.mp h4).2, h2.trans h3]
  have h6 : waveSize N σ u ^ 2 - dustSize u ^ 2 =
      (calmSize N u ^ 2 - dustSize u ^ 2) * Real.exp (2 * (σ * tiltAngle N u)) +
        dustSize u ^ 2 * (Real.exp (2 * (σ * tiltAngle N u)) - 1) := by
    rw [waveSize, mul_pow, ← Real.exp_natCast_mul]
    push_cast
    ring
  rw [h6]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (sq_nonneg (dustSize u))]
  calc _ ≤ 17 / 16 / N ^ 2 * 3 + 1 * (2 * (10 / N)) := by
        gcongr
        · exact dustSize_sq_le_one u
        · exact h4.trans (by gcongr)
    _ ≤ 24 / N := by
      rw [pow_two]
      field_simp
      nlinarith

def emptyWave (n : ℕ) : Coordinates → Matrix (Fin 4) (Fin 4) ℝ :=
  rosenWave (waveSize (n + 2) 1) (waveSize (n + 2) (-1))

def dustWave : Coordinates → Matrix (Fin 4) (Fin 4) ℝ := rosenWave dustSize dustSize

theorem two_le_frequency (n : ℕ) : (2 : ℝ) ≤ n + 2 := by linarith [n.cast_nonneg (α := ℝ)]

def emptyBeam (n : ℕ) : LightBeam (emptyWave n) (waveSlab (3 / 2)) 0 crossingRay :=
  crossingBeam (waveSize_isWaveProfile (two_le_frequency n) (one_pow 2))
    (waveSize_isWaveProfile (two_le_frequency n) neg_one_sq) (by norm_num)
    (waveBend_zero _ _) (waveBend_zero _ _)

def emptyHorizon (n : ℕ) : (emptyBeam n).Horizon :=
  crossingHorizon (waveSize_isWaveProfile (two_le_frequency n) (one_pow 2))
    (waveSize_isWaveProfile (two_le_frequency n) neg_one_sq) (by norm_num)
    (waveBend_zero _ _) (waveBend_zero _ _)

theorem dustBend_zero : dustBend 0 = 0 := by
  simp [dustBend]

def dustBeam : LightBeam dustWave (waveSlab (3 / 2)) 0 crossingRay :=
  crossingBeam dustSize_isWaveProfile dustSize_isWaveProfile (by norm_num) dustBend_zero
    dustBend_zero

def dustHorizon : dustBeam.Horizon :=
  crossingHorizon dustSize_isWaveProfile dustSize_isWaveProfile (by norm_num) dustBend_zero
    dustBend_zero

theorem emptyHorizon_loss (n : ℕ) (l : ℝ) :
    (emptyHorizon n).area 0 - (emptyHorizon n).area l = 1 - areaKept (n + 2) l := by
  rw [(emptyHorizon n).area_zero]
  change 1 - waveSize _ _ _ * waveSize _ _ _ / (waveSize _ _ _ * waveSize _ _ _) = _
  rw [waveSize_mul, waveSize_mul, areaKept]

theorem dustHorizon_loss (l : ℝ) :
    dustHorizon.area 0 - dustHorizon.area l = Real.sin (√2 / 2 * l) ^ 2 := by
  rw [dustHorizon.area_zero]
  change 1 - dustSize _ * dustSize _ / (dustSize _ * dustSize _) = _
  rw [dustSize, dustSize, bendRate, mul_zero, Real.cos_zero, Real.sin_sq]
  ring

theorem areaKept_neg (N u : ℝ) : areaKept N (-u) = areaKept N u := by
  simp only [areaKept, calmSize, mul_neg, Real.cos_neg]

theorem emptyWave_isMetricOn (n : ℕ) : IsMetricOn (emptyWave n) (waveSlab (3 / 2)) :=
  rosenWave_isMetricOn (waveSize_isWaveProfile (two_le_frequency n) (one_pow 2))
    (waveSize_isWaveProfile (two_le_frequency n) neg_one_sq)

theorem dustWave_isMetricOn : IsMetricOn dustWave (waveSlab (3 / 2)) :=
  rosenWave_isMetricOn dustSize_isWaveProfile dustSize_isWaveProfile

theorem nullDust_zero : nullDust 0 = 0 := by
  ext b c
  simp [nullDust]

theorem ricciMatrix_emptyWave (n : ℕ) {y : Coordinates} (hy : y ∈ waveSlab (3 / 2)) :
    ricciMatrix (emptyWave n) y = 0 := by
  rw [emptyWave,
    ricciMatrix_rosenWave (waveSize_isWaveProfile (two_le_frequency n) (one_pow 2))
    (waveSize_isWaveProfile (two_le_frequency n) neg_one_sq) hy, waveTide_add, nullDust_zero]

theorem ricciMatrix_dustWave {y : Coordinates} (hy : y ∈ waveSlab (3 / 2)) :
    ricciMatrix dustWave y = nullDust 1 := by
  rw [dustWave, ricciMatrix_rosenWave dustSize_isWaveProfile dustSize_isWaveProfile hy]
  norm_num

theorem scalarCurvature_dustWave {y : Coordinates} (hy : y ∈ waveSlab (3 / 2)) :
    scalarCurvature dustWave y = 0 := by
  have h0 := dustSize_isWaveProfile.ne_zero _ hy
  have hr : ∀ b d, ricci dustWave b d y = nullDust 1 b d := fun b d => by
    rw [← ricciMatrix_dustWave hy, ricciMatrix, Matrix.of_apply]
  simp only [scalarCurvature, hr]
  rw [dustWave, rosenWave_inv h0 h0]
  simp [Fin.sum_univ_four, nullDust, waveCovector, Matrix.diagonal]

theorem emptyWave_isLorentzianAt (n : ℕ) {y : Coordinates} (hy : y ∈ waveSlab (3 / 2)) :
    IsLorentzianAt (emptyWave n) y :=
  rosenWave_isLorentzianAt (waveSize_isWaveProfile (two_le_frequency n) (one_pow 2))
    (waveSize_isWaveProfile (two_le_frequency n) neg_one_sq) hy

theorem dustWave_isLorentzianAt {y : Coordinates} (hy : y ∈ waveSlab (3 / 2)) :
    IsLorentzianAt dustWave y :=
  rosenWave_isLorentzianAt dustSize_isWaveProfile dustSize_isWaveProfile hy

theorem zero_mem_waveSlab : (0 : Coordinates) ∈ waveSlab (3 / 2) := by
  simp [waveSlab]

theorem deriv_tiltRate_zero (hN : 2 ≤ N) : deriv (tiltRate N) 0 = N * tiltFactor N 0 := by
  have h0 : (0 : ℝ) ∈ Ioo (-(3 / 2) : ℝ) (3 / 2) := by norm_num
  have h1 := (((contDiffOn_tiltFactor hN).differentiableOn (by simp)).differentiableAt
    (isOpen_Ioo.mem_nhds h0)).hasDerivAt
  have h2 := ((hasDerivAt_sin_mul N 0).mul h1).deriv
  simp only [mul_zero, Real.cos_zero, mul_one, Real.sin_zero, zero_mul, add_zero] at h2
  exact h2

theorem one_le_tiltFactor_zero (hN : 2 ≤ N) : 1 ≤ tiltFactor N 0 := by
  have hA := le_calmSize hN (u := 0) (by norm_num)
  have hA1 : calmSize N 0 ≤ 1 := by
    have h1 : 0 ≤ 1 / (2 * N + bendRate) ^ 2 := by positivity
    have h2 : 0 ≤ 1 / (2 * N - bendRate) ^ 2 := by positivity
    simp only [calmSize, mul_zero, Real.cos_zero]
    linarith
  rw [tiltFactor, mul_zero, Real.cos_zero, Real.one_le_sqrt, le_div_iff₀ (by linarith)]
  linarith

theorem emptyWave_tidal (n : ℕ) : (n : ℝ) + 2 ≤ |riemann (emptyWave n) 2 0 2 0 0| := by
  have hN := two_le_frequency n
  have h1 := one_le_tiltFactor_zero hN
  have h2 : riemann (emptyWave n) 2 0 2 0 0 = -((n + 2) * tiltFactor (n + 2) 0) := by
    rw [emptyWave, riemann_rosenWave_tidal (waveSize_isWaveProfile hN (one_pow 2))
      (waveSize_isWaveProfile hN neg_one_sq) zero_mem_waveSlab]
    simp only [Pi.zero_apply, sub_zero, waveTide, deriv_tiltRate_zero hN]
    simp [tiltRate]
  rw [h2, abs_neg, abs_of_nonneg (mul_nonneg (by linarith) (by linarith))]
  exact le_mul_of_one_le_right (by linarith) h1

theorem dustWave_clausius {ħ G κ : ℝ} (hħ : 0 < ħ) (hG : 0 < G) (hκ : 0 < κ) :
    (fun ε => heatFlux κ (fun l => quad (nullDust (1 / (8 * Real.pi * G)))
        (dustBeam.field (dustHorizon.path l)) (dustBeam.field (dustHorizon.path l))) ε -
      unruhTemperature ħ κ * (1 / (4 * G * ħ) *
        (dustHorizon.area 0 - dustHorizon.area (-ε)))) =o[𝓝[>] 0] fun ε => ε ^ 2 := by
  refine clausius_on_light_beam_of_einstein_equation (Λ := 0)
    (T := fun _ => nullDust (1 / (8 * Real.pi * G))) dustWave_isMetricOn
    (fun _ _ => contDiffOn_const) hħ hG hκ ?_ dustBeam dustHorizon
  rw [ricciMatrix_dustWave zero_mem_waveSlab, scalarCurvature_dustWave zero_mem_waveSlab]
  ext b c
  simp only [nullDust, zero_div, zero_smul, sub_zero, add_zero, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul]
  field_simp

theorem emptyHorizon_loss_isLittleO (n : ℕ) :
    (fun l => (emptyHorizon n).area 0 - (emptyHorizon n).area l) =o[𝓝 0] fun l => l ^ 2 := by
  have hR := ricciMatrix_emptyWave n zero_mem_waveSlab
  have hS : scalarCurvature (emptyWave n) 0 = 0 := by
    have hr : ∀ b d, ricci (emptyWave n) b d 0 = 0 := fun b d => by
      simpa [ricciMatrix] using congrFun (congrFun hR b) d
    simp [scalarCurvature, hr]
  have h := clausius_on_light_beam_of_einstein_equation (Λ := 0) (ħ := 1) (G := 1) (κ := 1)
    (T := fun _ => 0) (emptyWave_isMetricOn n) (fun _ _ => contDiffOn_const) one_pos one_pos
    one_pos (by rw [hR, hS]; simp) (emptyBeam n) (emptyHorizon n)
  have h1 : (fun ε => (emptyHorizon n).area 0 - (emptyHorizon n).area (-ε)) =o[𝓝[>] 0]
      fun ε => ε ^ 2 := by
    refine (h.const_mul_left (-(8 * Real.pi))).congr_left fun ε => ?_
    simp only [heatFlux, unruhTemperature, quad, Matrix.zero_mulVec, dotProduct_zero, mul_zero,
      intervalIntegral.integral_zero]
    field_simp
    ring
  have h2 := h1.comp_tendsto (tendsto_abs_nhdsNE_zero (G := ℝ))
  have h3 : insert (0 : ℝ) {0}ᶜ = univ := by
    ext y
    simp [em]
  rw [← nhdsWithin_univ, ← h3, Asymptotics.isLittleO_insert (by simp)]
  refine h2.congr (fun l => ?_) fun l => ?_
  · simp only [Function.comp_apply, emptyHorizon_loss, areaKept_neg]
    rcases abs_choice l with hl | hl <;> rw [hl]
    rw [areaKept_neg]
  · simp

theorem emptyWave_tendsto_dustWave (a b : Fin 4) :
    TendstoUniformlyOn (fun n y => emptyWave n y a b) (fun y => dustWave y a b) atTop
      (waveSlab (3 / 2)) := by
  have hlim : Tendsto (fun n : ℕ => 24 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  filter_upwards [hlim.eventually_lt_const hδ, eventually_ge_atTop 8] with n hn h8 y hy
  have h10 : (10 : ℝ) ≤ n + 2 := by
    have : (8 : ℝ) ≤ n := by exact_mod_cast h8
    linarith
  have h1 := abs_waveSize_sq_sub_le h10 (σ := 1) (by simp) hy
  have h2 := abs_waveSize_sq_sub_le h10 (σ := -1) (by simp) hy
  rw [Real.dist_eq, abs_sub_comm]
  refine lt_of_le_of_lt ?_ hn
  have h0 : (0 : ℝ) ≤ 24 / (n + 2) := by positivity
  simp only [emptyWave, dustWave, rosenWave]
  fin_cases a <;> fin_cases b <;>
    first
    | simpa [Matrix.diagonal] using h0
    | simpa [Matrix.diagonal] using h1
    | simpa [Matrix.diagonal] using h2

theorem vacuum_waves_cost_area_like_matter :
    (∀ n : ℕ, (∀ y ∈ waveSlab (3 / 2), IsLorentzianAt (emptyWave n) y ∧
        ricciMatrix (emptyWave n) y = 0) ∧
      (n : ℝ) + 2 ≤ |riemann (emptyWave n) 2 0 2 0 0| ∧
      (fun l => (emptyHorizon n).area 0 - (emptyHorizon n).area l) =o[𝓝 0] (fun l => l ^ 2) ∧
      ∀ l ∈ Icc (-1 : ℝ) 1, |((emptyHorizon n).area 0 - (emptyHorizon n).area l) -
        (dustHorizon.area 0 - dustHorizon.area l)| ≤ 3 / (n + 2) ^ 2) ∧
    (∀ y ∈ waveSlab (3 / 2), IsLorentzianAt dustWave y ∧ ricciMatrix dustWave y = nullDust 1) ∧
    quad (nullDust 1) crossingRay crossingRay = 1 ∧
    (∀ l ∈ Icc (-1 : ℝ) 1, dustHorizon.area 0 - dustHorizon.area l = Real.sin (√2 / 2 * l) ^ 2) ∧
    ∀ a b, TendstoUniformlyOn (fun n y => emptyWave n y a b) (fun y => dustWave y a b) atTop
      (waveSlab (3 / 2)) := by
  refine ⟨fun n => ⟨fun y hy => ⟨emptyWave_isLorentzianAt n hy, ricciMatrix_emptyWave n hy⟩,
    emptyWave_tidal n, emptyHorizon_loss_isLittleO n, fun l _ => ?_⟩,
    fun y hy => ⟨dustWave_isLorentzianAt hy, ricciMatrix_dustWave hy⟩, ?_,
    fun l _ => dustHorizon_loss l, emptyWave_tendsto_dustWave⟩
  · have h := abs_areaKept_sub_le (two_le_frequency n) l
    have h1 : dustSize l ^ 2 = 1 - Real.sin (√2 / 2 * l) ^ 2 := by
      rw [dustSize, bendRate, Real.cos_sq']
    rw [emptyHorizon_loss, dustHorizon_loss, abs_sub_comm]
    rw [h1] at h
    convert h using 2
    ring
  · simp [quad, nullDust, crossingRay, waveCovector, dotProduct, Matrix.mulVec,
      Fin.sum_univ_four]
    norm_num

end PhysProof.EinsteinFromClausius

assert_no_sorry PhysProof.EinsteinFromClausius.vacuum_waves_cost_area_like_matter
assert_pure_kernel PhysProof.EinsteinFromClausius.vacuum_waves_cost_area_like_matter
assert_no_sorry PhysProof.EinsteinFromClausius.dustWave_clausius
assert_pure_kernel PhysProof.EinsteinFromClausius.dustWave_clausius
