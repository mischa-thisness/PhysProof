import PhysProof.Physics.Quantum.Pauli
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FinCases
import PhysProof.Util.AssertPureKernel

/-! Dirac-cone Berry phase — The K-valley Dirac Hamiltonian cos θ σx + sin θ σy on a momentum circle, its single-valued upper-band spinor, Berry connection −1/2 and Berry phase −π. -/

namespace PhysProof.CondensedMatter.DiracBerryPhase

open Complex Matrix PhysProof.Quantum.Pauli

noncomputable def phase (θ : ℝ) : ℂ := exp (θ * I)

noncomputable def diracHamiltonian (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.cos θ : ℂ) • σX + (Real.sin θ : ℂ) • σY

theorem phase_eq (θ : ℝ) : phase θ = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I := by
  simp [phase, exp_mul_I, ofReal_cos, ofReal_sin]

theorem star_phase (θ : ℝ) : starRingEnd ℂ (phase θ) = phase (-θ) := by
  simp only [phase]
  rw [← exp_conj, map_mul, conj_ofReal, conj_I]
  congr 1; push_cast; ring

theorem phase_mul_star (θ : ℝ) : starRingEnd ℂ (phase θ) * phase θ = 1 := by
  rw [star_phase, phase, phase, ← exp_add]
  simp

theorem phase_add (a b : ℝ) : phase (a + b) = phase a * phase b := by
  simp only [phase, ofReal_add, add_mul, exp_add]

theorem phase_neg_mul (a : ℝ) : phase (-a) * phase a = 1 := by
  rw [← phase_add, neg_add_cancel]; simp [phase]

theorem phase_sum (s : Finset ℕ) (f : ℕ → ℝ) :
    phase (∑ j ∈ s, f j) = ∏ j ∈ s, phase (f j) := by
  simp only [phase, ofReal_sum, Finset.sum_mul, exp_sum]

theorem phase_nat_mul (n : ℕ) (x : ℝ) : phase (n * x) = phase x ^ n := by
  simp only [phase, ← exp_nat_mul]; push_cast; ring_nf

theorem phase_pi : phase Real.pi = -1 := by simp [phase]

theorem phase_two_pi_add (θ : ℝ) : phase (θ + 2 * Real.pi) = phase θ := by
  rw [phase_add]; simp [phase]

theorem phase_neg_two_pi : phase (-(2 * Real.pi)) = 1 := by
  rw [phase, ofReal_neg, neg_mul, exp_neg]; push_cast; simp

theorem diracHamiltonian_eq (θ : ℝ) :
    diracHamiltonian θ = !![0, starRingEnd ℂ (phase θ); phase θ, 0] := by
  rw [star_phase]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diracHamiltonian, σX, σY, phase_eq, Real.cos_neg, Real.sin_neg]

theorem diracHamiltonian_sq (θ : ℝ) : diracHamiltonian θ * diracHamiltonian θ = 1 := by
  rw [diracHamiltonian_eq]
  have hp := phase_mul_star θ
  have hp' : phase θ * starRingEnd ℂ (phase θ) = 1 := by rw [mul_comm]; exact hp
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hp, hp']

noncomputable def invSqrtTwo : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

theorem star_invSqrtTwo : starRingEnd ℂ invSqrtTwo = invSqrtTwo := by simp [invSqrtTwo]

theorem invSqrtTwo_mul_self : invSqrtTwo * invSqrtTwo = 1 / 2 := by
  rw [invSqrtTwo, ← ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  push_cast; ring

noncomputable def overlap (u v : Fin 2 → ℂ) : ℂ := ∑ i, star (u i) * v i

theorem overlap_eq_dotProduct (u v : Fin 2 → ℂ) : overlap u v = star u ⬝ᵥ v := rfl

theorem overlap_smul (c d : ℂ) (u v : Fin 2 → ℂ) :
    overlap (c • u) (d • v) = starRingEnd ℂ c * d * overlap u v := by
  simp only [overlap, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, RCLike.star_def, map_mul]
  ring

noncomputable def diracSpinor (θ : ℝ) : Fin 2 → ℂ := ![invSqrtTwo, invSqrtTwo * phase θ]

noncomputable def diracSpinorLower (θ : ℝ) : Fin 2 → ℂ :=
  ![invSqrtTwo, -(invSqrtTwo * phase θ)]

theorem diracSpinor_eigen (θ : ℝ) :
    diracHamiltonian θ *ᵥ diracSpinor θ = diracSpinor θ := by
  rw [diracHamiltonian_eq]
  ext i
  fin_cases i
  · simp only [mulVec, dotProduct, Fin.zero_eta, Fin.isValue, of_apply, cons_val',
      cons_val_fin_one, cons_val_zero, diracSpinor, Fin.sum_univ_two, zero_mul, cons_val_one,
      zero_add]
    rw [mul_left_comm, phase_mul_star, mul_one]
  · simp only [mulVec, dotProduct, Fin.mk_one, Fin.isValue, of_apply, cons_val',
      cons_val_fin_one, cons_val_one, diracSpinor, Fin.sum_univ_two, cons_val_zero, zero_mul,
      add_zero]
    ring

theorem diracSpinorLower_eigen (θ : ℝ) :
    diracHamiltonian θ *ᵥ diracSpinorLower θ = -diracSpinorLower θ := by
  rw [diracHamiltonian_eq]
  ext i
  fin_cases i
  · simp only [mulVec, dotProduct, Fin.zero_eta, Fin.isValue, of_apply, cons_val',
      cons_val_fin_one, cons_val_zero, diracSpinorLower, Fin.sum_univ_two, zero_mul,
      cons_val_one, mul_neg, zero_add, Pi.neg_apply, neg_inj]
    rw [mul_left_comm, phase_mul_star, mul_one]
  · simp only [mulVec, dotProduct, Fin.mk_one, Fin.isValue, of_apply, cons_val',
      cons_val_fin_one, cons_val_one, diracSpinorLower, Fin.sum_univ_two, cons_val_zero,
      mul_neg, zero_mul, neg_zero, add_zero, Pi.neg_apply, neg_neg]
    ring

theorem diracSpinor_normalized (θ : ℝ) : overlap (diracSpinor θ) (diracSpinor θ) = 1 := by
  simp only [overlap, Fin.sum_univ_two, diracSpinor]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.star_def, map_mul,
    star_invSqrtTwo]
  have h := phase_mul_star θ
  have h2 := invSqrtTwo_mul_self
  calc invSqrtTwo * invSqrtTwo + invSqrtTwo * starRingEnd ℂ (phase θ) * (invSqrtTwo * phase θ)
      = invSqrtTwo * invSqrtTwo * (1 + starRingEnd ℂ (phase θ) * phase θ) := by ring
    _ = 1 := by rw [h, h2]; norm_num

theorem diracSpinor_orthogonal (θ : ℝ) :
    overlap (diracSpinor θ) (diracSpinorLower θ) = 0 := by
  simp only [overlap, Fin.sum_univ_two, diracSpinor, diracSpinorLower]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.star_def, map_mul,
    star_invSqrtTwo]
  have h := phase_mul_star θ
  linear_combination (-(invSqrtTwo * invSqrtTwo)) * h

theorem diracSpinor_periodic (θ : ℝ) : diracSpinor (θ + 2 * Real.pi) = diracSpinor θ := by
  simp only [diracSpinor, phase_two_pi_add]

noncomputable def berryConnection (u : ℝ → Fin 2 → ℂ) (θ : ℝ) : ℂ :=
  I * ∑ i, star (u θ i) * deriv (fun t => u t i) θ

noncomputable def berryPhase (u : ℝ → Fin 2 → ℂ) : ℂ :=
  ∫ θ in (0 : ℝ)..2 * Real.pi, berryConnection u θ

theorem hasDerivAt_phase (θ : ℝ) : HasDerivAt phase (I * phase θ) θ := by
  have h : HasDerivAt (fun t : ℝ => (t : ℂ) * I) (1 * I) θ :=
    (hasDerivAt_id θ).ofReal_comp.mul_const I
  have h2 := h.cexp
  unfold phase
  convert h2 using 1
  ring

theorem diracSpinor_differentiable (i : Fin 2) (θ : ℝ) :
    DifferentiableAt ℝ (fun t => diracSpinor t i) θ := by
  fin_cases i
  · simp [diracSpinor]
  · simp only [diracSpinor, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact ((hasDerivAt_phase θ).const_mul invSqrtTwo).differentiableAt

theorem deriv_diracSpinor_zero (θ : ℝ) : deriv (fun t => diracSpinor t 0) θ = 0 := by
  simp [diracSpinor]

theorem deriv_diracSpinor_one (θ : ℝ) :
    deriv (fun t => diracSpinor t 1) θ = invSqrtTwo * (I * phase θ) := by
  simp only [diracSpinor, Matrix.cons_val_one, Matrix.cons_val_zero]
  exact ((hasDerivAt_phase θ).const_mul invSqrtTwo).deriv

theorem dirac_berryConnection (θ : ℝ) : berryConnection diracSpinor θ = -1 / 2 := by
  simp only [berryConnection, Fin.sum_univ_two, deriv_diracSpinor_zero, deriv_diracSpinor_one]
  simp only [diracSpinor, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.star_def, map_mul,
    star_invSqrtTwo]
  have h := phase_mul_star θ
  have h2 := invSqrtTwo_mul_self
  calc I * (invSqrtTwo * 0 + invSqrtTwo * starRingEnd ℂ (phase θ) *
          (invSqrtTwo * (I * phase θ)))
      = I * I * (invSqrtTwo * invSqrtTwo) * (starRingEnd ℂ (phase θ) * phase θ) := by ring
    _ = -1 / 2 := by rw [h, h2, I_mul_I]; ring

theorem dirac_berryPhase : berryPhase diracSpinor = -Real.pi := by
  have : berryConnection diracSpinor = fun _ => -1 / 2 := funext dirac_berryConnection
  rw [berryPhase, this, intervalIntegral.integral_const, real_smul]
  push_cast; ring

theorem berryConnection_gauge (u : ℝ → Fin 2 → ℂ) (χ : ℝ → ℝ) (θ : ℝ)
    (hχ : DifferentiableAt ℝ χ θ) (hu : ∀ i, DifferentiableAt ℝ (fun t => u t i) θ)
    (hn : overlap (u θ) (u θ) = 1) :
    berryConnection (fun t => phase (χ t) • u t) θ =
      berryConnection u θ - ((deriv χ θ : ℝ) : ℂ) := by
  have hd : ∀ i, deriv (fun t => phase (χ t) * u t i) θ =
      ((deriv χ θ : ℝ) : ℂ) * (I * phase (χ θ)) * u θ i +
        phase (χ θ) * deriv (fun t => u t i) θ := by
    intro i
    have h1 : HasDerivAt (fun t => phase (χ t)) (deriv χ θ • (I * phase (χ θ))) θ :=
      (hasDerivAt_phase (χ θ)).scomp θ hχ.hasDerivAt
    have h2 := h1.mul (hu i).hasDerivAt
    rw [real_smul] at h2
    exact h2.deriv
  simp only [berryConnection, Pi.smul_apply, smul_eq_mul]
  simp only [hd, Fin.sum_univ_two, RCLike.star_def, map_mul]
  have hp := phase_mul_star (χ θ)
  simp only [overlap, Fin.sum_univ_two, RCLike.star_def] at hn
  set p := phase (χ θ)
  set c := ((deriv χ θ : ℝ) : ℂ)
  set a0 := u θ 0
  set a1 := u θ 1
  set d0 := deriv (fun t => u t 0) θ
  set d1 := deriv (fun t => u t 1) θ
  set Nn := starRingEnd ℂ a0 * a0 + starRingEnd ℂ a1 * a1
  set S := starRingEnd ℂ a0 * d0 + starRingEnd ℂ a1 * d1
  linear_combination (-c * Nn + I * S) * hp + (-c) * hn +
    c * (starRingEnd ℂ p * p) * Nn * I_mul_I

noncomputable def diracSpinorSouth (θ : ℝ) : Fin 2 → ℂ := phase (-θ) • diracSpinor θ

theorem diracSpinorSouth_eq (θ : ℝ) :
    diracSpinorSouth θ = ![invSqrtTwo * phase (-θ), invSqrtTwo] := by
  ext i
  fin_cases i
  · simp [diracSpinorSouth, diracSpinor, mul_comm]
  · simp only [diracSpinorSouth, diracSpinor, Pi.smul_apply, smul_eq_mul]
    simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [mul_left_comm, phase_neg_mul, mul_one]

theorem diracSpinorSouth_eigen (θ : ℝ) :
    diracHamiltonian θ *ᵥ diracSpinorSouth θ = diracSpinorSouth θ := by
  rw [diracSpinorSouth, mulVec_smul, diracSpinor_eigen]

theorem diracSpinorSouth_periodic (θ : ℝ) :
    diracSpinorSouth (θ + 2 * Real.pi) = diracSpinorSouth θ := by
  rw [diracSpinorSouth_eq, diracSpinorSouth_eq, neg_add, phase_add, phase_neg_two_pi, mul_one]

theorem diracSouth_berryConnection (θ : ℝ) : berryConnection diracSpinorSouth θ = 1 / 2 := by
  have h := berryConnection_gauge diracSpinor (fun t => -t) θ (by fun_prop)
    (fun i => diracSpinor_differentiable i θ) (diracSpinor_normalized θ)
  have hfun : (fun t => phase (-t) • diracSpinor t) = diracSpinorSouth := rfl
  rw [hfun, dirac_berryConnection] at h
  rw [h, deriv_neg'']
  push_cast; ring

theorem diracSouth_berryPhase : berryPhase diracSpinorSouth = Real.pi := by
  have : berryConnection diracSpinorSouth = fun _ => 1 / 2 := funext diracSouth_berryConnection
  rw [berryPhase, this, intervalIntegral.integral_const, real_smul]
  push_cast; ring

theorem berryPhase_gauge_difference :
    berryPhase diracSpinorSouth - berryPhase diracSpinor = 2 * Real.pi ∧
      exp (-I * berryPhase diracSpinorSouth) = exp (-I * berryPhase diracSpinor) := by
  rw [diracSouth_berryPhase, dirac_berryPhase]
  refine ⟨by ring, ?_⟩
  rw [exp_eq_exp_iff_exists_int]
  exact ⟨-1, by push_cast; ring⟩

noncomputable def wilsonLoop (u : ℕ → Fin 2 → ℂ) (N : ℕ) : ℂ :=
  ∏ j ∈ Finset.range N, overlap (u j) (u (j + 1))

noncomputable def diracLoop (N : ℕ) (j : ℕ) : Fin 2 → ℂ :=
  diracSpinor (2 * Real.pi * j / N)

theorem diracLoop_closed (N : ℕ) : diracLoop N N = diracLoop N 0 := by
  rcases eq_or_ne N 0 with hN | hN
  · rw [hN]
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  simp only [diracLoop]
  rw [show 2 * Real.pi * (N : ℕ) / N = 0 + 2 * Real.pi by field_simp; ring_nf,
    diracSpinor_periodic]
  simp

theorem overlap_diracSpinor (a b : ℝ) :
    overlap (diracSpinor a) (diracSpinor b) = (1 + phase (b - a)) / 2 := by
  simp only [overlap, Fin.sum_univ_two, diracSpinor, Matrix.cons_val_zero, Matrix.cons_val_one,
    RCLike.star_def, map_mul, star_invSqrtTwo, star_phase]
  rw [sub_eq_add_neg, phase_add]
  have h2 := invSqrtTwo_mul_self
  calc invSqrtTwo * invSqrtTwo + invSqrtTwo * phase (-a) * (invSqrtTwo * phase b)
      = invSqrtTwo * invSqrtTwo * (1 + phase b * phase (-a)) := by ring
    _ = _ := by rw [h2]; ring

theorem half_one_add_phase (x : ℝ) :
    (1 + phase (2 * x)) / 2 = phase x * (Real.cos x : ℂ) := by
  have hc : (Real.cos x : ℂ) = (phase x + phase (-x)) / 2 := by
    rw [ofReal_cos, Complex.cos, phase, phase]; push_cast; ring_nf
  rw [hc, two_mul, phase_add]
  have := phase_neg_mul x
  linear_combination (-1/2 : ℂ) * this

theorem dirac_wilsonLoop (N : ℕ) (hN : N ≠ 0) :
    wilsonLoop (diracLoop N) N = ((-(Real.cos (Real.pi / N)) ^ N : ℝ) : ℂ) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  have step : ∀ j : ℕ, overlap (diracLoop N j) (diracLoop N (j + 1)) =
      phase (Real.pi / N) * (Real.cos (Real.pi / N) : ℂ) := by
    intro j
    rw [diracLoop, diracLoop, overlap_diracSpinor, ← half_one_add_phase]
    congr 3
    push_cast
    field_simp
    ring
  rw [wilsonLoop, Finset.prod_congr rfl (fun j _ => step j), Finset.prod_const,
    Finset.card_range, mul_pow, ← phase_nat_mul, mul_div_cancel₀ _ hN', phase_pi]
  push_cast
  ring

theorem cos_pi_div_pos (N : ℕ) (hN : 3 ≤ N) : 0 < Real.cos (Real.pi / N) := by
  have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : (0 : ℝ) < N := by linarith
  apply Real.cos_pos_of_mem_Ioo
  constructor
  · have : 0 < Real.pi / N := div_pos Real.pi_pos hpos
    linarith [Real.pi_pos]
  · rw [div_lt_div_iff₀ hpos (by norm_num : (0:ℝ) < 2)]
    nlinarith [Real.pi_pos]

theorem dirac_wilsonLoop_arg (N : ℕ) (hN : 3 ≤ N) :
    arg (wilsonLoop (diracLoop N) N) = Real.pi := by
  rw [dirac_wilsonLoop N (by omega)]
  apply arg_ofReal_of_neg
  have := pow_pos (cos_pi_div_pos N hN) N
  linarith

theorem wilsonLoop_gauge (u : ℕ → Fin 2 → ℂ) (φ : ℕ → ℝ) (N : ℕ) :
    wilsonLoop (fun j => phase (φ j) • u j) N = phase (φ N - φ 0) * wilsonLoop u N := by
  simp only [wilsonLoop, overlap_smul, star_phase]
  rw [Finset.prod_mul_distrib, ← Finset.sum_range_sub φ N, phase_sum]
  congr 1
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [mul_comm, ← phase_add, sub_eq_add_neg]

theorem wilsonLoop_gauge_invariant (u : ℕ → Fin 2 → ℂ) (φ : ℕ → ℝ) (N : ℕ)
    (hφ : phase (φ N) = phase (φ 0)) :
    wilsonLoop (fun j => phase (φ j) • u j) N = wilsonLoop u N := by
  rw [wilsonLoop_gauge, sub_eq_add_neg, phase_add, hφ, ← phase_add, add_neg_cancel]
  simp [phase]

open Filter Topology in
theorem cos_pi_div_pow_tendsto :
    Tendsto (fun N : ℕ => Real.cos (Real.pi / N) ^ N) atTop (𝓝 1) := by
  have hlow : Tendsto (fun N : ℕ => 1 - Real.pi ^ 2 / 2 / (N : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (Real.pi ^ 2 / 2)).const_sub (1 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with N hN
    have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
    have hpos : (0 : ℝ) < N := by linarith
    set x := Real.pi / N with hx
    have hx2 : x ^ 2 ≤ 2 := by
      have : x ≤ Real.pi / 3 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hN'
      have hx0 : 0 ≤ x := div_nonneg Real.pi_pos.le hpos.le
      nlinarith [Real.pi_le_four]
    have hc : 1 - x ^ 2 / 2 ≤ Real.cos x := Real.one_sub_sq_div_two_le_cos
    have h0 : 0 ≤ 1 - x ^ 2 / 2 := by linarith
    have hb := one_add_mul_le_pow (a := -(x ^ 2 / 2)) (by linarith) N
    have hp := pow_le_pow_left₀ h0 hc N
    have : 1 - Real.pi ^ 2 / 2 / (N : ℝ) = 1 + (N : ℝ) * -(x ^ 2 / 2) := by
      rw [hx]; field_simp; ring
    rw [this]
    calc 1 + (N : ℝ) * -(x ^ 2 / 2) ≤ (1 + -(x ^ 2 / 2)) ^ N := hb
      _ = (1 - x ^ 2 / 2) ^ N := by ring
      _ ≤ Real.cos x ^ N := hp
  · filter_upwards [eventually_ge_atTop 3] with N hN
    exact pow_le_one₀ (cos_pi_div_pos N hN).le (Real.cos_le_one _)

open Filter Topology in
theorem dirac_wilsonLoop_tendsto :
    Tendsto (fun N : ℕ => wilsonLoop (diracLoop N) N) atTop
      (𝓝 (exp (-I * berryPhase diracSpinor))) := by
  have hlim : exp (-I * berryPhase diracSpinor) = (((-1 : ℝ)) : ℂ) := by
    rw [dirac_berryPhase]
    have : -I * -(Real.pi : ℂ) = Real.pi * I := by ring
    rw [this]; simp
  rw [hlim]
  have hr : Tendsto (fun N : ℕ => ((-(Real.cos (Real.pi / N)) ^ N : ℝ) : ℂ)) atTop
      (𝓝 (((-1 : ℝ)) : ℂ)) :=
    (continuous_ofReal.tendsto _).comp cos_pi_div_pow_tendsto.neg
  refine hr.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [dirac_wilsonLoop N (by omega)]

theorem phase_int_mul_two_pi (k : ℤ) : phase (k * (2 * Real.pi)) = 1 := by
  rw [phase, ← exp_int_mul_two_pi_mul_I k]
  congr 1
  push_cast
  ring

theorem cos_half_pos {δ : ℝ} (h : |δ| < Real.pi) : 0 < Real.cos (δ / 2) := by
  rw [abs_lt] at h
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> linarith

theorem dirac_wilsonLoop_angles (θ : ℕ → ℝ) (N : ℕ) :
    wilsonLoop (fun j => diracSpinor (θ j)) N =
      phase ((θ N - θ 0) / 2) *
        ((∏ j ∈ Finset.range N, Real.cos ((θ (j + 1) - θ j) / 2) : ℝ) : ℂ) := by
  have step : ∀ j : ℕ, overlap (diracSpinor (θ j)) (diracSpinor (θ (j + 1))) =
      phase ((θ (j + 1) - θ j) / 2) * (Real.cos ((θ (j + 1) - θ j) / 2) : ℂ) := by
    intro j
    rw [overlap_diracSpinor, ← half_one_add_phase,
      show (2 : ℝ) * ((θ (j + 1) - θ j) / 2) = θ (j + 1) - θ j by ring]
  rw [wilsonLoop, Finset.prod_congr rfl (fun j _ => step j), Finset.prod_mul_distrib,
    ← phase_sum, ofReal_prod, ← Finset.sum_div, Finset.sum_range_sub θ N]

theorem prod_cos_half_pos (θ : ℕ → ℝ) (N : ℕ)
    (hstep : ∀ j < N, |θ (j + 1) - θ j| < Real.pi) :
    0 < ∏ j ∈ Finset.range N, Real.cos ((θ (j + 1) - θ j) / 2) :=
  Finset.prod_pos (fun j hj => cos_half_pos (hstep j (Finset.mem_range.mp hj)))

theorem dirac_wilsonLoop_angles_closed (θ : ℕ → ℝ) (N : ℕ) (w : ℤ)
    (hwind : θ N = θ 0 + 2 * Real.pi * w) :
    diracSpinor (θ N) = diracSpinor (θ 0) := by
  simp only [diracSpinor, hwind, phase_add,
    show 2 * Real.pi * (w : ℝ) = w * (2 * Real.pi) by ring, phase_int_mul_two_pi, mul_one]

theorem dirac_wilsonLoop_angles_arg_odd (θ : ℕ → ℝ) (N : ℕ) (w : ℤ) (hw : Odd w)
    (hstep : ∀ j < N, |θ (j + 1) - θ j| < Real.pi)
    (hwind : θ N = θ 0 + 2 * Real.pi * w) :
    arg (wilsonLoop (fun j => diracSpinor (θ j)) N) = Real.pi := by
  obtain ⟨k, rfl⟩ := hw
  have hP := prod_cos_half_pos θ N hstep
  have hph : phase ((θ N - θ 0) / 2) = -1 := by
    rw [hwind, show (θ 0 + 2 * Real.pi * ((2 * k + 1 : ℤ) : ℝ) - θ 0) / 2 =
      Real.pi + k * (2 * Real.pi) by push_cast; ring, phase_add, phase_pi,
      phase_int_mul_two_pi, mul_one]
  rw [dirac_wilsonLoop_angles, hph, neg_one_mul, ← ofReal_neg]
  exact arg_ofReal_of_neg (neg_lt_zero.mpr hP)

theorem three_le_of_winds_once (θ : ℕ → ℝ) (N : ℕ)
    (hstep : ∀ j < N, |θ (j + 1) - θ j| < Real.pi)
    (hwind : θ N = θ 0 + 2 * Real.pi) : 3 ≤ N := by
  have hpi := Real.pi_pos
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · subst h0; linarith
  have hsum : ∑ j ∈ Finset.range N, (θ (j + 1) - θ j) < ∑ _j ∈ Finset.range N, Real.pi :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hpos.ne')
      (fun j hj => lt_of_le_of_lt (le_abs_self _) (hstep j (Finset.mem_range.mp hj)))
  rw [Finset.sum_range_sub, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hwind] at hsum
  have h2 : (2 : ℝ) < N := by nlinarith
  have h2' : 2 < N := by exact_mod_cast h2
  omega

theorem dirac_wilsonLoop_angles_arg_even (θ : ℕ → ℝ) (N : ℕ) (w : ℤ) (hw : Even w)
    (hstep : ∀ j < N, |θ (j + 1) - θ j| < Real.pi)
    (hwind : θ N = θ 0 + 2 * Real.pi * w) :
    arg (wilsonLoop (fun j => diracSpinor (θ j)) N) = 0 := by
  obtain ⟨k, rfl⟩ := hw
  have hP := prod_cos_half_pos θ N hstep
  have hph : phase ((θ N - θ 0) / 2) = 1 := by
    rw [hwind, show (θ 0 + 2 * Real.pi * ((k + k : ℤ) : ℝ) - θ 0) / 2 =
      k * (2 * Real.pi) by push_cast; ring, phase_int_mul_two_pi]
  rw [dirac_wilsonLoop_angles, hph, one_mul]
  exact arg_ofReal_of_nonneg hP.le

noncomputable def diracHamiltonianK (kx ky : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (kx : ℂ) • σX + (ky : ℂ) • σY

theorem diracHamiltonianK_polar (r θ : ℝ) :
    diracHamiltonianK (r * Real.cos θ) (r * Real.sin θ) = (r : ℂ) • diracHamiltonian θ := by
  rw [diracHamiltonianK, diracHamiltonian, smul_add, smul_smul, smul_smul, ofReal_mul,
    ofReal_mul]

theorem diracHamiltonianK_eigen (r θ : ℝ) :
    diracHamiltonianK (r * Real.cos θ) (r * Real.sin θ) *ᵥ diracSpinor θ =
      (r : ℂ) • diracSpinor θ := by
  rw [diracHamiltonianK_polar, smul_mulVec, diracSpinor_eigen]

theorem diracHamiltonian_eigen_eq (θ : ℝ) (v : Fin 2 → ℂ)
    (hv : diracHamiltonian θ *ᵥ v = v) :
    v = (v 0 / invSqrtTwo) • diracSpinor θ := by
  have hs : invSqrtTwo ≠ 0 := by
    intro h
    have h2 := invSqrtTwo_mul_self
    rw [h, mul_zero] at h2
    norm_num at h2
  have h1 : v 1 = phase θ * v 0 := by
    have h := congrFun hv 1
    rw [diracHamiltonian_eq] at h
    simpa [mulVec, dotProduct, Fin.sum_univ_two] using h.symm
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul, diracSpinor, cons_val_zero]
    field_simp
  · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul, diracSpinor, cons_val_one,
      cons_val_zero, h1]
    field_simp

theorem wilsonLoop_unit_gauge (u : ℕ → Fin 2 → ℂ) (c : ℕ → ℂ) (N : ℕ)
    (hc : ∀ j ≤ N, starRingEnd ℂ (c j) * c j = 1) (hcl : c N = c 0) :
    wilsonLoop (fun j => c j • u j) N = wilsonLoop u N := by
  have key : ∀ n ≤ N, ∏ j ∈ Finset.range n, starRingEnd ℂ (c j) * c (j + 1) =
      starRingEnd ℂ (c 0) * c n := by
    intro n hn
    induction n with
    | zero => rw [Finset.prod_range_zero, hc 0 (Nat.zero_le _)]
    | succ n ih =>
      rw [Finset.prod_range_succ, ih (by omega)]
      linear_combination (starRingEnd ℂ (c 0) * c (n + 1)) * hc n (by omega)
  simp only [wilsonLoop, overlap_smul]
  rw [Finset.prod_mul_distrib, key N le_rfl, hcl, hc 0 (Nat.zero_le _), one_mul]

theorem upperBand_wilsonLoop_arg (θ r : ℕ → ℝ) (N : ℕ) (w : ℤ) (hw : Odd w)
    (hstep : ∀ j < N, |θ (j + 1) - θ j| < Real.pi)
    (hwind : θ N = θ 0 + 2 * Real.pi * w)
    (v : ℕ → Fin 2 → ℂ) (hr : ∀ j ≤ N, 0 < r j)
    (hv : ∀ j ≤ N, diracHamiltonianK (r j * Real.cos (θ j)) (r j * Real.sin (θ j)) *ᵥ v j =
      (r j : ℂ) • v j)
    (hn : ∀ j ≤ N, overlap (v j) (v j) = 1) (hcl : v N = v 0) :
    arg (wilsonLoop v N) = Real.pi := by
  set c : ℕ → ℂ := fun j => v j 0 / invSqrtTwo with hcdef
  have hveq : ∀ j ≤ N, v j = c j • diracSpinor (θ j) := by
    intro j hj
    apply diracHamiltonian_eigen_eq
    have h := hv j hj
    rw [diracHamiltonianK_polar, smul_mulVec] at h
    have hr0 : (r j : ℂ) ≠ 0 := by exact_mod_cast (hr j hj).ne'
    exact smul_right_injective (Fin 2 → ℂ) hr0 h
  have hW : wilsonLoop v N = wilsonLoop (fun j => c j • diracSpinor (θ j)) N := by
    simp only [wilsonLoop]
    refine Finset.prod_congr rfl (fun j hj => ?_)
    have hj' := Finset.mem_range.mp hj
    rw [← hveq j (by omega), ← hveq (j + 1) (by omega)]
  have hc : ∀ j ≤ N, starRingEnd ℂ (c j) * c j = 1 := by
    intro j hj
    have h := hn j hj
    rwa [hveq j hj, overlap_smul, diracSpinor_normalized, mul_one] at h
  have hcl' : c N = c 0 := by simp only [hcdef, hcl]
  rw [hW, wilsonLoop_unit_gauge _ c N hc hcl']
  exact dirac_wilsonLoop_angles_arg_odd θ N w hw hstep hwind

noncomputable def massiveHamiltonian (χ θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.sin χ : ℂ) • diracHamiltonian θ + (Real.cos χ : ℂ) • σZ

noncomputable def massiveSpinor (χ θ : ℝ) : Fin 2 → ℂ :=
  ![(Real.cos (χ / 2) : ℂ), (Real.sin (χ / 2) : ℂ) * phase θ]

theorem massiveHamiltonian_eq (χ θ : ℝ) : massiveHamiltonian χ θ =
    !![(Real.cos χ : ℂ), (Real.sin χ : ℂ) * starRingEnd ℂ (phase θ);
       (Real.sin χ : ℂ) * phase θ, -(Real.cos χ : ℂ)] := by
  rw [massiveHamiltonian, diracHamiltonian_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [σZ]

theorem massiveSpinor_eigen (χ θ : ℝ) :
    massiveHamiltonian χ θ *ᵥ massiveSpinor χ θ = massiveSpinor χ θ := by
  have h1 : Real.cos χ * Real.cos (χ / 2) + Real.sin χ * Real.sin (χ / 2) =
      Real.cos (χ / 2) := by
    rw [← Real.cos_sub]; congr 1; ring
  have h2 : Real.sin χ * Real.cos (χ / 2) - Real.cos χ * Real.sin (χ / 2) =
      Real.sin (χ / 2) := by
    rw [← Real.sin_sub]; congr 1; ring
  have h1c : (Real.cos χ : ℂ) * Real.cos (χ / 2) + Real.sin χ * Real.sin (χ / 2) =
      Real.cos (χ / 2) := by exact_mod_cast congrArg ofReal h1
  have h2c : (Real.sin χ : ℂ) * Real.cos (χ / 2) - Real.cos χ * Real.sin (χ / 2) =
      Real.sin (χ / 2) := by exact_mod_cast congrArg ofReal h2
  have hp := phase_mul_star θ
  rw [massiveHamiltonian_eq]
  ext i
  fin_cases i
  · simp [massiveSpinor, mulVec, dotProduct, Fin.sum_univ_two, -ofReal_cos, -ofReal_sin]
    linear_combination h1c + (Real.sin χ : ℂ) * Real.sin (χ / 2) * hp
  · simp [massiveSpinor, mulVec, dotProduct, Fin.sum_univ_two, -ofReal_cos, -ofReal_sin]
    linear_combination phase θ * h2c

theorem massiveSpinor_normalized (χ θ : ℝ) :
    overlap (massiveSpinor χ θ) (massiveSpinor χ θ) = 1 := by
  simp only [overlap, Fin.sum_univ_two, massiveSpinor, Matrix.cons_val_zero,
    Matrix.cons_val_one, RCLike.star_def, map_mul, conj_ofReal]
  have hp := phase_mul_star θ
  have h : (Real.sin (χ / 2) : ℂ) ^ 2 + (Real.cos (χ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast congrArg ofReal (Real.sin_sq_add_cos_sq (χ / 2))
  linear_combination h + (Real.sin (χ / 2) : ℂ) ^ 2 * hp

theorem massiveSpinor_periodic (χ θ : ℝ) :
    massiveSpinor χ (θ + 2 * Real.pi) = massiveSpinor χ θ := by
  simp only [massiveSpinor, phase_two_pi_add]

theorem massive_berryConnection (χ θ : ℝ) :
    berryConnection (massiveSpinor χ) θ = -((1 - Real.cos χ) / 2 : ℝ) := by
  have hd0 : deriv (fun t => massiveSpinor χ t 0) θ = 0 := by simp [massiveSpinor]
  have hd1 : deriv (fun t => massiveSpinor χ t 1) θ =
      (Real.sin (χ / 2) : ℂ) * (I * phase θ) := by
    simp only [massiveSpinor, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact ((hasDerivAt_phase θ).const_mul _).deriv
  simp only [berryConnection, Fin.sum_univ_two, hd0, hd1]
  simp only [massiveSpinor, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.star_def,
    map_mul, conj_ofReal]
  have hp := phase_mul_star θ
  have hc : Real.cos χ = 1 - 2 * Real.sin (χ / 2) ^ 2 := by
    have := Real.cos_sq_add_sin_sq (χ / 2)
    have h2 := Real.cos_two_mul (χ / 2)
    rw [show 2 * (χ / 2) = χ by ring] at h2
    linarith
  rw [hc]
  push_cast
  linear_combination (I ^ 2 * Complex.sin (χ / 2) ^ 2) * hp + Complex.sin (χ / 2) ^ 2 * I_mul_I

theorem massive_berryPhase (χ : ℝ) :
    berryPhase (massiveSpinor χ) = -(Real.pi * (1 - Real.cos χ) : ℝ) := by
  have : berryConnection (massiveSpinor χ) = fun _ : ℝ => -(((1 - Real.cos χ) / 2 : ℝ) : ℂ) :=
    funext (massive_berryConnection χ)
  rw [berryPhase, this, intervalIntegral.integral_const, real_smul]
  push_cast; ring

theorem massive_holonomy_eq_neg_one_iff (χ : ℝ) :
    exp (-I * berryPhase (massiveSpinor χ)) = -1 ↔ Real.cos χ = 0 := by
  rw [massive_berryPhase, ← exp_pi_mul_I, exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n, hn⟩
    have him := congrArg Complex.im hn
    simp only [ofReal_mul, ofReal_sub, ofReal_one, mul_neg, neg_mul, neg_neg, mul_im, I_re,
      ofReal_re, sub_im, one_im, ofReal_im, sub_self, mul_zero, sub_re, one_re, zero_mul,
      add_zero, I_im, mul_re, sub_zero, one_mul, zero_add, add_im, mul_one, intCast_re,
      re_ofNat, im_ofNat, intCast_im] at him
    have hpi := Real.pi_pos
    have hcn : Real.cos χ = -2 * n := by
      have : Real.pi * (-Real.cos χ - 2 * n) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · linarith
    have hlo := Real.neg_one_le_cos χ
    have hhi := Real.cos_le_one χ
    have hn1 : (n : ℝ) < 1 := by linarith
    have hn2 : (-1 : ℝ) < n := by linarith
    have hn1' : n < 1 := by exact_mod_cast hn1
    have hn2' : -1 < n := by exact_mod_cast hn2
    have : n = 0 := by omega
    rw [hcn, this]; simp
  · intro h
    refine ⟨0, ?_⟩
    rw [h]; push_cast; ring

theorem invSqrtTwo_eq_cos_pi_div_four : invSqrtTwo = (Real.cos (Real.pi / 4) : ℂ) := by
  rw [Real.cos_pi_div_four, invSqrtTwo]
  congr 1
  have h : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  linarith

theorem massiveHamiltonian_massless (θ : ℝ) :
    massiveHamiltonian (Real.pi / 2) θ = diracHamiltonian θ := by
  simp [massiveHamiltonian]

theorem massiveSpinor_massless (θ : ℝ) : massiveSpinor (Real.pi / 2) θ = diracSpinor θ := by
  have h4 : Real.pi / 2 / 2 = Real.pi / 4 := by ring
  have hsin : Real.sin (Real.pi / 4) = Real.cos (Real.pi / 4) := by
    rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
  ext i
  fin_cases i
  · simp only [massiveSpinor, diracSpinor, h4]
    simp [invSqrtTwo_eq_cos_pi_div_four, -ofReal_cos]
  · simp only [massiveSpinor, diracSpinor, h4, hsin]
    simp [invSqrtTwo_eq_cos_pi_div_four, -ofReal_cos]

noncomputable def massiveDiracK (k m θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (k : ℂ) • diracHamiltonian θ + (m : ℂ) • σZ

noncomputable def bandEnergy (k m : ℝ) : ℝ := Real.sqrt (k ^ 2 + m ^ 2)

noncomputable def massAngle (k m : ℝ) : ℝ := Real.arccos (m / bandEnergy k m)

theorem bandEnergy_pos (k m : ℝ) (hk : 0 < k) : 0 < bandEnergy k m := by
  unfold bandEnergy; positivity

theorem cos_massAngle (k m : ℝ) :
    Real.cos (massAngle k m) = m / bandEnergy k m := by
  rcases eq_or_ne m 0 with h0 | h0
  · simp [massAngle, h0]
  have hE : 0 < bandEnergy k m := by
    have : 0 < m ^ 2 := by positivity
    unfold bandEnergy
    exact Real.sqrt_pos.mpr (by positivity)
  have hm : |m| ≤ bandEnergy k m := by
    unfold bandEnergy
    exact Real.abs_le_sqrt (by nlinarith)
  rw [massAngle, Real.cos_arccos]
  · rw [le_div_iff₀ hE]; linarith [neg_abs_le m]
  · rw [div_le_iff₀ hE]; linarith [le_abs_self m]

theorem sin_massAngle (k m : ℝ) (hk : 0 < k) :
    Real.sin (massAngle k m) = k / bandEnergy k m := by
  have hE := bandEnergy_pos k m hk
  have hE2 : bandEnergy k m ^ 2 = k ^ 2 + m ^ 2 := by
    unfold bandEnergy; rw [Real.sq_sqrt (by positivity)]
  rw [massAngle, Real.sin_arccos]
  have : 1 - (m / bandEnergy k m) ^ 2 = (k / bandEnergy k m) ^ 2 := by
    field_simp; linarith
  rw [this, Real.sqrt_sq (div_pos hk hE).le]

theorem massiveDiracK_eq (k m θ : ℝ) (hk : 0 < k) :
    massiveDiracK k m θ = (bandEnergy k m : ℂ) • massiveHamiltonian (massAngle k m) θ := by
  have hE : (bandEnergy k m : ℂ) ≠ 0 := by exact_mod_cast (bandEnergy_pos k m hk).ne'
  rw [massiveHamiltonian, smul_add, smul_smul, smul_smul, sin_massAngle k m hk,
    cos_massAngle k m, massiveDiracK]
  congr 2 <;> push_cast <;> field_simp

theorem massiveDiracK_eigen (k m θ : ℝ) (hk : 0 < k) :
    massiveDiracK k m θ *ᵥ massiveSpinor (massAngle k m) θ =
      (bandEnergy k m : ℂ) • massiveSpinor (massAngle k m) θ := by
  rw [massiveDiracK_eq k m θ hk, smul_mulVec, massiveSpinor_eigen]

theorem massive_berryPhase_physical (k m : ℝ) :
    berryPhase (massiveSpinor (massAngle k m)) =
      -(Real.pi * (1 - m / Real.sqrt (k ^ 2 + m ^ 2)) : ℝ) := by
  rw [massive_berryPhase, cos_massAngle k m, bandEnergy]

theorem massive_holonomy_physical_eq_neg_one_iff (k m : ℝ) :
    exp (-I * berryPhase (massiveSpinor (massAngle k m))) = -1 ↔ m = 0 := by
  rw [massive_holonomy_eq_neg_one_iff, cos_massAngle k m, div_eq_zero_iff]
  refine ⟨fun h => h.elim id (fun hE => ?_), Or.inl⟩
  rw [bandEnergy, Real.sqrt_eq_zero (by positivity)] at hE
  have hm2 : m ^ 2 = 0 := by nlinarith [sq_nonneg k, sq_nonneg m]
  exact (pow_eq_zero_iff two_ne_zero).mp hm2

noncomputable def honeycombFactor (p₁ p₂ : ℝ) : ℂ := 1 + phase p₁ + phase p₂

theorem honeycomb_dirac_point :
    honeycombFactor (2 * Real.pi / 3) (4 * Real.pi / 3) = 0 := by
  have hω : IsPrimitiveRoot (phase (2 * Real.pi / 3)) 3 := by
    have := Complex.isPrimitiveRoot_exp 3 (by norm_num)
    convert this using 1
    simp only [phase]; push_cast; ring_nf
  have h2 : phase (4 * Real.pi / 3) = phase (2 * Real.pi / 3) ^ 2 := by
    rw [← phase_nat_mul]; push_cast; ring_nf
  have hs := hω.geom_sum_eq_zero (by norm_num)
  simp [Finset.sum_range_succ] at hs
  rw [honeycombFactor, h2]
  linear_combination hs

theorem dirac_wilsonLoop_two : wilsonLoop (diracLoop 2) 2 = 0 := by
  rw [dirac_wilsonLoop 2 (by norm_num)]
  simp [Real.cos_pi_div_two, -ofReal_cos]

theorem dirac_wilsonLoop_one : wilsonLoop (diracLoop 1) 1 = 1 := by
  rw [dirac_wilsonLoop 1 (by norm_num)]
  simp

theorem twisted_wilsonLoop_arg (N : ℕ) (hN : 3 ≤ N) :
    arg (wilsonLoop (fun j : ℕ => phase (-(Real.pi * j / N)) • diracLoop N j) N) = 0 := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  rw [wilsonLoop_gauge, dirac_wilsonLoop N (by omega)]
  have : -(Real.pi * (N : ℕ) / N) - -(Real.pi * ((0 : ℕ) : ℝ) / N) = -Real.pi := by
    field_simp; simp
  rw [this, show phase (-Real.pi) = -1 by simp [phase]]
  rw [show (-1 : ℂ) * (((-(Real.cos (Real.pi / N)) ^ N : ℝ)) : ℂ) =
      ((Real.cos (Real.pi / N) ^ N : ℝ) : ℂ) by push_cast; ring]
  exact arg_ofReal_of_nonneg (pow_nonneg (cos_pi_div_pos N hN).le N)

theorem twisted_loop_not_closed (N : ℕ) (hN : N ≠ 0) :
    (fun j : ℕ => phase (-(Real.pi * j / N)) • diracLoop N j) N =
      -((fun j : ℕ => phase (-(Real.pi * j / N)) • diracLoop N j) 0) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  simp only [diracLoop]
  rw [show 2 * Real.pi * (N : ℕ) / N = 0 + 2 * Real.pi by field_simp; ring_nf,
    show -(Real.pi * (N : ℕ) / N) = -Real.pi by field_simp, diracSpinor_periodic]
  simp [phase]

theorem massive_holonomy_pi_div_three :
    exp (-I * berryPhase (massiveSpinor (Real.pi / 3))) ≠ -1 := by
  rw [Ne, massive_holonomy_eq_neg_one_iff, Real.cos_pi_div_three]
  norm_num

noncomputable def unnormalizedSpinor (θ : ℝ) : Fin 2 → ℂ := ![1, phase θ]

theorem gauge_law_needs_normalization (θ : ℝ) :
    berryConnection (fun t => phase (-t) • unnormalizedSpinor t) θ ≠
      berryConnection unnormalizedSpinor θ - ((deriv (fun t : ℝ => -t) θ : ℝ) : ℂ) := by
  have hA : berryConnection unnormalizedSpinor θ = -1 := by
    have hd1 : deriv (fun t => unnormalizedSpinor t 1) θ = I * phase θ := by
      simp only [unnormalizedSpinor, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact (hasDerivAt_phase θ).deriv
    simp only [berryConnection, Fin.sum_univ_two, hd1]
    simp only [unnormalizedSpinor, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.star_def]
    simp only [deriv_const, mul_zero, zero_add]
    have hp := phase_mul_star θ
    linear_combination I * I * hp + I_mul_I
  have hB : berryConnection (fun t => phase (-t) • unnormalizedSpinor t) θ = 1 := by
    have hfun : (fun t => phase (-t) • unnormalizedSpinor t) = fun t => ![phase (-t), 1] := by
      funext t; ext i; fin_cases i
      · simp [unnormalizedSpinor]
      · simp [unnormalizedSpinor, phase_neg_mul]
    have hd0 : deriv (fun t => phase (-t)) θ = -(I * phase (-θ)) := by
      have := (hasDerivAt_phase (-θ)).scomp θ (hasDerivAt_neg θ)
      rw [show (fun t => phase (-t)) = phase ∘ Neg.neg from rfl, this.deriv]; simp
    rw [hfun]
    simp only [berryConnection, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.star_def, hd0, deriv_const, mul_zero, add_zero]
    have hp := phase_mul_star (-θ)
    linear_combination (-I * I) * hp - I_mul_I
  rw [hA, hB, deriv_neg'']
  norm_num

theorem honeycomb_gamma_point : honeycombFactor 0 0 = 3 := by
  simp [honeycombFactor, phase]; norm_num

noncomputable def longStepAngles (j : ℕ) : ℝ :=
  if j = 0 then 0 else if j = 1 then 3 * Real.pi / 2 else 2 * Real.pi

theorem longStep_winds_once :
    longStepAngles 2 = longStepAngles 0 + 2 * Real.pi * ((1 : ℤ) : ℝ) ∧
      ¬ |longStepAngles 1 - longStepAngles 0| < Real.pi := by
  have h0 : longStepAngles 0 = 0 := by simp [longStepAngles]
  have h1 : longStepAngles 1 = 3 * Real.pi / 2 := by simp [longStepAngles]
  have h2 : longStepAngles 2 = 2 * Real.pi := by simp [longStepAngles]
  have hpi := Real.pi_pos
  refine ⟨by rw [h2, h0]; push_cast; ring, ?_⟩
  rw [h1, h0, sub_zero, abs_of_pos (by positivity), not_lt]
  linarith

theorem longStep_wilsonLoop :
    wilsonLoop (fun j => diracSpinor (longStepAngles j)) 2 = (1 / 2 : ℂ) := by
  have h0 : longStepAngles 0 = 0 := by simp [longStepAngles]
  have h1 : longStepAngles 1 = 3 * Real.pi / 2 := by simp [longStepAngles]
  have h2 : longStepAngles 2 = 2 * Real.pi := by simp [longStepAngles]
  have hc1 : Real.cos ((longStepAngles (0 + 1) - longStepAngles 0) / 2) =
      -(Real.sqrt 2 / 2) := by
    rw [zero_add, h0, h1, show (3 * Real.pi / 2 - 0) / 2 = Real.pi - Real.pi / 4 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_four]
  have hc2 : Real.cos ((longStepAngles (1 + 1) - longStepAngles 1) / 2) =
      Real.sqrt 2 / 2 := by
    rw [show (1 + 1 : ℕ) = 2 from rfl, h1, h2,
      show (2 * Real.pi - 3 * Real.pi / 2) / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four]
  have hph : phase ((longStepAngles 2 - longStepAngles 0) / 2) = -1 := by
    rw [h0, h2, show (2 * Real.pi - 0) / 2 = Real.pi by ring, phase_pi]
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [dirac_wilsonLoop_angles, hph, Finset.prod_range_succ, Finset.prod_range_succ,
    Finset.prod_range_zero, one_mul, hc1, hc2]
  have : -(Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = -(1 / 2 : ℝ) := by
    linear_combination (-1 / 4 : ℝ) * hs
  rw [this]
  push_cast
  ring

theorem longStep_wilsonLoop_arg :
    arg (wilsonLoop (fun j => diracSpinor (longStepAngles j)) 2) = 0 := by
  rw [longStep_wilsonLoop, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring]
  exact arg_ofReal_of_nonneg (by norm_num)

example : wilsonLoop (diracLoop 3) 3 = -(1 / 8 : ℂ) := by
  rw [dirac_wilsonLoop 3 (by norm_num)]
  have : ((3 : ℕ) : ℝ) = 3 := by norm_num
  rw [this, Real.cos_pi_div_three]
  push_cast; norm_num

example : wilsonLoop (diracLoop 4) 4 = -(1 / 4 : ℂ) ∧
    arg (wilsonLoop (diracLoop 4) 4) = Real.pi := by
  refine ⟨?_, dirac_wilsonLoop_arg 4 (by norm_num)⟩
  rw [dirac_wilsonLoop 4 (by norm_num)]
  have : ((4 : ℕ) : ℝ) = 4 := by norm_num
  rw [this, Real.cos_pi_div_four]
  have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h4 : (Real.sqrt 2 / 2) ^ 4 = 1 / 4 := by
    rw [div_pow, show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring, h]; norm_num
  rw [h4]
  push_cast; norm_num

example (N : ℕ) (hN : N ≠ 0) :
    wilsonLoop (fun j : ℕ => phase (-(2 * Real.pi * j / N)) • diracLoop N j) N =
      wilsonLoop (diracLoop N) N := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  apply wilsonLoop_gauge_invariant
  rw [show -(2 * Real.pi * ((N : ℕ) : ℝ) / N) = 0 + -(2 * Real.pi) by field_simp; ring]
  rw [phase_add, phase_neg_two_pi, mul_one]
  simp

example : berryPhase (massiveSpinor (Real.pi / 2)) = -Real.pi := by
  rw [massive_berryPhase, Real.cos_pi_div_two]; push_cast; ring

example (k : ℝ) : berryPhase (massiveSpinor (massAngle k 0)) = -Real.pi := by
  rw [massive_berryPhase_physical k 0]; push_cast; ring

example (N : ℕ) (hN : 3 ≤ N) :
    arg (wilsonLoop (fun j => diracSpinor (2 * Real.pi * j / N)) N) = Real.pi := by
  have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : (0 : ℝ) < N := by linarith
  have hpi := Real.pi_pos
  refine dirac_wilsonLoop_angles_arg_odd _ N 1 odd_one (fun j _ => ?_) ?_
  · have : 2 * Real.pi * ((j + 1 : ℕ) : ℝ) / N - 2 * Real.pi * (j : ℝ) / N =
        2 * Real.pi / N := by push_cast; field_simp; ring
    rw [this, abs_of_pos (by positivity), div_lt_iff₀ hpos]
    nlinarith
  · push_cast; field_simp; ring

noncomputable def skewAngles (j : ℕ) : ℝ :=
  if j = 0 then 0 else if j = 1 then Real.pi / 2 else if j = 2 then 5 * Real.pi / 4
    else 2 * Real.pi

example : arg (wilsonLoop (fun j => diracSpinor (skewAngles j)) 3) = Real.pi := by
  have h0 : skewAngles 0 = 0 := by simp [skewAngles]
  have h1 : skewAngles 1 = Real.pi / 2 := by simp [skewAngles]
  have h2 : skewAngles 2 = 5 * Real.pi / 4 := by simp [skewAngles]
  have h3 : skewAngles 3 = 2 * Real.pi := by simp [skewAngles]
  have hpi := Real.pi_pos
  refine dirac_wilsonLoop_angles_arg_odd skewAngles 3 1 odd_one ?_ ?_
  · intro j hj
    interval_cases j
    · rw [zero_add, h1, h0]; exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · rw [show (1 + 1 : ℕ) = 2 from rfl, h2, h1]; exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · rw [show (2 + 1 : ℕ) = 3 from rfl, h3, h2]; exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · rw [h3, h0]; push_cast; ring

noncomputable def outAndBack (j : ℕ) : ℝ := if j = 1 then Real.pi / 2 else 0

example : arg (wilsonLoop (fun j => diracSpinor (outAndBack j)) 2) = 0 := by
  have h0 : outAndBack 0 = 0 := by simp [outAndBack]
  have h1 : outAndBack 1 = Real.pi / 2 := by simp [outAndBack]
  have h2 : outAndBack 2 = 0 := by simp [outAndBack]
  have hpi := Real.pi_pos
  refine dirac_wilsonLoop_angles_arg_even _ 2 0 ⟨0, by norm_num⟩ (fun j hj => ?_) ?_
  · interval_cases j
    · rw [zero_add, h1, h0]; exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · rw [show (1 + 1 : ℕ) = 2 from rfl, h2, h1]; exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · rw [h2, h0]; simp

example : exp (-I * berryPhase (massiveSpinor (massAngle 1 1))) ≠ -1 := by
  rw [Ne, massive_holonomy_physical_eq_neg_one_iff 1 1]
  norm_num

end PhysProof.CondensedMatter.DiracBerryPhase

assert_pure_kernel PhysProof.CondensedMatter.DiracBerryPhase.diracHamiltonian_sq
assert_pure_kernel PhysProof.CondensedMatter.DiracBerryPhase.diracSpinor_eigen
assert_pure_kernel PhysProof.CondensedMatter.DiracBerryPhase.diracSpinorLower_eigen
assert_pure_kernel PhysProof.CondensedMatter.DiracBerryPhase.diracSpinor_normalized
assert_pure_kernel PhysProof.CondensedMatter.DiracBerryPhase.diracSpinor_orthogonal
assert_pure_kernel PhysProof.CondensedMatter.DiracBerryPhase.diracSpinor_periodic
assert_pure_kernel PhysProof.CondensedMatter.DiracBerryPhase.dirac_berryConnection
assert_pure_kernel PhysProof.CondensedMatter.DiracBerryPhase.dirac_berryPhase
assert_pure_kernel PhysProof.CondensedMatter.DiracBerryPhase.berryConnection_gauge
assert_pure_kernel PhysProof.CondensedMatter.DiracBerryPhase.diracSpinorSouth_eigen
assert_pure_kernel PhysProof.CondensedMatter.DiracBerryPhase.diracSpinorSouth_periodic
assert_pure_kernel PhysProof.CondensedMatter.DiracBerryPhase.diracSouth_berryPhase
assert_pure_kernel PhysProof.CondensedMatter.DiracBerryPhase.berryPhase_gauge_difference
assert_pure_kernel PhysProof.CondensedMatter.DiracBerryPhase.diracLoop_closed
assert_pure_kernel PhysProof.CondensedMatter.DiracBerryPhase.dirac_wilsonLoop
assert_pure_kernel PhysProof.CondensedMatter.DiracBerryPhase.dirac_wilsonLoop_arg
assert_pure_kernel PhysProof.CondensedMatter.DiracBerryPhase.wilsonLoop_gauge
assert_pure_kernel PhysProof.CondensedMatter.DiracBerryPhase.wilsonLoop_gauge_invariant
assert_pure_kernel PhysProof.CondensedMatter.DiracBerryPhase.cos_pi_div_pow_tendsto
assert_pure_kernel PhysProof.CondensedMatter.DiracBerryPhase.dirac_wilsonLoop_tendsto
assert_pure_kernel PhysProof.CondensedMatter.DiracBerryPhase.massiveSpinor_eigen
assert_pure_kernel PhysProof.CondensedMatter.DiracBerryPhase.massiveSpinor_normalized
assert_pure_kernel PhysProof.CondensedMatter.DiracBerryPhase.massiveSpinor_periodic
assert_pure_kernel PhysProof.CondensedMatter.DiracBerryPhase.massive_berryConnection
assert_pure_kernel PhysProof.CondensedMatter.DiracBerryPhase.massive_berryPhase
assert_pure_kernel PhysProof.CondensedMatter.DiracBerryPhase.massive_holonomy_eq_neg_one_iff
assert_pure_kernel PhysProof.CondensedMatter.DiracBerryPhase.massiveHamiltonian_massless
assert_pure_kernel PhysProof.CondensedMatter.DiracBerryPhase.massiveSpinor_massless
assert_pure_kernel PhysProof.CondensedMatter.DiracBerryPhase.massiveDiracK_eq
assert_pure_kernel PhysProof.CondensedMatter.DiracBerryPhase.massiveDiracK_eigen
assert_pure_kernel PhysProof.CondensedMatter.DiracBerryPhase.massive_berryPhase_physical
assert_pure_kernel PhysProof.CondensedMatter.DiracBerryPhase.honeycomb_dirac_point
assert_pure_kernel PhysProof.CondensedMatter.DiracBerryPhase.dirac_wilsonLoop_two
assert_pure_kernel PhysProof.CondensedMatter.DiracBerryPhase.dirac_wilsonLoop_one
assert_pure_kernel PhysProof.CondensedMatter.DiracBerryPhase.twisted_wilsonLoop_arg
assert_pure_kernel PhysProof.CondensedMatter.DiracBerryPhase.twisted_loop_not_closed
assert_pure_kernel PhysProof.CondensedMatter.DiracBerryPhase.massive_holonomy_pi_div_three
assert_pure_kernel PhysProof.CondensedMatter.DiracBerryPhase.gauge_law_needs_normalization
assert_pure_kernel PhysProof.CondensedMatter.DiracBerryPhase.honeycomb_gamma_point
assert_pure_kernel PhysProof.CondensedMatter.DiracBerryPhase.phase_int_mul_two_pi
assert_pure_kernel PhysProof.CondensedMatter.DiracBerryPhase.cos_half_pos
assert_pure_kernel PhysProof.CondensedMatter.DiracBerryPhase.dirac_wilsonLoop_angles
assert_pure_kernel PhysProof.CondensedMatter.DiracBerryPhase.prod_cos_half_pos
assert_pure_kernel PhysProof.CondensedMatter.DiracBerryPhase.dirac_wilsonLoop_angles_closed
assert_pure_kernel PhysProof.CondensedMatter.DiracBerryPhase.dirac_wilsonLoop_angles_arg_odd
assert_pure_kernel PhysProof.CondensedMatter.DiracBerryPhase.dirac_wilsonLoop_angles_arg_even
assert_pure_kernel PhysProof.CondensedMatter.DiracBerryPhase.diracHamiltonianK_polar
assert_pure_kernel PhysProof.CondensedMatter.DiracBerryPhase.diracHamiltonianK_eigen
assert_pure_kernel PhysProof.CondensedMatter.DiracBerryPhase.diracHamiltonian_eigen_eq
assert_pure_kernel PhysProof.CondensedMatter.DiracBerryPhase.wilsonLoop_unit_gauge
assert_pure_kernel PhysProof.CondensedMatter.DiracBerryPhase.upperBand_wilsonLoop_arg
assert_pure_kernel
  PhysProof.CondensedMatter.DiracBerryPhase.massive_holonomy_physical_eq_neg_one_iff
assert_pure_kernel PhysProof.CondensedMatter.DiracBerryPhase.longStep_winds_once
assert_pure_kernel PhysProof.CondensedMatter.DiracBerryPhase.longStep_wilsonLoop
assert_pure_kernel PhysProof.CondensedMatter.DiracBerryPhase.longStep_wilsonLoop_arg
assert_pure_kernel PhysProof.CondensedMatter.DiracBerryPhase.three_le_of_winds_once
