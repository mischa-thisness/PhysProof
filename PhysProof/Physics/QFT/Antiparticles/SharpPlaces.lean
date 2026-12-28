import PhysProof.Physics.QFT.Antiparticles.FourWorlds

/-! Sharp Places — In a toy world with a lowest energy and without antiparticles, devices that are exactly where their labels say, and independent at time zero, still send a signal that beats light. -/

noncomputable section
open MeasureTheory Set Function
open scoped FourierTransform ComplexConjugate

namespace PhysProof.Antiparticles
open UnboundedOperator

namespace FourWorlds

def sharp : FreeCharge ℝ Device (volume : Measure ℝ) where
  freq p := 2 * Real.pi * |p|
  unit _ := 1
  measurable_freq := by fun_prop
  measurable_unit := measurable_const
  place f := tsupport f
  particle := everyWave
  antiparticle _ := 0
  particle_unit _ := ae_of_all _ fun _ => Or.inr rfl
  antiparticle_unit _ := by
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with p hp
    exact Or.inl hp

theorem sharp_response_zero {a b : Device} (h : sharp.theory.OutOfReach a b 0) :
    sharp.response 0 a b = 0 := by
  have hv := vanishes_of_outOfReach h
  refine sub_eq_zero.mpr (Eq.trans ?_ (inner_zero_left _).symm)
  refine (inner_wave 0 (everyWave_coeFn b) (everyWave_coeFn a)).trans ?_
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun p => ?_)) (overlap_fourier b a 0 fun x => ?_)
  · simp [phaseSymbol]
  · by_cases hx : x ∈ tsupport a
    · exact Or.inl (hv x hx)
    · exact Or.inr (image_eq_zero_of_notMem_tsupport hx)

theorem sharp_independent {a b : Device} (h : sharp.theory.OutOfReach a b 0) :
    sharp.theory.absorbAt 0 b ∘ₗ sharp.theory.emit a =
        sharp.theory.emit a ∘ₗ sharp.theory.absorbAt 0 b ∧
      sharp.theory.absorbAt 0 b ∘ₗ sharp.theory.absorb a =
        sharp.theory.absorb a ∘ₗ sharp.theory.absorbAt 0 b :=
  ⟨by rw [sharp.absorbAt_emit, sharp_response_zero h, zero_smul, add_zero],
    sharp.absorbAt_absorb 0 a b⟩

theorem fourier_here_neg (p : ℝ) : 𝓕 here (-p) = 𝓕 here p := by
  have he : (here : ℝ → ℂ) ∘ (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ) = here := by
    funext x
    change here (-x) = here x
    rw [here_apply, here_apply]
    exact congrArg Complex.ofReal (bump.neg x)
  have h := Real.fourier_comp_linearIsometry (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ)
    (here : ℝ → ℂ) p
  rw [he] at h
  exact h.symm

def echo (p : ℝ) : ℂ :=
  inner ℂ (phaseSymbol (fun q => 2 * Real.pi * q) (-6) p * 𝓕 here p) (𝓕 here p)

def meeting (p : ℝ) : ℂ := inner ℂ (phaseSymbol sharp.freq 3 p * 𝓕 there p) (𝓕 here p)

theorem integral_echo : ∫ p, echo p = 0 := by
  refine overlap_fourier here here (-6) fun x => ?_
  by_contra h
  rw [not_or] at h
  have h1 := abs_le.mp (by simpa using tsupport_here (subset_tsupport _ h.1) : |x + -6| ≤ 1)
  have h2 := abs_le.mp (by simpa using tsupport_here (subset_tsupport _ h.2) : |x| ≤ 1)
  linarith [h1.1, h2.2]

theorem integrable_wave (F : FreeCharge ℝ Device (volume : Measure ℝ)) (t : ℝ) (f g : Device) :
    Integrable fun p => inner ℂ (phaseSymbol F.freq t p * 𝓕 f p) (𝓕 g p) := by
  refine (L2.integrable_inner (𝕜 := ℂ) (F.wave t (everyWave f)) (everyWave g)).congr ?_
  filter_upwards [phaseL2_coeFn F.freq F.measurable_freq t (everyWave f), everyWave_coeFn f,
    everyWave_coeFn g] with p h1 h2 h3
  have h1' : F.wave t (everyWave f) p = phaseSymbol F.freq t p * everyWave f p := h1
  rw [h1', h2, h3]

theorem meeting_of_nonneg {p : ℝ} (h : 0 ≤ p) : meeting p = ((‖𝓕 here p‖ ^ 2 : ℝ) : ℂ) := by
  have hf : phaseSymbol sharp.freq 3 p = phaseSymbol (fun q => 2 * Real.pi * q) 3 p := by
    simp only [phaseSymbol, sharp, abs_of_nonneg h]
  rw [meeting, hf, fourier_there, inner_self_eq_norm_sq_to_K]
  norm_cast

theorem meeting_of_nonpos {p : ℝ} (h : p ≤ 0) : meeting p = echo p := by
  have hf : phaseSymbol sharp.freq 3 p =
      phaseSymbol (fun q => 2 * Real.pi * q) (-6) p *
        phaseSymbol (fun q => 2 * Real.pi * q) 3 p := by
    simp only [phaseSymbol, sharp, abs_of_nonpos h, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [meeting, echo, hf, mul_assoc, fourier_there]

theorem echo_neg_re (p : ℝ) : (echo (-p)).re = (echo p).re := by
  have hc : phaseSymbol (fun q => 2 * Real.pi * q) (-6) (-p) =
      conj (phaseSymbol (fun q => 2 * Real.pi * q) (-6) p) := by
    simp only [phaseSymbol, ← Complex.exp_conj]
    rw [map_mul, Complex.conj_I, Complex.conj_ofReal]
    congr 1
    push_cast
    ring
  have h1 : ∀ z w : ℂ, inner ℂ (z * w) w = conj z * ((‖w‖ ^ 2 : ℝ) : ℂ) := fun z w => by
    rw [← smul_eq_mul, inner_smul_left, inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [echo, echo, hc, fourier_here_neg, h1, h1, Complex.conj_conj, Complex.re_mul_ofReal,
    Complex.re_mul_ofReal, Complex.conj_re]

theorem meeting_sum (p : ℝ) :
    (meeting p).re + (meeting (-p)).re = ‖𝓕 here p‖ ^ 2 + (echo p).re := by
  rcases le_total 0 p with h | h
  · rw [meeting_of_nonneg h, meeting_of_nonpos (neg_nonpos.mpr h), echo_neg_re, Complex.ofReal_re]
  · rw [meeting_of_nonpos h, meeting_of_nonneg (neg_nonneg.mpr h), fourier_here_neg,
      Complex.ofReal_re, add_comm]

theorem sharp_overlap :
    inner ℂ (sharp.wave 3 (sharp.particle there)) (sharp.particle here) ≠ 0 := by
  have hw : inner ℂ (sharp.wave 3 (sharp.particle there)) (sharp.particle here) =
      ∫ p, meeting p := inner_wave 3 (everyWave_coeFn there) (everyWave_coeFn here)
  rw [hw]
  intro h0
  have hm : Integrable meeting := integrable_wave sharp 3 there here
  have he : Integrable echo := integrable_wave emptySea (-6) here here
  have hmr : ∫ p, (meeting p).re = 0 := by simpa [h0] using integral_re hm
  have her : ∫ p, (echo p).re = 0 := by simpa [integral_echo] using integral_re he
  have hsq : Integrable fun p : ℝ => ‖𝓕 here p‖ ^ 2 := by
    simpa using ((𝓕 here).memLp 2 two_ne_zero (volume : Measure ℝ)).integrable_norm_pow two_ne_zero
  have hmi : Integrable fun p => (meeting p).re := hm.re
  have hei : Integrable fun p => (echo p).re := he.re
  have h1 : ∫ p, ((meeting p).re + (meeting (-p)).re) = ∫ p, (‖𝓕 here p‖ ^ 2 + (echo p).re) :=
    integral_congr_ae (ae_of_all _ meeting_sum)
  have h2 : ∫ p, (meeting (-p)).re = ∫ p, (meeting p).re :=
    integral_neg_eq_self (fun p => (meeting p).re) volume
  rw [integral_add hmi hmi.comp_neg, integral_add hsq hei, h2, hmr, her, add_zero, add_zero] at h1
  have h3 := (integral_eq_zero_iff_of_nonneg (fun p => sq_nonneg ‖𝓕 here p‖) hsq).mp h1.symm
  refine not_ae_zero (w := fun _ => 1) (fun _ _ => one_ne_zero) ?_
  filter_upwards [h3] with p hp
  have h4 : ‖𝓕 here p‖ = 0 := by simpa using hp
  simp [norm_eq_zero.mp h4]

theorem world_with_sharp_places :
    (∀ a b, sharp.theory.OutOfReach a b 0 →
      sharp.theory.absorbAt 0 b ∘ₗ sharp.theory.emit a =
          sharp.theory.emit a ∘ₗ sharp.theory.absorbAt 0 b ∧
        sharp.theory.absorbAt 0 b ∘ₗ sharp.theory.absorb a =
          sharp.theory.absorb a ∘ₗ sharp.theory.absorbAt 0 b) ∧
      sharp.theory.LowestEnergy ∧ sharp.theory.Delivers ∧ ¬ sharp.theory.OppositeChargeExists ∧
        sharp.theory.FasterThanLightSignal ∧ ¬ sharp.theory.SpeedLimit := by
  have hE := lowestEnergy_of_abs sharp fun _ => rfl
  have hD := delivers_of_overlap (F := sharp) (fun _ => rfl) rfl sharp_overlap
  have hO := sharp.no_opposite fun _ => rfl
  exact ⟨fun _ _ => sharp_independent, hE, hD, hO,
    sharp.theory.fasterThanLightSignal_of_no_oppositeCharge_lowestEnergy_delivers hE hD hO,
    fun hS => hO (sharp.theory.oppositeChargeExists_of_speedLimit_lowestEnergy_delivers hS hE hD)⟩

end FourWorlds

assert_pure_kernel FourWorlds.sharp_independent
assert_pure_kernel FourWorlds.sharp_overlap
assert_pure_kernel FourWorlds.world_with_sharp_places

end PhysProof.Antiparticles
