import PhysProof.Physics.QFT.Antiparticles.RingWorlds

/-! Exact Places On A Ring — Without antiparticles, two devices in separate places, whose operations anticommute at one moment, can still send a signal that beats light. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ComplexConjugate Topology

namespace PhysProof.Antiparticles
open UnboundedOperator MeasurableMapPVMOnL2 RingWorld RingWorlds

namespace SharpRing

def modes : FermiModes ℤ Fock where
  mode := lower
  weight _ := 1
  weight_le _ := le_rfl
  mode_star j k := by
    rw [Complex.ofReal_one, one_smul, star_lower]
    exact lower_raise j k
  mode_mode := lower_lower

theorem smear_nothing {a : ℤ → ℂ} (ha : Summable fun k => ‖a k‖ ^ 2) :
    modes.smear a nothing = 0 := by
  have h := (modes.hasSum_smear ha).mapL (ContinuousLinearMap.apply ℂ Fock nothing)
  refine h.unique ?_
  convert hasSum_zero using 2 with k
  change conj (a k) • lower k nothing = 0
  rw [lower_nothing, smul_zero]

variable (T : ℝ) [hT : Fact (0 < T)]

def absorb (f : C(AddCircle T, ℂ)) : Fock →L[ℂ] Fock := modes.smear (AddCircle.fourierCoeff f)

theorem absorb_turn (s : ℝ) (f : C(AddCircle T, ℂ)) :
    (observable fun _ => 1).expOp s * absorb T f * (observable fun _ => 1).expOp (-s) =
      Complex.exp (-(Complex.I * s)) • absorb T f := by
  have hc : conj (Complex.exp (Complex.I * s)) = Complex.exp (-(Complex.I * s)) := by
    rw [← Complex.exp_conj]
    simp
  have h := modes.turn_smear (c := fun _ => Complex.exp (Complex.I * s))
    (fun k => by rw [hc, ← mul_one s]; exact turn_lower _ _ k) (summable_fourierCoeff f)
  refine h.trans ((modes.smear_scale _ _ (summable_fourierCoeff f)).trans ?_)
  rw [hc]
  rfl

def theory : ChargedTheory (AddCircle T) C(AddCircle T, ℂ) Fock :=
  { (withoutAntiparticles T).theory with
    emit := fun f => RingField.onAll (star (absorb T f))
    absorb := fun f => RingField.onAll (absorb T f)
    emit_adjoint := fun f x y => by
      change inner ℂ (star (absorb T f) (x : Fock)) (y : Fock) = inner ℂ (x : Fock) (absorb T f y)
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    emit_charge := fun f s x => turn_star _ (absorb_turn T s f) x }

theorem lowestEnergy : (theory T).LowestEnergy := by
  obtain ⟨E₀, h⟩ := (withoutAntiparticles T).lowestEnergy
  exact ⟨E₀, h⟩

theorem no_opposite : ¬ (theory T).OppositeChargeExists := by
  rintro ⟨x, hx, h⟩
  exact withoutAntiparticles_no_opposite T ⟨x, hx, fun s => h s⟩

theorem apart : (theory T).Apart (bump T) (farBump T) := by
  obtain ⟨h1, h2, τ, hτ, h⟩ := (withoutAntiparticles T).apart_bump
  exact ⟨h1, h2, τ, hτ, h⟩

theorem absorb_emit {f g : C(AddCircle T, ℂ)} (h : ∀ x, f x = 0 ∨ g x = 0) :
    absorb T f * star (absorb T g) + star (absorb T g) * absorb T f = 0 := by
  have h0 : ∫ x, g x * conj (f x) ∂AddCircle.haarAddCircle = 0 := by
    refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
    rcases h x with h | h <;> simp [h]
  have h1 := hasSum_overlap f g
  rw [h0] at h1
  have h2 := modes.smear_star_smear (summable_fourierCoeff f) (summable_fourierCoeff g) (z := 0)
    (by simpa only [modes, Complex.ofReal_one, mul_one] using h1)
  rwa [zero_smul] at h2

theorem absorb_absorb (f g : C(AddCircle T, ℂ)) :
    absorb T f * absorb T g + absorb T g * absorb T f = 0 :=
  modes.smear_smear (summable_fourierCoeff f) (summable_fourierCoeff g)

theorem no_overlap {a b : C(AddCircle T, ℂ)} (h : (theory T).OutOfReach a b 0) (x : AddCircle T) :
    b x = 0 ∨ a x = 0 := by
  by_contra hne
  push Not at hne
  have h1 := h x (subset_tsupport _ hne.2) x (subset_tsupport _ hne.1)
  rw [dist_self, abs_zero] at h1
  exact lt_irrefl _ h1

theorem atTime_zero (A : Fock →L[ℂ] Fock) : atTime (theory T).energy 0 A = A := by
  refine ContinuousLinearMap.ext fun x => ?_
  change (theory T).energy.expOp 0 (A ((theory T).energy.expOp (-0) x)) = _
  rw [neg_zero, BorelPVM.expOp_zero]
  rfl

theorem independent {a b : C(AddCircle T, ℂ)} (h : (theory T).OutOfReach a b 0) :
    (theory T).absorbAt 0 b ∘ₗ (theory T).emit a =
        (-1 : ℤˣ) • ((theory T).emit a ∘ₗ (theory T).absorbAt 0 b) ∧
      (theory T).absorbAt 0 b ∘ₗ (theory T).absorb a =
        (-1 : ℤˣ) • ((theory T).absorb a ∘ₗ (theory T).absorbAt 0 b) := by
  have h0 : (theory T).absorbAt 0 b = RingField.onAll (absorb T b) :=
    LinearMap.ext fun x => Subtype.ext
      (congrArg (fun A : Fock →L[ℂ] Fock => A x) (atTime_zero T (absorb T b)))
  rw [h0, Units.neg_smul, one_smul, Units.neg_smul, one_smul]
  refine ⟨LinearMap.ext fun x => Subtype.ext ?_, LinearMap.ext fun x => Subtype.ext ?_⟩
  · have h1 := congrArg (fun A : Fock →L[ℂ] Fock => A x) (absorb_emit T (no_overlap T h))
    exact eq_neg_of_add_eq_zero_left h1
  · have h1 := congrArg (fun A : Fock →L[ℂ] Fock => A x) (absorb_absorb T b a)
    exact eq_neg_of_add_eq_zero_left h1

def side (k : ℤ) : ℝ := if 0 ≤ k then 1 else -1

theorem half_round (k : ℤ) :
    Complex.exp (Complex.I * ((T / 2 * |freq T k| : ℝ) : ℂ)) *
      AddCircle.fourierCoeff (farBump T) k =
        Complex.I * side k * AddCircle.fourierCoeff (bump T) k := by
  have hT0 : T ≠ 0 := hT.out.ne'
  have h1 := fourierCoeff_later (T / 2) (farBump T) k
  rw [later_farBump] at h1
  have h2 : Complex.exp (Complex.I * ((T / 2 * freq T 0 : ℝ) : ℂ)) = Complex.I := by
    have e : T / 2 * freq T 0 = Real.pi / 2 := by
      rw [freq]
      field_simp
      push_cast
      ring
    rw [e, mul_comm]
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  have h3 : AddCircle.fourierCoeff (⇑(Complex.I • bump T)) k =
      Complex.I * AddCircle.fourierCoeff (bump T) k :=
    AddCircle.fourierCoeff_const_mul (bump T) _ k
  rw [h2, h3] at h1
  rw [side]
  by_cases hk : 0 ≤ k
  · rw [abs_of_nonneg (freq_nonneg T hk), ite_eq_left hk, ← h1, Complex.ofReal_one, mul_one, h1]
  · rw [abs_of_neg (freq_neg T hk), ite_eq_right hk]
    have h4 : Complex.exp (Complex.I * ((T / 2 * -freq T k : ℝ) : ℂ)) =
        -Complex.exp (Complex.I * ((T / 2 * freq T k : ℝ) : ℂ)) := by
      have e1 : T / 2 * -freq T k =
          T / 2 * freq T k + (-(k + 1) * (2 * Real.pi) + Real.pi) := by
        rw [freq]
        field_simp
        ring
      have e2 : Complex.I * ((T / 2 * -freq T k : ℝ) : ℂ) =
          Complex.I * ((T / 2 * freq T k : ℝ) : ℂ) +
            (((-(k + 1) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I) := by
        rw [e1]
        push_cast
        ring
      rw [e2, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,
        Complex.exp_pi_mul_I]
      ring
    rw [h4, neg_mul, ← h1, Complex.ofReal_neg, Complex.ofReal_one]
    ring

theorem norm_fourierCoeff_neg (k : ℤ) :
    ‖AddCircle.fourierCoeff (bump T) (-k)‖ = ‖AddCircle.fourierCoeff (bump T) k‖ := by
  have h : AddCircle.fourierCoeff (bump T) (-k) = conj (AddCircle.fourierCoeff (bump T) k) := by
    rw [AddCircle.fourierCoeff, AddCircle.fourierCoeff, ← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have hb : conj (bump T x) = bump T x := Complex.conj_ofReal _
    change AddCircle.fourier (- -k) x • bump T x = conj (AddCircle.fourier (-k) x • bump T x)
    rw [smul_eq_mul, smul_eq_mul, map_mul, hb, AddCircle.fourier_neg, AddCircle.fourier_neg]
  rw [h, RCLike.norm_conj]

theorem hasSum_side : HasSum (fun k => side k * ‖AddCircle.fourierCoeff (bump T) k‖ ^ 2)
    (‖AddCircle.fourierCoeff (bump T) 0‖ ^ 2) := by
  set w : ℤ → ℝ := fun k => ‖AddCircle.fourierCoeff (bump T) k‖ ^ 2 with hw
  have hs : Summable fun k => side k * w k := by
    refine Summable.of_norm_bounded (summable_fourierCoeff (bump T)) fun k => ?_
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
    refine mul_le_of_le_one_left (sq_nonneg _) ?_
    rw [side]
    split_ifs <;> simp
  obtain ⟨z, hz⟩ := hs
  have hz' : HasSum (fun k => side (-k) * w k) z := by
    refine ((Equiv.neg ℤ).hasSum_iff.mpr hz).congr_fun fun k => ?_
    change _ = side (-k) * ‖AddCircle.fourierCoeff (bump T) (-k)‖ ^ 2
    rw [norm_fourierCoeff_neg]
  have h1 := hz.add hz'
  have h2 : (fun k => side k * w k + side (-k) * w k) = fun k => if k = 0 then 2 * w 0 else 0 := by
    funext k
    rcases lt_trichotomy k 0 with h | h | h
    · simp [side, not_le.mpr h, h.le, h.ne]
    · subst h
      simp [side]
      ring
    · simp [side, h.le, not_le.mpr h, h.ne']
  rw [h2] at h1
  have h3 : z = w 0 := by linarith [h1.unique (hasSum_ite_eq 0 (2 * w 0))]
  rwa [h3] at hz

theorem influence_bump : (theory T).influence (T / 2) (bump T) (farBump T) =
    ‖AddCircle.fourierCoeff (bump T) 0‖ ^ 4 := by
  set a : ℤ → ℂ := fun k => Complex.I * side k * AddCircle.fourierCoeff (bump T) k with ha
  have h1 : (theory T).absorbAt (T / 2) (farBump T) = RingField.onAll (modes.smear a) := by
    have h := modes.turn_smear (U := (observable fun k => |freq T k|).expOp (T / 2))
      (V := (observable fun k => |freq T k|).expOp (-(T / 2)))
      (c := fun k => Complex.exp (Complex.I * ((T / 2 * |freq T k| : ℝ) : ℂ)))
      (fun k => by
        change _ * lower k * _ = _ • lower k
        rw [turn_lower, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul])
      (summable_fourierCoeff (farBump T))
    exact LinearMap.ext fun x => Subtype.ext (congrArg (fun A : Fock →L[ℂ] Fock => A x)
      (h.trans (congrArg modes.smear (funext fun k => half_round T k))))
  have h2 : ∀ k, ‖a k‖ = ‖AddCircle.fourierCoeff (bump T) k‖ := fun k => by
    rw [ha]
    change ‖Complex.I * side k * _‖ = _
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, side]
    split_ifs <;> simp
  have h3 : Summable fun k => ‖a k‖ ^ 2 := by
    simpa only [h2] using summable_fourierCoeff (bump T)
  have h4 : HasSum (fun k => conj (a k) * AddCircle.fourierCoeff (bump T) k *
      (modes.weight k : ℂ)) (-Complex.I * ((‖AddCircle.fourierCoeff (bump T) 0‖ ^ 2 : ℝ) : ℂ)) := by
    refine ((Complex.hasSum_ofReal.mpr (hasSum_side T)).mul_left (-Complex.I)).congr_fun fun k => ?_
    change conj (Complex.I * side k * _) * _ * ((1 : ℝ) : ℂ) = _
    rw [map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal, mul_assoc (-Complex.I * _),
      Complex.ofReal_one, mul_one, Complex.conj_mul', Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  have h5 := congrArg (fun A : Fock →L[ℂ] Fock => A nothing)
    (modes.smear_star_smear h3 (summable_fourierCoeff (bump T)) h4)
  have h6 : modes.smear a (star (absorb T (bump T)) nothing) +
      star (absorb T (bump T)) (modes.smear a nothing) =
        (-Complex.I * ((‖AddCircle.fourierCoeff (bump T) 0‖ ^ 2 : ℝ) : ℂ)) • nothing := h5
  rw [smear_nothing h3, map_zero, add_zero] at h6
  have h7 : (theory T).absorb (farBump T) (theory T).empty = 0 :=
    (theory T).silent (no_opposite T) _
  rw [(theory T).influence_of_silent ((theory T).absorbAt_empty_eq_zero
    ((theory T).click_empty_eq_zero h7 _)), ChargedTheory.click, h1]
  change ‖modes.smear a (star (absorb T (bump T)) nothing)‖ ^ 2 = _
  rw [h6, norm_smul, norm_nothing, mul_one, norm_mul, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  ring

theorem influence_ne_zero : (theory T).influence (T / 2) (bump T) (farBump T) ≠ 0 := by
  rw [influence_bump]
  exact pow_ne_zero 4 (norm_ne_zero_iff.mpr (fourierCoeff_bump T))

theorem ring_with_sharp_places :
    (∀ a b, (theory T).OutOfReach a b 0 →
      (theory T).absorbAt 0 b ∘ₗ (theory T).emit a =
          (-1 : ℤˣ) • ((theory T).emit a ∘ₗ (theory T).absorbAt 0 b) ∧
        (theory T).absorbAt 0 b ∘ₗ (theory T).absorb a =
          (-1 : ℤˣ) • ((theory T).absorb a ∘ₗ (theory T).absorbAt 0 b)) ∧
      (theory T).LowestEnergy ∧ (theory T).Delivers ∧ ¬ (theory T).OppositeChargeExists ∧
        (theory T).FasterThanLightSignal ∧ ¬ (theory T).SpeedLimit :=
  have hE := lowestEnergy T
  have hO := no_opposite T
  have hD : (theory T).Delivers :=
    ⟨bump T, farBump T, apart T, T / 2, half_pos hT.out, influence_ne_zero T⟩
  ⟨fun _ _ => independent T, hE, hD, hO,
    (theory T).fasterThanLightSignal_of_no_oppositeCharge_lowestEnergy_delivers hE hD hO,
    fun hS => hO ((theory T).oppositeChargeExists_of_speedLimit_lowestEnergy_delivers hS hE hD)⟩

theorem devices_unlinked_at_start {a b : C(AddCircle T, ℂ)} (h : (theory T).OutOfReach a b 0)
    (ε ε' : ℝ) (α β : ℂ) :
    deviceState (pulse (coupling (onField (atTime (theory T).energy 0 (absorb T b)))) ε'
        (either α β (sent (star (absorb T a)) ε nothing))) =
      deviceState (pulse (coupling (onField (atTime (theory T).energy 0 (absorb T b)))) ε'
        (either α β (up nothing))) :=
  (theory T).receiver_unchanged_of_exchange (independent T h).1 (independent T h).2 (fun _ => rfl)
    (fun _ => rfl) ε ε' α β

theorem sharp_devices_without_antiparticles_beat_light :
    (∀ t ε, excited (onField (atTime (theory T).energy t (absorb T (farBump T)))) ε
      (up nothing) = 0) ∧
      ∃ t > 0, (theory T).OutOfReach (bump T) (farBump T) t ∧
        ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ᶠ ε' in 𝓝[≠] (0 : ℝ),
          0 < excited (onField (atTime (theory T).energy t (absorb T (farBump T)))) ε'
            (sent (star (absorb T (bump T))) ε nothing) :=
  (theory T).switched_devices_beat_light_of_no_oppositeCharge_lowestEnergy_delivery
    (lowestEnergy T) (no_opposite T) (apart T) ⟨T / 2, influence_ne_zero T⟩ rfl rfl fun _ => rfl

end SharpRing

assert_pure_kernel SharpRing.influence_bump
assert_pure_kernel SharpRing.ring_with_sharp_places
assert_pure_kernel SharpRing.devices_unlinked_at_start
assert_pure_kernel SharpRing.sharp_devices_without_antiparticles_beat_light

end PhysProof.Antiparticles
