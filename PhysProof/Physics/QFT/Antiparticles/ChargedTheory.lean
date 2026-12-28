import PhysProof.Physics.QFT.Antiparticles.SilentDetector

/-! Antiparticles From The Speed Limit — An exact speed limit, a lowest energy and a charge that can be sent force states of opposite charge. -/

noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate

namespace PhysProof.Antiparticles
open BorelPVM

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure ChargedTheory (X Dev H : Type*) [PseudoMetricSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] where
  energy : BorelPVM H
  charge : BorelPVM H
  vacuum : H
  domain : Submodule ℂ H
  place : Dev → Set X
  emit : Dev → domain →ₗ[ℂ] domain
  absorb : Dev → domain →ₗ[ℂ] domain
  norm_vacuum : ‖vacuum‖ = 1
  vacuum_mem : vacuum ∈ domain
  dense_domain : Dense (domain : Set H)
  energy_vacuum (t : ℝ) : energy.expOp t vacuum = vacuum
  charge_vacuum (s : ℝ) : charge.expOp s vacuum = vacuum
  energy_charge (t s : ℝ) (x : H) :
    energy.expOp t (charge.expOp s x) = charge.expOp s (energy.expOp t x)
  energy_mem (t : ℝ) {x : H} (hx : x ∈ domain) : energy.expOp t x ∈ domain
  charge_mem (s : ℝ) {x : H} (hx : x ∈ domain) : charge.expOp s x ∈ domain
  emit_adjoint (d : Dev) (x y : domain) :
    inner ℂ (emit d x : H) (y : H) = inner ℂ (x : H) (absorb d y : H)
  emit_charge (d : Dev) (s : ℝ) (x : domain) :
    charge.expOp s (emit d x) =
      Complex.exp (Complex.I * s) • (emit d ⟨charge.expOp s x, charge_mem s x.2⟩ : H)

namespace ChargedTheory

variable {X Dev H : Type*} [PseudoMetricSpace X] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] (T : ChargedTheory X Dev H)

def empty : T.domain := ⟨T.vacuum, T.vacuum_mem⟩

def evolve (t : ℝ) : T.domain →ₗ[ℂ] T.domain :=
  (T.energy.expOp t).toLinearMap.restrict fun _ hx => T.energy_mem t hx

def absorbAt (t : ℝ) (d : Dev) : T.domain →ₗ[ℂ] T.domain :=
  T.evolve t ∘ₗ T.absorb d ∘ₗ T.evolve (-t)

def click (t : ℝ) (d : Dev) (x : T.domain) : ℝ := ‖T.absorbAt t d x‖ ^ 2

def OutOfReach (a b : Dev) (t : ℝ) : Prop :=
  ∀ p ∈ T.place a, ∀ q ∈ T.place b, |t| < dist p q

def influence (t : ℝ) (a b : Dev) : ℝ :=
  T.click t b (T.emit a T.empty) -
    (inner ℂ (T.absorbAt t b T.empty : H)
      (T.absorbAt t b (T.absorb a (T.emit a T.empty)) : H)).re

def SpeedLimit : Prop :=
  ∀ a b t, T.OutOfReach a b t → ∃ σ : ℤˣ,
    T.absorbAt t b ∘ₗ T.emit a = σ • (T.emit a ∘ₗ T.absorbAt t b) ∧
      T.absorbAt t b ∘ₗ T.absorb a = σ • (T.absorb a ∘ₗ T.absorbAt t b)

def LowestEnergy : Prop := ∃ E₀, EnergyAbove T.energy E₀

def Apart (a b : Dev) : Prop :=
  (T.place a).Nonempty ∧ (T.place b).Nonempty ∧
    ∃ τ > 0, ∀ p ∈ T.place a, ∀ q ∈ T.place b, τ ≤ dist p q

def Delivers : Prop :=
  ∃ a b, T.Apart a b ∧ ∃ t > 0, T.influence t a b ≠ 0

def OppositeCharge (x : H) : Prop :=
  x ≠ 0 ∧ ∀ s : ℝ, T.charge.expOp s x = Complex.exp (-(Complex.I * s)) • x

def OppositeChargeExists : Prop := ∃ x, T.OppositeCharge x

def FasterThanLightSignal : Prop :=
  ∃ a b, T.Apart a b ∧ ∃ t > 0, T.OutOfReach a b t ∧
    T.click t b T.empty = 0 ∧ 0 < T.click t b (T.emit a T.empty)

def EarlyInfluence : Prop :=
  ∃ a b, T.Apart a b ∧ ∃ t > 0, T.OutOfReach a b t ∧ T.influence t a b ≠ 0

theorem coe_evolve (t : ℝ) (x : T.domain) : (T.evolve t x : H) = T.energy.expOp t x := rfl

theorem coe_absorbAt (t : ℝ) (d : Dev) (x : T.domain) :
    (T.absorbAt t d x : H) = T.energy.expOp t (T.absorb d (T.evolve (-t) x)) := rfl

theorem evolve_empty (t : ℝ) : T.evolve t T.empty = T.empty :=
  Subtype.ext (T.energy_vacuum t)

theorem absorbAt_empty (t : ℝ) (d : Dev) :
    (T.absorbAt t d T.empty : H) = T.energy.expOp t (T.absorb d T.empty) := by
  rw [coe_absorbAt, evolve_empty]

theorem inner_expOp_left (E : BorelPVM H) (t : ℝ) (x y : H) :
    inner ℂ (E.expOp t x) y = inner ℂ x (E.expOp (-t) y) := by
  rw [← ContinuousLinearMap.adjoint_inner_right, E.expOp_adjoint]

theorem expOp_neg_cancel (E : BorelPVM H) (t : ℝ) (x : H) :
    E.expOp t (E.expOp (-t) x) = x := by
  have h := congrArg (fun A : H →L[ℂ] H => A x) (E.expOp_comp t (-t))
  simpa [E.expOp_zero] using h

theorem norm_expOp (E : BorelPVM H) (t : ℝ) (x : H) : ‖E.expOp t x‖ = ‖x‖ := by
  have h := E.expOp_inner_preserving t x x
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by exact_mod_cast h)

theorem eq_of_inner_domain {x y : H} (h : ∀ w : T.domain, inner ℂ (w : H) x = inner ℂ (w : H) y) :
    x = y :=
  T.dense_domain.eq_of_inner_right ℂ fun w hw => h ⟨w, hw⟩

theorem absorb_charge (d : Dev) (s : ℝ) (x : T.domain) :
    T.charge.expOp s (T.absorb d x) =
      Complex.exp (-(Complex.I * s)) •
        (T.absorb d ⟨T.charge.expOp s x, T.charge_mem s x.2⟩ : H) := by
  refine T.eq_of_inner_domain fun w => ?_
  have h := T.emit_charge d (-s) w
  have he := T.emit_adjoint d ⟨T.charge.expOp (-s) w, T.charge_mem (-s) w.2⟩ x
  have hs : (starRingEnd ℂ) (Complex.exp (Complex.I * ((-s : ℝ) : ℂ))) =
      Complex.exp (Complex.I * s) := by
    rw [← Complex.exp_conj]
    simp
  have hn : inner ℂ (T.emit d w : H) (T.charge.expOp s x) =
      Complex.exp (Complex.I * s) *
        inner ℂ (T.emit d ⟨T.charge.expOp (-s) w, T.charge_mem (-s) w.2⟩ : H) (x : H) := by
    have h1 := inner_expOp_left T.charge (-s) (T.emit d w : H) (x : H)
    rw [neg_neg] at h1
    rw [← h1, h, inner_smul_left, hs]
  have h2 := T.emit_adjoint d w ⟨T.charge.expOp s x, T.charge_mem s x.2⟩
  have h3 := inner_expOp_left T.charge (-s) (w : H) (T.absorb d x : H)
  rw [neg_neg] at h3
  rw [inner_smul_right, ← h2, ← h3, ← he]
  change _ = Complex.exp (-(Complex.I * s)) * inner ℂ (T.emit d w : H) (T.charge.expOp s x)
  rw [hn, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]

theorem absorbAt_eq_zero_iff (t : ℝ) (d : Dev) (x : T.domain) :
    T.absorbAt t d x = 0 ↔
      ∀ w : T.domain, inner ℂ (T.emit d w : H) (T.energy.expOp (-t) x) = 0 := by
  constructor
  · intro h w
    have h0 : (T.absorb d (T.evolve (-t) x) : H) = 0 := by
      have := congrArg (fun y : T.domain => T.energy.expOp (-t) (y : H)) h
      have hc := expOp_neg_cancel T.energy (-t) (T.absorb d (T.evolve (-t) x) : H)
      rw [neg_neg] at hc
      rw [← hc]
      simpa [coe_absorbAt] using this
    exact (T.emit_adjoint d w (T.evolve (-t) x)).trans (by rw [h0, inner_zero_right])
  · intro h
    have h0 : (T.absorb d (T.evolve (-t) x) : H) = 0 := T.eq_of_inner_domain fun w => by
      rw [inner_zero_right]
      exact (T.emit_adjoint d w (T.evolve (-t) x)).symm.trans (h w)
    exact Subtype.ext (by rw [coe_absorbAt, h0, map_zero]; rfl)

theorem silent_forever (hE : T.LowestEnergy) (d : Dev) (x : T.domain) {t₁ t₂ : ℝ}
    (ht : t₁ < t₂) (h : ∀ t ∈ Ioo t₁ t₂, T.absorbAt t d x = 0) (t : ℝ) :
    T.absorbAt t d x = 0 := by
  obtain ⟨E₀, hE₀⟩ := hE
  rw [absorbAt_eq_zero_iff]
  intro w
  refine inner_expOp_eq_zero hE₀ (neg_lt_neg ht) _ _ (fun s hs => ?_) (-t)
  have := (T.absorbAt_eq_zero_iff (-s) d x).mp
    (h (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩) w
  rwa [neg_neg] at this

theorem click_pos_iff (t : ℝ) (d : Dev) (x : T.domain) :
    0 < T.click t d x ↔ T.absorbAt t d x ≠ 0 := by
  unfold click
  rw [sq_pos_iff, norm_ne_zero_iff]

theorem responds_at_once (hE : T.LowestEnergy) (d : Dev) (x : T.domain)
    (h : ∃ t, 0 < T.click t d x) {t₁ t₂ : ℝ} (ht : t₁ < t₂) :
    ∃ t ∈ Ioo t₁ t₂, 0 < T.click t d x := by
  by_contra hne
  push Not at hne
  obtain ⟨t, h⟩ := h
  refine (T.click_pos_iff t d x).mp h (T.silent_forever hE d x ht (fun s hs => ?_) t)
  by_contra h0
  exact absurd ((T.click_pos_iff s d x).mpr h0) (not_lt.mpr (hne s hs))

theorem action_shows_at_once_or_never_of_lowestEnergy (hE : T.LowestEnergy) (d : Dev)
    {ι : Type*} (s : Finset ι) (x : ι → T.domain) (h : ∃ t, 0 < ∑ i ∈ s, T.click t d (x i))
    {t₁ t₂ : ℝ} (ht : t₁ < t₂) :
    ∃ t ∈ Ioo t₁ t₂, 0 < ∑ i ∈ s, T.click t d (x i) := by
  obtain ⟨t, h⟩ := h
  obtain ⟨i, hi, hpos⟩ := (Finset.sum_pos_iff_of_nonneg fun i _ => sq_nonneg _).mp h
  obtain ⟨r, hr, hrpos⟩ := T.responds_at_once hE d (x i) ⟨t, hpos⟩ ht
  exact ⟨r, hr, (Finset.sum_pos_iff_of_nonneg fun i _ => sq_nonneg _).mpr ⟨i, hi, hrpos⟩⟩

theorem click_empty_eq_zero {d : Dev} (h : T.absorb d T.empty = 0) (t : ℝ) :
    T.click t d T.empty = 0 := by
  have h0 : T.absorbAt t d T.empty = 0 := Subtype.ext (by
    rw [absorbAt_empty, h, ZeroMemClass.coe_zero, map_zero])
  rw [click, h0, norm_zero, zero_pow two_ne_zero]

theorem signal_of_silent_detector (hE : T.LowestEnergy) {a b : Dev} (hap : T.Apart a b)
    (hD : ∃ t, T.absorbAt t b (T.emit a T.empty) ≠ 0) (hs : T.absorb b T.empty = 0) :
    T.FasterThanLightSignal := by
  obtain ⟨t, ht⟩ := hD
  obtain ⟨τ, hτ, hab⟩ := hap.2.2
  obtain ⟨s, hs', hpos⟩ := T.responds_at_once hE b (T.emit a T.empty)
    ⟨t, (T.click_pos_iff t b _).mpr ht⟩ hτ
  refine ⟨a, b, hap, s, hs'.1, fun p hp q hq => ?_, T.click_empty_eq_zero hs s, hpos⟩
  rw [abs_of_pos hs'.1]
  exact hs'.2.trans_le (hab p hp q hq)

theorem detector_clicks_in_the_dark (hN : ¬ T.FasterThanLightSignal) (hE : T.LowestEnergy)
    {a b : Dev} (hap : T.Apart a b) (hD : ∃ t, T.absorbAt t b (T.emit a T.empty) ≠ 0) :
    T.absorb b T.empty ≠ 0 :=
  fun hs => hN (T.signal_of_silent_detector hE hap hD hs)

theorem dark_click_leaves_opposite_charge (d : Dev) (h : T.absorb d T.empty ≠ 0) :
    T.OppositeCharge (T.absorb d T.empty) := by
  refine ⟨fun h0 => h (Subtype.ext h0), fun s => ?_⟩
  have he : (⟨T.charge.expOp s T.empty, T.charge_mem s T.empty.2⟩ : T.domain) = T.empty :=
    Subtype.ext (T.charge_vacuum s)
  rw [T.absorb_charge, he]

theorem silent (hA : ¬ T.OppositeChargeExists) (d : Dev) : T.absorb d T.empty = 0 := by
  by_contra h
  exact hA ⟨_, T.dark_click_leaves_opposite_charge d h⟩

theorem absorbAt_empty_eq_zero {t : ℝ} {d : Dev} (h : T.click t d T.empty = 0) :
    T.absorbAt t d T.empty = 0 := by
  by_contra hne
  exact absurd h ((T.click_pos_iff t d _).mpr hne).ne'

theorem influence_of_silent {t : ℝ} {b : Dev} (h : T.absorbAt t b T.empty = 0) (a : Dev) :
    T.influence t a b = T.click t b (T.emit a T.empty) := by
  rw [influence, h, ZeroMemClass.coe_zero, inner_zero_left, Complex.zero_re, sub_zero]

theorem influence_second_order (a b : Dev) (t ε : ℝ) :
    T.click t b (T.empty - ((ε ^ 2 / 2 : ℝ) : ℂ) • T.absorb a (T.emit a T.empty)) +
      T.click t b (-(Complex.I * ε) • T.emit a T.empty) =
    T.click t b T.empty + ε ^ 2 * T.influence t a b +
      ε ^ 4 / 4 * T.click t b (T.absorb a (T.emit a T.empty)) := by
  set u := T.absorbAt t b T.empty with hu
  set v := T.absorbAt t b (T.absorb a (T.emit a T.empty)) with hv
  set w := T.absorbAt t b (T.emit a T.empty) with hw
  have h1 : ‖u - ((ε ^ 2 / 2 : ℝ) : ℂ) • v‖ ^ 2 =
      ‖u‖ ^ 2 - 2 * (ε ^ 2 / 2 * (inner ℂ u v).re) + (ε ^ 2 / 2) ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right, norm_smul, Complex.norm_real, mul_pow,
      Real.norm_eq_abs, sq_abs]
    change ‖u‖ ^ 2 - 2 * (((ε ^ 2 / 2 : ℝ) : ℂ) * inner ℂ u v).re + _ = _
    rw [Complex.re_ofReal_mul]
  have h2 : ‖-(Complex.I * ε) • w‖ ^ 2 = ε ^ 2 * ‖w‖ ^ 2 := by
    rw [norm_smul, mul_pow, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  rw [click, click, map_sub, map_smul, map_smul, h1, h2]
  change _ = ‖u‖ ^ 2 + ε ^ 2 * (‖w‖ ^ 2 - (inner ℂ u v).re) + ε ^ 4 / 4 * ‖v‖ ^ 2
  ring

theorem reached_of_influence {t : ℝ} {a b : Dev} (h : T.influence t a b ≠ 0)
    (hs : T.absorb b T.empty = 0) : T.absorbAt t b (T.emit a T.empty) ≠ 0 := by
  rw [T.influence_of_silent (T.absorbAt_empty_eq_zero (T.click_empty_eq_zero hs t))] at h
  exact (T.click_pos_iff t b _).mp (lt_of_le_of_ne (sq_nonneg _) h.symm)

theorem never_found_of_no_oppositeCharge_lowestEnergy_not_delivers (hE : T.LowestEnergy)
    (hA : ¬ T.OppositeChargeExists) (hD : ¬ T.Delivers) {a b : Dev} (hap : T.Apart a b) (t : ℝ) :
    T.click t b (T.emit a T.empty) = 0 := by
  have h : ∀ s ∈ Ioo (0 : ℝ) 1, T.absorbAt s b (T.emit a T.empty) = 0 := fun s hs => by
    by_contra hne
    refine hD ⟨a, b, hap, s, hs.1, ?_⟩
    rw [T.influence_of_silent (T.absorbAt_empty_eq_zero (T.click_empty_eq_zero (T.silent hA b) s))]
    exact ((T.click_pos_iff s b _).mpr hne).ne'
  rw [click, T.silent_forever hE b _ zero_lt_one h t, norm_zero, zero_pow two_ne_zero]

theorem oppositeCharge_of_delay_lowestEnergy_influence (hE : T.LowestEnergy) {a b : Dev}
    {t₁ t₂ : ℝ} (ht : t₁ < t₂)
    (hN : ∀ t ∈ Ioo t₁ t₂, T.click t b T.empty = 0 → T.click t b (T.emit a T.empty) = 0)
    (hD : ∃ t, T.influence t a b ≠ 0) : T.OppositeCharge (T.absorb b T.empty) := by
  refine T.dark_click_leaves_opposite_charge b fun hs => ?_
  obtain ⟨t, h⟩ := hD
  obtain ⟨s, hs', hpos⟩ := T.responds_at_once hE b (T.emit a T.empty)
    ⟨t, (T.click_pos_iff t b _).mpr (T.reached_of_influence h hs)⟩ ht
  exact hpos.ne' (hN s hs' (T.click_empty_eq_zero hs s))

theorem fasterThanLightSignal_of_no_oppositeCharge_lowestEnergy_delivers (hE : T.LowestEnergy)
    (hD : T.Delivers) (hA : ¬ T.OppositeChargeExists) : T.FasterThanLightSignal := by
  obtain ⟨a, b, hap, t, _, ht⟩ := hD
  exact T.signal_of_silent_detector hE hap ⟨t, T.reached_of_influence ht (T.silent hA b)⟩
    (T.silent hA b)

theorem influence_of_commutator {t : ℝ} {a b : Dev} {c : ℂ}
    (h1 : T.absorbAt t b ∘ₗ T.emit a = T.emit a ∘ₗ T.absorbAt t b + c • LinearMap.id)
    (h2 : T.absorbAt t b ∘ₗ T.absorb a = T.absorb a ∘ₗ T.absorbAt t b) :
    T.influence t a b =
      (conj c * inner ℂ T.vacuum (T.absorbAt t b (T.emit a T.empty) : H)).re := by
  have e1 : (T.emit a (T.absorbAt t b T.empty) : H) =
      T.absorbAt t b (T.emit a T.empty) - c • T.vacuum := by
    rw [eq_sub_iff_add_eq]
    exact (congrArg Subtype.val (LinearMap.congr_fun h1 T.empty)).symm
  have e2 : T.absorbAt t b (T.absorb a (T.emit a T.empty)) =
      T.absorb a (T.absorbAt t b (T.emit a T.empty)) := LinearMap.congr_fun h2 _
  rw [influence, click, e2, ← T.emit_adjoint, e1, inner_sub_left, inner_self_eq_norm_sq_to_K,
    inner_smul_left, Complex.sub_re]
  have h3 : (((‖(T.absorbAt t b (T.emit a T.empty) : H)‖ : ℝ) : ℂ) ^ 2).re =
      ‖(T.absorbAt t b (T.emit a T.empty) : H)‖ ^ 2 := by norm_cast
  refine (congrArg (‖(T.absorbAt t b (T.emit a T.empty) : H)‖ ^ 2 - ·)
    (congrArg (· - _) h3)).trans (sub_sub_cancel _ _)

theorem influence_eq_zero {t : ℝ} {a b : Dev} {σ : ℤˣ}
    (h1 : T.absorbAt t b ∘ₗ T.emit a = σ • (T.emit a ∘ₗ T.absorbAt t b))
    (h2 : T.absorbAt t b ∘ₗ T.absorb a = σ • (T.absorb a ∘ₗ T.absorbAt t b)) :
    T.influence t a b = 0 := by
  have e1 : ∀ x, T.absorbAt t b (T.emit a x) = σ • T.emit a (T.absorbAt t b x) := fun x =>
    LinearMap.congr_fun h1 x
  have e2 : ∀ x, T.absorbAt t b (T.absorb a x) = σ • T.absorb a (T.absorbAt t b x) := fun x =>
    LinearMap.congr_fun h2 x
  have h3 : T.absorbAt t b (T.absorb a (T.emit a T.empty)) =
      T.absorb a (T.emit a (T.absorbAt t b T.empty)) := by
    rw [e2, e1]
    rcases Int.units_eq_one_or σ with h | h <;> simp [h]
  have h4 : T.click t b (T.emit a T.empty) =
      ‖(T.emit a (T.absorbAt t b T.empty) : H)‖ ^ 2 := by
    rw [click, e1]
    rcases Int.units_eq_one_or σ with h | h <;> simp [h]
  rw [influence, h4, h3, ← T.emit_adjoint, inner_self_eq_norm_sq_to_K, sub_eq_zero]
  norm_cast

theorem earlyInfluence_of_signal (h : T.FasterThanLightSignal) : T.EarlyInfluence := by
  obtain ⟨a, b, hap, t, ht, hr, h0, hpos⟩ := h
  refine ⟨a, b, hap, t, ht, hr, ?_⟩
  rw [T.influence_of_silent (T.absorbAt_empty_eq_zero h0)]
  exact hpos.ne'

theorem no_earlyInfluence_of_speedLimit (hS : T.SpeedLimit) : ¬ T.EarlyInfluence := by
  rintro ⟨a, b, _, t, _, hr, hne⟩
  obtain ⟨σ, h1, h2⟩ := hS a b t hr
  exact hne (T.influence_eq_zero h1 h2)

theorem oppositeCharge_of_noSignal_lowestEnergy_delivers (hN : ¬ T.FasterThanLightSignal)
    (hE : T.LowestEnergy) (hD : T.Delivers) : ∃ d, T.OppositeCharge (T.absorb d T.empty) := by
  obtain ⟨a, b, hap, t, _, ht⟩ := hD
  exact ⟨b, T.dark_click_leaves_opposite_charge b fun hs =>
    hN (T.signal_of_silent_detector hE hap ⟨t, T.reached_of_influence ht hs⟩ hs)⟩

theorem oppositeCharge_of_noEarlyInfluence_lowestEnergy_delivers (hN : ¬ T.EarlyInfluence)
    (hE : T.LowestEnergy) (hD : T.Delivers) : ∃ d, T.OppositeCharge (T.absorb d T.empty) :=
  T.oppositeCharge_of_noSignal_lowestEnergy_delivers
    (fun h => hN (T.earlyInfluence_of_signal h)) hE hD

theorem oppositeCharge_of_speedLimit_lowestEnergy_delivers (hS : T.SpeedLimit) (hE : T.LowestEnergy)
    (hD : T.Delivers) : ∃ d, T.OppositeCharge (T.absorb d T.empty) :=
  T.oppositeCharge_of_noEarlyInfluence_lowestEnergy_delivers
    (T.no_earlyInfluence_of_speedLimit hS) hE hD

theorem oppositeChargeExists_of_speedLimit_lowestEnergy_delivers (hS : T.SpeedLimit)
    (hE : T.LowestEnergy) (hD : T.Delivers) : T.OppositeChargeExists :=
  (T.oppositeCharge_of_speedLimit_lowestEnergy_delivers hS hE hD).imp' _ fun _ h => h

theorem neutral_of_emit_eq_absorb (d : Dev) (h : T.emit d = T.absorb d) : T.emit d = 0 := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  have h1 := T.emit_charge d (Real.pi / 2) x
  have h2 := T.absorb_charge d (Real.pi / 2) x
  rw [← h] at h2
  set y : H := (T.emit d ⟨T.charge.expOp (Real.pi / 2) x, T.charge_mem _ x.2⟩ : H) with hy
  have hI : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [mul_comm]
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  rw [Complex.exp_neg, hI, Complex.inv_I] at h2
  rw [hI] at h1
  have h3 : (2 * Complex.I) • y = 0 := by
    rw [two_mul, add_smul]
    nth_rewrite 1 [← h1]
    rw [h2, neg_smul, neg_add_cancel]
  have hy0 : y = 0 := (smul_eq_zero.mp h3).resolve_left (by simp)
  have h4 : ‖(T.emit d x : H)‖ = 0 := by
    rw [← norm_expOp T.charge (Real.pi / 2), h1, hy0, smul_zero, norm_zero]
  exact norm_eq_zero.mp h4

end ChargedTheory

assert_pure_kernel ChargedTheory.absorb_charge
assert_pure_kernel ChargedTheory.silent_forever
assert_pure_kernel ChargedTheory.responds_at_once
assert_pure_kernel ChargedTheory.action_shows_at_once_or_never_of_lowestEnergy
assert_pure_kernel ChargedTheory.signal_of_silent_detector
assert_pure_kernel ChargedTheory.detector_clicks_in_the_dark
assert_pure_kernel ChargedTheory.dark_click_leaves_opposite_charge
assert_pure_kernel ChargedTheory.silent
assert_pure_kernel ChargedTheory.influence_second_order
assert_pure_kernel ChargedTheory.never_found_of_no_oppositeCharge_lowestEnergy_not_delivers
assert_pure_kernel ChargedTheory.oppositeCharge_of_delay_lowestEnergy_influence
assert_pure_kernel ChargedTheory.fasterThanLightSignal_of_no_oppositeCharge_lowestEnergy_delivers
assert_pure_kernel ChargedTheory.influence_of_commutator
assert_pure_kernel ChargedTheory.influence_eq_zero
assert_pure_kernel ChargedTheory.earlyInfluence_of_signal
assert_pure_kernel ChargedTheory.no_earlyInfluence_of_speedLimit
assert_pure_kernel ChargedTheory.oppositeCharge_of_noSignal_lowestEnergy_delivers
assert_pure_kernel ChargedTheory.oppositeCharge_of_noEarlyInfluence_lowestEnergy_delivers
assert_pure_kernel ChargedTheory.oppositeCharge_of_speedLimit_lowestEnergy_delivers
assert_pure_kernel ChargedTheory.neutral_of_emit_eq_absorb

end PhysProof.Antiparticles
