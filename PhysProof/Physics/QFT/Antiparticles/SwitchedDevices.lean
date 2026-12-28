import PhysProof.Physics.QFT.Antiparticles.ChargedTheory
import Mathlib.Analysis.CStarAlgebra.Exponential
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Switched Devices — With a lowest energy, a receiver that is silent in the vacuum and a charge that can reach it, two bounded devices with two levels each, switched on weakly for a moment, send a signal that beats light. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace PhysProof.Antiparticles

section pulse

variable {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

def pulse (G : L →L[ℂ] L) (ε : ℝ) : L →L[ℂ] L :=
  NormedSpace.exp ((ε : ℂ) • ((-Complex.I) • G))

theorem norm_pulse {G : L →L[ℂ] L} (hG : IsSelfAdjoint G) (ε : ℝ) (z : L) :
    ‖pulse G ε z‖ = ‖z‖ := by
  let +nondep : NormedAlgebra ℚ (L →L[ℂ] L) := .restrictScalars ℚ ℂ _
  have h : (ε : ℂ) • ((-Complex.I) • G) ∈ skewAdjoint (L →L[ℂ] L) := by
    rw [skewAdjoint.mem_iff, star_smul, star_smul, hG.star_eq]
    simp
  exact ContinuousLinearMap.norm_map_of_mem_unitary
    (NormedSpace.exp_mem_unitary_of_mem_skewAdjoint h) z

theorem pulse_zero (G : L →L[ℂ] L) (z : L) : pulse G 0 z = z := by
  rw [pulse, Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero]
  rfl

theorem hasDerivAt_pulse (G : L →L[ℂ] L) (z : L) (ε : ℝ) :
    HasDerivAt (fun r => pulse G r z) (pulse G ε ((-Complex.I) • G z)) ε := by
  have h := (hasDerivAt_exp_smul_const (𝕂 := ℂ) ((-Complex.I) • G) (ε : ℂ)).scomp ε
    Complex.ofRealCLM.hasDerivAt
  have h1 := ((ContinuousLinearMap.apply ℂ L z).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt ε h
  refine h1.congr_deriv ?_
  simp [pulse]

theorem pulse_eq_self {G : L →L[ℂ] L} {z : L} (h : G z = 0) (ε : ℝ) : pulse G ε z = z := by
  have hd : ∀ r, HasDerivAt (fun r => pulse G r z) 0 r := fun r => by
    have := hasDerivAt_pulse G z r
    rwa [h, smul_zero, map_zero] at this
  exact (is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt) (fun r => (hd r).deriv)
    ε 0).trans (pulse_zero G z)

theorem eventually_ne_zero {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
    (G : L →L[ℂ] L) (P : L →L[ℂ] M) (z : L) (h : P (G z) ≠ 0) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℝ), P (pulse G ε z) ≠ 0 := by
  have h1 := (P.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt (0 : ℝ) (hasDerivAt_pulse G z 0)
  refine h1.eventually_ne ?_
  rw [pulse_zero]
  simpa using h

end pulse

section device

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

abbrev WithDevice (K : Type*) [NormedAddCommGroup K] : Type _ := WithLp 2 (K × K)

def coupling (A : K →L[ℂ] K) : WithDevice K →L[ℂ] WithDevice K :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ K K).symm.toContinuousLinearMap ∘L
    ((A.adjoint ∘L WithLp.sndL 2 ℂ K K).prod (A ∘L WithLp.fstL 2 ℂ K K))

def down (x : K) : WithDevice K := WithLp.toLp 2 (x, 0)

def up (x : K) : WithDevice K := WithLp.toLp 2 (0, x)

theorem isSelfAdjoint_coupling (A : K →L[ℂ] K) : IsSelfAdjoint (coupling A) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro z w
  change inner ℂ (coupling A z) w = inner ℂ z (coupling A w)
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  change inner ℂ (A.adjoint z.snd) w.fst + inner ℂ (A z.fst) w.snd =
    inner ℂ z.fst (A.adjoint w.snd) + inner ℂ z.snd (A w.fst)
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right, add_comm]

def excited (A : K →L[ℂ] K) (ε : ℝ) (x : K) : ℝ := ‖(pulse (coupling A) ε (down x)).snd‖ ^ 2

theorem excited_le (A : K →L[ℂ] K) (ε : ℝ) (x : K) : excited A ε x ≤ ‖x‖ ^ 2 := by
  have h := WithLp.prod_norm_sq_eq_of_L2 (pulse (coupling A) ε (down x))
  have h1 := WithLp.prod_norm_sq_eq_of_L2 (down x)
  rw [norm_pulse (isSelfAdjoint_coupling A), h1] at h
  have h2 : (down x).snd = 0 := rfl
  have h3 : (down x).fst = x := rfl
  rw [h2, h3, norm_zero, zero_pow two_ne_zero, add_zero] at h
  rw [excited, h]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem excited_eq_zero {A : K →L[ℂ] K} {x : K} (h : A x = 0) (ε : ℝ) : excited A ε x = 0 := by
  have h0 : coupling A (down x) = 0 := by
    change WithLp.toLp 2 (A.adjoint 0, A x) = 0
    rw [h, map_zero]
    rfl
  rw [excited, pulse_eq_self h0]
  change ‖(0 : K)‖ ^ 2 = 0
  rw [norm_zero, zero_pow two_ne_zero]

theorem excited_pos {A : K →L[ℂ] K} {x : K} (h : A x ≠ 0) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℝ), 0 < excited A ε x := by
  filter_upwards [eventually_ne_zero (coupling A) (WithLp.sndL 2 ℂ K K) (down x) h] with ε hε
  exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hε)

end device

section signal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def onField (A : H →L[ℂ] H) : WithDevice H →L[ℂ] WithDevice H :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H H).symm.toContinuousLinearMap ∘L
    ((A ∘L WithLp.fstL 2 ℂ H H).prod (A ∘L WithLp.sndL 2 ℂ H H))

def atTime (E : BorelPVM H) (t : ℝ) (A : H →L[ℂ] H) : H →L[ℂ] H :=
  E.expOp t ∘L A ∘L E.expOp (-t)

def sent (B : H →L[ℂ] H) (ε : ℝ) (Ω : H) : WithDevice H :=
  pulse (coupling B.adjoint) ε (up Ω)

theorem atTime_eq_zero_iff (E : BorelPVM H) (t : ℝ) (A : H →L[ℂ] H) (x : H) :
    atTime E t A x = 0 ↔ A (E.expOp (-t) x) = 0 := by
  rw [← norm_eq_zero, ← norm_eq_zero (a := A (E.expOp (-t) x))]
  change ‖E.expOp t (A (E.expOp (-t) x))‖ = 0 ↔ _
  rw [ChargedTheory.norm_expOp]

theorem switched_devices_silent {E : BorelPVM H} {Ω : H} (hΩ : ∀ t, E.expOp t Ω = Ω)
    {A : H →L[ℂ] H} (hA : A Ω = 0) (t ε : ℝ) :
    excited (onField (atTime E t A)) ε (up Ω) = 0 := by
  refine excited_eq_zero ?_ ε
  have h0 : atTime E t A Ω = 0 := by rw [atTime_eq_zero_iff, hΩ, hA]
  change WithLp.toLp 2 (atTime E t A 0, atTime E t A Ω) = 0
  rw [h0, map_zero]
  rfl

theorem receiver_excited_early_of_lowestEnergy_amplitude {E : BorelPVM H} {E₀ : ℝ}
    (hE : EnergyAbove E E₀) {Ω : H} {A B : H →L[ℂ] H} (hAB : ∃ t, atTime E t A (B Ω) ≠ 0)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ t ∈ Ioo 0 τ, ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ᶠ ε' in 𝓝[≠] (0 : ℝ),
      0 < excited (onField (atTime E t A)) ε' (sent B ε Ω) := by
  obtain ⟨t₀, h₀⟩ := hAB
  have h1 : ∃ t ∈ Ioo 0 τ, atTime E t A (B Ω) ≠ 0 := by
    by_contra hne
    push Not at hne
    refine h₀ ((atTime_eq_zero_iff E t₀ A _).mpr ?_)
    refine expOp_eq_zero hE A _ (neg_lt_neg hτ) (fun s hs => ?_) (-t₀)
    have := (atTime_eq_zero_iff E (-s) A _).mp (hne (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)
    rwa [neg_neg] at this
  obtain ⟨t, ht, hpos⟩ := h1
  refine ⟨t, ht, ?_⟩
  have h2 : (atTime E t A ∘L WithLp.fstL 2 ℂ H H) (coupling B.adjoint (up Ω)) ≠ 0 := by
    change atTime E t A (B.adjoint.adjoint Ω) ≠ 0
    rwa [ContinuousLinearMap.adjoint_adjoint]
  filter_upwards [eventually_ne_zero _ _ _ h2] with ε hε
  exact excited_pos fun h => hε (congrArg WithLp.fst h)

theorem ChargedTheory.switched_devices_beat_light_of_no_oppositeCharge_lowestEnergy_delivery
    {X Dev : Type*} [PseudoMetricSpace X] (T : ChargedTheory X Dev H) (hE : T.LowestEnergy)
    (hO : ¬ T.OppositeChargeExists) {a b : Dev} (hap : T.Apart a b)
    (hD : ∃ t, T.influence t a b ≠ 0) {A B : H →L[ℂ] H}
    (hB : B T.vacuum = T.emit a T.empty) (hA₀ : A T.vacuum = T.absorb b T.empty)
    (hA : ∀ t, A (T.energy.expOp t (T.emit a T.empty)) =
      T.absorb b (T.evolve t (T.emit a T.empty))) :
    (∀ t ε, excited (onField (atTime T.energy t A)) ε (up T.vacuum) = 0) ∧
      ∃ t > 0, T.OutOfReach a b t ∧ ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ᶠ ε' in 𝓝[≠] (0 : ℝ),
        0 < excited (onField (atTime T.energy t A)) ε' (sent B ε T.vacuum) := by
  have hs := T.silent hO b
  obtain ⟨τ, hτ, hab⟩ := hap.2.2
  refine ⟨switched_devices_silent T.energy_vacuum (by rw [hA₀, hs]; rfl), ?_⟩
  have h1 : ∃ t, atTime T.energy t A (B T.vacuum) ≠ 0 := by
    obtain ⟨t, ht⟩ := hD
    refine ⟨t, fun h => T.reached_of_influence ht hs (Subtype.ext ?_)⟩
    rw [T.coe_absorbAt, ← hA, ← hB]
    exact h
  obtain ⟨t, ht, h⟩ := receiver_excited_early_of_lowestEnergy_amplitude hE.choose_spec h1 hτ
  exact ⟨t, ht.1, fun p hp q hq => by rw [abs_of_pos ht.1]; exact ht.2.trans_le (hab p hp q hq), h⟩

end signal

assert_pure_kernel excited_le
assert_pure_kernel excited_eq_zero
assert_pure_kernel excited_pos
assert_pure_kernel switched_devices_silent
assert_pure_kernel receiver_excited_early_of_lowestEnergy_amplitude
assert_pure_kernel
  ChargedTheory.switched_devices_beat_light_of_no_oppositeCharge_lowestEnergy_delivery

end PhysProof.Antiparticles
