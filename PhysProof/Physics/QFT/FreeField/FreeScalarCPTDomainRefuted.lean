import PhysProof.Physics.QFT.FreeField.FockImplementerRigidity
import PhysProof.Physics.QFT.FreeField.FreeScalarCPTWightman
import PhysProof.Physics.QFT.FreeField.FreeScalarMassiveJointSupport
import PhysProof.Util.AssertPureKernel

/-! CPT Domain Clause Refuted — A Wightman theory on the free scalar Fock space whose dense Poincaré-invariant domain no translation-reversing antiunitary operator preserves. -/

noncomputable section
open MeasureTheory Filter Topology
open scoped ComplexConjugate

namespace PhysProof.FreeScalarCPTDomainRefuted

open PhysProof.MassShellLorentz

variable (m : ℝ)

def coshGap (q p : Momentum) : ℝ := energy m p * energy m q - inner ℝ p q - m ^ 2

theorem continuous_coshGap (hm : 0 < m) (q : Momentum) : Continuous (coshGap m q) := by
  unfold coshGap
  have := (energy_contDiff hm).continuous
  fun_prop

theorem coshGap_self (hm : 0 < m) (q : Momentum) : coshGap m q q = 0 := by
  unfold coshGap
  rw [real_inner_self_eq_norm_sq, ← sq, energy_sq hm]; ring

theorem coshGap_pos (hm : 0 < m) {p q : Momentum} (h : p ≠ q) : 0 < coshGap m q p := by
  have hp := energy_pos hm p
  have hq := energy_pos hm q
  have hpq : 0 < ‖p - q‖ ^ 2 := by
    have := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    positivity
  have hcs : (inner ℝ p q) ^ 2 ≤ ‖p‖ ^ 2 * ‖q‖ ^ 2 := by
    calc (inner ℝ p q) ^ 2 = |inner ℝ p q| ^ 2 := (sq_abs _).symm
      _ ≤ (‖p‖ * ‖q‖) ^ 2 := by gcongr; exact abs_real_inner_le_norm p q
      _ = _ := by ring
  have hn : ‖p - q‖ ^ 2 = ‖p‖ ^ 2 - 2 * inner ℝ p q + ‖q‖ ^ 2 := norm_sub_sq_real p q
  have h2 : (m ^ 2 + inner ℝ p q) ^ 2 < (energy m p * energy m q) ^ 2 := by
    rw [mul_pow, energy_sq hm, energy_sq hm]
    nlinarith [mul_pos (pow_pos hm 2) hpq]
  have h3 := abs_lt_of_sq_lt_sq h2 (mul_pos hp hq).le
  unfold coshGap
  linarith [le_abs_self (m ^ 2 + inner ℝ p q)]

def logPhase (q p : Momentum) : ℂ := Complex.exp ((Real.log (coshGap m q p) : ℂ) * Complex.I)

theorem continuousAt_logPhase (hm : 0 < m) {p q : Momentum} (h : p ≠ q) :
    ContinuousAt (logPhase m q) p := by
  have h2 : ContinuousAt (fun p => Real.log (coshGap m q p)) p :=
    (continuous_coshGap m hm q).continuousAt.log (coshGap_pos m hm h).ne'
  exact Complex.continuous_exp.continuousAt.comp
    ((Complex.continuous_ofReal.continuousAt.comp h2).mul continuousAt_const)

theorem exists_logPhase_eq (hm : 0 < m) (q : Momentum) (θ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p, p ≠ q ∧ dist p q < ε ∧ logPhase m q p = Complex.exp (θ * Complex.I) := by
  obtain ⟨v, hv⟩ : ∃ v : Momentum, v ≠ 0 := exists_ne 0
  have hv' : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let γ : ℝ → Momentum := fun s => q + (s * (ε / (2 * ‖v‖))) • v
  have hγc : Continuous γ := by fun_prop
  have hγd : ∀ s, 0 ≤ s → dist (γ s) q = s * (ε / 2) := by
    intro s hs
    rw [dist_eq_norm]
    simp only [γ, add_sub_cancel_left]
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
  have h1ne : γ 1 ≠ q := by
    intro h
    have := hγd 1 zero_le_one
    rw [h, dist_self] at this
    linarith
  have hr1 : 0 < coshGap m q (γ 1) := coshGap_pos m hm h1ne
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Real.exp (θ - 2 * Real.pi * n) < coshGap m q (γ 1) := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((θ - Real.log (coshGap m q (γ 1))) / (2 * Real.pi))
    refine ⟨n, ?_⟩
    rw [← Real.lt_log_iff_exp_lt hr1]
    rw [div_lt_iff₀ (by positivity)] at hn
    linarith
  have hivt := intermediate_value_Icc (zero_le_one' ℝ)
    ((continuous_coshGap m hm q).comp hγc).continuousOn
  have h0 : coshGap m q (γ 0) = 0 := by
    have : γ 0 = q := by simp [γ]
    rw [this, coshGap_self m hm]
  obtain ⟨s, hs, hs'⟩ := hivt ⟨by simpa [h0] using (Real.exp_pos _).le, hn.le⟩
  replace hs' : coshGap m q (γ s) = Real.exp (θ - 2 * Real.pi * n) := hs'
  refine ⟨γ s, ?_, ?_, ?_⟩
  · intro h
    rw [h, coshGap_self m hm] at hs'
    exact (Real.exp_pos _).ne hs'
  · rw [hγd s hs.1]
    nlinarith [hs.2]
  · unfold logPhase
    rw [hs', Real.log_exp]
    push_cast
    rw [show ((θ : ℂ) - 2 * Real.pi * n) * Complex.I
      = θ * Complex.I - n * (2 * Real.pi * Complex.I) by ring, Complex.exp_sub,
      Complex.exp_nat_mul_two_pi_mul_I, div_one]

theorem exists_near_logPhase (hm : 0 < m) (q : Momentum) (θ : ℝ) {P : Momentum → Prop}
    (hP : ∀ᵐ p ∂(massShellMeasure m hm), P p) {ε : ℝ} (hε : 0 < ε) :
    ∃ p, P p ∧ dist p q < ε ∧ dist (logPhase m q p) (Complex.exp (θ * Complex.I)) < ε := by
  let U : Set Momentum := {p | p ≠ q ∧ dist p q < ε ∧
    dist (logPhase m q p) (Complex.exp (θ * Complex.I)) < ε}
  have hU : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    rintro p ⟨h1, h2, h3⟩
    have c1 := continuousAt_logPhase m hm h1
    have c2 : ContinuousAt (fun x : Momentum => dist x q) p := by fun_prop
    filter_upwards [isOpen_ne.mem_nhds h1, c2.eventually_lt continuousAt_const h2,
      (c1.dist continuousAt_const).eventually_lt continuousAt_const h3] with x a b c
    exact ⟨a, b, c⟩
  obtain ⟨p₀, h1, h2, h3⟩ := exists_logPhase_eq m hm q θ hε
  have hne : U.Nonempty := ⟨p₀, h1, h2, by rw [h3, dist_self]; exact hε⟩
  have hpos : 0 < massShellMeasure m hm U := hU.measure_pos _ hne
  by_contra hcon
  push Not at hcon
  have hsub : U ⊆ {p | P p}ᶜ := fun p hp hs => absurd hp.2.2 (not_lt.mpr (hcon p hs hp.2.1))
  exact hpos.ne' (measure_mono_null hsub hP)

theorem germ_identity_at_angle (hm : 0 < m) (q : Momentum) {A B C : Momentum → ℂ}
    (hA : ContinuousAt A q) (hB : ContinuousAt B q) (hC : ContinuousAt C q)
    (h : ∀ᵐ p ∂(massShellMeasure m hm), A p + B p * conj (logPhase m q p) = C p * logPhase m q p)
    (θ : ℝ) :
    A q + B q * conj (Complex.exp (θ * Complex.I)) = C q * Complex.exp (θ * Complex.I) := by
  choose p hp hd hc using fun n : ℕ =>
    exists_near_logPhase m hm q θ h (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  have hz : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hpq : Tendsto p atTop (𝓝 q) :=
    tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun n => (hd n).le) hz)
  have hχ : Tendsto (fun n => logPhase m q (p n)) atTop (𝓝 (Complex.exp (θ * Complex.I))) :=
    tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun n => (hc n).le) hz)
  have hχ' : Tendsto (fun n => conj (logPhase m q (p n))) atTop
      (𝓝 (conj (Complex.exp (θ * Complex.I)))) :=
    (Complex.continuous_conj.tendsto _).comp hχ
  have hl := (hA.tendsto.comp hpq).add ((hB.tendsto.comp hpq).mul hχ')
  have hr := (hC.tendsto.comp hpq).mul hχ
  exact tendsto_nhds_unique hl (hr.congr fun n => (hp n).symm)

theorem no_conjugate_germ (hm : 0 < m) (q : Momentum) {A B C : Momentum → ℂ}
    (hA : ContinuousAt A q) (hB : ContinuousAt B q) (hC : ContinuousAt C q)
    (h : ∀ᵐ p ∂(massShellMeasure m hm), A p + B p * conj (logPhase m q p) = C p * logPhase m q p) :
    C q = 0 := by
  have h0 := germ_identity_at_angle m hm q hA hB hC h 0
  have h1 := germ_identity_at_angle m hm q hA hB hC h Real.pi
  have h2 := germ_identity_at_angle m hm q hA hB hC h (Real.pi / 2)
  have e2 : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    push_cast; exact Complex.exp_pi_div_two_mul_I
  rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, map_one, mul_one, mul_one] at h0
  rw [Complex.exp_pi_mul_I, map_neg, map_one] at h1
  rw [e2, Complex.conj_I] at h2
  have hAz : A q = 0 := by linear_combination (h0 + h1) / 2
  have hBC : B q = C q := by linear_combination h0 - hAz
  rw [hAz, hBC] at h2
  have h3 : (2 * Complex.I) * C q = 0 := by linear_combination -h2
  exact (mul_eq_zero.mp h3).resolve_left (by simp)

open BoseFockSpace FockAntiunitary

local instance (m : ℝ) (hm : 0 < m) :
    CoeFun (OneParticleSpace m hm) (fun _ => Momentum → ℂ) := Lp.instCoeFun

theorem metric_eq_neg_coshGap (p q : Momentum) :
    dotProduct (WithLp.ofLp (shell m p)) (minkowskiMetric.mulVec (WithLp.ofLp (shell m q))) =
      -(coshGap m q p + m ^ 2) := by
  have hin : inner ℝ p q = p 0 * q 0 + p 1 * q 1 + p 2 * q 2 := by
    simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]
  have h0 : (WithLp.ofLp (shell m p)) 0 = energy m p := rfl
  have h1 : (WithLp.ofLp (shell m p)) 1 = p 0 := rfl
  have h2 : (WithLp.ofLp (shell m p)) 2 = p 1 := rfl
  have h3 : (WithLp.ofLp (shell m p)) 3 = p 2 := rfl
  have k0 : (WithLp.ofLp (shell m q)) 0 = energy m q := rfl
  have k1 : (WithLp.ofLp (shell m q)) 1 = q 0 := rfl
  have k2 : (WithLp.ofLp (shell m q)) 2 = q 1 := rfl
  have k3 : (WithLp.ofLp (shell m q)) 3 = q 2 := rfl
  unfold coshGap
  rw [hin]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, minkowskiMetric,
    h0, h1, h2, h3, k0, k1, k2, k3, Matrix.diagonal_apply]
  simp
  ring

theorem coshGap_shellMap (hm : 0 < m) (Λ : RestrictedLorentzGroup) (p q : Momentum) :
    coshGap m (shellMap m Λ q) (shellMap m Λ p) = coshGap m q p := by
  have h := preserves_metric_pair Λ (WithLp.ofLp (shell m p)) (WithLp.ofLp (shell m q))
  have e : ∀ r, WithLp.ofLp (shell m (shellMap m Λ r)) = Λ.val.mulVec (WithLp.ofLp (shell m r)) :=
    fun r => by rw [shell_shellMap m hm]; rfl
  rw [← e, ← e, metric_eq_neg_coshGap, metric_eq_neg_coshGap] at h
  linarith

theorem logPhase_shellMap (hm : 0 < m) (Λ : RestrictedLorentzGroup) (p q : Momentum) :
    logPhase m (shellMap m Λ q) (shellMap m Λ p) = logPhase m q p := by
  unfold logPhase; rw [coshGap_shellMap m hm]

variable (hm : 0 < m)

def LogPhaseGermAt (q : Momentum) (f : Momentum → ℂ) : Prop :=
  ∃ A B : Momentum → ℂ, ContinuousAt A q ∧ ContinuousAt B q ∧
    f =ᵐ[massShellMeasure m hm] fun p => A p + B p * logPhase m q p

def ContinuousGermAt (q : Momentum) (f : Momentum → ℂ) : Prop :=
  ∃ A : Momentum → ℂ, ContinuousAt A q ∧ f =ᵐ[massShellMeasure m hm] A

def logPhaseWaves : Submodule ℂ (OneParticleSpace m hm) where
  carrier := {f | (∀ q, LogPhaseGermAt m hm q f) ∧
    ∃ F : Set Momentum, F.Finite ∧ ∀ q, q ∉ F → ContinuousGermAt m hm q f}
  zero_mem' := by
    have h0 : ((0 : OneParticleSpace m hm) : Momentum → ℂ) =ᵐ[massShellMeasure m hm] 0 :=
      Lp.coeFn_zero ℂ 2 (massShellMeasure m hm)
    refine ⟨fun q => ⟨0, 0, continuousAt_const, continuousAt_const, ?_⟩, ∅, Set.finite_empty,
      fun q _ => ⟨0, continuousAt_const, h0⟩⟩
    filter_upwards [h0] with p hp
    simp [hp]
  add_mem' := by
    rintro f g ⟨hf1, F, hF, hf2⟩ ⟨hg1, G, hG, hg2⟩
    have ha : ((f + g : OneParticleSpace m hm) : Momentum → ℂ)
        =ᵐ[massShellMeasure m hm] fun p => f p + g p :=
      Lp.coeFn_add (f : Lp ℂ 2 (massShellMeasure m hm)) g
    refine ⟨fun q => ?_, F ∪ G, hF.union hG, fun q hq => ?_⟩
    · obtain ⟨A, B, hA, hB, h⟩ := hf1 q
      obtain ⟨A', B', hA', hB', h'⟩ := hg1 q
      refine ⟨fun p => A p + A' p, fun p => B p + B' p, hA.add hA', hB.add hB', ?_⟩
      filter_upwards [ha, h, h'] with p h1 h2 h3
      rw [h1, h2, h3]; ring
    · obtain ⟨A, hA, h⟩ := hf2 q (fun h => hq (Or.inl h))
      obtain ⟨A', hA', h'⟩ := hg2 q (fun h => hq (Or.inr h))
      refine ⟨fun p => A p + A' p, hA.add hA', ?_⟩
      filter_upwards [ha, h, h'] with p h1 h2 h3
      rw [h1, h2, h3]
  smul_mem' := by
    rintro c f ⟨hf1, F, hF, hf2⟩
    have ha : ((c • f : OneParticleSpace m hm) : Momentum → ℂ)
        =ᵐ[massShellMeasure m hm] fun p => c * f p :=
      Lp.coeFn_smul c (f : Lp ℂ 2 (massShellMeasure m hm))
    refine ⟨fun q => ?_, F, hF, fun q hq => ?_⟩
    · obtain ⟨A, B, hA, hB, h⟩ := hf1 q
      refine ⟨fun p => c * A p, fun p => c * B p, continuousAt_const.mul hA,
        continuousAt_const.mul hB, ?_⟩
      filter_upwards [ha, h] with p h1 h2
      rw [h1, h2]; ring
    · obtain ⟨A, hA, h⟩ := hf2 q hq
      refine ⟨fun p => c * A p, continuousAt_const.mul hA, ?_⟩
      filter_upwards [ha, h] with p h1 h2
      rw [h1, h2]

theorem translationFrequency_continuous (a : MinkowskiSpace) :
    Continuous (translationFrequency m hm a) := by
  unfold translationFrequency
  have := massShellEmbed_continuous m hm
  fun_prop

theorem logPhaseWaves_translation (a : MinkowskiSpace) {f : OneParticleSpace m hm}
    (hf : f ∈ logPhaseWaves m hm) : oneParticleTranslation m hm a f ∈ logPhaseWaves m hm := by
  obtain ⟨hf1, F, hF, hf2⟩ := hf
  obtain ⟨e, he, ha⟩ : ∃ e : Momentum → ℂ, Continuous e ∧
      ((oneParticleTranslation m hm a f : OneParticleSpace m hm) : Momentum → ℂ)
        =ᵐ[massShellMeasure m hm] fun p => e p * f p := by
    have hc := translationFrequency_continuous m hm a
    refine ⟨UnboundedOperator.phaseSymbol (translationFrequency m hm a) 1, ?_,
      UnboundedOperator.phaseL2_coeFn _ hc.measurable 1 (f : Lp ℂ 2 (massShellMeasure m hm))⟩
    unfold UnboundedOperator.phaseSymbol
    fun_prop
  refine ⟨fun q => ?_, F, hF, fun q hq => ?_⟩
  · obtain ⟨A, B, hA, hB, h⟩ := hf1 q
    refine ⟨fun p => e p * A p, fun p => e p * B p, he.continuousAt.mul hA,
      he.continuousAt.mul hB, ?_⟩
    filter_upwards [ha, h] with p h1 h2
    rw [h1, h2]; ring
  · obtain ⟨A, hA, h⟩ := hf2 q hq
    refine ⟨fun p => e p * A p, he.continuousAt.mul hA, ?_⟩
    filter_upwards [ha, h] with p h1 h2
    rw [h1, h2]

theorem logPhaseWaves_lorentz (Λ : RestrictedLorentzGroup) {f : OneParticleSpace m hm}
    (hf : f ∈ logPhaseWaves m hm) : lorentzPullback m hm Λ f ∈ logPhaseWaves m hm := by
  obtain ⟨hf1, F, hF, hf2⟩ := hf
  have hφ := lorentzShellMap_measurePreserving m hm Λ
  have hc : Continuous (lorentzShellMap m Λ) :=
    (shellHomeomorph m hm (transposeLorentz Λ)).continuous
  have hi : Function.Injective (lorentzShellMap m Λ) :=
    (shellHomeomorph m hm (transposeLorentz Λ)).injective
  have ha : ((lorentzPullback m hm Λ f : OneParticleSpace m hm) : Momentum → ℂ)
      =ᵐ[massShellMeasure m hm] fun p => f (lorentzShellMap m Λ p) :=
    Lp.coeFn_compMeasurePreserving (f : Lp ℂ 2 (massShellMeasure m hm)) hφ
  refine ⟨fun q => ?_, lorentzShellMap m Λ ⁻¹' F, hF.preimage hi.injOn, fun q hq => ?_⟩
  · obtain ⟨A, B, hA, hB, h⟩ := hf1 (lorentzShellMap m Λ q)
    refine ⟨A ∘ lorentzShellMap m Λ, B ∘ lorentzShellMap m Λ,
      ContinuousAt.comp hA hc.continuousAt, ContinuousAt.comp hB hc.continuousAt, ?_⟩
    filter_upwards [ha, hφ.quasiMeasurePreserving.ae h] with p h1 h2
    rw [h1, h2]
    have := logPhase_shellMap m hm (transposeLorentz Λ) p q
    simp only [Function.comp_apply]
    rw [← this]; rfl
  · obtain ⟨A, hA, h⟩ := hf2 (lorentzShellMap m Λ q) hq
    refine ⟨A ∘ lorentzShellMap m Λ, ContinuousAt.comp hA hc.continuousAt, ?_⟩
    filter_upwards [ha, hφ.quasiMeasurePreserving.ae h] with p h1 h2
    rw [h1, h2]; rfl

theorem logPhaseWaves_poincare (g : PoincareCover) {f : OneParticleSpace m hm}
    (hf : f ∈ logPhaseWaves m hm) : poincareOneParticle m hm g f ∈ logPhaseWaves m hm :=
  logPhaseWaves_translation m hm g.1 (logPhaseWaves_lorentz m hm (sl2c_to_lorentz g.2) hf)

theorem mem_logPhaseWaves_of_continuous {f : OneParticleSpace m hm} {φ : Momentum → ℂ}
    (hφ : Continuous φ)
    (h : (f : Momentum → ℂ) =ᵐ[massShellMeasure m hm] φ) : f ∈ logPhaseWaves m hm := by
  refine ⟨fun q => ⟨φ, 0, hφ.continuousAt, continuousAt_const, ?_⟩, ∅, Set.finite_empty,
    fun q _ => ⟨_, hφ.continuousAt, h⟩⟩
  filter_upwards [h] with p hp
  simp [hp]

theorem mem_logPhaseWaves_of_logPhase {f : OneParticleSpace m hm} {φ : Momentum → ℂ}
    (hφ : Continuous φ)
    (q₀ : Momentum)
    (h : (f : Momentum → ℂ) =ᵐ[massShellMeasure m hm] fun p => φ p * logPhase m q₀ p) :
    f ∈ logPhaseWaves m hm := by
  have hreg : ∀ q, q ≠ q₀ → ContinuousAt (fun p => φ p * logPhase m q₀ p) q :=
    fun q hq => hφ.continuousAt.mul (continuousAt_logPhase m hm hq)
  refine ⟨fun q => ?_, {q₀}, Set.finite_singleton _, fun q hq => ⟨_, hreg q hq, h⟩⟩
  by_cases hq : q = q₀
  · subst hq
    refine ⟨0, φ, continuousAt_const, hφ.continuousAt, ?_⟩
    filter_upwards [h] with p hp
    simp [hp]
  · refine ⟨_, 0, hreg q hq, continuousAt_const, ?_⟩
    filter_upwards [h] with p hp
    simp [hp]

theorem logPhaseWaves_dense : Dense (logPhaseWaves m hm : Set (OneParticleSpace m hm)) := by
  have hd := Submodule.dense_iff_topologicalClosure_eq_top.mpr
    (massShellRestriction_dense_span m hm)
  refine hd.mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨f, rfl⟩
  exact mem_logPhaseWaves_of_continuous m hm (massShellRestrictionFn_continuous m hm f)
    (massShellRestrictionFn_memLp m hm f).coeFn_toLp

def oneParticlePart : ScalarFockSpace m hm →L[ℂ] OneParticleSpace m hm :=
  (oneParticleEmbedding (OneParticleSpace m hm)).toContinuousLinearMap.adjoint

theorem oneParticlePart_embedding (f : OneParticleSpace m hm) :
    oneParticlePart m hm (oneParticleEmbedding (OneParticleSpace m hm) f) = f :=
  oneParticleEmbedding_adjoint_apply (OneParticleSpace m hm) f

theorem embedding_eq_pureFock (f : OneParticleSpace m hm) :
    oneParticleEmbedding (OneParticleSpace m hm) f =
      pureFock (OneParticleSpace m hm) 1 (fun _ => f) :=
  oneParticleEmbeddingCLM_apply (OneParticleSpace m hm) f

theorem poincare_embedding (g : PoincareCover) (f : OneParticleSpace m hm) :
    poincare m hm g (oneParticleEmbedding (OneParticleSpace m hm) f) =
      oneParticleEmbedding (OneParticleSpace m hm) (poincareOneParticle m hm g f) := by
  rw [embedding_eq_pureFock, embedding_eq_pureFock]
  exact secondQuantization_pureFock (OneParticleSpace m hm) (poincareOneParticle m hm g) 1 _

theorem oneParticlePart_poincare (g : PoincareCover) (x : ScalarFockSpace m hm) :
    oneParticlePart m hm (poincare m hm g x) =
      poincareOneParticle m hm g (oneParticlePart m hm x) := by
  refine ext_inner_left ℂ fun f => ?_
  have hf : f = poincareOneParticle m hm g (poincareOneParticle m hm g⁻¹ f) := by
    have h := congrArg (fun T => T f) (poincareOneParticle_mul m hm g g⁻¹)
    simp only [mul_inv_cancel, poincareOneParticle_one] at h
    exact h
  set f' := poincareOneParticle m hm g⁻¹ f
  rw [hf]
  have h1 : inner ℂ (poincareOneParticle m hm g f') (oneParticlePart m hm (poincare m hm g x)) =
      inner ℂ (oneParticleEmbedding (OneParticleSpace m hm) (poincareOneParticle m hm g f'))
        (poincare m hm g x) :=
    ContinuousLinearMap.adjoint_inner_right _ _ _
  have h2 : inner ℂ f' (oneParticlePart m hm x) =
      inner ℂ (oneParticleEmbedding (OneParticleSpace m hm) f') x :=
    ContinuousLinearMap.adjoint_inner_right _ _ _
  rw [h1, ← poincare_embedding, LinearIsometry.inner_map_map, h2]
  exact secondQuantization_inner (OneParticleSpace m hm) (poincareOneParticle m hm g) _ _

def logPhaseDomain : Submodule ℂ (ScalarFockSpace m hm) :=
  (logPhaseWaves m hm).comap (oneParticlePart m hm).toLinearMap

theorem mem_logPhaseDomain {x : ScalarFockSpace m hm} :
    x ∈ logPhaseDomain m hm ↔ oneParticlePart m hm x ∈ logPhaseWaves m hm := Iff.rfl

theorem logPhaseDomain_dense : Dense (logPhaseDomain m hm : Set (ScalarFockSpace m hm)) :=
  (logPhaseWaves_dense m hm).preimage
    ((oneParticlePart m hm).isOpenMap fun f => ⟨_, oneParticlePart_embedding m hm f⟩)

theorem inner_pureFock_of_ne {j n : ℕ} (hjn : j ≠ n) (v : Fin j → OneParticleSpace m hm)
    (w : Fin n → OneParticleSpace m hm) :
    inner ℂ (pureFock (OneParticleSpace m hm) j v) (pureFock (OneParticleSpace m hm) n w) = 0 := by
  rw [pureFock_apply, pureFock_apply]
  refine (lp.inner_single_left (𝕜 := ℂ) j (pureTensor (OneParticleSpace m hm) j v) _).trans ?_
  rw [lp.single_apply_ne 2 n _ hjn, inner_zero_right]

theorem oneParticlePart_vacuum : oneParticlePart m hm (vacuum (OneParticleSpace m hm)) = 0 := by
  refine ext_inner_left ℂ fun f => ?_
  have h1 : inner ℂ f (oneParticlePart m hm (vacuum (OneParticleSpace m hm))) =
      inner ℂ (oneParticleEmbedding (OneParticleSpace m hm) f)
        (vacuum (OneParticleSpace m hm)) :=
    ContinuousLinearMap.adjoint_inner_right _ _ _
  rw [h1, inner_zero_right, embedding_eq_pureFock]
  exact inner_pureFock_of_ne m hm (by norm_num) _ (Fin.elim0 : Fin 0 → OneParticleSpace m hm)

def logPhaseTheory : WightmanTheory Unit (ScalarFockSpace m hm) :=
  { freeScalarField m hm with
    commonDomain := logPhaseDomain m hm
    domain_dense := logPhaseDomain_dense m hm
    vacuum_in_domain := by
      show oneParticlePart m hm (vacuum (OneParticleSpace m hm)) ∈ logPhaseWaves m hm
      rw [oneParticlePart_vacuum]; exact (logPhaseWaves m hm).zero_mem
    fieldMap := fun _ _ => 0
    poincareRep_domain := fun g x => by
      show oneParticlePart m hm ((freeScalarField m hm).poincareRep g x) ∈ logPhaseWaves m hm
      rw [FreeScalarCPTWightman.poincareRep_apply, oneParticlePart_poincare]
      exact logPhaseWaves_poincare m hm g x.2
    covariance := fun g α f x => by simp
    locality := fun α β f g _ x => by simp }

def fullDomainTheory : WightmanTheory Unit (ScalarFockSpace m hm) :=
  { freeScalarField m hm with
    commonDomain := ⊤
    domain_dense := by
      rw [Submodule.top_coe]
      exact dense_univ
    vacuum_in_domain := Submodule.mem_top
    fieldMap := fun _ _ => 0
    poincareRep_domain := fun _ _ => Submodule.mem_top
    covariance := fun g α f x => by simp
    locality := fun α β f g _ x => by simp }

section window
open ScalarJointSpectralConstruction SymmetricL2Realization

abbrev windowSet : Set ℝ := Set.Icc (2 * Real.pi * m) (2 * Real.pi * m + Real.pi * m)

def windowProj : OrthogonalProjection (ScalarFockSpace m hm) :=
  (FredenhagenFreeNet.energyPVM m hm).proj (windowSet m) measurableSet_Icc

theorem windowProj_pureFock {n : ℕ} (hn : n ≠ 1) (v : Fin n → OneParticleSpace m hm) :
    (windowProj m hm).toClm (pureFock (OneParticleSpace m hm) n v) = 0 := by
  let S : Set (Fin 4 → ℝ) := (fun q => q 0) ⁻¹' windowSet m
  have hS : MeasurableSet S := measurableSet_Icc.preimage (measurable_pi_apply 0)
  have hz : (sectorPVM m n).proj S hS = OrthogonalProjection.zero := by
    apply BorelPVMIsometricCompression.compress_proj_eq_zero (ambientPVM m n)
      (realizationLinearIsometry (MassShellLorentz.measure m) n)
      (ambient_preserves_realization m n)
    apply MeasurableMapPVMOnL2.borelPVM4_proj_eq_zero_of_preimage_empty
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro p hp
    have h1 : 2 * Real.pi * m ≤ MassShellSpectrum.totalMomentum m n p 0 := hp.1
    have h2 : MassShellSpectrum.totalMomentum m n p 0 ≤ 2 * Real.pi * m + Real.pi * m := hp.2
    have hpm : 0 < Real.pi * m := by positivity
    rcases Nat.lt_or_ge n 1 with h | h
    · obtain rfl : n = 0 := by omega
      rw [MassShellSpectrum.totalMomentum_vacuum, Pi.zero_apply] at h1
      nlinarith
    · have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
      have h3 := MassShellSpectrum.energy_lower_bound m hm.le n p
      nlinarith [mul_le_mul_of_nonneg_right hn2 hpm.le]
  refine (DirectSumBorelPVM.directSum_single (sectorPVM m) S hS n
    (pureTensor (OneParticleSpace m hm) n v)).trans ?_
  rw [hz]
  exact lp.single_zero (E := fun n => Sector m n) 2 n

theorem eq_embedding_of_windowProj {x : ScalarFockSpace m hm} (hx : (windowProj m hm).toClm x = x) :
    oneParticleEmbedding (OneParticleSpace m hm) (oneParticlePart m hm x) = x := by
  let e : ScalarFockSpace m hm :=
    oneParticleEmbedding (OneParticleSpace m hm) (oneParticlePart m hm x)
  suffices h : x - e = 0 from (sub_eq_zero.mp h).symm
  set y : ScalarFockSpace m hm := x - e with hy
  have hA : innerSL ℂ y = 0 := by
    apply continuousLinearMap_ext_pureFock
    intro n v
    show inner ℂ y (pureFock (OneParticleSpace m hm) n v) = 0
    by_cases hn : n = 1
    · subst hn
      have hv : v = fun _ => v 0 := funext fun i => by rw [Subsingleton.elim i 0]
      rw [hv, ← embedding_eq_pureFock]
      have h1 : inner ℂ (oneParticlePart m hm y) (v 0) =
          inner ℂ y (oneParticleEmbedding (OneParticleSpace m hm) (v 0)) :=
        ContinuousLinearMap.adjoint_inner_left _ _ _
      have h2 : oneParticlePart m hm y = 0 := by
        rw [hy, map_sub, show oneParticlePart m hm e = oneParticlePart m hm x from
          oneParticlePart_embedding m hm _, sub_self]
      rw [← h1, h2, inner_zero_left]
    · let z : ScalarFockSpace m hm := pureFock (OneParticleSpace m hm) n v
      have h1 : inner ℂ e z = 0 := by
        show inner ℂ (oneParticleEmbedding (OneParticleSpace m hm) (oneParticlePart m hm x))
          (pureFock (OneParticleSpace m hm) n v) = 0
        rw [embedding_eq_pureFock]; exact inner_pureFock_of_ne m hm (Ne.symm hn) _ _
      have h3 : (windowProj m hm).toClm z = 0 := windowProj_pureFock m hm hn v
      have h2 : inner ℂ x z = 0 := by
        rw [← hx, (windowProj m hm).self_adjoint, h3, inner_zero_right]
      show inner ℂ (x - e) z = 0
      rw [inner_sub_left, h1, h2, sub_zero]
  have h := congrArg (fun T => T y) hA
  exact inner_self_eq_zero.mp h

theorem symmetricProduct_one (f : Lp ℂ 2 (MassShellLorentz.measure m)) :
    symmetricProduct (MassShellLorentz.measure m) 1 (fun _ => f)
      =ᵐ[Measure.pi fun _ : Fin 1 => MassShellLorentz.measure m] fun x => f (x 0) := by
  have h : symmetricProduct (MassShellLorentz.measure m) 1 (fun _ => f) =
      product (MassShellLorentz.measure m) 1 (fun _ => f) := by
    simp only [symmetricProduct, symmetricSum, normalization]
    rw [Fintype.sum_unique]
    simp
  rw [h]
  filter_upwards [product_ae (MassShellLorentz.measure m) 1 (fun _ => f)] with x hx
  rw [hx, Fin.prod_univ_one]

theorem windowProj_embedding {f : OneParticleSpace m hm}
    (hf : ∀ᵐ p ∂(massShellMeasure m hm), f p ≠ 0 →
      2 * Real.pi * energy m p ≤ 2 * Real.pi * m + Real.pi * m) :
    (windowProj m hm).toClm (oneParticleEmbedding (OneParticleSpace m hm) f) =
      oneParticleEmbedding (OneParticleSpace m hm) f := by
  let S : Set (Fin 4 → ℝ) := (fun q => q 0) ⁻¹' windowSet m
  have hS : MeasurableSet S := measurableSet_Icc.preimage (measurable_pi_apply 0)
  rw [embedding_eq_pureFock]
  refine (DirectSumBorelPVM.directSum_single (sectorPVM m) S hS 1
    (pureTensor (OneParticleSpace m hm) 1 fun _ => f)).trans ?_
  rw [pureFock_apply]
  refine congrArg (lp.single (E := fun n => Sector m n) 2 1) ?_
  apply (realizationLinearIsometry (MassShellLorentz.measure m) 1).injective
  refine (BorelPVMIsometricCompression.compress_intertwine (ambientPVM m 1)
    (realizationLinearIsometry (MassShellLorentz.measure m) 1)
    (ambient_preserves_realization m 1) S hS _).trans ?_
  have hr : realizationLinearIsometry (MassShellLorentz.measure m) 1
      (pureTensor (OneParticleSpace m hm) 1 fun _ => f) =
        symmetricProduct (MassShellLorentz.measure m) 1 (fun _ => f) :=
    realization_pureTensor (MassShellLorentz.measure m) 1 _
  rw [hr]
  apply Lp.ext
  have h1 := MeasurableMapPVMOnL2.borelPVM4_coeFn
    (μ := Measure.pi fun _ : Fin 1 => MassShellLorentz.measure m)
    (MassShellSpectrum.totalMomentum m 1) (MassShellSpectrum.measurable_totalMomentum m 1) S hS
    (symmetricProduct (MassShellLorentz.measure m) 1 fun _ => f)
  have h3 : ∀ᵐ x ∂(Measure.pi fun _ : Fin 1 => MassShellLorentz.measure m),
      f (x 0) ≠ 0 → 2 * Real.pi * energy m (x 0) ≤ 2 * Real.pi * m + Real.pi * m :=
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin 1 => MassShellLorentz.measure m) 0).ae hf
  filter_upwards [h1, symmetricProduct_one m f, h3] with x a b c
  refine a.trans ?_
  by_cases hx : x ∈ MassShellSpectrum.totalMomentum m 1 ⁻¹' S
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx, b]
    by_contra hne
    apply hx
    have := c (Ne.symm hne)
    refine ⟨MassShellSpectrum.positive_sector_energy_gap m hm 1 one_pos x, ?_⟩
    show MassShellSpectrum.totalMomentum m 1 x 0 ≤ _
    rw [MassShellSpectrum.totalMomentum_time, Fin.sum_univ_one]
    exact this

end window

section density

def spatialShift (t : Momentum) : MinkowskiSpace := Fin.cons 0 fun i => t i / (2 * Real.pi)

theorem translationFrequency_spatialShift (t p : Momentum) :
    translationFrequency m hm (spatialShift t) p = inner ℝ p t := by
  unfold translationFrequency
  rw [FreeScalarTranslationSpectrum.massShellEmbed_eq]
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  simp only [PiLp.inner_apply, Fin.sum_univ_succ, spatialShift, shell_zero, Fin.cons_zero,
    Fin.cons_succ, shell_succ]
  simp
  field_simp

theorem inner_oneParticleTranslation (u : OneParticleSpace m hm) (a : MinkowskiSpace) :
    inner ℂ u (oneParticleTranslation m hm a u) =
      ∫ p, Complex.exp ((translationFrequency m hm a p : ℂ) * Complex.I) * ((‖u p‖ ^ 2 : ℝ) : ℂ)
        ∂(massShellMeasure m hm) := by
  have h : ((oneParticleTranslation m hm a u : OneParticleSpace m hm) : Momentum → ℂ)
      =ᵐ[massShellMeasure m hm]
        fun p => UnboundedOperator.phaseSymbol (translationFrequency m hm a) 1 p * u p :=
    UnboundedOperator.phaseL2_coeFn _ (translationFrequency_continuous m hm a).measurable 1
      (u : Lp ℂ 2 (massShellMeasure m hm))
  refine (L2.inner_def (𝕜 := ℂ) (u : Lp ℂ 2 (massShellMeasure m hm))
    (oneParticleTranslation m hm a u : OneParticleSpace m hm)).trans (integral_congr_ae ?_)
  filter_upwards [h] with p hp
  rw [hp, RCLike.inner_apply]
  unfold UnboundedOperator.phaseSymbol
  have hn : u p * conj (u p) = ((‖u p‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [mul_assoc, hn, one_mul, mul_comm Complex.I]

def momentumDensity (u : OneParticleSpace m hm) : Measure Momentum :=
  (massShellMeasure m hm).withDensity fun p => ENNReal.ofReal (‖u p‖ ^ 2)

theorem aemeasurable_sq_norm (u : OneParticleSpace m hm) :
    AEMeasurable (fun p => ENNReal.ofReal (‖u p‖ ^ 2)) (massShellMeasure m hm) :=
  ((Lp.aestronglyMeasurable (u : Lp ℂ 2 (massShellMeasure m hm))).norm.aemeasurable.pow_const
    2).ennreal_ofReal

theorem integrable_sq_norm (u : OneParticleSpace m hm) :
    Integrable (fun p => ‖u p‖ ^ 2) (massShellMeasure m hm) :=
  (Lp.memLp (u : Lp ℂ 2 (massShellMeasure m hm))).norm.integrable_sq

local instance (u : OneParticleSpace m hm) :
    IsFiniteMeasure (momentumDensity m hm u) :=
  isFiniteMeasure_withDensity_ofReal (integrable_sq_norm m hm u).2

theorem charFun_momentumDensity (u : OneParticleSpace m hm) (t : Momentum) :
    charFun (momentumDensity m hm u) t =
      inner ℂ u (oneParticleTranslation m hm (spatialShift t) u) := by
  rw [inner_oneParticleTranslation, charFun_apply, momentumDensity,
    integral_withDensity_eq_integral_toReal_smul₀ (aemeasurable_sq_norm m hm u)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only [translationFrequency_spatialShift, ENNReal.toReal_ofReal (sq_nonneg ‖u p‖),
    Complex.real_smul]
  ring

theorem norm_ae_eq_of_translation {u w : OneParticleSpace m hm}
    (h : ∀ a, inner ℂ u (oneParticleTranslation m hm a u) =
      inner ℂ w (oneParticleTranslation m hm a w)) :
    ∀ᵐ p ∂(massShellMeasure m hm), ‖u p‖ = ‖w p‖ := by
  have hd : momentumDensity m hm u = momentumDensity m hm w :=
    Measure.ext_of_charFun (funext fun t => by
      rw [charFun_momentumDensity, charFun_momentumDensity, h])
  have hfi : ∫⁻ p, ENNReal.ofReal (‖u p‖ ^ 2) ∂(massShellMeasure m hm) ≠ ⊤ :=
    (integrable_sq_norm m hm u).lintegral_lt_top.ne
  have := (withDensity_eq_iff (aemeasurable_sq_norm m hm u) (aemeasurable_sq_norm m hm w) hfi).mp hd
  filter_upwards [this] with p hp
  have h2 := (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)).mp hp
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2

end density

theorem translationFrequency_neg (a : MinkowskiSpace) (p : Momentum) :
    translationFrequency m hm (-a) p = -translationFrequency m hm a p := by
  unfold translationFrequency
  rw [WithLp.toLp_neg, inner_neg_left]; ring

theorem inner_neg_oneParticleTranslation (a : MinkowskiSpace) (u : OneParticleSpace m hm) :
    inner ℂ (oneParticleTranslation m hm (-a) u) u =
      inner ℂ u (oneParticleTranslation m hm a u) := by
  rw [← inner_conj_symm, inner_oneParticleTranslation, inner_oneParticleTranslation,
    ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only [map_mul, map_neg, Complex.conj_ofReal, translationFrequency_neg,
    ← Complex.exp_conj, Complex.conj_I, Complex.ofReal_neg, neg_mul, mul_neg, neg_neg]

theorem norm_oneParticlePart_cpt (Θ : CPTOperator (ScalarFockSpace m hm))
    (hrev : ∀ (a : MinkowskiSpace) v, Θ.toFun ((freeScalarField m hm).poincareRep (a, 1) v) =
      (freeScalarField m hm).poincareRep ((-a : MinkowskiSpace), 1) (Θ.toFun v))
    {u : OneParticleSpace m hm}
    (hs : ∀ᵐ p ∂(massShellMeasure m hm), u p ≠ 0 →
      2 * Real.pi * energy m p ≤ 2 * Real.pi * m + Real.pi * m) :
    ∀ᵐ p ∂(massShellMeasure m hm),
      ‖(oneParticlePart m hm (Θ.toFun (oneParticleEmbedding (OneParticleSpace m hm) u))) p‖ =
        ‖u p‖ := by
  let x : ScalarFockSpace m hm := oneParticleEmbedding (OneParticleSpace m hm) u
  have hEx : (windowProj m hm).toClm x = x := windowProj_embedding m hm hs
  have hpvm : (fullDomainTheory m hm).spectralMeasureH.pvm = FredenhagenFreeNet.energyPVM m hm :=
    FreeScalarCPTWightman.pvm_eq m hm
  have hE : ∀ y, ((fullDomainTheory m hm).spectralMeasureH.pvm.proj
      (Set.Icc (2 * Real.pi * m) (2 * Real.pi * m + Real.pi * m)) measurableSet_Icc).toClm y =
        (windowProj m hm).toClm y := fun y => by rw [hpvm]; rfl
  have hΘE : (windowProj m hm).toClm (Θ.toFun x) = Θ.toFun x := by
    rw [← hE]
    exact (cpt_preserves_mass_gap (fullDomainTheory m hm) (2 * Real.pi * m)
      (FreeScalarCPTWightman.pvm_hasGap m hm) Θ (fun a v _ => hrev a v)
      (fun _ _ => Submodule.mem_top) (Real.pi * m) (by positivity) x Submodule.mem_top
      ((hE x).trans hEx)).2.2
  have hg := eq_embedding_of_windowProj m hm hΘE
  have hU : ∀ (a : MinkowskiSpace) (w : OneParticleSpace m hm),
      (freeScalarField m hm).poincareRep (a, 1) (oneParticleEmbedding (OneParticleSpace m hm) w) =
        oneParticleEmbedding (OneParticleSpace m hm) (oneParticleTranslation m hm a w) :=
    fun a w => by
      refine ((FreeScalarCPTWightman.poincareRep_apply m hm (a, 1) _).trans
        (poincare_embedding m hm ((a, (1 : SL2C)) : PoincareCover) w)).trans ?_
      rw [FreeScalarTranslationSpectrum.poincareOneParticle_translation]
  refine norm_ae_eq_of_translation m hm (u := oneParticlePart m hm (Θ.toFun x)) (w := u) fun a => ?_
  have h1 := hrev (-a) x
  rw [neg_neg] at h1
  calc inner ℂ (oneParticlePart m hm (Θ.toFun x))
        (oneParticleTranslation m hm a (oneParticlePart m hm (Θ.toFun x)))
      = inner ℂ (oneParticleEmbedding (OneParticleSpace m hm) (oneParticlePart m hm (Θ.toFun x)))
          (oneParticleEmbedding (OneParticleSpace m hm)
            (oneParticleTranslation m hm a (oneParticlePart m hm (Θ.toFun x)))) :=
        (LinearIsometry.inner_map_map _ _ _).symm
    _ = inner ℂ (Θ.toFun x) ((freeScalarField m hm).poincareRep (a, 1) (Θ.toFun x)) := by
        rw [← hU, hg]; rfl
    _ = inner ℂ (Θ.toFun x)
          (Θ.toFun ((freeScalarField m hm).poincareRep ((-a : MinkowskiSpace), 1) x)) := by
        rw [h1]
    _ = inner ℂ ((freeScalarField m hm).poincareRep ((-a : MinkowskiSpace), 1) x) x :=
        Θ.antiunitary _ _
    _ = inner ℂ (oneParticleEmbedding (OneParticleSpace m hm) (oneParticleTranslation m hm (-a) u))
          (oneParticleEmbedding (OneParticleSpace m hm) u) := by
        rw [show (freeScalarField m hm).poincareRep ((-a : MinkowskiSpace), 1) x = _ from
          hU (-a) u]
        rfl
    _ = inner ℂ (oneParticleTranslation m hm (-a) u) u := LinearIsometry.inner_map_map _ _ _
    _ = _ := inner_neg_oneParticleTranslation m hm a u

theorem flip_algebra {s : ℝ} {χ H G : ℂ} (h1 : ‖H‖ = ‖(s : ℂ) * χ‖)
    (h2 : ‖G‖ = ‖(s : ℂ)‖) (h3 : ‖H + G‖ = ‖(s : ℂ) * χ + s‖)
    (h4 : ‖H - Complex.I * G‖ = ‖(s : ℂ) * χ + Complex.I * s‖) : H = conj χ * G := by
  have sq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have e1 := (sq H).symm.trans ((congrArg (· ^ 2) h1).trans (sq _))
  have e2 := (sq G).symm.trans ((congrArg (· ^ 2) h2).trans (sq _))
  have e3 := (sq _).symm.trans ((congrArg (· ^ 2) h3).trans (sq _))
  have e4 := (sq _).symm.trans ((congrArg (· ^ 2) h4).trans (sq _))
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul,
    one_mul, zero_sub, zero_add, sub_zero, add_zero, sub_neg_eq_add, mul_zero] at e1 e2 e3 e4
  have k1 : H.re * G.re + H.im * G.im = s ^ 2 * χ.re := by nlinarith
  have k2 : H.re * G.im - H.im * G.re = s ^ 2 * χ.im := by nlinarith
  by_cases hs : s = 0
  · subst hs
    have g1 : G = 0 := norm_eq_zero.mp (by simpa using h2)
    have g2 : H = 0 := norm_eq_zero.mp (by simpa using h1)
    rw [g1, g2, mul_zero]
  · have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
    apply Complex.ext
    · apply mul_left_cancel₀ hs2
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      linear_combination G.re * k1 + G.im * k2 - H.re * e2
    · apply mul_left_cancel₀ hs2
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
      linear_combination G.im * k1 - G.re * k2 - H.im * e2

theorem eq_at_of_ae_eq {φ ψ : Momentum → ℝ} {q : Momentum} (hφ : ContinuousAt φ q)
    (hψ : ContinuousAt ψ q) (h : ∀ᵐ p ∂(massShellMeasure m hm), φ p = ψ p) : φ q = ψ q := by
  have hd : Dense {p | φ p = ψ p} := Measure.dense_of_ae h
  have : (𝓝[{p | φ p = ψ p}] q).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hd q)
  have h1 : Tendsto φ (𝓝[{p | φ p = ψ p}] q) (𝓝 (φ q)) := hφ.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto ψ (𝓝[{p | φ p = ψ p}] q) (𝓝 (ψ q)) := hψ.tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique h1
    (h2.congr' (eventually_nhdsWithin_of_forall fun p hp => Eq.symm hp))

def energyBump (p : Momentum) : ℝ := max 0 (3 / 2 * m - energy m p)

include hm in
theorem energyBump_continuous : Continuous (energyBump m) := by
  unfold energyBump
  have := (energy_contDiff hm).continuous
  fun_prop

theorem energyBump_support {p : Momentum} (h : energyBump m p ≠ 0) : energy m p < 3 / 2 * m := by
  by_contra hc
  exact h (max_eq_left (by linarith [not_lt.mp hc]))

theorem norm_le_energy (p : Momentum) : ‖p‖ ≤ energy m p := by
  unfold energy
  exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg m])

theorem energyBump_hasCompactSupport : HasCompactSupport fun p => (energyBump m p : ℂ) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Momentum) (3 / 2 * m))
  intro p hp
  have h : energyBump m p ≠ 0 := fun h => hp (by simp [h])
  rw [mem_closedBall_zero_iff]
  exact (norm_le_energy m p).trans (energyBump_support m h).le

include hm in
theorem measurable_logPhase (q : Momentum) : Measurable (logPhase m q) := by
  unfold logPhase
  have := (continuous_coshGap m hm q).measurable
  fun_prop

theorem norm_logPhase (q p : Momentum) : ‖logPhase m q p‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem preserving_logPhaseWaves_yields_false (Θ : CPTOperator (ScalarFockSpace m hm))
    (hrev : ∀ (a : MinkowskiSpace) v, Θ.toFun ((freeScalarField m hm).poincareRep (a, 1) v) =
      (freeScalarField m hm).poincareRep ((-a : MinkowskiSpace), 1) (Θ.toFun v))
    (hwaves : ∀ u ∈ logPhaseWaves m hm, oneParticlePart m hm
      (Θ.toFun (oneParticleEmbedding (OneParticleSpace m hm) u)) ∈ logPhaseWaves m hm) :
    False := by
  let ι := oneParticleEmbedding (OneParticleSpace m hm)
  let J : OneParticleSpace m hm → OneParticleSpace m hm :=
    fun u => oneParticlePart m hm (Θ.toFun (ι u))
  have hJ : ∀ u ∈ logPhaseWaves m hm, J u ∈ logPhaseWaves m hm := hwaves
  have hbc : Continuous fun p => (energyBump m p : ℂ) :=
    Complex.continuous_ofReal.comp (energyBump_continuous m hm)
  have hbL : MemLp (fun p => (energyBump m p : ℂ)) 2 (massShellMeasure m hm) :=
    hbc.memLp_of_hasCompactSupport (energyBump_hasCompactSupport m)
  let w : OneParticleSpace m hm := hbL.toLp _
  have hw : (w : Momentum → ℂ) =ᵐ[massShellMeasure m hm] fun p => (energyBump m p : ℂ) :=
    hbL.coeFn_toLp
  have hwg : w ∈ logPhaseWaves m hm := mem_logPhaseWaves_of_continuous m hm hbc hw
  obtain ⟨-, F, hF, hreg⟩ := hJ w hwg
  obtain ⟨q, hqE, hqF⟩ : ∃ q : Momentum, energy m q < 3 / 2 * m ∧ q ∈ Fᶜ := by
    have hd : Dense Fᶜ := Measure.dense_of_ae (μ := (volume : Measure Momentum))
      (p := fun x => x ∉ F) (compl_mem_ae_iff.mpr (hF.measure_zero volume))
    have ho : IsOpen {q : Momentum | energy m q < 3 / 2 * m} :=
      isOpen_lt (energy_contDiff hm).continuous continuous_const
    obtain ⟨q, h1, h2⟩ := hd.inter_open_nonempty _ ho ⟨0, by
      show energy m 0 < 3 / 2 * m
      rw [energy_zero hm]; linarith⟩
    exact ⟨q, h1, h2⟩
  have hχL : MemLp (fun p => (energyBump m p : ℂ) * logPhase m q p) 2 (massShellMeasure m hm) := by
    refine hbL.mono (hbc.measurable.mul (measurable_logPhase m hm q)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    rw [norm_mul, norm_logPhase, mul_one]
  let v : OneParticleSpace m hm := hχL.toLp _
  have hv : (v : Momentum → ℂ) =ᵐ[massShellMeasure m hm]
      fun p => (energyBump m p : ℂ) * logPhase m q p := hχL.coeFn_toLp
  have hvg : v ∈ logPhaseWaves m hm := mem_logPhaseWaves_of_logPhase m hm hbc q hv
  have hadd : ∀ c : ℂ, ((v + c • w : OneParticleSpace m hm) : Momentum → ℂ)
      =ᵐ[massShellMeasure m hm]
        fun p => (energyBump m p : ℂ) * logPhase m q p + c * energyBump m p := fun c => by
    have h1 : ((v + c • w : OneParticleSpace m hm) : Momentum → ℂ)
        =ᵐ[massShellMeasure m hm] fun p => v p + (c • w : OneParticleSpace m hm) p :=
      Lp.coeFn_add (v : Lp ℂ 2 (massShellMeasure m hm)) (c • w : OneParticleSpace m hm)
    have h2 : ((c • w : OneParticleSpace m hm) : Momentum → ℂ)
        =ᵐ[massShellMeasure m hm] fun p => c * w p :=
      Lp.coeFn_smul c (w : Lp ℂ 2 (massShellMeasure m hm))
    filter_upwards [h1, h2, hv, hw] with p a b c d
    rw [a, b, c, d]
  have hJadd : ∀ c : ℂ, ((J (v + c • w) : OneParticleSpace m hm) : Momentum → ℂ)
      =ᵐ[massShellMeasure m hm] fun p => J v p + conj c * J w p := fun c => by
    have h0 : J (v + c • w) = J v + conj c • J w := by
      let a : ScalarFockSpace m hm := ι v
      let b : ScalarFockSpace m hm := ι w
      have h : Θ.toFun (a + c • b) = Θ.toFun a + conj c • Θ.toFun b := by
        have h := Θ.antilinear 1 c a b
        rwa [one_smul, map_one, one_smul] at h
      have h5 : ι (v + c • w) = a + c • b :=
        (map_add ι v (c • w)).trans (congrArg (ι v + ·) (map_smul ι c w))
      show oneParticlePart m hm (Θ.toFun (ι (v + c • w))) =
        oneParticlePart m hm (Θ.toFun a) + conj c • oneParticlePart m hm (Θ.toFun b)
      rw [h5, h, map_add, map_smul]
    have h1 : ((J v + conj c • J w : OneParticleSpace m hm) : Momentum → ℂ)
        =ᵐ[massShellMeasure m hm] fun p => J v p + (conj c • J w : OneParticleSpace m hm) p :=
      Lp.coeFn_add (J v : Lp ℂ 2 (massShellMeasure m hm)) (conj c • J w : OneParticleSpace m hm)
    have h2 : ((conj c • J w : OneParticleSpace m hm) : Momentum → ℂ)
        =ᵐ[massShellMeasure m hm] fun p => conj c * J w p :=
      Lp.coeFn_smul (conj c) (J w : Lp ℂ 2 (massShellMeasure m hm))
    rw [h0]
    filter_upwards [h1, h2] with p a b
    rw [a, b]
  have hsupp : ∀ p, energyBump m p ≠ 0 →
      2 * Real.pi * energy m p ≤ 2 * Real.pi * m + Real.pi * m := fun p hp => by
    nlinarith [energyBump_support m hp, Real.pi_pos]
  have kw := norm_oneParticlePart_cpt m hm Θ hrev (u := w) (by
    filter_upwards [hw] with p a h
    exact hsupp p fun h0 => h (by rw [a, h0, Complex.ofReal_zero]))
  have kv := norm_oneParticlePart_cpt m hm Θ hrev (u := v) (by
    filter_upwards [hv] with p a h
    exact hsupp p fun h0 => h (by rw [a, h0, Complex.ofReal_zero, zero_mul]))
  have kc : ∀ c : ℂ, ∀ᵐ p ∂(massShellMeasure m hm), ‖(J (v + c • w)) p‖ = ‖(v + c • w) p‖ :=
    fun c => norm_oneParticlePart_cpt m hm Θ hrev (u := v + c • w) (by
      filter_upwards [hadd c] with p a h
      exact hsupp p fun h0 => h (by rw [a, h0, Complex.ofReal_zero, zero_mul, mul_zero, add_zero]))
  have hflip : ∀ᵐ p ∂(massShellMeasure m hm), J v p = conj (logPhase m q p) * J w p := by
    filter_upwards [kw, kv, kc 1, kc Complex.I, hadd 1, hadd Complex.I, hJadd 1,
      hJadd Complex.I, hv, hw] with p a1 a2 a3 a4 b1 b2 b3 b4 c1 c2
    refine flip_algebra (s := energyBump m p) (χ := logPhase m q p) ?_ ?_ ?_ ?_
    · rw [← c1]; exact a2
    · rw [← c2]; exact a1
    · rw [b1, b3, map_one, one_mul, one_mul] at a3; exact a3
    · rw [b2, b4, Complex.conj_I, neg_mul, ← sub_eq_add_neg] at a4; exact a4
  obtain ⟨G₀, hG₀, hG⟩ := hreg q hqF
  obtain ⟨A, B, hA, hB, hH⟩ := (hJ v hvg).1 q
  have hz := no_conjugate_germ m hm q (A := fun p => conj (A p)) (B := fun p => conj (B p))
    (C := fun p => conj (G₀ p)) (Complex.continuous_conj.continuousAt.comp hA)
    (Complex.continuous_conj.continuousAt.comp hB)
    (Complex.continuous_conj.continuousAt.comp hG₀) (by
      filter_upwards [hflip, hG, hH] with p a b c
      rw [b, c] at a
      have := congrArg conj a
      simp only [map_add, map_mul, Complex.conj_conj] at this
      rw [this]; ring)
  have hG0 : G₀ q = 0 := by simpa using hz
  have hn : ‖G₀ q‖ = energyBump m q := eq_at_of_ae_eq m hm hG₀.norm
    (energyBump_continuous m hm).continuousAt (by
    filter_upwards [kw, hG, hw] with p a b c
    rw [← b]
    refine a.trans ?_
    rw [c, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ energyBump m p from le_max_left _ _)])
  rw [hG0, norm_zero] at hn
  have : 0 < energyBump m q := lt_max_of_lt_right (by linarith)
  linarith

theorem translation_reversal_of_dense {K : Submodule ℂ (ScalarFockSpace m hm)}
    (hK : Dense (K : Set (ScalarFockSpace m hm))) (Θ : CPTOperator (ScalarFockSpace m hm))
    (hint : ∀ (a : MinkowskiSpace) v, v ∈ K →
      Θ.toFun ((freeScalarField m hm).poincareRep (a, 1) v) =
        (freeScalarField m hm).poincareRep ((-a : MinkowskiSpace), 1) (Θ.toFun v))
    (a : MinkowskiSpace) (v : ScalarFockSpace m hm) :
    Θ.toFun ((freeScalarField m hm).poincareRep (a, 1) v) =
      (freeScalarField m hm).poincareRep ((-a : MinkowskiSpace), 1) (Θ.toFun v) := by
  have hf : Continuous fun u : ScalarFockSpace m hm =>
      Θ.toFun ((freeScalarField m hm).poincareRep (a, 1) u) :=
    Θ.toAntiunitaryInvolution.continuous.comp ((freeScalarField m hm).poincareRep (a, 1)).continuous
  have hg : Continuous fun u : ScalarFockSpace m hm =>
      (freeScalarField m hm).poincareRep ((-a : MinkowskiSpace), 1) (Θ.toFun u) :=
    ((freeScalarField m hm).poincareRep ((-a : MinkowskiSpace), 1)).continuous.comp
      Θ.toAntiunitaryInvolution.continuous
  exact congrFun (Continuous.ext_on hK hf hg fun u hu => hint a u hu) v

theorem logPhaseTheory_no_cpt :
    ¬ ∃ Θ : CPTOperator (ScalarFockSpace m hm),
      Θ.toFun (logPhaseTheory m hm).vacuum = (logPhaseTheory m hm).vacuum ∧
      (∀ v, v ∈ (logPhaseTheory m hm).commonDomain →
        Θ.toFun v ∈ (logPhaseTheory m hm).commonDomain) ∧
      (∀ (a : MinkowskiSpace) v, v ∈ (logPhaseTheory m hm).commonDomain →
        Θ.toFun ((logPhaseTheory m hm).poincareRep (a, 1) v) =
          (logPhaseTheory m hm).poincareRep ((-a : MinkowskiSpace), 1) (Θ.toFun v)) := by
  rintro ⟨Θ, -, hdom, hint⟩
  exact preserving_logPhaseWaves_yields_false m hm Θ
    (translation_reversal_of_dense m hm (logPhaseDomain_dense m hm) Θ hint)
    fun u hu => hdom (oneParticleEmbedding (OneParticleSpace m hm) u) (by
      show oneParticlePart m hm (oneParticleEmbedding (OneParticleSpace m hm) u) ∈
        logPhaseWaves m hm
      rw [oneParticlePart_embedding]; exact hu)

theorem jostPointReflection_holds (qft : WightmanTheory Unit (ScalarFockSpace m hm)) :
    JostPointReflectionProperty qft := by
  refine jost_point_total_reflection_axiom qft (bargmann_hall_wightman_extension_axiom qft ?_)
  refine ⟨⟨fun μ => if μ = 0 then Complex.I else 0, ?_, ?_⟩,
    ⟨fun _ => (‖qft.vacuum‖ : ℂ) ^ 2, analyticOn_const, rfl⟩⟩
  · simp
  · simp [lorentzInner, minkowskiMetric, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

theorem not_forall_domain_preserving_cpt :
    ¬ ∀ {FieldIndex : Type} [Fintype FieldIndex] [DecidableEq FieldIndex]
        {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (qft : WightmanTheory FieldIndex H),
      ∃ Θ : CPTOperator H,
        Θ.toFun qft.vacuum = qft.vacuum ∧
        (∀ v : H, v ∈ qft.commonDomain → Θ.toFun v ∈ qft.commonDomain) ∧
        (∀ (a : MinkowskiSpace) (v : H), v ∈ qft.commonDomain →
          Θ.toFun (qft.poincareRep (a, 1) v) =
            qft.poincareRep ((-a : MinkowskiSpace), 1) (Θ.toFun v)) :=
  fun h => logPhaseTheory_no_cpt 1 one_pos (h (logPhaseTheory 1 one_pos))

theorem not_forall_jost_domain_preserving_cpt :
    ¬ ∀ {FieldIndex : Type} [Fintype FieldIndex] [DecidableEq FieldIndex]
        {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (qft : WightmanTheory FieldIndex H), JostPointReflectionProperty qft →
      JostPointReflectionProperty qft ∧
      ∃ Θ : CPTOperator H,
        Θ.toFun qft.vacuum = qft.vacuum ∧
        (∀ v : H, v ∈ qft.commonDomain → Θ.toFun v ∈ qft.commonDomain) ∧
        (∀ (a : MinkowskiSpace) (v : H), v ∈ qft.commonDomain →
          Θ.toFun (qft.poincareRep (a, 1) v) =
            qft.poincareRep ((-a : MinkowskiSpace), 1) (Θ.toFun v)) :=
  fun h => logPhaseTheory_no_cpt 1 one_pos
    (h (logPhaseTheory 1 one_pos) (jostPointReflection_holds 1 one_pos _)).2

assert_pure_kernel continuous_coshGap
assert_pure_kernel coshGap_self
assert_pure_kernel coshGap_pos
assert_pure_kernel continuousAt_logPhase
assert_pure_kernel exists_logPhase_eq
assert_pure_kernel exists_near_logPhase
assert_pure_kernel germ_identity_at_angle
assert_pure_kernel no_conjugate_germ
assert_pure_kernel metric_eq_neg_coshGap
assert_pure_kernel coshGap_shellMap
assert_pure_kernel logPhase_shellMap
assert_pure_kernel translationFrequency_continuous
assert_pure_kernel logPhaseWaves_translation
assert_pure_kernel logPhaseWaves_lorentz
assert_pure_kernel logPhaseWaves_poincare
assert_pure_kernel mem_logPhaseWaves_of_continuous
assert_pure_kernel mem_logPhaseWaves_of_logPhase
assert_pure_kernel logPhaseWaves_dense
assert_pure_kernel oneParticlePart_embedding
assert_pure_kernel embedding_eq_pureFock
assert_pure_kernel poincare_embedding
assert_pure_kernel oneParticlePart_poincare
assert_pure_kernel mem_logPhaseDomain
assert_pure_kernel logPhaseDomain_dense
assert_pure_kernel inner_pureFock_of_ne
assert_pure_kernel oneParticlePart_vacuum
assert_pure_kernel windowProj_pureFock
assert_pure_kernel eq_embedding_of_windowProj
assert_pure_kernel symmetricProduct_one
assert_pure_kernel windowProj_embedding
assert_pure_kernel translationFrequency_spatialShift
assert_pure_kernel inner_oneParticleTranslation
assert_pure_kernel aemeasurable_sq_norm
assert_pure_kernel integrable_sq_norm
assert_pure_kernel charFun_momentumDensity
assert_pure_kernel norm_ae_eq_of_translation
assert_pure_kernel translationFrequency_neg
assert_pure_kernel inner_neg_oneParticleTranslation
assert_pure_kernel norm_oneParticlePart_cpt
assert_pure_kernel flip_algebra
assert_pure_kernel eq_at_of_ae_eq
assert_pure_kernel energyBump_continuous
assert_pure_kernel energyBump_support
assert_pure_kernel norm_le_energy
assert_pure_kernel energyBump_hasCompactSupport
assert_pure_kernel measurable_logPhase
assert_pure_kernel norm_logPhase
assert_pure_kernel fullDomainTheory
assert_pure_kernel preserving_logPhaseWaves_yields_false
assert_pure_kernel translation_reversal_of_dense
assert_pure_kernel logPhaseTheory_no_cpt
assert_pure_kernel jostPointReflection_holds
assert_pure_kernel not_forall_domain_preserving_cpt
assert_pure_kernel not_forall_jost_domain_preserving_cpt

end PhysProof.FreeScalarCPTDomainRefuted
