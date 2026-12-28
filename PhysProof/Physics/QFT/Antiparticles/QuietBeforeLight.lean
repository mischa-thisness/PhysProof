import PhysProof.Physics.QFT.Antiparticles.SwitchedDevices

/-! Quiet Before Light — If bounded operations that light can't connect commute or anticommute and the field is in the vacuum, a sender that starts excited changes nothing in a receiver, in any starting state, until light can arrive. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ComplexConjugate Topology

namespace PhysProof.Antiparticles

section wait

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem pulse_intertwine {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    [CompleteSpace L] {A G G' : L →L[ℂ] L} (h : A ∘L G = G' ∘L A) (ε : ℝ) :
    A ∘L pulse G ε = pulse G' ε ∘L A := by
  let +nondep : NormedAlgebra ℚ (L →L[ℂ] L) := .restrictScalars ℚ ℂ _
  have h1 : SemiconjBy A ((ε : ℂ) • ((-Complex.I) • G)) ((ε : ℂ) • ((-Complex.I) • G')) := by
    change A * _ = _ * A
    rw [mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc]
    exact congrArg (fun T => (ε : ℂ) • ((-Complex.I) • T)) h
  exact h1.exp_right

theorem inner_pulse {G : K →L[ℂ] K} (hG : IsSelfAdjoint G) (ε : ℝ) (x y : K) :
    inner ℂ (pulse G ε x) (pulse G ε y) = inner ℂ x y :=
  (⟨(pulse G ε).toLinearMap, norm_pulse hG ε⟩ : K →ₗᵢ[ℂ] K).inner_map_map x y

theorem pulse_neg (G : K →L[ℂ] K) (ε : ℝ) : pulse (-G) ε = pulse G (-ε) := by
  rw [pulse, pulse, smul_neg, smul_neg, Complex.ofReal_neg, neg_smul (ε : ℂ)]

theorem isSelfAdjoint_units_smul {G : K →L[ℂ] K} (hG : IsSelfAdjoint G) (σ : ℤˣ) :
    IsSelfAdjoint (σ • G) := by
  rcases Int.units_eq_one_or σ with hs | hs
  · rwa [hs, one_smul]
  · rw [hs, Units.neg_smul, one_smul]
    exact hG.neg

def both (V V' : K →L[ℂ] K) : WithDevice K →L[ℂ] WithDevice K :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ K K).symm.toContinuousLinearMap ∘L
    ((V ∘L WithLp.fstL 2 ℂ K K).prod (V' ∘L WithLp.sndL 2 ℂ K K))

theorem both_coupling {A V V' : K →L[ℂ] K} (h1 : A ∘L V = V' ∘L A)
    (h2 : A.adjoint ∘L V' = V ∘L A.adjoint) :
    both V V' ∘L coupling A = coupling A ∘L both V V' := by
  refine ContinuousLinearMap.ext fun z => ?_
  change WithLp.toLp 2 (V (A.adjoint z.snd), V' (A z.fst)) =
    WithLp.toLp 2 (A.adjoint (V' z.snd), A (V z.fst))
  have e1 := congrArg (fun T : K →L[ℂ] K => T z.fst) h1
  have e2 := congrArg (fun T : K →L[ℂ] K => T z.snd) h2
  exact congrArg (WithLp.toLp 2) (Prod.ext e2.symm e1.symm)

omit [CompleteSpace K] in
theorem both_down (V V' : K →L[ℂ] K) (x : K) : both V V' (down x) = down (V x) := by
  change WithLp.toLp 2 (V x, V' 0) = _
  rw [map_zero]
  rfl

theorem both_pulse {A V V' : K →L[ℂ] K} (h1 : A ∘L V = V' ∘L A)
    (h2 : A.adjoint ∘L V' = V ∘L A.adjoint) (ε : ℝ) (z : WithDevice K) :
    both V V' (pulse (coupling A) ε z) = pulse (coupling A) ε (both V V' z) :=
  congrArg (fun T : WithDevice K →L[ℂ] WithDevice K => T z)
    (pulse_intertwine (both_coupling h1 h2) ε)

theorem excited_of_intertwine {A V V' : K →L[ℂ] K} (h1 : A ∘L V = V' ∘L A)
    (h2 : A.adjoint ∘L V' = V ∘L A.adjoint) (hV : ∀ x, ‖V' x‖ = ‖x‖) (ε : ℝ) (x : K) :
    excited A ε (V x) = excited A ε x := by
  rw [excited, excited, ← both_down V V', ← both_pulse h1 h2]
  exact congrArg (· ^ 2) (hV _)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem adjoint_onField (A : H →L[ℂ] H) : (onField A).adjoint = onField A.adjoint := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun z w => ?_).symm
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  change inner ℂ (A.adjoint z.fst) w.fst + inner ℂ (A.adjoint z.snd) w.snd =
    inner ℂ z.fst (A w.fst) + inner ℂ z.snd (A w.snd)
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]

theorem onField_coupling {A B : H →L[ℂ] H} {σ : ℤˣ} (h1 : A ∘L B = σ • (B ∘L A))
    (h2 : A ∘L B.adjoint = σ • (B.adjoint ∘L A)) :
    onField A ∘L coupling B.adjoint = (σ • coupling B.adjoint) ∘L onField A := by
  refine ContinuousLinearMap.ext fun z => ?_
  have e : ((A (B z.snd), A (B.adjoint z.fst)) : H × H) =
      (σ • B (A z.snd), σ • B.adjoint (A z.fst)) :=
    Prod.ext (congrArg (fun T : H →L[ℂ] H => T z.snd) h1)
      (congrArg (fun T : H →L[ℂ] H => T z.fst) h2)
  change WithLp.toLp 2 (A (B.adjoint.adjoint z.snd), A (B.adjoint z.fst)) =
    (σ • coupling B.adjoint) (onField A z)
  rw [ContinuousLinearMap.adjoint_adjoint]
  refine (congrArg (WithLp.toLp 2) e).trans ?_
  change _ = σ • WithLp.toLp 2 (B.adjoint.adjoint (A z.snd), B.adjoint (A z.fst))
  rw [ContinuousLinearMap.adjoint_adjoint]
  rfl

theorem exchange_adjoint {A B : H →L[ℂ] H} {σ : ℤˣ} (h : A ∘L B = σ • (B ∘L A)) :
    A.adjoint ∘L B.adjoint = σ • (B.adjoint ∘L A.adjoint) := by
  have h' := congrArg ContinuousLinearMap.adjoint h
  rcases Int.units_eq_one_or σ with hs | hs
  · simp only [hs, one_smul, ContinuousLinearMap.adjoint_comp] at h' ⊢
    exact h'.symm
  · simp only [hs, Units.neg_smul, one_smul, map_neg, ContinuousLinearMap.adjoint_comp] at h' ⊢
    rw [h', neg_neg]

theorem onField_pulse {A B : H →L[ℂ] H} {σ : ℤˣ} (h1 : A ∘L B = σ • (B ∘L A))
    (h2 : A ∘L B.adjoint = σ • (B.adjoint ∘L A)) (ε : ℝ) :
    onField A ∘L pulse (coupling B.adjoint) ε = pulse (σ • coupling B.adjoint) ε ∘L onField A ∧
      onField A ∘L pulse (σ • coupling B.adjoint) ε =
        pulse (coupling B.adjoint) ε ∘L onField A := by
  have h := onField_coupling h1 h2
  refine ⟨pulse_intertwine h ε, pulse_intertwine ?_ ε⟩
  rcases Int.units_eq_one_or σ with hs | hs
  · simpa [hs] using h
  · rw [hs, Units.neg_smul, one_smul] at h ⊢
    rw [ContinuousLinearMap.comp_neg, h, ContinuousLinearMap.neg_comp, neg_neg]

theorem adjoint_onField_pulse {A B : H →L[ℂ] H} {σ : ℤˣ} (h1 : A ∘L B = σ • (B ∘L A))
    (h2 : A ∘L B.adjoint = σ • (B.adjoint ∘L A)) (ε : ℝ) :
    (onField A).adjoint ∘L pulse (coupling B.adjoint) ε =
        pulse (σ • coupling B.adjoint) ε ∘L (onField A).adjoint ∧
      (onField A).adjoint ∘L pulse (σ • coupling B.adjoint) ε =
        pulse (coupling B.adjoint) ε ∘L (onField A).adjoint := by
  have h3 := exchange_adjoint h2
  rw [ContinuousLinearMap.adjoint_adjoint] at h3
  rw [adjoint_onField]
  exact onField_pulse h3 (exchange_adjoint h1) ε

theorem switched_devices_no_signal {A B : H →L[ℂ] H} {σ : ℤˣ} (h1 : A ∘L B = σ • (B ∘L A))
    (h2 : A ∘L B.adjoint = σ • (B.adjoint ∘L A)) (ε ε' : ℝ) (Ω : H) :
    excited (onField A) ε' (sent B ε Ω) = excited (onField A) ε' (up Ω) :=
  excited_of_intertwine (onField_pulse h1 h2 ε).1 (adjoint_onField_pulse h1 h2 ε).2
    (norm_pulse (isSelfAdjoint_units_smul (isSelfAdjoint_coupling _) σ) ε) ε' (up Ω)

theorem excited_rate {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A : K →L[ℂ] K) (x : K) :
    (fun ε => excited A ε x - ε ^ 2 * ‖A x‖ ^ 2) =o[𝓝 (0 : ℝ)] fun ε => ε ^ 2 := by
  have h := ((WithLp.sndL 2 ℂ K K).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt (0 : ℝ)
    (hasDerivAt_pulse (coupling A) (down x) 0)
  have h1 := h.tendsto_slope.norm.pow 2
  rw [pulse_zero] at h1
  have e1 : ‖((WithLp.sndL 2 ℂ K K).restrictScalars ℝ) ((-Complex.I) • coupling A (down x))‖ =
      ‖A x‖ := by
    change ‖(-Complex.I) • A x‖ = _
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
  rw [e1] at h1
  have e2 : (pulse (coupling A) 0 (down x)).snd = 0 := by rw [pulse_zero]; rfl
  have h2 : (fun ε => excited A ε x - ε ^ 2 * ‖A x‖ ^ 2) =o[𝓝[≠] (0 : ℝ)] fun ε => ε ^ 2 := by
    refine (Asymptotics.isLittleO_iff_tendsto' ?_).mpr ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε h0
      exact absurd ((pow_eq_zero_iff two_ne_zero).mp h0) hε
    · have h3 := h1.sub_const (‖A x‖ ^ 2)
      rw [sub_self] at h3
      refine h3.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      change ‖slope (fun ε => (pulse (coupling A) ε (down x)).snd) 0 ε‖ ^ 2 - _ = _
      rw [slope_def_module, e2, sub_zero, sub_zero, norm_smul, norm_inv, mul_pow, inv_pow,
        Real.norm_eq_abs, sq_abs, excited, sub_div, mul_div_cancel_left₀ _ (pow_ne_zero 2 hε),
        div_eq_inv_mul]
  have h4 := (Asymptotics.isLittleO_insert (x := (0 : ℝ)) (s := {0}ᶜ) (by
    change excited A 0 x - 0 ^ 2 * ‖A x‖ ^ 2 = 0
    rw [excited, e2, norm_zero, zero_pow two_ne_zero, zero_mul, sub_zero])).mpr h2
  rwa [← union_singleton, compl_union_self, nhdsWithin_univ] at h4

theorem excited_ne {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A : K →L[ℂ] K} {x y : K} (h : ‖A x‖ ^ 2 ≠ ‖A y‖ ^ 2) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℝ), excited A ε x ≠ excited A ε y := by
  have h1 := (((excited_rate A x).sub (excited_rate A y)).mono
    (nhdsWithin_le_nhds (s := {0}ᶜ))).tendsto_div_nhds_zero
  filter_upwards [(tendsto_order.mp h1.abs).2 |‖A x‖ ^ 2 - ‖A y‖ ^ 2|
    (by rw [abs_zero]; exact abs_pos.mpr (sub_ne_zero.mpr h)), self_mem_nhdsWithin] with ε hε h0 he
  have h2 : (excited A ε x - ε ^ 2 * ‖A x‖ ^ 2 - (excited A ε y - ε ^ 2 * ‖A y‖ ^ 2)) / ε ^ 2 =
      -(‖A x‖ ^ 2 - ‖A y‖ ^ 2) := by
    rw [he, div_eq_iff (pow_ne_zero 2 h0)]
    ring
  rw [h2, abs_neg] at hε
  exact lt_irrefl _ hε

theorem eventually_ne_start {f r : ℝ → ℝ} {c : ℝ} (hr : ∀ ε, HasDerivAt f (r ε) ε)
    (hd : HasDerivAt r c 0) (hc : c ≠ 0) : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), f ε ≠ f 0 := by
  have h1 : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), r ε ≠ 0 := hd.eventually_ne hc
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp h1
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hδ), self_mem_nhdsWithin]
    with ε hb hne he
  have hb' : |ε| < δ := by simpa using hb
  have hf : ∀ s, ContinuousOn f s := fun s x _ => (hr x).continuousAt.continuousWithinAt
  rcases lt_or_gt_of_ne (show ε ≠ 0 from hne) with hl | hl
  · obtain ⟨x, hx, h0⟩ := exists_hasDerivAt_eq_zero hl (hf _) he fun x _ => hr x
    refine hball ⟨?_, hx.2.ne⟩ h0
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_neg hx.2]
    rw [abs_of_neg hl] at hb'
    linarith [hx.1]
  · obtain ⟨x, hx, h0⟩ := exists_hasDerivAt_eq_zero hl (hf _) he.symm fun x _ => hr x
    refine hball ⟨?_, hx.1.ne'⟩ h0
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hx.1]
    rw [abs_of_pos hl] at hb'
    linarith [hx.2]

theorem click_rate_expansion (A B : H →L[ℂ] H) (Ω : H) :
    ∃ r : ℝ → ℝ, (∀ ε, HasDerivAt (fun ε => ‖onField A (sent B ε Ω)‖ ^ 2) (r ε) ε) ∧ r 0 = 0 ∧
      HasDerivAt r (2 * (‖A (B Ω)‖ ^ 2 - (inner ℂ (A Ω) (A (B.adjoint (B Ω)))).re)) 0 := by
  set G := coupling B.adjoint with hG
  set P := onField A with hP
  set z₁ := (-Complex.I) • G (up Ω) with hz₁
  set z₂ := (-Complex.I) • G z₁ with hz₂
  have h0 : ∀ ε, HasDerivAt (fun r => P (pulse G r (up Ω))) (P (pulse G ε z₁)) ε := fun ε =>
    (P.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt ε (hasDerivAt_pulse G (up Ω) ε)
  have h1 : ∀ ε, HasDerivAt (fun r => P (pulse G r z₁)) (P (pulse G ε z₂)) ε := fun ε =>
    (P.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt ε (hasDerivAt_pulse G z₁ ε)
  have hsq : ∀ z : WithDevice H, ‖z‖ ^ 2 = (inner ℂ z z).re := fun z => by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  have hsymm : ∀ z w : WithDevice H, (inner ℂ z w).re = (inner ℂ w z).re := fun z w => by
    rw [← inner_conj_symm, Complex.conj_re]
  refine ⟨fun ε => 2 * (inner ℂ (P (pulse G ε (up Ω))) (P (pulse G ε z₁))).re, fun ε => ?_, ?_, ?_⟩
  · have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt ε ((h0 ε).inner ℂ (h0 ε))
    have h' : HasDerivAt (fun r => ‖P (pulse G r (up Ω))‖ ^ 2) _ ε :=
      h.congr_of_eventuallyEq (Eventually.of_forall fun r => hsq _)
    refine h'.congr_deriv ?_
    change (inner ℂ (P (pulse G ε (up Ω))) (P (pulse G ε z₁)) +
      inner ℂ (P (pulse G ε z₁)) (P (pulse G ε (up Ω)))).re = _
    rw [Complex.add_re, hsymm (P (pulse G ε z₁)), ← two_mul]
  · change 2 * (inner ℂ (P (pulse G 0 (up Ω))) (P (pulse G 0 z₁))).re = 0
    rw [pulse_zero, pulse_zero]
    have hi : inner ℂ (P (up Ω)) (P z₁) = 0 := by
      rw [WithLp.prod_inner_apply]
      change inner ℂ (A 0) (A ((-Complex.I) • B.adjoint.adjoint Ω)) +
        inner ℂ (A Ω) (A ((-Complex.I) • B.adjoint 0)) = 0
      rw [map_zero, map_zero, smul_zero, map_zero, inner_zero_left, inner_zero_right, add_zero]
    rw [hi, Complex.zero_re, mul_zero]
  · have h := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 ((h0 0).inner ℂ (h1 0))).const_mul 2
    refine h.congr_deriv ?_
    change 2 * (inner ℂ (P (pulse G 0 (up Ω))) (P (pulse G 0 z₂)) +
      inner ℂ (P (pulse G 0 z₁)) (P (pulse G 0 z₁))).re = _
    rw [pulse_zero, pulse_zero, pulse_zero, Complex.add_re, ← hsq]
    have e1 : P z₁ = WithLp.toLp 2 ((-Complex.I) • A (B Ω), 0) := by
      change WithLp.toLp 2
        (A ((-Complex.I) • B.adjoint.adjoint Ω), A ((-Complex.I) • B.adjoint 0)) = _
      rw [ContinuousLinearMap.adjoint_adjoint, map_zero, smul_zero, map_zero, map_smul]
    have e2 : P z₂ = WithLp.toLp 2 (0, -(A (B.adjoint (B Ω)))) := by
      change WithLp.toLp 2 (A ((-Complex.I) • B.adjoint.adjoint ((-Complex.I) • B.adjoint 0)),
        A ((-Complex.I) • B.adjoint ((-Complex.I) • B.adjoint.adjoint Ω))) = _
      rw [ContinuousLinearMap.adjoint_adjoint, map_zero, smul_zero, map_zero, smul_zero, map_zero,
        map_smul, map_smul, map_smul, smul_smul, neg_mul_neg, Complex.I_mul_I, neg_one_smul]
    have e3 : ‖P z₁‖ ^ 2 = ‖A (B Ω)‖ ^ 2 := by
      rw [e1, WithLp.prod_norm_sq_eq_of_L2]
      change ‖(-Complex.I) • A (B Ω)‖ ^ 2 + ‖(0 : H)‖ ^ 2 = _
      rw [norm_smul, norm_neg, Complex.norm_I, one_mul, norm_zero, zero_pow two_ne_zero, add_zero]
    have e4 : (inner ℂ (P (up Ω)) (P z₂)).re = -(inner ℂ (A Ω) (A (B.adjoint (B Ω)))).re := by
      rw [e2, WithLp.prod_inner_apply]
      change (inner ℂ (A 0) (0 : H) + inner ℂ (A Ω) (-(A (B.adjoint (B Ω))))).re = _
      rw [inner_zero_right, zero_add, inner_neg_right, Complex.neg_re]
    rw [e3, e4]
    ring

namespace ChargedTheory

variable {X Dev : Type*} [PseudoMetricSpace X] (T : ChargedTheory X Dev H)

theorem atTime_apply {A : H →L[ℂ] H} {b : Dev} (hA : ∀ x : T.domain, A x = T.absorb b x) (t : ℝ)
    (x : T.domain) : atTime T.energy t A x = T.absorbAt t b x := by
  change T.energy.expOp t (A (T.energy.expOp (-t) x)) = T.energy.expOp t _
  exact congrArg (T.energy.expOp t) (hA (T.evolve (-t) x))

theorem adjoint_apply {B : H →L[ℂ] H} {a : Dev} (hB : ∀ x : T.domain, B x = T.emit a x)
    (x : T.domain) : B.adjoint x = T.absorb a x := by
  refine T.eq_of_inner_domain fun w => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, hB]
  exact T.emit_adjoint a w x

theorem extend_exchange {A B C D : H →L[ℂ] H} {σ : ℤˣ}
    (h : ∀ x : T.domain, A (B x) = σ • C (D x)) : A ∘L B = σ • (C ∘L D) := by
  refine ContinuousLinearMap.ext fun x => ?_
  have hc : Continuous fun x => (σ • (C ∘L D)) x := (σ • (C ∘L D)).continuous
  exact congrFun ((A ∘L B).continuous.ext_on T.dense_domain hc fun x hx => h ⟨x, hx⟩) x

theorem exchange_bounded {a b : Dev} {t : ℝ} {σ : ℤˣ}
    (h1 : T.absorbAt t b ∘ₗ T.emit a = σ • (T.emit a ∘ₗ T.absorbAt t b))
    (h2 : T.absorbAt t b ∘ₗ T.absorb a = σ • (T.absorb a ∘ₗ T.absorbAt t b)) {A B : H →L[ℂ] H}
    (hB : ∀ x : T.domain, B x = T.emit a x) (hA : ∀ x : T.domain, A x = T.absorb b x) :
    atTime T.energy t A ∘L B = σ • (B ∘L atTime T.energy t A) ∧
      atTime T.energy t A ∘L B.adjoint = σ • (B.adjoint ∘L atTime T.energy t A) := by
  have hσ : ∀ y : T.domain, ((σ • y : T.domain) : H) = σ • (y : H) := fun y => by
    rcases Int.units_eq_one_or σ with h | h <;> simp [h]
  refine ⟨T.extend_exchange fun x => ?_, T.extend_exchange fun x => ?_⟩
  · rw [hB, T.atTime_apply hA, T.atTime_apply hA, hB, ← hσ]
    exact congrArg Subtype.val (LinearMap.congr_fun h1 x)
  · rw [T.adjoint_apply hB, T.atTime_apply hA, T.atTime_apply hA, T.adjoint_apply hB, ← hσ]
    exact congrArg Subtype.val (LinearMap.congr_fun h2 x)

theorem switched_devices_wait_for_light_of_speedLimit (hS : T.SpeedLimit) {a b : Dev} {t : ℝ}
    (hr : T.OutOfReach a b t) {A B : H →L[ℂ] H} (hB : ∀ x : T.domain, B x = T.emit a x)
    (hA : ∀ x : T.domain, A x = T.absorb b x) (ε ε' : ℝ) :
    excited (onField (atTime T.energy t A)) ε' (sent B ε T.vacuum) =
      excited (onField (atTime T.energy t A)) ε' (up T.vacuum) := by
  obtain ⟨σ, h1, h2⟩ := hS a b t hr
  have h := T.exchange_bounded h1 h2 hB hA
  exact switched_devices_no_signal h.1 h.2 ε ε' T.vacuum

theorem influence_is_change_of_rate {a b : Dev} (t : ℝ) {A B : H →L[ℂ] H}
    (hB : ∀ x : T.domain, B x = T.emit a x) (hA : ∀ x : T.domain, A x = T.absorb b x) :
    ∃ r : ℝ → ℝ, (∀ ε, HasDerivAt
      (fun ε => ‖onField (atTime T.energy t A) (sent B ε T.vacuum)‖ ^ 2) (r ε) ε) ∧ r 0 = 0 ∧
      HasDerivAt r (2 * T.influence t a b) 0 := by
  have h := click_rate_expansion (atTime T.energy t A) B T.vacuum
  have e1 : B T.vacuum = T.emit a T.empty := hB T.empty
  have e2 : atTime T.energy t A (T.emit a T.empty : H) = T.absorbAt t b (T.emit a T.empty) :=
    T.atTime_apply hA t _
  have e3 : atTime T.energy t A T.vacuum = T.absorbAt t b T.empty := T.atTime_apply hA t T.empty
  have e4 : B.adjoint (T.emit a T.empty : H) = T.absorb a (T.emit a T.empty) :=
    T.adjoint_apply hB _
  have e5 : atTime T.energy t A (T.absorb a (T.emit a T.empty) : H) =
      T.absorbAt t b (T.absorb a (T.emit a T.empty)) := T.atTime_apply hA t _
  rw [e1, e4, e2, e3, e5] at h
  exact h

theorem reading_changes_of_influence {a b : Dev} {t : ℝ} {A B : H →L[ℂ] H}
    (hB : ∀ x : T.domain, B x = T.emit a x) (hA : ∀ x : T.domain, A x = T.absorb b x)
    (h : T.influence t a b ≠ 0) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ᶠ ε' in 𝓝[≠] (0 : ℝ),
      excited (onField (atTime T.energy t A)) ε' (sent B ε T.vacuum) ≠
        excited (onField (atTime T.energy t A)) ε' (up T.vacuum) := by
  obtain ⟨r, hr, -, hd⟩ := T.influence_is_change_of_rate t hB hA
  filter_upwards [eventually_ne_start hr hd (mul_ne_zero two_ne_zero h)] with ε hε
  have h0 : sent B 0 T.vacuum = up T.vacuum := pulse_zero _ _
  rw [h0] at hε
  exact excited_ne hε

end ChargedTheory

section coherence

def parity (V : H →L[ℂ] H) : WithDevice H →L[ℂ] WithDevice H := both V (-V)

theorem adjoint_flip {V A : H →L[ℂ] H} (h1 : V.adjoint ∘L V = 1) (h2 : V ∘L V.adjoint = 1)
    (h : A ∘L V = -(V ∘L A)) : A.adjoint ∘L V = -(V ∘L A.adjoint) := by
  have h3 := congrArg ContinuousLinearMap.adjoint h
  rw [map_neg, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp] at h3
  have h4 : V ∘L (V.adjoint ∘L A.adjoint) ∘L V = -(V ∘L (A.adjoint ∘L V.adjoint) ∘L V) := by
    rw [h3]
    ext x
    simp
  have h5 : V ∘L (V.adjoint ∘L A.adjoint) ∘L V = A.adjoint ∘L V := by
    calc _ = (V ∘L V.adjoint) ∘L A.adjoint ∘L V := rfl
      _ = _ := by rw [h2]; rfl
  have h6 : V ∘L (A.adjoint ∘L V.adjoint) ∘L V = V ∘L A.adjoint := by
    calc _ = V ∘L A.adjoint ∘L (V.adjoint ∘L V) := rfl
      _ = _ := by rw [h1]; rfl
  rw [← h5, h4, h6]

theorem parity_pulse {V A : H →L[ℂ] H} (h1 : A ∘L V = -(V ∘L A))
    (h2 : A.adjoint ∘L V = -(V ∘L A.adjoint)) (ε : ℝ) (z : WithDevice H) :
    parity V (pulse (coupling A) ε z) = pulse (coupling A) ε (parity V z) := by
  refine both_pulse ?_ ?_ ε z
  · rw [h1]
    ext x
    simp
  · ext x
    have := congrArg (fun T : H →L[ℂ] H => T x) h2
    simpa [neg_eq_iff_eq_neg] using this

omit [CompleteSpace H] in
theorem inner_parity {V : H →L[ℂ] H} (hV : ∀ x y, inner ℂ (V x) (V y) = inner ℂ x y)
    (z w : WithDevice H) : inner ℂ (parity V z) (parity V w) = inner ℂ z w := by
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  change inner ℂ (V z.fst) (V w.fst) + inner ℂ (-V z.snd) (-V w.snd) = _
  rw [inner_neg_neg, hV, hV]
  rfl

omit [CompleteSpace H] in
theorem parity_down {V : H →L[ℂ] H} {x : H} (hx : V x = -x) : parity V (down x) = -down x := by
  refine (both_down V (-V) x).trans ?_
  rw [hx]
  change WithLp.toLp 2 (-x, (0 : H)) = -WithLp.toLp 2 (x, 0)
  rw [← WithLp.toLp_neg, Prod.neg_mk, neg_zero]

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
theorem up_neg (x : H) : up (-x) = -up x := by
  change WithLp.toLp 2 (0, -x) = -WithLp.toLp 2 (0, x)
  rw [← WithLp.toLp_neg, Prod.neg_mk, neg_zero]

omit [CompleteSpace H] in
theorem parity_up (V : H →L[ℂ] H) (x : H) : parity V (up x) = up (-V x) := by
  change WithLp.toLp 2 (V 0, -V x) = _
  rw [map_zero]
  rfl

omit [CompleteSpace H] in
theorem inner_eq_zero_of_parity {V : H →L[ℂ] H} (hV : ∀ x y, inner ℂ (V x) (V y) = inner ℂ x y)
    {x y : H} (hx : V x = -x) (hy : V y = y) : inner ℂ x y = 0 := by
  have h := hV x y
  rw [hx, hy, inner_neg_left] at h
  exact (mul_eq_zero.mp (by linear_combination -h : (2 : ℂ) * _ = 0)).resolve_left two_ne_zero

theorem no_coherence {V A : H →L[ℂ] H} (hV : ∀ x y, inner ℂ (V x) (V y) = inner ℂ x y)
    (h1 : A ∘L V = -(V ∘L A)) (h2 : A.adjoint ∘L V = -(V ∘L A.adjoint)) {x : H}
    (hx : V x = -x) (ε : ℝ) :
    inner ℂ (pulse (coupling A) ε (down x)).fst (pulse (coupling A) ε (down x)).snd = 0 := by
  have h := parity_pulse h1 h2 ε (down x)
  rw [parity_down hx, map_neg] at h
  exact inner_eq_zero_of_parity hV (congrArg WithLp.fst h)
    (neg_injective (congrArg WithLp.snd h))

omit [CompleteSpace H] in
theorem onField_parity {V A : H →L[ℂ] H} (h : A ∘L V = -(V ∘L A)) :
    onField A ∘L parity V = -(parity V ∘L onField A) := by
  have h1 : ∀ x, A (V x) = -V (A x) := fun x => congrArg (fun T : H →L[ℂ] H => T x) h
  refine ContinuousLinearMap.ext fun z => ?_
  change WithLp.toLp 2 (A (V z.fst), A (-V z.snd)) = WithLp.toLp 2 (-V (A z.fst), -(-V (A z.snd)))
  rw [map_neg, h1, h1]

def either (α β : ℂ) (x : H) : WithDevice H := WithLp.toLp 2 (α • x, β • x)

def deviceState (z : WithDevice H) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![inner ℂ z.fst z.fst, inner ℂ z.snd z.fst; inner ℂ z.fst z.snd, inner ℂ z.snd z.snd]

theorem deviceState_excited (A : H →L[ℂ] H) (ε : ℝ) (x : H) :
    deviceState (pulse (coupling A) ε (either 1 0 x)) 1 1 = excited A ε x := by
  have h : either 1 0 x = down x := by
    change WithLp.toLp 2 ((1 : ℂ) • x, (0 : ℂ) • x) = _
    rw [one_smul, zero_smul]
    rfl
  rw [h]
  refine (inner_self_eq_norm_sq_to_K _).trans ?_
  rw [excited]
  norm_cast

theorem pulse_either {A V V' : H →L[ℂ] H} (h1 : A ∘L V = V' ∘L A)
    (h2 : A.adjoint ∘L V' = V ∘L A.adjoint) (h3 : A ∘L V' = V ∘L A)
    (h4 : A.adjoint ∘L V = V' ∘L A.adjoint) (ε : ℝ) (α β : ℂ) (x : H) :
    pulse (coupling A) ε (either α β (V x)) =
      α • both V V' (pulse (coupling A) ε (down x)) +
        β • both V' V (pulse (coupling A) ε (up x)) := by
  have h : either α β (V x) = α • both V V' (down x) + β • both V' V (up x) := by
    change WithLp.toLp 2 (α • V x, β • V x) =
      WithLp.toLp 2 (α • V x + β • V' 0, α • V' 0 + β • V x)
    rw [map_zero, smul_zero, smul_zero, add_zero, zero_add]
  rw [h, map_add, map_smul, map_smul, both_pulse h1 h2, both_pulse h3 h4]

omit [CompleteSpace H] in
theorem deviceState_sectors {W V V' : H →L[ℂ] H} (iW : ∀ x y, inner ℂ (W x) (W y) = inner ℂ x y)
    (iV : ∀ x y, inner ℂ (V x) (V y) = inner ℂ x y)
    (iV' : ∀ x y, inner ℂ (V' x) (V' y) = inner ℂ x y) (cV : ∀ x, W (V x) = V (W x))
    (cV' : ∀ x, W (V' x) = V' (W x)) {p q : WithDevice H} (hp : parity W p = -p)
    (hq : parity W q = q) (α β : ℂ) :
    deviceState (α • both V V' p + β • both V' V q) =
      !![conj α * α * inner ℂ p.fst p.fst + conj β * β * inner ℂ q.fst q.fst,
        conj α * β * inner ℂ p.snd q.fst + conj β * α * inner ℂ q.snd p.fst;
        conj α * β * inner ℂ p.fst q.snd + conj β * α * inner ℂ q.fst p.snd,
        conj α * α * inner ℂ p.snd p.snd + conj β * β * inner ℂ q.snd q.snd] := by
  have p0 : W p.fst = -p.fst := congrArg WithLp.fst hp
  have p1 : W p.snd = p.snd := neg_injective (congrArg WithLp.snd hp)
  have q0 : W q.fst = q.fst := congrArg WithLp.fst hq
  have q1 : W q.snd = -q.snd := neg_eq_iff_eq_neg.mp (congrArg WithLp.snd hq)
  have o1 : inner ℂ (V p.fst) (V' q.fst) = 0 :=
    inner_eq_zero_of_parity iW (by rw [cV, p0, map_neg]) (by rw [cV', q0])
  have o2 : inner ℂ (V q.snd) (V' p.snd) = 0 :=
    inner_eq_zero_of_parity iW (by rw [cV, q1, map_neg]) (by rw [cV', p1])
  have o3 : inner ℂ (V p.fst) (V' p.snd) = 0 :=
    inner_eq_zero_of_parity iW (by rw [cV, p0, map_neg]) (by rw [cV', p1])
  have o4 : inner ℂ (V q.snd) (V' q.fst) = 0 :=
    inner_eq_zero_of_parity iW (by rw [cV, q1, map_neg]) (by rw [cV', q0])
  have o1' := inner_eq_zero_symm.mp o1
  have o2' := inner_eq_zero_symm.mp o2
  have o3' := inner_eq_zero_symm.mp o3
  have o4' := inner_eq_zero_symm.mp o4
  have e : ∀ {a b c d a' b' c' d' : ℂ}, a = a' → b = b' → c = c' → d = d' →
      !![a, b; c, d] = !![a', b'; c', d'] := by
    rintro _ _ _ _ _ _ _ _ rfl rfl rfl rfl
    rfl
  change !![inner ℂ (α • V p.fst + β • V' q.fst) (α • V p.fst + β • V' q.fst),
    inner ℂ (α • V' p.snd + β • V q.snd) (α • V p.fst + β • V' q.fst);
    inner ℂ (α • V p.fst + β • V' q.fst) (α • V' p.snd + β • V q.snd),
    inner ℂ (α • V' p.snd + β • V q.snd) (α • V' p.snd + β • V q.snd)] = _
  refine e ?_ ?_ ?_ ?_ <;>
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, iV, iV', o1, o2,
      o3, o4, o1', o2', o3', o4', mul_zero, add_zero, zero_add] <;> ring

theorem receiver_state_no_signal {A B V : H →L[ℂ] H} {σ : ℤˣ} (h1 : A ∘L B = σ • (B ∘L A))
    (h2 : A ∘L B.adjoint = σ • (B.adjoint ∘L A)) (iV : ∀ x y, inner ℂ (V x) (V y) = inner ℂ x y)
    (a1 : A ∘L V = -(V ∘L A)) (a2 : A.adjoint ∘L V = -(V ∘L A.adjoint))
    (b1 : B ∘L V = -(V ∘L B)) (b2 : B.adjoint ∘L V = -(V ∘L B.adjoint)) {Ω : H} (hΩ : V Ω = Ω)
    (ε ε' : ℝ) (α β : ℂ) :
    deviceState (pulse (coupling (onField A)) ε' (either α β (sent B ε Ω))) =
      deviceState (pulse (coupling (onField A)) ε' (either α β (up Ω))) := by
  have k1 := onField_pulse h1 h2 ε
  have k2 := adjoint_onField_pulse h1 h2 ε
  have w1 := onField_parity a1
  have w2 : (onField A).adjoint ∘L parity V = -(parity V ∘L (onField A).adjoint) := by
    rw [adjoint_onField]
    exact onField_parity a2
  have hs := isSelfAdjoint_coupling B.adjoint
  have c1 : ∀ r x, parity V (pulse (coupling B.adjoint) r x) =
      pulse (coupling B.adjoint) r (parity V x) :=
    parity_pulse b2 (by rwa [ContinuousLinearMap.adjoint_adjoint])
  have c2 : ∀ x, parity V (pulse (σ • coupling B.adjoint) ε x) =
      pulse (σ • coupling B.adjoint) ε (parity V x) := fun x => by
    rcases Int.units_eq_one_or σ with hσ | hσ
    · rw [hσ, one_smul]
      exact c1 ε x
    · rw [hσ, Units.neg_smul, one_smul, pulse_neg]
      exact c1 (-ε) x
  have hy : parity V (up Ω) = -up Ω := by rw [parity_up, hΩ, up_neg]
  have hp : parity (parity V) (pulse (coupling (onField A)) ε' (down (up Ω))) =
      -pulse (coupling (onField A)) ε' (down (up Ω)) := by
    rw [parity_pulse w1 w2, parity_down hy, map_neg]
  have hq : parity (parity V) (pulse (coupling (onField A)) ε' (up (up Ω))) =
      pulse (coupling (onField A)) ε' (up (up Ω)) := by
    rw [parity_pulse w1 w2, parity_up, hy, neg_neg]
  have e1 := deviceState_sectors (inner_parity iV) (inner_pulse hs ε)
    (inner_pulse (isSelfAdjoint_units_smul hs σ) ε) (c1 ε) c2 hp hq α β
  have e2 := deviceState_sectors (V := 1) (V' := 1) (inner_parity iV) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) hp hq α β
  have d1 := congrArg deviceState (pulse_either k1.1 k2.2 k1.2 k2.1 ε' α β (up Ω))
  have d2 := congrArg deviceState
    (pulse_either (A := onField A) (V := 1) (V' := 1) rfl rfl rfl rfl ε' α β (up Ω))
  exact (d1.trans e1).trans (d2.trans e2).symm

namespace ChargedTheory

variable {X Dev : Type*} [PseudoMetricSpace X] (T : ChargedTheory X Dev H)

theorem parity_of_charge {a b : Dev} (t : ℝ) {A B : H →L[ℂ] H}
    (hB : ∀ x : T.domain, B x = T.emit a x) (hA : ∀ x : T.domain, A x = T.absorb b x) :
    ∃ V : H →L[ℂ] H, (∀ x y, inner ℂ (V x) (V y) = inner ℂ x y) ∧ V T.vacuum = T.vacuum ∧
      B ∘L V = -(V ∘L B) ∧ B.adjoint ∘L V = -(V ∘L B.adjoint) ∧
      atTime T.energy t A ∘L V = -(V ∘L atTime T.energy t A) ∧
      (atTime T.energy t A).adjoint ∘L V = -(V ∘L (atTime T.energy t A).adjoint) := by
  set V := T.charge.expOp Real.pi with hV
  have hu : V.adjoint ∘L V = 1 := by
    rw [hV, BorelPVM.expOp_adjoint, BorelPVM.expOp_comp, neg_add_cancel, BorelPVM.expOp_zero]
  have hu' : V ∘L V.adjoint = 1 := by
    rw [hV, BorelPVM.expOp_adjoint, BorelPVM.expOp_comp, add_neg_cancel, BorelPVM.expOp_zero]
  have hi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by rw [mul_comm, Complex.exp_pi_mul_I]
  have flip : ∀ C : H →L[ℂ] H, (∀ x : T.domain, C (V x) = -V (C x)) → C ∘L V = -(V ∘L C) :=
    fun C h => by
      have h1 := T.extend_exchange (σ := -1) fun x => by
        rw [Units.neg_smul, one_smul]
        exact h x
      rwa [Units.neg_smul, one_smul] at h1
  have h1 : B ∘L V = -(V ∘L B) := flip B fun x => by
    have h := T.emit_charge a Real.pi x
    rw [hi, neg_one_smul, ← hB, ← hB] at h
    exact (neg_eq_iff_eq_neg.mpr h).symm
  have h2 : A ∘L V = -(V ∘L A) := flip A fun x => by
    have h := T.absorb_charge b Real.pi x
    rw [Complex.exp_neg, hi, inv_neg, inv_one, neg_one_smul, ← hA, ← hA] at h
    exact (neg_eq_iff_eq_neg.mpr h).symm
  have h3 : atTime T.energy t A ∘L V = -(V ∘L atTime T.energy t A) := by
    refine ContinuousLinearMap.ext fun x => ?_
    change T.energy.expOp t (A (T.energy.expOp (-t) (V x))) =
      -V (T.energy.expOp t (A (T.energy.expOp (-t) x)))
    have h4 : ∀ y, A (V y) = -V (A y) := fun y => congrArg (fun S : H →L[ℂ] H => S y) h2
    rw [T.energy_charge, h4, map_neg, T.energy_charge]
  exact ⟨V, T.charge.expOp_inner_preserving Real.pi, T.charge_vacuum Real.pi, h1,
    adjoint_flip hu hu' h1, h3, adjoint_flip hu hu' h3⟩

theorem receiver_has_no_coherence_of_excited_sender {a b : Dev} (t : ℝ) {A B : H →L[ℂ] H}
    (hB : ∀ x : T.domain, B x = T.emit a x) (hA : ∀ x : T.domain, A x = T.absorb b x)
    (ε ε' : ℝ) :
    inner ℂ (pulse (coupling (onField (atTime T.energy t A))) ε' (down (sent B ε T.vacuum))).fst
      (pulse (coupling (onField (atTime T.energy t A))) ε' (down (sent B ε T.vacuum))).snd = 0 := by
  obtain ⟨V, iV, hΩ, b1, b2, a1, a2⟩ := T.parity_of_charge t hB hA
  refine no_coherence (inner_parity iV) (onField_parity a1) ?_ ?_ ε'
  · rw [adjoint_onField]
    exact onField_parity a2
  · refine (parity_pulse b2 (by rwa [ContinuousLinearMap.adjoint_adjoint]) ε _).trans ?_
    rw [parity_up, hΩ, up_neg, map_neg]
    rfl

theorem receiver_unchanged_of_exchange {a b : Dev} {t : ℝ} {σ : ℤˣ}
    (h1 : T.absorbAt t b ∘ₗ T.emit a = σ • (T.emit a ∘ₗ T.absorbAt t b))
    (h2 : T.absorbAt t b ∘ₗ T.absorb a = σ • (T.absorb a ∘ₗ T.absorbAt t b)) {A B : H →L[ℂ] H}
    (hB : ∀ x : T.domain, B x = T.emit a x) (hA : ∀ x : T.domain, A x = T.absorb b x)
    (ε ε' : ℝ) (α β : ℂ) :
    deviceState (pulse (coupling (onField (atTime T.energy t A))) ε'
        (either α β (sent B ε T.vacuum))) =
      deviceState (pulse (coupling (onField (atTime T.energy t A))) ε'
        (either α β (up T.vacuum))) := by
  obtain ⟨V, iV, hΩ, b1, b2, a1, a2⟩ := T.parity_of_charge t hB hA
  have h := T.exchange_bounded h1 h2 hB hA
  exact receiver_state_no_signal h.1 h.2 iV a1 a2 b1 b2 hΩ ε ε' α β

theorem receiver_waits_for_light_of_speedLimit (hS : T.SpeedLimit) {a b : Dev} {t : ℝ}
    (hr : T.OutOfReach a b t) {A B : H →L[ℂ] H} (hB : ∀ x : T.domain, B x = T.emit a x)
    (hA : ∀ x : T.domain, A x = T.absorb b x) (ε ε' : ℝ) (α β : ℂ) :
    deviceState (pulse (coupling (onField (atTime T.energy t A))) ε'
        (either α β (sent B ε T.vacuum))) =
      deviceState (pulse (coupling (onField (atTime T.energy t A))) ε'
        (either α β (up T.vacuum))) := by
  obtain ⟨σ, h1, h2⟩ := hS a b t hr
  exact T.receiver_unchanged_of_exchange h1 h2 hB hA ε ε' α β

end ChargedTheory

end coherence

end wait

assert_pure_kernel switched_devices_no_signal
assert_pure_kernel excited_rate
assert_pure_kernel click_rate_expansion
assert_pure_kernel deviceState_excited
assert_pure_kernel receiver_state_no_signal
assert_pure_kernel ChargedTheory.switched_devices_wait_for_light_of_speedLimit
assert_pure_kernel ChargedTheory.influence_is_change_of_rate
assert_pure_kernel ChargedTheory.reading_changes_of_influence
assert_pure_kernel ChargedTheory.receiver_has_no_coherence_of_excited_sender
assert_pure_kernel ChargedTheory.receiver_unchanged_of_exchange
assert_pure_kernel ChargedTheory.receiver_waits_for_light_of_speedLimit

end PhysProof.Antiparticles
