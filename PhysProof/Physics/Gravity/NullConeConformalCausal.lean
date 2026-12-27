import PhysProof.Linter
import PhysProof.Physics.Gravity.NullConeConformalField
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Logic.Relation

/-! Differentiable Maps That Keep Chronology Are Conformal — Between strongly causal Lorentzian metric fields on open sets, a homeomorphism with invertible derivative that preserves the chronological order both ways is conformal. -/

namespace PhysProof

namespace NullCone

open Filter Topology Set

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

def IsFutureTimelike (g : V →L[ℝ] V →L[ℝ] ℝ) (T v : V) : Prop := g v v < 0 ∧ g T v < 0

def TimelikeSegment (g : V → V →L[ℝ] V →L[ℝ] ℝ) (T : V → V) (U : Set V) (p q : V) : Prop :=
  ∃ γ γ' : ℝ → V, γ 0 = p ∧ γ 1 = q ∧ ContinuousOn γ' (Icc 0 1) ∧ ∀ s ∈ Icc (0 : ℝ) 1,
    HasDerivWithinAt γ (γ' s) (Icc 0 1) s ∧ γ s ∈ U ∧ IsFutureTimelike (g (γ s)) (T (γ s)) (γ' s)

def Chronological (g : V → V →L[ℝ] V →L[ℝ] ℝ) (T : V → V) (U : Set V) : V → V → Prop :=
  Relation.TransGen (TimelikeSegment g T U)

def StronglyCausalAt (g : V → V →L[ℝ] V →L[ℝ] ℝ) (T : V → V) (U : Set V) (y : V) : Prop :=
  ∀ N ∈ 𝓝 y, ∃ N' ∈ 𝓝 y, ∀ p ∈ N', ∀ q ∈ N', Chronological g T U p q →
    Chronological g T (U ∩ N) p q

theorem IsFutureTimelike.smul {g : V →L[ℝ] V →L[ℝ] ℝ} {T v : V} (h : IsFutureTimelike g T v)
    {c : ℝ} (hc : 0 < c) : IsFutureTimelike g T (c • v) := by
  constructor
  · have h1 : g (c • v) v = c * g v v := by
      rw [map_smul]
      rfl
    rw [map_smul, smul_eq_mul, h1]
    exact mul_neg_of_pos_of_neg hc (mul_neg_of_pos_of_neg hc h.1)
  · rw [map_smul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg hc h.2

theorem eventually_timelikeSegment {g : V → V →L[ℝ] V →L[ℝ] ℝ} {T : V → V} {U : Set V} {x v : V}
    (hU : U ∈ 𝓝 x) (hg : ContinuousAt g x) (hT : ContinuousAt T x)
    (hv : IsFutureTimelike (g x) (T x) v) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), TimelikeSegment g T U x (x + s • v) := by
  have c1 : ContinuousAt (fun y => g y v v) x :=
    (hg.clm_apply continuousAt_const).clm_apply continuousAt_const
  have c2 : ContinuousAt (fun y => g y (T y) v) x := (hg.clm_apply hT).clm_apply continuousAt_const
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (((c1.eventually (gt_mem_nhds hv.1)).and (c2.eventually (gt_mem_nhds hv.2))).and hU)
  have c3 : Continuous fun s : ℝ => ‖s • v‖ := by fun_prop
  have h3 := c3.tendsto 0
  simp only [zero_smul, norm_zero] at h3
  filter_upwards [(h3.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hr),
    self_mem_nhdsWithin] with s hs hs0
  refine ⟨fun a => x + a • (s • v), fun _ => s • v, by simp, by simp, continuousOn_const,
    fun a ha => ?_⟩
  have hmem : x + a • (s • v) ∈ Metric.ball x r := by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ha.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha.2).trans_lt hs
  have hd : HasDerivAt (fun a : ℝ => x + a • (s • v)) ((1 : ℝ) • (s • v)) a :=
    ((hasDerivAt_id a).smul_const (s • v)).const_add x
  rw [one_smul] at hd
  exact ⟨hd.hasDerivWithinAt, (hball _ hmem).2, IsFutureTimelike.smul (hball _ hmem).1 hs0⟩

theorem eventually_neg_on_future [FiniteDimensional ℝ W] {g : W → W →L[ℝ] W →L[ℝ] ℝ} {T : W → W}
    {y u : W} (hg : ContinuousAt g y) (hT : ContinuousAt T y) (hL : IsLorentz (g y))
    (hTy : g y (T y) (T y) < 0) (hu : IsFutureTimelike (g y) (T y) u) :
    ∀ᶠ z in 𝓝 y, ∀ v, IsFutureTimelike (g z) (T z) v → g y u v < 0 := by
  have : ProperSpace W := FiniteDimensional.proper_real W
  have key : ∀ᶠ z in 𝓝 y, ∀ v ∈ Metric.sphere (0 : W) 1,
      0 < g z v v ∨ 0 < g z (T z) v ∨ g y u v < 0 := by
    refine (isCompact_sphere (0 : W) 1).eventually_forall_of_forall_eventually fun v hv => ?_
    have hv0 : v ≠ 0 := ne_zero_of_mem_unit_sphere ⟨v, hv⟩
    have cg : ContinuousAt (fun z : W × W => g z.1) (y, v) :=
      ContinuousAt.comp (g := g) (f := Prod.fst) hg continuousAt_fst
    have cT : ContinuousAt (fun z : W × W => T z.1) (y, v) :=
      ContinuousAt.comp (g := T) (f := Prod.fst) hT continuousAt_fst
    have c1 : ContinuousAt (fun z : W × W => g z.1 z.2 z.2) (y, v) :=
      (cg.clm_apply continuousAt_snd).clm_apply continuousAt_snd
    have c2 : ContinuousAt (fun z : W × W => g z.1 (T z.1) z.2) (y, v) :=
      (cg.clm_apply cT).clm_apply continuousAt_snd
    have c3 : ContinuousAt (fun z : W × W => g y u z.2) (y, v) :=
      ((g y u).continuous.comp continuous_snd).continuousAt
    by_cases h1 : 0 < g y v v
    · exact (c1.eventually (lt_mem_nhds h1)).mono fun _ h => Or.inl h
    by_cases h2 : 0 < g y (T y) v
    · exact (c2.eventually (lt_mem_nhds h2)).mono fun _ h => Or.inr (Or.inl h)
    have h3 : g y (T y) v < 0 := lt_of_le_of_ne (not_lt.1 h2) fun h =>
      h1 (hL.pos_of_orthogonal hTy h hv0)
    exact (c3.eventually (gt_mem_nhds
      (hL.neg_of_future hTy hu.1 hu.2 (not_lt.1 h1) h3))).mono fun _ h => Or.inr (Or.inr h)
  filter_upwards [key] with z hz v hv
  have hv0 : v ≠ 0 := by
    rintro rfl
    simpa using hv.1
  have hn : 0 < ‖v‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hv0)
  have h1 := hv.smul hn
  have h2 := hz (‖v‖⁻¹ • v) (by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hv0)])
  have h3 := (h2.resolve_left (not_lt.2 h1.1.le)).resolve_left (not_lt.2 h1.2.le)
  rw [map_smul, smul_eq_mul] at h3
  exact neg_of_mul_neg_right h3 hn.le

theorem Chronological.lt_of_neg {g : W → W →L[ℝ] W →L[ℝ] ℝ} {T : W → W} {N : Set W}
    {l : W →L[ℝ] ℝ} {p q : W} (h : Chronological g T N p q)
    (hl : ∀ y ∈ N, ∀ v, IsFutureTimelike (g y) (T y) v → l v < 0) : l q < l p := by
  have key : ∀ a b, TimelikeSegment g T N a b → l b < l a := by
    rintro a b ⟨γ, γ', rfl, rfl, -, hγ⟩
    have hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s => l (γ s)) (l (γ' s)) (Icc 0 1) s :=
      fun s hs => l.hasFDerivAt.comp_hasDerivWithinAt s (hγ s hs).1
    have hanti : StrictAntiOn (fun s => l (γ s)) (Icc 0 1) :=
      strictAntiOn_of_hasDerivWithinAt_neg (f' := fun s => l (γ' s)) (convex_Icc 0 1)
        (fun s hs => (hd s hs).continuousWithinAt)
        (fun s hs => (hd s (interior_subset hs)).mono interior_subset)
        fun s hs => hl _ (hγ s (interior_subset hs)).2.1 _ (hγ s (interior_subset hs)).2.2
    exact hanti (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) one_pos
  induction h with
  | single h => exact key _ _ h
  | tail _ h ih => exact (key _ _ h).trans ih

theorem nonpos_image_of_chronology [FiniteDimensional ℝ W] {U : Set V} {U' : Set W}
    {g₁ : V → V →L[ℝ] V →L[ℝ] ℝ} {T₁ : V → V} {g₂ : W → W →L[ℝ] W →L[ℝ] ℝ} {T₂ : W → W}
    {f : V → W} {A : V →L[ℝ] W} {x : V} (hU : U ∈ 𝓝 x) (hf : HasFDerivAt f A x)
    (hg₁ : ContinuousAt g₁ x) (hT₁ : ContinuousAt T₁ x)
    (hg₂ : ContinuousAt g₂ (f x)) (hT₂ : ContinuousAt T₂ (f x)) (hL₂ : IsLorentz (g₂ (f x)))
    (hTT₂ : g₂ (f x) (T₂ (f x)) (T₂ (f x)) < 0) (hsc : StronglyCausalAt g₂ T₂ U' (f x))
    (hchr : ∀ p ∈ U, ∀ q ∈ U, Chronological g₁ T₁ U p q → Chronological g₂ T₂ U' (f p) (f q))
    {w : V} {u : W} (hw : IsFutureTimelike (g₁ x) (T₁ x) w)
    (hu : IsFutureTimelike (g₂ (f x)) (T₂ (f x)) u) : g₂ (f x) u (A w) ≤ 0 := by
  obtain ⟨N', hN', hloc⟩ := hsc _ (eventually_neg_on_future hg₂ hT₂ hL₂ hTT₂ hu)
  have hline : HasDerivAt (fun s : ℝ => x + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
  have hf' : HasFDerivAt f A (x + (0 : ℝ) • w) := by simpa using hf
  have hfl : HasDerivAt (fun s : ℝ => f (x + s • w)) (A w) 0 := hf'.comp_hasDerivAt 0 hline
  have hc : Tendsto (fun s : ℝ => f (x + s • w)) (𝓝[>] 0) (𝓝 (f x)) := by
    have := hfl.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  have hlim := ((g₂ (f x) u).continuous.tendsto _).comp hfl.tendsto_slope_zero_right
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_timelikeSegment hU hg₁ hT₁ hw, hc.eventually hN',
    self_mem_nhdsWithin] with s hs hsN hs0
  have hq : x + s • w ∈ U := by
    obtain ⟨γ, γ', -, h1, -, h2⟩ := hs
    exact h1 ▸ (h2 1 (right_mem_Icc.2 zero_le_one)).2.1
  have h4 := hloc _ (mem_of_mem_nhds hN') _ hsN
    (hchr x (mem_of_mem_nhds hU) _ hq (Relation.TransGen.single hs))
  have h3 := h4.lt_of_neg (l := g₂ (f x) u) fun y hy => hy.2
  simp only [Function.comp_apply, zero_add, zero_smul, add_zero, map_smul, map_sub, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.2 hs0).le (sub_nonpos.2 h3.le)

theorem causal_image_of_chronology [FiniteDimensional ℝ W] {U : Set V} {U' : Set W}
    {g₁ : V → V →L[ℝ] V →L[ℝ] ℝ} {T₁ : V → V} {g₂ : W → W →L[ℝ] W →L[ℝ] ℝ} {T₂ : W → W}
    {f : V → W} {A : V →L[ℝ] W} {x : V} (hU : U ∈ 𝓝 x) (hf : HasFDerivAt f A x)
    (hg₁ : ContinuousAt g₁ x) (hT₁ : ContinuousAt T₁ x) (hL₁ : IsLorentz (g₁ x))
    (hTT₁ : g₁ x (T₁ x) (T₁ x) < 0)
    (hg₂ : ContinuousAt g₂ (f x)) (hT₂ : ContinuousAt T₂ (f x)) (hL₂ : IsLorentz (g₂ (f x)))
    (hTT₂ : g₂ (f x) (T₂ (f x)) (T₂ (f x)) < 0) (hsc : StronglyCausalAt g₂ T₂ U' (f x))
    (hchr : ∀ p ∈ U, ∀ q ∈ U, Chronological g₁ T₁ U p q → Chronological g₂ T₂ U' (f p) (f q))
    {v : V} (hv : g₁ x v v < 0) : g₂ (f x) (A v) (A v) ≤ 0 := by
  have main : ∀ w, IsFutureTimelike (g₁ x) (T₁ x) w → g₂ (f x) (A w) (A w) ≤ 0 := fun w hw =>
    hL₂.causal_of_forall_future hTT₂ fun u hu hTu =>
      nonpos_image_of_chronology hU hf hg₁ hT₁ hg₂ hT₂ hL₂ hTT₂ hsc hchr hw ⟨hu, hTu⟩
  have hv0 : v ≠ 0 := by
    rintro rfl
    simp at hv
  rcases lt_trichotomy (g₁ x (T₁ x) v) 0 with h | h | h
  · exact main v ⟨hv, h⟩
  · exact absurd (hL₁.pos_of_orthogonal hTT₁ h hv0) (not_lt.2 hv.le)
  · have := main (-v) ⟨by simpa using hv, by simpa using h⟩
    simpa using this

theorem conformal_of_chronology_iff [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {n : WithTop ℕ∞} (e : OpenPartialHomeomorph V W)
    {g₁ : V → V →L[ℝ] V →L[ℝ] ℝ} {T₁ : V → V} {g₂ : W → W →L[ℝ] W →L[ℝ] ℝ} {T₂ : W → W}
    (he : ContDiffOn ℝ (n + 1) e e.source)
    (hinv : ∀ x ∈ e.source, ∃ A : V ≃L[ℝ] W, HasFDerivAt e (A : V →L[ℝ] W) x)
    (hg₁ : ContDiffOn ℝ n g₁ e.source) (hg₂ : ContDiffOn ℝ n g₂ e.target)
    (hT₁ : ContinuousOn T₁ e.source) (hT₂ : ContinuousOn T₂ e.target)
    (hL₁ : ∀ x ∈ e.source, IsLorentz (g₁ x)) (hL₂ : ∀ y ∈ e.target, IsLorentz (g₂ y))
    (hTT₁ : ∀ x ∈ e.source, g₁ x (T₁ x) (T₁ x) < 0)
    (hTT₂ : ∀ y ∈ e.target, g₂ y (T₂ y) (T₂ y) < 0)
    (hsc₁ : ∀ x ∈ e.source, StronglyCausalAt g₁ T₁ e.source x)
    (hsc₂ : ∀ y ∈ e.target, StronglyCausalAt g₂ T₂ e.target y)
    (hchr : ∀ p ∈ e.source, ∀ q ∈ e.source,
      Chronological g₁ T₁ e.source p q ↔ Chronological g₂ T₂ e.target (e p) (e q)) :
    ∃ Ω : V → ℝ, ContDiffOn ℝ n Ω e.source ∧ (∀ x ∈ e.source, 0 < Ω x) ∧
      ∀ x ∈ e.source, ∀ v w,
        g₂ (e x) (fderiv ℝ e x v) (fderiv ℝ e x w) = Ω x * g₁ x v w := by
  have hsym : ∀ p ∈ e.target, ∀ q ∈ e.target, Chronological g₂ T₂ e.target p q →
      Chronological g₁ T₁ e.source (e.symm p) (e.symm q) := fun p hp q hq h => by
    rw [hchr _ (e.map_target hp) _ (e.map_target hq), e.right_inv hp, e.right_inv hq]
    exact h
  have hfwd : ∀ x ∈ e.source, ∀ v, g₁ x v v < 0 →
      g₂ (e x) (fderiv ℝ e x v) (fderiv ℝ e x v) ≤ 0 := fun x hx v hv => by
    have hx' := e.map_source hx
    have n1 := e.open_source.mem_nhds hx
    have n2 := e.open_target.mem_nhds hx'
    obtain ⟨A, hA⟩ := hinv x hx
    rw [hA.fderiv]
    exact causal_image_of_chronology n1 hA (hg₁.continuousOn.continuousAt n1) (hT₁.continuousAt n1)
      (hL₁ x hx) (hTT₁ x hx) (hg₂.continuousOn.continuousAt n2) (hT₂.continuousAt n2)
      (hL₂ _ hx') (hTT₂ _ hx') (hsc₂ _ hx') (fun p hp q hq => (hchr p hp q hq).1) hv
  have hbwd : ∀ x ∈ e.source, ∀ v, g₂ (e x) (fderiv ℝ e x v) (fderiv ℝ e x v) < 0 →
      g₁ x v v ≤ 0 := fun x hx v hv => by
    have hx' := e.map_source hx
    have n1 := e.open_source.mem_nhds hx
    have n2 := e.open_target.mem_nhds hx'
    have hxx := e.left_inv hx
    obtain ⟨A, hA⟩ := hinv x hx
    have hA' := e.hasFDerivAt_symm (f' := A) hx' (by rwa [hxx])
    rw [hA.fderiv] at hv
    have h := causal_image_of_chronology (g₂ := g₁) (T₂ := T₁) (U' := e.source) n2 hA'
      (hg₂.continuousOn.continuousAt n2) (hT₂.continuousAt n2) (hL₂ _ hx') (hTT₂ _ hx')
      (by rw [hxx]; exact hg₁.continuousOn.continuousAt n1)
      (by rw [hxx]; exact hT₁.continuousAt n1) (by rw [hxx]; exact hL₁ x hx)
      (by rw [hxx]; exact hTT₁ x hx) (by rw [hxx]; exact hsc₁ x hx) hsym hv
    rw [hxx] at h
    simpa using h
  obtain ⟨Ω, hΩ, hconf, -, -⟩ := exists_conformal_factor e.open_source e.mapsTo he hg₁ hg₂ hL₁
    (fun y hy => (hL₂ y hy).1) fun x hx => null_of_timelike_causal
      (h := ((g₂ (e x)).bilinearComp (fderiv ℝ e x) (fderiv ℝ e x)).toLinearMap₁₂) (hL₁ x hx)
      (hfwd x hx) (hbwd x hx)
  refine ⟨Ω, hΩ, fun x hx => ?_, hconf⟩
  obtain ⟨A, hA⟩ := hinv x hx
  have h1 := hfwd x hx _ (hTT₁ x hx)
  rw [hconf x hx] at h1
  refine lt_of_le_of_ne (nonneg_of_mul_nonpos_left h1 (hTT₁ x hx)) fun h0 => ?_
  have h2 := hconf x hx (A.symm (T₂ (e x))) (A.symm (T₂ (e x)))
  rw [← h0, zero_mul, hA.fderiv] at h2
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] at h2
  exact (hTT₂ _ (e.map_source hx)).ne h2

end NullCone

end PhysProof

assert_no_sorry PhysProof.NullCone.conformal_of_chronology_iff
assert_pure_kernel PhysProof.NullCone.conformal_of_chronology_iff
