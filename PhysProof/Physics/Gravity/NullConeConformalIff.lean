import PhysProof.Linter
import PhysProof.Physics.Gravity.NullConeConformalCausal

/-! Chronology Is Kept Exactly by Conformal Maps — For a continuously differentiable diffeomorphism between strongly causal Lorentzian metric fields, preserving the chronological order is equivalent to being conformal and respecting time orientation. -/

namespace PhysProof

namespace NullCone

open Filter Topology Set

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

theorem isFutureTimelike_image {g₁ : V →L[ℝ] V →L[ℝ] ℝ} {g₂ : W →L[ℝ] W →L[ℝ] ℝ} {A : V →L[ℝ] W}
    {T₁ v : V} {T₂ : W} {c : ℝ} (hL₂ : IsLorentz g₂) (hc : 0 < c)
    (hA : ∀ v w, g₂ (A v) (A w) = c * g₁ v w) (hT₁ : g₁ T₁ T₁ < 0) (hT₂ : g₂ T₂ T₂ < 0)
    (hor : g₂ T₂ (A T₁) < 0) (hv : IsFutureTimelike g₁ T₁ v) : IsFutureTimelike g₂ T₂ (A v) := by
  have h1 : g₂ (A v) (A v) < 0 := by
    rw [hA]
    exact mul_neg_of_pos_of_neg hc hv.1
  have h2 : g₂ (A T₁) (A T₁) < 0 := by
    rw [hA]
    exact mul_neg_of_pos_of_neg hc hT₁
  have h3 : g₂ (A T₁) (A v) < 0 := by
    rw [hA]
    exact mul_neg_of_pos_of_neg hc hv.2
  have h4 : g₂ (A T₁) T₂ < 0 := (hL₂.1 (A T₁) T₂).trans_lt hor
  exact ⟨h1, hL₂.neg_of_future h2 hT₂ h4 h1.le h3⟩

theorem Chronological.map {U : Set V} {U' : Set W} (hU : IsOpen U)
    {g₁ : V → V →L[ℝ] V →L[ℝ] ℝ} {T₁ : V → V} {g₂ : W → W →L[ℝ] W →L[ℝ] ℝ} {T₂ : W → W}
    {f : V → W} (hmaps : MapsTo f U U') (hf : ContDiffOn ℝ 1 f U)
    (hfut : ∀ x ∈ U, ∀ v, IsFutureTimelike (g₁ x) (T₁ x) v →
      IsFutureTimelike (g₂ (f x)) (T₂ (f x)) (fderiv ℝ f x v)) {p q : V}
    (h : Chronological g₁ T₁ U p q) : Chronological g₂ T₂ U' (f p) (f q) := by
  refine Relation.TransGen.lift f ?_ _ _ h
  intro a b hab
  change TimelikeSegment g₂ T₂ U' (f a) (f b)
  obtain ⟨γ, γ', rfl, rfl, hγ', hγ⟩ := hab
  have hcont : ContinuousOn γ (Icc 0 1) := fun s hs => (hγ s hs).1.continuousWithinAt
  have hdf : ContinuousOn (fderiv ℝ f) U := hf.continuousOn_fderiv_of_isOpen hU le_rfl
  refine ⟨f ∘ γ, fun s => fderiv ℝ f (γ s) (γ' s), rfl, rfl,
    (hdf.comp hcont fun s hs => (hγ s hs).2.1).clm_apply hγ', fun s hs => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hγ s hs
  have h4 : HasFDerivAt f (fderiv ℝ f (γ s)) (γ s) :=
    ((hf.contDiffAt (hU.mem_nhds h2)).differentiableAt one_ne_zero).hasFDerivAt
  exact ⟨h4.comp_hasDerivWithinAt s h1, hmaps h2, hfut _ h2 _ h3⟩

theorem chronology_iff_conformal [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {n : WithTop ℕ∞} (e : OpenPartialHomeomorph V W)
    {g₁ : V → V →L[ℝ] V →L[ℝ] ℝ} {T₁ : V → V} {g₂ : W → W →L[ℝ] W →L[ℝ] ℝ} {T₂ : W → W}
    (he : ContDiffOn ℝ (n + 1) e e.source) (he' : ContDiffOn ℝ 1 e.symm e.target)
    (hg₁ : ContDiffOn ℝ n g₁ e.source) (hg₂ : ContDiffOn ℝ n g₂ e.target)
    (hT₁ : ContinuousOn T₁ e.source) (hT₂ : ContinuousOn T₂ e.target)
    (hL₁ : ∀ x ∈ e.source, IsLorentz (g₁ x)) (hL₂ : ∀ y ∈ e.target, IsLorentz (g₂ y))
    (hTT₁ : ∀ x ∈ e.source, g₁ x (T₁ x) (T₁ x) < 0)
    (hTT₂ : ∀ y ∈ e.target, g₂ y (T₂ y) (T₂ y) < 0)
    (hsc₁ : ∀ x ∈ e.source, StronglyCausalAt g₁ T₁ e.source x)
    (hsc₂ : ∀ y ∈ e.target, StronglyCausalAt g₂ T₂ e.target y) :
    (∀ p ∈ e.source, ∀ q ∈ e.source,
      Chronological g₁ T₁ e.source p q ↔ Chronological g₂ T₂ e.target (e p) (e q)) ↔
    (∃ Ω : V → ℝ, ContDiffOn ℝ n Ω e.source ∧ (∀ x ∈ e.source, 0 < Ω x) ∧
      ∀ x ∈ e.source, ∀ v w,
        g₂ (e x) (fderiv ℝ e x v) (fderiv ℝ e x w) = Ω x * g₁ x v w) ∧
      ∀ x ∈ e.source, g₂ (e x) (T₂ (e x)) (fderiv ℝ e x (T₁ x)) < 0 := by
  have he1 : ContDiffOn ℝ 1 e e.source := he.of_le le_add_self
  have hd : ∀ x ∈ e.source, HasFDerivAt e (fderiv ℝ e x) x := fun x hx =>
    ((he1.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  have hd' : ∀ y ∈ e.target, HasFDerivAt e.symm (fderiv ℝ e.symm y) y := fun y hy =>
    ((he'.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt one_ne_zero).hasFDerivAt
  have hleft : ∀ x ∈ e.source, ∀ v, fderiv ℝ e.symm (e x) (fderiv ℝ e x v) = v := by
    intro x hx v
    have h1 := (hd' _ (e.map_source hx)).comp x (hd x hx)
    have h2 : HasFDerivAt (e.symm ∘ e) (ContinuousLinearMap.id ℝ V) x :=
      (hasFDerivAt_id x).congr_of_eventuallyEq (e.eventually_left_inverse hx)
    exact DFunLike.congr_fun (h1.unique h2) v
  have hright : ∀ x ∈ e.source, ∀ w, fderiv ℝ e x (fderiv ℝ e.symm (e x) w) = w := by
    intro x hx w
    have hy := e.map_source hx
    have h0 := hd (e.symm (e x)) (e.map_target hy)
    have h1 := h0.comp (e x) (hd' _ hy)
    have h2 : HasFDerivAt (e ∘ e.symm) (ContinuousLinearMap.id ℝ W) (e x) :=
      (hasFDerivAt_id (e x)).congr_of_eventuallyEq (e.eventually_right_inverse hy)
    have h3 := DFunLike.congr_fun (h1.unique h2) w
    rw [e.left_inv hx] at h3
    exact h3
  have hinv : ∀ x ∈ e.source, ∃ A : V ≃L[ℝ] W, HasFDerivAt e (A : V →L[ℝ] W) x := fun x hx =>
    ⟨ContinuousLinearEquiv.equivOfInverse (fderiv ℝ e x) (fderiv ℝ e.symm (e x))
      (hleft x hx) (hright x hx), hd x hx⟩
  constructor
  · intro hchr
    obtain ⟨Ω, hΩ, hpos, hconf⟩ := conformal_of_chronology_iff e he hinv hg₁ hg₂ hT₁ hT₂ hL₁ hL₂
      hTT₁ hTT₂ hsc₁ hsc₂ hchr
    refine ⟨⟨Ω, hΩ, hpos, hconf⟩, fun x hx => ?_⟩
    have hy := e.map_source hx
    have n1 := e.open_source.mem_nhds hx
    have n2 := e.open_target.mem_nhds hy
    have h1 := nonpos_image_of_chronology n1 (hd x hx) (hg₁.continuousOn.continuousAt n1)
      (hT₁.continuousAt n1) (hg₂.continuousOn.continuousAt n2) (hT₂.continuousAt n2) (hL₂ _ hy)
      (hTT₂ _ hy) (hsc₂ _ hy) (fun p hp q hq => (hchr p hp q hq).1) ⟨hTT₁ x hx, hTT₁ x hx⟩
      ⟨hTT₂ _ hy, hTT₂ _ hy⟩
    have h2 : g₂ (e x) (fderiv ℝ e x (T₁ x)) (fderiv ℝ e x (T₁ x)) < 0 := by
      rw [hconf x hx]
      exact mul_neg_of_pos_of_neg (hpos x hx) (hTT₁ x hx)
    refine lt_of_le_of_ne h1 fun h3 => ?_
    refine absurd ((hL₂ _ hy).pos_of_orthogonal (hTT₂ _ hy) h3 fun h4 => ?_) (not_lt.2 h2.le)
    rw [h4] at h2
    simp at h2
  · rintro ⟨⟨Ω, -, hpos, hconf⟩, hor⟩ p hp q hq
    have hfwd : ∀ x ∈ e.source, ∀ v, IsFutureTimelike (g₁ x) (T₁ x) v →
        IsFutureTimelike (g₂ (e x)) (T₂ (e x)) (fderiv ℝ e x v) := fun x hx v hv =>
      isFutureTimelike_image (hL₂ _ (e.map_source hx)) (hpos x hx) (hconf x hx) (hTT₁ x hx)
        (hTT₂ _ (e.map_source hx)) (hor x hx) hv
    have hbwd : ∀ y ∈ e.target, ∀ w, IsFutureTimelike (g₂ y) (T₂ y) w →
        IsFutureTimelike (g₁ (e.symm y)) (T₁ (e.symm y)) (fderiv ℝ e.symm y w) := by
      intro y hy w hw
      have hx := e.map_target hy
      have hyy := e.right_inv hy
      have hr : ∀ w, fderiv ℝ e (e.symm y) (fderiv ℝ e.symm y w) = w := fun w => by
        have := hright _ hx w
        rwa [hyy] at this
      have hc := hconf _ hx
      have ho := hor _ hx
      rw [hyy] at hc ho
      have hc' : ∀ v w, g₁ (e.symm y) (fderiv ℝ e.symm y v) (fderiv ℝ e.symm y w) =
          (Ω (e.symm y))⁻¹ * g₂ y v w := fun v w => by
        have h1 := hc (fderiv ℝ e.symm y v) (fderiv ℝ e.symm y w)
        rw [hr, hr] at h1
        rw [h1, inv_mul_cancel_left₀ (hpos _ hx).ne']
      refine isFutureTimelike_image (hL₁ _ hx) (inv_pos.2 (hpos _ hx)) hc' (hTT₂ y hy)
        (hTT₁ _ hx) ?_ hw
      have h2 := hc (T₁ (e.symm y)) (fderiv ℝ e.symm y (T₂ y))
      rw [hr] at h2
      have h3 : g₂ y (fderiv ℝ e (e.symm y) (T₁ (e.symm y))) (T₂ y) < 0 :=
        ((hL₂ y hy).1 _ _).trans_lt ho
      rw [h2] at h3
      exact neg_of_mul_neg_right h3 (hpos _ hx).le
    refine ⟨fun h => h.map e.open_source e.mapsTo he1 hfwd, fun h => ?_⟩
    have h1 := h.map e.open_target (fun y hy => e.map_target hy) he' hbwd
    rwa [e.left_inv hp, e.left_inv hq] at h1

end NullCone

end PhysProof

assert_no_sorry PhysProof.NullCone.chronology_iff_conformal
assert_pure_kernel PhysProof.NullCone.chronology_iff_conformal
