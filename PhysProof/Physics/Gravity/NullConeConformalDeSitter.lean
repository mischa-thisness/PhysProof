import PhysProof.Linter
import PhysProof.Physics.Gravity.NullConeConformalCausal

/-! De Sitter Space in Conformal Time Tests the Chronology Theorem — On the half space of negative conformal time the Minkowski and de Sitter metrics satisfy every hypothesis, and the factor is the inverse square of conformal time. -/

namespace PhysProof

namespace NullCone

open Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem isFutureTimelike_minkowski_iff {c : ℝ} (hc : 0 < c) (v : ℝ × E) :
    IsFutureTimelike (c • minkowskiForm E) (1, 0) v ↔ ‖v.2‖ < v.1 := by
  have h1 : (c • minkowskiForm E) v v = c * (‖v.2‖ ^ 2 - v.1 ^ 2) := by
    rw [← real_inner_self_eq_norm_sq, sq v.1]
    rfl
  have h2 : (c • minkowskiForm E) (1, 0) v = -(c * v.1) := by
    change c * (inner ℝ (0 : E) v.2 - 1 * v.1) = _
    rw [inner_zero_left]
    ring
  rw [IsFutureTimelike, h1, h2]
  constructor
  · rintro ⟨h3, h4⟩
    have h5 := neg_of_mul_neg_right h3 hc.le
    have h6 := pos_of_mul_pos_right (neg_neg_iff_pos.1 h4) hc.le
    exact lt_of_pow_lt_pow_left₀ 2 h6.le (by linarith)
  · intro h
    have h3 := (norm_nonneg v.2).trans_lt h
    have h4 := pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
    exact ⟨mul_neg_of_pos_of_neg hc (by linarith), neg_neg_iff_pos.2 (mul_pos hc h3)⟩

theorem chronological_iff_of_conformally_flat {ω : ℝ × E → ℝ} {U : Set (ℝ × E)}
    (hU : Convex ℝ U) (hω : ∀ x ∈ U, 0 < ω x) {p q : ℝ × E} (hp : p ∈ U) (hq : q ∈ U) :
    Chronological (fun x => ω x • minkowskiForm E) (fun _ => (1, 0)) U p q ↔
      ‖q.2 - p.2‖ < q.1 - p.1 := by
  constructor
  · intro h
    rcases eq_or_ne (q.2 - p.2) 0 with h0 | h0
    · have h1 := h.lt_of_neg (l := -ContinuousLinearMap.fst ℝ ℝ E) fun y hy v hv =>
        neg_neg_iff_pos.2 ((norm_nonneg _).trans_lt
          ((isFutureTimelike_minkowski_iff (hω y hy) v).1 hv))
      have h2 : -q.1 < -p.1 := h1
      rw [h0, norm_zero]
      linarith
    · have hn := norm_pos_iff.2 h0
      have h1 := h.lt_of_neg (l := (euclideanForm E (q.2 - p.2)).comp
        (ContinuousLinearMap.snd ℝ ℝ E) -
        ‖q.2 - p.2‖ • ContinuousLinearMap.fst ℝ ℝ E) fun y hy v hv => by
          have h3 := (isFutureTimelike_minkowski_iff (hω y hy) v).1 hv
          change inner ℝ (q.2 - p.2) v.2 - ‖q.2 - p.2‖ * v.1 < 0
          have h4 := real_inner_le_norm (q.2 - p.2) v.2
          have h5 := mul_lt_mul_of_pos_left h3 hn
          linarith
      have h2 : inner ℝ (q.2 - p.2) q.2 - ‖q.2 - p.2‖ * q.1 <
        inner ℝ (q.2 - p.2) p.2 - ‖q.2 - p.2‖ * p.1 := h1
      have h3 : inner ℝ (q.2 - p.2) q.2 - inner ℝ (q.2 - p.2) p.2 = ‖q.2 - p.2‖ ^ 2 := by
        rw [← inner_sub_right, real_inner_self_eq_norm_sq]
      refine lt_of_mul_lt_mul_left ?_ hn.le
      linarith
  · intro h
    refine Relation.TransGen.single ⟨fun a => p + a • (q - p), fun _ => q - p, by simp, by simp,
      continuousOn_const, fun a ha => ?_⟩
    have hmem : p + a • (q - p) ∈ U := hU.add_smul_sub_mem hp hq ha
    have hd : HasDerivAt (fun a : ℝ => p + a • (q - p)) ((1 : ℝ) • (q - p)) a :=
      ((hasDerivAt_id a).smul_const (q - p)).const_add p
    rw [one_smul] at hd
    exact ⟨hd.hasDerivWithinAt, hmem, (isFutureTimelike_minkowski_iff (hω _ hmem) _).2 h⟩

theorem stronglyCausalAt_of_conformally_flat {ω : ℝ × E → ℝ} {U : Set (ℝ × E)}
    (hU : Convex ℝ U) (hUo : IsOpen U) (hω : ∀ x ∈ U, 0 < ω x) {x : ℝ × E} (hx : x ∈ U) :
    StronglyCausalAt (fun x => ω x • minkowskiForm E) (fun _ => (1, 0)) U x := by
  intro N hN
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (hUo.mem_nhds hx) hN)
  refine ⟨Metric.ball x r, Metric.ball_mem_nhds x hr, fun p hp q hq h => ?_⟩
  rw [chronological_iff_of_conformally_flat hU hω (hball hp).1 (hball hq).1,
    ← chronological_iff_of_conformally_flat (convex_ball x r) (fun y hy => hω y (hball hy).1)
      hp hq] at h
  refine Relation.TransGen.mono ?_ _ _ h
  intro a b hab
  obtain ⟨γ, γ', h0, h1, h2, h3⟩ := hab
  exact ⟨γ, γ', h0, h1, h2, fun s hs => ⟨(h3 s hs).1, hball (h3 s hs).2.1, (h3 s hs).2.2⟩⟩

def pastHalfSpace (E : Type*) : Set (ℝ × E) := {x | x.1 < 0}

theorem isOpen_pastHalfSpace : IsOpen (pastHalfSpace E) := isOpen_lt continuous_fst continuous_const

theorem convex_pastHalfSpace : Convex ℝ (pastHalfSpace E) :=
  convex_halfSpace_lt (ContinuousLinearMap.fst ℝ ℝ E).toLinearMap.isLinear 0

theorem deSitter_factor_pos {x : ℝ × E} (hx : x ∈ pastHalfSpace E) : 0 < (x.1 ^ 2)⁻¹ := by
  have h : x.1 ≠ 0 := ne_of_lt hx
  positivity

theorem contDiffOn_deSitterForm {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (deSitterForm E) (pastHalfSpace E) := by
  have h : ContDiffOn ℝ n (fun x : ℝ × E => (x.1 ^ 2)⁻¹) (pastHalfSpace E) :=
    (contDiff_fst.pow 2).contDiffOn.inv fun x hx => pow_ne_zero 2 (ne_of_lt hx)
  exact h.smul contDiffOn_const

theorem deSitter_chronological_iff {p q : ℝ × E} (hp : p ∈ pastHalfSpace E)
    (hq : q ∈ pastHalfSpace E) :
    Chronological (deSitterForm E) (fun _ => (1, 0)) (pastHalfSpace E) p q ↔
      ‖q.2 - p.2‖ < q.1 - p.1 :=
  chronological_iff_of_conformally_flat convex_pastHalfSpace (fun _ => deSitter_factor_pos) hp hq

theorem deSitter_chronology_automorphism_conformal [FiniteDimensional ℝ E]
    {f : OpenPartialHomeomorph (ℝ × E) (ℝ × E)} (hs : f.source = pastHalfSpace E)
    (ht : f.target = pastHalfSpace E) {n : WithTop ℕ∞} (hf : ContDiffOn ℝ (n + 1) f f.source)
    (hinv : ∀ x ∈ f.source, ∃ A : (ℝ × E) ≃L[ℝ] (ℝ × E),
      HasFDerivAt f (A : (ℝ × E) →L[ℝ] (ℝ × E)) x)
    (hchr : ∀ p ∈ f.source, ∀ q ∈ f.source,
      ‖q.2 - p.2‖ < q.1 - p.1 ↔ ‖(f q).2 - (f p).2‖ < (f q).1 - (f p).1) :
    ∃ Ω : ℝ × E → ℝ, ContDiffOn ℝ n Ω f.source ∧ (∀ x ∈ f.source, 0 < Ω x) ∧
      ∀ x ∈ f.source, ∀ v w, deSitterForm E (f x) (fderiv ℝ f x v) (fderiv ℝ f x w) =
        Ω x * deSitterForm E x v w := by
  have hT : ∀ x ∈ pastHalfSpace E, deSitterForm E x (1, 0) (1, 0) < 0 := fun x hx =>
    ((isFutureTimelike_minkowski_iff (deSitter_factor_pos hx) (1, 0)).2 (by simp)).1
  have hS : ∀ x ∈ pastHalfSpace E,
      StronglyCausalAt (deSitterForm E) (fun _ => (1, 0)) (pastHalfSpace E) x := fun x hx =>
    stronglyCausalAt_of_conformally_flat convex_pastHalfSpace isOpen_pastHalfSpace
      (fun _ => deSitter_factor_pos) hx
  refine conformal_of_chronology_iff (T₁ := fun _ => (1, 0)) (T₂ := fun _ => (1, 0)) f hf hinv
    (by rw [hs]; exact contDiffOn_deSitterForm) (by rw [ht]; exact contDiffOn_deSitterForm)
    continuousOn_const continuousOn_const (by rw [hs]; exact fun x hx => isLorentz_deSitterForm hx)
    (by rw [ht]; exact fun x hx => isLorentz_deSitterForm hx) (by rw [hs]; exact hT)
    (by rw [ht]; exact hT) (by rw [hs]; exact hS) (by rw [ht]; exact hS) fun p hp q hq => ?_
  have hp' := f.map_source hp
  have hq' := f.map_source hq
  rw [ht] at hp' hq' ⊢
  rw [deSitter_chronological_iff hp' hq', ← hchr p hp q hq]
  rw [hs] at hp hq ⊢
  exact deSitter_chronological_iff hp hq

theorem minkowski_deSitter_hypotheses [FiniteDimensional ℝ E] :
    ∃ e : OpenPartialHomeomorph (ℝ × E) (ℝ × E), e.source = pastHalfSpace E ∧
      e.target = pastHalfSpace E ∧ (∀ x, e x = x) ∧
      (∀ x ∈ e.source, StronglyCausalAt (fun _ => minkowskiForm E) (fun _ => (1, 0)) e.source x) ∧
      (∀ x ∈ e.target, StronglyCausalAt (deSitterForm E) (fun _ => (1, 0)) e.target x) ∧
      (∀ p ∈ e.source, ∀ q ∈ e.source,
        Chronological (fun _ => minkowskiForm E) (fun _ => (1, 0)) e.source p q ↔
          Chronological (deSitterForm E) (fun _ => (1, 0)) e.target (e p) (e q)) ∧
      ∀ x v w, deSitterForm E (e x) (fderiv ℝ e x v) (fderiv ℝ e x w) =
        (x.1 ^ 2)⁻¹ * minkowskiForm E v w := by
  have h1 : (fun _ : ℝ × E => minkowskiForm E) =
      fun x => (fun _ => (1 : ℝ)) x • minkowskiForm E := by
    funext x
    exact (one_smul ℝ _).symm
  refine ⟨OpenPartialHomeomorph.ofSet _ isOpen_pastHalfSpace, rfl, rfl, fun _ => rfl,
    fun x hx => ?_, fun x hx => ?_, fun p hp q hq => ?_, fun x v w => ?_⟩
  · rw [h1]
    exact stronglyCausalAt_of_conformally_flat convex_pastHalfSpace isOpen_pastHalfSpace
      (fun _ _ => one_pos) hx
  · exact stronglyCausalAt_of_conformally_flat convex_pastHalfSpace isOpen_pastHalfSpace
      (fun _ => deSitter_factor_pos) hx
  · rw [h1]
    exact (chronological_iff_of_conformally_flat convex_pastHalfSpace
      (fun _ _ => one_pos) hp hq).trans (deSitter_chronological_iff hp hq).symm
  · rw [OpenPartialHomeomorph.ofSet_apply, fderiv_id]
    rfl

end NullCone

end PhysProof

assert_no_sorry PhysProof.NullCone.deSitter_chronology_automorphism_conformal
assert_no_sorry PhysProof.NullCone.minkowski_deSitter_hypotheses
assert_pure_kernel PhysProof.NullCone.deSitter_chronology_automorphism_conformal
assert_pure_kernel PhysProof.NullCone.minkowski_deSitter_hypotheses
