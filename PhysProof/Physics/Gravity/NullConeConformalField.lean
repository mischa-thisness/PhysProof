import PhysProof.Linter
import PhysProof.Physics.Gravity.NullConeConformal
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! Maps That Keep Null Cones Rescale the Metric — A C¹ map between metric fields, Lorentzian at the source, that sends null vectors to null vectors pulls the metric back to a unique smooth multiple, which may be zero or negative. -/

namespace PhysProof

namespace NullCone

open Filter Topology Set

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

def IsLorentz (g : V →L[ℝ] V →L[ℝ] ℝ) : Prop := IsLorentzForm g.toLinearMap₁₂

theorem isLorentz_iff {g : V →L[ℝ] V →L[ℝ] ℝ} : IsLorentz g ↔ (∀ v w, g v w = g w v) ∧
    ∃ t, g t t < 0 ∧ ∀ v, g t v = 0 → v ≠ 0 → 0 < g v v := Iff.rfl

theorem exists_scale_of_null {g h : V →L[ℝ] V →L[ℝ] ℝ} (hg : IsLorentz g)
    (hh : ∀ v w, h v w = h w v) (hn : ∀ v, g v v = 0 → h v v = 0) :
    ∃ c : ℝ, ∀ v w, h v w = c * g v w := by
  obtain ⟨c, hc⟩ := exists_eq_smul_of_null (h := h.toLinearMap₁₂) hg hh hn
  exact ⟨c, fun v w => LinearMap.congr_fun (LinearMap.congr_fun hc v) w⟩

theorem IsLorentz.pullback {g : W →L[ℝ] W →L[ℝ] ℝ} (hg : IsLorentz g) (A : V ≃L[ℝ] W) :
    IsLorentz (g.bilinearComp (A : V →L[ℝ] W) (A : V →L[ℝ] W)) := by
  obtain ⟨hs, t, ht, hpos⟩ := isLorentz_iff.1 hg
  refine isLorentz_iff.2 ⟨fun v w => hs _ _, A.symm t, ?_, fun v hv h0 => ?_⟩
  · simpa using ht
  · simp only [ContinuousLinearMap.bilinearComp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply] at hv ⊢
    exact hpos _ hv (A.map_ne_zero_iff.2 h0)

theorem exists_conformal_factor {n : WithTop ℕ∞} {U : Set V} {U' : Set W} (hU : IsOpen U)
    {g₁ : V → V →L[ℝ] V →L[ℝ] ℝ} {g₂ : W → W →L[ℝ] W →L[ℝ] ℝ} {f : V → W}
    (hmaps : MapsTo f U U') (hf : ContDiffOn ℝ (n + 1) f U)
    (hg₁ : ContDiffOn ℝ n g₁ U) (hg₂ : ContDiffOn ℝ n g₂ U')
    (hL : ∀ x ∈ U, IsLorentz (g₁ x)) (hs : ∀ y ∈ U', ∀ v w, g₂ y v w = g₂ y w v)
    (hnull : ∀ x ∈ U, ∀ v, g₁ x v v = 0 → g₂ (f x) (fderiv ℝ f x v) (fderiv ℝ f x v) = 0) :
    ∃ Ω : V → ℝ, ContDiffOn ℝ n Ω U ∧
      (∀ x ∈ U, ∀ v w, g₂ (f x) (fderiv ℝ f x v) (fderiv ℝ f x w) = Ω x * g₁ x v w) ∧
      (∀ x ∈ U, ∀ t, g₁ x t t < 0 →
        (g₂ (f x) (fderiv ℝ f x t) (fderiv ℝ f x t) < 0 ↔ 0 < Ω x)) ∧
      ∀ Ω' : V → ℝ, (∀ x ∈ U, ∀ v w,
        g₂ (f x) (fderiv ℝ f x v) (fderiv ℝ f x w) = Ω' x * g₁ x v w) → EqOn Ω' Ω U := by
  classical
  have h1 : ∀ x : V, ∃ c : ℝ, x ∈ U → ∀ v w,
      g₂ (f x) (fderiv ℝ f x v) (fderiv ℝ f x w) = c * g₁ x v w := fun x => by
    by_cases hx : x ∈ U
    · obtain ⟨c, hc⟩ := exists_scale_of_null
        (h := (g₂ (f x)).bilinearComp (fderiv ℝ f x) (fderiv ℝ f x)) (hL x hx)
        (fun v w => hs _ (hmaps hx) _ _) (hnull x hx)
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose Ω hΩ using h1
  refine ⟨Ω, fun x hx => ?_, hΩ, fun x hx t ht => ?_, fun Ω' h' x hx => ?_⟩
  · obtain ⟨-, t, ht, -⟩ := isLorentz_iff.1 (hL x hx)
    have hUx := hU.mem_nhds hx
    have hdf : ContDiffOn ℝ n (fderiv ℝ f) U := hf.fderiv_of_isOpen hU le_rfl
    have c1 : ContDiffOn ℝ n (fun y => g₁ y t t) U :=
      (hg₁.clm_apply contDiffOn_const).clm_apply contDiffOn_const
    have c2 : ContDiffOn ℝ n (fun y => fderiv ℝ f y t) U := hdf.clm_apply contDiffOn_const
    have c3 : ContDiffOn ℝ n (fun y => g₂ (f y) (fderiv ℝ f y t) (fderiv ℝ f y t)) U :=
      ((hg₂.comp (hf.of_le le_self_add) hmaps).clm_apply c2).clm_apply c2
    have hev : ∀ᶠ y in 𝓝 x, g₁ y t t < 0 :=
      (c1.continuousOn.continuousAt hUx).eventually (gt_mem_nhds ht)
    refine (((c3.contDiffAt hUx).div (c1.contDiffAt hUx) ht.ne).congr_of_eventuallyEq
      ?_).contDiffWithinAt
    filter_upwards [hev, hUx] with y hy hyU
    change Ω y = g₂ (f y) (fderiv ℝ f y t) (fderiv ℝ f y t) / g₁ y t t
    rw [hΩ y hyU, mul_div_cancel_right₀ _ hy.ne]
  · rw [hΩ x hx]
    exact ⟨fun h => pos_of_mul_neg_left h ht.le, fun h => mul_neg_of_pos_of_neg h ht⟩
  · obtain ⟨-, t, ht, -⟩ := isLorentz_iff.1 (hL x hx)
    exact mul_right_cancel₀ ht.ne ((h' x hx t t).symm.trans (hΩ x hx t t))

theorem conformal_factor_pos_of_finrank [FiniteDimensional ℝ V] (hd : 3 ≤ Module.finrank ℝ V)
    {g : V →L[ℝ] V →L[ℝ] ℝ} {h : W →L[ℝ] W →L[ℝ] ℝ} (hg : IsLorentz g) (hh : IsLorentz h)
    (A : V ≃L[ℝ] W) {c : ℝ} (hc : ∀ v w, h (A v) (A w) = c * g v w) : 0 < c :=
  scale_pos_of_finrank hd hg (hh.pullback A)
    (LinearMap.ext fun v => LinearMap.ext fun w => hc v w)

noncomputable def euclideanForm (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ

noncomputable def minkowskiForm (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    (ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] ℝ :=
  (euclideanForm E).bilinearComp (ContinuousLinearMap.snd ℝ ℝ E)
    (ContinuousLinearMap.snd ℝ ℝ E) -
    (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (ContinuousLinearMap.fst ℝ ℝ E)
      (ContinuousLinearMap.fst ℝ ℝ E)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem minkowskiForm_apply (v w : ℝ × E) :
    minkowskiForm E v w = inner ℝ v.2 w.2 - v.1 * w.1 := rfl

theorem isLorentz_minkowskiForm : IsLorentz (minkowskiForm E) := by
  refine isLorentz_iff.2 ⟨fun v w => ?_, (1, 0), ?_, fun v hv h0 => ?_⟩
  · rw [minkowskiForm_apply, minkowskiForm_apply, real_inner_comm, mul_comm]
  · simp [minkowskiForm_apply]
  · rw [minkowskiForm_apply, inner_zero_left, one_mul, zero_sub, neg_eq_zero] at hv
    have h2 : v.2 ≠ 0 := fun h => h0 (Prod.ext hv h)
    rw [minkowskiForm_apply, hv, zero_mul, sub_zero, real_inner_self_eq_norm_sq]
    positivity

theorem IsLorentz.smul {g : V →L[ℝ] V →L[ℝ] ℝ} (hg : IsLorentz g) {c : ℝ} (hc : 0 < c) :
    IsLorentz (c • g) := by
  obtain ⟨hs, t, ht, hpos⟩ := isLorentz_iff.1 hg
  refine isLorentz_iff.2 ⟨fun v w => congrArg (c * ·) (hs v w), t,
    mul_neg_of_pos_of_neg hc ht, fun v hv h0 => mul_pos hc (hpos v ?_ h0)⟩
  exact (mul_eq_zero.1 hv).resolve_left hc.ne'

noncomputable def deSitterForm (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : ℝ × E) : (ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] ℝ := (x.1 ^ 2)⁻¹ • minkowskiForm E

theorem isLorentz_deSitterForm {x : ℝ × E} (hx : x.1 < 0) : IsLorentz (deSitterForm E x) :=
  isLorentz_minkowskiForm.smul (inv_pos.2 (by have := hx.ne; positivity))

end NullCone

end PhysProof

assert_no_sorry PhysProof.NullCone.exists_conformal_factor
assert_no_sorry PhysProof.NullCone.conformal_factor_pos_of_finrank
assert_no_sorry PhysProof.NullCone.isLorentz_deSitterForm
assert_pure_kernel PhysProof.NullCone.exists_conformal_factor
assert_pure_kernel PhysProof.NullCone.conformal_factor_pos_of_finrank
assert_pure_kernel PhysProof.NullCone.isLorentz_deSitterForm
