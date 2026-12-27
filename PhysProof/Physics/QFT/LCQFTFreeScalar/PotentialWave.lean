import PhysProof.Physics.QFT.LCQFTFreeScalar.ConformalRegion
import PhysProof.Physics.QFT.LCQFTFreeScalar.PotentialVolterra
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Retarded and advanced solutions of `(∂ₜ² - ∂ₓ² + V) φ = f` on the flat 1+1D plane, for every smooth potential `V` and every smooth compactly supported source `f`. -/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace PhysProof.LCQFT.FreeScalar.Minkowski2

theorem dFirst_volterra {h : ℝ × ℝ → ℝ} (hh : Continuous h) (a : ℝ) :
    dFirst (volterra a h) = fun q => ∫ y in a..q.2, h (q.1, y) := by
  funext q
  rw [dFirst, (hasFDerivAt_volterra hh a q).fderiv]
  simp

theorem dSecond_dFirst_volterra {h : ℝ × ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (a : ℝ) (q : ℝ × ℝ) :
    dSecond (dFirst (volterra a h)) q = h q := by
  rw [dFirst_volterra hh.continuous]
  have hsm : ContDiff ℝ ∞ (fun q : ℝ × ℝ => ∫ y in a..q.2, h (q.1, y)) :=
    contDiff_volterra_inner hh a
  have hd := dSecond_eq_deriv (u := q.1) (v := q.2)
    (hsm.differentiable (by simp) (q.1, q.2))
  refine hd.trans ?_
  have hc : Continuous fun y : ℝ => h (q.1, y) :=
    hh.continuous.comp (continuous_const.prodMk continuous_id)
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a q.2)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).deriv

theorem potentialSolvableRet : PotentialSolvableRet := by
  intro V f hV hf hs
  obtain ⟨M, -, hbox⟩ := exists_null_box_bound_of_compact hs
  let g : ℝ × ℝ → ℝ := f ∘ fromNull
  let W : ℝ × ℝ → ℝ := V ∘ fromNull
  have hg : ContDiff ℝ ∞ g := hf.comp fromNull.contDiff
  have hW : ContDiff ℝ ∞ W := hV.comp fromNull.contDiff
  have hga : ∀ q : ℝ × ℝ, q.1 ≤ -M ∨ q.2 ≤ -M → g q = 0 := by
    intro q hq
    by_contra hne
    have hmem : fromNull q ∈ tsupport f := subset_tsupport f hne
    have hq' := hbox ⟨fromNull q, hmem, rfl⟩
    rw [toNull_fromNull] at hq'
    rcases hq with h1 | h2
    · exact absurd hq'.1.1 (not_lt.2 h1)
    · exact absurd hq'.2.1 (not_lt.2 h2)
  let h : ℝ × ℝ → ℝ := picardSum (-M) g W
  have hh : ContDiff ℝ ∞ h := contDiff_picardSum hg hW (-M)
  let φ : ℝ × ℝ → ℝ := volterra (-M) h ∘ toNull
  have hφ : ContDiff ℝ ∞ φ := (contDiff_volterra hh (-M)).comp toNull.contDiff
  have hφnull : φ ∘ fromNull = volterra (-M) h := by
    funext q
    change volterra (-M) h (toNull (fromNull q)) = _
    rw [toNull_fromNull]
  refine ⟨φ, hφ, fun p => ?_, ?_⟩
  · rw [box2_apply_eq_four_dSecond_dFirst hφ, hφnull, dSecond_dFirst_volterra hh]
    have heq : h (toNull p) =
        (f (fromNull (toNull p)) - V (fromNull (toNull p)) * φ p) / 4 :=
      picardSum_eq hg.continuous hW.continuous (-M) (toNull p)
    rw [heq, fromNull_toNull]
    ring
  · refine closure_minimal (fun p hp => ?_) (isClosed_planeCausalFuture hs)
    by_contra hnot
    refine hp ?_
    refine volterra_picardSum_eq_zero_of_past hga fun q hq₁ hq₂ => ?_
    by_contra hne
    refine hnot ⟨fromNull q, subset_tsupport f hne, ?_⟩
    rw [planePrecedes_iff_null, toNull_fromNull]
    exact ⟨hq₁, hq₂⟩

theorem box2_comp_neg (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    box2 (fun q => φ (-q)) p = box2 φ (-p) := by
  have hT : ∀ ψ : ℝ × ℝ → ℝ, ∀ v q : ℝ × ℝ,
      fderiv ℝ (fun r => ψ (-r)) q v = -fderiv ℝ ψ (-q) v := by
    intro ψ v q
    have h := fderiv_comp_smul (𝕜 := ℝ) (f := ψ) (x := q) (-1 : ℝ)
    simp only [neg_one_smul] at h
    rw [h]
    rfl
  have hTT : ∀ v : ℝ × ℝ, fderiv ℝ (fun r => fderiv ℝ (fun s => φ (-s)) r v) p v =
      fderiv ℝ (fun r => fderiv ℝ φ r v) (-p) v := by
    intro v
    have hrew : (fun r => fderiv ℝ (fun s => φ (-s)) r v) =
        fun r => (fun s => -fderiv ℝ φ s v) (-r) := funext fun r => hT φ v r
    have hn : fderiv ℝ (fun s => -fderiv ℝ φ s v) (-p) = -fderiv ℝ (fun s => fderiv ℝ φ s v) (-p) :=
      fderiv_neg
    rw [hrew, hT (fun s => -fderiv ℝ φ s v) v p, hn, ContinuousLinearMap.neg_apply, neg_neg]
  change fderiv ℝ (fun r => fderiv ℝ (fun s => φ (-s)) r (1, 0)) p (1, 0) -
      fderiv ℝ (fun r => fderiv ℝ (fun s => φ (-s)) r (0, 1)) p (0, 1) = _
  rw [hTT, hTT]
  rfl

theorem tsupport_comp_neg (φ : ℝ × ℝ → ℝ) {p : ℝ × ℝ} (hp : p ∈ tsupport fun q => φ (-q)) :
    -p ∈ tsupport φ := by
  have hsub : tsupport (fun q => φ (-q)) ⊆ (fun q : ℝ × ℝ => -q) ⁻¹' tsupport φ :=
    closure_minimal (fun q hq => subset_tsupport φ hq)
      ((isClosed_tsupport φ).preimage continuous_neg)
  exact hsub hp

theorem potentialSolvableAdv : PotentialSolvableAdv := by
  intro V f hV hf hs
  have hneg : ContDiff ℝ ∞ (fun q : ℝ × ℝ => -q) := contDiff_neg
  have hs' : HasCompactSupport (fun q => f (-q)) :=
    hs.comp_homeomorph (Homeomorph.neg (ℝ × ℝ))
  obtain ⟨φ, hφ, hbox, hsupp⟩ :=
    potentialSolvableRet (fun q => V (-q)) (fun q => f (-q)) (hV.comp hneg) (hf.comp hneg) hs'
  refine ⟨fun q => φ (-q), hφ.comp hneg, fun p => ?_, fun p hp => ?_⟩
  · have h := hbox (-p)
    simp only [neg_neg] at h
    rw [box2_comp_neg, h]
  · obtain ⟨x, hx, hxp⟩ := hsupp (tsupport_comp_neg φ hp)
    refine ⟨-x, tsupport_comp_neg f hx, ?_⟩
    rw [planePrecedes_iff_null] at hxp ⊢
    rw [map_neg, Prod.fst_neg, Prod.snd_neg] at hxp ⊢
    exact ⟨le_neg.1 hxp.1, le_neg.1 hxp.2⟩

end PhysProof.LCQFT.FreeScalar.Minkowski2

assert_no_sorry PhysProof.LCQFT.FreeScalar.Minkowski2.potentialSolvableRet
assert_no_sorry PhysProof.LCQFT.FreeScalar.Minkowski2.potentialSolvableAdv
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.potentialSolvableRet
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.potentialSolvableAdv
