import PhysProof.Analysis.UnboundedOperator.AntiunitaryConjugation
import PhysProof.Analysis.UnboundedOperator.StonesTheorem
import PhysProof.Analysis.SpectralTheory.BorelSpectralMeasure
import Mathlib.Util.AssertNoSorry

/-! Antiunitary conjugation at Borel grade (the Stone bridge) — The closure of the Stone bridge (prop-2026-06-15-002). -/

noncomputable section

namespace PhysProof

open MeasureTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

namespace AntiunitaryInvolution

variable (Θ : AntiunitaryInvolution H)

def Commutes (T : UnboundedOperator H) : Prop :=
  ∀ (x : H) (hx : x ∈ T.domain),
    ∃ (hx' : Θ.toFun x ∈ T.domain),
      T.toFun ⟨Θ.toFun x, hx'⟩ = Θ.toFun (T.toFun ⟨x, hx⟩)

def conjBorelPVM (E : BorelPVM H) : BorelPVM H where
  proj := fun S hS => Θ.conjProj (E.proj S hS)
  proj_empty := by rw [E.proj_empty, Θ.conjProj_zero]
  proj_univ := by rw [E.proj_univ, Θ.conjProj_id]
  proj_inter := by
    intro S T hS hT
    ext x
    simp only [conjProj_apply, ContinuousLinearMap.comp_apply, Θ.involution]
    rw [E.proj_inter]
    rfl
  proj_iUnion_disjoint := by
    intro f hf hdisj x
    have h := E.proj_iUnion_disjoint f hf hdisj (Θ.toFun x)
    have hcont := (Θ.continuous.tendsto _).comp h
    simp only [Function.comp_def] at hcont
    convert hcont using 1
    · funext n
      rw [Θ.map_sum]
      rfl
    · rfl

@[simp] theorem conjBorelPVM_proj (E : BorelPVM H) (S : Set ℝ)
    (hS : MeasurableSet S) :
    (Θ.conjBorelPVM E).proj S hS = Θ.conjProj (E.proj S hS) := rfl

theorem scalarPVMMeasureB_conjBorelPVM (E : BorelPVM H) (x : H) :
    BorelPVM.scalarPVMMeasureB (Θ.conjBorelPVM E) x
      = BorelPVM.scalarPVMMeasureB E (Θ.toFun x) := by
  refine MeasureTheory.Measure.ext fun S hS => ?_
  rw [BorelPVM.scalarPVMMeasureB_apply _ x S hS,
    BorelPVM.scalarPVMMeasureB_apply _ (Θ.toFun x) S hS]
  simp only [conjBorelPVM_proj, conjProj_apply, Θ.norm_map]

theorem offDiagIntegralB_conjBorelPVM_ofReal (E : BorelPVM H) (x y : H) :
    BorelPVM.offDiagIntegralB (Θ.conjBorelPVM E) (fun lam => (lam : ℂ)) x y
      = starRingEnd ℂ (BorelPVM.offDiagIntegralB E (fun lam => (lam : ℂ))
          (Θ.toFun x) (Θ.toFun y)) := by
  have hstate₃ : Θ.toFun (x - Complex.I • y)
      = Θ.toFun x + Complex.I • Θ.toFun y := by
    rw [Θ.map_sub, Θ.map_smulc]
    simp [Complex.conj_I, sub_neg_eq_add]
  have hstate₄ : Θ.toFun (x + Complex.I • y)
      = Θ.toFun x - Complex.I • Θ.toFun y := by
    rw [Θ.map_add, Θ.map_smulc]
    simp [Complex.conj_I, sub_eq_add_neg]
  simp only [BorelPVM.offDiagIntegralB, Θ.scalarPVMMeasureB_conjBorelPVM]
  rw [Θ.map_add x y, Θ.map_sub x y, hstate₃, hstate₄]
  rw [integral_complex_ofReal, integral_complex_ofReal,
    integral_complex_ofReal, integral_complex_ofReal]
  have key : ∀ (a b p q : ℝ),
      ((a : ℂ) - b + ((p : ℂ) - q) * Complex.I) / 4
        = starRingEnd ℂ (((a : ℂ) - b + ((q : ℂ) - p) * Complex.I) / 4) := by
    intro a b p q
    simp only [map_div₀, _root_.map_add, _root_.map_sub, _root_.map_mul,
      Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    ring
  exact key _ _ _ _

theorem representsBW_conjBorelPVM {T : UnboundedOperator H}
    {hsa : T.IsSelfAdjoint} {E : BorelPVM H}
    (hbw : BoundedTransformLift.RepresentsBW T hsa E)
    (hcomm : Θ.Commutes T) :
    BoundedTransformLift.RepresentsBW T hsa (Θ.conjBorelPVM E) := by
  obtain ⟨⟨hdom, henergy⟩, htie⟩ := hbw
  refine ⟨⟨?_, ?_⟩, ?_⟩
  ·
    intro x
    rw [Θ.scalarPVMMeasureB_conjBorelPVM]
    constructor
    · intro hx
      obtain ⟨hx', -⟩ := hcomm x hx
      exact (hdom (Θ.toFun x)).mp hx'
    · intro hint
      have hx' : Θ.toFun x ∈ (T.domain : Set H) := (hdom (Θ.toFun x)).mpr hint
      obtain ⟨hx'', -⟩ := hcomm (Θ.toFun x) hx'
      rwa [Θ.involution] at hx''
  ·
    intro x
    obtain ⟨hx', hval⟩ := hcomm (↑x) x.2
    have henergy' : ∫ lam, lam ^ 2
          ∂(BorelPVM.scalarPVMMeasureB E (Θ.toFun (↑x : H)))
        = ‖T.toFun ⟨Θ.toFun (↑x : H), hx'⟩‖ ^ 2 :=
      henergy ⟨Θ.toFun (↑x : H), hx'⟩
    rw [Θ.scalarPVMMeasureB_conjBorelPVM, henergy', hval, Θ.norm_map]
  ·
    intro x y
    obtain ⟨hx', hvx⟩ := hcomm (↑x) x.2
    obtain ⟨hy', -⟩ := hcomm (↑y) y.2
    have htie' : @inner ℂ H _ (T.toFun ⟨Θ.toFun (↑x : H), hx'⟩)
          (Θ.toFun (↑y : H))
        = BorelPVM.offDiagIntegralB E (fun lam => (lam : ℂ))
          (Θ.toFun (↑x : H)) (Θ.toFun (↑y : H)) :=
      htie ⟨Θ.toFun (↑x : H), hx'⟩ ⟨Θ.toFun (↑y : H), hy'⟩
    rw [Θ.offDiagIntegralB_conjBorelPVM_ofReal, ← htie', hvx, Θ.antiunitary]
    exact (inner_conj_symm _ _).symm

theorem spectralMeasureB_conjProj_fixed [Nontrivial H]
    {T : UnboundedOperator H} {hsa : T.IsSelfAdjoint}
    (E : SpectralMeasureB T hsa) (hcomm : Θ.Commutes T)
    (S : Set ℝ) (hS : MeasurableSet S) :
    Θ.conjProj (E.pvm.proj S hS) = E.pvm.proj S hS := by
  have heq : (⟨Θ.conjBorelPVM E.pvm,
      Θ.representsBW_conjBorelPVM E.represents hcomm⟩ : SpectralMeasureB T hsa)
      = E :=
    spectralMeasureB_subsingleton _ E
  exact congrArg (fun F : SpectralMeasureB T hsa => F.pvm.proj S hS) heq

theorem commutes_generator (G : StronglyContUnitaryGroup H)
    (hconj : ∀ (t : ℝ) (v : H),
      Θ.toFun ((G.U t).toClm v) = (G.U (-t)).toClm (Θ.toFun v)) :
    Θ.Commutes G.generator := by
  intro x hx
  have hspec : Filter.Tendsto
      (fun t : ℝ => ((t : ℂ) * Complex.I)⁻¹ • ((G.U t).toClm x - x))
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds hx.choose) := hx.choose_spec
  have hneg : Filter.Tendsto (fun t : ℝ => -t)
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have h0 : Filter.Tendsto (fun t : ℝ => -t) (nhds (0 : ℝ))
          (nhds (0 : ℝ)) := by
        simpa using (continuous_neg.tendsto (0 : ℝ))
      exact h0.mono_left nhdsWithin_le_nhds
    · apply eventually_nhdsWithin_of_forall
      intro t ht
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht ⊢
      simpa using ht
  have hquot_eq : ∀ t : ℝ,
      ((t : ℂ) * Complex.I)⁻¹ • ((G.U t).toClm (Θ.toFun x) - Θ.toFun x)
        = Θ.toFun ((((-t : ℝ) : ℂ) * Complex.I)⁻¹ •
            ((G.U (-t)).toClm x - x)) := by
    intro t
    have hU : (G.U t).toClm (Θ.toFun x) = Θ.toFun ((G.U (-t)).toClm x) := by
      simpa [neg_neg] using (hconj (-t) x).symm
    rw [hU, Θ.map_smulc, Θ.map_sub]
    congr 1
    rw [map_inv₀, map_mul, Complex.conj_ofReal, Complex.conj_I,
      Complex.ofReal_neg, neg_mul_neg]
  have h1 : Filter.Tendsto
      (fun t : ℝ => ((((-t : ℝ)) : ℂ) * Complex.I)⁻¹ •
        ((G.U (-t)).toClm x - x))
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds hx.choose) := by
    have := hspec.comp hneg
    simpa [Function.comp_def] using this
  have h2 : Filter.Tendsto
      (fun t : ℝ => Θ.toFun ((((-t : ℝ) : ℂ) * Complex.I)⁻¹ •
        ((G.U (-t)).toClm x - x)))
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds (Θ.toFun hx.choose)) := by
    have := (Θ.continuous.tendsto hx.choose).comp h1
    simpa [Function.comp_def] using this
  have hΘquot : Filter.Tendsto
      (fun t : ℝ => ((t : ℂ) * Complex.I)⁻¹ •
        ((G.U t).toClm (Θ.toFun x) - Θ.toFun x))
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds (Θ.toFun hx.choose)) :=
    h2.congr (fun t => (hquot_eq t).symm)
  have hx' : Θ.toFun x ∈ G.generator.domain := ⟨Θ.toFun hx.choose, hΘquot⟩
  refine ⟨hx', ?_⟩
  change hx'.choose = Θ.toFun hx.choose
  exact tendsto_nhds_unique hx'.choose_spec hΘquot

end AntiunitaryInvolution

assert_no_sorry AntiunitaryInvolution.conjBorelPVM
assert_no_sorry AntiunitaryInvolution.scalarPVMMeasureB_conjBorelPVM
assert_no_sorry AntiunitaryInvolution.offDiagIntegralB_conjBorelPVM_ofReal
assert_no_sorry AntiunitaryInvolution.representsBW_conjBorelPVM
assert_no_sorry AntiunitaryInvolution.spectralMeasureB_conjProj_fixed
assert_no_sorry AntiunitaryInvolution.commutes_generator

end PhysProof
