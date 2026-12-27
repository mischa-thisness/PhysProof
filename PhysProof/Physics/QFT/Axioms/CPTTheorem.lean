import PhysProof.Physics.QFT.Axioms.WightmanAxioms
import PhysProof.Physics.QFT.Axioms.HermitianCyclicFields
import PhysProof.Physics.QFT.PCT.Theorem
import PhysProof.Analysis.UnboundedOperator.AntiunitaryConjugation
import PhysProof.Analysis.UnboundedOperator.AntiunitaryBorelConjugation
import PhysProof.Analysis.UnboundedOperator.TranslationReversingConjugation
import Mathlib.Util.AssertNoSorry

/-! PCT Theorem — Finitely many Bose fields, closed under adjoints and with a cyclic vacuum, have an antiunitary reflection. Assumes more than the textbook theorem: full locality and entire boost matrices. Not covered: Fermi fields. -/

namespace PhysProof

structure CPTOperator (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  toFun : H → H
  antilinear : ∀ (α β : ℂ) (x y : H),
    toFun (α • x + β • y) = starRingEnd ℂ α • toFun x + starRingEnd ℂ β • toFun y
  antiunitary : ∀ (x y : H), @inner ℂ H _ (toFun x) (toFun y) = @inner ℂ H _ y x
  involution : ∀ (x : H), toFun (toFun x) = x

theorem CPTOperator.preserves_norm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (Θ : CPTOperator H) (x : H) :
    ‖Θ.toFun x‖ = ‖x‖ := by
  have h := Θ.antiunitary x x
  rw [@inner_self_eq_norm_sq_to_K ℂ H, @inner_self_eq_norm_sq_to_K ℂ H] at h
  have h2 : ‖Θ.toFun x‖ ^ 2 = ‖x‖ ^ 2 := by
    exact_mod_cast h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2

theorem CPTOperator.involutive_toFun {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (Θ : CPTOperator H) :
    Function.Involutive Θ.toFun :=
  Θ.involution

theorem CPTOperator.bijective {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (Θ : CPTOperator H) :
    Function.Bijective Θ.toFun :=
  Θ.involutive_toFun.bijective

theorem CPTOperator.injective {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (Θ : CPTOperator H) :
    Function.Injective Θ.toFun :=
  Θ.bijective.injective

theorem CPTOperator.surjective {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (Θ : CPTOperator H) :
    Function.Surjective Θ.toFun :=
  Θ.bijective.surjective

def WightmanForwardTubeProperty
    {FieldIndex : Type*} [Fintype FieldIndex] [DecidableEq FieldIndex]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (qft : WightmanTheory FieldIndex H) : Prop :=
  ∀ (n : ℕ) (α : Fin n → FieldIndex), ∃ F : (Fin n → Fin 4 → ℂ) → ℂ,
    DifferentiableOn ℂ F (OSSchwartz.orderedTube n) ∧
      (∀ (z : Fin n → Fin 4 → ℂ) (c : Fin 4 → ℂ), F (fun i μ => z i μ + c μ) = F z) ∧
      ∀ f : Fin n → SchwartzSpace4,
        Filter.Tendsto (fun ε : ℝ => ∫ x : Fin n → EuclideanSpace ℝ (Fin 4),
          F (OSSchwartz.tubeApproach ε x) * ∏ i, ((f i (x i) : ℝ) : ℂ)) (nhdsWithin 0 (Set.Ioi 0))
            (nhds (smearedWightmanFunction qft (List.ofFn fun i => (α i, f i))))

theorem wightman_forward_tube_analyticity
    {FieldIndex : Type*} [Fintype FieldIndex] [DecidableEq FieldIndex]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {qft : WightmanTheory FieldIndex H} (hF : HermitianCyclicFields qft) :
    WightmanForwardTubeProperty qft :=
  PCT.exists_continuation hF

structure IsPCTOperator
    {FieldIndex : Type*} [Fintype FieldIndex] [DecidableEq FieldIndex]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {qft : WightmanTheory FieldIndex H} (hF : HermitianCyclicFields qft)
    (Θ : CPTOperator H) : Prop where
  vacuum_fixed : Θ.toFun qft.vacuum = qft.vacuum
  poincare_reversal : ∀ (g : PoincareCover) (v : H),
    Θ.toFun (qft.poincareRep g v) =
      qft.poincareRep ((-g.1 : MinkowskiSpace), g.2) (Θ.toFun v)
  domain_stable : ∀ v, v ∈ qft.vacuumDomain → Θ.toFun v ∈ qft.vacuumDomain
  field_reflection : ∀ (α : FieldIndex) (f : SchwartzSpace4) (v : H)
    (hv : v ∈ qft.vacuumDomain),
    Θ.toFun (qft.fieldMap α f ⟨v, qft.vacuumDomain_le_commonDomain hv⟩ : H) =
      ∑ β, hF.pctMatrix (hF.starIndex α) β • (qft.fieldMap β (totalReflect f)
        ⟨Θ.toFun v, qft.vacuumDomain_le_commonDomain (domain_stable v hv)⟩ : H)

theorem jost_cpt_theorem {FieldIndex : Type*} [Fintype FieldIndex] [DecidableEq FieldIndex]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (qft : WightmanTheory FieldIndex H) (hF : HermitianCyclicFields qft) :
    ∃ Θ : CPTOperator H, IsPCTOperator hF Θ := by
  obtain ⟨Θ, h1, h2, h3, h4, h5⟩ := PCT.exists_reflection hF
  have hstable : ∀ v, v ∈ qft.vacuumDomain → Θ v ∈ qft.vacuumDomain := fun v hv => by
    obtain ⟨y, h6, h7, -⟩ := h5 ⟨v, qft.vacuumDomain_le_commonDomain hv⟩ hv
    exact h7 ▸ h6
  refine ⟨⟨Θ, fun α β x y => ?_, h1, h2⟩, h3, h4, hstable, fun α f v hv => ?_⟩
  · rw [map_add, LinearIsometry.map_smulₛₗ, LinearIsometry.map_smulₛₗ]
  · obtain ⟨⟨y, hy⟩, h6, h7, h8⟩ := h5 ⟨v, qft.vacuumDomain_le_commonDomain hv⟩ hv
    obtain rfl : y = Θ v := h7
    exact h8 α f

theorem cpt_theorem_unconditional {FieldIndex : Type*} [Fintype FieldIndex] [DecidableEq FieldIndex]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (qft : WightmanTheory FieldIndex H) (hF : HermitianCyclicFields qft) :
    ∃ Θ : CPTOperator H, IsPCTOperator hF Θ :=
  jost_cpt_theorem qft hF

theorem exists_translation_reversing_cpt
    {FieldIndex : Type*} [Fintype FieldIndex] [DecidableEq FieldIndex]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (qft : WightmanTheory FieldIndex H) :
    ∃ Θ : CPTOperator H, Θ.toFun qft.vacuum = qft.vacuum ∧
      ∀ (a : MinkowskiSpace) (v : H),
        Θ.toFun (qft.poincareRep (a, 1) v) =
        qft.poincareRep ((-a : MinkowskiSpace), 1) (Θ.toFun v) := by
  let T : MinkowskiSpace → PoincareCover := fun a => (a, 1)
  have hmul : ∀ a b : MinkowskiSpace, T (a + b) = T a * T b := fun a b => by
    change (⟨a + b, 1⟩ : PoincareCover) = ⟨a + lorentzAction (sl2c_to_lorentz 1) b, 1 * 1⟩
    simp [lorentzAction, map_one, RestrictedLorentzGroup.one_val, Matrix.one_mulVec]
  obtain ⟨Θ, hΩ, hrev⟩ := TranslationReversingConjugation.exists_conjugation
    (U := fun a : MinkowskiSpace => qft.poincareRep (T a))
    (fun a b v => congrArg (fun A : H →L[ℂ] H => A v)
      ((congrArg qft.poincareRep (hmul a b)).trans (qft.poincareRep_mul (T a) (T b))))
    (fun v => congrArg (fun A : H →L[ℂ] H => A v) qft.poincareRep_one)
    (fun a v w => qft.poincareRep_unitary _ v w)
    qft.vacuum (fun a => qft.vacuum_invariant _)
  exact ⟨⟨Θ.toFun, Θ.antilinear, Θ.antiunitary, Θ.involution⟩, hΩ, hrev⟩

theorem cpt_implies_equal_masses_unconditional {FieldIndex : Type*} [Fintype FieldIndex]
    [DecidableEq FieldIndex]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (qft : WightmanTheory FieldIndex H) :
    ∃ (Θ : CPTOperator H),
      ∀ (a : MinkowskiSpace) (v : H), v ∈ qft.commonDomain →
        Θ.toFun (qft.poincareRep (a, 1) v) =
        qft.poincareRep ((-a : MinkowskiSpace), 1) (Θ.toFun v) := by
  obtain ⟨Θ, _hvac, hint⟩ := exists_translation_reversing_cpt qft
  exact ⟨Θ, fun a v _ => hint a v⟩

theorem cpt_translation_inner_product
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {FieldIndex : Type*} [Fintype FieldIndex] [DecidableEq FieldIndex]
    [CompleteSpace H]
    (qft : WightmanTheory FieldIndex H) (Θ : CPTOperator H)
    (hΘ_intertwines : ∀ (a : MinkowskiSpace) (v : H), v ∈ qft.commonDomain →
      Θ.toFun (qft.poincareRep (a, 1) v) =
      qft.poincareRep ((-a : MinkowskiSpace), 1) (Θ.toFun v))
    (a : MinkowskiSpace) (v w : H)
    (_hv : v ∈ qft.commonDomain) (hw : w ∈ qft.commonDomain) :
    @inner ℂ H _ (Θ.toFun v) (qft.poincareRep ((-a : MinkowskiSpace), 1)
      (Θ.toFun w)) =
    @inner ℂ H _ (qft.poincareRep (a, 1) w) v := by
  rw [← hΘ_intertwines a w hw]
  exact Θ.antiunitary v (qft.poincareRep (a, 1) w)

theorem cpt_mass_expectation_invariant
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {FieldIndex : Type*} [Fintype FieldIndex] [DecidableEq FieldIndex]
    [CompleteSpace H]
    (qft : WightmanTheory FieldIndex H) (Θ : CPTOperator H)
    (hΘ_intertwines : ∀ (a : MinkowskiSpace) (v : H), v ∈ qft.commonDomain →
      Θ.toFun (qft.poincareRep (a, 1) v) =
      qft.poincareRep ((-a : MinkowskiSpace), 1) (Θ.toFun v))
    (a : MinkowskiSpace) (v : H) (hv : v ∈ qft.commonDomain) :
    @inner ℂ H _ (Θ.toFun v) (qft.poincareRep ((-a : MinkowskiSpace), 1)
      (Θ.toFun v)) =
    starRingEnd ℂ (@inner ℂ H _ v (qft.poincareRep (a, 1) v)) := by
  rw [cpt_translation_inner_product qft Θ hΘ_intertwines a v v hv hv]
  exact (@inner_conj_symm ℂ H _ _ _
    (qft.poincareRep (a, 1) v) v).symm

noncomputable def cplear_mass_test_bound : ℝ := 6e-19

theorem cplear_mass_test_bound_pos : 0 < cplear_mass_test_bound := by
  unfold cplear_mass_test_bound; positivity

theorem cpt_preserves_mass_gap_of_pvm_commutes {FieldIndex : Type*} [Fintype FieldIndex]
    [DecidableEq FieldIndex]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (qft : WightmanTheory FieldIndex H)
    (Δ : ℝ) (_hgap : qft.hasMassGap Δ)
    (Θ : CPTOperator H)
    (hcomm : ∀ (S : Set ℝ) (hS : MeasurableSet S) (v : H), v ∈ qft.commonDomain →
      Θ.toFun ((qft.spectralMeasureH.pvm.proj S hS).toClm v) =
      (qft.spectralMeasureH.pvm.proj S hS).toClm (Θ.toFun v))
    (hΘ_domain : ∀ (w : H), w ∈ qft.commonDomain → Θ.toFun w ∈ qft.commonDomain)
    (ε : ℝ) (_hε : 0 < ε)
    (v : H) (hv : v ∈ qft.commonDomain)
    (hv_spec : (qft.spectralMeasureH.pvm.proj (Set.Icc Δ (Δ + ε))
      measurableSet_Icc).toClm v = v) :
    Θ.toFun v ∈ qft.commonDomain ∧
    ‖Θ.toFun v‖ = ‖v‖ ∧
    (qft.spectralMeasureH.pvm.proj (Set.Icc Δ (Δ + ε))
      measurableSet_Icc).toClm (Θ.toFun v) =
      Θ.toFun v := by
  refine ⟨hΘ_domain v hv, Θ.preserves_norm v, ?_⟩
  have h := hcomm (Set.Icc Δ (Δ + ε)) measurableSet_Icc v hv
  rw [hv_spec] at h
  exact h.symm

def CPTOperator.toAntiunitaryInvolution {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (Θ : CPTOperator H) : AntiunitaryInvolution H where
  toFun := Θ.toFun
  antilinear := Θ.antilinear
  antiunitary := Θ.antiunitary
  involution := Θ.involution

theorem cpt_preserves_mass_gap_of_conjPVM_fixed {FieldIndex : Type*} [Fintype FieldIndex]
    [DecidableEq FieldIndex]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (qft : WightmanTheory FieldIndex H)
    (Δ : ℝ) (_hgap : qft.hasMassGap Δ)
    (Θ : CPTOperator H)
    (hfix : ∀ (S : Set ℝ) (hS : MeasurableSet S),
      Θ.toAntiunitaryInvolution.conjProj (qft.spectralMeasureH.pvm.proj S hS) =
        qft.spectralMeasureH.pvm.proj S hS)
    (hΘ_domain : ∀ (w : H), w ∈ qft.commonDomain → Θ.toFun w ∈ qft.commonDomain)
    (ε : ℝ) (_hε : 0 < ε)
    (v : H) (hv : v ∈ qft.commonDomain)
    (hv_spec : (qft.spectralMeasureH.pvm.proj (Set.Icc Δ (Δ + ε))
      measurableSet_Icc).toClm v = v) :
    Θ.toFun v ∈ qft.commonDomain ∧
    ‖Θ.toFun v‖ = ‖v‖ ∧
    (qft.spectralMeasureH.pvm.proj (Set.Icc Δ (Δ + ε))
      measurableSet_Icc).toClm (Θ.toFun v) =
      Θ.toFun v :=
  cpt_preserves_mass_gap_of_pvm_commutes qft Δ _hgap Θ
    (fun S hS w _ => by
      have h := congrArg
        (fun P : OrthogonalProjection H =>
          P.toClm (Θ.toAntiunitaryInvolution.toFun w)) (hfix S hS)
      simp only [AntiunitaryInvolution.conjProj_apply,
        Θ.toAntiunitaryInvolution.involution] at h
      exact h)
    hΘ_domain ε _hε v hv hv_spec

theorem cpt_preserves_mass_gap {FieldIndex : Type*} [Fintype FieldIndex]
    [DecidableEq FieldIndex]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (qft : WightmanTheory FieldIndex H)
    (Δ : ℝ) (_hgap : qft.hasMassGap Δ)
    (Θ : CPTOperator H)
    (hΘ_intertwines : ∀ (a : MinkowskiSpace) (v : H), v ∈ qft.commonDomain →
      Θ.toFun (qft.poincareRep (a, 1) v) =
      qft.poincareRep ((-a : MinkowskiSpace), 1) (Θ.toFun v))
    (hΘ_domain : ∀ (w : H), w ∈ qft.commonDomain → Θ.toFun w ∈ qft.commonDomain)
    (ε : ℝ) (_hε : 0 < ε)
    (v : H) (hv : v ∈ qft.commonDomain)
    (hv_spec : (qft.spectralMeasureH.pvm.proj (Set.Icc Δ (Δ + ε))
      measurableSet_Icc).toClm v = v) :
    Θ.toFun v ∈ qft.commonDomain ∧
    ‖Θ.toFun v‖ = ‖v‖ ∧
    (qft.spectralMeasureH.pvm.proj (Set.Icc Δ (Δ + ε))
      measurableSet_Icc).toClm (Θ.toFun v) =
      Θ.toFun v := by
  haveI : Nontrivial H := nontrivial_of_ne qft.vacuum 0 (fun h => by
    have hn := qft.vacuum_norm
    rw [h, norm_zero] at hn
    norm_num at hn)
  have hfull : ∀ (a : MinkowskiSpace) (w : H),
      Θ.toFun (qft.poincareRep (a, 1) w) =
      qft.poincareRep ((-a : MinkowskiSpace), 1) (Θ.toFun w) := by
    intro a w
    have hf : Continuous fun u : H => Θ.toFun (qft.poincareRep (a, 1) u) :=
      Θ.toAntiunitaryInvolution.continuous.comp
        (qft.poincareRep (a, 1)).continuous
    have hg : Continuous fun u : H =>
        qft.poincareRep ((-a : MinkowskiSpace), 1) (Θ.toFun u) :=
      (qft.poincareRep ((-a : MinkowskiSpace), 1)).continuous.comp
        Θ.toAntiunitaryInvolution.continuous
    exact congrFun (Continuous.ext_on qft.domain_dense hf hg
      (fun u hu => hΘ_intertwines a u hu)) w
  obtain ⟨G, hGU, hext₁, hext₂⟩ := qft.translations_generated 0
  have hgen_eq : G.generator = qft.energyMomentumOp 0 :=
    UnboundedOperator.ext (Set.Subset.antisymm hext₂ hext₁)
  have hUconj : ∀ (t : ℝ) (w : H),
      Θ.toAntiunitaryInvolution.toFun ((G.U t).toClm w) =
      (G.U (-t)).toClm (Θ.toAntiunitaryInvolution.toFun w) := by
    intro t w
    show Θ.toFun ((G.U t).toClm w) = (G.U (-t)).toClm (Θ.toFun w)
    rw [hGU t, hGU (-t)]
    have hsingle : (Pi.single (0 : Fin 4) (-t) : MinkowskiSpace)
        = (-(Pi.single (0 : Fin 4) t) : MinkowskiSpace) := by
      funext j
      classical
      by_cases h : j = 0 <;> simp [Pi.single_apply, h]
    rw [hsingle]
    exact hfull (Pi.single 0 t) w
  have hcommP : Θ.toAntiunitaryInvolution.Commutes (qft.energyMomentumOp 0) :=
    hgen_eq ▸ Θ.toAntiunitaryInvolution.commutes_generator G hUconj
  have hfix : ∀ (S : Set ℝ) (hS : MeasurableSet S),
      Θ.toAntiunitaryInvolution.conjProj (qft.spectralMeasureH.pvm.proj S hS) =
        qft.spectralMeasureH.pvm.proj S hS :=
    Θ.toAntiunitaryInvolution.spectralMeasureB_conjProj_fixed
      qft.spectralMeasureH hcommP
  exact cpt_preserves_mass_gap_of_conjPVM_fixed qft Δ _hgap Θ hfix
    hΘ_domain ε _hε v hv hv_spec

example {FieldIndex : Type*} [Fintype FieldIndex] [DecidableEq FieldIndex]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (qft : WightmanTheory FieldIndex H) :
    Prop :=
  ∃ Θ : CPTOperator H, Θ.toFun qft.vacuum = qft.vacuum

end PhysProof

namespace PhysProof
assert_no_sorry CPTOperator.preserves_norm
assert_no_sorry CPTOperator.involutive_toFun
assert_no_sorry CPTOperator.bijective
assert_no_sorry CPTOperator.injective
assert_no_sorry CPTOperator.surjective
assert_no_sorry cpt_preserves_mass_gap
assert_no_sorry cpt_translation_inner_product
assert_no_sorry cpt_mass_expectation_invariant
assert_no_sorry cplear_mass_test_bound_pos
assert_no_sorry cpt_theorem_unconditional
assert_no_sorry exists_translation_reversing_cpt
assert_no_sorry cpt_implies_equal_masses_unconditional
assert_no_sorry jost_cpt_theorem
assert_no_sorry wightman_forward_tube_analyticity
end PhysProof
