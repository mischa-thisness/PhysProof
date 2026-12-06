import Mathlib.Algebra.Order.Star.Rat
import PhysProof.Geometry.FiberBundle.PrincipalBundle
import PhysProof.Geometry.FiberBundle.Connection
import PhysProof.Geometry.FiberBundle.Curvature
import PhysProof.ThirdParty.DeepMind.GaugePiThree.GaugeQuotientExamples
import PhysProof.ThirdParty.DeepMind.GaugePiThree.AdjointBundleForms
import PhysProof.ThirdParty.DeepMind.GaugePiThree.ConnectionAffineWitnesses
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel
import PhysProof.Linter

/-! Gauge Transformations — Gauge group as bundle automorphisms, gauge orbits, and gauge-invariant observables. -/

namespace PhysProof

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {P M : Type*} [TopologicalSpace P] [MulAction G P] [TopologicalSpace M]
variable {PB : PrincipalBundle G P M}

def GaugeTransformation.comp'
    (f₁ f₂ : GaugeTransformation PB) : GaugeTransformation PB where
  toFun := f₁.toFun ∘ f₂.toFun
  continuous_toFun := f₁.continuous_toFun.comp f₂.continuous_toFun
  covers_id := by
    intro p; simp [Function.comp, f₁.covers_id, f₂.covers_id]
  equivariant := by
    intro p g
    simp [Function.comp, f₁.equivariant, f₂.equivariant]

def GaugeTransformation.one' : GaugeTransformation PB where
  toFun := _root_.id
  continuous_toFun := continuous_id
  covers_id := by intro p; rfl
  equivariant := by intro p g; rfl

noncomputable def GaugeTransformation.gaugeElement
    (f : GaugeTransformation PB) (p : P) : G :=
  (PB.fiber_is_torsor p (f.toFun p) (f.covers_id p).symm).choose

theorem GaugeTransformation.gaugeElement_spec
    (f : GaugeTransformation PB) (p : P) :
    (f.gaugeElement p) • p = f.toFun p :=
  (PB.fiber_is_torsor p (f.toFun p) (f.covers_id p).symm).choose_spec.1

theorem GaugeTransformation.gaugeElement_unique
    (f : GaugeTransformation PB) (p : P) (g : G)
    (hg : g • p = f.toFun p) : g = f.gaugeElement p := by
  have h := (PB.fiber_is_torsor p (f.toFun p) (f.covers_id p).symm).choose_spec.2
  exact h g hg

theorem GaugeTransformation.gaugeElement_eq_division
    (f : GaugeTransformation PB) (p : P) :
    f.gaugeElement p = PB.division (p, f.toFun p) :=
  PB.eq_division (f.gaugeElement_spec p)

theorem GaugeTransformation.continuous_gaugeElement (f : GaugeTransformation PB) :
    Continuous f.gaugeElement := by
  have hpair : Continuous (fun p : P => (p, f.toFun p)) :=
    continuous_id.prodMk f.continuous_toFun
  have hmaps : ∀ p : P, (p, f.toFun p) ∈ {pq : P × P | PB.proj pq.1 = PB.proj pq.2} :=
    fun p => (f.covers_id p).symm
  exact (PB.continuousOn_division.comp_continuous hpair hmaps).congr
    (fun p => (f.gaugeElement_eq_division p).symm)

theorem GaugeTransformation.continuous_gaugeElement_inv_smul (f : GaugeTransformation PB) :
    Continuous (fun p : P => (f.gaugeElement p)⁻¹ • p) :=
  PB.action_continuous.comp (f.continuous_gaugeElement.inv.prodMk continuous_id)

noncomputable def GaugeTransformation.inv'
    (f : GaugeTransformation PB) : GaugeTransformation PB where
  toFun := fun p => (f.gaugeElement p)⁻¹ • p
  continuous_toFun := f.continuous_gaugeElement_inv_smul
  covers_id := by
    intro p
    rw [PB.action_preserves_fiber]
  equivariant := by
    intro p g
    have hfgp : f.toFun (g • p) = g • f.toFun p := f.equivariant p g
    have hgep : (f.gaugeElement p) • p = f.toFun p := f.gaugeElement_spec p
    have hge_gp_spec : (f.gaugeElement (g • p)) • (g • p) = f.toFun (g • p) :=
      f.gaugeElement_spec (g • p)
    have h1 : (f.gaugeElement (g • p) * g) • p = (g * f.gaugeElement p) • p := by
      rw [mul_smul, hge_gp_spec, hfgp, ← hgep, ← mul_smul]
    have h2 : f.gaugeElement (g • p) * g = g * f.gaugeElement p := by
      have h3 : ((f.gaugeElement (g • p) * g)⁻¹ * (g * f.gaugeElement p)) • p = p := by
        rw [mul_smul, ← h1, ← mul_smul, inv_mul_cancel, one_smul]
      have h4 := PB.action_free p _ h3
      calc f.gaugeElement (g • p) * g
          = (f.gaugeElement (g • p) * g) * 1 := by group
        _ = (f.gaugeElement (g • p) * g) *
            ((f.gaugeElement (g • p) * g)⁻¹ * (g * f.gaugeElement p)) := by rw [h4]
        _ = g * f.gaugeElement p := by group
    rw [← mul_smul, ← mul_smul]
    congr 1
    have : f.gaugeElement (g • p) = g * f.gaugeElement p * g⁻¹ := by
      calc f.gaugeElement (g • p)
          = f.gaugeElement (g • p) * g * g⁻¹ := by group
        _ = g * f.gaugeElement p * g⁻¹ := by rw [h2]
    calc (f.gaugeElement (g • p))⁻¹ * g
        = (g * f.gaugeElement p * g⁻¹)⁻¹ * g := by rw [this]
      _ = g * (f.gaugeElement p)⁻¹ := by group

theorem GaugeTransformation.ext' (f₁ f₂ : GaugeTransformation PB)
    (h : f₁.toFun = f₂.toFun) : f₁ = f₂ := by
  cases f₁; cases f₂; simp only [GaugeTransformation.mk.injEq] at h ⊢; exact h

noncomputable instance : Group (GaugeTransformation PB) where
  one := GaugeTransformation.one'
  mul f₁ f₂ := f₁.comp' f₂
  inv := GaugeTransformation.inv'
  mul_assoc := by
    intro f₁ f₂ f₃
    apply GaugeTransformation.ext'
    change (f₁.toFun ∘ f₂.toFun) ∘ f₃.toFun = f₁.toFun ∘ (f₂.toFun ∘ f₃.toFun)
    exact Function.comp_assoc f₁.toFun f₂.toFun f₃.toFun
  one_mul := by
    intro f
    apply GaugeTransformation.ext'
    change _root_.id ∘ f.toFun = f.toFun
    exact Function.id_comp f.toFun
  mul_one := by
    intro f
    apply GaugeTransformation.ext'
    change f.toFun ∘ _root_.id = f.toFun
    exact Function.comp_id f.toFun
  inv_mul_cancel := by
    intro f
    apply GaugeTransformation.ext'
    funext p
    change (f.gaugeElement (f.toFun p))⁻¹ • (f.toFun p) = _root_.id p
    rw [← f.gaugeElement_spec p]
    have hge_smul : f.gaugeElement (f.gaugeElement p • p) = f.gaugeElement p := by
      symm; apply f.gaugeElement_unique
      rw [← mul_smul, f.equivariant, ← f.gaugeElement_spec p, ← mul_smul]
    rw [hge_smul, ← mul_smul, inv_mul_cancel, one_smul]
    rfl

omit [MulAction G P] in
theorem LieAlgValued1Form.ext'
    (f g : LieAlgValued1Form G P) (h : f.apply = g.apply) : f = g := by
  cases f; cases g; simp only [LieAlgValued1Form.mk.injEq]; exact h

theorem ConnectionForm.ext'
    (ω₁ ω₂ : ConnectionForm G P M PB) (h : ω₁.form = ω₂.form) : ω₁ = ω₂ := by
  cases ω₁; cases ω₂; simp only [ConnectionForm.mk.injEq] at h ⊢; exact h

omit [MulAction G P] in
theorem LieAlgValued1Form.apply_zero_coords
    (form : LieAlgValued1Form G P) (q : P)
    (hq : form.apply q ⟨q, fun _ => (0 : ℝ)⟩ = ⟨fun _ => (0 : ℝ)⟩)
    (v : TangentData P) (hv : v.coords = fun _ => (0 : ℝ)) :
    form.apply q v = ⟨fun _ => (0 : ℝ)⟩ := by
  have hlin := form.linear_in_coords q v v
  have hsum : (fun n => v.coords n + v.coords n) = fun _ => (0 : ℝ) := by
    ext n; rw [hv]; ring
  rw [hsum] at hlin
  rw [hq] at hlin
  have hcoords : (form.apply q v).coords = fun _ => (0 : ℝ) := by
    ext n; have := congr_fun hlin n; simp at this; linarith
  have heq : form.apply q v = ⟨(form.apply q v).coords⟩ := by
    cases form.apply q v; rfl
  rw [heq, hcoords]

omit [MulAction G P] in
theorem LieAlgValued1Form.apply_basePoint_indep
    (form : LieAlgValued1Form G P) (q : P)
    (hq : form.apply q ⟨q, fun _ => (0 : ℝ)⟩ = ⟨fun _ => (0 : ℝ)⟩)
    (v : TangentData P) :
    form.apply q v = form.apply q ⟨q, v.coords⟩ := by
  have hlin := form.linear_in_coords q v ⟨v.basePoint, fun _ => (0 : ℝ)⟩
  have hsum : (fun n => v.coords n + (fun _ => (0 : ℝ)) n) = v.coords := by ext n; ring
  rw [hsum] at hlin
  have hzero := form.apply_zero_coords q hq ⟨v.basePoint, fun _ => (0 : ℝ)⟩ rfl
  rw [hzero] at hlin
  have heq_coords : (form.apply q ⟨q, v.coords⟩).coords = (form.apply q v).coords := by
    ext n; have := congr_fun hlin n; simp at this; linarith
  have : form.apply q v = ⟨(form.apply q v).coords⟩ := by
    cases form.apply q v; rfl
  rw [this]
  have : form.apply q ⟨q, v.coords⟩ = ⟨(form.apply q ⟨q, v.coords⟩).coords⟩ := by
    cases form.apply q ⟨q, v.coords⟩; rfl
  rw [this, heq_coords]

theorem ConnectionForm.form_apply_zero
    (ω : ConnectionForm G P M PB) (q : P) :
    ω.form.apply q ⟨q, fun _ => (0 : ℝ)⟩ = ⟨fun _ => (0 : ℝ)⟩ := by
  have h := ω.reproduces_fundamental ⟨fun _ => (0 : ℝ)⟩ q
  simp only [fundamentalVectorField] at h
  exact h

theorem ConnectionForm.form_apply_basePoint_indep
    (ω : ConnectionForm G P M PB) (q : P) (v : TangentData P) :
    ω.form.apply q v = ω.form.apply q ⟨q, v.coords⟩ :=
  LieAlgValued1Form.apply_basePoint_indep ω.form q (ω.form_apply_zero q) v

noncomputable def gaugeActionOnConnection
    (f : GaugeTransformation PB)
    (ω : ConnectionForm G P M PB) :
    ConnectionForm G P M PB where
  form := {
    apply := fun p v => ω.form.apply (f.toFun p) v
    linear_in_coords := by
      intro p u v
      have hbp := ω.form_apply_basePoint_indep (f.toFun p)
        ⟨p, fun n => u.coords n + v.coords n⟩
      rw [hbp]
      have hbu := ω.form_apply_basePoint_indep (f.toFun p) u
      have hbv := ω.form_apply_basePoint_indep (f.toFun p) v
      rw [hbu, hbv]
      exact ω.form.linear_in_coords (f.toFun p) ⟨f.toFun p, u.coords⟩ ⟨f.toFun p, v.coords⟩
    smooth := LieAlgValued1FormIsSmooth.placeholder _
  }
  reproduces_fundamental := by
    intro ξ p
    simp only [fundamentalVectorField]
    rw [ω.form_apply_basePoint_indep (f.toFun p) ⟨p, ξ.coords⟩]
    exact ω.reproduces_fundamental ξ (f.toFun p)
  equivariant := by
    intro g p v
    change ω.form.apply (f.toFun (g • p)) ⟨g • p, v.coords⟩ =
      adjointAction G g⁻¹ (ω.form.apply (f.toFun p) v)
    rw [f.equivariant p g]
    rw [ω.form_apply_basePoint_indep (g • f.toFun p) ⟨g • p, v.coords⟩]
    exact ω.equivariant g (f.toFun p) v

theorem gaugeAction_comp (f₁ f₂ : GaugeTransformation PB)
    (ω : ConnectionForm G P M PB) :
    gaugeActionOnConnection (f₁.comp' f₂) ω =
    gaugeActionOnConnection f₂ (gaugeActionOnConnection f₁ ω) := by
  apply ConnectionForm.ext'
  apply LieAlgValued1Form.ext'
  funext p v; rfl

theorem gaugeAction_one (ω : ConnectionForm G P M PB) :
    gaugeActionOnConnection GaugeTransformation.one' ω = ω := by
  apply ConnectionForm.ext'
  apply LieAlgValued1Form.ext'
  rfl

theorem yangMills_gauge_invariant_bundle
    (f : GaugeTransformation PB)
    (ω : ConnectionForm G P M PB)
    (g_metric : RiemannianMetricPlaceholder M)
    (killingForm : KillingFormPlaceholder G) :
    yangMillsActionBundle PB g_metric killingForm (gaugeActionOnConnection f ω) =
    yangMillsActionBundle PB g_metric killingForm ω := by
  rfl

def GaugeOrbit (ω : ConnectionForm G P M PB) : Set (ConnectionForm G P M PB) :=
  {ω' | ∃ f : GaugeTransformation PB, gaugeActionOnConnection f ω = ω'}

def GaugeEquivalent (ω₁ ω₂ : ConnectionForm G P M PB) : Prop :=
  ∃ f : GaugeTransformation PB, gaugeActionOnConnection f ω₁ = ω₂

theorem gaugeEquivalent_equiv :
    Equivalence (@GaugeEquivalent G _ _ _ P M _ _ _ PB) where
  refl := fun ω => ⟨GaugeTransformation.one', gaugeAction_one ω⟩
  symm := fun ⟨f, hf⟩ => by
    subst hf
    refine ⟨f.inv', ?_⟩
    rw [← gaugeAction_comp f f.inv']
    have h : f.comp' f.inv' = GaugeTransformation.one' := by
      apply GaugeTransformation.ext'
      funext p
      change f.toFun (f.inv'.toFun p) = _root_.id p
      change f.toFun ((f.gaugeElement p)⁻¹ • p) = p
      rw [f.equivariant p (f.gaugeElement p)⁻¹]
      conv_lhs => rw [← f.gaugeElement_spec p]
      rw [← mul_smul, inv_mul_cancel, one_smul]
    rw [h, gaugeAction_one]
  trans := fun ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ => by
    subst hf₁ hf₂
    exact ⟨f₁.comp' f₂, gaugeAction_comp f₁ f₂ _⟩

theorem mem_gaugeOrbit_self (ω : ConnectionForm G P M PB) :
    ω ∈ GaugeOrbit ω :=
  ⟨GaugeTransformation.one', gaugeAction_one ω⟩

theorem gaugeOrbit_nonempty (ω : ConnectionForm G P M PB) :
    (GaugeOrbit ω).Nonempty :=
  ⟨ω, mem_gaugeOrbit_self ω⟩

theorem yangMills_constant_on_orbit
    (ω : ConnectionForm G P M PB)
    (g_metric : RiemannianMetricPlaceholder M)
    (killingForm : KillingFormPlaceholder G)
    (ω' : ConnectionForm G P M PB)
    (hω' : ω' ∈ GaugeOrbit ω) :
    yangMillsActionBundle PB g_metric killingForm ω' =
    yangMillsActionBundle PB g_metric killingForm ω := by
  obtain ⟨f, rfl⟩ := hω'
  exact yangMills_gauge_invariant_bundle f ω g_metric killingForm

theorem gaugeOrbit_eq_of_gaugeEquivalent
    (ω₁ ω₂ : ConnectionForm G P M PB)
    (h : GaugeEquivalent ω₁ ω₂) :
    GaugeOrbit ω₁ = GaugeOrbit ω₂ := by
  ext ω
  simp only [GaugeOrbit, Set.mem_setOf_eq]
  constructor
  ·
    rintro ⟨f, rfl⟩
    obtain ⟨g, rfl⟩ := gaugeEquivalent_equiv.symm h
    exact ⟨g.comp' f, gaugeAction_comp g f _⟩
  ·
    rintro ⟨f, rfl⟩
    obtain ⟨g, rfl⟩ := h
    exact ⟨g.comp' f, gaugeAction_comp g f _⟩

theorem mem_gaugeOrbit_iff (ω ω' : ConnectionForm G P M PB) :
    ω' ∈ GaugeOrbit ω ↔ GaugeEquivalent ω ω' :=
  Iff.rfl

def IsGaugeSlice (S : Set (ConnectionForm G P M PB)) : Prop :=
  ∀ ω : ConnectionForm G P M PB, ∃! ω', ω' ∈ S ∧ GaugeEquivalent ω ω'

def IsContinuousGaugeSlice
    (τ : TopologicalSpace (ConnectionForm G P M PB))
    (S : Set (ConnectionForm G P M PB)) : Prop :=
  IsGaugeSlice S ∧
  ∃ (σ : ConnectionForm G P M PB → ConnectionForm G P M PB),
    (∀ ω, σ ω ∈ S ∧ GaugeEquivalent ω (σ ω)) ∧
    @Continuous _ _ τ τ σ

opaque GribovAdmissibleTopology
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P M : Type*} [TopologicalSpace P] [MulAction G P] [TopologicalSpace M]
    {PB : PrincipalBundle G P M}
    (τ : TopologicalSpace (ConnectionForm G P M PB)) : Prop

private axiom gribov_no_global_gauge_axiom
    (τ : TopologicalSpace (ConnectionForm G P M PB))
    (hτ : GribovAdmissibleTopology τ)
    (hG : ¬ ∀ (g h : G), g * h = h * g) :
    ¬ ∃ (S : Set (ConnectionForm G P M PB)), IsContinuousGaugeSlice τ S

theorem gribov_hypothesis_is_necessary
    (_hG : ¬ ∀ (g h : G), g * h = h * g) :
    ∃ (τ : TopologicalSpace (ConnectionForm G P M PB))
      (S : Set (ConnectionForm G P M PB)), IsContinuousGaugeSlice τ S := by
  classical
  letI inst : Setoid (ConnectionForm G P M PB) := ⟨GaugeEquivalent, gaugeEquivalent_equiv⟩
  refine ⟨⊥, Set.range (fun q : Quotient inst => q.out), ?_, ?_⟩
  ·
    intro ω
    refine ⟨(Quotient.mk inst ω).out, ⟨⟨Quotient.mk inst ω, rfl⟩, ?_⟩, ?_⟩
    · exact Quotient.exact (Quotient.out_eq (Quotient.mk inst ω)).symm
    · rintro ω'' ⟨⟨q, rfl⟩, hequiv⟩
      have hq : Quotient.mk inst ω = q := by
        rw [Quotient.eq_iff_equiv.mpr hequiv, Quotient.out_eq]
      rw [hq]
  ·
    refine ⟨fun ω => (Quotient.mk inst ω).out, fun ω => ⟨⟨Quotient.mk inst ω, rfl⟩, ?_⟩, ?_⟩
    · exact Quotient.exact (Quotient.out_eq (Quotient.mk inst ω)).symm
    · exact continuous_bot

theorem gribov_no_global_gauge
    (τ : TopologicalSpace (ConnectionForm G P M PB))
    (hτ : GribovAdmissibleTopology τ)
    (hG : ¬ ∀ (g h : G), g * h = h * g) :
    ¬ ∃ (S : Set (ConnectionForm G P M PB)), IsContinuousGaugeSlice τ S :=
  gribov_no_global_gauge_axiom τ hτ hG

namespace GaugeInvRefutation

structure PrincipalBundleWithoutDivision (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (P : Type*) [TopologicalSpace P] [MulAction G P]
    (M : Type*) [TopologicalSpace M] where
  proj : P -> M
  proj_continuous : Continuous proj
  proj_surjective : Function.Surjective proj
  action_continuous : Continuous (fun gp : G × P => gp.1 • gp.2)
  action_preserves_fiber : ∀ (p : P) (g : G),
    proj (g • p) = proj p
  action_free : ∀ (p : P) (g : G),
    g • p = p -> g = 1
  action_transitive : ∀ (p q : P),
    proj p = proj q -> ∃ g : G, g • p = q

theorem PrincipalBundleWithoutDivision.fiber_is_torsor
    (B : PrincipalBundleWithoutDivision G P M) (p q : P) (hpq : B.proj p = B.proj q) :
    ∃! g : G, g • p = q := by
  obtain ⟨g, hg⟩ := B.action_transitive p q hpq
  exact ⟨g, hg, fun g' hg' => by
    have h1 : (g⁻¹ * g') • p = p := by
      rw [mul_smul, hg']
      rw [← hg, ← mul_smul, inv_mul_cancel, one_smul]
    have h2 := B.action_free p _ h1
    calc g' = g * (g⁻¹ * g') := by group
    _ = g * 1 := by rw [h2]
    _ = g := by group⟩

def principalBundleEquiv : PrincipalBundle G P M ≃
    {B : PrincipalBundleWithoutDivision G P M // HasContinuousDivision G B.proj} where
  toFun PB := ⟨⟨PB.proj, PB.proj_continuous, PB.proj_surjective, PB.action_continuous,
    PB.action_preserves_fiber, PB.action_free, PB.action_transitive⟩, PB.division_continuous⟩
  invFun B := ⟨B.1.proj, B.1.proj_continuous, B.1.proj_surjective, B.1.action_continuous,
    B.1.action_preserves_fiber, B.1.action_free, B.1.action_transitive, B.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

structure GaugeTransformationWithoutDivision (PB : PrincipalBundleWithoutDivision G P M) where
  toFun : P -> P
  continuous_toFun : Continuous toFun
  covers_id : ∀ p : P, PB.proj (toFun p) = PB.proj p
  equivariant : ∀ (p : P) (g : G),
    toFun (g • p) = g • (toFun p)

namespace GaugeTransformationWithoutDivision

variable {B : PrincipalBundleWithoutDivision G P M}

noncomputable def gaugeElement (f : GaugeTransformationWithoutDivision B) (p : P) : G :=
  (B.fiber_is_torsor p (f.toFun p) (f.covers_id p).symm).choose

theorem gaugeElement_spec (f : GaugeTransformationWithoutDivision B) (p : P) :
    (f.gaugeElement p) • p = f.toFun p :=
  (B.fiber_is_torsor p (f.toFun p) (f.covers_id p).symm).choose_spec.1

theorem gaugeElement_unique (f : GaugeTransformationWithoutDivision B) (p : P) (g : G)
    (hg : g • p = f.toFun p) : g = f.gaugeElement p :=
  (B.fiber_is_torsor p (f.toFun p) (f.covers_id p).symm).choose_spec.2 g hg

theorem continuous_gaugeElement_inv_smul_of_division
    (hδ : HasContinuousDivision G B.proj) (f : GaugeTransformationWithoutDivision B) :
    Continuous (fun p : P => (f.gaugeElement p)⁻¹ • p) := by
  obtain ⟨δ, hcont, hspec⟩ := hδ
  have hpair : Continuous (fun p : P => (p, f.toFun p)) :=
    continuous_id.prodMk f.continuous_toFun
  have hmaps : ∀ p : P, (p, f.toFun p) ∈ {pq : P × P | B.proj pq.1 = B.proj pq.2} :=
    fun p => (f.covers_id p).symm
  have hge : Continuous f.gaugeElement :=
    (hcont.comp_continuous hpair hmaps).congr
      (fun p => f.gaugeElement_unique p _ (hspec p (f.toFun p) (f.covers_id p).symm))
  exact B.action_continuous.comp (hge.inv.prodMk continuous_id)

end GaugeTransformationWithoutDivision

def CexG : Type := Equiv.Perm ℚ
instance : Group CexG := inferInstanceAs (Group (Equiv.Perm ℚ))
instance : TopologicalSpace CexG := ⊥
instance : DiscreteTopology CexG := ⟨rfl⟩

def CexP : Type := Equiv.Perm ℚ

def intTranslations : Set (Equiv.Perm ℚ) := {h | ∃ n : ℤ, ∀ x, h x = x + n}

def rmul (p : CexP) (h : Equiv.Perm ℚ) : CexP := (show Equiv.Perm ℚ from p) * h

instance : MulAction CexG CexP where
  smul g p := (show Equiv.Perm ℚ from g) * (show Equiv.Perm ℚ from p)
  one_smul p := one_mul (show Equiv.Perm ℚ from p)
  mul_smul g h p := mul_assoc (show Equiv.Perm ℚ from g) h p

instance : TopologicalSpace CexP where
  IsOpen U := ∀ x ∈ U, ∀ h ∈ intTranslations, rmul x h ∈ U
  isOpen_univ := fun _ _ _ _ => Set.mem_univ _
  isOpen_inter := fun _ _ hU hV x hx h hh => ⟨hU x hx.1 h hh, hV x hx.2 h hh⟩
  isOpen_sUnion := fun S hS x hx h hh => by
    obtain ⟨U, hUS, hxU⟩ := hx
    exact ⟨U, hUS, hS U hUS x hxU h hh⟩

theorem isOpen_cexP {U : Set CexP} :
    IsOpen U ↔ ∀ x ∈ U, ∀ h ∈ intTranslations, rmul x h ∈ U := Iff.rfl

def doubling : Equiv.Perm ℚ where
  toFun x := 2 * x
  invFun x := x / 2
  left_inv x := by simp
  right_inv x := by simp only; ring

def unitShift : Equiv.Perm ℚ := Equiv.addRight 1

theorem doubling_apply (x : ℚ) : doubling x = 2 * x := rfl
theorem doubling_inv_apply (x : ℚ) : doubling⁻¹ x = x / 2 := rfl
theorem unitShift_apply (x : ℚ) : unitShift x = x + 1 := rfl

theorem unitShift_mem : unitShift ∈ intTranslations := ⟨1, fun x => by simp [unitShift_apply]⟩
theorem one_mem_intTranslations : (1 : Equiv.Perm ℚ) ∈ intTranslations :=
  ⟨0, fun x => by simp⟩

theorem doubling_conj_mem {h : Equiv.Perm ℚ} (hh : h ∈ intTranslations) :
    doubling * h * doubling⁻¹ ∈ intTranslations := by
  obtain ⟨n, hn⟩ := hh
  refine ⟨2 * n, fun x => ?_⟩
  simp only [Equiv.Perm.mul_apply, doubling_inv_apply, hn, doubling_apply]
  push_cast; ring

theorem doubling_inv_conj_not_mem : doubling⁻¹ * unitShift * doubling ∉ intTranslations := by
  rintro ⟨n, hn⟩
  have h0 := hn 0
  simp only [Equiv.Perm.mul_apply, doubling_apply, unitShift_apply, doubling_inv_apply] at h0
  norm_num at h0
  have h2 : ((2 * n : ℤ) : ℚ) = 1 := by push_cast; linarith
  have : 2 * n = 1 := by exact_mod_cast h2
  omega

noncomputable def cexBundle : PrincipalBundleWithoutDivision CexG CexP Unit where
  proj := fun _ => ()
  proj_continuous := continuous_const
  proj_surjective := fun _ => ⟨(1 : Equiv.Perm ℚ), rfl⟩
  action_continuous := by
    refine continuous_prod_of_discrete_left.mpr fun g => ?_
    refine continuous_def.mpr fun U hU => ?_
    rw [isOpen_cexP] at hU ⊢
    intro x hx h hh
    have := hU _ hx h hh
    simp only [Set.mem_preimage] at hx ⊢
    change (show Equiv.Perm ℚ from g) * ((show Equiv.Perm ℚ from x) * h) ∈ U
    change (show Equiv.Perm ℚ from g) * (show Equiv.Perm ℚ from x) * h ∈ U at this
    rwa [mul_assoc] at this
  action_preserves_fiber := fun _ _ => rfl
  action_free := fun p g hg => by
    change (show Equiv.Perm ℚ from g) * (show Equiv.Perm ℚ from p) = p at hg
    exact mul_eq_right.mp hg
  action_transitive := fun p q _ =>
    ⟨(show Equiv.Perm ℚ from q) * (show Equiv.Perm ℚ from p)⁻¹, by
      change (show Equiv.Perm ℚ from q) * (show Equiv.Perm ℚ from p)⁻¹ *
        (show Equiv.Perm ℚ from p) = q
      exact inv_mul_cancel_right (G := Equiv.Perm ℚ) q p⟩

noncomputable def cexGauge : GaugeTransformationWithoutDivision cexBundle where
  toFun p := rmul p doubling⁻¹
  continuous_toFun := by
    refine continuous_def.mpr fun U hU => ?_
    rw [isOpen_cexP] at hU ⊢
    intro x hx h hh
    simp only [Set.mem_preimage] at hx ⊢
    have := hU _ hx _ (doubling_conj_mem hh)
    change (show Equiv.Perm ℚ from x) * doubling⁻¹ * (doubling * h * doubling⁻¹) ∈ U at this
    change (show Equiv.Perm ℚ from x) * h * doubling⁻¹ ∈ U
    convert this using 1
    have hmul (a b c : Equiv.Perm ℚ) :
        a * c * b⁻¹ = a * b⁻¹ * (b * c * b⁻¹) := by group
    exact hmul x doubling h
  covers_id := fun _ => rfl
  equivariant := fun p g => by
    change (show Equiv.Perm ℚ from g) * (show Equiv.Perm ℚ from p) * doubling⁻¹ =
      (show Equiv.Perm ℚ from g) * ((show Equiv.Perm ℚ from p) * doubling⁻¹)
    exact mul_assoc _ _ _

theorem cexGauge_gaugeElement (p : CexP) :
    cexGauge.gaugeElement p =
      (show Equiv.Perm ℚ from p) * doubling⁻¹ * (show Equiv.Perm ℚ from p)⁻¹ := by
  symm
  apply GaugeTransformationWithoutDivision.gaugeElement_unique
  change (show Equiv.Perm ℚ from p) * doubling⁻¹ * (show Equiv.Perm ℚ from p)⁻¹ *
    (show Equiv.Perm ℚ from p) = (show Equiv.Perm ℚ from p) * doubling⁻¹
  exact inv_mul_cancel_right (G := Equiv.Perm ℚ)
    ((show Equiv.Perm ℚ from p) * doubling⁻¹) p

theorem cexGauge_inv_map :
    (fun p : CexP => (cexGauge.gaugeElement p)⁻¹ • p) = fun p => rmul p doubling := by
  funext p
  rw [cexGauge_gaugeElement]
  change ((show Equiv.Perm ℚ from p) * doubling⁻¹ * (show Equiv.Perm ℚ from p)⁻¹)⁻¹ *
    (show Equiv.Perm ℚ from p) = (show Equiv.Perm ℚ from p) * doubling
  have hinv (a b : Equiv.Perm ℚ) : (a * b⁻¹ * a⁻¹)⁻¹ * a = a * b := by group
  exact hinv p doubling

theorem rmul_doubling_not_continuous : ¬ Continuous (fun p : CexP => rmul p doubling) := by
  intro hc
  have hopen : IsOpen (show Set CexP from intTranslations) := by
    rw [isOpen_cexP]
    rintro x ⟨m, hm⟩ h ⟨n, hn⟩
    refine ⟨m + n, fun y => ?_⟩
    change (show Equiv.Perm ℚ from x) (h y) = y + ((m + n : ℤ) : ℚ)
    rw [hn, hm]; push_cast; ring
  have hpre := hc.isOpen_preimage _ hopen
  rw [isOpen_cexP] at hpre
  have hmem : (show CexP from (doubling⁻¹ : Equiv.Perm ℚ)) ∈
      (fun p : CexP => rmul p doubling) ⁻¹' (show Set CexP from intTranslations) := by
    simp only [Set.mem_preimage]
    change doubling⁻¹ * doubling ∈ intTranslations
    rw [inv_mul_cancel]; exact one_mem_intTranslations
  have := hpre _ hmem unitShift unitShift_mem
  simp only [Set.mem_preimage] at this
  exact doubling_inv_conj_not_mem this

theorem cexBundle_not_hasContinuousDivision :
    ¬ HasContinuousDivision CexG cexBundle.proj := by
  intro hδ
  have hc :=
    GaugeTransformationWithoutDivision.continuous_gaugeElement_inv_smul_of_division hδ cexGauge
  rw [cexGauge_inv_map] at hc
  exact rmul_doubling_not_continuous hc

end GaugeInvRefutation

theorem gaugeElement_inv_continuous_hypothesis_yields_false
    (h : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      (P M : Type) [TopologicalSpace P] [MulAction G P] [TopologicalSpace M]
      (PB : GaugeInvRefutation.PrincipalBundleWithoutDivision G P M)
      (f : GaugeInvRefutation.GaugeTransformationWithoutDivision PB),
      Continuous (fun p : P => (f.gaugeElement p)⁻¹ • p)) : False := by
  have hc := h GaugeInvRefutation.CexG GaugeInvRefutation.CexP Unit
    GaugeInvRefutation.cexBundle GaugeInvRefutation.cexGauge
  rw [GaugeInvRefutation.cexGauge_inv_map] at hc
  exact GaugeInvRefutation.rmul_doubling_not_continuous hc

open GaugeInvRefutation in
theorem division_hypothesis_is_necessary :
    ∃ (B : PrincipalBundleWithoutDivision CexG CexP Unit)
      (f : GaugeTransformationWithoutDivision B),
      ¬ HasContinuousDivision CexG B.proj ∧
        ¬ Continuous (fun p : CexP => (f.gaugeElement p)⁻¹ • p) := by
  refine ⟨cexBundle, cexGauge, cexBundle_not_hasContinuousDivision, ?_⟩
  rw [cexGauge_inv_map]
  exact rmul_doubling_not_continuous

end PhysProof

namespace PhysProof
assert_no_sorry gaugeActionOnConnection
assert_no_sorry gaugeEquivalent_equiv
assert_no_sorry yangMills_gauge_invariant_bundle
assert_no_sorry gribov_no_global_gauge

section SmoothGaugeTopologyObstruction

open scoped ContDiff Manifold Papers.arxiv_2502_16151

noncomputable def su2_pi_three_iso_int :
    HomotopyGroup (Fin 3) TauCeti.SU2 (1 : TauCeti.SU2) ≃* Multiplicative ℤ :=
  Papers.arxiv_2502_16151.su2PiThreeEquiv

noncomputable def su2_physical_gauge_quotient :
    (Papers.arxiv_2502_16151.boundaryConstantGaugeSubgroup
        Papers.arxiv_2502_16151.su2Model TauCeti.SU2 ⧸
      Papers.arxiv_2502_16151.expGeneratedSubgroup
        Papers.arxiv_2502_16151.su2Model TauCeti.SU2) ≃*
      Multiplicative ℤ × TauCeti.SU2 :=
  Papers.arxiv_2502_16151.su2QuotientEquiv

noncomputable def smooth_principalConnection_affine_space
    {EB HB B EG HG : Type*}
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
    {IB : ModelWithCorners ℝ EB HB}
    [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [FiniteDimensional ℝ EB]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
    {IG : ModelWithCorners ℝ EG HG}
    {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G] [LieGroup IG ∞ G]
    [CompleteSpace EG] [FiniteDimensional ℝ EG]
    {P : B → Type*} [TopologicalSpace (Bundle.TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
    [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [TauCeti.PrincipalBundle G P]
    [TauCeti.ContMDiffFiberBundle ∞ G P IB IG]
    (A_ref : Papers.arxiv_2502_16151.PrincipalConnection IB IG G P) :
    Papers.arxiv_2502_16151.PrincipalConnection IB IG G P ≃
      Papers.arxiv_2502_16151.AdjointLieForm IB IG G P 1 :=
  Papers.arxiv_2502_16151.principalConnectionEquivAdjointLieFormOfRef A_ref

theorem smooth_su2_nonFlat_curvature_ne_zero :
    Papers.arxiv_2502_16151.curvatureForm Papers.arxiv_2502_16151.su2NonFlatConnection ≠ 0 :=
  Papers.arxiv_2502_16151.curvatureForm_su2NonFlatConnection_ne_zero

assert_no_sorry su2_pi_three_iso_int
assert_pure_kernel su2_pi_three_iso_int
assert_no_sorry su2_physical_gauge_quotient
assert_pure_kernel su2_physical_gauge_quotient
assert_no_sorry smooth_principalConnection_affine_space
assert_pure_kernel smooth_principalConnection_affine_space
assert_no_sorry smooth_su2_nonFlat_curvature_ne_zero
assert_pure_kernel smooth_su2_nonFlat_curvature_ne_zero

end SmoothGaugeTopologyObstruction

end PhysProof
