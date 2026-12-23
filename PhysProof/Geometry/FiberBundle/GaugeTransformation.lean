import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Quaternion
import TauCeti.Geometry.Manifold.Instances.ClosedBall.Inclusion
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

theorem legacy_connectionForm_subsingleton :
    Subsingleton (ConnectionForm G P M PB) where
  allEq ω₁ ω₂ := by
    apply ConnectionForm.ext'
    apply LieAlgValued1Form.ext'
    funext q v
    rw [ω₁.form_apply_basePoint_indep q v, ω₂.form_apply_basePoint_indep q v]
    have h1 := ω₁.reproduces_fundamental ⟨v.coords⟩ q
    have h2 := ω₂.reproduces_fundamental ⟨v.coords⟩ q
    simp only [fundamentalVectorField] at h1 h2
    rw [h1, h2]

theorem legacy_connectionForm_always_has_continuous_slice
    (τ : TopologicalSpace (ConnectionForm G P M PB)) :
    IsContinuousGaugeSlice τ (Set.univ : Set (ConnectionForm G P M PB)) := by
  have : Subsingleton (ConnectionForm G P M PB) := legacy_connectionForm_subsingleton
  refine ⟨fun ω => ⟨ω, ⟨Set.mem_univ ω, gaugeEquivalent_equiv.refl ω⟩,
    fun ω' _ => Subsingleton.elim ω' ω⟩,
    ⟨id, fun ω => ⟨Set.mem_univ ω, gaugeEquivalent_equiv.refl ω⟩, continuous_id⟩⟩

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

namespace GaugeInvRefutation

set_option genInjectivity false in
set_option genSizeOfSpec false in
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
assert_no_sorry legacy_connectionForm_subsingleton
assert_pure_kernel legacy_connectionForm_subsingleton
assert_no_sorry legacy_connectionForm_always_has_continuous_slice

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

section SingerGribov3D

noncomputable section

open Bundle Filter Manifold Metric Set TauCeti Papers.arxiv_2502_16151
open scoped ContDiff Manifold Papers.arxiv_2502_16151 Topology

private local instance instFactFinrankSpace3Gribov :
    Fact (Module.finrank ℝ Space3 = 3) := ⟨finrank_euclideanSpace_fin⟩

private local instance instCompactSpaceCompactSpace3Gribov :
    CompactSpace CompactSpace3 :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)

abbrev SmoothSU2Connection3 :=
  PrincipalConnection (𝓡∂ 3) su2Model TauCeti.SU2
    (Bundle.Trivial CompactSpace3 TauCeti.SU2)

abbrev PointedSU2GaugeGroup3 :=
  boundaryTrivialGaugeSubgroup su2Model TauCeti.SU2

def su2FlatConnection3 : SmoothSU2Connection3 :=
  trivialBundleFlatConnection (𝓡∂ 3) su2Model TauCeti.SU2

private local instance instNonemptySmoothSU2Connection3 :
    Nonempty SmoothSU2Connection3 := ⟨su2FlatConnection3⟩

private theorem contMDiff_unitSection3 :
    ContMDiff (𝓡∂ 3) ((𝓡∂ 3).prod su2Model) ∞
      (fun b : CompactSpace3 =>
        ManifoldTotalSpace.homeomorph TauCeti.SU2
          (Bundle.Trivial CompactSpace3 TauCeti.SU2) ⟨b, (1 : TauCeti.SU2)⟩) :=
  (contMDiff_trivialBundleUnitSection (B := CompactSpace3) (𝓡∂ 3) su2Model TauCeti.SU2).congr
    fun b => trivialBundleUnitSection_apply (𝓡∂ 3) su2Model TauCeti.SU2 b

noncomputable def su2GaugeEquiv3 :
    SmoothGaugeGroup (𝓡∂ 3) su2Model TauCeti.SU2
      (Bundle.Trivial CompactSpace3 TauCeti.SU2) ≃*
    C^∞⟮𝓡∂ 3, CompactSpace3; su2Model, TauCeti.SU2⟯ :=
  smoothGaugeGroupMulEquivOfSection (𝓡∂ 3) su2Model TauCeti.SU2
    (Bundle.Trivial CompactSpace3 TauCeti.SU2) (fun _ => (1 : TauCeti.SU2))
    contMDiff_unitSection3

noncomputable def pointedGaugeAct (g : PointedSU2GaugeGroup3)
    (A : SmoothSU2Connection3) : SmoothSU2Connection3 :=
  su2GaugeEquiv3.symm g.1 • A

theorem pointedGaugeAct_one (A : SmoothSU2Connection3) :
    pointedGaugeAct 1 A = A := by
  unfold pointedGaugeAct
  have h1 : (1 : PointedSU2GaugeGroup3).1 = 1 := rfl
  rw [h1, map_one, one_smul]

theorem pointedGaugeAct_mul (g₁ g₂ : PointedSU2GaugeGroup3)
    (A : SmoothSU2Connection3) :
    pointedGaugeAct (g₁ * g₂) A = pointedGaugeAct g₁ (pointedGaugeAct g₂ A) := by
  unfold pointedGaugeAct
  have hm : (g₁ * g₂).1 = g₁.1 * g₂.1 := rfl
  rw [hm, map_mul, mul_smul]

def SmoothGaugeEquivalent (A₁ A₂ : SmoothSU2Connection3) : Prop :=
  ∃ g : PointedSU2GaugeGroup3, pointedGaugeAct g A₁ = A₂

theorem smoothGaugeEquivalent_equiv : Equivalence SmoothGaugeEquivalent where
  refl A := ⟨1, pointedGaugeAct_one A⟩
  symm := fun ⟨g, hg⟩ => ⟨g⁻¹, by rw [← hg, ← pointedGaugeAct_mul, inv_mul_cancel, pointedGaugeAct_one]⟩
  trans := fun ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ => ⟨g₂ * g₁, by rw [pointedGaugeAct_mul, hg₁, hg₂]⟩

def IsSmoothGaugeSlice (S : Set SmoothSU2Connection3) : Prop :=
  ∀ A : SmoothSU2Connection3, ∃! A', A' ∈ S ∧ SmoothGaugeEquivalent A A'

def IsContinuousSmoothGaugeSlice
    (τ : TopologicalSpace SmoothSU2Connection3)
    (S : Set SmoothSU2Connection3) : Prop :=
  IsSmoothGaugeSlice S ∧
  ∃ (sec : SmoothSU2Connection3 → SmoothSU2Connection3),
    (∀ A, sec A ∈ S ∧ SmoothGaugeEquivalent A (sec A)) ∧
    @Continuous _ _ τ τ sec

noncomputable def su2Winding : PointedSU2GaugeGroup3 →* Multiplicative ℤ :=
  su2PiThreeEquiv.toMonoidHom.comp (boundaryTrivialToPiThree su2Model TauCeti.SU2)

noncomputable def su2ToUnitary : TauCeti.SU2 ≃ₜ* unitary (Quaternion ℝ) :=
  Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup.symm

noncomputable def su2ToUnits : TauCeti.SU2 →* (Quaternion ℝ)ˣ :=
  (Unitary.toUnits (R := Quaternion ℝ)).comp su2ToUnitary.toMulEquiv.toMonoidHom

noncomputable def su2ToQuat (u : TauCeti.SU2) : Quaternion ℝ :=
  (su2ToUnits u : Quaternion ℝ)

theorem su2ToQuat_eq_val (u : TauCeti.SU2) :
    su2ToQuat u = (su2ToUnitary u : Quaternion ℝ) := rfl

theorem su2ToQuat_one : su2ToQuat 1 = 1 := by
  simp [su2ToQuat, map_one]

theorem su2ToQuat_mul (u v : TauCeti.SU2) :
    su2ToQuat (u * v) = su2ToQuat u * su2ToQuat v := by
  simp [su2ToQuat, map_mul]

theorem norm_su2ToQuat (u : TauCeti.SU2) : ‖su2ToQuat u‖ = 1 := by
  rw [su2ToQuat_eq_val]
  have hm := (Quaternion.mem_unitary_iff_mem_sphere_zero_one (su2ToUnitary u : Quaternion ℝ)).mp
    (su2ToUnitary u).property
  exact mem_sphere_zero_iff_norm.mp hm

theorem su2ToQuat_injective : Function.Injective su2ToQuat := by
  intro u v h
  apply su2ToUnitary.injective
  exact Subtype.ext h

theorem continuous_su2ToQuat : Continuous su2ToQuat :=
  continuous_subtypeVal.comp su2ToUnitary.continuous

private theorem contMDiff_su2ToUnitary :
    ContMDiff su2Model su2Model ∞ (su2ToUnitary : TauCeti.SU2 → unitary (Quaternion ℝ)) :=
  (su2ToUnitary.toHomeomorph.pullbackDiffeomorph (I := su2Model) (n := ∞)).contMDiff

theorem contMDiff_su2ToUnits :
    ContMDiff su2Model 𝓘(ℝ, Quaternion ℝ) ∞ (su2ToUnits : TauCeti.SU2 → (Quaternion ℝ)ˣ) :=
  (Unitary.contMDiff_toUnits (R := Quaternion ℝ)).comp contMDiff_su2ToUnitary

theorem contMDiff_su2ToQuat :
    ContMDiff su2Model 𝓘(ℝ, Quaternion ℝ) ∞ su2ToQuat :=
  (Unitary.contMDiff_val (R := Quaternion ℝ)).comp contMDiff_su2ToUnitary

theorem su2Winding_eq_of_quat_dist_lt_two (g₁ g₂ : PointedSU2GaugeGroup3)
    (hdist : ∀ x : CompactSpace3, ‖su2ToQuat (g₁.1 x) - su2ToQuat (g₂.1 x)‖ < 2) :
    su2Winding g₁ = su2Winding g₂ := by
  let qFun : unitInterval × CompactSpace3 → Quaternion ℝ := fun p =>
    (1 - (p.1 : ℝ)) • su2ToQuat (g₁.1 p.2) + (p.1 : ℝ) • su2ToQuat (g₂.1 p.2)
  have hq_cont : Continuous qFun :=
    ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).smul
      (continuous_su2ToQuat.comp (g₁.1.contMDiff.continuous.comp continuous_snd))).add
      ((continuous_subtypeVal.comp continuous_fst).smul
        (continuous_su2ToQuat.comp (g₂.1.contMDiff.continuous.comp continuous_snd)))
  have hq_norm_pos : ∀ p : unitInterval × CompactSpace3, 0 < ‖qFun p‖ := by
    rintro ⟨t, x⟩
    have ht0 : (0 : ℝ) ≤ t := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have h1 : ‖su2ToQuat (g₁.1 x)‖ = 1 := norm_su2ToQuat (g₁.1 x)
    have h2 : ‖su2ToQuat (g₂.1 x)‖ = 1 := norm_su2ToQuat (g₂.1 x)
    have hd : ‖su2ToQuat (g₁.1 x) - su2ToQuat (g₂.1 x)‖ < 2 := hdist x
    rcases le_total (t : ℝ) (1 / 2) with hle | hge
    · have heq : qFun (t, x) = su2ToQuat (g₁.1 x) - (t : ℝ) • (su2ToQuat (g₁.1 x) - su2ToQuat (g₂.1 x)) := by
        dsimp only [qFun]; module
      rw [heq]
      have htri := norm_sub_norm_le (su2ToQuat (g₁.1 x))
        ((t : ℝ) • (su2ToQuat (g₁.1 x) - su2ToQuat (g₂.1 x)))
      rw [h1, norm_smul, Real.norm_of_nonneg ht0] at htri
      have hlt : (t : ℝ) * ‖su2ToQuat (g₁.1 x) - su2ToQuat (g₂.1 x)‖ < 1 := by
        calc (t : ℝ) * ‖su2ToQuat (g₁.1 x) - su2ToQuat (g₂.1 x)‖
            ≤ (1 / 2) * ‖su2ToQuat (g₁.1 x) - su2ToQuat (g₂.1 x)‖ :=
              mul_le_mul_of_nonneg_right hle (norm_nonneg _)
          _ < (1 / 2) * 2 := by linarith
          _ = 1 := by norm_num
      linarith
    · have heq : qFun (t, x) = su2ToQuat (g₂.1 x) - (-((1 - (t : ℝ)) • (su2ToQuat (g₁.1 x) - su2ToQuat (g₂.1 x)))) := by
        dsimp only [qFun]; module
      rw [heq]
      have htri := norm_sub_norm_le (su2ToQuat (g₂.1 x))
        (-((1 - (t : ℝ)) • (su2ToQuat (g₁.1 x) - su2ToQuat (g₂.1 x))))
      rw [h2, norm_neg, norm_smul, Real.norm_of_nonneg (by linarith)] at htri
      have hlt : (1 - (t : ℝ)) * ‖su2ToQuat (g₁.1 x) - su2ToQuat (g₂.1 x)‖ < 1 := by
        calc (1 - (t : ℝ)) * ‖su2ToQuat (g₁.1 x) - su2ToQuat (g₂.1 x)‖
            ≤ (1 / 2) * ‖su2ToQuat (g₁.1 x) - su2ToQuat (g₂.1 x)‖ :=
              mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
          _ < (1 / 2) * 2 := by linarith
          _ = 1 := by norm_num
      linarith
  let unitFun : unitInterval × CompactSpace3 → sphere (0 : Quaternion ℝ) 1 := fun p =>
    ⟨‖qFun p‖⁻¹ • qFun p, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (hq_norm_pos p).ne']⟩
  have hunit_cont : Continuous unitFun :=
    ((hq_cont.norm.inv₀ fun p => (hq_norm_pos p).ne').smul hq_cont).subtype_mk _
  let Hfun : unitInterval × CompactSpace3 → TauCeti.SU2 := fun p =>
    su2ToUnitary.symm (Quaternion.unitaryHomeomorphSphere.symm (unitFun p))
  have hH_cont : Continuous Hfun :=
    su2ToUnitary.symm.continuous.comp
      (Quaternion.unitaryHomeomorphSphere.symm.continuous.comp hunit_cont)
  have hH_val : ∀ p : unitInterval × CompactSpace3, su2ToQuat (Hfun p) = ‖qFun p‖⁻¹ • qFun p := fun p => by
    rw [su2ToQuat_eq_val]
    simp only [Hfun, ContinuousMulEquiv.apply_symm_apply]
    exact Quaternion.coe_unitaryHomeomorphSphere_symm_apply (unitFun p)
  have hH0 : ∀ x : CompactSpace3, Hfun (0, x) = g₁.1 x := fun x => by
    apply su2ToQuat_injective
    rw [hH_val]
    have hq0 : qFun (0, x) = su2ToQuat (g₁.1 x) := by simp [qFun]
    rw [hq0, norm_su2ToQuat, inv_one, one_smul]
  have hH1 : ∀ x : CompactSpace3, Hfun (1, x) = g₂.1 x := fun x => by
    apply su2ToQuat_injective
    rw [hH_val]
    have hq1 : qFun (1, x) = su2ToQuat (g₂.1 x) := by simp [qFun]
    rw [hq1, norm_su2ToQuat, inv_one, one_smul]
  have hHbdy : ∀ (t : unitInterval) (x : CompactSpace3), ‖(x : Space3)‖ = 1 → Hfun (t, x) = 1 := fun t x hx => by
    apply su2ToQuat_injective
    rw [hH_val, su2ToQuat_one]
    have hg1 : g₁.1 x = 1 := (mem_boundaryTrivialGaugeSubgroup_iff su2Model TauCeti.SU2 g₁.1).mp g₁.2 x hx
    have hg2 : g₂.1 x = 1 := (mem_boundaryTrivialGaugeSubgroup_iff su2Model TauCeti.SU2 g₂.1).mp g₂.2 x hx
    have hqb : qFun (t, x) = 1 := by
      dsimp only [qFun]
      rw [hg1, hg2, su2ToQuat_one, ← add_smul, sub_add_cancel, one_smul]
    rw [hqb, norm_one, inv_one, one_smul]
  have hgen : GenLoop.Homotopic (boundaryTrivialToGenLoop su2Model TauCeti.SU2 g₁)
      (boundaryTrivialToGenLoop su2Model TauCeti.SU2 g₂) := by
    refine ⟨⟨⟨⟨fun p => Hfun (p.1, ballOfCube p.2),
      hH_cont.comp (continuous_fst.prodMk (ballOfCube.continuous.comp continuous_snd))⟩,
      fun y => hH0 (ballOfCube y), fun y => hH1 (ballOfCube y)⟩,
      fun t y hy => ?_⟩⟩
    have hnorm : ‖(ballOfCube y : Space3)‖ = 1 := (norm_ballOfCube_eq_one_iff y).mpr hy
    change Hfun (t, ballOfCube y) = g₁.1 (ballOfCube y)
    rw [hHbdy t (ballOfCube y) hnorm,
      (mem_boundaryTrivialGaugeSubgroup_iff su2Model TauCeti.SU2 g₁.1).mp g₁.2 _ hnorm]
  have hpi : boundaryTrivialToPiThree su2Model TauCeti.SU2 g₁ =
      boundaryTrivialToPiThree su2Model TauCeti.SU2 g₂ := by
    rw [boundaryTrivialToPiThree_apply, boundaryTrivialToPiThree_apply]
    exact Quotient.sound hgen
  exact congrArg su2PiThreeEquiv hpi

noncomputable def baseForm3 (A : SmoothSU2Connection3) :
    SmoothForm (𝓡∂ 3) CompactSpace3 (AdjointLieFiber su2Model TauCeti.SU2) 1 :=
  SmoothForm.mpullback
    (trivialBundleUnitSection (B := CompactSpace3) (𝓡∂ 3) su2Model TauCeti.SU2)
    (contMDiff_trivialBundleUnitSection (B := CompactSpace3) (𝓡∂ 3) su2Model TauCeti.SU2)
    A.toForm

noncomputable def connFormMap (A : SmoothSU2Connection3) (x : CompactSpace3) (v : Space3) :
    AdjointLieFiber su2Model TauCeti.SU2 :=
  (baseForm3 A).1 x ![(TauCeti.subtypeValClosedBallTangentEquiv (n := 3) x).symm v]

private theorem fin1_eq_update {α : Type*} (a b : α) :
    ![b] = Function.update ![a] 0 b := by
  funext i; fin_cases i; rfl

private theorem continuous_det_fin3 :
    Continuous (fun A : Matrix (Fin 3) (Fin 3) ℝ => A.det) := by
  have hfun : (fun A : Matrix (Fin 3) (Fin 3) ℝ => A.det) = fun A =>
      A 0 0 * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1 - A 0 1 * A 1 0 * A 2 2 +
      A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 1 0 * A 2 1 - A 0 2 * A 1 1 * A 2 0 :=
    funext Matrix.det_fin_three
  rw [hfun]
  have e : ∀ i j : Fin 3, Continuous (fun A : Matrix (Fin 3) (Fin 3) ℝ => A i j) :=
    fun i j => (continuous_apply j).comp (continuous_apply i)
  exact (((((((e 0 0).mul (e 1 1)).mul (e 2 2)).sub (((e 0 0).mul (e 1 2)).mul (e 2 1))).sub
    (((e 0 1).mul (e 1 0)).mul (e 2 2))).add (((e 0 1).mul (e 1 2)).mul (e 2 0))).add
    (((e 0 2).mul (e 1 0)).mul (e 2 1))).sub (((e 0 2).mul (e 1 1)).mul (e 2 0))

private theorem continuous_connFormMap (A : SmoothSU2Connection3) (v : Space3) :
    Continuous (fun x : CompactSpace3 => connFormMap A x v) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  let e := trivializationAt Space3 (TangentSpace (𝓡∂ 3)) x₀
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  let basis := EuclideanSpace.basisFun (Fin 3) ℝ
  let M : CompactSpace3 → Matrix (Fin 3) (Fin 3) ℝ := fun y i j =>
    ((mfderiv (𝓡∂ 3) 𝓘(ℝ, Space3) Subtype.val y (e.symmL ℝ y (basis j)) : Space3).ofLp i)
  have hframe_cont (j : Fin 3) : ContinuousAt
      (fun y : CompactSpace3 => (⟨y, e.symmL ℝ y (basis j)⟩ : TangentBundle (𝓡∂ 3) CompactSpace3)) x₀ :=
    ((e.continuousOn_symm.continuousAt ((e.open_baseSet.prod isOpen_univ).mem_nhds
      ⟨hx₀, mem_univ _⟩)).comp (continuous_id.prodMk
        (continuous_const : Continuous fun _ : CompactSpace3 => basis j)).continuousAt).congr
      (by
        filter_upwards [e.open_baseSet.mem_nhds hx₀] with y hy
        simp [e.symmL_apply hy, e.mk_symm hy])
  have hM_cont : ContinuousAt M x₀ := by
    change ContinuousAt (fun y (i j : Fin 3) => M y i j) x₀
    rw [continuousAt_pi]
    intro i
    rw [continuousAt_pi]
    intro j
    have htan : ContinuousAt (fun y : CompactSpace3 =>
        (mfderiv (𝓡∂ 3) 𝓘(ℝ, Space3) Subtype.val y (e.symmL ℝ y (basis j)) : Space3)) x₀ :=
      (((contMDiff_snd_tangentBundle_modelSpace (E := Space3) (I := 𝓘(ℝ, Space3))
        (n := 0)).continuous.comp ((TauCeti.contMDiff_subtypeVal_closedBall (n := 3)
        (k := 1)).contMDiff_tangentMap (m := 0) (by simp)).continuous).continuousAt.comp
        (hframe_cont j)).congr (Filter.Eventually.of_forall fun _ => rfl)
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.comp htan)
  have hM_lin : ∀ y ∈ e.baseSet, ∀ w : Space3,
      (mfderiv (𝓡∂ 3) 𝓘(ℝ, Space3) Subtype.val y (e.symmL ℝ y w) : Space3) =
        WithLp.toLp 2 (Matrix.mulVec (M y) w.ofLp) := by
    intro y _ w
    let fv : Fin 3 → Space3 := fun j =>
      (mfderiv (𝓡∂ 3) 𝓘(ℝ, Space3) Subtype.val y (e.symmL ℝ y (basis j)) : Space3)
    have hw : w = ∑ j : Fin 3, w.ofLp j • basis j := by
      simpa [basis, EuclideanSpace.basisFun_repr] using (basis.sum_repr w).symm
    have hsum : (mfderiv (𝓡∂ 3) 𝓘(ℝ, Space3) Subtype.val y (e.symmL ℝ y w) : Space3) =
        ∑ j : Fin 3, w.ofLp j • fv j := by
      conv_lhs => rw [hw]
      rw [map_sum, map_sum]
      change (∑ j : Fin 3,
        (mfderiv (𝓡∂ 3) 𝓘(ℝ, Space3) Subtype.val y (e.symmL ℝ y (w.ofLp j • basis j)) : Space3)) = _
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, map_smul]; rfl
    rw [hsum]
    apply PiLp.ext
    intro i
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, M, fv]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hM_det_ne : ∀ y ∈ e.baseSet, (M y).det ≠ 0 := by
    intro y hy hdet
    have hker : ∃ c : Fin 3 → ℝ, c ≠ 0 ∧ Matrix.mulVec (M y) c = 0 :=
      Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    obtain ⟨c, hc0, hMc⟩ := hker
    let w : Space3 := WithLp.toLp 2 c
    have hw_eq : (mfderiv (𝓡∂ 3) 𝓘(ℝ, Space3) Subtype.val y (e.symmL ℝ y w) : Space3) = 0 := by
      rw [hM_lin y hy w]
      change WithLp.toLp 2 (Matrix.mulVec (M y) c) = 0
      rw [hMc]
      rfl
    have hinj := TauCeti.injective_mfderiv_subtypeVal_closedBall (n := 3) y
    have hsymm0 : e.symmL ℝ y w = 0 := hinj (by rw [hw_eq, map_zero])
    have hw0 : w = 0 := by
      have h1 := congrArg (e.continuousLinearMapAt ℝ y) hsymm0
      rw [e.continuousLinearMapAt_symmL hy, map_zero] at h1
      exact h1
    exact hc0 (funext fun i => congrFun (congrArg WithLp.ofLp hw0) i)
  let cMap : CompactSpace3 → Fin 3 → ℝ := fun y =>
    ((M y).det)⁻¹ • Matrix.mulVec (M y).adjugate v.ofLp
  have hc_cont : ContinuousAt cMap x₀ := by
    have hdet_cont : ContinuousAt (fun y => (M y).det) x₀ :=
      continuous_det_fin3.continuousAt.comp hM_cont
    have hadj_cont : ContinuousAt (fun y => (M y).adjugate) x₀ := by
      change ContinuousAt (fun y (i j : Fin 3) => (M y).adjugate i j) x₀
      rw [continuousAt_pi]
      intro i
      rw [continuousAt_pi]
      intro j
      have hpoly : Continuous (fun A : Matrix (Fin 3) (Fin 3) ℝ => A.adjugate i j) := by
        simp only [Matrix.adjugate_apply]
        exact continuous_det_fin3.comp (continuous_pi fun a => continuous_pi fun b => by
          by_cases h : a = j
          · subst h; simp only [Matrix.updateRow_self]; exact continuous_const
          · simp only [Matrix.updateRow_ne h]; exact (continuous_apply b).comp (continuous_apply a))
      exact hpoly.continuousAt.comp hM_cont
    have hmv_cont : ContinuousAt (fun y => Matrix.mulVec (M y).adjugate v.ofLp) x₀ := by
      rw [continuousAt_pi]
      intro i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      have ht : ∀ j : Fin 3, ContinuousAt (fun y => (M y).adjugate i j * v.ofLp j) x₀ := fun j =>
        (((continuous_apply j).comp (continuous_apply i)).continuousAt.comp hadj_cont).mul
          continuousAt_const
      exact ((ht 0).add (ht 1)).add (ht 2)
    exact (hdet_cont.inv₀ (hM_det_ne x₀ hx₀)).smul hmv_cont
  have heval_eq : ∀ᶠ y in 𝓝 x₀,
      connFormMap A y v = ∑ j : Fin 3, cMap y j • (baseForm3 A).1 y ![e.symmL ℝ y (basis j)] := by
    filter_upwards [e.open_baseSet.mem_nhds hx₀] with y hy
    have hvec : (TauCeti.subtypeValClosedBallTangentEquiv (n := 3) y).symm v =
        ∑ j : Fin 3, cMap y j • e.symmL ℝ y (basis j) := by
      apply TauCeti.injective_mfderiv_subtypeVal_closedBall (n := 3) y
      rw [TauCeti.mfderiv_subtypeVal_closedBall_symm_apply]
      let w : Space3 := WithLp.toLp 2 (cMap y)
      have hsum : ∑ j : Fin 3, cMap y j • e.symmL ℝ y (basis j) = e.symmL ℝ y w := by
        have hw : w = ∑ j : Fin 3, cMap y j • basis j := by
          simpa [basis, w, EuclideanSpace.basisFun_repr] using (basis.sum_repr w).symm
        conv_rhs => rw [hw]
        rw [map_sum]
        exact Finset.sum_congr rfl fun j _ => (map_smul _ _ _).symm
      rw [hsum]
      change (v : Space3) = (mfderiv (𝓡∂ 3) 𝓘(ℝ, Space3) Subtype.val y (e.symmL ℝ y w) : Space3)
      rw [hM_lin y hy w]
      have hMc : Matrix.mulVec (M y) w.ofLp = v.ofLp := by
        change Matrix.mulVec (M y) (((M y).det)⁻¹ • Matrix.mulVec (M y).adjugate v.ofLp) = v.ofLp
        rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
          Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ (hM_det_ne y hy),
          one_smul]
      rw [hMc]
    unfold connFormMap
    rw [hvec]
    let L : TangentSpace (𝓡∂ 3) y →ₗ[ℝ] AdjointLieFiber su2Model TauCeti.SU2 :=
      { toFun := fun u => (baseForm3 A).1 y ![u]
        map_add' := fun u₁ u₂ => by
          rw [fin1_eq_update (0 : TangentSpace (𝓡∂ 3) y) (u₁ + u₂),
            ((baseForm3 A).1 y).map_update_add,
            ← fin1_eq_update (0 : TangentSpace (𝓡∂ 3) y) u₁,
            ← fin1_eq_update (0 : TangentSpace (𝓡∂ 3) y) u₂]
        map_smul' := fun r u => by
          rw [fin1_eq_update (0 : TangentSpace (𝓡∂ 3) y) (r • u),
            ((baseForm3 A).1 y).map_update_smul,
            ← fin1_eq_update (0 : TangentSpace (𝓡∂ 3) y) u]; rfl }
    change L (∑ j : Fin 3, cMap y j • e.symmL ℝ y (basis j)) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => map_smul L _ _
  refine ContinuousAt.congr ?_ (heval_eq.mono fun _ h => h.symm)
  have hterm : ∀ j : Fin 3, ContinuousAt (fun y : CompactSpace3 =>
      cMap y j • (baseForm3 A).1 y ![e.symmL ℝ y (basis j)]) x₀ := fun j => by
    have hfj : ContinuousAt (fun y : CompactSpace3 =>
        (baseForm3 A).1 y ![e.symmL ℝ y (basis j)]) x₀ :=
      ((TauCeti.isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.mp
        (baseForm3 A).isSmoothForm) x₀ ![basis j]).continuousAt.congr
        (Filter.Eventually.of_forall fun y => by
          dsimp only; congr 1; funext k; fin_cases k; rfl)
    exact ((continuous_apply j).continuousAt.comp hc_cont).smul hfj
  simp_rw [Fin.sum_univ_three]
  exact ((hterm 0).add (hterm 1)).add (hterm 2)

noncomputable def connToC0 (A : SmoothSU2Connection3) :
    Fin 3 → C(CompactSpace3, AdjointLieFiber su2Model TauCeti.SU2) :=
  fun i => ⟨fun x => connFormMap A x (EuclideanSpace.single i 1),
    continuous_connFormMap A (EuclideanSpace.single i 1)⟩

@[instance_reducible]
def c0ConnectionTopology : TopologicalSpace SmoothSU2Connection3 :=
  TopologicalSpace.induced connToC0 inferInstance

theorem connFormMap_vadd (η : HorizontalAdForm (IB := 𝓡∂ 3) (IG := su2Model)
      (G := TauCeti.SU2) (P := Bundle.Trivial CompactSpace3 TauCeti.SU2) 1)
    (A : SmoothSU2Connection3) (x : CompactSpace3) (v : Space3) :
    connFormMap (η +ᵥ A) x v = connFormMap A x v +
      (SmoothForm.mpullback
        (trivialBundleUnitSection (B := CompactSpace3) (𝓡∂ 3) su2Model TauCeti.SU2)
        (contMDiff_trivialBundleUnitSection (B := CompactSpace3) (𝓡∂ 3) su2Model TauCeti.SU2)
        η.1).1 x ![(TauCeti.subtypeValClosedBallTangentEquiv (n := 3) x).symm v] := by
  unfold connFormMap baseForm3
  rw [vadd_connection_toForm, map_add]
  rfl

theorem connFormMap_smul_vadd (r : ℝ)
    (η : HorizontalAdForm (IB := 𝓡∂ 3) (IG := su2Model)
      (G := TauCeti.SU2) (P := Bundle.Trivial CompactSpace3 TauCeti.SU2) 1)
    (A : SmoothSU2Connection3) (x : CompactSpace3) (v : Space3) :
    connFormMap ((r • η) +ᵥ A) x v = connFormMap A x v +
      r • (connFormMap (η +ᵥ A) x v - connFormMap A x v) := by
  rw [connFormMap_vadd (r • η) A, connFormMap_vadd η A, add_sub_cancel_left]
  congr 1

private theorem vadd_zero_smul_conn
    (η : HorizontalAdForm (IB := 𝓡∂ 3) (IG := su2Model)
      (G := TauCeti.SU2) (P := Bundle.Trivial CompactSpace3 TauCeti.SU2) 1)
    (A : SmoothSU2Connection3) :
    ((0 : ℝ) • η) +ᵥ A = A :=
  PrincipalConnection.ext <| Subtype.ext <| funext fun x => ContinuousAlternatingMap.ext fun v => by
    change A.toForm.1 x v + (0 : ℝ) • η.1.1 x v = A.toForm.1 x v
    rw [zero_smul, add_zero]

private theorem vadd_one_smul_vsub_conn (A₀ A₁ : SmoothSU2Connection3) :
    ((1 : ℝ) • (A₁ -ᵥ A₀)) +ᵥ A₀ = A₁ :=
  PrincipalConnection.ext <| Subtype.ext <| funext fun x => ContinuousAlternatingMap.ext fun v => by
    change A₀.toForm.1 x v + (1 : ℝ) • (A₁.toForm.1 x v - A₀.toForm.1 x v) = A₁.toForm.1 x v
    rw [one_smul, add_sub_cancel]

private theorem vsub_vadd_conn (A₀ A₁ : SmoothSU2Connection3) :
    (A₁ -ᵥ A₀) +ᵥ A₀ = A₁ :=
  PrincipalConnection.ext <| Subtype.ext <| funext fun x => ContinuousAlternatingMap.ext fun v => by
    change A₀.toForm.1 x v + (A₁.toForm.1 x v - A₀.toForm.1 x v) = A₁.toForm.1 x v
    exact add_sub_cancel _ _

theorem continuous_affineLine_c0 (A₀ A₁ : SmoothSU2Connection3) :
    @Continuous ℝ SmoothSU2Connection3 inferInstance c0ConnectionTopology
      (fun t : ℝ => ((t • (A₁ -ᵥ A₀)) +ᵥ A₀)) := by
  let _ : TopologicalSpace SmoothSU2Connection3 := c0ConnectionTopology
  rw [continuous_induced_rng]
  rw [continuous_pi_iff]
  intro i
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have hvsub : (A₁ -ᵥ A₀) +ᵥ A₀ = A₁ := vsub_vadd_conn A₀ A₁
  have hfn : (fun p : ℝ × CompactSpace3 =>
        connToC0 ((p.1 • (A₁ -ᵥ A₀)) +ᵥ A₀) i p.2) =
      fun p : ℝ × CompactSpace3 =>
        connFormMap A₀ p.2 (EuclideanSpace.single i 1) +
          p.1 • (connFormMap A₁ p.2 (EuclideanSpace.single i 1) -
            connFormMap A₀ p.2 (EuclideanSpace.single i 1)) := by
    funext p
    change connFormMap ((p.1 • (A₁ -ᵥ A₀)) +ᵥ A₀) p.2 (EuclideanSpace.single i 1) = _
    rw [connFormMap_smul_vadd, hvsub]
  change Continuous (fun p : ℝ × CompactSpace3 => connToC0 ((p.1 • (A₁ -ᵥ A₀)) +ᵥ A₀) i p.2)
  rw [hfn]
  have hc0 : Continuous (fun p : ℝ × CompactSpace3 =>
      connFormMap A₀ p.2 (EuclideanSpace.single i 1)) :=
    (continuous_connFormMap A₀ (EuclideanSpace.single i 1)).comp continuous_snd
  have hc1 : Continuous (fun p : ℝ × CompactSpace3 =>
      connFormMap A₁ p.2 (EuclideanSpace.single i 1)) :=
    (continuous_connFormMap A₁ (EuclideanSpace.single i 1)).comp continuous_snd
  exact hc0.add (continuous_fst.smul (hc1.sub hc0))

theorem connectedSpace_c0ConnectionTopology :
    @ConnectedSpace SmoothSU2Connection3 c0ConnectionTopology := by
  let _ : TopologicalSpace SmoothSU2Connection3 := c0ConnectionTopology
  have hjoined : ∀ A : SmoothSU2Connection3, Joined su2FlatConnection3 A := fun A => by
    refine ⟨⟨⟨fun t : unitInterval => (((t : ℝ) • (A -ᵥ su2FlatConnection3)) +ᵥ su2FlatConnection3),
      (continuous_affineLine_c0 su2FlatConnection3 A).comp continuous_subtypeVal⟩, ?_, ?_⟩⟩
    · exact vadd_zero_smul_conn (A -ᵥ su2FlatConnection3) su2FlatConnection3
    · exact vadd_one_smul_vsub_conn su2FlatConnection3 A
  have : PathConnectedSpace SmoothSU2Connection3 :=
    ⟨⟨su2FlatConnection3⟩, fun x y => (hjoined x).symm.trans (hjoined y)⟩
  infer_instance

def GribovAdmissibleTopology (τ : TopologicalSpace SmoothSU2Connection3) : Prop :=
  @ConnectedSpace SmoothSU2Connection3 τ ∧ τ ≤ c0ConnectionTopology

theorem gribovAdmissibleTopology_c0 :
    GribovAdmissibleTopology c0ConnectionTopology :=
  ⟨connectedSpace_c0ConnectionTopology, le_rfl⟩

theorem gribovAdmissibleTopology_inhabited :
    ∃ τ : TopologicalSpace SmoothSU2Connection3, GribovAdmissibleTopology τ :=
  ⟨c0ConnectionTopology, gribovAdmissibleTopology_c0⟩

private def dSu2ToUnits :
    AdjointLieFiber su2Model TauCeti.SU2 →L[ℝ] Quaternion ℝ :=
  (mfderiv su2Model 𝓘(ℝ, Quaternion ℝ) (su2ToUnits : TauCeti.SU2 → (Quaternion ℝ)ˣ) 1).comp
    (AdjointLieFiber.toModelEquiv su2Model TauCeti.SU2).toContinuousLinearMap

private def dSu2ToUnitsNorm : ℝ := ‖dSu2ToUnits‖

private theorem dSu2ToUnitsNorm_nonneg : 0 ≤ dSu2ToUnitsNorm := by
  unfold dSu2ToUnitsNorm
  exact norm_nonneg dSu2ToUnits

private theorem norm_dSu2ToUnits_le (ξ : AdjointLieFiber su2Model TauCeti.SU2) :
    ‖dSu2ToUnits ξ‖ ≤ dSu2ToUnitsNorm * ‖ξ‖ :=
  dSu2ToUnits.le_opNorm ξ

private theorem dSu2ToUnits_leftMaurerCartan
    (g : C^∞⟮𝓡∂ 3, CompactSpace3; su2Model, TauCeti.SU2⟯)
    (b : CompactSpace3) (v : TangentSpace (𝓡∂ 3) b) :
    dSu2ToUnits ((leftMaurerCartanForm g).1 b ![v]) =
      ((su2ToUnits (g b))⁻¹ : (Quaternion ℝ)ˣ).val *
        mvfderiv (𝓡∂ 3) (fun y => su2ToQuat (g y)) b v := by
  let φg : C^∞⟮𝓡∂ 3, CompactSpace3; 𝓘(ℝ, Quaternion ℝ), (Quaternion ℝ)ˣ⟯ :=
    ⟨fun y => su2ToUnits (g y), contMDiff_su2ToUnits.comp g.contMDiff⟩
  have h1 := leftMaurerCartanForm_units_apply φg b v
  rw [leftMaurerCartanForm_apply_eq_mfderiv g b v]
  have hcomp : (fun y : CompactSpace3 => (φg b)⁻¹ * φg y) =
      su2ToUnits ∘ (fun y : CompactSpace3 => (g b)⁻¹ * g y) := funext fun y => by
    change (su2ToUnits (g b))⁻¹ * su2ToUnits (g y) = su2ToUnits ((g b)⁻¹ * g y)
    rw [map_mul, map_inv]
  have hdiff_g : MDifferentiableAt (𝓡∂ 3) su2Model (fun y : CompactSpace3 => (g b)⁻¹ * g y) b :=
    ((contMDiff_const.mul g.contMDiff).mdifferentiable (by simp)) b
  have hdiff_φ : MDifferentiableAt su2Model 𝓘(ℝ, Quaternion ℝ)
      (su2ToUnits : TauCeti.SU2 → (Quaternion ℝ)ˣ) 1 :=
    (contMDiff_su2ToUnits.mdifferentiable (by simp)) 1
  have hchain : mfderiv su2Model 𝓘(ℝ, Quaternion ℝ) (su2ToUnits : TauCeti.SU2 → (Quaternion ℝ)ˣ) 1
      (mfderiv (𝓡∂ 3) su2Model (fun y => (g b)⁻¹ * g y) b v) =
      mfderiv (𝓡∂ 3) 𝓘(ℝ, Quaternion ℝ) (fun y => (φg b)⁻¹ * φg y) b v := by
    rw [hcomp]
    exact (mfderiv_comp_apply_of_eq b hdiff_φ hdiff_g (inv_mul_cancel (g b)) v).symm
  change mfderiv su2Model 𝓘(ℝ, Quaternion ℝ) (su2ToUnits : TauCeti.SU2 → (Quaternion ℝ)ˣ) 1
    (mfderiv (𝓡∂ 3) su2Model (fun y => (g b)⁻¹ * g y) b v) = _
  rw [hchain]
  have h2 := leftMaurerCartanForm_apply_eq_mfderiv φg b v
  have h3 := congrArg AdjointLieFiber.asModel h2
  rw [h1] at h3
  exact h3.symm

private theorem dSu2ToUnits_adjoint (u : TauCeti.SU2)
    (ξ : AdjointLieFiber su2Model TauCeti.SU2) :
    dSu2ToUnits (u • ξ) =
      su2ToQuat u * dSu2ToUnits ξ * ((su2ToUnits u)⁻¹ : (Quaternion ℝ)ˣ).val := by
  let C_su2 := TauCeti.Lie.conjDiffeomorph (I := su2Model) (n := 1) u
  let C_u := TauCeti.Lie.conjDiffeomorph (I := 𝓘(ℝ, Quaternion ℝ)) (n := 1) (su2ToUnits u)
  have h1 : (u • ξ).asModel =
      mfderiv su2Model su2Model C_su2 1 ξ.asModel := by
    change (u • ξ).val = _
    rw [AdjointLieFiber.val_gsmul, TauCeti.Lie.adjointContinuousLinearMap_apply]
  have hd_apply : ∀ η : AdjointLieFiber su2Model TauCeti.SU2,
      dSu2ToUnits η =
        mfderiv su2Model 𝓘(ℝ, Quaternion ℝ) (su2ToUnits : TauCeti.SU2 → (Quaternion ℝ)ˣ) 1 η.asModel :=
    fun _ => rfl
  rw [hd_apply (u • ξ), h1]
  have hconj_su2 : MDifferentiableAt su2Model su2Model C_su2 1 :=
    (C_su2.contMDiff.mdifferentiable (by simp)) 1
  have hconj_u : MDifferentiableAt 𝓘(ℝ, Quaternion ℝ) 𝓘(ℝ, Quaternion ℝ) C_u 1 :=
    (C_u.contMDiff.mdifferentiable (by simp)) 1
  have hdiff_φ : MDifferentiableAt su2Model 𝓘(ℝ, Quaternion ℝ)
      (su2ToUnits : TauCeti.SU2 → (Quaternion ℝ)ˣ) 1 :=
    (contMDiff_su2ToUnits.mdifferentiable (by simp)) 1
  have hC1 : C_su2 (1 : TauCeti.SU2) = 1 := by
    simp [C_su2, TauCeti.Lie.conjDiffeomorph_apply]
  have heq_fn : (su2ToUnits ∘ C_su2) = C_u ∘ su2ToUnits :=
    funext fun y => by
      simp [C_su2, C_u, TauCeti.Lie.conjDiffeomorph_apply, map_mul, map_inv]
  have hlhs : mfderiv su2Model 𝓘(ℝ, Quaternion ℝ) (su2ToUnits : TauCeti.SU2 → (Quaternion ℝ)ˣ) 1
        (mfderiv su2Model su2Model C_su2 1 ξ.asModel) =
      mfderiv su2Model 𝓘(ℝ, Quaternion ℝ) (su2ToUnits ∘ C_su2) 1 ξ.asModel :=
    (mfderiv_comp_apply_of_eq (1 : TauCeti.SU2) hdiff_φ hconj_su2 hC1 ξ.asModel).symm
  have hrhs : mfderiv su2Model 𝓘(ℝ, Quaternion ℝ) (C_u ∘ su2ToUnits) 1 ξ.asModel =
      mfderiv 𝓘(ℝ, Quaternion ℝ) 𝓘(ℝ, Quaternion ℝ) C_u 1 (dSu2ToUnits ξ) :=
    mfderiv_comp_apply_of_eq (1 : TauCeti.SU2) hconj_u hdiff_φ (map_one su2ToUnits) ξ.asModel
  rw [hlhs, heq_fn, hrhs]
  generalize dSu2ToUnits ξ = w
  change mfderiv 𝓘(ℝ, Quaternion ℝ) 𝓘(ℝ, Quaternion ℝ) C_u 1 w =
    (su2ToUnits u : Quaternion ℝ) * w * ((su2ToUnits u)⁻¹ : (Quaternion ℝ)ˣ).val
  rw [← TauCeti.Lie.adjointContinuousLinearMap_apply (I := 𝓘(ℝ, Quaternion ℝ)) (su2ToUnits u) w]
  exact (TauCeti.Lie.tangentAd_apply (I := 𝓘(ℝ, Quaternion ℝ)) (su2ToUnits u) w).symm.trans
    (TauCeti.Lie.tangentAd_units (su2ToUnits u) w)

private def pointedGaugeInvQuat (g : PointedSU2GaugeGroup3) (y : CompactSpace3) : Quaternion ℝ :=
  su2ToQuat (g⁻¹.1 y)

private theorem mvfderiv_su2ToQuat_of_pointedGaugeAct
    (g : PointedSU2GaugeGroup3) (A A' : SmoothSU2Connection3)
    (hact : pointedGaugeAct g A = A') (b : CompactSpace3) (v : TangentSpace (𝓡∂ 3) b) :
    mvfderiv (𝓡∂ 3) (pointedGaugeInvQuat g) b v =
      pointedGaugeInvQuat g b * dSu2ToUnits ((baseForm3 A').1 b ![v]) -
        dSu2ToUnits ((baseForm3 A).1 b ![v]) * pointedGaugeInvQuat g b := by
  dsimp only [pointedGaugeInvQuat]
  let Φ := su2GaugeEquiv3.symm g.1
  have hsmul := mpullback_section_smul_connection_apply
    (IB := 𝓡∂ 3) (IG := su2Model) (G := TauCeti.SU2)
    (P := Bundle.Trivial CompactSpace3 TauCeti.SU2)
    (fun _ => (1 : TauCeti.SU2)) contMDiff_unitSection3 Φ A b ![v]
  dsimp only at hsmul
  have hΦ_eq : smoothGaugeGroupMulEquivOfSection (𝓡∂ 3) su2Model TauCeti.SU2
      (Bundle.Trivial CompactSpace3 TauCeti.SU2) (fun _ => (1 : TauCeti.SU2))
      contMDiff_unitSection3 Φ = g.1 := su2GaugeEquiv3.apply_symm_apply g.1
  have hΦA : Φ • A = A' := hact
  have hbase_eq : ∀ C : SmoothSU2Connection3,
      (SmoothForm.mpullback (fun y : CompactSpace3 =>
          ManifoldTotalSpace.homeomorph TauCeti.SU2
            (Bundle.Trivial CompactSpace3 TauCeti.SU2) ⟨y, (1 : TauCeti.SU2)⟩)
        contMDiff_unitSection3 C.toForm).1 b ![v] = (baseForm3 C).1 b ![v] := fun C => by
    unfold baseForm3
    have hfun : (fun y : CompactSpace3 =>
        ManifoldTotalSpace.homeomorph TauCeti.SU2
          (Bundle.Trivial CompactSpace3 TauCeti.SU2) ⟨y, (1 : TauCeti.SU2)⟩) =
        trivialBundleUnitSection (B := CompactSpace3) (𝓡∂ 3) su2Model TauCeti.SU2 :=
      funext fun y => (trivialBundleUnitSection_apply (𝓡∂ 3) su2Model TauCeti.SU2 y).symm
    simp only [SmoothForm.mpullback_apply, hfun]
  rw [hΦA, hΦ_eq] at hsmul
  have hform : (baseForm3 A').1 b ![v] =
      (g.1 b) • (baseForm3 A).1 b ![v] + (leftMaurerCartanForm g⁻¹.1).1 b ![v] := by
    have hinv : g.1⁻¹ = g⁻¹.1 := rfl
    rw [← hbase_eq A', ← hbase_eq A, ← hinv]
    exact hsmul
  have hd := congrArg dSu2ToUnits hform
  rw [map_add, dSu2ToUnits_adjoint, dSu2ToUnits_leftMaurerCartan] at hd
  have hu_mul : (su2ToUnits (g⁻¹.1 b) : Quaternion ℝ) * ((su2ToUnits (g⁻¹.1 b))⁻¹ : (Quaternion ℝ)ˣ).val = 1 :=
    Units.mul_inv (su2ToUnits (g⁻¹.1 b))
  have hmul := congrArg (fun z : Quaternion ℝ => su2ToQuat (g⁻¹.1 b) * z) hd
  rw [mul_add] at hmul
  have hterm1 : su2ToQuat (g⁻¹.1 b) *
      (su2ToQuat (g.1 b) * dSu2ToUnits ((baseForm3 A).1 b ![v]) *
        ((su2ToUnits (g.1 b))⁻¹ : (Quaternion ℝ)ˣ).val) =
      dSu2ToUnits ((baseForm3 A).1 b ![v]) * su2ToQuat (g⁻¹.1 b) := by
    have hq_cancel : su2ToQuat (g⁻¹.1 b) * su2ToQuat (g.1 b) = 1 := by
      rw [← su2ToQuat_mul]
      change su2ToQuat ((g⁻¹ * g).1 b) = 1
      rw [inv_mul_cancel]
      exact su2ToQuat_one
    have hinv_eq : ((su2ToUnits (g.1 b))⁻¹ : (Quaternion ℝ)ˣ).val = su2ToQuat (g⁻¹.1 b) := by
      rw [← map_inv]; rfl
    rw [hinv_eq, ← mul_assoc, ← mul_assoc, hq_cancel, one_mul]
  have hterm2 : su2ToQuat (g⁻¹.1 b) *
      (((su2ToUnits (g⁻¹.1 b))⁻¹ : (Quaternion ℝ)ˣ).val *
        mvfderiv (𝓡∂ 3) (fun y => su2ToQuat (g⁻¹.1 y)) b v) =
      mvfderiv (𝓡∂ 3) (fun y => su2ToQuat (g⁻¹.1 y)) b v := by
    rw [← mul_assoc, show su2ToQuat (g⁻¹.1 b) * ((su2ToUnits (g⁻¹.1 b))⁻¹ : (Quaternion ℝ)ˣ).val = 1 from hu_mul,
      one_mul]
  rw [hterm1, hterm2] at hmul
  exact (eq_sub_of_add_eq' hmul.symm)

private def clamp01 (t : ℝ) : ℝ := max 0 (min 1 t)

private theorem clamp01_mem_Icc (t : ℝ) : clamp01 t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private theorem clamp01_eq_of_mem_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : clamp01 t = t := by
  unfold clamp01
  rw [min_eq_right ht.2, max_eq_right ht.1]

private noncomputable def radialSeg (x : CompactSpace3) (t : ℝ) : CompactSpace3 :=
  ⟨(1 - clamp01 t) • (northPole3 : Space3) + (clamp01 t) • (x : Space3), by
    rw [mem_closedBall_zero_iff]
    have ht := clamp01_mem_Icc t
    have h1 : ‖(northPole3 : Space3)‖ = 1 := northPole3_norm
    have h2 : ‖(x : Space3)‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
    calc ‖(1 - clamp01 t) • (northPole3 : Space3) + (clamp01 t) • (x : Space3)‖
        ≤ ‖(1 - clamp01 t) • (northPole3 : Space3)‖ + ‖(clamp01 t) • (x : Space3)‖ :=
          norm_add_le _ _
      _ = (1 - clamp01 t) * 1 + clamp01 t * ‖(x : Space3)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [ht.2]),
            Real.norm_of_nonneg ht.1, h1]
      _ ≤ (1 - clamp01 t) * 1 + clamp01 t * 1 := by
          gcongr; exact ht.1
      _ = 1 := by ring⟩

private theorem radialSeg_zero (x : CompactSpace3) : radialSeg x 0 = northPole3 := by
  apply Subtype.ext
  change (1 - clamp01 0) • (northPole3 : Space3) + clamp01 0 • (x : Space3) = _
  rw [clamp01_eq_of_mem_Icc ⟨le_rfl, by norm_num⟩]
  simp

private theorem radialSeg_one (x : CompactSpace3) : radialSeg x 1 = x := by
  apply Subtype.ext
  change (1 - clamp01 1) • (northPole3 : Space3) + clamp01 1 • (x : Space3) = _
  rw [clamp01_eq_of_mem_Icc ⟨by norm_num, le_rfl⟩]
  simp

private theorem continuous_radialSeg (x : CompactSpace3) : Continuous (radialSeg x) := by
  have hc : Continuous clamp01 := continuous_const.max (continuous_const.min continuous_id)
  exact (((continuous_const.sub hc).smul continuous_const).add (hc.smul continuous_const)).subtype_mk _

private theorem hasDerivAt_radialSeg_val (x : CompactSpace3) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ => (radialSeg x s : Space3)) ((x : Space3) - (northPole3 : Space3)) t := by
  have hev : (fun s : ℝ => (radialSeg x s : Space3)) =ᶠ[𝓝 t]
      fun s : ℝ => (1 - s) • (northPole3 : Space3) + s • (x : Space3) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    change (1 - clamp01 s) • (northPole3 : Space3) + clamp01 s • (x : Space3) = _
    rw [clamp01_eq_of_mem_Icc ⟨hs.1.le, hs.2.le⟩]
  have hd : HasDerivAt (fun s : ℝ => (1 - s) • (northPole3 : Space3) + s • (x : Space3))
      ((0 - 1 : ℝ) • (northPole3 : Space3) + (1 : ℝ) • (x : Space3)) t :=
    (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const (northPole3 : Space3)).add
      ((hasDerivAt_id t).smul_const (x : Space3))
  have hsimp : (0 - 1 : ℝ) • (northPole3 : Space3) + (1 : ℝ) • (x : Space3) =
      (x : Space3) - (northPole3 : Space3) := by module
  rw [hsimp] at hd
  exact hd.congr_of_eventuallyEq hev

private theorem contMDiffAt_radialSeg (x : CompactSpace3) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ (radialSeg x) t := by
  rw [TauCeti.contMDiffAt_iff_comp_subtypeVal_closedBall]
  have hev : (Subtype.val ∘ radialSeg x) =ᶠ[𝓝 t]
      fun s : ℝ => (1 - s) • (northPole3 : Space3) + s • (x : Space3) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    change (1 - clamp01 s) • (northPole3 : Space3) + clamp01 s • (x : Space3) = _
    rw [clamp01_eq_of_mem_Icc ⟨hs.1.le, hs.2.le⟩]
  have hsm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Space3) ∞
      (fun s : ℝ => (1 - s) • (northPole3 : Space3) + s • (x : Space3)) t :=
    (((contMDiff_const.sub contMDiff_id).smul contMDiff_const).add
      (contMDiff_id.smul contMDiff_const)).contMDiffAt
  exact hsm.congr_of_eventuallyEq hev

private theorem mfderiv_radialSeg_one (x : CompactSpace3) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (radialSeg x) t 1 =
      (TauCeti.subtypeValClosedBallTangentEquiv (n := 3) (radialSeg x t)).symm
        ((x : Space3) - (northPole3 : Space3)) := by
  apply TauCeti.injective_mfderiv_subtypeVal_closedBall (n := 3) (radialSeg x t)
  rw [TauCeti.mfderiv_subtypeVal_closedBall_symm_apply]
  have hchain := mfderiv_comp_apply_of_eq t
    ((TauCeti.contMDiff_subtypeVal_closedBall (n := 3) (k := ∞)).mdifferentiable (by simp)
      (radialSeg x t))
    ((contMDiffAt_radialSeg x ht).mdifferentiableAt (by simp)) rfl (1 : ℝ)
  have hfderiv : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space3) (Subtype.val ∘ radialSeg x) t 1 =
      fderiv ℝ (fun s : ℝ => (radialSeg x s : Space3)) t 1 := by
    rw [mfderiv_eq_fderiv]; rfl
  refine hchain.symm.trans ?_
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space3) (Subtype.val ∘ radialSeg x) t 1 =
    (x : Space3) - (northPole3 : Space3)
  rw [hfderiv, (hasDerivAt_radialSeg_val x ht).hasFDerivAt.fderiv]
  simp
  rfl

private theorem hasDerivAt_su2ToQuat_radialSeg
    (g : PointedSU2GaugeGroup3) (A A' : SmoothSU2Connection3)
    (hact : pointedGaugeAct g A = A') (x : CompactSpace3) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ => pointedGaugeInvQuat g (radialSeg x s))
      (pointedGaugeInvQuat g (radialSeg x t) *
          dSu2ToUnits (connFormMap A' (radialSeg x t) ((x : Space3) - (northPole3 : Space3))) -
        dSu2ToUnits (connFormMap A (radialSeg x t) ((x : Space3) - (northPole3 : Space3))) *
          pointedGaugeInvQuat g (radialSeg x t)) t := by
  dsimp only [pointedGaugeInvQuat]
  have hq_smooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, Quaternion ℝ) ∞ (fun y => su2ToQuat (g⁻¹.1 y)) :=
    contMDiff_su2ToQuat.comp g⁻¹.1.contMDiff
  have hdiff_q : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, Quaternion ℝ)
      (fun y => su2ToQuat (g⁻¹.1 y)) (radialSeg x t) :=
    (hq_smooth.mdifferentiable (by simp)) (radialSeg x t)
  have hdiff_γ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) (radialSeg x) t :=
    (contMDiffAt_radialSeg x ht).mdifferentiableAt (by simp)
  let L : ℝ →L[ℝ] Quaternion ℝ :=
    (mfderiv (𝓡∂ 3) 𝓘(ℝ, Quaternion ℝ) (fun y => su2ToQuat (g⁻¹.1 y)) (radialSeg x t)).comp
      (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (radialSeg x) t)
  have hfd : HasFDerivAt (fun s : ℝ => su2ToQuat (g⁻¹.1 (radialSeg x s))) L t :=
    (hdiff_q.hasMFDerivAt.comp t hdiff_γ.hasMFDerivAt).hasFDerivAt
  have hcomp : HasDerivAt (fun s : ℝ => su2ToQuat (g⁻¹.1 (radialSeg x s))) (L 1) t :=
    hfd.hasDerivAt
  have hderiv_val : L 1 =
      su2ToQuat (g⁻¹.1 (radialSeg x t)) *
          dSu2ToUnits (connFormMap A' (radialSeg x t) ((x : Space3) - (northPole3 : Space3))) -
        dSu2ToUnits (connFormMap A (radialSeg x t) ((x : Space3) - (northPole3 : Space3))) *
          su2ToQuat (g⁻¹.1 (radialSeg x t)) := by
    change ((mfderiv (𝓡∂ 3) 𝓘(ℝ, Quaternion ℝ) (fun y => su2ToQuat (g⁻¹.1 y)) (radialSeg x t)).comp
      (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (radialSeg x) t)) 1 = _
    rw [ContinuousLinearMap.comp_apply, mfderiv_radialSeg_one x ht]
    have hmv := mvfderiv_su2ToQuat_of_pointedGaugeAct g A A' hact (radialSeg x t)
      ((TauCeti.subtypeValClosedBallTangentEquiv (n := 3) (radialSeg x t)).symm
        ((x : Space3) - (northPole3 : Space3)))
    rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply] at hmv
    exact hmv
  rwa [hderiv_val] at hcomp

private theorem connFormMap_coord_sum (A : SmoothSU2Connection3) (x : CompactSpace3) (v : Space3) :
    connFormMap A x v = ∑ i : Fin 3, v.ofLp i • connFormMap A x (EuclideanSpace.single i 1) := by
  let L : Space3 →ₗ[ℝ] AdjointLieFiber su2Model TauCeti.SU2 :=
    { toFun := fun w => connFormMap A x w
      map_add' := fun w₁ w₂ => by
        unfold connFormMap
        rw [map_add, fin1_eq_update (0 : TangentSpace (𝓡∂ 3) x)
            ((TauCeti.subtypeValClosedBallTangentEquiv (n := 3) x).symm w₁ +
              (TauCeti.subtypeValClosedBallTangentEquiv (n := 3) x).symm w₂),
          ((baseForm3 A).1 x).map_update_add,
          ← fin1_eq_update (0 : TangentSpace (𝓡∂ 3) x)
            ((TauCeti.subtypeValClosedBallTangentEquiv (n := 3) x).symm w₁),
          ← fin1_eq_update (0 : TangentSpace (𝓡∂ 3) x)
            ((TauCeti.subtypeValClosedBallTangentEquiv (n := 3) x).symm w₂)]
      map_smul' := fun r w => by
        unfold connFormMap
        rw [map_smul, fin1_eq_update (0 : TangentSpace (𝓡∂ 3) x)
            (r • (TauCeti.subtypeValClosedBallTangentEquiv (n := 3) x).symm w),
          ((baseForm3 A).1 x).map_update_smul,
          ← fin1_eq_update (0 : TangentSpace (𝓡∂ 3) x)
            ((TauCeti.subtypeValClosedBallTangentEquiv (n := 3) x).symm w)]; rfl }
  have hv : v = ∑ i : Fin 3, v.ofLp i • EuclideanSpace.single (𝕜 := ℝ) i (1 : ℝ) := by
    simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v).symm
  change L v = _
  conv_lhs => rw [hv]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => map_smul L _ _

private theorem norm_dSu2ToUnits_connFormMap_le (A : SmoothSU2Connection3)
    (x y : CompactSpace3) (B : ℝ)
    (hbound : ∀ i : Fin 3, ∀ z : CompactSpace3, ‖connToC0 A i z‖ ≤ B) :
    ‖dSu2ToUnits (connFormMap A y ((x : Space3) - (northPole3 : Space3)))‖ ≤
      6 * dSu2ToUnitsNorm * B := by
  set w : Space3 := (x : Space3) - (northPole3 : Space3)
  have hw_norm : ‖w‖ ≤ 2 := by
    have h1 : ‖(x : Space3)‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
    have h2 : ‖(northPole3 : Space3)‖ = 1 := northPole3_norm
    calc ‖(x : Space3) - (northPole3 : Space3)‖
        ≤ ‖(x : Space3)‖ + ‖(northPole3 : Space3)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by linarith
      _ = 2 := by norm_num
  have hsum_norm : ‖connFormMap A y w‖ ≤ 6 * B := by
    rw [connFormMap_coord_sum]
    calc ‖∑ i : Fin 3, w.ofLp i • connFormMap A y (EuclideanSpace.single i 1)‖
        ≤ ∑ i : Fin 3, ‖w.ofLp i • connFormMap A y (EuclideanSpace.single i 1)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _i : Fin 3, 2 * B := by
          apply Finset.sum_le_sum
          intro i _
          rw [norm_smul, Real.norm_eq_abs]
          have hci : |w.ofLp i| ≤ 2 := (PiLp.norm_apply_le w i).trans hw_norm
          exact mul_le_mul hci (hbound i y) (norm_nonneg _) (by norm_num)
      _ = 6 * B := by simp; ring
  calc ‖dSu2ToUnits (connFormMap A y w)‖
      ≤ dSu2ToUnitsNorm * ‖connFormMap A y w‖ := norm_dSu2ToUnits_le _
    _ ≤ dSu2ToUnitsNorm * (6 * B) := mul_le_mul_of_nonneg_left hsum_norm dSu2ToUnitsNorm_nonneg
    _ = 6 * dSu2ToUnitsNorm * B := by ring

private theorem norm_dSu2ToUnits_connFormMap_sub_le (A₁ A₂ : SmoothSU2Connection3)
    (x y : CompactSpace3) (δ : ℝ)
    (hdiff : ∀ i : Fin 3, ∀ z : CompactSpace3, ‖connToC0 A₁ i z - connToC0 A₂ i z‖ ≤ δ) :
    ‖dSu2ToUnits (connFormMap A₁ y ((x : Space3) - (northPole3 : Space3))) -
      dSu2ToUnits (connFormMap A₂ y ((x : Space3) - (northPole3 : Space3)))‖ ≤
      6 * dSu2ToUnitsNorm * δ := by
  set w : Space3 := (x : Space3) - (northPole3 : Space3)
  have hw_norm : ‖w‖ ≤ 2 := by
    have h1 : ‖(x : Space3)‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
    have h2 : ‖(northPole3 : Space3)‖ = 1 := northPole3_norm
    calc ‖(x : Space3) - (northPole3 : Space3)‖
        ≤ ‖(x : Space3)‖ + ‖(northPole3 : Space3)‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by linarith
      _ = 2 := by norm_num
  rw [← map_sub]
  have hsub_norm : ‖connFormMap A₁ y w - connFormMap A₂ y w‖ ≤ 6 * δ := by
    rw [connFormMap_coord_sum A₁, connFormMap_coord_sum A₂, ← Finset.sum_sub_distrib]
    calc ‖∑ i : Fin 3, (w.ofLp i • connFormMap A₁ y (EuclideanSpace.single i 1) -
            w.ofLp i • connFormMap A₂ y (EuclideanSpace.single i 1))‖
        ≤ ∑ i : Fin 3, ‖w.ofLp i • (connFormMap A₁ y (EuclideanSpace.single i 1) -
            connFormMap A₂ y (EuclideanSpace.single i 1))‖ := by
          refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
          rw [smul_sub]
      _ ≤ ∑ _i : Fin 3, 2 * δ := by
          apply Finset.sum_le_sum
          intro i _
          rw [norm_smul, Real.norm_eq_abs]
          have hci : |w.ofLp i| ≤ 2 := (PiLp.norm_apply_le w i).trans hw_norm
          exact mul_le_mul hci (hdiff i y) (norm_nonneg _) (by norm_num)
      _ = 6 * δ := by simp; ring
  calc ‖dSu2ToUnits (connFormMap A₁ y w - connFormMap A₂ y w)‖
      ≤ dSu2ToUnitsNorm * ‖connFormMap A₁ y w - connFormMap A₂ y w‖ := norm_dSu2ToUnits_le _
    _ ≤ dSu2ToUnitsNorm * (6 * δ) := mul_le_mul_of_nonneg_left hsub_norm dSu2ToUnitsNorm_nonneg
    _ = 6 * dSu2ToUnitsNorm * δ := by ring

private theorem norm_one_le_gronwall_of_Ioo {F : Type*} [NormedAddCommGroup F]
    (h : ℝ → F) (K E : ℝ) (hcont : Continuous h) (h0 : h 0 = 0)
    (hstep : ∀ ε t₁ : ℝ, 0 < ε → ε < t₁ → t₁ < 1 →
      ‖h t₁‖ ≤ gronwallBound ‖h ε‖ K E (t₁ - ε)) :
    ‖h 1‖ ≤ gronwallBound 0 K E 1 := by
  have hinv_tend : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h_le_t1 : ∀ t₁ : ℝ, 0 < t₁ → t₁ < 1 → ‖h t₁‖ ≤ gronwallBound 0 K E t₁ := by
    intro t₁ ht10 ht11
    have hseq : ∀ n : ℕ, ‖h t₁‖ ≤ gronwallBound ‖h (t₁ / (n + 2 : ℝ))‖ K E (t₁ - t₁ / (n + 2 : ℝ)) := fun n => by
      have hden : (0 : ℝ) < (n + 2 : ℝ) := by positivity
      have hε0 : 0 < t₁ / (n + 2 : ℝ) := div_pos ht10 hden
      have hεt : t₁ / (n + 2 : ℝ) < t₁ := by rw [div_lt_iff₀ hden]; nlinarith
      exact hstep (t₁ / (n + 2 : ℝ)) t₁ hε0 hεt ht11
    have htend0 : Tendsto (fun n : ℕ => t₁ / (n + 2 : ℝ)) atTop (𝓝 (0 : ℝ)) := by
      simpa [div_eq_mul_inv] using hinv_tend.const_mul t₁
    have hnorm0 : Tendsto (fun n : ℕ => ‖h (t₁ / (n + 2 : ℝ))‖) atTop (𝓝 (0 : ℝ)) := by
      have hlim := (hcont.norm.continuousAt (x := 0)).tendsto.comp htend0
      rwa [h0, norm_zero] at hlim
    have hdiff_lim : Tendsto (fun n : ℕ => t₁ - t₁ / (n + 2 : ℝ)) atTop (𝓝 t₁) := by
      simpa using tendsto_const_nhds.sub htend0
    by_cases hK0 : K = 0
    · simp only [gronwallBound, hK0, ↓reduceIte] at hseq ⊢
      have hlim : Tendsto (fun n : ℕ => ‖h (t₁ / (n + 2 : ℝ))‖ + E * (t₁ - t₁ / (n + 2 : ℝ)))
          atTop (𝓝 (0 + E * t₁)) :=
        hnorm0.add (tendsto_const_nhds.mul hdiff_lim)
      exact ge_of_tendsto hlim (Filter.Eventually.of_forall hseq)
    · simp only [gronwallBound, hK0, ↓reduceIte] at hseq ⊢
      have hexp : Tendsto (fun n : ℕ => Real.exp (K * (t₁ - t₁ / (n + 2 : ℝ))))
          atTop (𝓝 (Real.exp (K * t₁))) :=
        (Real.continuous_exp.tendsto (K * t₁)).comp (tendsto_const_nhds.mul hdiff_lim)
      have hlim : Tendsto (fun n : ℕ =>
            ‖h (t₁ / (n + 2 : ℝ))‖ * Real.exp (K * (t₁ - t₁ / (n + 2 : ℝ))) +
              E / K * (Real.exp (K * (t₁ - t₁ / (n + 2 : ℝ))) - 1))
          atTop (𝓝 (0 * Real.exp (K * t₁) + E / K * (Real.exp (K * t₁) - 1))) :=
        (hnorm0.mul hexp).add (tendsto_const_nhds.mul (hexp.sub tendsto_const_nhds))
      exact ge_of_tendsto hlim (Filter.Eventually.of_forall hseq)
  have hseq1 : ∀ n : ℕ, ‖h (1 - 1 / (n + 2 : ℝ))‖ ≤ gronwallBound 0 K E (1 - 1 / (n + 2 : ℝ)) := fun n => by
    have hden : (2 : ℝ) ≤ (n + 2 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hinv_pos : 0 < 1 / (n + 2 : ℝ) := by positivity
    have hinv_lt : 1 / (n + 2 : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    exact h_le_t1 (1 - 1 / (n + 2 : ℝ)) (by linarith) (by linarith)
  have htend1 : Tendsto (fun n : ℕ => 1 - 1 / (n + 2 : ℝ)) atTop (𝓝 (1 : ℝ)) := by
    simpa [one_div] using tendsto_const_nhds.sub hinv_tend
  have hlhs_lim : Tendsto (fun n : ℕ => ‖h (1 - 1 / (n + 2 : ℝ))‖) atTop (𝓝 ‖h 1‖) :=
    (hcont.norm.continuousAt (x := 1)).tendsto.comp htend1
  by_cases hK0 : K = 0
  · simp only [gronwallBound, hK0, ↓reduceIte] at hseq1 ⊢
    have hrhs_lim : Tendsto (fun n : ℕ => 0 + E * (1 - 1 / (n + 2 : ℝ)))
        atTop (𝓝 (0 + E * 1)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul htend1)
    exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim (Filter.Eventually.of_forall hseq1)
  · simp only [gronwallBound, hK0, ↓reduceIte] at hseq1 ⊢
    have hexp1 : Tendsto (fun n : ℕ => Real.exp (K * (1 - 1 / (n + 2 : ℝ))))
        atTop (𝓝 (Real.exp (K * 1))) :=
      (Real.continuous_exp.tendsto (K * 1)).comp (tendsto_const_nhds.mul htend1)
    have hrhs_lim : Tendsto (fun n : ℕ =>
          0 * Real.exp (K * (1 - 1 / (n + 2 : ℝ))) +
            E / K * (Real.exp (K * (1 - 1 / (n + 2 : ℝ))) - 1))
        atTop (𝓝 (0 * Real.exp (K * 1) + E / K * (Real.exp (K * 1) - 1))) :=
      (tendsto_const_nhds.mul hexp1).add (tendsto_const_nhds.mul (hexp1.sub tendsto_const_nhds))
    exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim (Filter.Eventually.of_forall hseq1)

private theorem quat_diff_le_gronwall
    (g₁ g₂ : PointedSU2GaugeGroup3) (A₁ A₁' A₂ A₂' : SmoothSU2Connection3)
    (hact₁ : pointedGaugeAct g₁ A₁ = A₁') (hact₂ : pointedGaugeAct g₂ A₂ = A₂')
    (B δ : ℝ)
    (hbound₁ : ∀ i : Fin 3, ∀ z : CompactSpace3, ‖connToC0 A₁ i z‖ ≤ B)
    (hbound₁' : ∀ i : Fin 3, ∀ z : CompactSpace3, ‖connToC0 A₁' i z‖ ≤ B)
    (hdiff : ∀ i : Fin 3, ∀ z : CompactSpace3, ‖connToC0 A₁ i z - connToC0 A₂ i z‖ ≤ δ)
    (hdiff' : ∀ i : Fin 3, ∀ z : CompactSpace3, ‖connToC0 A₁' i z - connToC0 A₂' i z‖ ≤ δ)
    (x : CompactSpace3) :
    ‖pointedGaugeInvQuat g₁ x - pointedGaugeInvQuat g₂ x‖ ≤
      gronwallBound 0 (12 * dSu2ToUnitsNorm * B) (12 * dSu2ToUnitsNorm * δ) 1 := by
  dsimp only [pointedGaugeInvQuat]
  let q₁ : ℝ → Quaternion ℝ := fun s => su2ToQuat (g₁⁻¹.1 (radialSeg x s))
  let q₂ : ℝ → Quaternion ℝ := fun s => su2ToQuat (g₂⁻¹.1 (radialSeg x s))
  let h : ℝ → Quaternion ℝ := fun s => q₁ s - q₂ s
  have hcont : Continuous h :=
    (continuous_su2ToQuat.comp (g₁⁻¹.1.contMDiff.continuous.comp (continuous_radialSeg x))).sub
      (continuous_su2ToQuat.comp (g₂⁻¹.1.contMDiff.continuous.comp (continuous_radialSeg x)))
  have h0 : h 0 = 0 := by
    dsimp only [h, q₁, q₂]
    rw [radialSeg_zero]
    have hg1 : g₁⁻¹.1 northPole3 = 1 :=
      (mem_boundaryTrivialGaugeSubgroup_iff su2Model TauCeti.SU2 g₁⁻¹.1).mp g₁⁻¹.2 northPole3 northPole3_norm
    have hg2 : g₂⁻¹.1 northPole3 = 1 :=
      (mem_boundaryTrivialGaugeSubgroup_iff su2Model TauCeti.SU2 g₂⁻¹.1).mp g₂⁻¹.2 northPole3 northPole3_norm
    rw [hg1, hg2, sub_self]
  let K : ℝ := 12 * dSu2ToUnitsNorm * B
  let E : ℝ := 12 * dSu2ToUnitsNorm * δ
  have hstep : ∀ ε t₁ : ℝ, 0 < ε → ε < t₁ → t₁ < 1 →
      ‖h t₁‖ ≤ gronwallBound ‖h ε‖ K E (t₁ - ε) := by
    intro ε t₁ hε hεt ht1
    let w : Space3 := (x : Space3) - (northPole3 : Space3)
    let h' : ℝ → Quaternion ℝ := fun s =>
      (q₁ s * dSu2ToUnits (connFormMap A₁' (radialSeg x s) w) -
        dSu2ToUnits (connFormMap A₁ (radialSeg x s) w) * q₁ s) -
      (q₂ s * dSu2ToUnits (connFormMap A₂' (radialSeg x s) w) -
        dSu2ToUnits (connFormMap A₂ (radialSeg x s) w) * q₂ s)
    have hderiv : ∀ s ∈ Ico ε t₁, HasDerivWithinAt h (h' s) (Ici s) s := by
      intro s hs
      have hs_oo : s ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hε hs.1, lt_trans hs.2 ht1⟩
      exact ((hasDerivAt_su2ToQuat_radialSeg g₁ A₁ A₁' hact₁ x hs_oo).sub
        (hasDerivAt_su2ToQuat_radialSeg g₂ A₂ A₂' hact₂ x hs_oo)).hasDerivWithinAt
    have hbound_s : ∀ s ∈ Ico ε t₁, ‖h' s‖ ≤ K * ‖h s‖ + E := by
      intro s _
      set α₁ := dSu2ToUnits (connFormMap A₁ (radialSeg x s) w)
      set α₁' := dSu2ToUnits (connFormMap A₁' (radialSeg x s) w)
      set α₂ := dSu2ToUnits (connFormMap A₂ (radialSeg x s) w)
      set α₂' := dSu2ToUnits (connFormMap A₂' (radialSeg x s) w)
      have hsplit : h' s = (h s * α₁' - α₁ * h s) + (q₂ s * (α₁' - α₂') - (α₁ - α₂) * q₂ s) := by
        dsimp only [h', h]; noncomm_ring
      rw [hsplit]
      have hq2_n : ‖q₂ s‖ = 1 := norm_su2ToQuat _
      have ha1 : ‖α₁‖ ≤ 6 * dSu2ToUnitsNorm * B :=
        norm_dSu2ToUnits_connFormMap_le A₁ x (radialSeg x s) B hbound₁
      have ha1' : ‖α₁'‖ ≤ 6 * dSu2ToUnitsNorm * B :=
        norm_dSu2ToUnits_connFormMap_le A₁' x (radialSeg x s) B hbound₁'
      have hd1 : ‖α₁ - α₂‖ ≤ 6 * dSu2ToUnitsNorm * δ :=
        norm_dSu2ToUnits_connFormMap_sub_le A₁ A₂ x (radialSeg x s) δ hdiff
      have hd1' : ‖α₁' - α₂'‖ ≤ 6 * dSu2ToUnitsNorm * δ :=
        norm_dSu2ToUnits_connFormMap_sub_le A₁' A₂' x (radialSeg x s) δ hdiff'
      have h1 : ‖h s * α₁' - α₁ * h s‖ ≤ K * ‖h s‖ := by
        calc ‖h s * α₁' - α₁ * h s‖
            ≤ ‖h s * α₁'‖ + ‖α₁ * h s‖ := norm_sub_le _ _
          _ ≤ ‖h s‖ * ‖α₁'‖ + ‖α₁‖ * ‖h s‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
          _ ≤ ‖h s‖ * (6 * dSu2ToUnitsNorm * B) + (6 * dSu2ToUnitsNorm * B) * ‖h s‖ := by gcongr
          _ = K * ‖h s‖ := by dsimp only [K]; ring
      have h2 : ‖q₂ s * (α₁' - α₂') - (α₁ - α₂) * q₂ s‖ ≤ E := by
        calc ‖q₂ s * (α₁' - α₂') - (α₁ - α₂) * q₂ s‖
            ≤ ‖q₂ s * (α₁' - α₂')‖ + ‖(α₁ - α₂) * q₂ s‖ := norm_sub_le _ _
          _ ≤ ‖q₂ s‖ * ‖α₁' - α₂'‖ + ‖α₁ - α₂‖ * ‖q₂ s‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
          _ = ‖α₁' - α₂'‖ + ‖α₁ - α₂‖ := by rw [hq2_n, one_mul, mul_one]
          _ ≤ 6 * dSu2ToUnitsNorm * δ + 6 * dSu2ToUnitsNorm * δ := add_le_add hd1' hd1
          _ = E := by dsimp only [E]; ring
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
    exact norm_le_gronwallBound_of_norm_deriv_right_le hcont.continuousOn hderiv
      le_rfl hbound_s t₁ ⟨hεt.le, le_rfl⟩
  have h1_le := norm_one_le_gronwall_of_Ioo h K E hcont h0 hstep
  simpa only [h, q₁, q₂, radialSeg_one] using h1_le

private theorem exists_connForm_bound (A : SmoothSU2Connection3) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i : Fin 3, ∀ z : CompactSpace3, ‖connToC0 A i z‖ ≤ B := by
  have : CompactSpace CompactSpace3 := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  have h_each : ∀ i : Fin 3, ∃ M : ℝ, 0 ≤ M ∧ ∀ z : CompactSpace3, ‖connToC0 A i z‖ ≤ M := fun i => by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
      (connToC0 A i).continuous.continuousOn
    exact ⟨max 0 M, le_max_left _ _, fun z => (hM z (mem_univ z)).trans (le_max_right _ _)⟩
  choose M hM0 hM using h_each
  refine ⟨M 0 + M 1 + M 2, by linarith [hM0 0, hM0 1, hM0 2], fun i z => ?_⟩
  fin_cases i
  · change ‖connToC0 A 0 z‖ ≤ _; linarith [hM 0 z, hM0 1, hM0 2]
  · change ‖connToC0 A 1 z‖ ≤ _; linarith [hM 1 z, hM0 0, hM0 2]
  · change ‖connToC0 A 2 z‖ ≤ _; linarith [hM 2 z, hM0 0, hM0 1]

theorem pointedGaugeAct_free (g₁ g₂ : PointedSU2GaugeGroup3) (A : SmoothSU2Connection3)
    (heq : pointedGaugeAct g₁ A = pointedGaugeAct g₂ A) : g₁ = g₂ := by
  obtain ⟨B₁, hB₁0, hB₁⟩ := exists_connForm_bound A
  obtain ⟨B₂, hB₂0, hB₂⟩ := exists_connForm_bound (pointedGaugeAct g₁ A)
  let B := max B₁ B₂
  have hgron : ∀ x : CompactSpace3,
      ‖su2ToQuat (g₁⁻¹.1 x) - su2ToQuat (g₂⁻¹.1 x)‖ ≤ 0 := fun x => by
    have h := quat_diff_le_gronwall g₁ g₂ A (pointedGaugeAct g₁ A) A (pointedGaugeAct g₁ A)
      rfl heq.symm B 0
      (fun i z => (hB₁ i z).trans (le_max_left _ _))
      (fun i z => (hB₂ i z).trans (le_max_right _ _))
      (fun i z => by simp) (fun i z => by simp) x
    simpa only [pointedGaugeInvQuat, mul_zero, gronwallBound_ε0_δ0] using h
  have hinv_eq : g₁⁻¹ = g₂⁻¹ := by
    apply Subtype.ext
    apply ContMDiffMap.ext
    intro x
    apply su2ToQuat_injective
    have h0 := le_antisymm (hgron x) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  exact inv_injective hinv_eq

theorem gribov_no_global_gauge
    (τ : TopologicalSpace SmoothSU2Connection3)
    (hτ : GribovAdmissibleTopology τ) :
    ¬ ∃ (S : Set SmoothSU2Connection3), IsContinuousSmoothGaugeSlice τ S := by
  rintro ⟨S, hslice, sec, hsec_mem, hsec_cont⟩
  obtain ⟨hconn, hτ_le⟩ := hτ
  let _ : TopologicalSpace SmoothSU2Connection3 := τ
  have hchoose_spec : ∀ A : SmoothSU2Connection3,
      ∃ g : PointedSU2GaugeGroup3, pointedGaugeAct g A = sec A :=
    fun A => (hsec_mem A).2
  let gOf : SmoothSU2Connection3 → PointedSU2GaugeGroup3 :=
    fun A => (hchoose_spec A).choose
  have hgOf_spec : ∀ A : SmoothSU2Connection3, pointedGaugeAct (gOf A) A = sec A :=
    fun A => (hchoose_spec A).choose_spec
  have hW_cont : @Continuous SmoothSU2Connection3 (Multiplicative ℤ) τ ⊥
      (fun A => su2Winding (gOf A)) := by
    let _ : TopologicalSpace (Multiplicative ℤ) := ⊥
    have : DiscreteTopology (Multiplicative ℤ) := ⟨rfl⟩
    rw [continuous_discrete_rng]
    intro n
    rw [isOpen_iff_mem_nhds]
    intro A₁ hA₁
    have hA₁_eq : su2Winding (gOf A₁) = n := hA₁
    obtain ⟨B₁, hB₁0, hB₁⟩ := exists_connForm_bound A₁
    obtain ⟨B₂, hB₂0, hB₂⟩ := exists_connForm_bound (sec A₁)
    let B := max B₁ B₂
    let K := 12 * dSu2ToUnitsNorm * B
    have hex_δ : ∃ δ : ℝ, 0 < δ ∧
        gronwallBound 0 K (12 * dSu2ToUnitsNorm * δ) 1 < 2 := by
      have hgb0 : gronwallBound 0 K 0 1 = 0 := gronwallBound_ε0_δ0 K 1
      have hcont_δ : Continuous (fun δ : ℝ => gronwallBound 0 K (12 * dSu2ToUnitsNorm * δ) 1) :=
        (gronwallBound_continuous_ε 0 K 1).comp (continuous_const.mul continuous_id)
      have hlim : Tendsto (fun δ : ℝ => gronwallBound 0 K (12 * dSu2ToUnitsNorm * δ) 1)
          (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
        simpa [mul_zero, hgb0] using (hcont_δ.continuousAt (x := 0)).tendsto
      obtain ⟨r, hr_pos, hr⟩ := Metric.tendsto_nhds_nhds.mp hlim 2 (by norm_num)
      refine ⟨r / 2, half_pos hr_pos, ?_⟩
      have hdist_r : dist (r / 2) 0 < r := by
        rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr_pos)]
        linarith
      have hlt := hr hdist_r
      rw [Real.dist_eq, sub_zero] at hlt
      exact (le_abs_self _).trans_lt hlt
    obtain ⟨δ, hδ_pos, hδ_lt⟩ := hex_δ
    have hconn_cont : @Continuous SmoothSU2Connection3
        (Fin 3 → C(CompactSpace3, AdjointLieFiber su2Model TauCeti.SU2)) τ inferInstance connToC0 :=
      { isOpen_preimage := fun s hs => hτ_le (connToC0 ⁻¹' s) ⟨s, hs, rfl⟩ }
    have hconnσ_cont : @Continuous SmoothSU2Connection3
        (Fin 3 → C(CompactSpace3, AdjointLieFiber su2Model TauCeti.SU2)) τ inferInstance (connToC0 ∘ sec) :=
      hconn_cont.comp hsec_cont
    let U₁ : Set SmoothSU2Connection3 := connToC0 ⁻¹' Metric.ball (connToC0 A₁) δ
    let U₂ : Set SmoothSU2Connection3 := (connToC0 ∘ sec) ⁻¹' Metric.ball (connToC0 (sec A₁)) δ
    have hU_open : @IsOpen SmoothSU2Connection3 τ (U₁ ∩ U₂) :=
      (Metric.isOpen_ball.preimage hconn_cont).inter (Metric.isOpen_ball.preimage hconnσ_cont)
    have hA₁_mem : A₁ ∈ U₁ ∩ U₂ :=
      ⟨show connToC0 A₁ ∈ Metric.ball (connToC0 A₁) δ from Metric.mem_ball_self hδ_pos,
       show connToC0 (sec A₁) ∈ Metric.ball (connToC0 (sec A₁)) δ from Metric.mem_ball_self hδ_pos⟩
    refine Filter.mem_of_superset (hU_open.mem_nhds hA₁_mem) ?_
    intro A₂ ⟨h2₁, h2₂⟩
    have hdiff₁ : ∀ i : Fin 3, ∀ z : CompactSpace3, ‖connToC0 A₁ i z - connToC0 A₂ i z‖ ≤ δ := by
      intro i z
      have hball : dist (connToC0 A₂) (connToC0 A₁) < δ := Metric.mem_ball.mp h2₁
      have hi : dist (connToC0 A₂ i) (connToC0 A₁ i) < δ :=
        (dist_le_pi_dist (connToC0 A₂) (connToC0 A₁) i).trans_lt hball
      have hz : dist (connToC0 A₂ i z) (connToC0 A₁ i z) ≤ dist (connToC0 A₂ i) (connToC0 A₁ i) :=
        ContinuousMap.dist_apply_le_dist z
      rw [← dist_eq_norm, dist_comm]
      exact (hz.trans hi.le)
    have hdiff₂ : ∀ i : Fin 3, ∀ z : CompactSpace3,
        ‖connToC0 (sec A₁) i z - connToC0 (sec A₂) i z‖ ≤ δ := by
      intro i z
      have hball : dist (connToC0 (sec A₂)) (connToC0 (sec A₁)) < δ := Metric.mem_ball.mp h2₂
      have hi : dist (connToC0 (sec A₂) i) (connToC0 (sec A₁) i) < δ :=
        (dist_le_pi_dist (connToC0 (sec A₂)) (connToC0 (sec A₁)) i).trans_lt hball
      have hz : dist (connToC0 (sec A₂) i z) (connToC0 (sec A₁) i z) ≤
          dist (connToC0 (sec A₂) i) (connToC0 (sec A₁) i) :=
        ContinuousMap.dist_apply_le_dist z
      rw [← dist_eq_norm, dist_comm]
      exact (hz.trans hi.le)
    have hq_lt : ∀ z : CompactSpace3,
        ‖su2ToQuat ((gOf A₁)⁻¹.1 z) - su2ToQuat ((gOf A₂)⁻¹.1 z)‖ < 2 := fun z =>
      (quat_diff_le_gronwall (gOf A₁) (gOf A₂) A₁ (sec A₁) A₂ (sec A₂)
        (hgOf_spec A₁) (hgOf_spec A₂) B δ
        (fun i y => (hB₁ i y).trans (le_max_left _ _))
        (fun i y => (hB₂ i y).trans (le_max_right _ _))
        hdiff₁ hdiff₂ z).trans_lt hδ_lt
    have hwin_inv : su2Winding (gOf A₁)⁻¹ = su2Winding (gOf A₂)⁻¹ :=
      su2Winding_eq_of_quat_dist_lt_two (gOf A₁)⁻¹ (gOf A₂)⁻¹ hq_lt
    have hwin_eq : su2Winding (gOf A₂) = su2Winding (gOf A₁) := by
      rw [map_inv, map_inv] at hwin_inv
      exact (inv_injective hwin_inv).symm
    change su2Winding (gOf A₂) = n
    rw [hwin_eq, hA₁_eq]
  let _ : TopologicalSpace (Multiplicative ℤ) := ⊥
  have : DiscreteTopology (Multiplicative ℤ) := ⟨rfl⟩
  have : ConnectedSpace SmoothSU2Connection3 := hconn
  have hconst : ∀ A₁ A₂ : SmoothSU2Connection3, su2Winding (gOf A₁) = su2Winding (gOf A₂) := by
    intro A₁ A₂
    have hcl : IsClopen ((fun A => su2Winding (gOf A)) ⁻¹' {su2Winding (gOf A₁)}) :=
      (isClopen_discrete {su2Winding (gOf A₁)}).preimage hW_cont
    have hne : ((fun A => su2Winding (gOf A)) ⁻¹' {su2Winding (gOf A₁)}).Nonempty := ⟨A₁, rfl⟩
    have huniv : (fun A => su2Winding (gOf A)) ⁻¹' {su2Winding (gOf A₁)} = Set.univ :=
      hcl.eq_univ hne
    have hmem : A₂ ∈ (fun A => su2Winding (gOf A)) ⁻¹' {su2Winding (gOf A₁)} := by
      rw [huniv]; trivial
    exact hmem.symm
  obtain ⟨g₁, hg₁⟩ : ∃ g₁ : PointedSU2GaugeGroup3, su2Winding g₁ = Multiplicative.ofAdd (1 : ℤ) := by
    obtain ⟨g₁, hg₁⟩ := boundaryTrivialToPiThree_surjective su2Model TauCeti.SU2
      (su2PiThreeEquiv.symm (Multiplicative.ofAdd (1 : ℤ)))
    refine ⟨g₁, ?_⟩
    change su2PiThreeEquiv (boundaryTrivialToPiThree su2Model TauCeti.SU2 g₁) = _
    rw [hg₁, MulEquiv.apply_symm_apply]
  let A₀ : SmoothSU2Connection3 := su2FlatConnection3
  let A₁ : SmoothSU2Connection3 := pointedGaugeAct g₁ A₀
  have hsec_eq : sec A₁ = sec A₀ := by
    have h0_mem : sec A₀ ∈ S ∧ SmoothGaugeEquivalent A₀ (sec A₀) := hsec_mem A₀
    have h1_mem : sec A₁ ∈ S ∧ SmoothGaugeEquivalent A₀ (sec A₁) :=
      ⟨(hsec_mem A₁).1, smoothGaugeEquivalent_equiv.trans ⟨g₁, rfl⟩ (hsec_mem A₁).2⟩
    exact (hslice A₀).unique h1_mem h0_mem
  have hact_eq : pointedGaugeAct (gOf A₁ * g₁) A₀ = pointedGaugeAct (gOf A₀) A₀ := by
    rw [pointedGaugeAct_mul, hgOf_spec A₁, hsec_eq, hgOf_spec A₀]
  have hg_eq : gOf A₁ * g₁ = gOf A₀ := pointedGaugeAct_free _ _ A₀ hact_eq
  have hmul_w : su2Winding (gOf A₁) * su2Winding g₁ = su2Winding (gOf A₀) := by
    rw [← map_mul, hg_eq]
  rw [hconst A₁ A₀] at hmul_w
  have hg1_one : su2Winding g₁ = 1 := mul_left_cancel (hmul_w.trans (mul_one _).symm)
  rw [hg₁] at hg1_one
  have h10 : (1 : ℤ) = 0 := Multiplicative.ofAdd.injective hg1_one
  omega

theorem gribov_affine_interpolation_witness :
    ∃ (g₁ : PointedSU2GaugeGroup3),
      su2Winding g₁ = Multiplicative.ofAdd (1 : ℤ) ∧
      su2Winding g₁ ≠ 1 ∧
      ∃ γ : unitInterval → SmoothSU2Connection3,
        @Continuous unitInterval SmoothSU2Connection3 inferInstance c0ConnectionTopology γ ∧
        γ 0 = su2FlatConnection3 ∧
        γ 1 = pointedGaugeAct g₁ su2FlatConnection3 := by
  obtain ⟨g₁, hg₁⟩ := boundaryTrivialToPiThree_surjective su2Model TauCeti.SU2
    (su2PiThreeEquiv.symm (Multiplicative.ofAdd (1 : ℤ)))
  have hwin : su2Winding g₁ = Multiplicative.ofAdd (1 : ℤ) := by
    change su2PiThreeEquiv (boundaryTrivialToPiThree su2Model TauCeti.SU2 g₁) = _
    rw [hg₁, MulEquiv.apply_symm_apply]
  have hne : su2Winding g₁ ≠ 1 := by
    rw [hwin]
    intro h
    have h10 : (1 : ℤ) = 0 := Multiplicative.ofAdd.injective h
    omega
  let _ : TopologicalSpace SmoothSU2Connection3 := c0ConnectionTopology
  refine ⟨g₁, hwin, hne,
    fun t : unitInterval => (((t : ℝ) • (pointedGaugeAct g₁ su2FlatConnection3 -ᵥ su2FlatConnection3)) +ᵥ
      su2FlatConnection3),
    (continuous_affineLine_c0 su2FlatConnection3 (pointedGaugeAct g₁ su2FlatConnection3)).comp
      continuous_subtypeVal, ?_, ?_⟩
  · exact vadd_zero_smul_conn (pointedGaugeAct g₁ su2FlatConnection3 -ᵥ su2FlatConnection3) su2FlatConnection3
  · exact vadd_one_smul_vsub_conn su2FlatConnection3 (pointedGaugeAct g₁ su2FlatConnection3)

theorem abelian_circle_pi_three_trivial
    (g : boundaryTrivialGaugeSubgroup (𝓡 1) Circle) :
    boundaryTrivialToPiThree (𝓡 1) Circle g = 1 :=
  Circle.homotopyGroup_eq_one (1 : Circle) _

theorem smoothSU2Connection3_nontrivial : Nontrivial SmoothSU2Connection3 := by
  obtain ⟨g₁, _, hne, _⟩ := gribov_affine_interpolation_witness
  refine ⟨⟨su2FlatConnection3, pointedGaugeAct g₁ su2FlatConnection3, ?_⟩⟩
  intro heq
  have hg1 : g₁ = 1 :=
    pointedGaugeAct_free g₁ 1 su2FlatConnection3 (by rw [pointedGaugeAct_one]; exact heq.symm)
  rw [hg1, map_one] at hne
  exact hne rfl

theorem gribov_connectedness_is_necessary :
    ¬ GribovAdmissibleTopology (⊥ : TopologicalSpace SmoothSU2Connection3) ∧
      ∃ S : Set SmoothSU2Connection3,
        IsContinuousSmoothGaugeSlice (⊥ : TopologicalSpace SmoothSU2Connection3) S := by
  constructor
  · rintro ⟨hconn, _⟩
    let _ : TopologicalSpace SmoothSU2Connection3 := ⊥
    have : DiscreteTopology SmoothSU2Connection3 := ⟨rfl⟩
    have : ConnectedSpace SmoothSU2Connection3 := hconn
    have : Nontrivial SmoothSU2Connection3 := smoothSU2Connection3_nontrivial
    obtain ⟨A, B, hAB⟩ := exists_pair_ne SmoothSU2Connection3
    have hcl : IsClopen ({A} : Set SmoothSU2Connection3) :=
      ⟨isClosed_discrete _, isOpen_discrete _⟩
    have huniv : ({A} : Set SmoothSU2Connection3) = Set.univ :=
      hcl.eq_univ (Set.singleton_nonempty A)
    have hB : B ∈ ({A} : Set SmoothSU2Connection3) := by rw [huniv]; trivial
    exact hAB hB.symm
  · classical
    let _ : Setoid SmoothSU2Connection3 := ⟨SmoothGaugeEquivalent, smoothGaugeEquivalent_equiv⟩
    let σ : SmoothSU2Connection3 → SmoothSU2Connection3 := fun A => Quotient.out (Quotient.mk' A)
    have hσ_eq : ∀ A, SmoothGaugeEquivalent A (σ A) := fun A =>
      smoothGaugeEquivalent_equiv.symm (Quotient.exact (Quotient.out_eq (Quotient.mk' A)))
    have hσ_inv : ∀ {A B}, SmoothGaugeEquivalent A B → σ A = σ B := fun h =>
      congrArg Quotient.out (Quotient.sound h)
    refine ⟨Set.range σ, ⟨fun A => ⟨σ A, ⟨⟨A, rfl⟩, hσ_eq A⟩, ?_⟩, σ,
      fun A => ⟨⟨A, rfl⟩, hσ_eq A⟩, ?_⟩⟩
    · rintro A' ⟨⟨B, rfl⟩, hAB⟩
      exact (hσ_inv (smoothGaugeEquivalent_equiv.trans hAB
        (smoothGaugeEquivalent_equiv.symm (hσ_eq B)))).symm
    · let _ : TopologicalSpace SmoothSU2Connection3 := ⊥
      exact continuous_bot

theorem gribov_c0_upper_bound_is_necessary :
    ¬ GribovAdmissibleTopology (⊤ : TopologicalSpace SmoothSU2Connection3) ∧
      ∃ S : Set SmoothSU2Connection3,
        IsContinuousSmoothGaugeSlice (⊤ : TopologicalSpace SmoothSU2Connection3) S := by
  constructor
  · rintro ⟨_, hle⟩
    obtain ⟨g₁, _, hne, _⟩ := gribov_affine_interpolation_witness
    let A : SmoothSU2Connection3 := su2FlatConnection3
    let B : SmoothSU2Connection3 := pointedGaugeAct g₁ su2FlatConnection3
    have hne_c0 : connToC0 A ≠ connToC0 B := by
      intro hc
      obtain ⟨B₁, _, hB₁⟩ := exists_connForm_bound A
      obtain ⟨B₂, _, hB₂⟩ := exists_connForm_bound B
      let M := max B₁ B₂
      have hgron : ∀ x : CompactSpace3,
          ‖su2ToQuat (g₁⁻¹.1 x) - su2ToQuat ((1 : PointedSU2GaugeGroup3)⁻¹.1 x)‖ ≤ 0 := fun x => by
        have h := quat_diff_le_gronwall g₁ 1 A B A A rfl (pointedGaugeAct_one A) M 0
          (fun i z => (hB₁ i z).trans (le_max_left _ _))
          (fun i z => (hB₂ i z).trans (le_max_right _ _))
          (fun i z => by simp)
          (fun i z => by simp [hc]) x
        simpa only [pointedGaugeInvQuat, mul_zero, gronwallBound_ε0_δ0] using h
      have hinv_eq : g₁⁻¹ = (1 : PointedSU2GaugeGroup3)⁻¹ := by
        apply Subtype.ext
        apply ContMDiffMap.ext
        intro x
        apply su2ToQuat_injective
        have h0 := le_antisymm (hgron x) (norm_nonneg _)
        exact sub_eq_zero.mp (norm_eq_zero.mp h0)
      have hg1 : g₁ = 1 := inv_injective hinv_eq
      rw [hg1, map_one] at hne
      exact hne rfl
    let U : Set (Fin 3 → C(CompactSpace3, AdjointLieFiber su2Model TauCeti.SU2)) := {connToC0 A}ᶜ
    have hUopen : IsOpen U := isOpen_compl_singleton
    have hpre_open_c0 : @IsOpen SmoothSU2Connection3 c0ConnectionTopology (connToC0 ⁻¹' U) :=
      ⟨U, hUopen, rfl⟩
    have hpre_open_top : @IsOpen SmoothSU2Connection3 ⊤ (connToC0 ⁻¹' U) :=
      hle (connToC0 ⁻¹' U) hpre_open_c0
    let σInd : TopologicalSpace SmoothSU2Connection3 :=
      { IsOpen := fun s => s = ∅ ∨ s = Set.univ
        isOpen_univ := Or.inr rfl
        isOpen_inter := fun s t hs ht => by
          rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp
        isOpen_sUnion := fun S hS => by
          by_cases h : Set.univ ∈ S
          · exact Or.inr (Set.eq_univ_of_forall fun _ => ⟨Set.univ, h, trivial⟩)
          · left
            ext x
            simp only [Set.mem_sUnion, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
            intro t ht
            rcases hS t ht with rfl | rfl
            · exact id
            · exact absurd ht h }
    rcases (le_top (a := σInd)) (connToC0 ⁻¹' U) hpre_open_top with hemp | huniv
    · have hBmem : B ∈ connToC0 ⁻¹' U := by
        show connToC0 B ≠ connToC0 A
        exact hne_c0.symm
      rw [hemp] at hBmem
      exact hBmem
    · have hAmem : A ∈ connToC0 ⁻¹' U := by rw [huniv]; trivial
      exact hAmem rfl
  · classical
    let _ : Setoid SmoothSU2Connection3 := ⟨SmoothGaugeEquivalent, smoothGaugeEquivalent_equiv⟩
    let σ : SmoothSU2Connection3 → SmoothSU2Connection3 := fun A => Quotient.out (Quotient.mk' A)
    have hσ_eq : ∀ A, SmoothGaugeEquivalent A (σ A) := fun A =>
      smoothGaugeEquivalent_equiv.symm (Quotient.exact (Quotient.out_eq (Quotient.mk' A)))
    have hσ_inv : ∀ {A B}, SmoothGaugeEquivalent A B → σ A = σ B := fun h =>
      congrArg Quotient.out (Quotient.sound h)
    refine ⟨Set.range σ, ⟨fun A => ⟨σ A, ⟨⟨A, rfl⟩, hσ_eq A⟩, ?_⟩, σ,
      fun A => ⟨⟨A, rfl⟩, hσ_eq A⟩, ?_⟩⟩
    · rintro A' ⟨⟨B, rfl⟩, hAB⟩
      exact (hσ_inv (smoothGaugeEquivalent_equiv.trans hAB
        (smoothGaugeEquivalent_equiv.symm (hσ_eq B)))).symm
    · let _ : TopologicalSpace SmoothSU2Connection3 := ⊤
      exact continuous_top

assert_no_sorry gribovAdmissibleTopology_c0
assert_pure_kernel gribovAdmissibleTopology_c0
assert_no_sorry gribovAdmissibleTopology_inhabited
assert_pure_kernel gribovAdmissibleTopology_inhabited
assert_no_sorry pointedGaugeAct_free
assert_pure_kernel pointedGaugeAct_free
assert_no_sorry gribov_no_global_gauge
assert_pure_kernel gribov_no_global_gauge
assert_no_sorry gribov_affine_interpolation_witness
assert_pure_kernel gribov_affine_interpolation_witness
assert_no_sorry abelian_circle_pi_three_trivial
assert_pure_kernel abelian_circle_pi_three_trivial
assert_no_sorry smoothSU2Connection3_nontrivial
assert_pure_kernel smoothSU2Connection3_nontrivial
assert_no_sorry gribov_connectedness_is_necessary
assert_pure_kernel gribov_connectedness_is_necessary
assert_no_sorry gribov_c0_upper_bound_is_necessary
assert_pure_kernel gribov_c0_upper_bound_is_necessary

end

end SingerGribov3D

end PhysProof
