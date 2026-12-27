import PhysProof.Physics.QFT.Axioms.HermitianCyclicFields
import PhysProof.Physics.QFT.FreeField.FockPoincareStrongContinuity
import PhysProof.Physics.QFT.Reconstruction.BorchersSpace
import PhysProof.Physics.QFT.Reconstruction.JointSpectrum
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Topology.CompactOpen

/-! Wightman Theory of a Family of Distributions — The Hilbert space of a positive family with spectrum and a unique vacuum carries a Wightman theory with Hermitian cyclic fields and a strongly continuous Poincaré representation. -/

noncomputable section

open scoped PhysProof.GNS.PosForm

open scoped ComplexConjugate SchwartzMap InnerProductSpace

namespace PhysProof.GNS

def ptEquiv : Pt ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ).symm

def toPt : SchwartzSpace4 →L[ℝ] 𝓢(Pt, ℂ) :=
  complexify ∘L SchwartzMap.compCLMOfContinuousLinearEquiv ℝ ptEquiv

theorem toPt_apply (f : SchwartzSpace4) (x : Pt) :
    toPt f x = (f ((WithLp.equiv 2 (Fin 4 → ℝ)).symm x) : ℂ) := rfl

theorem conj_toPt (f : SchwartzSpace4) : (toPt f).conj = toPt f := conj_complexify _

theorem exists_toPt (f : 𝓢(Pt, ℂ)) : ∃ u v : SchwartzSpace4, toPt u + Complex.I • toPt v = f := by
  have h : ∀ g : 𝓢(Pt, ℝ), ∃ u : SchwartzSpace4, toPt u = complexify g := fun g =>
    ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℝ ptEquiv.symm g, SchwartzMap.ext fun _ => rfl⟩
  obtain ⟨u, hu⟩ := h (rePart f)
  obtain ⟨v, hv⟩ := h (imPart f)
  exact ⟨u, v, by rw [hu, hv, complexify_re_im]⟩

theorem actOne_toPt (g : PoincareCover) (f : SchwartzSpace4) :
    actOne g (toPt f) = toPt (poincareActTestFn g f) := SchwartzMap.ext fun _ => rfl

theorem fieldOp_add_test {ι : Type} [DecidableEq ι] (i : ι) (f g : 𝓢(Pt, ℂ)) :
    fieldOp i (f + g) = fieldOp i f + fieldOp i g := by
  refine DFinsupp.lhom_ext fun s h => ?_
  rw [LinearMap.add_apply, fieldOp_single, fieldOp_single, fieldOp_single,
    SchwartzMap.prependField_add_left]
  exact DFinsupp.single_add _ _ _

theorem fieldOp_smul_test {ι : Type} [DecidableEq ι] (i : ι) (c : ℂ) (f : 𝓢(Pt, ℂ)) :
    fieldOp i (c • f) = c • fieldOp i f := by
  refine DFinsupp.lhom_ext fun s h => ?_
  rw [LinearMap.smul_apply, fieldOp_single, fieldOp_single, SchwartzMap.prependField_smul_left]
  exact DFinsupp.single_smul _ _

theorem fieldOp_tail {ι : Type} [DecidableEq ι] {n : ℕ} (α : Fin (n + 1) → ι) (f : 𝓢(Pt, ℂ))
    (h : NTest n) :
    fieldOp (α 0) f (DFinsupp.single (⟨n, fun i => α i.succ⟩ : Word ι) h) =
      (DFinsupp.single (⟨n + 1, α⟩ : Word ι) (f.prependField h) : Borchers ι) := by
  have h1 : ∀ β : Fin (n + 1) → ι, β = α →
      (DFinsupp.single (⟨n + 1, β⟩ : Word ι) (f.prependField h) : Borchers ι) =
        DFinsupp.single (⟨n + 1, α⟩ : Word ι) (f.prependField h) := by
    rintro _ rfl
    rfl
  exact (fieldOp_single _ _ _ _).trans (h1 _ (Fin.cons_self_tail α))

def shift (a : Pt) : PoincareCover := (a, 1)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace WightmanData

variable (D : WightmanData ι)

abbrev Space : Type := D.posForm.Space

def vecSingle (s : Word ι) : NTest s.1 →ₗ[ℂ] D.Space :=
  D.posForm.vec ∘ₗ DFinsupp.lsingle (R := ℂ) (M := fun s : Word ι => NTest s.1) s

theorem inner_vecSingle (s t : Word ι) (f : NTest s.1) (h : NTest t.1) :
    ⟪D.vecSingle s f, D.vecSingle t h⟫_ℂ = D.pairing s t f h :=
  (D.posForm.inner_vec _ _).trans (D.sesq_single s t f h)

theorem continuous_vecSingle (s : Word ι) : Continuous (D.vecSingle s) := by
  have hq : Continuous fun f : NTest s.1 => ‖D.vecSingle s f‖ ^ 2 := by
    have h1 : ∀ f, ‖D.vecSingle s f‖ ^ 2 = (D.pairing s s f f).re := fun f => by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_vecSingle]
      rfl
    simp only [h1]
    exact Complex.continuous_re.comp ((D.W _ _).continuous.comp
      ((continuous_conjTensorProduct s.1 s.1).comp (continuous_id.prodMk continuous_id)))
  refine continuous_of_continuousAt_zero (D.vecSingle s).toAddMonoidHom ?_
  show Filter.Tendsto (D.vecSingle s) (nhds 0) (nhds (D.vecSingle s 0))
  rw [map_zero, tendsto_zero_iff_norm_tendsto_zero]
  have h2 := (Real.continuous_sqrt.comp hq).tendsto 0
  simp only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), map_zero, norm_zero] at h2
  rwa [zero_pow two_ne_zero, Real.sqrt_zero] at h2

theorem span_vecSingle :
    Submodule.span ℂ (⋃ s, Set.range (D.vecSingle s)) = D.posForm.dom := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨_, ⟨s, rfl⟩, f, rfl⟩
    exact D.posForm.vec_mem_dom _
  · rintro _ ⟨x, rfl⟩
    induction x using DFinsupp.induction with
    | h0 => rw [map_zero]; exact zero_mem _
    | ha s f x _ _ ih =>
      rw [map_add]
      exact add_mem (Submodule.subset_span (Set.mem_iUnion.mpr ⟨s, f, rfl⟩)) ih

theorem dense_span_vecSingle :
    Dense (Submodule.span ℂ (⋃ s, Set.range (D.vecSingle s)) : Set D.Space) := by
  rw [span_vecSingle]
  exact D.posForm.dense_dom

theorem separable_space : TopologicalSpace.SeparableSpace D.Space := by
  have h1 : TopologicalSpace.IsSeparable (⋃ s, Set.range (D.vecSingle s)) :=
    TopologicalSpace.IsSeparable.iUnion fun s =>
      have := separable_ntest s.1
      TopologicalSpace.isSeparable_range (D.continuous_vecSingle s)
  have h2 := (h1.span (R := ℂ)).closure
  rw [D.dense_span_vecSingle.closure_eq] at h2
  exact TopologicalSpace.isSeparable_univ_iff.mp h2

def vacuumVec : D.Space := D.posForm.vec vacuumB

theorem norm_vacuumVec : ‖D.vacuumVec‖ = 1 := by
  have h : ⟪D.vacuumVec, D.vacuumVec⟫_ℂ = 1 := by
    refine (D.inner_vecSingle emptyWord emptyWord vacuumTest vacuumTest).trans ?_
    refine (D.normalized _ _).trans ?_
    rw [SchwartzMap.conjTensorProduct_apply, vacuumTest_apply, vacuumTest_apply, map_one, mul_one]
  have h1 : ‖D.vacuumVec‖ ^ 2 = 1 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), h]
    exact Complex.one_re
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h1

def rep (g : PoincareCover) : D.Space →L[ℂ] D.Space := D.posForm.extend (D.actB g)

theorem rep_vec (g : PoincareCover) (x : Borchers ι) :
    D.rep g (D.posForm.vec x) = D.posForm.vec (D.actB g x) :=
  PosForm.extend_vec (D.actB_isometric g) x

theorem rep_mul (g h : PoincareCover) : D.rep (g * h) = D.rep g * D.rep h := by
  rw [rep, actB_mul]
  exact PosForm.extend_comp (D.actB_isometric g) (D.actB_isometric h)

theorem rep_one : D.rep 1 = 1 := by
  rw [rep, actB_one]
  exact PosForm.extend_id

theorem actB_translation (a : Pt) (s : Word ι) (h : NTest s.1) :
    D.actB (shift a) (DFinsupp.single s h) = DFinsupp.single s (act (shift a) s.1 h) := by
  obtain ⟨n, α⟩ := s
  refine (D.actB_single _ α h).trans ?_
  show ∑ β : Fin n → ι, D.spinWord 1 α β • _ = _
  simp only [spinWord_one, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

theorem act_translation (a : Pt) {n : ℕ} (h : NTest n) :
    act (shift a) n h = SchwartzMap.compSubConstCLM ℂ (fun _ => a) h := by
  refine SchwartzMap.ext fun x => ?_
  refine congrArg h (funext fun i => ?_)
  show lorentzAction (sl2c_to_lorentz 1)⁻¹ (x i - a) = x i - a
  rw [map_one, inv_one, lorentzAction, RestrictedLorentzGroup.one_val, Matrix.one_mulVec]

theorem continuous_rep (y : D.Space) : Continuous fun a : Pt => D.rep (shift a) y := by
  refine PosForm.continuous_extend_apply (fun a => D.actB_isometric (shift a)) (fun x y => ?_) y
  refine borchers_induction₂ (P := fun x y =>
    Continuous fun a : Pt => D.sesq x (D.actB (shift a) y)) ?_ ?_ ?_ ?_ ?_ x y
  · intro y; simp only [map_zero, LinearMap.zero_apply]; exact continuous_const
  · intro x; simp only [map_zero]; exact continuous_const
  · intro x x' y h h'; simp only [map_add, LinearMap.add_apply]; exact h.add h'
  · intro x y y' h h'; simp only [map_add]; exact h.add h'
  · intro s t f h
    simp only [actB_translation, sesq_single, act_translation]
    exact (D.W _ _).continuous.comp ((continuous_conjTensorProduct s.1 t.1).comp
      (continuous_const.prodMk ((continuous_translate h).comp
        (continuous_pi fun _ => continuous_id))))

theorem translation_add (a b : Pt) : shift (a + b) = shift a * shift b := by
  refine Prod.ext ?_ (one_mul 1).symm
  show a + b = a + lorentzAction (sl2c_to_lorentz 1) b
  rw [map_one, lorentzAction, RestrictedLorentzGroup.one_val, Matrix.one_mulVec]

theorem rep_translation_add (a b : Pt) : D.rep (shift (a + b)) = D.rep (shift a) * D.rep (shift b) := by
  rw [translation_add, rep_mul]

theorem rep_translation_zero : D.rep (shift 0) = 1 := D.rep_one

def unitary (g : PoincareCover) : UnitaryOp D.Space where
  toClm := D.rep g
  inner_preserving := PosForm.inner_extend (D.actB_isometric g)
  surjective := fun y => ⟨D.rep g⁻¹ y, by
    show (D.rep g * D.rep g⁻¹) y = y
    rw [← rep_mul, mul_inv_cancel, rep_one]
    rfl⟩

def group (μ : Fin 4) : StronglyContUnitaryGroup D.Space where
  U t := D.unitary (shift (Pi.single μ t))
  map_zero := UnitaryOp.ext' (by
    show D.rep (shift (Pi.single μ 0)) = 1
    rw [Pi.single_zero]
    exact D.rep_translation_zero)
  map_add s t := by
    show D.rep (shift (Pi.single μ (s + t))) = D.rep (shift (Pi.single μ s)) * D.rep (shift (Pi.single μ t))
    rw [Pi.single_add, rep_translation_add]
  strong_continuity x := (D.continuous_rep x).comp (continuous_single (A := fun _ : Fin 4 => ℝ) μ)

theorem commuting : CommutingGroups.Commuting D.group := by
  intro μ ν s t x
  show (D.rep (shift (Pi.single μ s)) * D.rep (shift (Pi.single ν t))) x =
    (D.rep (shift (Pi.single ν t)) * D.rep (shift (Pi.single μ s))) x
  rw [← rep_translation_add, ← rep_translation_add, add_comm]

theorem translate_group (a : Pt) : CommutingGroups.translate D.group a = D.rep (shift a) := by
  show D.rep (shift (Pi.single 0 (a 0))) * D.rep (shift (Pi.single 1 (a 1))) *
    D.rep (shift (Pi.single 2 (a 2))) * D.rep (shift (Pi.single 3 (a 3))) = _
  rw [← rep_translation_add, ← rep_translation_add, ← rep_translation_add]
  congr 2
  conv_rhs => rw [← Finset.univ_sum_single a, Fin.sum_univ_four]

def Spectral : Prop :=
  ∀ (s t : Word ι) (f : NTest s.1) (h : NTest t.1) (φ : 𝓢(Fin 4 → ℝ, ℂ)),
    (∀ p ∈ forwardLightCone, φ p = 0) →
      ∫ a : Fin 4 → ℝ,
        (∫ p, φ p * Complex.exp (-(Complex.I * ∑ μ, (a μ : ℂ) * (p μ : ℂ)))) *
          D.pairing s t f (act (a, 1) t.1 h) = 0

def UniqueVacuum : Prop :=
  ∀ ψ : D.posForm.Space, (∀ g, D.posForm.extend (D.actB g) ψ = ψ) →
    ∃ c : ℂ, ψ = c • D.posForm.vec vacuumB

def EntireBoost : Prop :=
  ∃ B : ℂ → Matrix ι ι ℂ, (∀ i j, Differentiable ℂ fun z => B z i j) ∧
    ∀ t : ℝ, B t = D.spin (zBoost t)

variable {D}

theorem nontrivial_space : Nontrivial D.Space :=
  ⟨D.vacuumVec, 0, fun h => by
    have h1 := D.norm_vacuumVec
    rw [h, norm_zero] at h1
    exact zero_ne_one h1⟩

theorem isClosed_forwardLightCone : IsClosed forwardLightCone := by
  have h : Continuous fun p : Fin 4 → ℝ => lorentzInner p p := by
    unfold lorentzInner
    fun_prop
  exact (isClosed_le continuous_const (continuous_apply 0)).inter (isClosed_le h continuous_const)

theorem exists_joint_cone (hD : D.Spectral) :
    ∃ J : CommutingGroups.Joint D.group,
      ∀ (S : Set (Fin 4 → ℝ)) (hS : MeasurableSet S), S ⊆ forwardLightConeᶜ →
        J.pvm.proj S hS = OrthogonalProjection.zero := by
  have := nontrivial_space (D := D)
  obtain ⟨J⟩ := CommutingGroups.exists_joint D.group D.commuting
  refine ⟨J, CommutingGroups.support_criterion J _ isClosed_forwardLightCone _
    D.dense_span_vecSingle ?_⟩
  intro x hx y hy φ hφ
  obtain ⟨s, f, rfl⟩ := Set.mem_iUnion.mp hx
  obtain ⟨t, h, rfl⟩ := Set.mem_iUnion.mp hy
  refine Eq.trans (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun a => ?_))
    (hD s t f h φ hφ)
  refine congrArg (_ * ·) ?_
  show ⟪D.vecSingle s f, CommutingGroups.translate D.group a (D.vecSingle t h)⟫_ℂ = _
  rw [translate_group, ← inner_vecSingle]
  refine congrArg (⟪D.vecSingle s f, ·⟫_ℂ) ?_
  exact (D.rep_vec _ _).trans (congrArg D.posForm.vec (D.actB_translation a t h))

variable (D)

def field (i : ι) (f : 𝓢(Pt, ℂ)) : D.posForm.dom →ₗ[ℂ] D.posForm.dom :=
  PosForm.descend (D.fieldOp_adjointable i f)

theorem field_toDom (i : ι) (f : 𝓢(Pt, ℂ)) (x : Borchers ι) :
    D.field i f (D.posForm.toDom x) = D.posForm.toDom (fieldOp i f x) :=
  PosForm.descend_toDom _ x

theorem rep_mem_dom (g : PoincareCover) (x : D.posForm.dom) :
    D.rep g (x : D.Space) ∈ D.posForm.dom := by
  obtain ⟨x, rfl⟩ := D.posForm.exists_toDom x
  exact D.rep_vec g x ▸ D.posForm.vec_mem_dom _

theorem covariance (g : PoincareCover) (i : ι) (f : 𝓢(Pt, ℂ)) (x : D.posForm.dom) :
    D.rep g (D.field i f x : D.Space) =
      ∑ j, D.spin g.2 i j •
        (D.field j (actOne g f) ⟨D.rep g (x : D.Space), D.rep_mem_dom g x⟩ : D.Space) := by
  obtain ⟨x, rfl⟩ := D.posForm.exists_toDom x
  have h : (⟨D.rep g (D.posForm.toDom x : D.Space), D.rep_mem_dom g _⟩ : D.posForm.dom) =
      D.posForm.toDom (D.actB g x) := Subtype.ext (D.rep_vec g x)
  rw [h]
  simp only [field_toDom]
  refine (D.rep_vec g _).trans ?_
  rw [actB_fieldOp, map_sum]
  exact Finset.sum_congr rfl fun j _ => map_smul _ _ _

theorem locality_field (i j : ι) (f h : 𝓢(Pt, ℂ))
    (hfh : ∀ x y, f x ≠ 0 → h y ≠ 0 → Spacelike x y) (x : D.posForm.dom) :
    D.field i f (D.field j h x) = D.field j h (D.field i f x) := by
  obtain ⟨x, rfl⟩ := D.posForm.exists_toDom x
  simp only [field_toDom]
  exact Subtype.ext (D.locality_vec i j f h hfh x)

variable {D}

def theory (hS : D.Spectral) (hU : D.UniqueVacuum) : WightmanTheory ι D.posForm.Space where
  separable := D.separable_space
  commonDomain := D.posForm.dom
  domain_dense := D.posForm.dense_dom
  vacuum := D.vacuumVec
  vacuum_in_domain := D.posForm.vec_mem_dom _
  vacuum_norm := D.norm_vacuumVec
  poincareRep := D.rep
  poincareRep_mul := D.rep_mul
  poincareRep_one := D.rep_one
  poincareRep_unitary g := PosForm.inner_extend (D.actB_isometric g)
  vacuum_invariant g := (D.rep_vec g _).trans (congrArg _ (D.actB_vacuum g))
  vacuum_unique := hU
  energyMomentumOp μ := (D.group μ).generator
  momentum_selfAdjoint μ := stones_theorem_reverse (D.group μ)
  translations_generated μ := ⟨D.group μ, fun _ => rfl, subset_rfl, subset_rfl⟩
  spectralMeasureH := ⟨(exists_joint_cone hS).choose.pvm.marginalPVMB 0,
    (exists_joint_cone hS).choose.represents 0⟩
  jointSpectralMeasure := (exists_joint_cone hS).choose
  spectralCondition := (exists_joint_cone hS).choose_spec
  fieldMap i f := D.field i (toPt f)
  spinRep A i j := D.spin A i j
  poincareRep_domain := D.rep_mem_dom
  covariance g i f x := by
    rw [D.covariance g i (toPt f) x, actOne_toPt]
  locality i j f h hfh := D.locality_field i j _ _ fun x y hx hy =>
    hfh ((WithLp.equiv 2 (Fin 4 → ℝ)).symm x) ((WithLp.equiv 2 (Fin 4 → ℝ)).symm y)
      (fun h0 => hx ((toPt_apply f x).trans (congrArg Complex.ofReal h0)))
      (fun h0 => hy ((toPt_apply h y).trans (congrArg Complex.ofReal h0)))

variable (hS : D.Spectral) (hU : D.UniqueVacuum)

theorem fieldWord_ofFn {n : ℕ} (α : Fin n → ι) (f : Fin n → SchwartzSpace4) :
    (theory hS hU).fieldWord (List.ofFn fun i => (α i, f i)) =
      D.posForm.toDom (DFinsupp.single (⟨n, α⟩ : Word ι)
        (SchwartzMap.productTensor fun i => toPt (f i))) := by
  induction n with
  | zero =>
    rw [List.ofFn_zero, WightmanTheory.fieldWord_nil, Subsingleton.elim α Fin.elim0]
    rfl
  | succ n ih =>
    rw [List.ofFn_succ, WightmanTheory.fieldWord_cons, ih (fun i => α i.succ) fun i => f i.succ]
    exact (D.field_toDom _ _ _).trans (congrArg _ (fieldOp_tail α _ _))

theorem smearedWightmanFunction_eq {n : ℕ} (α : Fin n → ι) (f : Fin n → SchwartzSpace4) :
    smearedWightmanFunction (theory hS hU) (List.ofFn fun i => (α i, f i)) =
      D.W n α (SchwartzMap.productTensor fun i => toPt (f i)) := by
  have h := congrArg (fun x : D.posForm.dom => ⟪D.vacuumVec, (x : D.Space)⟫_ℂ)
    (fieldWord_ofFn hS hU α f)
  refine h.trans ((D.inner_vecSingle emptyWord ⟨n, α⟩ _ _).trans ?_)
  refine D.W_cast (Nat.zero_add n) _ _ (fun i => ?_) _ _ fun x => ?_
  · rw [append_eq_dite, dite_eq_right (Nat.not_lt_zero _)]
    rfl
  · rw [SchwartzMap.conjTensorProduct_apply, vacuumTest_apply, map_one, one_mul]
    refine congrArg _ (funext fun j => congrArg x (Fin.ext ?_))
    exact (Nat.zero_add _).symm

theorem fieldMap_eq (i : ι) (f : SchwartzSpace4) (x : D.posForm.dom) :
    (theory hS hU).fieldMap i f x = D.field i (toPt f) x := rfl

theorem field_mem_vacuumDomain (i : ι) (f : 𝓢(Pt, ℂ)) (x : Borchers ι)
    (hx : D.posForm.vec x ∈ (theory hS hU).vacuumDomain) :
    D.posForm.vec (fieldOp i f x) ∈ (theory hS hU).vacuumDomain := by
  obtain ⟨u, v, rfl⟩ := exists_toPt f
  have h : ∀ w, D.posForm.vec (fieldOp i (toPt w) x) ∈ (theory hS hU).vacuumDomain := fun w => by
    have h1 := (theory hS hU).fieldMap_mem_vacuumDomain i w (D.posForm.toDom x) hx
    rw [fieldMap_eq, field_toDom] at h1
    exact h1
  rw [fieldOp_add_test, fieldOp_smul_test, LinearMap.add_apply, LinearMap.smul_apply, map_add,
    map_smul]
  exact add_mem (h u) (Submodule.smul_mem _ _ (h v))

theorem product_mem_vacuumDomain {n : ℕ} (α : Fin n → ι) (f : Fin n → 𝓢(Pt, ℂ)) :
    D.vecSingle ⟨n, α⟩ (SchwartzMap.productTensor f) ∈ (theory hS hU).vacuumDomain := by
  induction n with
  | zero =>
    rw [Subsingleton.elim α Fin.elim0, Subsingleton.elim f Fin.elim0]
    exact (theory hS hU).vacuum_mem_vacuumDomain
  | succ n ih =>
    have h := field_mem_vacuumDomain hS hU (α 0) (f 0) _ (ih (fun i => α i.succ) fun i => f i.succ)
    exact congrArg D.posForm.vec (fieldOp_tail α (f 0) (SchwartzMap.productTensor fun i =>
      f i.succ)) ▸ h

theorem dense_vacuumDomain : Dense ((theory hS hU).vacuumDomain : Set D.Space) := by
  set K := (theory hS hU).vacuumDomain.topologicalClosure with hK
  have h1 : ∀ s, Set.range (D.vecSingle s) ⊆ (K : Set D.Space) := by
    rintro ⟨n, α⟩ _ ⟨f, rfl⟩
    have hle : Submodule.span ℂ (Set.range
        (SchwartzMap.productTensor : (Fin n → 𝓢(Pt, ℂ)) → NTest n)) ≤
          K.comap (D.vecSingle ⟨n, α⟩) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨g, rfl⟩
      exact Submodule.le_topologicalClosure _ (product_mem_vacuumDomain hS hU α g)
    have hcl : IsClosed ((K.comap (D.vecSingle ⟨n, α⟩) : Submodule ℂ (NTest n)) :
        Set (NTest n)) :=
      (Submodule.isClosed_topologicalClosure _).preimage (D.continuous_vecSingle ⟨n, α⟩)
    exact hcl.closure_subset_iff.mpr hle (dense_productTensor n f)
  have h2 : Dense (K : Set D.Space) :=
    D.dense_span_vecSingle.mono (Submodule.span_le.mpr (Set.iUnion_subset h1))
  have h3 := h2.closure_eq
  rw [hK, Submodule.topologicalClosure_coe, closure_closure] at h3
  exact dense_iff_closure_eq.mpr h3

theorem exists_hermitianCyclicFields (hB : D.EntireBoost) :
    ∃ hF : HermitianCyclicFields (theory hS hU), hF.starIndex = id := by
  obtain ⟨B, hBd, hBt⟩ := hB
  refine ⟨{
    starIndex := id
    starIndex_involutive := fun _ => rfl
    hermitian := fun i f ψ χ => ?_
    tempered := fun i ψ χ => ?_
    cyclic := dense_vacuumDomain hS hU
    complexBoost := B
    complexBoost_differentiable := hBd
    complexBoost_ofReal := hBt }, rfl⟩
  · refine (PosForm.inner_descend (D.fieldOp_adjointable i (toPt f)) ψ χ).trans ?_
    obtain ⟨y, rfl⟩ := D.posForm.exists_toDom χ
    rw [PosForm.descend_toDom, id, fieldMap_eq, field_toDom, conj_toPt]
  · obtain ⟨y, rfl⟩ := D.posForm.exists_toDom χ
    have hc : ∀ y : Borchers ι, ∃ T : 𝓢(Pt, ℂ) →L[ℝ] D.Space,
        ∀ f, T f = D.posForm.vec (fieldOp i f y) := by
      intro y
      induction y using DFinsupp.induction with
      | h0 => exact ⟨0, fun f => by rw [map_zero, map_zero]; rfl⟩
      | ha s h y _ _ ih =>
        obtain ⟨T, hT⟩ := ih
        let L : NTest (s.1 + 1) →L[ℂ] D.Space :=
          ⟨D.vecSingle (consWord i s), D.continuous_vecSingle (consWord i s)⟩
        refine ⟨(L ∘L SchwartzMap.prependFieldCLMLeft h).restrictScalars ℝ + T, fun f => ?_⟩
        rw [map_add, map_add, ← hT f, fieldOp_single]
        rfl
    obtain ⟨T, hT⟩ := hc y
    refine ⟨((innerSL ℂ (ψ : D.Space)).restrictScalars ℝ ∘L T) ∘L toPt, fun f => ?_⟩
    rw [fieldMap_eq, field_toDom]
    exact congrArg (⟪(ψ : D.Space), ·⟫_ℂ) (hT (toPt f))

end WightmanData

end PhysProof.GNS

end

noncomputable section

open Filter Topology
open scoped SchwartzMap

namespace PhysProof.GNS

variable {X E F : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace E]

omit [NormedSpace ℝ E] in
theorem weighted_uniform {G : Type*} [NormedAddCommGroup G] {Φ : X → E → G}
    (hΦ : Continuous fun p : X × E => Φ p.1 p.2) (x₀ : X) (k : ℕ) {C : ℝ}
    (hC : ∀ᶠ x in 𝓝 x₀, ∀ v, ‖v‖ ^ (k + 1) * ‖Φ x v‖ ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 x₀, ∀ v, ‖v‖ ^ k * ‖Φ x v - Φ x₀ v‖ ≤ ε := by
  have hC0 : 0 ≤ C := (by positivity : (0 : ℝ) ≤ _).trans (hC.self_of_nhds 0)
  let R : ℝ := 2 * C / ε + 1
  have hR : 0 < R := by positivity
  have hu : TendstoUniformlyOn Φ (Φ x₀) (𝓝 x₀) (Metric.closedBall 0 R) := by
    let c : C(X, C(E, G)) := ContinuousMap.curry ⟨fun p : X × E => Φ p.1 p.2, hΦ⟩
    exact ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp (c.continuous.tendsto x₀)
      _ (isCompact_closedBall 0 R)
  have h1 := Metric.tendstoUniformlyOn_iff.mp hu (ε / R ^ k) (by positivity)
  filter_upwards [hC, h1] with x hx h2 v
  rcases le_or_gt ‖v‖ R with hv | hv
  · have h3 := h2 v (by simpa using hv)
    rw [dist_comm, dist_eq_norm] at h3
    calc ‖v‖ ^ k * ‖Φ x v - Φ x₀ v‖ ≤ R ^ k * (ε / R ^ k) := by gcongr
      _ = ε := by field_simp
  · have h3 : ‖v‖ * (‖v‖ ^ k * ‖Φ x v - Φ x₀ v‖) ≤ 2 * C := by
      have h4 := norm_sub_le (Φ x v) (Φ x₀ v)
      have h5 := hx v
      have h6 := hC.self_of_nhds v
      calc ‖v‖ * (‖v‖ ^ k * ‖Φ x v - Φ x₀ v‖) = ‖v‖ ^ (k + 1) * ‖Φ x v - Φ x₀ v‖ := by ring
        _ ≤ ‖v‖ ^ (k + 1) * (‖Φ x v‖ + ‖Φ x₀ v‖) := by gcongr
        _ ≤ 2 * C := by linarith
    have h7 : 2 * C ≤ R * ε := by
      simp only [R]
      field_simp
      linarith
    by_contra hlt
    rw [not_le] at hlt
    have h8 : R * ε < ‖v‖ * (‖v‖ ^ k * ‖Φ x v - Φ x₀ v‖) := mul_lt_mul'' hv hlt hR.le hε.le
    linarith

theorem continuous_linearFlow (L : X → E ≃L[ℝ] E)
    (hL : Continuous fun x => (L x : E →L[ℝ] E)) (hL' : Continuous fun x => ((L x).symm : E →L[ℝ] E))
    (f : 𝓢(E, F)) :
    Continuous fun x => SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (L x) f := by
  refine continuous_iff_continuousAt.mpr fun x₀ => ?_
  refine ((schwartz_withSeminorms ℝ E F).tendsto_nhds _ _).mpr fun ⟨k, l⟩ ε hε => ?_
  let Φ : X → E → ContinuousMultilinearMap ℝ (fun _ : Fin l => E) F := fun x =>
    iteratedFDeriv ℝ l (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (L x) f)
  have hf : ∀ x v, Φ x v =
      (iteratedFDeriv ℝ l f (L x v)).compContinuousLinearMap fun _ => (L x : E →L[ℝ] E) := fun x v =>
    (L x : E →L[ℝ] E).iteratedFDeriv_comp_right (f.smooth ⊤) v (mod_cast le_top)
  have hc : Continuous fun p : X × E => Φ p.1 p.2 := by
    simp only [hf]
    have h1 : Continuous fun p : X × E => iteratedFDeriv ℝ l f (L p.1 p.2) :=
      ((f.smooth ⊤).continuous_iteratedFDeriv (mod_cast le_top)).comp
        ((hL.comp continuous_fst).clm_apply continuous_snd)
    have h2 : Continuous fun p : X × E => ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear
        ℝ (fun _ : Fin l => E) (fun _ : Fin l => E) F fun _ => (L p.1 : E →L[ℝ] E) :=
      (ContinuousMultilinearMap.cont _).comp (continuous_pi fun _ => hL.comp continuous_fst)
    exact h2.clm_apply h1
  let M : ℝ := ‖(L x₀ : E →L[ℝ] E)‖ + ‖((L x₀).symm : E →L[ℝ] E)‖ + 1
  have hM : ∀ᶠ x in 𝓝 x₀, ‖(L x : E →L[ℝ] E)‖ ≤ M ∧ ‖((L x).symm : E →L[ℝ] E)‖ ≤ M := by
    have h1 := (hL.norm.tendsto x₀).eventually (gt_mem_nhds (show _ < M by
      simp only [M]; linarith [norm_nonneg ((L x₀).symm : E →L[ℝ] E)]))
    have h2 := (hL'.norm.tendsto x₀).eventually (gt_mem_nhds (show _ < M by
      simp only [M]; linarith [norm_nonneg (L x₀ : E →L[ℝ] E)]))
    filter_upwards [h1, h2] with x h h' using ⟨h.le, h'.le⟩
  have hM0 : 0 ≤ M := by positivity
  have hb : ∀ᶠ x in 𝓝 x₀, ∀ v, ‖v‖ ^ (k + 1) * ‖Φ x v‖ ≤
      M ^ (k + 1) * (SchwartzMap.seminorm ℝ (k + 1) l f * M ^ l) := by
    filter_upwards [hM] with x ⟨h, h'⟩ v
    have h1 : ‖v‖ ≤ M * ‖L x v‖ := by
      have h2 := ((L x).symm : E →L[ℝ] E).le_opNorm (L x v)
      rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at h2
      exact h2.trans (by gcongr)
    have h3 : ‖Φ x v‖ ≤ ‖iteratedFDeriv ℝ l f (L x v)‖ * M ^ l := by
      rw [hf]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      gcongr
    calc ‖v‖ ^ (k + 1) * ‖Φ x v‖
        ≤ (M * ‖L x v‖) ^ (k + 1) * (‖iteratedFDeriv ℝ l f (L x v)‖ * M ^ l) := by gcongr
      _ = M ^ (k + 1) * ((‖L x v‖ ^ (k + 1) * ‖iteratedFDeriv ℝ l f (L x v)‖) * M ^ l) := by
          rw [mul_pow]; ring
      _ ≤ _ := by gcongr; exact f.le_seminorm ℝ (k + 1) l _
  filter_upwards [weighted_uniform hc x₀ k hb (half_pos hε)] with x hx
  refine lt_of_le_of_lt (SchwartzMap.seminorm_le_bound ℝ k l _ (half_pos hε).le fun v => ?_)
    (half_lt_self hε)
  refine le_trans (le_of_eq ?_) (hx v)
  congr 2
  exact iteratedFDeriv_sub_apply ((SchwartzMap.smooth _ _).contDiffAt) ((SchwartzMap.smooth _ _).contDiffAt)

end PhysProof.GNS

end

noncomputable section

open scoped PhysProof.GNS.PosForm

open Filter Topology
open scoped ComplexConjugate SchwartzMap InnerProductSpace

open PhysProof.FockAntiunitary

namespace PhysProof.GNS

def cover (a : Pt) (A : SL2C) : PoincareCover := (a, A)

def flow (n : ℕ) (A : SL2C) : (Fin n → Pt) ≃L[ℝ] (Fin n → Pt) :=
  ContinuousLinearEquiv.piCongrRight fun _ => lorentzEquiv (sl2c_to_lorentz A)

theorem continuous_lorentz_val : Continuous fun A : SL2C => (sl2c_to_lorentz A).val :=
  continuous_subtypeVal.comp FockAntiunitary.continuous_sl2c_to_lorentz

theorem continuous_flow (n : ℕ) :
    Continuous fun A : SL2C => (flow n A : (Fin n → Pt) →L[ℝ] (Fin n → Pt)) := by
  refine continuous_clm_apply.mpr fun x => continuous_pi fun i => ?_
  show Continuous fun A : SL2C => ((sl2c_to_lorentz A)⁻¹).val.mulVec (x i)
  have h : Continuous fun A : SL2C => ((sl2c_to_lorentz A⁻¹)).val :=
    continuous_lorentz_val.comp continuous_inv
  simp only [map_inv] at h
  exact h.matrix_mulVec continuous_const

theorem continuous_flow_symm (n : ℕ) :
    Continuous fun A : SL2C => ((flow n A).symm : (Fin n → Pt) →L[ℝ] (Fin n → Pt)) := by
  refine continuous_clm_apply.mpr fun x => continuous_pi fun i => ?_
  show Continuous fun A : SL2C => (sl2c_to_lorentz A).val.mulVec (x i)
  exact continuous_lorentz_val.matrix_mulVec continuous_const

theorem act_lorentz (A : SL2C) {n : ℕ} (f : NTest n) :
    act (cover 0 A) n f = SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (flow n A) f :=
  SchwartzMap.ext fun x => congrArg f (funext fun i =>
    congrArg (lorentzEquiv (sl2c_to_lorentz A)) (sub_zero (x i)))

theorem continuous_act_lorentz {n : ℕ} (f : NTest n) : Continuous fun A : SL2C => act (cover 0 A) n f := by
  simp only [act_lorentz]
  exact continuous_linearFlow (flow n) (continuous_flow n) (continuous_flow_symm n) f

namespace WightmanData

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : WightmanData ι)

theorem continuous_rep_lorentz (hD : ∀ i j, Continuous fun A => D.spin A i j) (y : D.Space) :
    Continuous fun A : SL2C => D.rep (cover 0 A) y := by
  refine PosForm.continuous_extend_apply (fun A => D.actB_isometric (cover 0 A)) (fun x y => ?_) y
  refine borchers_induction₂ (P := fun x y =>
    Continuous fun A : SL2C => D.sesq x (D.actB (cover 0 A) y)) ?_ ?_ ?_ ?_ ?_ x y
  · intro y; simp only [map_zero, LinearMap.zero_apply]; exact continuous_const
  · intro x; simp only [map_zero]; exact continuous_const
  · intro x x' y h h'; simp only [map_add, LinearMap.add_apply]; exact h.add h'
  · intro x y y' h h'; simp only [map_add]; exact h.add h'
  · rintro s ⟨n, α⟩ f h
    simp only [actB_single, map_sum, map_smul, sesq_single, smul_eq_mul]
    refine continuous_finsetSum _ fun β _ => Continuous.mul ?_ ?_
    · exact continuous_finsetProd _ fun i _ => hD _ _
    · exact (D.W _ _).continuous.comp ((continuous_conjTensorProduct s.1 n).comp
        (continuous_const.prodMk (continuous_act_lorentz h)))

theorem rep_split (a : Pt) (A : SL2C) : D.rep (cover a A) = D.rep (shift a) * D.rep (cover 0 A) := by
  rw [← rep_mul]
  refine congrArg D.rep (Prod.ext ?_ (one_mul A).symm)
  show a = a + lorentzAction (sl2c_to_lorentz 1) 0
  rw [lorentzAction, Matrix.mulVec_zero, add_zero]

theorem continuous_rep_joint (hD : ∀ i j, Continuous fun A => D.spin A i j) (y : D.Space) :
    Continuous fun p : Pt × SL2C => D.rep (cover p.1 p.2) y := by
  refine continuous_iff_continuousAt.mpr fun p₀ => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have h1 := tendsto_iff_norm_sub_tendsto_zero.mp
    (((D.continuous_rep_lorentz hD y).comp continuous_snd).tendsto p₀)
  have h2 := tendsto_iff_norm_sub_tendsto_zero.mp
    (((D.continuous_rep (D.rep (cover 0 p₀.2) y)).comp continuous_fst).tendsto p₀)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun p => ?_) (by simpa using h1.add h2)
  have h3 : D.rep (cover p.1 p.2) y - D.rep (cover p₀.1 p₀.2) y =
      D.rep (shift p.1) (D.rep (cover 0 p.2) y - D.rep (cover 0 p₀.2) y) +
        (D.rep (shift p.1) (D.rep (cover 0 p₀.2) y) - D.rep (shift p₀.1) (D.rep (cover 0 p₀.2) y)) := by
    rw [rep_split, rep_split D p₀.1, map_sub]
    exact (sub_add_sub_cancel _ _ _).symm
  rw [h3]
  refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) le_rfl)
  exact ((D.rep (shift p.1)).toLinearMap.isometryOfInner (D.unitary (shift p.1)).inner_preserving).norm_map _

end WightmanData

end PhysProof.GNS

end
