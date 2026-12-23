import PhysProof.Analysis.UnboundedOperator.TwoSheetedL2
import PhysProof.Physics.QFT.FreeField.FockJointSpectralMeasure
import PhysProof.Physics.QFT.FreeField.PCTStatementControls

/-! Charged Free Scalar Field — Two sheets of the mass shell carry a non-Hermitian field and its adjoint, and the repaired PCT law holds for the pair. -/

noncomputable section
open MeasureTheory Filter
open scoped Topology

namespace PhysProof.ChargedScalarField
open BoseFockSpace TwoSheetedL2

attribute [local instance] sigmaFinite_doubled

section algebra

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem sum_delta_smul (b : Bool) (v : Bool → V) :
    ∑ c, (if b = c then (1 : ℂ) else 0) • v c = v b := by
  simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem recover_first (A B : V) :
    (1 / 2 : ℂ) • ((A + Complex.I • B) + (A + (-Complex.I) • B)) = A := by
  have h : (A + Complex.I • B) + (A + (-Complex.I) • B) = (2 : ℂ) • A := by
    rw [neg_smul, two_smul]
    abel
  have hc : (1 / 2 : ℂ) * 2 = 1 := by norm_num
  rw [h, smul_smul, hc, one_smul]

theorem recover_second (A B : V) :
    (-Complex.I / 2) • ((A + Complex.I • B) - (A + (-Complex.I) • B)) = B := by
  have h : (A + Complex.I • B) - (A + (-Complex.I) • B) = (2 * Complex.I) • B := by
    rw [neg_smul, two_mul, add_smul]
    abel
  have hc : -Complex.I / 2 * (2 * Complex.I) = 1 := by
    linear_combination (-1 : ℂ) * Complex.I_sq
  rw [h, smul_smul, hc, one_smul]

theorem mem_of_combinations (S : Submodule ℂ V) {A B : V} (h₁ : A + Complex.I • B ∈ S)
    (h₂ : A + (-Complex.I) • B ∈ S) : A ∈ S ∧ B ∈ S := by
  constructor
  · have h := S.smul_mem (1 / 2 : ℂ) (S.add_mem h₁ h₂)
    rwa [recover_first] at h
  · have h := S.smul_mem (-Complex.I / 2) (S.sub_mem h₁ h₂)
    rwa [recover_second] at h

variable {R : Type*} [Ring R] [Algebra ℂ R] {A₁ A₂ B₁ B₂ K : R}

theorem commute_combination (c d : ℂ) (h11 : Commute A₁ B₁) (h12 : Commute A₁ B₂)
    (h21 : Commute A₂ B₁) (h22 : Commute A₂ B₂) :
    Commute (A₁ + c • A₂) (B₁ + d • B₂) :=
  Commute.add_left (Commute.add_right h11 (Commute.smul_right h12 d))
    (Commute.smul_left (Commute.add_right h21 (Commute.smul_right h22 d)) c)

theorem commute_of_equal_commutators {c : ℂ} (hc : c * c = -1)
    (h11 : A₁ * B₁ = B₁ * A₁ + K) (h22 : A₂ * B₂ = B₂ * A₂ + K)
    (h12 : A₁ * B₂ = B₂ * A₁) (h21 : A₂ * B₁ = B₁ * A₂) :
    (A₁ + c • A₂) * (B₁ + c • B₂) = (B₁ + c • B₂) * (A₁ + c • A₂) := by
  simp only [add_mul, mul_add, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, hc, h11,
    h22, h12, h21, neg_smul, one_smul]
  abel

end algebra

def chargeCoeff : Bool → ℂ
  | true => Complex.I
  | false => -Complex.I

theorem conj_chargeCoeff (b : Bool) : starRingEnd ℂ (chargeCoeff b) = chargeCoeff (!b) := by
  cases b <;> simp [chargeCoeff]

theorem chargeCoeff_mul_self (b : Bool) : chargeCoeff b * chargeCoeff b = -1 := by
  cases b <;> simp [chargeCoeff]

section shell

variable (m : ℝ) (hm : 0 < m)

abbrev Shell : Type := Lp ℂ 2 (massShellMeasure m hm)

def shellVector (f : SchwartzSpace4) : Shell m hm := massShellRestriction m hm f

def shellAction (g : PoincareCover) : Shell m hm →ₗᵢ[ℂ] Shell m hm :=
  FockAntiunitary.poincareOneParticle m hm g

def shellConjugation : AntiunitaryInvolution (Shell m hm) := MassShellConjugation.involution m hm

theorem shellVector_add (f g : SchwartzSpace4) :
    shellVector m hm (f + g) = shellVector m hm f + shellVector m hm g :=
  massShellRestriction_add m hm f g

theorem shellVector_smul (r : ℝ) (f : SchwartzSpace4) :
    shellVector m hm (r • f) = (r : ℂ) • shellVector m hm f :=
  massShellRestriction_smul m hm r f

theorem continuous_shellVector : Continuous (shellVector m hm) :=
  FreeScalarCompactSmearingApproximation.continuous_massShellRestriction m hm

theorem dense_span_shellVector :
    Dense ((Submodule.span ℂ (Set.range (shellVector m hm))) : Set (Shell m hm)) :=
  Submodule.dense_iff_topologicalClosure_eq_top.mpr (massShellRestriction_dense_span m hm)

theorem shellAction_vector (g : PoincareCover) (f : SchwartzSpace4) :
    shellAction m hm g (shellVector m hm f) = shellVector m hm (poincareActTestFn g f) :=
  FockAntiunitary.poincareOneParticle_restriction m hm g f

theorem shellAction_mul (g₁ g₂ : PoincareCover) :
    shellAction m hm (g₁ * g₂) = (shellAction m hm g₁).comp (shellAction m hm g₂) :=
  FockAntiunitary.poincareOneParticle_mul m hm g₁ g₂

theorem shellAction_one : shellAction m hm 1 = LinearIsometry.id :=
  FockAntiunitary.poincareOneParticle_one m hm

theorem shellConjugation_vector (f : SchwartzSpace4) :
    (shellConjugation m hm).toFun (shellVector m hm f) =
      shellVector m hm (totalReflect f) :=
  MassShellConjugation.conjugate_restriction m hm f

theorem shellConjugation_action (g : PoincareCover) (u : Shell m hm) :
    (shellConjugation m hm).toFun (shellAction m hm g u) =
      shellAction m hm ((-g.1 : MinkowskiSpace), g.2) ((shellConjugation m hm).toFun u) :=
  FockAntiunitary.conjugate_poincareOneParticle m hm g u

theorem shellVector_inner_comm (f g : SchwartzSpace4)
    (hsep : ∀ x y : EuclideanSpace ℝ (Fin 4), f.toFun x ≠ 0 → g.toFun y ≠ 0 →
      lorentzInner (WithLp.equiv 2 (Fin 4 → ℝ) x - WithLp.equiv 2 (Fin 4 → ℝ) y)
        (WithLp.equiv 2 (Fin 4 → ℝ) x - WithLp.equiv 2 (Fin 4 → ℝ) y) > 0) :
    (inner ℂ (shellVector m hm f) (shellVector m hm g) : ℂ) =
      inner ℂ (shellVector m hm g) (shellVector m hm f) :=
  (oneParticle_inner_eq_swap_iff_im_eq_zero m hm (massShellRestriction m hm f)
    (massShellRestriction m hm g)).mpr
      (PauliJordan.im_massShell_inner_eq_zero_of_spacelike m hm f g hsep)

def translation (i : Fin 4) (t : ℝ) : PoincareCover :=
  ((Pi.single i t : MinkowskiSpace), (1 : SL2C))

theorem poincareOneParticle_translation (i : Fin 4) (t : ℝ) :
    (FockAntiunitary.poincareOneParticle m hm (translation i t)).toContinuousLinearMap =
      UnboundedOperator.phaseL2 (massShellCoordinateFrequency m hm i)
        (massShellCoordinateFrequency_measurable m hm i) t := by
  apply massShellRestriction_ext m hm
  intro f
  exact (FockAntiunitary.poincareOneParticle_restriction m hm (translation i t) f).trans
    (massShellRestriction_coordinateTranslation_eq_phaseL2 m hm i t f)

theorem shellAction_translation (i : Fin 4) (t : ℝ) (u : Shell m hm) :
    shellAction m hm (translation i t) u =
      UnboundedOperator.phaseL2 (massShellCoordinateFrequency m hm i)
        (massShellCoordinateFrequency_measurable m hm i) t u :=
  DFunLike.congr_fun (poincareOneParticle_translation m hm i t) u

end shell

section oneParticle

variable (m : ℝ) (hm : 0 < m)

abbrev OneParticle : Type := Lp ℂ 2 (doubled (massShellMeasure m hm))

def label (b : Bool) (f : SchwartzSpace4) : OneParticle m hm :=
  TwoSheetedL2.single (massShellMeasure m hm) b (shellVector m hm f)

theorem label_add (b : Bool) (f g : SchwartzSpace4) :
    label m hm b (f + g) = label m hm b f + label m hm b g := by
  unfold label
  rw [shellVector_add, map_add]

theorem label_smul (b : Bool) (r : ℝ) (f : SchwartzSpace4) :
    label m hm b (r • f) = (r : ℂ) • label m hm b f := by
  unfold label
  rw [shellVector_smul, map_smul]

theorem continuous_label (b : Bool) : Continuous (label m hm b) :=
  (TwoSheetedL2.single (massShellMeasure m hm) b).continuous.comp (continuous_shellVector m hm)

theorem dense_span_label :
    Dense ((Submodule.span ℂ (Set.range fun i : Bool × SchwartzSpace4 =>
      label m hm i.1 i.2)) : Set (OneParticle m hm)) :=
  dense_span_single (massShellMeasure m hm) (shellVector m hm) (dense_span_shellVector m hm)

theorem label_inner_comm (a b : Bool) (f g : SchwartzSpace4)
    (hsep : ∀ x y : EuclideanSpace ℝ (Fin 4), f.toFun x ≠ 0 → g.toFun y ≠ 0 →
      lorentzInner (WithLp.equiv 2 (Fin 4 → ℝ) x - WithLp.equiv 2 (Fin 4 → ℝ) y)
        (WithLp.equiv 2 (Fin 4 → ℝ) x - WithLp.equiv 2 (Fin 4 → ℝ) y) > 0) :
    (inner ℂ (label m hm a f) (label m hm b g) : ℂ) =
      inner ℂ (label m hm b g) (label m hm a f) := by
  by_cases h : a = b
  · subst h
    exact (inner_single_self _ a _ _).trans
      ((shellVector_inner_comm m hm f g hsep).trans (inner_single_self _ a _ _).symm)
  · exact (inner_single_of_ne _ h _ _).trans (inner_single_of_ne _ (Ne.symm h) _ _).symm

def oneParticleRep (g : PoincareCover) : OneParticle m hm →ₗᵢ[ℂ] OneParticle m hm :=
  double (massShellMeasure m hm) (shellAction m hm g)

theorem oneParticleRep_label (g : PoincareCover) (b : Bool) (f : SchwartzSpace4) :
    oneParticleRep m hm g (label m hm b f) = label m hm b (poincareActTestFn g f) :=
  (double_single _ (shellAction m hm g) b (shellVector m hm f)).trans
    (congrArg (fun u => TwoSheetedL2.single (massShellMeasure m hm) b u)
      (shellAction_vector m hm g f))

theorem oneParticleRep_mul (g₁ g₂ : PoincareCover) :
    oneParticleRep m hm (g₁ * g₂) =
      (oneParticleRep m hm g₁).comp (oneParticleRep m hm g₂) :=
  (congrArg (double (massShellMeasure m hm)) (shellAction_mul m hm g₁ g₂)).trans
    (double_comp _ _ _)

theorem oneParticleRep_one : oneParticleRep m hm 1 = LinearIsometry.id :=
  (congrArg (double (massShellMeasure m hm)) (shellAction_one m hm)).trans (double_id _)

def momentumMap (i : Fin 4) (q : EuclideanSpace ℝ (Fin 3) × Bool) : ℝ :=
  massShellCoordinateFrequency m hm i q.1

theorem measurable_momentumMap (i : Fin 4) : Measurable (momentumMap m hm i) :=
  (massShellCoordinateFrequency_measurable m hm i).comp measurable_fst

theorem oneParticleRep_translation (i : Fin 4) (t : ℝ) :
    oneParticleRep m hm (translation i t) =
      SymmetricL2Realization.phaseIsometry (doubled (massShellMeasure m hm))
        (momentumMap m hm i) (measurable_momentumMap m hm i) t := by
  refine LinearIsometry.ext fun F => ext_slice (massShellMeasure m hm) fun b => ?_
  exact (slice_double _ (shellAction m hm (translation i t)) b F).trans
    ((shellAction_translation m hm i t _).trans
      (slice_phaseL2 _ (massShellCoordinateFrequency m hm i)
        (massShellCoordinateFrequency_measurable m hm i) t b F).symm)

theorem total_mem_forwardLightCone (n : ℕ) (p : Fin n → EuclideanSpace ℝ (Fin 3) × Bool) :
    FockJointSpectralMeasure.total (momentumMap m hm) n p ∈ forwardLightCone := by
  have hshell : ∀ (i : Fin 4) (q : EuclideanSpace ℝ (Fin 3)),
      massShellCoordinateFrequency m hm i q = 2 * Real.pi * MassShellLorentz.shell m q i := by
    intro i q
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · rfl
  have h : FockJointSpectralMeasure.total (momentumMap m hm) n p =
      MassShellSpectrum.totalMomentum m n fun j => (p j).1 := by
    funext i
    have hsum : ∑ j, massShellCoordinateFrequency m hm i (p j).1 =
        ∑ j, 2 * Real.pi * MassShellLorentz.shell m (p j).1 i :=
      Finset.sum_congr rfl fun j _ => hshell i (p j).1
    exact hsum
  rw [h]
  exact MassShellSpectrum.totalMomentum_mem_forwardLightCone m n _

theorem label_weakMixing (i j : Bool × SchwartzSpace4) :
    Tendsto (fun t : ℝ => (inner ℂ (label m hm i.1 i.2)
      (oneParticleRep m hm (translation (0 : Fin 3).succ t) (label m hm j.1 j.2)) : ℂ))
      atTop (𝓝 0) := by
  obtain ⟨b, f⟩ := i
  obtain ⟨c, g⟩ := j
  refine Tendsto.congr (fun t => congrArg (fun u : OneParticle m hm =>
    (inner ℂ (label m hm b f) u : ℂ))
      (oneParticleRep_label m hm (translation (0 : Fin 3).succ t) c g).symm) ?_
  by_cases hbc : b = c
  · subst hbc
    refine Tendsto.congr (fun t => (inner_single_self (massShellMeasure m hm) b _ _).symm) ?_
    exact massShellRestriction_spatialTranslation_weakMixing m hm 0 f g
  · exact Tendsto.congr (fun t => (inner_single_of_ne (massShellMeasure m hm) hbc _ _).symm)
      tendsto_const_nhds

end oneParticle

section theory

variable (m : ℝ) (hm : 0 < m)

abbrev Fock : Type := BoseFockSpace (OneParticle m hm)

abbrev domain : Submodule ℂ (Fock m hm) := finiteParticle (OneParticle m hm)

theorem separableSpace : TopologicalSpace.SeparableSpace (Fock m hm) := by
  have h2 : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have hs : SecondCountableTopology (OneParticle m hm) :=
    MeasureTheory.Lp.SecondCountableTopology
  have hd : TopologicalSpace.SeparableSpace (OneParticle m hm) :=
    TopologicalSpace.SecondCountableTopology.to_separableSpace
  infer_instance

def rep (g : PoincareCover) : Fock m hm →L[ℂ] Fock m hm :=
  secondQuantization (OneParticle m hm) (oneParticleRep m hm g)

theorem rep_mul (g₁ g₂ : PoincareCover) : rep m hm (g₁ * g₂) = rep m hm g₁ * rep m hm g₂ :=
  (congrArg (secondQuantization (OneParticle m hm)) (oneParticleRep_mul m hm g₁ g₂)).trans
    (secondQuantization_comp (OneParticle m hm) _ _)

theorem rep_one : rep m hm 1 = 1 :=
  (congrArg (secondQuantization (OneParticle m hm)) (oneParticleRep_one m hm)).trans
    (secondQuantization_id (OneParticle m hm))

theorem rep_mem_domain (g : PoincareCover) {x : Fock m hm} (hx : x ∈ domain m hm) :
    rep m hm g x ∈ domain m hm :=
  secondQuantization_mem_finiteParticle (OneParticle m hm) (oneParticleRep m hm g) hx

theorem rep_segalField (g : PoincareCover) (b : Bool) (f : SchwartzSpace4) {x : Fock m hm}
    (hx : x ∈ domain m hm) :
    rep m hm g (segalField (label m hm b f) x) =
      segalField (label m hm b (poincareActTestFn g f)) (rep m hm g x) :=
  (secondQuantization_segalField (OneParticle m hm) (oneParticleRep m hm g)
    (label m hm b f) hx).trans
      (congrArg (fun u : OneParticle m hm => segalField u (rep m hm g x))
        (oneParticleRep_label m hm g b f))

theorem vacuum_unique (ψ : Fock m hm) (hψ : ∀ g, rep m hm g ψ = ψ) :
    ∃ c : ℂ, ψ = c • vacuum (OneParticle m hm) :=
  FockWeakMixing.eq_smul_vacuum_of_indexed_weakMixing_covariance (OneParticle m hm) atTop
    (fun i : Bool × SchwartzSpace4 => label m hm i.1 i.2) (dense_span_label m hm)
    (fun t : ℝ => oneParticleRep m hm (translation (0 : Fin 3).succ t))
    (fun t : ℝ => rep m hm (translation (0 : Fin 3).succ t))
    (fun t => secondQuantization_vacuum (OneParticle m hm) _)
    (fun t i x hx => secondQuantization_segalField (OneParticle m hm) _ _ hx)
    (label_weakMixing m hm) ψ fun t => hψ _

def realField (b : Bool) (f : SchwartzSpace4) : domain m hm →ₗ[ℂ] domain m hm where
  toFun x := ⟨segalField (label m hm b f) (x : Fock m hm),
    segalField_preserve_finiteParticles _ x.2⟩
  map_add' x y := Subtype.ext (segalField_map_add _ x.2 y.2)
  map_smul' c x := Subtype.ext (segalField_map_smul _ c x.2)

def field (b : Bool) (f : SchwartzSpace4) : domain m hm →ₗ[ℂ] domain m hm :=
  realField m hm true f + chargeCoeff b • realField m hm false f

theorem field_apply (b : Bool) (f : SchwartzSpace4) (x : domain m hm) :
    (field m hm b f x : Fock m hm) = segalField (label m hm true f) (x : Fock m hm) +
      chargeCoeff b • segalField (label m hm false f) (x : Fock m hm) := rfl

theorem field_covariance (g : PoincareCover) (b : Bool) (f : SchwartzSpace4)
    (x : domain m hm) :
    rep m hm g (field m hm b f x : Fock m hm) =
      (field m hm b (poincareActTestFn g f)
        ⟨rep m hm g (x : Fock m hm), rep_mem_domain m hm g x.2⟩ : Fock m hm) := by
  rw [field_apply, field_apply]
  refine ((rep m hm g).map_add _ _).trans
    (congrArg₂ (· + ·) (rep_segalField m hm g true f x.2) ?_)
  exact ((rep m hm g).map_smul _ _).trans
    (congrArg (fun z : Fock m hm => chargeCoeff b • z) (rep_segalField m hm g false f x.2))

theorem commute_realField (a b : Bool) (f g : SchwartzSpace4)
    (hinner : (inner ℂ (label m hm a f) (label m hm b g) : ℂ) =
      inner ℂ (label m hm b g) (label m hm a f)) :
    Commute (realField m hm a f : Module.End ℂ (domain m hm)) (realField m hm b g) :=
  (commute_iff_eq _ _).mpr (LinearMap.ext fun x =>
    Subtype.ext (segalField_comm_of_inner_eq _ _ hinner x.2))

theorem field_locality (a b : Bool) (f g : SchwartzSpace4)
    (hsep : ∀ x y : EuclideanSpace ℝ (Fin 4), f.toFun x ≠ 0 → g.toFun y ≠ 0 →
      lorentzInner (WithLp.equiv 2 (Fin 4 → ℝ) x - WithLp.equiv 2 (Fin 4 → ℝ) y)
        (WithLp.equiv 2 (Fin 4 → ℝ) x - WithLp.equiv 2 (Fin 4 → ℝ) y) > 0)
    (x : domain m hm) :
    field m hm a f (field m hm b g x) = field m hm b g (field m hm a f x) := by
  have h : ∀ c d, Commute (realField m hm c f : Module.End ℂ (domain m hm))
      (realField m hm d g) := fun c d =>
    commute_realField m hm c d f g (label_inner_comm m hm c d f g hsep)
  exact DFunLike.congr_fun (commute_combination (chargeCoeff a) (chargeCoeff b)
    (h true true) (h true false) (h false true) (h false false)).eq x

def theory : WightmanTheory Bool (Fock m hm) where
  separable := separableSpace m hm
  commonDomain := domain m hm
  domain_dense := finiteParticle_dense (OneParticle m hm)
  vacuum := vacuum (OneParticle m hm)
  vacuum_in_domain := vacuum_mem_finiteParticle (OneParticle m hm)
  vacuum_norm := vacuum_norm (OneParticle m hm)
  poincareRep := rep m hm
  poincareRep_mul := rep_mul m hm
  poincareRep_one := rep_one m hm
  poincareRep_unitary := fun g x y =>
    secondQuantization_inner (OneParticle m hm) (oneParticleRep m hm g) x y
  vacuum_invariant := fun g => secondQuantization_vacuum (OneParticle m hm) (oneParticleRep m hm g)
  vacuum_unique := vacuum_unique m hm
  energyMomentumOp := FockJointSpectralMeasure.momentum (doubled (massShellMeasure m hm))
    (momentumMap m hm) (measurable_momentumMap m hm)
  momentum_selfAdjoint := FockJointSpectralMeasure.momentum_selfAdjoint
    (doubled (massShellMeasure m hm)) (momentumMap m hm) (measurable_momentumMap m hm)
  translations_generated := fun i =>
    ⟨FockJointSpectralMeasure.translationGroup (doubled (massShellMeasure m hm))
      (momentumMap m hm) (measurable_momentumMap m hm) i, fun t =>
        (FockJointSpectralMeasure.translationGroup_apply (doubled (massShellMeasure m hm))
          (momentumMap m hm) (measurable_momentumMap m hm) i t).trans
          (congrArg (secondQuantization (OneParticle m hm))
            (oneParticleRep_translation m hm i t).symm),
      Set.Subset.rfl, Set.Subset.rfl⟩
  spectralMeasureH := FockJointSpectralMeasure.energySpectralMeasure
    (doubled (massShellMeasure m hm)) (momentumMap m hm) (measurable_momentumMap m hm)
  jointSpectralMeasure := FockJointSpectralMeasure.jointSpectralMeasure
    (doubled (massShellMeasure m hm)) (momentumMap m hm) (measurable_momentumMap m hm)
  spectralCondition := fun S hS hcone =>
    FockJointSpectralMeasure.pvm_eq_zero (doubled (massShellMeasure m hm)) (momentumMap m hm)
      (measurable_momentumMap m hm) S hS fun n p hp =>
        hcone hp (total_mem_forwardLightCone m hm n p)
  fieldMap := field m hm
  spinRep := fun _ a b => if a = b then 1 else 0
  poincareRep_domain := fun g x => rep_mem_domain m hm g x.2
  covariance := fun g b f x =>
    (field_covariance m hm g b f x).trans (sum_delta_smul b fun c =>
      (field m hm c (poincareActTestFn g f)
        ⟨rep m hm g (x : Fock m hm), rep_mem_domain m hm g x.2⟩ : Fock m hm)).symm
  locality := fun a b f g hsep x => field_locality m hm a b f g hsep x

end theory

section hypotheses

variable (m : ℝ) (hm : 0 < m)

theorem field_hermitian (b : Bool) (f : SchwartzSpace4) (ψ χ : domain m hm) :
    (inner ℂ (field m hm b f ψ : Fock m hm) (χ : Fock m hm) : ℂ) =
      inner ℂ (ψ : Fock m hm) (field m hm (!b) f χ : Fock m hm) := by
  rw [field_apply, field_apply]
  exact PCTStatementControls.inner_add_adjoint
    (segalField_symmetric (label m hm true f) ψ.2 χ.2)
    (PCTStatementControls.inner_smul_adjoint (conj_chargeCoeff b)
      (segalField_symmetric (label m hm false f) ψ.2 χ.2))

def matrixElement (b : Bool) (ψ : Fock m hm) {χ : Fock m hm} (hχ : χ ∈ domain m hm) :
    SchwartzSpace4 →L[ℝ] ℂ where
  toFun f := inner ℂ ψ (segalField (label m hm b f) χ)
  map_add' f g :=
    (congrArg (fun z : Fock m hm => (inner ℂ ψ z : ℂ))
      ((congrArg (fun u : OneParticle m hm => segalField u χ) (label_add m hm b f g)).trans
        (segalField_add_left (label m hm b f) (label m hm b g) hχ))).trans
          (inner_add_right (𝕜 := ℂ) (E := Fock m hm) ψ _ _)
  map_smul' r f :=
    ((congrArg (fun z : Fock m hm => (inner ℂ ψ z : ℂ))
      ((congrArg (fun u : OneParticle m hm => segalField u χ) (label_smul m hm b r f)).trans
        (segalField_smul_real r (label m hm b f) hχ))).trans
          (inner_smul_right (𝕜 := ℂ) (E := Fock m hm) ψ _ _)).trans Complex.real_smul.symm
  cont := (PCTStatementControls.continuous_inner_segalField ψ hχ).comp (continuous_label m hm b)

theorem field_tempered (b : Bool) (ψ χ : domain m hm) :
    ∃ T : SchwartzSpace4 →L[ℝ] ℂ, ∀ f,
      T f = (inner ℂ (ψ : Fock m hm) (field m hm b f χ : Fock m hm) : ℂ) :=
  ⟨matrixElement m hm true (ψ : Fock m hm) χ.2 +
    chargeCoeff b • matrixElement m hm false (ψ : Fock m hm) χ.2, fun f => by
      rw [field_apply]
      exact PCTStatementControls.inner_combination (chargeCoeff b)
        (segalField (label m hm true f) (χ : Fock m hm))
        (segalField (label m hm false f) (χ : Fock m hm)) (ψ : Fock m hm)⟩

theorem realField_mem_vacuumDomain (b : Bool) (f : SchwartzSpace4) (x : domain m hm)
    (hx : (x : Fock m hm) ∈ (theory m hm).vacuumDomain) :
    segalField (label m hm b f) (x : Fock m hm) ∈ (theory m hm).vacuumDomain := by
  have ht : (field m hm true f x : Fock m hm) ∈ (theory m hm).vacuumDomain :=
    (theory m hm).fieldMap_mem_vacuumDomain true f x hx
  have hf : (field m hm false f x : Fock m hm) ∈ (theory m hm).vacuumDomain :=
    (theory m hm).fieldMap_mem_vacuumDomain false f x hx
  rw [field_apply] at ht hf
  have h := mem_of_combinations (theory m hm).vacuumDomain
    (A := segalField (label m hm true f) (x : Fock m hm))
    (B := segalField (label m hm false f) (x : Fock m hm)) ht hf
  cases b with
  | true => exact h.1
  | false => exact h.2

theorem segalWord_mem_vacuumDomain (fs : List (Bool × SchwartzSpace4)) :
    segalWord (OneParticle m hm) (fs.map fun i => label m hm i.1 i.2) ∈
      (theory m hm).vacuumDomain := by
  induction fs with
  | nil => exact (theory m hm).vacuum_mem_vacuumDomain
  | cons i fs ih =>
    have h := realField_mem_vacuumDomain m hm i.1 i.2
      ⟨segalWord (OneParticle m hm) (fs.map fun i => label m hm i.1 i.2),
        segalWord_mem_finiteParticle (OneParticle m hm) _⟩ ih
    exact h

theorem cyclic : Dense ((theory m hm).vacuumDomain : Set (Fock m hm)) := by
  have hle : Submodule.span ℂ (Set.range fun fs : List (Bool × SchwartzSpace4) =>
      segalWord (OneParticle m hm) (fs.map fun i => label m hm i.1 i.2)) ≤
        (theory m hm).vacuumDomain := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨fs, rfl⟩
    exact segalWord_mem_vacuumDomain m hm fs
  exact (dense_span_range_segalWord_map (OneParticle m hm)
    (fun i : Bool × SchwartzSpace4 => label m hm i.1 i.2) (dense_span_label m hm)).mono
      fun x hx => hle hx

def fields : HermitianCyclicFields (theory m hm) where
  starIndex := not
  starIndex_involutive := Bool.not_not
  hermitian := field_hermitian m hm
  tempered := field_tempered m hm
  cyclic := cyclic m hm
  complexBoost := fun _ => 1
  complexBoost_differentiable := fun _ _ => differentiable_const _
  complexBoost_ofReal := fun _ => by
    ext a b
    exact Matrix.one_apply

theorem pctMatrix_eq_one : (fields m hm).pctMatrix = 1 := by
  have h : Matrix.of ((theory m hm).spinRep (zRotation Real.pi)) = 1 := by
    ext a b
    exact Matrix.one_apply.symm
  unfold HermitianCyclicFields.pctMatrix
  rw [h, one_mul]
  rfl

end hypotheses

section pct

variable (m : ℝ) (hm : 0 < m)

def oneParticleConjugation : AntiunitaryInvolution (OneParticle m hm) :=
  doubleInvolution (massShellMeasure m hm) (shellConjugation m hm)

theorem oneParticleConjugation_label (b : Bool) (f : SchwartzSpace4) :
    (oneParticleConjugation m hm).toFun (label m hm b f) = label m hm b (totalReflect f) :=
  (doubleInvolution_single _ (shellConjugation m hm) b (shellVector m hm f)).trans
    (congrArg (fun u => TwoSheetedL2.single (massShellMeasure m hm) b u)
      (shellConjugation_vector m hm f))

theorem oneParticleConjugation_rep (g : PoincareCover) (F : OneParticle m hm) :
    (oneParticleConjugation m hm).toFun (oneParticleRep m hm g F) =
      oneParticleRep m hm ((-g.1 : MinkowskiSpace), g.2)
        ((oneParticleConjugation m hm).toFun F) := by
  refine ext_slice (massShellMeasure m hm) fun b => ?_
  refine (slice_doubleInvolution _ (shellConjugation m hm) b _).trans ?_
  refine (congrArg (shellConjugation m hm).toFun
    (slice_double _ (shellAction m hm g) b F)).trans ?_
  refine (shellConjugation_action m hm g _).trans ?_
  refine Eq.trans ?_
    (slice_double _ (shellAction m hm ((-g.1 : MinkowskiSpace), g.2)) b _).symm
  exact congrArg (fun u => shellAction m hm ((-g.1 : MinkowskiSpace), g.2) u)
    (slice_doubleInvolution _ (shellConjugation m hm) b F).symm

def cptOperator : CPTOperator (Fock m hm) where
  toFun := (FockAntiunitary.involution (OneParticle m hm) (oneParticleConjugation m hm)).toFun
  antilinear :=
    (FockAntiunitary.involution (OneParticle m hm) (oneParticleConjugation m hm)).antilinear
  antiunitary :=
    (FockAntiunitary.involution (OneParticle m hm) (oneParticleConjugation m hm)).antiunitary
  involution :=
    (FockAntiunitary.involution (OneParticle m hm) (oneParticleConjugation m hm)).involution

theorem cpt_vacuum :
    (cptOperator m hm).toFun (vacuum (OneParticle m hm)) = vacuum (OneParticle m hm) :=
  FockAntiunitary.lift_vacuum (OneParticle m hm) (oneParticleConjugation m hm)

theorem cpt_rep (g : PoincareCover) (v : Fock m hm) :
    (cptOperator m hm).toFun (rep m hm g v) =
      rep m hm ((-g.1 : MinkowskiSpace), g.2) ((cptOperator m hm).toFun v) :=
  FockAntiunitary.lift_secondQuantization (OneParticle m hm) (oneParticleConjugation m hm) _ _
    (oneParticleConjugation_rep m hm g) v

theorem cpt_mem_domain {v : Fock m hm} (hv : v ∈ domain m hm) :
    (cptOperator m hm).toFun v ∈ domain m hm :=
  FockAntiunitary.lift_mem_finiteParticle (OneParticle m hm) (oneParticleConjugation m hm) hv

theorem cpt_segalField (b : Bool) (f : SchwartzSpace4) {x : Fock m hm} (hx : x ∈ domain m hm) :
    (cptOperator m hm).toFun (segalField (label m hm b f) x) =
      segalField (label m hm b (totalReflect f)) ((cptOperator m hm).toFun x) :=
  (FockAntiunitary.lift_segalField (OneParticle m hm) (oneParticleConjugation m hm)
    (label m hm b f) hx).trans
      (congrArg (fun u : OneParticle m hm => segalField u ((cptOperator m hm).toFun x))
        (oneParticleConjugation_label m hm b f))

theorem cpt_field (b : Bool) (f : SchwartzSpace4) (x : domain m hm) :
    (cptOperator m hm).toFun (field m hm b f x : Fock m hm) =
      (field m hm (!b) (totalReflect f)
        ⟨(cptOperator m hm).toFun (x : Fock m hm), cpt_mem_domain m hm x.2⟩ : Fock m hm) := by
  rw [field_apply, field_apply]
  refine ((cptOperator m hm).toAntiunitaryInvolution.map_add _ _).trans
    (congrArg₂ (· + ·) (cpt_segalField m hm true f x.2) ?_)
  refine ((cptOperator m hm).toAntiunitaryInvolution.map_smulc _ _).trans ?_
  rw [conj_chargeCoeff]
  exact congrArg (fun z : Fock m hm => chargeCoeff (!b) • z) (cpt_segalField m hm false f x.2)

theorem isPCTOperator : IsPCTOperator (fields m hm) (cptOperator m hm) :=
  IsPCTOperator.of_commonDomain _ _ (cpt_vacuum m hm) (cpt_rep m hm)
    (fun _ hv => cpt_mem_domain m hm hv) fun b f x => by
      have h : ∀ c, (fields m hm).pctMatrix ((fields m hm).starIndex b) c =
          if (!b) = c then 1 else 0 := fun c => by
        rw [pctMatrix_eq_one]
        exact Matrix.one_apply
      simp only [h]
      exact (cpt_field m hm b f x).trans (sum_delta_smul (!b) fun c =>
        (field m hm c (totalReflect f)
          ⟨(cptOperator m hm).toFun (x : Fock m hm), cpt_mem_domain m hm x.2⟩ :
            Fock m hm)).symm

end pct

section charge

variable (m : ℝ) (hm : 0 < m)

theorem realField_commutator (a b : Bool) (f g : SchwartzSpace4) {κ : ℂ}
    (hκ : (inner ℂ (label m hm a f) (label m hm b g) : ℂ) -
      inner ℂ (label m hm b g) (label m hm a f) = κ) :
    (realField m hm a f * realField m hm b g : Module.End ℂ (domain m hm)) =
      realField m hm b g * realField m hm a f + κ • 1 := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  exact sub_eq_iff_eq_add'.mp
    ((segalField_commutator (label m hm a f) (label m hm b g) x.2).trans
      (congrArg (fun z : ℂ => z • (x : Fock m hm)) hκ))

theorem field_commute_same_charge (b : Bool) (f g : SchwartzSpace4) (x : domain m hm) :
    field m hm b f (field m hm b g x) = field m hm b g (field m hm b f x) := by
  have hself : ∀ c, (inner ℂ (label m hm c f) (label m hm c g) : ℂ) -
      inner ℂ (label m hm c g) (label m hm c f) =
        inner ℂ (shellVector m hm f) (shellVector m hm g) -
          inner ℂ (shellVector m hm g) (shellVector m hm f) := fun c =>
    congrArg₂ (· - ·) (inner_single_self _ c _ _) (inner_single_self _ c _ _)
  have hcross : ∀ c d, c ≠ d → (inner ℂ (label m hm c f) (label m hm d g) : ℂ) =
      inner ℂ (label m hm d g) (label m hm c f) := fun c d h =>
    (inner_single_of_ne _ h _ _).trans (inner_single_of_ne _ (Ne.symm h) _ _).symm
  exact DFunLike.congr_fun (commute_of_equal_commutators (chargeCoeff_mul_self b)
    (realField_commutator m hm true true f g (hself true))
    (realField_commutator m hm false false f g (hself false))
    (commute_realField m hm true false f g (hcross _ _ Bool.false_ne_true.symm)).eq
    (commute_realField m hm false true f g (hcross _ _ Bool.false_ne_true)).eq) x

end charge

assert_pure_kernel sum_delta_smul
assert_pure_kernel recover_first
assert_pure_kernel recover_second
assert_pure_kernel mem_of_combinations
assert_pure_kernel commute_combination
assert_pure_kernel commute_of_equal_commutators
assert_pure_kernel shellVector_inner_comm
assert_pure_kernel shellAction_translation
assert_pure_kernel dense_span_label
assert_pure_kernel oneParticleRep_translation
assert_pure_kernel total_mem_forwardLightCone
assert_pure_kernel label_weakMixing
assert_pure_kernel vacuum_unique
assert_pure_kernel field_covariance
assert_pure_kernel field_locality
assert_pure_kernel theory
assert_pure_kernel field_hermitian
assert_pure_kernel field_tempered
assert_pure_kernel cyclic
assert_pure_kernel fields
assert_pure_kernel pctMatrix_eq_one
assert_pure_kernel cpt_vacuum
assert_pure_kernel cpt_rep
assert_pure_kernel cpt_field
assert_pure_kernel isPCTOperator
assert_pure_kernel field_commute_same_charge

end PhysProof.ChargedScalarField
