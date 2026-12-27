import PhysProof.Physics.QFT.Axioms.HermitianCyclicFields
import PhysProof.Physics.QFT.Axioms.SchwingerHierarchy
import PhysProof.Physics.QFT.PCT.ReflectionOperator

/-! PCT Theorem for Wightman Fields — Finitely many Bose fields, closed under adjoints, with a cyclic vacuum and entire boost matrices, have integer spin, correlations holomorphic in the forward tube, and an antiunitary reflection. -/

noncomputable section
open scoped SchwartzMap ComplexConjugate InnerProductSpace ContDiff
open Set Filter Topology MeasureTheory

namespace PhysProof.PCT
open GNS hiding Pt
open Gap

variable {FI : Type*} [Fintype FI] [DecidableEq FI] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

theorem joint_congr {A B : Fin 4 → UnboundedOperator H} (h : A = B)
    (hA : ∀ μ, (A μ).IsSelfAdjoint) (hB : ∀ μ, (B μ).IsSelfAdjoint)
    (J : JointSpectralMeasureB A hA) : ∃ K : JointSpectralMeasureB B hB, K.pvm = J.pvm := by
  subst h
  exact ⟨J, rfl⟩

theorem integrable_hat_inner {G : Fin 4 → StronglyContUnitaryGroup H}
    (χ : 𝓢(Fin 4 → ℝ, ℂ)) (x y : H) : Integrable fun a : Fin 4 → ℝ =>
      CommutingGroups.hat χ a * ⟪x, CommutingGroups.translate G a y⟫_ℂ := by
  refine (CommutingGroups.integrable_hat χ).mul_bdd (c := ‖x‖ * ‖y‖)
    (continuous_const.inner (CommutingGroups.continuous_translate y)).aestronglyMeasurable
      (Eventually.of_forall fun a => ?_)
  exact (norm_inner_le_norm _ _).trans_eq (by rw [CommutingGroups.norm_translate])

theorem spectral_diag {G : Fin 4 → StronglyContUnitaryGroup H} (J : CommutingGroups.Joint G)
    (hJ : ∀ S (hS : MeasurableSet S), S ⊆ forwardLightConeᶜ →
      J.pvm.proj S hS = OrthogonalProjection.zero) (hC : MeasurableSet forwardLightCone)
    (χ : 𝓢(Fin 4 → ℝ, ℂ)) (hχ : ∀ p ∈ forwardLightCone, χ p = 0) (x : H) :
    ∫ a, CommutingGroups.hat χ a * ⟪x, CommutingGroups.translate G a x⟫_ℂ = 0 := by
  simp only [CommutingGroups.inner_translate J]
  refine (CommutingGroups.integral_hat_mul χ (J.pvm.scalarMeasure x)).trans ?_
  have h0 : J.pvm.scalarMeasure x forwardLightConeᶜ = 0 := by
    rw [BorelPVM4.scalarMeasure_apply _ _ _ hC.compl, hJ _ _ Subset.rfl]
    simp [OrthogonalProjection.zero]
  have h1 : ∫ p, χ p ∂(J.pvm.scalarMeasure x) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr h0] with p hp
    exact hχ p (not_not.mp hp)
  rw [h1, smul_zero]

theorem spectral_offdiag {G : Fin 4 → StronglyContUnitaryGroup H} (χ : 𝓢(Fin 4 → ℝ, ℂ))
    (h : ∀ x : H, ∫ a, CommutingGroups.hat χ a * ⟪x, CommutingGroups.translate G a x⟫_ℂ = 0)
    (x y : H) : ∫ a, CommutingGroups.hat χ a * ⟪x, CommutingGroups.translate G a y⟫_ℂ = 0 := by
  set q : H → H → ℂ := fun x y =>
    ∫ a, CommutingGroups.hat χ a * ⟪x, CommutingGroups.translate G a y⟫_ℂ with hq
  have hi := fun x y : H => integrable_hat_inner (G := G) χ x y
  have h1 : ∀ x y z, q (x + y) z = q x z + q y z := fun x y z => by
    simp only [hq]
    rw [← integral_add (hi x z) (hi y z)]
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    simp only [inner_add_left, mul_add]
  have h2 : ∀ x y z, q x (y + z) = q x y + q x z := fun x y z => by
    simp only [hq]
    rw [← integral_add (hi x y) (hi x z)]
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    simp only [map_add, inner_add_right, mul_add]
  have h3 : ∀ (c : ℂ) x y, q (c • x) y = conj c * q x y := fun c x y => by
    simp only [hq]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    simp only [inner_smul_left]
    ring
  have h4 : ∀ (c : ℂ) x y, q x (c • y) = c * q x y := fun c x y => by
    simp only [hq]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    simp only [map_smul, inner_smul_right]
    ring
  have h5 : ∀ x, q x x = 0 := h
  have h6 := h5 (x + y)
  have h7 := h5 (x + Complex.I • y)
  rw [h1, h2, h2, h5, h5, zero_add, add_zero] at h6
  rw [h1, h2, h2, h5, h3, h3, h4, h4, h5, Complex.conj_I, zero_add, mul_zero, mul_zero,
    add_zero] at h7
  have h8 : 2 * Complex.I * q x y = 0 := by linear_combination h7 + Complex.I * h6
  exact (mul_eq_zero.mp h8).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)

variable (qft : WightmanTheory FI H)

theorem spectral_theory (x y : H) (χ : 𝓢(Pt, ℂ)) (hχ : ∀ p ∈ forwardLightCone, χ p = 0) :
    ∫ a, CommutingGroups.hat χ a * ⟪x, qft.poincareRep (GNS.shift a) y⟫_ℂ = 0 := by
  choose G hG h1 h2 using qft.translations_generated
  have hgen : qft.energyMomentumOp = fun μ => (G μ).generator :=
    funext fun μ => UnboundedOperator.ext (Subset.antisymm (h1 μ) (h2 μ))
  obtain ⟨J, hJ⟩ := joint_congr hgen qft.momentum_selfAdjoint
    (fun μ => stones_theorem_reverse (G μ)) qft.jointSpectralMeasure
  have hadd : ∀ a b : Pt, qft.poincareRep (GNS.shift (a + b)) =
      qft.poincareRep (GNS.shift a) * qft.poincareRep (GNS.shift b) := fun a b => by
    rw [WightmanData.translation_add, qft.poincareRep_mul]
  have ht : ∀ a : Pt, CommutingGroups.translate G a = qft.poincareRep (GNS.shift a) := fun a => by
    have h : ∀ μ, ((G μ).U (a μ)).toClm = qft.poincareRep (GNS.shift (Pi.single μ (a μ))) :=
      fun μ => hG μ (a μ)
    rw [CommutingGroups.translate, h, h, h, h, ← hadd, ← hadd, ← hadd]
    congr 2
    conv_rhs => rw [← Finset.univ_sum_single a, Fin.sum_univ_four]
  have h := spectral_offdiag (G := G) χ (spectral_diag J (fun S hS hSC => by
    rw [hJ]
    exact qft.spectralCondition S hS hSC) isClosed_closedCone.measurableSet χ hχ) x y
  simpa only [ht] using h

def reTest : 𝓢(Pt, ℂ) →L[ℝ] SchwartzSpace4 :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ ptEquiv.symm ∘L rePart

def imTest : 𝓢(Pt, ℂ) →L[ℝ] SchwartzSpace4 :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ ptEquiv.symm ∘L imPart

theorem reTest_apply (f : 𝓢(Pt, ℂ)) (x : EuclideanSpace ℝ (Fin 4)) :
    reTest f x = (f x.ofLp).re := rfl

theorem imTest_apply (f : 𝓢(Pt, ℂ)) (x : EuclideanSpace ℝ (Fin 4)) :
    imTest f x = (f x.ofLp).im := rfl

theorem reTest_toPt (f : SchwartzSpace4) : reTest (toPt f) = f :=
  SchwartzMap.ext fun x => Complex.ofReal_re (f x)

theorem imTest_toPt (f : SchwartzSpace4) : imTest (toPt f) = 0 :=
  SchwartzMap.ext fun x => Complex.ofReal_im (f x)

theorem reTest_smul (c : ℂ) (f : 𝓢(Pt, ℂ)) :
    reTest (c • f) = c.re • reTest f - c.im • imTest f :=
  SchwartzMap.ext fun x => Complex.mul_re c (f x.ofLp)

theorem imTest_smul (c : ℂ) (f : 𝓢(Pt, ℂ)) :
    imTest (c • f) = c.re • imTest f + c.im • reTest f :=
  SchwartzMap.ext fun x => Complex.mul_im c (f x.ofLp)

theorem reTest_conj (f : 𝓢(Pt, ℂ)) : reTest f.conj = reTest f :=
  SchwartzMap.ext fun x => Complex.conj_re (f x.ofLp)

theorem imTest_conj (f : 𝓢(Pt, ℂ)) : imTest f.conj = -imTest f :=
  SchwartzMap.ext fun x => Complex.conj_im (f x.ofLp)

theorem reTest_actOne (g : PoincareCover) (f : 𝓢(Pt, ℂ)) :
    reTest (actOne g f) = poincareActTestFn g (reTest f) := SchwartzMap.ext fun _ => rfl

theorem imTest_actOne (g : PoincareCover) (f : 𝓢(Pt, ℂ)) :
    imTest (actOne g f) = poincareActTestFn g (imTest f) := SchwartzMap.ext fun _ => rfl

variable {qft} (hF : HermitianCyclicFields qft)

theorem dom_ext {x y : qft.commonDomain}
    (h : ∀ ψ : qft.commonDomain, ⟪(ψ : H), x⟫_ℂ = ⟪(ψ : H), y⟫_ℂ) : x = y := by
  have h1 := h (x - y)
  rw [← sub_eq_zero, ← inner_sub_right] at h1
  exact sub_eq_zero.mp (Subtype.ext (inner_self_eq_zero.mp h1))

include hF in
theorem field_add (α : FI) (f g : SchwartzSpace4) :
    qft.fieldMap α (f + g) = qft.fieldMap α f + qft.fieldMap α g :=
  LinearMap.ext fun χ => dom_ext fun ψ => by
    obtain ⟨T, hT⟩ := hF.tempered α ψ χ
    show _ = ⟪(ψ : H), (qft.fieldMap α f χ : H) + qft.fieldMap α g χ⟫_ℂ
    rw [inner_add_right, ← hT, ← hT, ← hT, map_add]

include hF in
theorem field_smul (α : FI) (c : ℝ) (f : SchwartzSpace4) :
    qft.fieldMap α (c • f) = (c : ℂ) • qft.fieldMap α f :=
  LinearMap.ext fun χ => dom_ext fun ψ => by
    obtain ⟨T, hT⟩ := hF.tempered α ψ χ
    show _ = ⟪(ψ : H), (c : ℂ) • (qft.fieldMap α f χ : H)⟫_ℂ
    rw [inner_smul_right, ← hT, ← hT, map_smul, Complex.real_smul]

include hF in
theorem field_zero (α : FI) : qft.fieldMap α 0 = 0 := by
  have h := field_smul hF α 0 0
  rwa [zero_smul, Complex.ofReal_zero, zero_smul] at h

def fieldC (α : FI) : 𝓢(Pt, ℂ) →ₗ[ℂ] qft.commonDomain →ₗ[ℂ] qft.commonDomain where
  toFun f := qft.fieldMap α (reTest f) + Complex.I • qft.fieldMap α (imTest f)
  map_add' f g := by
    rw [map_add, map_add, field_add hF, field_add hF]
    module
  map_smul' c f := by
    rw [reTest_smul, imTest_smul, sub_eq_add_neg, ← neg_smul, field_add hF, field_add hF,
      field_smul hF, field_smul hF, field_smul hF, field_smul hF, RingHom.id_apply]
    have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
    have hi : Complex.I * Complex.I = -1 := Complex.I_mul_I
    generalize c.re = a at hc ⊢
    generalize c.im = b at hc ⊢
    subst hc
    push_cast
    match_scalars
    · ring
    · linear_combination (-(b : ℂ)) * hi

theorem fieldC_apply (α : FI) (f : 𝓢(Pt, ℂ)) (x : qft.commonDomain) :
    fieldC hF α f x = qft.fieldMap α (reTest f) x + Complex.I • qft.fieldMap α (imTest f) x := rfl

theorem fieldC_toPt (α : FI) (f : SchwartzSpace4) : fieldC hF α (toPt f) = qft.fieldMap α f := by
  refine LinearMap.ext fun x => ?_
  rw [fieldC_apply, reTest_toPt, imTest_toPt, field_zero hF, LinearMap.zero_apply, smul_zero,
    add_zero]

theorem fieldC_adj (α : FI) (f : 𝓢(Pt, ℂ)) (ψ χ : qft.commonDomain) :
    ⟪(fieldC hF α f ψ : H), χ⟫_ℂ = ⟪(ψ : H), fieldC hF (hF.starIndex α) f.conj χ⟫_ℂ := by
  have hn : qft.fieldMap (hF.starIndex α) (imTest f.conj) =
      -qft.fieldMap (hF.starIndex α) (imTest f) := by
    rw [imTest_conj, ← neg_one_smul ℝ, field_smul hF, Complex.ofReal_neg, Complex.ofReal_one,
      neg_one_smul]
  rw [fieldC_apply, fieldC_apply, hn, reTest_conj]
  show ⟪(qft.fieldMap α (reTest f) ψ : H) + Complex.I • (qft.fieldMap α (imTest f) ψ : H), χ⟫_ℂ =
    ⟪(ψ : H), (qft.fieldMap (hF.starIndex α) (reTest f) χ : H) +
      Complex.I • (-(qft.fieldMap (hF.starIndex α) (imTest f) χ : H))⟫_ℂ
  rw [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, inner_neg_right,
    hF.hermitian, hF.hermitian, Complex.conj_I]
  ring

theorem fieldC_cont (α : FI) (ψ χ : qft.commonDomain) :
    Continuous fun f => ⟪(ψ : H), fieldC hF α f χ⟫_ℂ := by
  obtain ⟨T, hT⟩ := hF.tempered α ψ χ
  have h : (fun f => ⟪(ψ : H), fieldC hF α f χ⟫_ℂ) =
      fun f => T (reTest f) + Complex.I * T (imTest f) := funext fun f => by
    rw [fieldC_apply, hT, hT, ← inner_smul_right, ← inner_add_right]
    rfl
  rw [h]
  fun_prop

theorem fieldC_cov (g : PoincareCover) (α : FI) (f : 𝓢(Pt, ℂ)) (x : qft.commonDomain) :
    qft.poincareRep g (fieldC hF α f x) = ∑ β, qft.spinRep g.2 α β •
      (fieldC hF β (actOne g f) ⟨qft.poincareRep g x, qft.poincareRep_domain g x⟩ : H) := by
  rw [fieldC_apply]
  show qft.poincareRep g ((qft.fieldMap α (reTest f) x : H) +
    Complex.I • (qft.fieldMap α (imTest f) x : H)) = _
  rw [map_add, map_smul, qft.covariance, qft.covariance, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [fieldC_apply, reTest_actOne, imTest_actOne]
  show _ = _ • ((_ : H) + Complex.I • (_ : H))
  rw [smul_add, smul_comm Complex.I]

theorem fieldC_local (α β : FI) (f h : 𝓢(Pt, ℂ))
    (hs : ∀ x y, f x ≠ 0 → h y ≠ 0 → Spacelike x y) (x : qft.commonDomain) :
    fieldC hF α f (fieldC hF β h x) = fieldC hF β h (fieldC hF α f x) := by
  have key : ∀ u v : SchwartzSpace4, (∀ x, u x ≠ 0 → f x.ofLp ≠ 0) → (∀ x, v x ≠ 0 → h x.ofLp ≠ 0) →
      ∀ x, qft.fieldMap α u (qft.fieldMap β v x) = qft.fieldMap β v (qft.fieldMap α u x) :=
    fun u v hu hv => qft.locality α β u v fun x y hx hy => hs _ _ (hu x hx) (hv y hy)
  have hr : ∀ (f : 𝓢(Pt, ℂ)) x, reTest f x ≠ 0 → f x.ofLp ≠ 0 := fun f x hx h0 =>
    hx (by rw [reTest_apply, h0, Complex.zero_re])
  have hi : ∀ (f : 𝓢(Pt, ℂ)) x, imTest f x ≠ 0 → f x.ofLp ≠ 0 := fun f x hx h0 =>
    hx (by rw [imTest_apply, h0, Complex.zero_im])
  simp only [fieldC_apply, map_add, map_smul]
  rw [key _ _ (hr f) (hr h), key _ _ (hi f) (hr h), key _ _ (hr f) (hi h), key _ _ (hi f) (hi h)]
  module

def fieldV : Vec FI →ₗ[ℂ] 𝓢(Pt, ℂ) →ₗ[ℂ] qft.commonDomain →ₗ[ℂ] qft.commonDomain :=
  Fintype.linearCombination ℂ (fieldC hF)

theorem fieldV_apply (v : Vec FI) (f : 𝓢(Pt, ℂ)) (x : qft.commonDomain) :
    fieldV hF v f x = ∑ α, v α • fieldC hF α f x := by
  rw [fieldV, Fintype.linearCombination_apply, LinearMap.sum_apply, LinearMap.sum_apply]
  rfl

theorem fieldV_coe (v : Vec FI) (f : 𝓢(Pt, ℂ)) (x : qft.commonDomain) :
    (fieldV hF v f x : H) = ∑ α, v α • (fieldC hF α f x : H) := by
  rw [fieldV_apply, Submodule.coe_sum]
  rfl

theorem fieldV_single (α : FI) : fieldV hF (Pi.single α 1) = fieldC hF α := by
  rw [fieldV, Fintype.linearCombination_apply_single, one_smul]

theorem fieldV_cont (v : Vec FI) (ψ χ : qft.commonDomain) :
    Continuous fun f => ⟪(ψ : H), fieldV hF v f χ⟫_ℂ := by
  simp only [fieldV_coe, inner_sum, inner_smul_right]
  exact continuous_finsetSum _ fun α _ => (fieldC_cont hF α ψ χ).const_mul (v α)

def coStar (v : Vec FI) : Vec FI := fun β => conj (v (hF.starIndex β))

theorem fieldV_adj (v : Vec FI) (f : 𝓢(Pt, ℂ)) (ψ χ : qft.commonDomain) :
    ⟪(fieldV hF v f ψ : H), χ⟫_ℂ = ⟪(ψ : H), fieldV hF (coStar hF v) f.conj χ⟫_ℂ := by
  rw [fieldV_coe, fieldV_coe, sum_inner, inner_sum,
    ← Equiv.sum_comp (hF.starIndex_involutive.toPerm _)]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [inner_smul_left, inner_smul_right, fieldC_adj]
  show conj (v (hF.starIndex α)) * ⟪_, (fieldC hF (hF.starIndex (hF.starIndex α)) _ _ : H)⟫_ℂ = _
  rw [hF.starIndex_involutive α]
  rfl

theorem fieldV_cov (g : PoincareCover) (v : Vec FI) (f : 𝓢(Pt, ℂ)) (x : qft.commonDomain) :
    qft.poincareRep g (fieldV hF v f x) =
      fieldV hF (Matrix.vecMul v (Matrix.of (qft.spinRep g.2))) (actOne g f)
        ⟨qft.poincareRep g x, qft.poincareRep_domain g x⟩ := by
  rw [fieldV_coe, fieldV_coe, map_sum]
  simp only [map_smul, fieldC_cov, Finset.smul_sum, Matrix.vecMul, dotProduct, Finset.sum_smul,
    smul_smul, Matrix.of_apply]
  exact Finset.sum_comm

theorem fieldV_local (v w : Vec FI) (f h : 𝓢(Pt, ℂ))
    (hs : ∀ x y, f x ≠ 0 → h y ≠ 0 → Spacelike x y) (x : qft.commonDomain) :
    fieldV hF v f (fieldV hF w h x) = fieldV hF w h (fieldV hF v f x) := by
  simp only [fieldV_apply, map_sum, map_smul, fieldC_local hF _ _ f h hs, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  rw [smul_comm]

end PhysProof.PCT

end

noncomputable section
open scoped SchwartzMap ComplexConjugate InnerProductSpace ContDiff
open Set Filter Topology MeasureTheory

namespace PhysProof.PCT
open GNS hiding Pt
open Gap Sys

variable {FI : Type*} [Fintype FI] [DecidableEq FI] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

omit [DecidableEq FI] in
theorem exists_split {E : Type*} [AddCommGroup E] [Module ℂ E] (Φ : Vec FI →ₗ[ℂ] E) :
    ∃ (n : ℕ) (π : Vec FI →ₗ[ℂ] Vec (Fin n)) (σ : Vec (Fin n) →ₗ[ℂ] Vec FI),
      (∀ v, π (σ v) = v) ∧ ∀ v, π v = 0 ↔ Φ v = 0 := by
  let e := (Module.finBasis ℂ (Vec FI ⧸ LinearMap.ker Φ)).equivFun
  let π : Vec FI →ₗ[ℂ] Vec (Fin _) := e.toLinearMap ∘ₗ (LinearMap.ker Φ).mkQ
  have hπ : Function.Surjective π := e.surjective.comp (Submodule.mkQ_surjective _)
  obtain ⟨σ, hσ⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hπ)
  refine ⟨_, π, σ, fun v => congrArg (fun L => L v) hσ, fun v => ?_⟩
  show e ((LinearMap.ker Φ).mkQ v) = 0 ↔ _
  rw [e.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker]

variable {qft : WightmanTheory FI H} (hF : HermitianCyclicFields qft)

def rotV (A : SL2C) : Vec FI →ₗ[ℂ] Vec FI := Matrix.vecMulLinear (Matrix.of (qft.spinRep A))

theorem exists_rep (g : PoincareCover) (x : qft.commonDomain) :
    ∃ y : qft.commonDomain, (⟨qft.poincareRep g y, qft.poincareRep_domain g y⟩ :
      qft.commonDomain) = x :=
  ⟨⟨qft.poincareRep g⁻¹ x, qft.poincareRep_domain _ x⟩, Subtype.ext (by
    show (qft.poincareRep g * qft.poincareRep g⁻¹) (x : H) = x
    rw [← qft.poincareRep_mul, mul_inv_cancel, qft.poincareRep_one]
    rfl)⟩

theorem fieldV_ext (g : PoincareCover) {u w : Vec FI} (h : ∀ f (x : qft.commonDomain),
    fieldV hF u (actOne g f) ⟨qft.poincareRep g x, qft.poincareRep_domain g x⟩ =
      fieldV hF w (actOne g f) ⟨qft.poincareRep g x, qft.poincareRep_domain g x⟩) :
    fieldV hF u = fieldV hF w := by
  refine LinearMap.ext fun f => LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := exists_rep g x
  have := h (actOne g⁻¹ f) y
  rwa [actOne_inv] at this

theorem rotV_congr (A : SL2C) {u w : Vec FI} (h : fieldV hF u = fieldV hF w) :
    fieldV hF (rotV (qft := qft) A u) = fieldV hF (rotV (qft := qft) A w) := by
  refine fieldV_ext hF (lz A) fun f (x : qft.commonDomain) => Subtype.ext ?_
  have h1 := fieldV_cov hF (lz A) u f x
  rw [h, fieldV_cov] at h1
  exact h1.symm

theorem rotV_mul (A B : SL2C) (v : Vec FI) : fieldV hF (rotV (qft := qft) (A * B) v) =
    fieldV hF (rotV (qft := qft) A (rotV (qft := qft) B v)) := by
  have hl : lz A * lz B = lz (A * B) := by
    refine Prod.ext ?_ rfl
    show (0 : Pt) + lorentzAction (sl2c_to_lorentz A) 0 = 0
    rw [lorentzAction, Matrix.mulVec_zero, add_zero]
  have hU : ∀ x : H, qft.poincareRep (lz (A * B)) x =
      qft.poincareRep (lz A) (qft.poincareRep (lz B) x) := fun x => by
    rw [← hl, qft.poincareRep_mul]
    rfl
  refine fieldV_ext hF (lz (A * B)) fun f (x : qft.commonDomain) => Subtype.ext ?_
  have h1 := fieldV_cov hF (lz (A * B)) v f x
  have h2 := fieldV_cov hF (lz A) (rotV (qft := qft) B v) (actOne (lz B) f)
    ⟨qft.poincareRep (lz B) x, qft.poincareRep_domain _ x⟩
  have h3 := fieldV_cov hF (lz B) v f x
  have h4 : actOne (lz A) (actOne (lz B) f) = actOne (lz (A * B)) f := SchwartzMap.ext fun y => by
    rw [actOne_apply, actOne_apply, actOne_apply, ← hl, actPt_mul]
  have h5 : (⟨qft.poincareRep (lz (A * B)) x, qft.poincareRep_domain _ x⟩ : qft.commonDomain) =
      ⟨qft.poincareRep (lz A) (qft.poincareRep (lz B) x), qft.poincareRep_domain _
        ⟨qft.poincareRep (lz B) x, qft.poincareRep_domain _ x⟩⟩ := Subtype.ext (hU x)
  refine h1.symm.trans ((hU _).trans ?_)
  rw [h3, h5, ← h4]
  exact h2

theorem rotV_one (v : Vec FI) : fieldV hF (rotV (qft := qft) 1 v) = fieldV hF v := by
  have hl : (lz 1 : PoincareCover) = 1 := rfl
  refine fieldV_ext hF (lz 1) fun f (x : qft.commonDomain) => Subtype.ext ?_
  have h1 := fieldV_cov hF (lz 1) v f x
  have h2 : actOne (lz 1) f = f := SchwartzMap.ext fun y => by
    rw [actOne_apply, hl, actPt_one]
  have h3 : (⟨qft.poincareRep (lz 1) x, qft.poincareRep_domain _ x⟩ : qft.commonDomain) = x :=
    Subtype.ext (by
      show qft.poincareRep (lz 1) (x : H) = x
      rw [hl, qft.poincareRep_one]
      rfl)
  have h4 : qft.poincareRep (lz 1) (fieldV hF v f x : H) = fieldV hF v f x := by
    rw [hl, qft.poincareRep_one]
    rfl
  rw [h4, h2, h3] at h1
  rw [h2, h3]
  exact h1.symm

theorem coStar_congr {u w : Vec FI} (h : fieldV hF u = fieldV hF w) :
    fieldV hF (coStar hF u) = fieldV hF (coStar hF w) := by
  refine LinearMap.ext fun f => LinearMap.ext fun χ => dom_ext fun ψ => ?_
  have h1 := fieldV_adj hF u f.conj ψ χ
  rw [h, fieldV_adj, conj_conj'] at h1
  exact h1.symm

theorem coStar_coStar (v : Vec FI) : coStar hF (coStar hF v) = v := funext fun β => by
  show conj (conj (v (hF.starIndex (hF.starIndex β)))) = v β
  rw [Complex.conj_conj, hF.starIndex_involutive]

def cStar : Vec FI →ₛₗ[starRingEnd ℂ] Vec FI where
  toFun := coStar hF
  map_add' _ _ := funext fun _ => map_add conj _ _
  map_smul' _ _ := funext fun _ => map_mul conj _ _

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure Split (n : ℕ) where
  π : Vec FI →ₗ[ℂ] Vec (Fin n)
  σ : Vec (Fin n) →ₗ[ℂ] Vec FI
  πσ : ∀ v, π (σ v) = v
  ker : ∀ v, π v = 0 ↔ fieldV hF v = 0

variable {hF} {n : ℕ} (P : Split hF n)

theorem Split.eq_iff (u w : Vec FI) : P.π u = P.π w ↔ fieldV hF u = fieldV hF w := by
  rw [← sub_eq_zero, ← map_sub, P.ker, map_sub, sub_eq_zero]

theorem Split.σπ (v : Vec FI) : fieldV hF (P.σ (P.π v)) = fieldV hF v := by
  rw [← P.eq_iff, P.πσ]

def Split.b (s : ℂ) : Op (Fin n) :=
  LinearMap.toContinuousLinearMap (P.π ∘ₗ Matrix.vecMulLinear (hF.complexBoost s) ∘ₗ P.σ)

theorem Split.b_apply (s : ℂ) (v : Vec (Fin n)) :
    P.b s v = P.π (Matrix.vecMul (P.σ v) (hF.complexBoost s)) := rfl

theorem Split.πB_diff (w : Vec FI) :
    Differentiable ℂ fun s => P.π (Matrix.vecMul w (hF.complexBoost s)) := by
  have h : Differentiable ℂ fun s => Matrix.vecMul w (hF.complexBoost s) := by
    refine differentiable_pi.mpr fun β => ?_
    exact Differentiable.fun_sum fun α _ => (hF.complexBoost_differentiable α β).const_mul (w α)
  exact (LinearMap.toContinuousLinearMap P.π).differentiable.comp h

theorem Split.πB_congr {u w : Vec FI} (h : fieldV hF u = fieldV hF w) (s : ℂ) :
    P.π (Matrix.vecMul u (hF.complexBoost s)) = P.π (Matrix.vecMul w (hF.complexBoost s)) := by
  funext k
  refine congrFun (eq_of_eq_on_real (differentiable_pi.mp (P.πB_diff u) k)
    (differentiable_pi.mp (P.πB_diff w) k) fun t => ?_) s
  refine congrFun ?_ k
  rw [hF.complexBoost_ofReal, P.eq_iff]
  exact rotV_congr hF (zBoost t) h

theorem Split.b_diff : Differentiable ℂ P.b := by
  classical
  let L : (Fin n → Vec (Fin n)) →ₗ[ℂ] Op (Fin n) :=
    (LinearMap.toContinuousLinearMap : (Vec (Fin n) →ₗ[ℂ] Vec (Fin n)) ≃ₗ[ℂ] _).toLinearMap ∘ₗ
      ((Pi.basisFun ℂ (Fin n)).constr ℂ).toLinearMap
  have h : P.b = fun s => LinearMap.toContinuousLinearMap L fun i => P.b s (Pi.single i 1) := by
    funext s
    refine ContinuousLinearMap.coe_injective ((Pi.basisFun ℂ (Fin n)).ext fun i => ?_)
    show P.b s (Pi.basisFun ℂ (Fin n) i) =
      (Pi.basisFun ℂ (Fin n)).constr ℂ (fun i => P.b s (Pi.single i 1)) (Pi.basisFun ℂ (Fin n) i)
    rw [Module.Basis.constr_basis, Pi.basisFun_apply]
  rw [h]
  exact (LinearMap.toContinuousLinearMap L).differentiable.comp
    (differentiable_pi.mpr fun i => P.πB_diff (P.σ (Pi.single i 1)))

def Split.ρ : SL2C →* Op (Fin n) where
  toFun A := LinearMap.toContinuousLinearMap (P.π ∘ₗ rotV (qft := qft) A ∘ₗ P.σ)
  map_one' := ContinuousLinearMap.ext fun v => by
    show P.π (rotV (qft := qft) 1 (P.σ v)) = v
    rw [(P.eq_iff _ _).mpr (rotV_one hF _), P.πσ]
  map_mul' A B := ContinuousLinearMap.ext fun v => by
    show P.π (rotV (qft := qft) (A * B) (P.σ v)) =
      P.π (rotV (qft := qft) A (P.σ (P.π (rotV (qft := qft) B (P.σ v)))))
    rw [P.eq_iff, rotV_mul]
    exact rotV_congr hF A (P.σπ _).symm

theorem Split.ρ_apply (A : SL2C) (v : Vec (Fin n)) :
    P.ρ A v = P.π (rotV (qft := qft) A (P.σ v)) := rfl

def Split.star : Vec (Fin n) →ₛₗ[starRingEnd ℂ] Vec (Fin n) :=
  P.π.comp ((cStar hF).comp P.σ)

theorem Split.star_apply (v : Vec (Fin n)) : P.star v = P.π (coStar hF (P.σ v)) := rfl

def Split.φ : Vec (Fin n) →ₗ[ℂ] 𝓢(Pt, ℂ) →ₗ[ℂ] qft.commonDomain →ₗ[ℂ] qft.commonDomain :=
  fieldV hF ∘ₗ P.σ

theorem Split.φ_π (v : Vec FI) : P.φ (P.π v) = fieldV hF v := P.σπ v

theorem Split.word (ops : List (FI × SchwartzSpace4)) :
    (ops.map fun p => (P.π (Pi.single p.1 1), toPt p.2)).foldr (fun p y => P.φ p.1 p.2 y)
      qft.vacuumVector = qft.fieldWord ops := by
  induction ops with
  | nil => exact qft.fieldWord_nil.symm
  | cons p ops ih =>
    rw [List.map_cons, List.foldr_cons, ih, P.φ_π, fieldV_single, fieldC_toPt]
    exact (qft.fieldWord_cons p.1 p.2 ops).symm

def Split.sys : Sys (Fin n) H where
  D := qft.commonDomain
  Ω := qft.vacuumVector
  φ := P.φ
  U := qft.poincareRep
  unitary := qft.poincareRep_unitary
  U_mul := qft.poincareRep_mul
  U_one := qft.poincareRep_one
  invariant := qft.vacuum_invariant
  mem := qft.poincareRep_domain
  ρ := P.ρ
  b := P.b
  b_diff := P.b_diff
  b_real t := ContinuousLinearMap.ext fun v => by
    rw [P.b_apply, P.ρ_apply, hF.complexBoost_ofReal]
    rfl
  star := P.star
  adj v f ψ χ := by
    rw [P.star_apply, P.φ_π]
    exact fieldV_adj hF (P.σ v) f ψ χ
  star_star v := by
    rw [P.star_apply, P.star_apply, (P.eq_iff _ _).mpr (coStar_congr hF (P.σπ _)), coStar_coStar,
      P.πσ]
  cont v ψ χ := fieldV_cont hF (P.σ v) ψ χ
  cov g v f χ := by
    rw [P.ρ_apply, P.φ_π]
    exact fieldV_cov hF g (P.σ v) f χ
  local' v w f h hs χ := fieldV_local hF (P.σ v) (P.σ w) f h hs χ
  spec x y χ hχ := spectral_theory qft x y χ hχ
  inj v hv := by
    rw [← P.πσ v, P.ker]
    exact hv
  cyclic := by
    refine hF.cyclic.mono (Submodule.span_mono ?_)
    rintro _ ⟨ops, rfl⟩
    exact ⟨_, congrArg Subtype.val (P.word ops)⟩

theorem Sys.Θ_field {ι : Type*} [Fintype ι] (S : Sys ι H) {x : S.D}
    (hx : x ∈ Submodule.span ℂ (Set.range fun l => S.run l S.Ω)) :
    ∃ y ∈ Submodule.span ℂ (Set.range fun l => S.run l S.Ω), (y : H) = S.Θ x ∧
      ∀ v f, S.Θ (S.φ v f x) = S.φ (S.turn (S.star v)) (neg1 f.conj) y := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    exact ⟨_, Submodule.subset_span ⟨l.map S.rflPair, rfl⟩, (S.Θ_run l).symm,
      fun v f => S.Θ_run ((v, f) :: l)⟩
  | zero => exact ⟨0, zero_mem _, (map_zero S.Θ).symm, fun v f => by
      rw [map_zero, map_zero]
      exact map_zero S.Θ⟩
  | add a b _ _ ha hb =>
    obtain ⟨y, h0, h1, h2⟩ := ha
    obtain ⟨z, h3, h4, h5⟩ := hb
    refine ⟨y + z, add_mem h0 h3, ?_, fun v f => ?_⟩
    · rw [Submodule.coe_add, Submodule.coe_add, map_add, h1, h4]
    · rw [map_add, map_add, Submodule.coe_add, Submodule.coe_add, map_add, h2, h5]
  | smul c a _ ha =>
    obtain ⟨y, h0, h1, h2⟩ := ha
    refine ⟨conj c • y, Submodule.smul_mem _ _ h0, ?_, fun v f => ?_⟩
    · rw [Submodule.coe_smul, Submodule.coe_smul, LinearIsometry.map_smulₛₗ, h1]
    · rw [map_smul, map_smul, Submodule.coe_smul, Submodule.coe_smul,
        LinearIsometry.map_smulₛₗ, h2]

theorem fieldV_mem (v : Vec FI) (f : 𝓢(Pt, ℂ)) (x : qft.commonDomain)
    (hx : (x : H) ∈ qft.vacuumDomain) : (fieldV hF v f x : H) ∈ qft.vacuumDomain := by
  rw [fieldV_coe]
  refine Submodule.sum_mem _ fun α _ => Submodule.smul_mem _ _ ?_
  exact Submodule.add_mem _ (qft.fieldMap_mem_vacuumDomain α _ x hx)
    (Submodule.smul_mem _ _ (qft.fieldMap_mem_vacuumDomain α _ x hx))

theorem Split.span_run : Submodule.span ℂ (Set.range fun l => P.sys.run l P.sys.Ω) =
    Submodule.span ℂ (Set.range qft.fieldWord) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨l, rfl⟩
    refine (qft.mem_vacuumDomain_iff _).mp ?_
    induction l with
    | nil => exact qft.vacuum_mem_vacuumDomain
    | cons p l ih => exact fieldV_mem (P.σ p.1) p.2 _ ih
  · rintro _ ⟨ops, rfl⟩
    exact ⟨_, P.word ops⟩

theorem Split.turn_star (α : FI) : P.sys.turn (P.sys.star (P.π (Pi.single α 1))) =
    P.π (hF.pctMatrix (hF.starIndex α)) := by
  have h1 : coStar hF (Pi.single α 1) = Pi.single (hF.starIndex α) 1 := funext fun β => by
    show conj ((Pi.single α 1 : Vec FI) (hF.starIndex β)) = _
    by_cases h : hF.starIndex β = α
    · subst h
      rw [Pi.single_eq_same, hF.starIndex_involutive, Pi.single_eq_same, map_one]
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne fun h2 => h (by
        rw [h2, hF.starIndex_involutive]), map_zero]
  have h2 : P.sys.star (P.π (Pi.single α 1)) = P.π (Pi.single (hF.starIndex α) 1) := by
    show P.π (coStar hF (P.σ (P.π _))) = _
    rw [(P.eq_iff _ _).mpr (coStar_congr hF (P.σπ _)), h1]
  rw [h2, P.sys.turn_eq]
  show P.π (Matrix.vecMul (P.σ (P.π (rotV (qft := qft) (zRotation Real.pi) (P.σ (P.π _)))))
    (hF.complexBoost _)) = _
  rw [P.πB_congr ((P.σπ _).trans (rotV_congr hF _ (P.σπ _)))]
  show P.π (Matrix.vecMul (Matrix.vecMul _ _) _) = _
  rw [Matrix.vecMul_vecMul, Matrix.single_one_vecMul]
  rfl

theorem neg1_toPt (f : SchwartzSpace4) : neg1 (toPt f).conj = toPt (totalReflect f) :=
  SchwartzMap.ext fun x => by
    rw [conj_toPt, toPt_apply, totalReflect_apply]
    rfl

theorem exists_reflection (hF : HermitianCyclicFields qft) :
    ∃ Θ : H →ₛₗᵢ[starRingEnd ℂ] H, (∀ x y, ⟪Θ x, Θ y⟫_ℂ = ⟪y, x⟫_ℂ) ∧ (∀ x, Θ (Θ x) = x) ∧
      Θ qft.vacuum = qft.vacuum ∧
      (∀ (g : PoincareCover) (v : H), Θ (qft.poincareRep g v) =
        qft.poincareRep ((-g.1 : MinkowskiSpace), g.2) (Θ v)) ∧
      ∀ x : qft.commonDomain, (x : H) ∈ qft.vacuumDomain →
        ∃ y : qft.commonDomain, (y : H) ∈ qft.vacuumDomain ∧ (y : H) = Θ x ∧ ∀ α f,
          Θ (qft.fieldMap α f x) =
            ∑ β, hF.pctMatrix (hF.starIndex α) β • (qft.fieldMap β (totalReflect f) y : H) := by
  obtain ⟨n, π, σ, h1, h2⟩ := exists_split (fieldV hF)
  let P : Split hF n := ⟨π, σ, h1, h2⟩
  let S := P.sys
  refine ⟨S.Θ, S.inner_Θ, S.Θ_Θ, S.Θ_run [], S.Θ_U, fun x hx => ?_⟩
  rw [qft.mem_vacuumDomain_iff, ← P.span_run] at hx
  obtain ⟨y, h3, h4, h5⟩ := S.Θ_field hx
  rw [P.span_run] at h3
  refine ⟨y, (qft.mem_vacuumDomain_iff y).mpr h3, h4, fun α f => ?_⟩
  have h6 : S.φ (P.π (Pi.single α 1)) (toPt f) x = qft.fieldMap α f x := by
    show P.φ _ _ _ = _
    rw [P.φ_π, fieldV_single, fieldC_toPt]
  rw [← h6, h5, P.turn_star, neg1_toPt]
  show (P.φ _ _ y : H) = _
  rw [P.φ_π]
  refine (fieldV_coe hF (hF.pctMatrix (hF.starIndex α)) (toPt (totalReflect f)) y).trans ?_
  simp only [fieldC_toPt]

end PhysProof.PCT

end

noncomputable section
open scoped SchwartzMap ComplexConjugate InnerProductSpace ContDiff
open Set Filter Topology MeasureTheory

namespace PhysProof.PCT
open GNS hiding Pt
open Gap Sys OSSchwartz

variable {FI : Type*} [Fintype FI] [DecidableEq FI] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {qft : WightmanTheory FI H}

theorem spinRep_neg_one (hF : HermitianCyclicFields qft) (α : FI) (f : SchwartzSpace4)
    (x : qft.commonDomain) :
    ∑ β, qft.spinRep (-1) α β • qft.fieldMap β f x = qft.fieldMap α f x := by
  obtain ⟨n, π, σ, h1, h2⟩ := exists_split (fieldV hF)
  let P : Split hF n := ⟨π, σ, h1, h2⟩
  have h3 : P.π (rotV (qft := qft) (-1) (Pi.single α 1)) = P.π (Pi.single α 1) := by
    rw [← (P.eq_iff _ _).mpr (rotV_congr hF (-1) (P.σπ (Pi.single α 1)))]
    exact congrArg (fun L : Op (Fin n) => L (P.π (Pi.single α 1))) P.sys.rho_neg_one
  rw [P.eq_iff, fieldV_single] at h3
  have h4 := congrArg (fun L => L (toPt f) x) h3
  simp only [fieldV_apply, fieldC_toPt] at h4
  rw [← h4]
  refine Finset.sum_congr rfl fun β _ => ?_
  congr 1
  exact (congrFun (Matrix.single_one_vecMul _ _) β).symm

theorem inner_word {hF : HermitianCyclicFields qft} {n : ℕ} (P : Split hF n) {k : ℕ}
    (α : Fin k → FI) (f : Fin k → SchwartzSpace4) :
    P.sys.W k (fun i => P.π (Pi.single (α i) 1)) (SchwartzMap.productTensor fun i => toPt (f i)) =
      smearedWightmanFunction qft (List.ofFn fun i => (α i, f i)) := by
  rw [W_prod, wd]
  have h := P.word (List.ofFn fun i => (α i, f i))
  rw [List.map_ofFn] at h
  exact congrArg (fun y : qft.commonDomain => ⟪qft.vacuum, (y : H)⟫_ℂ) h

theorem approach_eq {k : ℕ} (ε : ℝ) (x : Fin (k + 1) → EuclideanSpace ℝ (Fin 4)) :
    (fun i μ => tubeApproach ε x i μ + (ε : ℂ) * ie μ) =
      cplx (fun i => (x i).ofLp) (ε • ladder (k + 1)) := by
  funext i μ
  show ((x i).ofLp μ : ℂ) + (if μ = 0 then ((((i : ℕ) : ℝ) * ε : ℝ) : ℂ) * Complex.I else 0) +
    (ε : ℂ) * ((((Pi.single 0 1 : Fin 4 → ℝ) μ : ℝ) : ℂ) * Complex.I) = ((x i).ofLp μ : ℂ) +
      ((ε * ((((i : ℕ) : ℝ) + 1) * (Pi.single 0 1 : Fin 4 → ℝ) μ) : ℝ) : ℂ) * Complex.I
  by_cases h : μ = 0
  · subst h
    rw [ite_eq_left rfl, Pi.single_eq_same]
    push_cast
    ring
  · rw [ite_eq_right h, Pi.single_eq_of_ne h]
    push_cast
    ring

theorem exists_continuation (hF : HermitianCyclicFields qft) (n : ℕ) (α : Fin n → FI) :
    ∃ F : (Fin n → Fin 4 → ℂ) → ℂ, DifferentiableOn ℂ F (orderedTube n) ∧
      (∀ (z : Fin n → Fin 4 → ℂ) (c : Fin 4 → ℂ), F (fun i μ => z i μ + c μ) = F z) ∧
      ∀ f : Fin n → SchwartzSpace4,
        Tendsto (fun ε : ℝ => ∫ x : Fin n → EuclideanSpace ℝ (Fin 4),
          F (tubeApproach ε x) * ∏ i, ((f i (x i) : ℝ) : ℂ)) (𝓝[>] 0)
            (𝓝 (smearedWightmanFunction qft (List.ofFn fun i => (α i, f i)))) := by
  cases n with
  | zero =>
    refine ⟨fun _ => 1, differentiableOn_const _, fun _ _ => rfl, fun f => ?_⟩
    have h : (fun ε : ℝ => ∫ x : Fin 0 → EuclideanSpace ℝ (Fin 4),
        (1 : ℂ) * ∏ i, ((f i (x i) : ℝ) : ℂ)) = fun _ => 1 := funext fun ε => by
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
      rw [integral_const, volume_pi, Measure.pi_of_empty]
      simp
    rw [h, List.ofFn_zero, smearedWightmanFunction_nil]
    exact tendsto_const_nhds
  | succ k =>
    obtain ⟨n, π, σ, h1, h2⟩ := exists_split (fieldV hF)
    let P : Split hF n := ⟨π, σ, h1, h2⟩
    let v : Fin (k + 1) → Vec (Fin n) := fun i => P.π (Pi.single (α i) 1)
    refine ⟨P.sys.G k v, P.sys.G_holo v, P.sys.G_add v, fun f => ?_⟩
    have h := P.sys.G_boundary v (SchwartzMap.productTensor fun i => toPt (f i))
    rw [inner_word P α f] at h
    refine h.congr fun ε => ?_
    have hm : MeasurePreserving (MeasurableEquiv.piCongrRight fun _ : Fin (k + 1) =>
        (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm) :=
      volume_preserving_pi fun _ : Fin (k + 1) => PiLp.volume_preserving_ofLp (Fin 4)
    refine (hm.integral_comp' _).symm.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
    show P.sys.G k v (cplx (fun i => (x i).ofLp) (ε • ladder (k + 1))) *
      SchwartzMap.productTensor (fun i => toPt (f i)) (fun i => (x i).ofLp) = _
    rw [← approach_eq, SchwartzMap.productTensor_apply]
    exact congrArg (· * _) (P.sys.G_add v (tubeApproach ε x) fun μ => (ε : ℂ) * ie μ)

end PhysProof.PCT
