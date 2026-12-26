import PhysProof.Physics.QFT.Axioms.MinkowskiCausalRigidity
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! 1+1D Free Massless Wave Operator and Green's Operators — Explicit Lebesgue Green's functions. -/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace PhysProof.LCQFT.FreeScalar.Minkowski2

def mink2Inner (v w : ℝ × ℝ) : ℝ := -(v.1 * w.1) + v.2 * w.2

def toNull : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    ({ toFun := fun p => (p.1 + p.2, p.1 - p.2)
       invFun := fun q => ((q.1 + q.2) / 2, (q.1 - q.2) / 2)
       map_add' := fun p q => by ext <;> dsimp <;> ring
       map_smul' := fun c p => by ext <;> dsimp <;> ring
       left_inv := fun p => by ext <;> dsimp <;> ring
       right_inv := fun q => by ext <;> dsimp <;> ring } : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ))

def fromNull : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := toNull.symm

@[scoped simp] theorem toNull_apply (p : ℝ × ℝ) : toNull p = (p.1 + p.2, p.1 - p.2) := rfl

@[scoped simp] theorem fromNull_apply (q : ℝ × ℝ) :
    fromNull q = ((q.1 + q.2) / 2, (q.1 - q.2) / 2) := rfl

@[scoped simp] theorem fromNull_toNull (p : ℝ × ℝ) : fromNull (toNull p) = p :=
  toNull.symm_apply_apply p

@[scoped simp] theorem toNull_fromNull (q : ℝ × ℝ) : toNull (fromNull q) = q :=
  toNull.apply_symm_apply q

theorem planePrecedes_iff_null (x y : ℝ × ℝ) :
    PlanePrecedes x y ↔ (toNull x).1 ≤ (toNull y).1 ∧ (toNull x).2 ≤ (toNull y).2 :=
  planePrecedes_iff x y

theorem mink2Inner_fromNull (p q : ℝ × ℝ) :
    mink2Inner (fromNull p) (fromNull q) = -((p.1 * q.2 + p.2 * q.1) / 2) := by
  simp only [mink2Inner, fromNull_apply]
  ring

private def prodFinTwoEquiv : (ℝ × ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun p := ![p.1, p.2]
  invFun v := (v 0, v 1)
  map_add' p q := by ext i; fin_cases i <;> rfl
  map_smul' c p := by ext i; fin_cases i <;> rfl
  left_inv p := rfl
  right_inv v := by ext i; fin_cases i <;> rfl

private theorem prodFinTwoEquiv_symm_apply (v : Fin 2 → ℝ) :
    prodFinTwoEquiv.symm v = (v 0, v 1) := rfl

theorem det_prod_real (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
    L.det = (L (1, 0)).1 * (L (0, 1)).2 - (L (1, 0)).2 * (L (0, 1)).1 := by
  change LinearMap.det L.toLinearMap = _
  let e := prodFinTwoEquiv
  have hconj : LinearMap.det L.toLinearMap =
      LinearMap.det (e.toLinearMap.comp (L.toLinearMap.comp e.symm.toLinearMap)) := by
    have hc := LinearMap.det_conj L.toLinearMap e
    exact hc.symm
  rw [hconj, ← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 2)), Matrix.det_fin_two]
  have h0 : e.symm (Pi.single 0 1) = (1, 0) := by
    ext <;> simp [e, prodFinTwoEquiv_symm_apply]
  have h1 : e.symm (Pi.single 1 1) = (0, 1) := by
    ext <;> simp [e, prodFinTwoEquiv_symm_apply]
  have h00 : LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
      (e.toLinearMap.comp (L.toLinearMap.comp e.symm.toLinearMap)) 0 0 = (L (1, 0)).1 := by
    simp only [LinearMap.toMatrix_apply, Pi.basisFun_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, h0]
    rfl
  have h11 : LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
      (e.toLinearMap.comp (L.toLinearMap.comp e.symm.toLinearMap)) 1 1 = (L (0, 1)).2 := by
    simp only [LinearMap.toMatrix_apply, Pi.basisFun_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, h1]
    rfl
  have h01 : LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
      (e.toLinearMap.comp (L.toLinearMap.comp e.symm.toLinearMap)) 0 1 = (L (0, 1)).1 := by
    simp only [LinearMap.toMatrix_apply, Pi.basisFun_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, h1]
    rfl
  have h10 : LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
      (e.toLinearMap.comp (L.toLinearMap.comp e.symm.toLinearMap)) 1 0 = (L (1, 0)).2 := by
    simp only [LinearMap.toMatrix_apply, Pi.basisFun_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, h0]
    rfl
  rw [h00, h11, h01, h10]
  ring

theorem det_toNull : (toNull : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).det = -2 := by
  rw [det_prod_real]
  norm_num

theorem det_fromNull : (fromNull : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).det = -(1 / 2) := by
  rw [det_prod_real]
  norm_num

theorem volume_prod_real_isAddHaarMeasure : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  exact Measure.prod.instIsAddHaarMeasure volume volume

theorem integral_image_fromNull {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) (f : ℝ × ℝ → ℝ) :
    ∫ x in fromNull '' s, f x = (1 / 2 : ℝ) * ∫ q in s, f (fromNull q) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := volume_prod_real_isAddHaarMeasure
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume hs
    (f := (fromNull : ℝ × ℝ → ℝ × ℝ))
    (f' := fun _ => (fromNull : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)))
    (fun _ _ => fromNull.hasFDerivAt.hasFDerivWithinAt) fromNull.injective.injOn f
  rw [h, det_fromNull]
  have habs : |-(1 / 2 : ℝ)| = 1 / 2 := by norm_num
  simp only [habs, smul_eq_mul, integral_const_mul]

theorem integral_set_eq_null {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) (f : ℝ × ℝ → ℝ) :
    ∫ x in s, f x = (1 / 2 : ℝ) * ∫ q in toNull '' s, f (fromNull q) := by
  have hms : MeasurableSet (toNull '' s) :=
    toNull.toHomeomorph.toMeasurableEquiv.measurableSet_image.2 hs
  have him : fromNull '' (toNull '' s) = s := by
    ext x
    constructor
    · rintro ⟨q, ⟨y, hy, rfl⟩, rfl⟩
      simpa using hy
    · intro hx
      exact ⟨toNull x, ⟨x, hx, rfl⟩, fromNull_toNull x⟩
  have h := integral_image_fromNull hms f
  rwa [him] at h

theorem integral_univ_eq_null (f : ℝ × ℝ → ℝ) :
    ∫ x : ℝ × ℝ, f x = (1 / 2 : ℝ) * ∫ q : ℝ × ℝ, f (fromNull q) := by
  rw [← setIntegral_univ, integral_set_eq_null MeasurableSet.univ]
  have him : toNull '' (Set.univ : Set (ℝ × ℝ)) = Set.univ := by
    ext q
    exact ⟨fun _ => trivial, fun _ => ⟨fromNull q, trivial, toNull_fromNull q⟩⟩
  rw [him, setIntegral_univ]

section Derivatives

def dTime (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ φ p (1, 0)

def dSpace (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ φ p (0, 1)

def dFirst (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := fderiv ℝ ψ q (1, 0)

def dSecond (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := fderiv ℝ ψ q (0, 1)

def box2 (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := dTime (dTime φ) p - dSpace (dSpace φ) p

theorem contDiff_fderiv_eval {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (v : ℝ × ℝ) :
    ContDiff ℝ ∞ (fun p => fderiv ℝ φ p v) :=
  (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp (hφ.fderiv_right (by simp))

theorem contDiff_dTime {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (dTime φ) :=
  contDiff_fderiv_eval hφ (1, 0)

theorem contDiff_dSpace {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (dSpace φ) :=
  contDiff_fderiv_eval hφ (0, 1)

theorem contDiff_dFirst {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ (dFirst ψ) :=
  contDiff_fderiv_eval hψ (1, 0)

theorem contDiff_dSecond {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) : ContDiff ℝ ∞ (dSecond ψ) :=
  contDiff_fderiv_eval hψ (0, 1)

theorem contDiff_box2 {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (box2 φ) :=
  (contDiff_dTime (contDiff_dTime hφ)).sub (contDiff_dSpace (contDiff_dSpace hφ))

theorem hasDerivAt_dFirst {ψ : ℝ × ℝ → ℝ} {u v : ℝ} (hψ : DifferentiableAt ℝ ψ (u, v)) :
    HasDerivAt (fun u' => ψ (u', v)) (dFirst ψ (u, v)) u := by
  have h1 : HasDerivAt (fun u' : ℝ => (u', v)) (1, 0) u :=
    (hasDerivAt_id u).prodMk (hasDerivAt_const u v)
  exact hψ.hasFDerivAt.comp_hasDerivAt u h1

theorem hasDerivAt_dSecond {ψ : ℝ × ℝ → ℝ} {u v : ℝ} (hψ : DifferentiableAt ℝ ψ (u, v)) :
    HasDerivAt (fun v' => ψ (u, v')) (dSecond ψ (u, v)) v := by
  have h1 : HasDerivAt (fun v' : ℝ => (u, v')) (0, 1) v :=
    (hasDerivAt_const v u).prodMk (hasDerivAt_id v)
  exact hψ.hasFDerivAt.comp_hasDerivAt v h1

theorem dFirst_eq_deriv {ψ : ℝ × ℝ → ℝ} {u v : ℝ} (hψ : DifferentiableAt ℝ ψ (u, v)) :
    dFirst ψ (u, v) = deriv (fun u' => ψ (u', v)) u :=
  (hasDerivAt_dFirst hψ).deriv.symm

theorem dSecond_eq_deriv {ψ : ℝ × ℝ → ℝ} {u v : ℝ} (hψ : DifferentiableAt ℝ ψ (u, v)) :
    dSecond ψ (u, v) = deriv (fun v' => ψ (u, v')) v :=
  (hasDerivAt_dSecond hψ).deriv.symm

theorem fderiv_eval_local {φ ψ : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (heq : ∀ y ∈ U, φ y = ψ y) (v : ℝ × ℝ) :
    ∀ x ∈ U, fderiv ℝ φ x v = fderiv ℝ ψ x v := by
  intro x hx
  have hev : φ =ᶠ[𝓝 x] ψ := Filter.eventually_of_mem (hU.mem_nhds hx) heq
  rw [hev.fderiv_eq]

theorem box2_local {φ ψ : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (heq : ∀ y ∈ U, φ y = ψ y) : ∀ x ∈ U, box2 φ x = box2 ψ x := by
  intro x hx
  have ht : ∀ y ∈ U, dTime φ y = dTime ψ y := fderiv_eval_local hU heq (1, 0)
  have hs : ∀ y ∈ U, dSpace φ y = dSpace ψ y := fderiv_eval_local hU heq (0, 1)
  have htt := fderiv_eval_local hU ht (1, 0) x hx
  have hss := fderiv_eval_local hU hs (0, 1) x hx
  change dTime (dTime φ) x - dSpace (dSpace φ) x = dTime (dTime ψ) x - dSpace (dSpace ψ) x
  rw [dTime, dSpace, dTime, dSpace, htt, hss]

theorem dTime_zero : dTime 0 = 0 := by
  ext p
  change fderiv ℝ (fun _ : ℝ × ℝ => (0 : ℝ)) p (1, 0) = 0
  simp

theorem dSpace_zero : dSpace 0 = 0 := by
  ext p
  change fderiv ℝ (fun _ : ℝ × ℝ => (0 : ℝ)) p (0, 1) = 0
  simp

theorem box2_zero : box2 0 = 0 := by
  ext p
  simp [box2, dTime_zero, dSpace_zero]

theorem box2_add {φ ψ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) :
    box2 (φ + ψ) = box2 φ + box2 ψ := by
  have hdT : dTime (φ + ψ) = dTime φ + dTime ψ := by
    ext p
    change fderiv ℝ (φ + ψ) p (1, 0) = fderiv ℝ φ p (1, 0) + fderiv ℝ ψ p (1, 0)
    rw [fderiv_add (hφ.differentiable (by simp) p) (hψ.differentiable (by simp) p)]
    rfl
  have hdS : dSpace (φ + ψ) = dSpace φ + dSpace ψ := by
    ext p
    change fderiv ℝ (φ + ψ) p (0, 1) = fderiv ℝ φ p (0, 1) + fderiv ℝ ψ p (0, 1)
    rw [fderiv_add (hφ.differentiable (by simp) p) (hψ.differentiable (by simp) p)]
    rfl
  ext p
  simp only [box2, Pi.add_apply, hdT, hdS]
  have hTT : dTime (dTime φ + dTime ψ) p = dTime (dTime φ) p + dTime (dTime ψ) p := by
    change fderiv ℝ (dTime φ + dTime ψ) p (1, 0) = _
    rw [fderiv_add ((contDiff_dTime hφ).differentiable (by simp) p)
      ((contDiff_dTime hψ).differentiable (by simp) p)]
    rfl
  have hSS : dSpace (dSpace φ + dSpace ψ) p = dSpace (dSpace φ) p + dSpace (dSpace ψ) p := by
    change fderiv ℝ (dSpace φ + dSpace ψ) p (0, 1) = _
    rw [fderiv_add ((contDiff_dSpace hφ).differentiable (by simp) p)
      ((contDiff_dSpace hψ).differentiable (by simp) p)]
    rfl
  rw [hTT, hSS]
  ring

theorem box2_smul (c : ℝ) {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    box2 (c • φ) = c • box2 φ := by
  have hdT : dTime (c • φ) = c • dTime φ := by
    ext p
    change fderiv ℝ (c • φ) p (1, 0) = c * fderiv ℝ φ p (1, 0)
    rw [fderiv_const_smul (hφ.differentiable (by simp) p)]
    rfl
  have hdS : dSpace (c • φ) = c • dSpace φ := by
    ext p
    change fderiv ℝ (c • φ) p (0, 1) = c * fderiv ℝ φ p (0, 1)
    rw [fderiv_const_smul (hφ.differentiable (by simp) p)]
    rfl
  ext p
  simp only [box2, Pi.smul_apply, smul_eq_mul, hdT, hdS]
  have hTT : dTime (c • dTime φ) p = c * dTime (dTime φ) p := by
    change fderiv ℝ (c • dTime φ) p (1, 0) = _
    rw [fderiv_const_smul ((contDiff_dTime hφ).differentiable (by simp) p)]
    rfl
  have hSS : dSpace (c • dSpace φ) p = c * dSpace (dSpace φ) p := by
    change fderiv ℝ (c • dSpace φ) p (0, 1) = _
    rw [fderiv_const_smul ((contDiff_dSpace hφ).differentiable (by simp) p)]
    rfl
  rw [hTT, hSS]
  ring

theorem tsupport_box2_subset (φ : ℝ × ℝ → ℝ) : tsupport (box2 φ) ⊆ tsupport φ := by
  refine closure_minimal (fun x hx => ?_) isClosed_closure
  by_contra hnot
  have h0 := box2_local isClosed_closure.isOpen_compl
    (fun y hy => image_eq_zero_of_notMem_tsupport hy) x hnot
  change box2 φ x = box2 0 x at h0
  rw [box2_zero, Pi.zero_apply] at h0
  exact hx h0

theorem fderiv_eval_fderiv_eval {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (p v w : ℝ × ℝ) :
    fderiv ℝ (fun y => fderiv ℝ φ y v) p w = fderiv ℝ (fderiv ℝ φ) p w v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) p :=
    (hφ.fderiv_right (m := 1) (by simp)).differentiable (by simp) p
  have hcomp := ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp p hd.hasFDerivAt).fderiv
  change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ v) ∘ fderiv ℝ φ) p w = _
  rw [hcomp]
  rfl

theorem dFirst_dSecond_eq_dSecond_dFirst {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (q : ℝ × ℝ) :
    dFirst (dSecond ψ) q = dSecond (dFirst ψ) q := by
  change fderiv ℝ (fun y => fderiv ℝ ψ y (0, 1)) q (1, 0) =
    fderiv ℝ (fun y => fderiv ℝ ψ y (1, 0)) q (0, 1)
  rw [fderiv_eval_fderiv_eval hψ q (0, 1) (1, 0), fderiv_eval_fderiv_eval hψ q (1, 0) (0, 1)]
  exact (hψ.contDiffAt.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)

theorem dTime_dSpace_eq_dSpace_dTime {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (p : ℝ × ℝ) :
    dTime (dSpace φ) p = dSpace (dTime φ) p :=
  dFirst_dSecond_eq_dSecond_dFirst hφ p

theorem dFirst_comp_fromNull {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (q : ℝ × ℝ) :
    dFirst (φ ∘ fromNull) q =
      (1 / 2 : ℝ) * (dTime φ (fromNull q) + dSpace φ (fromNull q)) := by
  have hcomp := fderiv_comp q (hφ.differentiable (by simp) (fromNull q))
    (fromNull.differentiableAt)
  rw [dFirst, hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.fderiv]
  have hv : (fromNull : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (1, 0) =
      (1 / 2 : ℝ) • ((1 : ℝ), (0 : ℝ)) + (1 / 2 : ℝ) • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [dTime, dSpace]
  ring

theorem dSecond_comp_fromNull {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (q : ℝ × ℝ) :
    dSecond (φ ∘ fromNull) q =
      (1 / 2 : ℝ) * (dTime φ (fromNull q) - dSpace φ (fromNull q)) := by
  have hcomp := fderiv_comp q (hφ.differentiable (by simp) (fromNull q))
    (fromNull.differentiableAt)
  rw [dSecond, hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.fderiv]
  have hv : (fromNull : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (0, 1) =
      (1 / 2 : ℝ) • ((1 : ℝ), (0 : ℝ)) + (-(1 / 2 : ℝ)) • ((0 : ℝ), (1 : ℝ)) := by
    ext
    · simp
    · simp; ring
  rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [dTime, dSpace]
  ring

theorem box2_eq_four_dSecond_dFirst {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (q : ℝ × ℝ) :
    box2 φ (fromNull q) = 4 * dSecond (dFirst (φ ∘ fromNull)) q := by
  have hfun : dFirst (φ ∘ fromNull) =
      fun r => ((1 / 2 : ℝ) • (dTime φ + dSpace φ)) (fromNull r) := by
    ext r
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    exact dFirst_comp_fromNull hφ r
  have hsm : ContDiff ℝ ∞ ((1 / 2 : ℝ) • (dTime φ + dSpace φ)) :=
    ((contDiff_dTime hφ).add (contDiff_dSpace hφ)).const_smul (1 / 2 : ℝ)
  have h2 := dSecond_comp_fromNull hsm q
  change dSecond (((1 / 2 : ℝ) • (dTime φ + dSpace φ)) ∘ fromNull) q = _ at h2
  rw [hfun]
  change box2 φ (fromNull q) =
    4 * dSecond (((1 / 2 : ℝ) • (dTime φ + dSpace φ)) ∘ fromNull) q
  rw [h2]
  have hdT : dTime ((1 / 2 : ℝ) • (dTime φ + dSpace φ)) (fromNull q) =
      (1 / 2 : ℝ) * (dTime (dTime φ) (fromNull q) + dTime (dSpace φ) (fromNull q)) := by
    change fderiv ℝ ((1 / 2 : ℝ) • (dTime φ + dSpace φ)) (fromNull q) (1, 0) = _
    rw [fderiv_const_smul (((contDiff_dTime hφ).differentiable (by simp) _).add
      ((contDiff_dSpace hφ).differentiable (by simp) _)),
      fderiv_add ((contDiff_dTime hφ).differentiable (by simp) _)
        ((contDiff_dSpace hφ).differentiable (by simp) _)]
    rfl
  have hdS : dSpace ((1 / 2 : ℝ) • (dTime φ + dSpace φ)) (fromNull q) =
      (1 / 2 : ℝ) * (dSpace (dTime φ) (fromNull q) + dSpace (dSpace φ) (fromNull q)) := by
    change fderiv ℝ ((1 / 2 : ℝ) • (dTime φ + dSpace φ)) (fromNull q) (0, 1) = _
    rw [fderiv_const_smul (((contDiff_dTime hφ).differentiable (by simp) _).add
      ((contDiff_dSpace hφ).differentiable (by simp) _)),
      fderiv_add ((contDiff_dTime hφ).differentiable (by simp) _)
        ((contDiff_dSpace hφ).differentiable (by simp) _)]
    rfl
  rw [hdT, hdS, dTime_dSpace_eq_dSpace_dTime hφ (fromNull q), box2]
  ring

theorem box2_apply_eq_four_dSecond_dFirst {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (p : ℝ × ℝ) :
    box2 φ p = 4 * dSecond (dFirst (φ ∘ fromNull)) (toNull p) := by
  simpa only [fromNull_toNull] using box2_eq_four_dSecond_dFirst hφ (toNull p)

end Derivatives

section CausalSets

def planeCausalFuture (K : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {z | ∃ x ∈ K, PlanePrecedes x z}

def planeCausalPast (K : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {z | ∃ y ∈ K, PlanePrecedes z y}

theorem exists_null_box_bound_of_compact {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    ∃ M : ℝ, 0 < M ∧ toNull '' K ⊆ Ioo (-M) M ×ˢ Ioo (-M) M := by
  have hKc : IsCompact (toNull '' K) := hK.image toNull.continuous
  obtain ⟨R, hR⟩ := hKc.isBounded.subset_closedBall (0 : ℝ × ℝ)
  refine ⟨max R 0 + 1, by positivity, ?_⟩
  intro q hq
  have hnorm : ‖q‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR hq
  have h1 : |q.1| ≤ R := (Real.norm_eq_abs q.1 ▸ norm_fst_le q).trans hnorm
  have h2 : |q.2| ≤ R := (Real.norm_eq_abs q.2 ▸ norm_snd_le q).trans hnorm
  have h1' := abs_le.1 h1
  have h2' := abs_le.1 h2
  have hM : R < max R 0 + 1 := lt_of_le_of_lt (le_max_left R 0) (lt_add_one _)
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem isClosed_planeCausalFuture {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    IsClosed (planeCausalFuture K) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u z hu hz
  choose x hxK hxz using hu
  obtain ⟨x₀, hx₀K, φ, hφmono, hφlim⟩ := hK.isSeqCompact hxK
  refine ⟨x₀, hx₀K, ?_⟩
  rw [planePrecedes_iff_null]
  have h1 : ∀ n, (toNull (x (φ n))).1 ≤ (toNull (u (φ n))).1 :=
    fun n => ((planePrecedes_iff_null _ _).1 (hxz (φ n))).1
  have h2 : ∀ n, (toNull (x (φ n))).2 ≤ (toNull (u (φ n))).2 :=
    fun n => ((planePrecedes_iff_null _ _).1 (hxz (φ n))).2
  have hx1 : Tendsto (fun n => (toNull (x (φ n))).1) atTop (𝓝 (toNull x₀).1) :=
    (continuous_fst.comp toNull.continuous).continuousAt.tendsto.comp hφlim
  have hx2 : Tendsto (fun n => (toNull (x (φ n))).2) atTop (𝓝 (toNull x₀).2) :=
    (continuous_snd.comp toNull.continuous).continuousAt.tendsto.comp hφlim
  have hz1 : Tendsto (fun n => (toNull (u (φ n))).1) atTop (𝓝 (toNull z).1) :=
    ((continuous_fst.comp toNull.continuous).continuousAt.tendsto.comp hz).comp
      hφmono.tendsto_atTop
  have hz2 : Tendsto (fun n => (toNull (u (φ n))).2) atTop (𝓝 (toNull z).2) :=
    ((continuous_snd.comp toNull.continuous).continuousAt.tendsto.comp hz).comp
      hφmono.tendsto_atTop
  exact ⟨le_of_tendsto_of_tendsto hx1 hz1 (Eventually.of_forall h1),
    le_of_tendsto_of_tendsto hx2 hz2 (Eventually.of_forall h2)⟩

theorem isClosed_planeCausalPast {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    IsClosed (planeCausalPast K) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u z hu hz
  choose y hyK hzy using hu
  obtain ⟨y₀, hy₀K, φ, hφmono, hφlim⟩ := hK.isSeqCompact hyK
  refine ⟨y₀, hy₀K, ?_⟩
  rw [planePrecedes_iff_null]
  have h1 : ∀ n, (toNull (u (φ n))).1 ≤ (toNull (y (φ n))).1 :=
    fun n => ((planePrecedes_iff_null _ _).1 (hzy (φ n))).1
  have h2 : ∀ n, (toNull (u (φ n))).2 ≤ (toNull (y (φ n))).2 :=
    fun n => ((planePrecedes_iff_null _ _).1 (hzy (φ n))).2
  have hy1 : Tendsto (fun n => (toNull (y (φ n))).1) atTop (𝓝 (toNull y₀).1) :=
    (continuous_fst.comp toNull.continuous).continuousAt.tendsto.comp hφlim
  have hy2 : Tendsto (fun n => (toNull (y (φ n))).2) atTop (𝓝 (toNull y₀).2) :=
    (continuous_snd.comp toNull.continuous).continuousAt.tendsto.comp hφlim
  have hz1 : Tendsto (fun n => (toNull (u (φ n))).1) atTop (𝓝 (toNull z).1) :=
    ((continuous_fst.comp toNull.continuous).continuousAt.tendsto.comp hz).comp
      hφmono.tendsto_atTop
  have hz2 : Tendsto (fun n => (toNull (u (φ n))).2) atTop (𝓝 (toNull z).2) :=
    ((continuous_snd.comp toNull.continuous).continuousAt.tendsto.comp hz).comp
      hφmono.tendsto_atTop
  exact ⟨le_of_tendsto_of_tendsto hz1 hy1 (Eventually.of_forall h1),
    le_of_tendsto_of_tendsto hz2 hy2 (Eventually.of_forall h2)⟩

theorem isCompact_planeCausalInter {K₁ K₂ : Set (ℝ × ℝ)} (hK₁ : IsCompact K₁)
    (hK₂ : IsCompact K₂) : IsCompact (planeCausalFuture K₁ ∩ planeCausalPast K₂) := by
  obtain ⟨M₁, _, hM₁⟩ := exists_null_box_bound_of_compact hK₁
  obtain ⟨M₂, _, hM₂⟩ := exists_null_box_bound_of_compact hK₂
  let M : ℝ := max M₁ M₂
  let box : Set (ℝ × ℝ) := fromNull '' (Icc (-M) M ×ˢ Icc (-M) M)
  have hbox : IsCompact box := (isCompact_Icc.prod isCompact_Icc).image fromNull.continuous
  have hcl : IsClosed (planeCausalFuture K₁ ∩ planeCausalPast K₂) :=
    (isClosed_planeCausalFuture hK₁).inter (isClosed_planeCausalPast hK₂)
  refine hbox.of_isClosed_subset hcl ?_
  rintro z ⟨⟨x, hx, hxz⟩, ⟨y, hy, hzy⟩⟩
  have hxB := hM₁ ⟨x, hx, rfl⟩
  have hyB := hM₂ ⟨y, hy, rfl⟩
  have hxz' := (planePrecedes_iff_null x z).1 hxz
  have hzy' := (planePrecedes_iff_null z y).1 hzy
  refine ⟨toNull z, ?_, fromNull_toNull z⟩
  have hM1 : M₁ ≤ M := le_max_left _ _
  have hM2 : M₂ ≤ M := le_max_right _ _
  exact ⟨⟨by linarith [hxB.1.1], by linarith [hyB.1.2]⟩,
    ⟨by linarith [hxB.2.1], by linarith [hyB.2.2]⟩⟩

end CausalSets

section GreensOperators

def E_ret (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ q in {q : ℝ × ℝ | PlanePrecedes q p}, f q

def E_adv (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ q in {q : ℝ × ℝ | PlanePrecedes p q}, f q

def E_causal (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  E_ret f p - E_adv f p

theorem measurableSet_pastCone (p : ℝ × ℝ) :
    MeasurableSet {q : ℝ × ℝ | PlanePrecedes q p} := by
  have heq : {q : ℝ × ℝ | PlanePrecedes q p} =
      toNull ⁻¹' (Iic (toNull p).1 ×ˢ Iic (toNull p).2) := by
    ext q
    exact planePrecedes_iff_null q p
  rw [heq]
  exact (measurableSet_Iic.prod measurableSet_Iic).preimage toNull.continuous.measurable

theorem measurableSet_futureCone (p : ℝ × ℝ) :
    MeasurableSet {q : ℝ × ℝ | PlanePrecedes p q} := by
  have heq : {q : ℝ × ℝ | PlanePrecedes p q} =
      toNull ⁻¹' (Ici (toNull p).1 ×ˢ Ici (toNull p).2) := by
    ext q
    exact planePrecedes_iff_null p q
  rw [heq]
  exact (measurableSet_Ici.prod measurableSet_Ici).preimage toNull.continuous.measurable

theorem E_ret_eq_nullIntegral (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    E_ret f p =
      (1 / 4 : ℝ) * ∫ q in Iic (toNull p).1 ×ˢ Iic (toNull p).2, f (fromNull q) := by
  rw [E_ret, integral_set_eq_null (measurableSet_pastCone p)]
  have him : toNull '' {q : ℝ × ℝ | PlanePrecedes q p} =
      Iic (toNull p).1 ×ˢ Iic (toNull p).2 := by
    ext r
    constructor
    · rintro ⟨q, hqp, rfl⟩
      exact (planePrecedes_iff_null q p).1 hqp
    · intro hr
      refine ⟨fromNull r, ?_, toNull_fromNull r⟩
      change PlanePrecedes (fromNull r) p
      rw [planePrecedes_iff_null, toNull_fromNull]
      exact hr
  rw [him]
  ring

theorem E_adv_eq_nullIntegral (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    E_adv f p =
      (1 / 4 : ℝ) * ∫ q in Ici (toNull p).1 ×ˢ Ici (toNull p).2, f (fromNull q) := by
  rw [E_adv, integral_set_eq_null (measurableSet_futureCone p)]
  have him : toNull '' {q : ℝ × ℝ | PlanePrecedes p q} =
      Ici (toNull p).1 ×ˢ Ici (toNull p).2 := by
    ext r
    constructor
    · rintro ⟨q, hpq, rfl⟩
      exact (planePrecedes_iff_null p q).1 hpq
    · intro hr
      refine ⟨fromNull r, ?_, toNull_fromNull r⟩
      change PlanePrecedes p (fromNull r)
      rw [planePrecedes_iff_null, toNull_fromNull]
      exact hr
  rw [him]
  ring

theorem E_ret_zero : E_ret 0 = 0 := by
  ext p
  simp [E_ret]

theorem E_adv_zero : E_adv 0 = 0 := by
  ext p
  simp [E_adv]

theorem E_ret_add {f g : ℝ × ℝ → ℝ} (hf : Integrable f volume) (hg : Integrable g volume) :
    E_ret (f + g) = E_ret f + E_ret g := by
  ext p
  simp only [E_ret, Pi.add_apply]
  rw [integral_add hf.integrableOn hg.integrableOn]
  ring

theorem E_adv_add {f g : ℝ × ℝ → ℝ} (hf : Integrable f volume) (hg : Integrable g volume) :
    E_adv (f + g) = E_adv f + E_adv g := by
  ext p
  simp only [E_adv, Pi.add_apply]
  rw [integral_add hf.integrableOn hg.integrableOn]
  ring

theorem E_ret_smul (c : ℝ) (f : ℝ × ℝ → ℝ) : E_ret (c • f) = c • E_ret f := by
  ext p
  simp only [E_ret, Pi.smul_apply, smul_eq_mul, integral_const_mul]
  ring

theorem E_adv_smul (c : ℝ) (f : ℝ × ℝ → ℝ) : E_adv (c • f) = c • E_adv f := by
  ext p
  simp only [E_adv, Pi.smul_apply, smul_eq_mul, integral_const_mul]
  ring

theorem tsupport_E_ret_subset {f : ℝ × ℝ → ℝ} (hf : HasCompactSupport f) :
    tsupport (E_ret f) ⊆ planeCausalFuture (tsupport f) := by
  refine closure_minimal (fun p hp => ?_) (isClosed_planeCausalFuture hf)
  by_contra hnot
  have hzero : ∀ q ∈ {q : ℝ × ℝ | PlanePrecedes q p}, f q = 0 := by
    intro q hqp
    refine image_eq_zero_of_notMem_tsupport fun hq => hnot ⟨q, hq, hqp⟩
  have hE0 : E_ret f p = 0 := by
    rw [E_ret, setIntegral_eq_zero_of_forall_eq_zero hzero, mul_zero]
  exact hp hE0

theorem tsupport_E_adv_subset {f : ℝ × ℝ → ℝ} (hf : HasCompactSupport f) :
    tsupport (E_adv f) ⊆ planeCausalPast (tsupport f) := by
  refine closure_minimal (fun p hp => ?_) (isClosed_planeCausalPast hf)
  by_contra hnot
  have hzero : ∀ q ∈ {q : ℝ × ℝ | PlanePrecedes p q}, f q = 0 := by
    intro q hpq
    refine image_eq_zero_of_notMem_tsupport fun hq => hnot ⟨q, hq, hpq⟩
  have hE0 : E_adv f p = 0 := by
    rw [E_adv, setIntegral_eq_zero_of_forall_eq_zero hzero, mul_zero]
  exact hp hE0

private theorem E_ret_eq_shifted_box {f : ℝ × ℝ → ℝ} {M B : ℝ}
    (hsupp : toNull '' tsupport f ⊆ Ioo (-M) M ×ˢ Ioo (-M) M)
    {p : ℝ × ℝ} (hp1 : |(toNull p).1| < B) (hp2 : |(toNull p).2| < B) :
    E_ret f p =
      (1 / 4 : ℝ) *
        ∫ r in Icc 0 (B + M) ×ˢ Icc 0 (B + M),
          f (fromNull ((toNull p).1 - r.1, (toNull p).2 - r.2)) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := volume_prod_real_isAddHaarMeasure
  rw [E_ret_eq_nullIntegral]
  congr 1
  set u := (toNull p).1
  set v := (toNull p).2
  let T : ℝ × ℝ → ℝ × ℝ := fun r => (u - r.1, v - r.2)
  have hT_fderiv : ∀ r, HasFDerivAt T (-ContinuousLinearMap.id ℝ (ℝ × ℝ)) r := by
    intro r
    have hconst : HasFDerivAt (fun _ : ℝ × ℝ => (u, v)) (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) r :=
      hasFDerivAt_const (u, v) r
    have hid : HasFDerivAt (fun x : ℝ × ℝ => x) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) r :=
      hasFDerivAt_id r
    have hsub := hconst.sub hid
    have hTeq : T = (fun _ : ℝ × ℝ => (u, v)) - (fun x => x) := by ext <;> rfl
    rw [hTeq]
    simpa using hsub
  have hdet : (-ContinuousLinearMap.id ℝ (ℝ × ℝ)).det = 1 := by
    rw [det_prod_real]
    norm_num
  have hT_inj : Function.Injective T := by
    intro r₁ r₂ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    dsimp [T] at h1 h2
    ext <;> linarith
  have hIci_img : T '' (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) = Iic u ×ˢ Iic v := by
    ext q
    constructor
    · rintro ⟨r, ⟨hr1, hr2⟩, rfl⟩
      simp only [mem_Ici] at hr1 hr2
      exact ⟨by change u - r.1 ≤ u; linarith, by change v - r.2 ≤ v; linarith⟩
    · rintro ⟨hq1, hq2⟩
      simp only [mem_Iic] at hq1 hq2
      refine ⟨(u - q.1, v - q.2), ⟨by simp only [mem_Ici]; linarith,
        by simp only [mem_Ici]; linarith⟩, ?_⟩
      ext <;> dsimp [T] <;> ring
  have hshift := integral_image_eq_integral_abs_det_fderiv_smul volume
    (s := Ici (0 : ℝ) ×ˢ Ici (0 : ℝ))
    (measurableSet_Ici.prod measurableSet_Ici)
    (fun r _ => (hT_fderiv r).hasFDerivWithinAt) hT_inj.injOn (fun q => f (fromNull q))
  rw [hIci_img] at hshift
  rw [hshift]
  simp only [hdet, abs_one, one_smul]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (measurableSet_Ici.prod measurableSet_Ici)
    (Set.prod_mono Icc_subset_Ici_self Icc_subset_Ici_self) ?_
  intro r hr
  refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
  have hbox := hsupp ⟨fromNull (T r), hmem, toNull_fromNull (T r)⟩
  have huB := abs_lt.1 hp1
  have hvB := abs_lt.1 hp2
  apply hr.2
  refine ⟨⟨hr.1.1, ?_⟩, ⟨hr.1.2, ?_⟩⟩
  · dsimp [T] at hbox
    linarith [hbox.1.1, huB.2]
  · dsimp [T] at hbox
    linarith [hbox.2.1, hvB.2]

private theorem E_adv_eq_shifted_box {f : ℝ × ℝ → ℝ} {M B : ℝ}
    (hsupp : toNull '' tsupport f ⊆ Ioo (-M) M ×ˢ Ioo (-M) M)
    {p : ℝ × ℝ} (hp1 : |(toNull p).1| < B) (hp2 : |(toNull p).2| < B) :
    E_adv f p =
      (1 / 4 : ℝ) *
        ∫ r in Icc 0 (B + M) ×ˢ Icc 0 (B + M),
          f (fromNull ((toNull p).1 + r.1, (toNull p).2 + r.2)) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := volume_prod_real_isAddHaarMeasure
  rw [E_adv_eq_nullIntegral]
  congr 1
  set u := (toNull p).1
  set v := (toNull p).2
  let T : ℝ × ℝ → ℝ × ℝ := fun r => (u + r.1, v + r.2)
  have hT_fderiv : ∀ r, HasFDerivAt T (ContinuousLinearMap.id ℝ (ℝ × ℝ)) r := by
    intro r
    have hconst : HasFDerivAt (fun _ : ℝ × ℝ => (u, v)) (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) r :=
      hasFDerivAt_const (u, v) r
    have hid : HasFDerivAt (fun x : ℝ × ℝ => x) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) r :=
      hasFDerivAt_id r
    have hadd := hconst.add hid
    have hTeq : T = (fun _ : ℝ × ℝ => (u, v)) + (fun x => x) := by ext <;> rfl
    rw [hTeq]
    simpa using hadd
  have hdet : (ContinuousLinearMap.id ℝ (ℝ × ℝ)).det = 1 := by
    rw [det_prod_real]
    norm_num
  have hT_inj : Function.Injective T := by
    intro r₁ r₂ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    dsimp [T] at h1 h2
    ext <;> linarith
  have hIci_img : T '' (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) = Ici u ×ˢ Ici v := by
    ext q
    constructor
    · rintro ⟨r, ⟨hr1, hr2⟩, rfl⟩
      simp only [mem_Ici] at hr1 hr2
      exact ⟨by change u ≤ u + r.1; linarith, by change v ≤ v + r.2; linarith⟩
    · rintro ⟨hq1, hq2⟩
      simp only [mem_Ici] at hq1 hq2
      refine ⟨(q.1 - u, q.2 - v), ⟨by simp only [mem_Ici]; linarith,
        by simp only [mem_Ici]; linarith⟩, ?_⟩
      ext <;> dsimp [T] <;> ring
  have hshift := integral_image_eq_integral_abs_det_fderiv_smul volume
    (s := Ici (0 : ℝ) ×ˢ Ici (0 : ℝ))
    (measurableSet_Ici.prod measurableSet_Ici)
    (fun r _ => (hT_fderiv r).hasFDerivWithinAt) hT_inj.injOn (fun q => f (fromNull q))
  rw [hIci_img] at hshift
  rw [hshift]
  simp only [hdet, abs_one, one_smul]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (measurableSet_Ici.prod measurableSet_Ici)
    (Set.prod_mono Icc_subset_Ici_self Icc_subset_Ici_self) ?_
  intro r hr
  refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
  have hbox := hsupp ⟨fromNull (T r), hmem, toNull_fromNull (T r)⟩
  have huB := abs_lt.1 hp1
  have hvB := abs_lt.1 hp2
  apply hr.2
  refine ⟨⟨hr.1.1, ?_⟩, ⟨hr.1.2, ?_⟩⟩
  · dsimp [T] at hbox
    linarith [hbox.1.2, huB.1]
  · dsimp [T] at hbox
    linarith [hbox.2.2, hvB.1]

theorem contDiff_E_ret {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f) :
    ContDiff ℝ ∞ (E_ret f) := by
  obtain ⟨M, -, hbox⟩ := exists_null_box_bound_of_compact hsupp
  rw [contDiff_iff_contDiffAt]
  intro p₀
  let B : ℝ := max |(toNull p₀).1| |(toNull p₀).2| + 1
  let U : Set (ℝ × ℝ) := {p | |(toNull p).1| < B ∧ |(toNull p).2| < B}
  have hUopen : IsOpen U :=
    (isOpen_lt (continuous_abs.comp (continuous_fst.comp toNull.continuous)) continuous_const).inter
      (isOpen_lt (continuous_abs.comp (continuous_snd.comp toNull.continuous)) continuous_const)
  have hp₀U : p₀ ∈ U :=
    ⟨lt_of_le_of_lt (le_max_left _ _) (lt_add_one _),
      lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)⟩
  let Q : Set (ℝ × ℝ) := Icc 0 (B + M) ×ˢ Icc 0 (B + M)
  have hQcomp : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hQmeas : volume Q ≠ ⊤ := hQcomp.measure_lt_top.ne
  let g : (ℝ × ℝ) → (ℝ × ℝ) → ℝ :=
    fun p r => f (fromNull ((toNull p).1 - r.1, (toNull p).2 - r.2))
  have hg : ContDiff ℝ ∞ (Function.uncurry g) := by
    have hmap : ContDiff ℝ ∞ (fun pr : (ℝ × ℝ) × (ℝ × ℝ) =>
        fromNull ((toNull pr.1).1 - pr.2.1, (toNull pr.1).2 - pr.2.2)) :=
      fromNull.contDiff.comp
        (((contDiff_fst.comp (toNull.contDiff.comp contDiff_fst)).sub
            (contDiff_fst.comp contDiff_snd)).prodMk
          ((contDiff_snd.comp (toNull.contDiff.comp contDiff_fst)).sub
            (contDiff_snd.comp contDiff_snd)))
    exact hf.comp hmap
  have hpar : ContDiff ℝ ∞ (fun p => (1 / 4 : ℝ) * ∫ r in Q, g p r) :=
    contDiff_const.mul (ContDiff.parametric_integral hQcomp Subset.rfl hQmeas hg)
  refine hpar.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [hUopen.mem_nhds hp₀U] with p hp
  exact E_ret_eq_shifted_box hbox hp.1 hp.2

theorem contDiff_E_adv {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f) :
    ContDiff ℝ ∞ (E_adv f) := by
  obtain ⟨M, -, hbox⟩ := exists_null_box_bound_of_compact hsupp
  rw [contDiff_iff_contDiffAt]
  intro p₀
  let B : ℝ := max |(toNull p₀).1| |(toNull p₀).2| + 1
  let U : Set (ℝ × ℝ) := {p | |(toNull p).1| < B ∧ |(toNull p).2| < B}
  have hUopen : IsOpen U :=
    (isOpen_lt (continuous_abs.comp (continuous_fst.comp toNull.continuous)) continuous_const).inter
      (isOpen_lt (continuous_abs.comp (continuous_snd.comp toNull.continuous)) continuous_const)
  have hp₀U : p₀ ∈ U :=
    ⟨lt_of_le_of_lt (le_max_left _ _) (lt_add_one _),
      lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)⟩
  let Q : Set (ℝ × ℝ) := Icc 0 (B + M) ×ˢ Icc 0 (B + M)
  have hQcomp : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hQmeas : volume Q ≠ ⊤ := hQcomp.measure_lt_top.ne
  let g : (ℝ × ℝ) → (ℝ × ℝ) → ℝ :=
    fun p r => f (fromNull ((toNull p).1 + r.1, (toNull p).2 + r.2))
  have hg : ContDiff ℝ ∞ (Function.uncurry g) := by
    have hmap : ContDiff ℝ ∞ (fun pr : (ℝ × ℝ) × (ℝ × ℝ) =>
        fromNull ((toNull pr.1).1 + pr.2.1, (toNull pr.1).2 + pr.2.2)) :=
      fromNull.contDiff.comp
        (((contDiff_fst.comp (toNull.contDiff.comp contDiff_fst)).add
            (contDiff_fst.comp contDiff_snd)).prodMk
          ((contDiff_snd.comp (toNull.contDiff.comp contDiff_fst)).add
            (contDiff_snd.comp contDiff_snd)))
    exact hf.comp hmap
  have hpar : ContDiff ℝ ∞ (fun p => (1 / 4 : ℝ) * ∫ r in Q, g p r) :=
    contDiff_const.mul (ContDiff.parametric_integral hQcomp Subset.rfl hQmeas hg)
  refine hpar.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [hUopen.mem_nhds hp₀U] with p hp
  exact E_adv_eq_shifted_box hbox hp.1 hp.2

private theorem E_ret_eq_iteratedInterval {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    {M : ℝ} (hsupp : toNull '' tsupport f ⊆ Ioo (-M) M ×ˢ Ioo (-M) M)
    {u v : ℝ} (hu : -M ≤ u) (hv : -M ≤ v) :
    E_ret f (fromNull (u, v)) =
      (1 / 4 : ℝ) * ∫ a in (-M)..u, ∫ b in (-M)..v, f (fromNull (a, b)) := by
  rw [E_ret_eq_nullIntegral, toNull_fromNull]
  congr 1
  have hsub : Ioc (-M) u ×ˢ Ioc (-M) v ⊆ Iic u ×ˢ Iic v :=
    Set.prod_mono Ioc_subset_Iic_self Ioc_subset_Iic_self
  have hzero : ∀ q ∈ (Iic u ×ˢ Iic v) \ (Ioc (-M) u ×ˢ Ioc (-M) v), f (fromNull q) = 0 := by
    intro q hq
    refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
    have hb := hsupp ⟨fromNull q, hmem, toNull_fromNull q⟩
    exact hq.2 ⟨⟨hb.1.1, hq.1.1⟩, ⟨hb.2.1, hq.1.2⟩⟩
  dsimp only
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (measurableSet_Iic.prod measurableSet_Iic) hsub hzero]
  have hint : IntegrableOn (fun q : ℝ × ℝ => f (fromNull q)) (Ioc (-M) u ×ˢ Ioc (-M) v)
      (volume.prod volume) := by
    have hcomp : IsCompact (Icc (-M) u ×ˢ Icc (-M) v) := isCompact_Icc.prod isCompact_Icc
    exact ((hf.comp fromNull.continuous).continuousOn.integrableOn_compact hcomp).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from Measure.volume_eq_prod _ _]
  rw [setIntegral_prod _ hint]
  rw [intervalIntegral.integral_of_le hu]
  refine setIntegral_congr_fun measurableSet_Ioc fun a _ => ?_
  rw [intervalIntegral.integral_of_le hv]

private theorem E_adv_eq_iteratedInterval {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    {M : ℝ} (hsupp : toNull '' tsupport f ⊆ Ioo (-M) M ×ˢ Ioo (-M) M)
    {u v : ℝ} (hu : u ≤ M) (hv : v ≤ M) :
    E_adv f (fromNull (u, v)) =
      (1 / 4 : ℝ) * ∫ a in u..M, ∫ b in v..M, f (fromNull (a, b)) := by
  rw [E_adv_eq_nullIntegral, toNull_fromNull]
  congr 1
  have hsub : Ioc u M ×ˢ Ioc v M ⊆ Ici u ×ˢ Ici v :=
    Set.prod_mono (fun x hx => hx.1.le) (fun x hx => hx.1.le)
  have hae : (fun q : ℝ × ℝ => f (fromNull q)) =ᵐ[volume.restrict (Ici u ×ˢ Ici v)]
      (Ioc u M ×ˢ Ioc v M).indicator (fun q => f (fromNull q)) := by
    have h1 : volume ({q : ℝ × ℝ | q.1 = u} ∪ {q : ℝ × ℝ | q.2 = v}) = 0 := by
      refine measure_union_null ?_ ?_
      · have heq : {q : ℝ × ℝ | q.1 = u} = ({u} : Set ℝ) ×ˢ Set.univ := by ext q; simp
        rw [heq, Measure.volume_eq_prod, Measure.prod_prod]
        simp
      · have heq : {q : ℝ × ℝ | q.2 = v} = Set.univ ×ˢ ({v} : Set ℝ) := by ext q; simp
        rw [heq, Measure.volume_eq_prod, Measure.prod_prod]
        simp
    filter_upwards [ae_restrict_mem (measurableSet_Ici.prod measurableSet_Ici),
      ae_restrict_of_ae (compl_mem_ae_iff.2 h1)] with q hqI hqne
    by_cases hmem : q ∈ Ioc u M ×ˢ Ioc v M
    · rw [Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem hmem]
      refine image_eq_zero_of_notMem_tsupport fun hts => ?_
      have hb := hsupp ⟨fromNull q, hts, toNull_fromNull q⟩
      have hq1 : u < q.1 := lt_of_le_of_ne hqI.1 (fun h => hqne (Or.inl h.symm))
      have hq2 : v < q.2 := lt_of_le_of_ne hqI.2 (fun h => hqne (Or.inr h.symm))
      exact hmem ⟨⟨hq1, hb.1.2.le⟩, ⟨hq2, hb.2.2.le⟩⟩
  have heq_set : ∫ q in Ici u ×ˢ Ici v, f (fromNull q) =
      ∫ q in Ioc u M ×ˢ Ioc v M, f (fromNull q) := by
    rw [integral_congr_ae hae, setIntegral_indicator (measurableSet_Ioc.prod measurableSet_Ioc),
      Set.inter_eq_right.2 hsub]
  rw [heq_set]
  have hint : IntegrableOn (fun q : ℝ × ℝ => f (fromNull q)) (Ioc u M ×ˢ Ioc v M)
      (volume.prod volume) := by
    have hcomp : IsCompact (Icc u M ×ˢ Icc v M) := isCompact_Icc.prod isCompact_Icc
    exact ((hf.comp fromNull.continuous).continuousOn.integrableOn_compact hcomp).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from Measure.volume_eq_prod _ _]
  rw [setIntegral_prod _ hint]
  rw [intervalIntegral.integral_of_le hu]
  refine setIntegral_congr_fun measurableSet_Ioc fun a _ => ?_
  rw [intervalIntegral.integral_of_le hv]

theorem box2_E_ret {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f) :
    box2 (E_ret f) = f := by
  obtain ⟨M₀, hM₀, hbox₀⟩ := exists_null_box_bound_of_compact hsupp
  have hEsm : ContDiff ℝ ∞ (E_ret f) := contDiff_E_ret hf hsupp
  ext p
  rw [box2_apply_eq_four_dSecond_dFirst hEsm p]
  set u := (toNull p).1
  set v := (toNull p).2
  let M : ℝ := max M₀ (max |u| |v|) + 1
  have hM₀M : M₀ ≤ M := le_trans (le_max_left _ _) (le_of_lt (lt_add_one _))
  have hbox : toNull '' tsupport f ⊆ Ioo (-M) M ×ˢ Ioo (-M) M := by
    intro q hq
    have h := hbox₀ hq
    exact ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩,
      ⟨by linarith [h.2.1], by linarith [h.2.2]⟩⟩
  have huM : -M < u ∧ u < M := by
    have h := le_trans (le_max_left |u| |v|) (le_max_right M₀ _)
    have h' : |u| < M := lt_of_le_of_lt h (lt_add_one _)
    exact abs_lt.1 h'
  have hvM : -M < v ∧ v < M := by
    have h := le_trans (le_max_right |u| |v|) (le_max_right M₀ _)
    have h' : |v| < M := lt_of_le_of_lt h (lt_add_one _)
    exact abs_lt.1 h'
  have hFirst : ∀ v' ∈ Ioo (-M) M,
      dFirst (E_ret f ∘ fromNull) (u, v') = (1 / 4 : ℝ) * ∫ b in (-M)..v', f (fromNull (u, b)) := by
    intro v' hv'
    have hF : Continuous (fun a => ∫ b in (-M)..v', f (fromNull (a, b))) := by
      have hcont : Continuous (fun ab : ℝ × ℝ => f (fromNull (ab.1, ab.2))) :=
        hf.continuous.comp fromNull.continuous
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont (-M) v'
    have hderiv_int : HasDerivAt
        (fun a => (1 / 4 : ℝ) * ∫ x in (-M)..a, ∫ b in (-M)..v', f (fromNull (x, b)))
        ((1 / 4 : ℝ) * ∫ b in (-M)..v', f (fromNull (u, b))) u := by
      have h1 := intervalIntegral.integral_hasDerivAt_right
        (hF.intervalIntegrable (-M) u) (hF.stronglyMeasurableAtFilter _ _) hF.continuousAt
      simpa using h1.const_mul (1 / 4 : ℝ)
    have hev : (fun a => (E_ret f ∘ fromNull) (a, v')) =ᶠ[𝓝 u]
        (fun a => (1 / 4 : ℝ) * ∫ x in (-M)..a, ∫ b in (-M)..v', f (fromNull (x, b))) := by
      filter_upwards [isOpen_Ioo.mem_nhds huM] with a ha
      exact E_ret_eq_iteratedInterval hf.continuous hbox ha.1.le hv'.1.le
    have hd1 := hasDerivAt_dFirst ((hEsm.comp fromNull.contDiff).differentiable (by simp) (u, v'))
    exact hd1.unique (hderiv_int.congr_of_eventuallyEq hev)
  have hcont_v : Continuous (fun b => f (fromNull (u, b))) :=
    hf.continuous.comp (fromNull.continuous.comp (continuous_const.prodMk continuous_id))
  have hderiv_v : HasDerivAt
      (fun v' => (1 / 4 : ℝ) * ∫ b in (-M)..v', f (fromNull (u, b)))
      ((1 / 4 : ℝ) * f (fromNull (u, v))) v := by
    have h1 := intervalIntegral.integral_hasDerivAt_right
      (hcont_v.intervalIntegrable (-M) v) (hcont_v.stronglyMeasurableAtFilter _ _)
      hcont_v.continuousAt
    simpa using h1.const_mul (1 / 4 : ℝ)
  have hev_v : (fun v' => dFirst (E_ret f ∘ fromNull) (u, v')) =ᶠ[𝓝 v]
      (fun v' => (1 / 4 : ℝ) * ∫ b in (-M)..v', f (fromNull (u, b))) := by
    filter_upwards [isOpen_Ioo.mem_nhds hvM] with v' hv'
    exact hFirst v' hv'
  have hd2 := hasDerivAt_dSecond
    ((contDiff_dFirst (hEsm.comp fromNull.contDiff)).differentiable (by simp) (u, v))
  have hval := hd2.unique (hderiv_v.congr_of_eventuallyEq hev_v)
  have hp_eq : fromNull (u, v) = p := fromNull_toNull p
  rw [hval, hp_eq]
  ring

theorem box2_E_adv {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f) :
    box2 (E_adv f) = f := by
  obtain ⟨M₀, hM₀, hbox₀⟩ := exists_null_box_bound_of_compact hsupp
  have hEsm : ContDiff ℝ ∞ (E_adv f) := contDiff_E_adv hf hsupp
  ext p
  rw [box2_apply_eq_four_dSecond_dFirst hEsm p]
  set u := (toNull p).1
  set v := (toNull p).2
  let M : ℝ := max M₀ (max |u| |v|) + 1
  have hM₀M : M₀ ≤ M := le_trans (le_max_left _ _) (le_of_lt (lt_add_one _))
  have hbox : toNull '' tsupport f ⊆ Ioo (-M) M ×ˢ Ioo (-M) M := by
    intro q hq
    have h := hbox₀ hq
    exact ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩,
      ⟨by linarith [h.2.1], by linarith [h.2.2]⟩⟩
  have huM : -M < u ∧ u < M := by
    have h := le_trans (le_max_left |u| |v|) (le_max_right M₀ _)
    have h' : |u| < M := lt_of_le_of_lt h (lt_add_one _)
    exact abs_lt.1 h'
  have hvM : -M < v ∧ v < M := by
    have h := le_trans (le_max_right |u| |v|) (le_max_right M₀ _)
    have h' : |v| < M := lt_of_le_of_lt h (lt_add_one _)
    exact abs_lt.1 h'
  have hFirst : ∀ v' ∈ Ioo (-M) M,
      dFirst (E_adv f ∘ fromNull) (u, v') =
        -(1 / 4 : ℝ) * ∫ b in v'..M, f (fromNull (u, b)) := by
    intro v' hv'
    have hF : Continuous (fun a => ∫ b in v'..M, f (fromNull (a, b))) := by
      have hcont : Continuous (fun ab : ℝ × ℝ => f (fromNull (ab.1, ab.2))) :=
        hf.continuous.comp fromNull.continuous
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont v' M
    have hderiv_int : HasDerivAt
        (fun a => (1 / 4 : ℝ) * ∫ x in a..M, ∫ b in v'..M, f (fromNull (x, b)))
        (-(1 / 4 : ℝ) * ∫ b in v'..M, f (fromNull (u, b))) u := by
      have h1 := intervalIntegral.integral_hasDerivAt_left
        (hF.intervalIntegrable u M) (hF.stronglyMeasurableAtFilter _ _) hF.continuousAt
      have h2 := h1.const_mul (1 / 4 : ℝ)
      convert h2 using 1
      ring
    have hev : (fun a => (E_adv f ∘ fromNull) (a, v')) =ᶠ[𝓝 u]
        (fun a => (1 / 4 : ℝ) * ∫ x in a..M, ∫ b in v'..M, f (fromNull (x, b))) := by
      filter_upwards [isOpen_Ioo.mem_nhds huM] with a ha
      exact E_adv_eq_iteratedInterval hf.continuous hbox ha.2.le hv'.2.le
    have hd1 := hasDerivAt_dFirst ((hEsm.comp fromNull.contDiff).differentiable (by simp) (u, v'))
    exact hd1.unique (hderiv_int.congr_of_eventuallyEq hev)
  have hcont_v : Continuous (fun b => f (fromNull (u, b))) :=
    hf.continuous.comp (fromNull.continuous.comp (continuous_const.prodMk continuous_id))
  have hderiv_v : HasDerivAt
      (fun v' => -(1 / 4 : ℝ) * ∫ b in v'..M, f (fromNull (u, b)))
      ((1 / 4 : ℝ) * f (fromNull (u, v))) v := by
    have h1 := intervalIntegral.integral_hasDerivAt_left
      (hcont_v.intervalIntegrable v M) (hcont_v.stronglyMeasurableAtFilter _ _)
      hcont_v.continuousAt
    have h2 := h1.const_mul (-(1 / 4 : ℝ))
    convert h2 using 1
    ring
  have hev_v : (fun v' => dFirst (E_adv f ∘ fromNull) (u, v')) =ᶠ[𝓝 v]
      (fun v' => -(1 / 4 : ℝ) * ∫ b in v'..M, f (fromNull (u, b))) := by
    filter_upwards [isOpen_Ioo.mem_nhds hvM] with v' hv'
    exact hFirst v' hv'
  have hd2 := hasDerivAt_dSecond
    ((contDiff_dFirst (hEsm.comp fromNull.contDiff)).differentiable (by simp) (u, v))
  have hval := hd2.unique (hderiv_v.congr_of_eventuallyEq hev_v)
  have hp_eq : fromNull (u, v) = p := fromNull_toNull p
  rw [hval, hp_eq]
  ring

end GreensOperators

section PairingAndBumps

private theorem ibp_interval {g h : ℝ → ℝ} {M : ℝ} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (hgL : g (-M) = 0) (hgR : g M = 0) :
    ∫ x in (-M)..M, g x * deriv h x = -∫ x in (-M)..M, deriv g x * h x := by
  have hderiv : ∀ x ∈ uIcc (-M) M,
      HasDerivAt (fun t => g t * h t) (deriv g x * h x + g x * deriv h x) x := fun x _ =>
    (hg.differentiable (by simp) x).hasDerivAt.mul (hh.differentiable (by simp) x).hasDerivAt
  have hcont1 : Continuous (fun x => deriv g x * h x) :=
    (hg.continuous_deriv (by simp)).mul hh.continuous
  have hcont2 : Continuous (fun x => g x * deriv h x) :=
    hg.continuous.mul (hh.continuous_deriv (by simp))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((hcont1.add hcont2).intervalIntegrable (-M) M)
  rw [hgR, hgL, zero_mul, zero_mul, sub_self,
    intervalIntegral.integral_add (hcont1.intervalIntegrable (-M) M)
      (hcont2.intervalIntegrable (-M) M)] at hftc
  linarith

theorem integral_mul_box2 {f u : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hsupp : HasCompactSupport f) (hu : ContDiff ℝ ∞ u) :
    ∫ x : ℝ × ℝ, f x * box2 u x = ∫ x : ℝ × ℝ, box2 f x * u x := by
  obtain ⟨M, hM, hbox⟩ := exists_null_box_bound_of_compact hsupp
  let F : ℝ × ℝ → ℝ := f ∘ fromNull
  let U : ℝ × ℝ → ℝ := u ∘ fromNull
  have hF : ContDiff ℝ ∞ F := hf.comp fromNull.contDiff
  have hU : ContDiff ℝ ∞ U := hu.comp fromNull.contDiff
  have hFzero : ∀ q, q ∉ Ioo (-M) M ×ˢ Ioo (-M) M → F q = 0 := by
    intro q hq
    change f (fromNull q) = 0
    refine image_eq_zero_of_notMem_tsupport fun hmem =>
      hq (hbox ⟨fromNull q, hmem, toNull_fromNull q⟩)
  have hFts_sub : tsupport F ⊆ toNull '' tsupport f := by
    have hcomp : tsupport (f ∘ fromNull.toHomeomorph) = fromNull.toHomeomorph ⁻¹' tsupport f :=
      tsupport_comp_eq_preimage f fromNull.toHomeomorph
    change tsupport (f ∘ fromNull.toHomeomorph) ⊆ _
    rw [hcomp]
    intro r hr
    exact ⟨fromNull r, hr, toNull_fromNull r⟩
  have hd2Fzero : ∀ q, q ∉ Ioo (-M) M ×ˢ Ioo (-M) M → dSecond F q = 0 := by
    intro q hq
    have hnot : q ∉ tsupport F := fun hmem => hq (hbox (hFts_sub hmem))
    have h0 := fderiv_eval_local isClosed_closure.isOpen_compl
      (fun r hr => image_eq_zero_of_notMem_tsupport hr) (0, 1) q hnot
    simpa [dSecond] using h0
  have hLHS : ∫ x : ℝ × ℝ, f x * box2 u x =
      2 * ∫ a in (-M)..M, ∫ b in (-M)..M, F (a, b) * dSecond (dFirst U) (a, b) := by
    rw [integral_univ_eq_null]
    have hrew : (fun q : ℝ × ℝ => f (fromNull q) * box2 u (fromNull q)) =
        fun q => 4 * (F q * dSecond (dFirst U) q) := by
      ext q
      rw [box2_eq_four_dSecond_dFirst hu q]
      change F q * (4 * dSecond (dFirst U) q) = _
      ring
    rw [hrew, integral_const_mul, ← mul_assoc]
    have hnum : (1 / 2 : ℝ) * 4 = 2 := by norm_num
    rw [hnum]
    congr 1
    have hcompl : ∀ q ∈ (Ioc (-M) M ×ˢ Ioc (-M) M)ᶜ, F q * dSecond (dFirst U) q = 0 := by
      intro q hq
      have hq' : q ∉ Ioo (-M) M ×ˢ Ioo (-M) M := fun h => hq ⟨Ioo_subset_Ioc_self h.1,
        Ioo_subset_Ioc_self h.2⟩
      rw [hFzero q hq', zero_mul]
    rw [← setIntegral_univ,
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        (s := Ioc (-M) M ×ˢ Ioc (-M) M) MeasurableSet.univ (subset_univ _)
        (fun q hq => hcompl q hq.2)]
    have hcont : Continuous (fun q : ℝ × ℝ => F q * dSecond (dFirst U) q) :=
      hF.continuous.mul (contDiff_dSecond (contDiff_dFirst hU)).continuous
    have hint : IntegrableOn (fun q : ℝ × ℝ => F q * dSecond (dFirst U) q)
        (Ioc (-M) M ×ˢ Ioc (-M) M) (volume.prod volume) :=
      (hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from Measure.volume_eq_prod _ _,
      setIntegral_prod _ hint, intervalIntegral.integral_of_le (by linarith)]
    refine setIntegral_congr_fun measurableSet_Ioc fun a _ => ?_
    rw [intervalIntegral.integral_of_le (by linarith)]
  have hRHS : ∫ x : ℝ × ℝ, box2 f x * u x =
      2 * ∫ b in (-M)..M, ∫ a in (-M)..M, dFirst (dSecond F) (a, b) * U (a, b) := by
    rw [integral_univ_eq_null]
    have hrew : (fun q : ℝ × ℝ => box2 f (fromNull q) * u (fromNull q)) =
        fun q => 4 * (dFirst (dSecond F) q * U q) := by
      ext q
      rw [box2_eq_four_dSecond_dFirst hf q, dFirst_dSecond_eq_dSecond_dFirst hF q]
      change 4 * dSecond (dFirst F) q * U q = _
      ring
    rw [hrew, integral_const_mul, ← mul_assoc]
    have hnum : (1 / 2 : ℝ) * 4 = 2 := by norm_num
    rw [hnum]
    congr 1
    have hcompl : ∀ q ∈ (Ioc (-M) M ×ˢ Ioc (-M) M)ᶜ, dFirst (dSecond F) q * U q = 0 := by
      intro q hq
      have hq' : q ∉ Ioo (-M) M ×ˢ Ioo (-M) M := fun h => hq ⟨Ioo_subset_Ioc_self h.1,
        Ioo_subset_Ioc_self h.2⟩
      have hnot : q ∉ tsupport (dSecond F) := by
        intro hmem
        have hsub : tsupport (dSecond F) ⊆ tsupport F := by
          refine closure_minimal (fun r hr => ?_) isClosed_closure
          by_contra hnr
          have h0 := fderiv_eval_local isClosed_closure.isOpen_compl
            (fun y hy => image_eq_zero_of_notMem_tsupport hy) (0, 1) r hnr
          exact hr (by simpa [dSecond] using h0)
        exact hq' (hbox (hFts_sub (hsub hmem)))
      have h0 := fderiv_eval_local isClosed_closure.isOpen_compl
        (fun r hr => image_eq_zero_of_notMem_tsupport hr) (1, 0) q hnot
      rw [show dFirst (dSecond F) q = 0 by simpa [dFirst] using h0, zero_mul]
    rw [← setIntegral_univ,
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        (s := Ioc (-M) M ×ˢ Ioc (-M) M) MeasurableSet.univ (subset_univ _)
        (fun q hq => hcompl q hq.2)]
    have hcont : Continuous (fun q : ℝ × ℝ => dFirst (dSecond F) q * U q) :=
      (contDiff_dFirst (contDiff_dSecond hF)).continuous.mul hU.continuous
    have hint : IntegrableOn (fun q : ℝ × ℝ => dFirst (dSecond F) q * U q)
        (Ioc (-M) M ×ˢ Ioc (-M) M) (volume.prod volume) :=
      (hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from Measure.volume_eq_prod _ _,
      setIntegral_prod _ hint]
    have hswap := MeasureTheory.integral_integral_swap (μ := volume.restrict (Ioc (-M) M))
      (ν := volume.restrict (Ioc (-M) M)) (f := fun a b => dFirst (dSecond F) (a, b) * U (a, b))
      (by rwa [Measure.prod_restrict])
    rw [hswap, intervalIntegral.integral_of_le (by linarith)]
    refine setIntegral_congr_fun measurableSet_Ioc fun b _ => ?_
    rw [intervalIntegral.integral_of_le (by linarith)]
  rw [hLHS, hRHS]
  congr 1
  have hstep1 : ∀ a, ∫ b in (-M)..M, F (a, b) * dSecond (dFirst U) (a, b) =
      -∫ b in (-M)..M, dSecond F (a, b) * dFirst U (a, b) := by
    intro a
    have hg : ContDiff ℝ ∞ (fun b => F (a, b)) :=
      hF.comp (contDiff_const.prodMk contDiff_id)
    have hh : ContDiff ℝ ∞ (fun b => dFirst U (a, b)) :=
      (contDiff_dFirst hU).comp (contDiff_const.prodMk contDiff_id)
    have h1 : ∀ b, dSecond (dFirst U) (a, b) = deriv (fun b' => dFirst U (a, b')) b :=
      fun b => dSecond_eq_deriv ((contDiff_dFirst hU).differentiable (by simp) (a, b))
    have h2 : ∀ b, dSecond F (a, b) = deriv (fun b' => F (a, b')) b :=
      fun b => dSecond_eq_deriv (hF.differentiable (by simp) (a, b))
    simp_rw [h1, h2]
    exact ibp_interval hg hh (hFzero (a, -M) (fun h => lt_irrefl _ h.2.1))
      (hFzero (a, M) (fun h => lt_irrefl _ h.2.2))
  simp_rw [hstep1, intervalIntegral.integral_neg]
  have hcont_mid : Continuous (fun q : ℝ × ℝ => dSecond F q * dFirst U q) :=
    (contDiff_dSecond hF).continuous.mul (contDiff_dFirst hU).continuous
  have hint_mid : IntegrableOn (fun q : ℝ × ℝ => dSecond F q * dFirst U q)
      (Ioc (-M) M ×ˢ Ioc (-M) M) (volume.prod volume) :=
    (hcont_mid.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hswap_mid : ∫ a in (-M)..M, ∫ b in (-M)..M, dSecond F (a, b) * dFirst U (a, b) =
      ∫ b in (-M)..M, ∫ a in (-M)..M, dSecond F (a, b) * dFirst U (a, b) := by
    rw [intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by linarith)]
    simp_rw [intervalIntegral.integral_of_le (show -M ≤ M by linarith)]
    exact MeasureTheory.integral_integral_swap (μ := volume.restrict (Ioc (-M) M))
      (ν := volume.restrict (Ioc (-M) M)) (f := fun a b => dSecond F (a, b) * dFirst U (a, b))
      (by rwa [Measure.prod_restrict])
  rw [hswap_mid]
  have hstep2 : ∀ b, ∫ a in (-M)..M, dSecond F (a, b) * dFirst U (a, b) =
      -∫ a in (-M)..M, dFirst (dSecond F) (a, b) * U (a, b) := by
    intro b
    have hg : ContDiff ℝ ∞ (fun a => dSecond F (a, b)) :=
      (contDiff_dSecond hF).comp (contDiff_id.prodMk contDiff_const)
    have hh : ContDiff ℝ ∞ (fun a => U (a, b)) :=
      hU.comp (contDiff_id.prodMk contDiff_const)
    have h1 : ∀ a, dFirst U (a, b) = deriv (fun a' => U (a', b)) a :=
      fun a => dFirst_eq_deriv (hU.differentiable (by simp) (a, b))
    have h2 : ∀ a, dFirst (dSecond F) (a, b) = deriv (fun a' => dSecond F (a', b)) a :=
      fun a => dFirst_eq_deriv ((contDiff_dSecond hF).differentiable (by simp) (a, b))
    simp_rw [h1, h2]
    exact ibp_interval hg hh (hd2Fzero (-M, b) (fun h => lt_irrefl _ h.1.1))
      (hd2Fzero (M, b) (fun h => lt_irrefl _ h.1.2))
  simp_rw [hstep2, intervalIntegral.integral_neg, neg_neg]

theorem integral_pos_of_nonneg_continuous_compactSupport {g : ℝ × ℝ → ℝ}
    (hcont : Continuous g) (hsupp : HasCompactSupport g) (hnn : ∀ x, 0 ≤ g x)
    {x₀ : ℝ × ℝ} (hpos : 0 < g x₀) : 0 < ∫ x : ℝ × ℝ, g x := by
  have hint : Integrable g volume := hcont.integrable_of_hasCompactSupport hsupp
  rw [integral_pos_iff_support_of_nonneg hnn hint]
  have hopen : IsOpen (Function.support g) := hcont.isOpen_support
  exact hopen.measure_pos volume ⟨x₀, hpos.ne'⟩

theorem eq_zero_of_forall_integral_mul_eq_zero {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {u : ℝ × ℝ → ℝ} (hu : ContinuousOn u U)
    (hzero : ∀ f : ℝ × ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
      ∫ x : ℝ × ℝ, f x * u x = 0) : ∀ x ∈ U, u x = 0 := by
  intro x hx
  by_contra hne
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · let W : Set (ℝ × ℝ) := U ∩ {y | u y < 0}
    have hWmem : W ∈ 𝓝 x := by
      have h1 : {y | u y < 0} ∈ 𝓝[U] x :=
        hu x hx (isOpen_Iio.mem_nhds hneg)
      rw [nhdsWithin_eq_nhds.2 (hU.mem_nhds hx)] at h1
      exact Filter.inter_mem (hU.mem_nhds hx) h1
    obtain ⟨f, hts, hcomp, hsm', hrange, hfx⟩ :=
      exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) hWmem
    have hsm : ContDiff ℝ ∞ f := hsm'
    have htsU : tsupport f ⊆ U := hts.trans inter_subset_left
    have hprod_cont : Continuous (fun y => -(f y * u y)) := by
      rw [continuous_iff_continuousAt]
      intro y
      by_cases hy : y ∈ U
      · exact (hsm.continuous.continuousAt.mul
          ((hu y hy).continuousAt (hU.mem_nhds hy))).neg
      · have hyNot : y ∉ tsupport f := fun h => hy (htsU h)
        have hev : (fun z => -(f z * u z)) =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
          filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hyNot] with z hz
          rw [image_eq_zero_of_notMem_tsupport hz, zero_mul, neg_zero]
        exact continuousAt_const.congr hev.symm
    have hprod_supp : HasCompactSupport (fun y => -(f y * u y)) := by
      refine IsCompact.of_isClosed_subset hcomp isClosed_closure ?_
      refine closure_minimal (fun y hy => ?_) isClosed_closure
      by_contra hnot
      exact hy (by dsimp only; rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul, neg_zero])
    have hnn : ∀ y, 0 ≤ -(f y * u y) := by
      intro y
      by_cases hy : y ∈ tsupport f
      · have hfy : 0 ≤ f y := (hrange ⟨y, rfl⟩).1
        have huy : u y < 0 := (hts hy).2
        nlinarith
      · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul, neg_zero]
    have hgt : 0 < ∫ y : ℝ × ℝ, -(f y * u y) :=
      integral_pos_of_nonneg_continuous_compactSupport hprod_cont hprod_supp hnn
        (x₀ := x) (by rw [hfx, one_mul]; linarith)
    rw [integral_neg, hzero f hsm hcomp htsU, neg_zero] at hgt
    exact lt_irrefl 0 hgt
  · let W : Set (ℝ × ℝ) := U ∩ {y | 0 < u y}
    have hWmem : W ∈ 𝓝 x := by
      have h1 : {y | 0 < u y} ∈ 𝓝[U] x :=
        hu x hx (isOpen_Ioi (a := (0 : ℝ)) |>.mem_nhds hpos)
      rw [nhdsWithin_eq_nhds.2 (hU.mem_nhds hx)] at h1
      exact Filter.inter_mem (hU.mem_nhds hx) h1
    obtain ⟨f, hts, hcomp, hsm', hrange, hfx⟩ :=
      exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) hWmem
    have hsm : ContDiff ℝ ∞ f := hsm'
    have htsU : tsupport f ⊆ U := hts.trans inter_subset_left
    have hprod_cont : Continuous (fun y => f y * u y) := by
      rw [continuous_iff_continuousAt]
      intro y
      by_cases hy : y ∈ U
      · exact hsm.continuous.continuousAt.mul ((hu y hy).continuousAt (hU.mem_nhds hy))
      · have hyNot : y ∉ tsupport f := fun h => hy (htsU h)
        have hev : (fun z => f z * u z) =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
          filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hyNot] with z hz
          rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
        exact continuousAt_const.congr hev.symm
    have hprod_supp : HasCompactSupport (fun y => f y * u y) := by
      refine IsCompact.of_isClosed_subset hcomp isClosed_closure ?_
      refine closure_minimal (fun y hy => ?_) isClosed_closure
      by_contra hnot
      exact hy (by dsimp only; rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul])
    have hnn : ∀ y, 0 ≤ f y * u y := by
      intro y
      by_cases hy : y ∈ tsupport f
      · have hfy : 0 ≤ f y := (hrange ⟨y, rfl⟩).1
        have huy : 0 < u y := (hts hy).2
        nlinarith
      · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
    have hgt : 0 < ∫ y : ℝ × ℝ, f y * u y :=
      integral_pos_of_nonneg_continuous_compactSupport hprod_cont hprod_supp hnn
        (x₀ := x) (by rw [hfx, one_mul]; exact hpos)
    rw [hzero f hsm hcomp htsU] at hgt
    exact lt_irrefl 0 hgt

theorem exists_smooth_cutoff_on_compact_subset_open {K U : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ (ρ : ℝ × ℝ → ℝ) (W : Set (ℝ × ℝ)),
      ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ tsupport ρ ⊆ U ∧
        IsOpen W ∧ K ⊆ W ∧ ∀ x ∈ W, ρ x = 1 := by
  have hcov : ∀ x ∈ K, ∃ (g : ℝ × ℝ → ℝ) (V : Set (ℝ × ℝ)),
      ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ U ∧
        (∀ y, g y ∈ Icc (0 : ℝ) 1) ∧ IsOpen V ∧ x ∈ V ∧ ∀ y ∈ V, 0 < g y := by
    intro x hx
    obtain ⟨g, hts, hcomp, hsm, hrange, hgx⟩ :=
      exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (hU.mem_nhds (hKU hx))
    refine ⟨g, {y | 0 < g y}, hsm, hcomp, hts, fun y => hrange ⟨y, rfl⟩,
      isOpen_lt continuous_const hsm.continuous, by rw [Set.mem_ofPred_eq, hgx]; exact one_pos,
      fun _ hy => hy⟩
  choose g V hg_sm hg_comp hg_ts hg_ran hV_open hxV hgV using hcov
  have hKsub : K ⊆ ⋃ x : K, V x.val x.property := fun x hx =>
    Set.mem_iUnion.2 ⟨⟨x, hx⟩, hxV x hx⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K => V x.val x.property)
    (fun x => hV_open x.val x.property) hKsub
  let S : ℝ × ℝ → ℝ := fun y => ∑ x ∈ s, g x.val x.property y
  have hS_sm : ContDiff ℝ ∞ S :=
    ContDiff.sum fun x _ => hg_sm x.val x.property
  have hS_comp : HasCompactSupport S := by
    have hsub : tsupport S ⊆ ⋃ x ∈ s, tsupport (g x.val x.property) := by
      have hcl : IsClosed (⋃ x ∈ s, tsupport (g x.val x.property)) :=
        s.finite_toSet.isClosed_biUnion fun x _ => isClosed_closure
      refine closure_minimal (fun y hy => ?_) hcl
      by_contra hnot
      simp only [Set.mem_iUnion, not_exists] at hnot
      have h0 : S y = 0 := Finset.sum_eq_zero fun x hx =>
        image_eq_zero_of_notMem_tsupport (hnot x hx)
      exact hy h0
    have hc : IsCompact (⋃ x ∈ s, tsupport (g x.val x.property)) :=
      s.isCompact_biUnion fun x _ => hg_comp x.val x.property
    exact hc.of_isClosed_subset isClosed_closure hsub
  have hS_ts : tsupport S ⊆ U := by
    have hsub : tsupport S ⊆ ⋃ x ∈ s, tsupport (g x.val x.property) := by
      have hcl : IsClosed (⋃ x ∈ s, tsupport (g x.val x.property)) :=
        s.finite_toSet.isClosed_biUnion fun x _ => isClosed_closure
      refine closure_minimal (fun y hy => ?_) hcl
      by_contra hnot
      simp only [Set.mem_iUnion, not_exists] at hnot
      have h0 : S y = 0 := Finset.sum_eq_zero fun x hx =>
        image_eq_zero_of_notMem_tsupport (hnot x hx)
      exact hy h0
    exact hsub.trans (Set.iUnion₂_subset fun x _ => hg_ts x.val x.property)
  have hS_pos : ∀ y ∈ K, 0 < S y := by
    intro y hy
    obtain ⟨x, hxs, hyV⟩ := Set.mem_iUnion₂.1 (hs hy)
    exact Finset.sum_pos' (fun z _ => (hg_ran z.val z.property y).1)
      ⟨x, hxs, hgV x.val x.property y hyV⟩
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, ∅, contDiff_const, HasCompactSupport.zero, by simp, isOpen_empty, Subset.rfl,
      fun _ h => h.elim⟩
  · obtain ⟨y₀, hy₀K, hy₀min⟩ := hK.exists_isMinOn hKne hS_sm.continuous.continuousOn
    set c : ℝ := S y₀
    have hc : 0 < c := hS_pos y₀ hy₀K
    let W : Set (ℝ × ℝ) := {y | 3 * c / 4 < S y}
    have hW'open : IsOpen W := isOpen_lt continuous_const hS_sm.continuous
    have hKW : K ⊆ W := fun y hy => by
      have hmin : c ≤ S y := hy₀min hy
      change 3 * c / 4 < S y
      linarith
    let A : Set (ℝ × ℝ) := {y | c / 2 < S y}
    let B : Set (ℝ × ℝ) := {y | S y < 3 * c / 4}
    have hA_open : IsOpen A := isOpen_lt continuous_const hS_sm.continuous
    have hB_open : IsOpen B := isOpen_lt hS_sm.continuous continuous_const
    obtain ⟨uA, huA_supp, huA_sm, huA_ran⟩ := hA_open.exists_contDiff_support_eq (n := (⊤ : ℕ∞))
    obtain ⟨uB, huB_supp, huB_sm, huB_ran⟩ := hB_open.exists_contDiff_support_eq (n := (⊤ : ℕ∞))
    have huAB_pos : ∀ y, 0 < uA y + uB y := by
      intro y
      have h1nn : 0 ≤ uA y := (huA_ran ⟨y, rfl⟩).1
      have h2nn : 0 ≤ uB y := (huB_ran ⟨y, rfl⟩).1
      by_cases hy : c / 2 < S y
      · have hne : uA y ≠ 0 := by rwa [← Function.mem_support, huA_supp]
        linarith [lt_of_le_of_ne h1nn hne.symm]
      · have hyB : S y < 3 * c / 4 := by linarith
        have hne : uB y ≠ 0 := by rwa [← Function.mem_support, huB_supp]
        linarith [lt_of_le_of_ne h2nn hne.symm]
    let τ : ℝ × ℝ → ℝ := fun y => uA y / (uA y + uB y)
    have hτ_sm : ContDiff ℝ ∞ τ := huA_sm.div (huA_sm.add huB_sm) fun y => (huAB_pos y).ne'
    have hτ_ts : tsupport τ ⊆ tsupport S := by
      refine closure_minimal (fun y hy => ?_) isClosed_closure
      have huA_ne : uA y ≠ 0 := by
        intro h0
        exact hy (by simp [τ, h0])
      have hyA : y ∈ A := by rwa [← huA_supp]
      exact subset_tsupport S (ne_of_gt (lt_trans (half_pos hc) hyA))
    have hτ_comp : HasCompactSupport τ :=
      hS_comp.of_isClosed_subset isClosed_closure hτ_ts
    have hτ_one : ∀ y ∈ W, τ y = 1 := by
      intro y hy
      have hyW : 3 * c / 4 < S y := hy
      have huB0 : uB y = 0 := by
        by_contra hne
        have hyB : y ∈ B := by rwa [← huB_supp]
        have hyB' : S y < 3 * c / 4 := hyB
        linarith
      have huA_pos : 0 < uA y := by
        have hyA : y ∈ A := by
          change c / 2 < S y
          linarith
        have hne : uA y ≠ 0 := by rwa [← Function.mem_support, huA_supp]
        exact lt_of_le_of_ne (huA_ran ⟨y, rfl⟩).1 hne.symm
      simp [τ, huB0, div_self huA_pos.ne']
    exact ⟨τ, W, hτ_sm, hτ_comp, hτ_ts.trans hS_ts, hW'open, hKW, hτ_one⟩

theorem exists_nonzero_causal_pairing {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ f g : ℝ × ℝ → ℝ,
      ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ U ∧
      ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ U ∧
      0 < ∫ x : ℝ × ℝ, g x * E_causal f x := by
  obtain ⟨p₀, hp₀⟩ := hne
  let q₀ : ℝ × ℝ := toNull p₀
  have hU' : IsOpen (toNull '' U) := toNull.toHomeomorph.isOpenMap U hU
  have hq₀ : q₀ ∈ toNull '' U := ⟨p₀, hp₀, rfl⟩
  rw [Metric.isOpen_iff] at hU'
  obtain ⟨ε, hε, hball⟩ := hU' q₀ hq₀
  let δ : ℝ := ε / 4
  have hδ : 0 < δ := by positivity
  let c₁ : ℝ × ℝ := (q₀.1 - 2 * δ, q₀.2 - 2 * δ)
  let c₂ : ℝ × ℝ := (q₀.1 + 2 * δ, q₀.2 + 2 * δ)
  let B₁ : Set (ℝ × ℝ) := Ioo (q₀.1 - 3 * δ) (q₀.1 - δ) ×ˢ Ioo (q₀.2 - 3 * δ) (q₀.2 - δ)
  let B₂ : Set (ℝ × ℝ) := Ioo (q₀.1 + δ) (q₀.1 + 3 * δ) ×ˢ Ioo (q₀.2 + δ) (q₀.2 + 3 * δ)
  have hB₁_open : IsOpen B₁ := isOpen_Ioo.prod isOpen_Ioo
  have hB₂_open : IsOpen B₂ := isOpen_Ioo.prod isOpen_Ioo
  have hc₁ : c₁ ∈ B₁ := ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hc₂ : c₂ ∈ B₂ := ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hB₁_sub : B₁ ⊆ toNull '' U := by
    intro q hq
    refine hball ?_
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    have hδeq : δ = ε / 4 := rfl
    constructor <;> rw [abs_lt] <;> constructor <;> linarith [hq.1.1, hq.1.2, hq.2.1, hq.2.2, hδeq]
  have hB₂_sub : B₂ ⊆ toNull '' U := by
    intro q hq
    refine hball ?_
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    have hδeq : δ = ε / 4 := rfl
    constructor <;> rw [abs_lt] <;> constructor <;> linarith [hq.1.1, hq.1.2, hq.2.1, hq.2.2, hδeq]
  obtain ⟨f₀, hf₀_ts, hf₀_comp, hf₀_sm', hf₀_ran, hf₀_c⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (hB₁_open.mem_nhds hc₁)
  obtain ⟨g₀, hg₀_ts, hg₀_comp, hg₀_sm', hg₀_ran, hg₀_c⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (hB₂_open.mem_nhds hc₂)
  have hf₀_sm : ContDiff ℝ ∞ f₀ := hf₀_sm'
  have hg₀_sm : ContDiff ℝ ∞ g₀ := hg₀_sm'
  let f : ℝ × ℝ → ℝ := f₀ ∘ toNull
  let g : ℝ × ℝ → ℝ := g₀ ∘ toNull
  have hf_sm : ContDiff ℝ ∞ f := hf₀_sm.comp toNull.contDiff
  have hg_sm : ContDiff ℝ ∞ g := hg₀_sm.comp toNull.contDiff
  have hf_ts_eq : tsupport f = toNull ⁻¹' tsupport f₀ :=
    tsupport_comp_eq_preimage f₀ toNull.toHomeomorph
  have hg_ts_eq : tsupport g = toNull ⁻¹' tsupport g₀ :=
    tsupport_comp_eq_preimage g₀ toNull.toHomeomorph
  have hf_comp : HasCompactSupport f := by
    rw [HasCompactSupport, hf_ts_eq]
    have heq : toNull ⁻¹' tsupport f₀ = fromNull '' tsupport f₀ := by
      ext p
      constructor
      · intro hp
        exact ⟨toNull p, hp, fromNull_toNull p⟩
      · rintro ⟨q, hq, rfl⟩
        change toNull (fromNull q) ∈ tsupport f₀
        rwa [toNull_fromNull]
    rw [heq]
    exact hf₀_comp.image fromNull.continuous
  have hg_comp : HasCompactSupport g := by
    rw [HasCompactSupport, hg_ts_eq]
    have heq : toNull ⁻¹' tsupport g₀ = fromNull '' tsupport g₀ := by
      ext p
      constructor
      · intro hp
        exact ⟨toNull p, hp, fromNull_toNull p⟩
      · rintro ⟨q, hq, rfl⟩
        change toNull (fromNull q) ∈ tsupport g₀
        rwa [toNull_fromNull]
    rw [heq]
    exact hg₀_comp.image fromNull.continuous
  have hf_tsU : tsupport f ⊆ U := by
    intro p hp
    rw [hf_ts_eq] at hp
    obtain ⟨p', hp'U, hpeq⟩ := hB₁_sub (hf₀_ts hp)
    rwa [toNull.injective hpeq] at hp'U
  have hg_tsU : tsupport g ⊆ U := by
    intro p hp
    rw [hg_ts_eq] at hp
    obtain ⟨p', hp'U, hpeq⟩ := hB₂_sub (hg₀_ts hp)
    rwa [toNull.injective hpeq] at hp'U
  have hf_int_pos : 0 < ∫ x : ℝ × ℝ, f x :=
    integral_pos_of_nonneg_continuous_compactSupport hf_sm.continuous hf_comp
      (fun x => (hf₀_ran ⟨toNull x, rfl⟩).1) (x₀ := fromNull c₁)
      (by change 0 < f₀ (toNull (fromNull c₁)); rw [toNull_fromNull, hf₀_c]; exact one_pos)
  have hg_int_pos : 0 < ∫ x : ℝ × ℝ, g x :=
    integral_pos_of_nonneg_continuous_compactSupport hg_sm.continuous hg_comp
      (fun x => (hg₀_ran ⟨toNull x, rfl⟩).1) (x₀ := fromNull c₂)
      (by change 0 < g₀ (toNull (fromNull c₂)); rw [toNull_fromNull, hg₀_c]; exact one_pos)
  have hconst : ∀ y, g y * E_causal f y = ((1 / 2 : ℝ) * ∫ x : ℝ × ℝ, f x) * g y := by
    intro y
    by_cases hy : y ∈ tsupport g
    · rw [hg_ts_eq] at hy
      have hyB₂ : toNull y ∈ B₂ := hg₀_ts hy
      have hret : E_ret f y = (1 / 2 : ℝ) * ∫ x : ℝ × ℝ, f x := by
        rw [E_ret]
        congr 1
        symm
        rw [← setIntegral_univ]
        refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
          (s := {q : ℝ × ℝ | PlanePrecedes q y}) (t := Set.univ) (f := f)
          MeasurableSet.univ (subset_univ _) ?_
        intro x hx
        refine image_eq_zero_of_notMem_tsupport fun hxts => hx.2 ?_
        rw [hf_ts_eq] at hxts
        have hxB₁ : toNull x ∈ B₁ := hf₀_ts hxts
        change PlanePrecedes x y
        rw [planePrecedes_iff_null]
        exact ⟨by linarith [hxB₁.1.2, hyB₂.1.1], by linarith [hxB₁.2.2, hyB₂.2.1]⟩
      have hadv : E_adv f y = 0 := by
        rw [E_adv, setIntegral_eq_zero_of_forall_eq_zero, mul_zero]
        intro x hxy
        refine image_eq_zero_of_notMem_tsupport fun hxts => ?_
        rw [hf_ts_eq] at hxts
        have hxB₁ : toNull x ∈ B₁ := hf₀_ts hxts
        have hle := (planePrecedes_iff_null y x).1 hxy
        linarith [hxB₁.1.2, hyB₂.1.1, hle.1]
      rw [E_causal, hret, hadv, sub_zero, mul_comm]
    · have hgy : g y = 0 := image_eq_zero_of_notMem_tsupport hy
      rw [hgy, zero_mul, mul_zero]
  refine ⟨f, g, hf_sm, hf_comp, hf_tsU, hg_sm, hg_comp, hg_tsU, ?_⟩
  simp_rw [hconst, integral_const_mul]
  positivity

end PairingAndBumps

end PhysProof.LCQFT.FreeScalar.Minkowski2

assert_no_sorry PhysProof.LCQFT.FreeScalar.Minkowski2.box2_eq_four_dSecond_dFirst
assert_no_sorry PhysProof.LCQFT.FreeScalar.Minkowski2.contDiff_E_ret
assert_no_sorry PhysProof.LCQFT.FreeScalar.Minkowski2.contDiff_E_adv
assert_no_sorry PhysProof.LCQFT.FreeScalar.Minkowski2.box2_E_ret
assert_no_sorry PhysProof.LCQFT.FreeScalar.Minkowski2.box2_E_adv
assert_no_sorry PhysProof.LCQFT.FreeScalar.Minkowski2.integral_mul_box2
assert_no_sorry PhysProof.LCQFT.FreeScalar.Minkowski2.eq_zero_of_forall_integral_mul_eq_zero
assert_no_sorry PhysProof.LCQFT.FreeScalar.Minkowski2.exists_nonzero_causal_pairing
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.det_toNull
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.integral_univ_eq_null
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.box2_eq_four_dSecond_dFirst
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.tsupport_E_ret_subset
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.tsupport_E_adv_subset
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.contDiff_E_ret
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.contDiff_E_adv
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.box2_E_ret
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.box2_E_adv
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.integral_mul_box2
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.eq_zero_of_forall_integral_mul_eq_zero
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.exists_smooth_cutoff_on_compact_subset_open
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.exists_nonzero_causal_pairing
