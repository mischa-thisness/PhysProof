import PhysProof.Linter
import PhysProof.Physics.Gravity.CurvedNullToTensor
import PhysProof.Util.AssertPureKernel
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Util.AssertNoSorry

/-! Curved Field Conservation — On-shell scalar fields satisfy ∇^a T_ab = 0 on curved spacetimes. -/

noncomputable section

open Set Filter Topology Matrix
open PhysProof.CoordinateCurvature
open PhysProof.CurvedNullToTensor
open scoped ContDiff

namespace PhysProof.CurvedFieldConservation

section GeneralCurvedScalar

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def scalarKinetic (g : (ι → ℝ) → Matrix ι ι ℝ) (φ : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  1 / 2 * ∑ c, ∑ d, (g x)⁻¹ c d * (pd c φ x * pd d φ x)

def scalarStressEnergy (g : (ι → ℝ) → Matrix ι ι ℝ) (φ : (ι → ℝ) → ℝ) (V : ℝ → ℝ)
    (x : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun a b => pd a φ x * pd b φ x - g x a b * (scalarKinetic g φ x + V (φ x))

def covariantDalembertian (g : (ι → ℝ) → Matrix ι ι ℝ) (φ : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ a, ∑ b, (g x)⁻¹ a b * (pd a (pd b φ) x - ∑ c, christoffel g c a b x * pd c φ x)

def gradOuter (φ : (ι → ℝ) → ℝ) (x : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun a b => pd a φ x * pd b φ x

omit [Fintype ι] in
theorem pd_comp_real {V : ℝ → ℝ} {φ : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hV : ContDiff ℝ ∞ V) (hφ : DifferentiableAt ℝ φ x) (e : ι) :
    pd e (fun y => V (φ y)) x = deriv V (φ x) * pd e φ x := by
  have hVd : HasDerivAt V (deriv V (φ x)) (φ x) :=
    (hV.differentiable (by simp) (φ x)).hasDerivAt
  have hcomp : HasFDerivAt (fun y => V (φ y))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv V (φ x))).comp (fderiv ℝ φ x)) x :=
    hVd.hasFDerivAt.comp x hφ.hasFDerivAt
  rw [pd, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, pd]
  change (fderiv ℝ φ x) (Pi.single e 1) * deriv V (φ x) =
    deriv V (φ x) * (fderiv ℝ φ x) (Pi.single e 1)
  ring

theorem mpd_inv_apply {U : Set (ι → ℝ)} {g : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : IsMetricOn g U) {x : ι → ℝ} (hx : x ∈ U) (c a b : ι) :
    pd c (fun y => (g y)⁻¹ a b) x =
      -(∑ k, christoffel g a c k x * (g x)⁻¹ k b) -
        ∑ k, (g x)⁻¹ a k * christoffel g b c k x := by
  have h := congrFun (congrFun (hg.mpd_inv hx c) a) b
  simpa only [mpd, Matrix.of_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply,
    Matrix.transpose_apply, conn] using h

theorem inv_symm_apply {U : Set (ι → ℝ)} {g : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : IsMetricOn g U) {x : ι → ℝ} (hx : x ∈ U) (a b : ι) :
    (g x)⁻¹ a b = (g x)⁻¹ b a :=
  congrFun (congrFun (hg.inv_transpose hx) b) a

theorem scalarKinetic_smooth {U : Set (ι → ℝ)} {g : (ι → ℝ) → Matrix ι ι ℝ}
    {φ : (ι → ℝ) → ℝ} (hg : IsMetricOn g U) (hφ : ContDiffOn ℝ ∞ φ U) :
    ContDiffOn ℝ ∞ (scalarKinetic g φ) U :=
  contDiffOn_const.mul (ContDiffOn.sum fun c _ => ContDiffOn.sum fun d _ =>
    (hg.smooth_inv c d).mul ((smooth_pd hg.isOpen hφ c).mul (smooth_pd hg.isOpen hφ d)))

theorem gradOuter_smooth {U : Set (ι → ℝ)} {φ : (ι → ℝ) → ℝ}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ ∞ φ U) :
    Smooth U (gradOuter φ) :=
  fun a b => (smooth_pd hU hφ a).mul (smooth_pd hU hφ b)

theorem scalarStressEnergy_symm {U : Set (ι → ℝ)} {g : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : IsMetricOn g U) (φ : (ι → ℝ) → ℝ) (V : ℝ → ℝ) {x : ι → ℝ} (hx : x ∈ U) :
    (scalarStressEnergy g φ V x)ᵀ = scalarStressEnergy g φ V x := by
  ext a b
  simp only [Matrix.transpose_apply, scalarStressEnergy, Matrix.of_apply]
  rw [hg.symm_apply hx b a]
  ring

theorem scalarStressEnergy_smooth {U : Set (ι → ℝ)} {g : (ι → ℝ) → Matrix ι ι ℝ}
    {φ : (ι → ℝ) → ℝ} {V : ℝ → ℝ} (hg : IsMetricOn g U) (hφ : ContDiffOn ℝ ∞ φ U)
    (hV : ContDiff ℝ ∞ V) :
    Smooth U (scalarStressEnergy g φ V) := fun a b =>
  ((smooth_pd hg.isOpen hφ a).mul (smooth_pd hg.isOpen hφ b)).sub
    ((hg.smooth a b).mul ((scalarKinetic_smooth hg hφ).add (hV.comp_contDiffOn hφ)))

theorem divergence_sub {U : Set (ι → ℝ)} {g A B : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : IsMetricOn g U) (hA : Smooth U A) (hB : Smooth U B)
    {x : ι → ℝ} (hx : x ∈ U) (e : ι) :
    divergence g (fun y => A y - B y) e x = divergence g A e x - divergence g B e x := by
  have hrA : Smooth U (raise g A) := hg.smooth_inv.mul hA
  have hrB : Smooth U (raise g B) := hg.smooth_inv.mul hB
  have hraise : ∀ y, raise g (fun z => A z - B z) y = raise g A y - raise g B y := fun y => by
    simp only [raise, Matrix.mul_sub]
  have hd : ∀ a, pd a (fun y => raise g (fun z => A z - B z) y a e) x =
      pd a (fun y => raise g A y a e) x - pd a (fun y => raise g B y a e) x := by
    intro a
    rw [← pd_sub (hrA.apply_differentiableAt hg.isOpen hx a e)
      (hrB.apply_differentiableAt hg.isOpen hx a e)]
    exact pd_congr hg.isOpen (fun y _ => by rw [hraise y]; rfl) hx a
  unfold divergence
  rw [Finset.sum_congr rfl fun a _ => hd a]
  simp only [hraise, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
  ring

theorem divergence_gradOuter {U : Set (ι → ℝ)} {g : (ι → ℝ) → Matrix ι ι ℝ}
    {φ : (ι → ℝ) → ℝ} (hg : IsMetricOn g U) (hφ : ContDiffOn ℝ ∞ φ U)
    {x : ι → ℝ} (hx : x ∈ U) (e : ι) :
    divergence g (gradOuter φ) e x =
      covariantDalembertian g φ x * pd e φ x +
        ∑ d, (∑ a, (g x)⁻¹ d a * pd a φ x) * pd d (pd e φ) x -
        ∑ d, ∑ f, christoffel g f d e x * ((∑ a, (g x)⁻¹ d a * pd a φ x) * pd f φ x) := by
  set u : ι → (ι → ℝ) → ℝ := fun d y => ∑ a, (g y)⁻¹ d a * pd a φ y with hu
  have hu_smooth : ∀ d, ContDiffOn ℝ ∞ (u d) U := fun d =>
    ContDiffOn.sum fun a _ => (hg.smooth_inv d a).mul (smooth_pd hg.isOpen hφ a)
  have hraise : ∀ y d f, raise g (gradOuter φ) y d f = u d y * pd f φ y := fun y d f => by
    simp only [raise, gradOuter, Matrix.mul_apply, Matrix.of_apply, u, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hd_term : ∀ d, pd d (fun y => raise g (gradOuter φ) y d e) x =
      pd d (u d) x * pd e φ x + u d x * pd d (pd e φ) x := by
    intro d
    rw [pd_congr hg.isOpen (fun y _ => hraise y d e) hx d,
      pd_mul (differentiableAt_of_smoothOn hg.isOpen (hu_smooth d) hx)
        (differentiableAt_of_smoothOn hg.isOpen (smooth_pd hg.isOpen hφ e) hx)]
  have hdiv_u : ∑ d, pd d (u d) x =
      covariantDalembertian g φ x - ∑ d, ∑ f, christoffel g d d f x * u f x := by
    have hdu : ∀ d, pd d (u d) x =
        ∑ a, (pd d (fun y => (g y)⁻¹ d a) x * pd a φ x + (g x)⁻¹ d a * pd d (pd a φ) x) := by
      intro d
      rw [hu]
      dsimp only
      rw [pd_sum Finset.univ (fun a _ =>
        (hg.smooth_inv.apply_differentiableAt hg.isOpen hx d a).fun_mul
          (differentiableAt_of_smoothOn hg.isOpen (smooth_pd hg.isOpen hφ a) hx))]
      exact Finset.sum_congr rfl fun a _ =>
        pd_mul (hg.smooth_inv.apply_differentiableAt hg.isOpen hx d a)
          (differentiableAt_of_smoothOn hg.isOpen (smooth_pd hg.isOpen hφ a) hx) d
    simp only [hdu, Finset.sum_add_distrib, mpd_inv_apply hg hx, sub_mul, neg_mul,
      Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    have hpart1 : ∑ d, ∑ a, (∑ k, christoffel g d d k x * (g x)⁻¹ k a) * pd a φ x =
        ∑ d, ∑ f, christoffel g d d f x * u f x := by
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [Finset.sum_mul, u, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun a _ => by ring
    have hpart2 : ∑ d, ∑ a, (∑ k, (g x)⁻¹ d k * christoffel g a d k x) * pd a φ x =
        ∑ d, ∑ k, (g x)⁻¹ d k * ∑ a, christoffel g a d k x * pd a φ x := by
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => by ring
    rw [hpart1, hpart2]
    unfold covariantDalembertian
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  have hcancel : (∑ d, ∑ f, christoffel g d d f x * u f x) * pd e φ x =
      ∑ d, ∑ f, christoffel g d d f x * (u f x * pd e φ x) := by
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun f _ => mul_assoc _ _ _
  unfold divergence
  rw [Finset.sum_congr rfl fun d _ => hd_term d, Finset.sum_add_distrib, ← Finset.sum_mul, hdiv_u,
    sub_mul, hcancel]
  simp only [hraise]
  ring

theorem pd_scalarKinetic {U : Set (ι → ℝ)} {g : (ι → ℝ) → Matrix ι ι ℝ}
    {φ : (ι → ℝ) → ℝ} (hg : IsMetricOn g U) (hφ : ContDiffOn ℝ ∞ φ U)
    {x : ι → ℝ} (hx : x ∈ U) (e : ι) :
    pd e (scalarKinetic g φ) x =
      ∑ d, (∑ a, (g x)⁻¹ d a * pd a φ x) * pd d (pd e φ) x -
        ∑ d, ∑ f, christoffel g f d e x * ((∑ a, (g x)⁻¹ d a * pd a φ x) * pd f φ x) := by
  have hdiff_inner : ∀ c, DifferentiableAt ℝ
      (fun y => ∑ d, (g y)⁻¹ c d * (pd c φ y * pd d φ y)) x := fun c =>
    DifferentiableAt.fun_sum fun d _ =>
      (hg.smooth_inv.apply_differentiableAt hg.isOpen hx c d).mul
        ((differentiableAt_of_smoothOn hg.isOpen (smooth_pd hg.isOpen hφ c) hx).mul
          (differentiableAt_of_smoothOn hg.isOpen (smooth_pd hg.isOpen hφ d) hx))
  unfold scalarKinetic
  rw [pd_const_mul (1 / 2) (DifferentiableAt.fun_sum fun c _ => hdiff_inner c),
    pd_sum Finset.univ fun c _ => hdiff_inner c]
  have hterm : ∀ c, pd e (fun y => ∑ d, (g y)⁻¹ c d * (pd c φ y * pd d φ y)) x =
      ∑ d, (pd e (fun y => (g y)⁻¹ c d) x * (pd c φ x * pd d φ x) +
        (g x)⁻¹ c d * (pd e (pd c φ) x * pd d φ x + pd c φ x * pd e (pd d φ) x)) := by
    intro c
    rw [pd_sum Finset.univ fun d _ =>
      (hg.smooth_inv.apply_differentiableAt hg.isOpen hx c d).fun_mul
        ((differentiableAt_of_smoothOn hg.isOpen (smooth_pd hg.isOpen hφ c) hx).fun_mul
          (differentiableAt_of_smoothOn hg.isOpen (smooth_pd hg.isOpen hφ d) hx))]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hdc := differentiableAt_of_smoothOn hg.isOpen (smooth_pd hg.isOpen hφ c) hx
    have hdd := differentiableAt_of_smoothOn hg.isOpen (smooth_pd hg.isOpen hφ d) hx
    rw [pd_mul (hg.smooth_inv.apply_differentiableAt hg.isOpen hx c d) (hdc.fun_mul hdd),
      pd_mul hdc hdd]
  simp only [hterm, Finset.sum_add_distrib, mul_add]
  have hinv_part : ∑ c, ∑ d, pd e (fun y => (g y)⁻¹ c d) x * (pd c φ x * pd d φ x) =
      -2 * ∑ d, ∑ f, christoffel g f d e x * ((∑ a, (g x)⁻¹ d a * pd a φ x) * pd f φ x) := by
    simp only [mpd_inv_apply hg hx, sub_mul, neg_mul, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib]
    have h1 : ∑ c, ∑ d, (∑ k, christoffel g c e k x * (g x)⁻¹ k d) * (pd c φ x * pd d φ x) =
        ∑ d, ∑ f, christoffel g f d e x * ((∑ a, (g x)⁻¹ d a * pd a φ x) * pd f φ x) := by
      calc ∑ c, ∑ d, (∑ k, christoffel g c e k x * (g x)⁻¹ k d) * (pd c φ x * pd d φ x)
          = ∑ c, ∑ k, christoffel g c e k x * ((∑ d, (g x)⁻¹ k d * pd d φ x) * pd c φ x) := by
            refine Finset.sum_congr rfl fun c _ => ?_
            simp only [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun d _ => by ring
        _ = ∑ k, ∑ c, christoffel g c k e x * ((∑ a, (g x)⁻¹ k a * pd a φ x) * pd c φ x) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun c _ => by
              rw [hg.christoffel_symm hx c e k]
    have h2 : ∑ c, ∑ d, (∑ k, (g x)⁻¹ c k * christoffel g d e k x) * (pd c φ x * pd d φ x) =
        ∑ d, ∑ f, christoffel g f d e x * ((∑ a, (g x)⁻¹ d a * pd a φ x) * pd f φ x) := by
      rw [Finset.sum_comm]
      calc ∑ d, ∑ c, (∑ k, (g x)⁻¹ c k * christoffel g d e k x) * (pd c φ x * pd d φ x)
          = ∑ d, ∑ k, christoffel g d e k x * ((∑ c, (g x)⁻¹ k c * pd c φ x) * pd d φ x) := by
            refine Finset.sum_congr rfl fun d _ => ?_
            simp only [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun c _ => by
              rw [inv_symm_apply hg hx c k]; ring
        _ = ∑ k, ∑ d, christoffel g d k e x * ((∑ a, (g x)⁻¹ k a * pd a φ x) * pd d φ x) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun d _ => by
              rw [hg.christoffel_symm hx d e k]
    rw [h1, h2]
    ring
  have hhess1 : ∑ c, ∑ d, (g x)⁻¹ c d * (pd e (pd c φ) x * pd d φ x) =
      ∑ d, (∑ a, (g x)⁻¹ d a * pd a φ x) * pd d (pd e φ) x := by
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [pd_comm hg.isOpen hφ hx e c]
    ring
  have hhess2 : ∑ c, ∑ d, (g x)⁻¹ c d * (pd c φ x * pd e (pd d φ) x) =
      ∑ d, (∑ a, (g x)⁻¹ d a * pd a φ x) * pd d (pd e φ) x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [inv_symm_apply hg hx a d, pd_comm hg.isOpen hφ hx e d]
    ring
  rw [hinv_part, hhess1, hhess2]
  ring

theorem divergence_scalarStressEnergy {U : Set (ι → ℝ)} {g : (ι → ℝ) → Matrix ι ι ℝ}
    {φ : (ι → ℝ) → ℝ} {V : ℝ → ℝ} (hg : IsMetricOn g U) (hφ : ContDiffOn ℝ ∞ φ U)
    (hV : ContDiff ℝ ∞ V) {x : ι → ℝ} (hx : x ∈ U) (e : ι) :
    divergence g (scalarStressEnergy g φ V) e x =
      (covariantDalembertian g φ x - deriv V (φ x)) * pd e φ x := by
  set K : (ι → ℝ) → ℝ := fun y => scalarKinetic g φ y + V (φ y) with hK
  have hT_eq : scalarStressEnergy g φ V = fun y => gradOuter φ y - K y • g y := by
    ext y a b
    simp only [scalarStressEnergy, gradOuter, K, Matrix.of_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul]
    ring
  have hKs : ContDiffOn ℝ ∞ K U := (scalarKinetic_smooth hg hφ).add (hV.comp_contDiffOn hφ)
  have hKg : Smooth U (fun y => K y • g y) := fun a b => hKs.mul (hg.smooth a b)
  rw [hT_eq, divergence_sub hg (gradOuter_smooth hg.isOpen hφ) hKg hx e,
    divergence_gradOuter hg hφ hx e, divergence_smul_metric hg hx (f := K) e]
  have hVφ_diff : DifferentiableAt ℝ (fun y => V (φ y)) x :=
    differentiableAt_of_smoothOn hg.isOpen (hV.comp_contDiffOn hφ) hx
  have hpdK : pd e K x = pd e (scalarKinetic g φ) x + deriv V (φ x) * pd e φ x := by
    rw [hK, pd_add (differentiableAt_of_smoothOn hg.isOpen (scalarKinetic_smooth hg hφ) hx)
      hVφ_diff, pd_comp_real hV (differentiableAt_of_smoothOn hg.isOpen hφ hx) e]
  rw [hpdK, pd_scalarKinetic hg hφ hx e]
  ring

theorem scalarStressEnergy_conserved_on_shell {U : Set (ι → ℝ)} {g : (ι → ℝ) → Matrix ι ι ℝ}
    {φ : (ι → ℝ) → ℝ} {V : ℝ → ℝ} (hg : IsMetricOn g U) (hφ : ContDiffOn ℝ ∞ φ U)
    (hV : ContDiff ℝ ∞ V) (heom : ∀ x ∈ U, covariantDalembertian g φ x = deriv V (φ x)) :
    ∀ x ∈ U, ∀ e : ι, divergence g (scalarStressEnergy g φ V) e x = 0 := by
  intro x hx e
  rw [divergence_scalarStressEnergy hg hφ hV hx e, heom x hx, sub_self, zero_mul]

end GeneralCurvedScalar

section EinsteinBridge

variable {d : ℕ} [NeZero d]

theorem curved_einstein_equation_of_null_and_scalar_field
    {g : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {U : Set (Fin d → ℝ)}
    {φ : (Fin d → ℝ) → ℝ} {V : ℝ → ℝ}
    (hg : IsMetricOn g U) (hconn : IsPreconnected U)
    (hsig : ∀ x ∈ U, IsLorentzianMetricAt g x)
    (hφ : ContDiffOn ℝ ∞ φ U) (hV : ContDiff ℝ ∞ V)
    (heom : ∀ x ∈ U, covariantDalembertian g φ x = deriv V (φ x))
    (c : ℝ)
    (hnull : ∀ x ∈ U, ∀ k : Fin d → ℝ,
      k ⬝ᵥ (g x *ᵥ k) = 0 →
        k ⬝ᵥ (ricciMatrix g x *ᵥ k) = c * (k ⬝ᵥ (scalarStressEnergy g φ V x *ᵥ k))) :
    ∃ Λ : ℝ, ∀ x ∈ U,
      ricciMatrix g x - (scalarCurvature g x / 2) • g x + Λ • g x =
        c • scalarStressEnergy g φ V x :=
  curved_einstein_equation_of_null_and_conservation hg hconn hsig
    (scalarStressEnergy_smooth hg hφ hV)
    (fun _ hx => scalarStressEnergy_symm hg φ V hx)
    (scalarStressEnergy_conserved_on_shell hg hφ hV heom) c hnull

theorem curved_trace_reversed_einstein_of_scalar_field (hd3 : 3 ≤ d)
    {g : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {U : Set (Fin d → ℝ)}
    {φ : (Fin d → ℝ) → ℝ} {V : ℝ → ℝ}
    (hg : IsMetricOn g U) (hconn : IsPreconnected U)
    (hsig : ∀ x ∈ U, IsLorentzianMetricAt g x)
    (hφ : ContDiffOn ℝ ∞ φ U) (hV : ContDiff ℝ ∞ V)
    (heom : ∀ x ∈ U, covariantDalembertian g φ x = deriv V (φ x))
    (c : ℝ)
    (hnull : ∀ x ∈ U, ∀ k : Fin d → ℝ,
      k ⬝ᵥ (g x *ᵥ k) = 0 →
        k ⬝ᵥ (ricciMatrix g x *ᵥ k) = c * (k ⬝ᵥ (scalarStressEnergy g φ V x *ᵥ k))) :
    ((d : ℝ) - 2) ≠ 0 ∧
    ∃ Λ : ℝ, ∀ x ∈ U,
      scalarCurvature g x =
        (2 / ((d : ℝ) - 2)) *
          ((d : ℝ) * Λ - c * ∑ a : Fin d, raise g (scalarStressEnergy g φ V) x a a) ∧
      ricciMatrix g x =
        c • (scalarStressEnergy g φ V x -
          ((∑ a : Fin d, raise g (scalarStressEnergy g φ V) x a a) / ((d : ℝ) - 2)) • g x) +
          (2 * Λ / ((d : ℝ) - 2)) • g x :=
  curved_trace_reversed_einstein hd3 hg hconn hsig
    (scalarStressEnergy_smooth hg hφ hV)
    (fun _ hx => scalarStressEnergy_symm hg φ V hx)
    (scalarStressEnergy_conserved_on_shell hg hφ hV heom) c hnull

end EinsteinBridge

section Curved4DWitnesses

variable {d : ℕ} [NeZero d]

theorem pd_time_fn {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (e : Fin d) (x : Fin d → ℝ) :
    pd e (fun y : Fin d → ℝ => ψ (y 0)) x = if e = 0 then deriv ψ (x 0) else 0 := by
  have hproj : HasFDerivAt (fun y : Fin d → ℝ => y 0)
      (ContinuousLinearMap.proj (0 : Fin d) : (Fin d → ℝ) →L[ℝ] ℝ) x :=
    (ContinuousLinearMap.proj (0 : Fin d) : (Fin d → ℝ) →L[ℝ] ℝ).hasFDerivAt
  rw [pd_comp_real hψ hproj.differentiableAt e, pd, hproj.fderiv]
  change deriv ψ (x 0) * (Pi.single e (1 : ℝ) : Fin d → ℝ) 0 = _
  by_cases h : e = 0
  · subst h; simp
  · simp [h]

omit [NeZero d] in
theorem contDiff_deriv_infty {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) := by
  have heq : deriv f = fun t => fderiv ℝ f t 1 := by
    ext t
    have h := ((hf.differentiable (by simp) t).hasDerivAt.hasFDerivAt).fderiv
    rw [h]
    simp
  rw [heq]
  exact (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem covariantDalembertian_expFLRW_time (α : ℝ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (x : Fin d → ℝ) :
    covariantDalembertian (expFLRW α) (fun y => ψ (y 0)) x =
      -Real.exp (-(2 * α * x 0)) *
        (deriv (deriv ψ) (x 0) + ((d : ℝ) - 2) * α * deriv ψ (x 0)) := by
  have hpd : ∀ b : Fin d, pd b (fun y : Fin d → ℝ => ψ (y 0)) =
      fun y => if b = 0 then deriv ψ (y 0) else 0 := fun b => by
    ext y; exact pd_time_fn hψ b y
  have hpd2 : ∀ a b : Fin d, pd a (pd b (fun y : Fin d → ℝ => ψ (y 0))) x =
      if a = 0 ∧ b = 0 then deriv (deriv ψ) (x 0) else 0 := by
    intro a b
    rw [hpd b]
    by_cases hb : b = 0
    · subst hb
      simp only [↓reduceIte, and_true]
      exact pd_time_fn (contDiff_deriv_infty hψ) a x
    · simp [hb, pd_const]
  have hchr : ∀ a : Fin d, ∑ c : Fin d, expFLRWChristoffel α c a a *
      (if c = 0 then deriv ψ (x 0) else 0) =
      (if a = 0 then α else α) * deriv ψ (x 0) := by
    intro a
    rw [Finset.sum_eq_single (0 : Fin d)]
    · simp only [↓reduceIte]
      unfold expFLRWChristoffel minkowskiDiag
      by_cases ha : a = 0 <;> simp [ha]
    · intro c _ hc; simp [hc]
    · simp
  unfold covariantDalembertian
  rw [expFLRW_inv]
  simp only [expFLRWInv, Matrix.smul_apply, smul_eq_mul, minkowskiMat, Matrix.of_apply,
    christoffel_expFLRW]
  have hdiag : ∀ a : Fin d, ∑ b : Fin d,
      Real.exp (-(2 * α * x 0)) * minkowskiDiag a b *
        (pd a (pd b (fun y => ψ (y 0))) x -
          ∑ c : Fin d, expFLRWChristoffel α c a b * pd c (fun y => ψ (y 0)) x) =
      Real.exp (-(2 * α * x 0)) * minkowskiDiag a a *
        ((if a = 0 then deriv (deriv ψ) (x 0) else 0) - α * deriv ψ (x 0)) := by
    intro a
    rw [Finset.sum_eq_single a]
    · rw [hpd2 a a]
      simp only [hpd]
      rw [hchr a]
      by_cases ha : a = 0 <;> simp [ha]
    · intro b _ hba
      simp [minkowskiDiag, Ne.symm hba]
    · simp
  simp only [hdiag]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin d)), ite_eq_left rfl]
  have hrest : ∑ a ∈ Finset.univ.erase (0 : Fin d),
      Real.exp (-(2 * α * x 0)) * minkowskiDiag a a *
        ((if a = 0 then deriv (deriv ψ) (x 0) else 0) - α * deriv ψ (x 0)) =
      ∑ _a ∈ Finset.univ.erase (0 : Fin d),
        Real.exp (-(2 * α * x 0)) * (-(α * deriv ψ (x 0))) := by
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha0 : a ≠ 0 := (Finset.mem_erase.1 ha).1
    simp [minkowskiDiag, ha0]
  rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin d)),
    Finset.card_fin, nsmul_eq_mul]
  have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 :=
    Nat.cast_sub (Nat.one_le_iff_ne_zero.2 (NeZero.ne d))
  rw [hcast]
  simp only [minkowskiDiag, ↓reduceIte]
  ring

theorem quintessence_4d_einstein_scalar_witness :
    let g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ := expFLRW 1
    let φ : (Fin 4 → ℝ) → ℝ := fun x => Real.sqrt 2 * x 0
    let V : ℝ → ℝ := fun s => 2 * Real.exp (-(Real.sqrt 2 * s))
    (∀ x y : Fin 4 → ℝ, x 0 ≠ y 0 → g x ≠ g y) ∧
    (∀ x : Fin 4 → ℝ, scalarCurvature g x ≠ 0) ∧
    φ 0 ≠ φ (Pi.single 0 1) ∧
    (∀ x : Fin 4 → ℝ, covariantDalembertian g φ x = deriv V (φ x)) ∧
    (∀ x : Fin 4 → ℝ, ∀ e : Fin 4, divergence g (scalarStressEnergy g φ V) e x = 0) ∧
    (∀ x : Fin 4 → ℝ,
      ricciMatrix g x - (scalarCurvature g x / 2) • g x = scalarStressEnergy g φ V x) := by
  intro g φ V
  let ψ : ℝ → ℝ := fun t => Real.sqrt 2 * t
  have hψ : ContDiff ℝ ∞ ψ := contDiff_const.mul contDiff_id
  have hφ : ContDiffOn ℝ ∞ φ univ :=
    (contDiff_const.mul
      (ContinuousLinearMap.proj (0 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff).contDiffOn
  have hV : ContDiff ℝ ∞ V :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id).neg)
  have hdψ : ∀ t, deriv ψ t = Real.sqrt 2 := fun t => by
    have h : HasDerivAt ψ (Real.sqrt 2 * 1) t := (hasDerivAt_id t).const_mul (Real.sqrt 2)
    simpa [mul_one] using h.deriv
  have hddψ : ∀ t, deriv (deriv ψ) t = 0 := fun t => by
    have hfun : deriv ψ = fun _ => Real.sqrt 2 := funext hdψ
    rw [hfun, deriv_const]
  have hdV : ∀ s, deriv V s = -2 * Real.sqrt 2 * Real.exp (-(Real.sqrt 2 * s)) := fun s => by
    have h1 : HasDerivAt (fun u => -(Real.sqrt 2 * u)) (-(Real.sqrt 2 * 1)) s :=
      ((hasDerivAt_id s).const_mul (Real.sqrt 2)).neg
    have h2 : HasDerivAt V (2 * (Real.exp (-(Real.sqrt 2 * s)) * (-(Real.sqrt 2 * 1)))) s :=
      h1.exp.const_mul 2
    rw [h2.deriv]
    ring
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have heom : ∀ x : Fin 4 → ℝ, covariantDalembertian g φ x = deriv V (φ x) := by
    intro x
    change covariantDalembertian (expFLRW 1) (fun y => ψ (y 0)) x = deriv V (Real.sqrt 2 * x 0)
    rw [covariantDalembertian_expFLRW_time 1 hψ x, hdψ, hddψ, hdV]
    have harg : -(Real.sqrt 2 * (Real.sqrt 2 * x 0)) = -(2 * 1 * x 0) := by
      have : Real.sqrt 2 * (Real.sqrt 2 * x 0) = 2 * x 0 := by
        rw [← mul_assoc, hsq2]
      rw [this]; ring
    rw [harg]
    norm_num
    ring
  have hcons : ∀ x : Fin 4 → ℝ, ∀ e : Fin 4,
      divergence g (scalarStressEnergy g φ V) e x = 0 := fun x e =>
    scalarStressEnergy_conserved_on_shell (expFLRW_isMetricOn 1) hφ hV
      (fun y _ => heom y) x (mem_univ x) e
  have hTeq : ∀ x : Fin 4 → ℝ, scalarStressEnergy g φ V x = coastingFluid 1 1 := by
    intro x
    have hpd : ∀ b : Fin 4, pd b φ x = if b = 0 then Real.sqrt 2 else 0 := fun b => by
      simpa [hdψ] using pd_time_fn (d := 4) hψ b x
    have hkin : scalarKinetic g φ x = -Real.exp (-(2 * x 0)) := by
      unfold scalarKinetic
      rw [expFLRW_inv]
      simp only [expFLRWInv, Matrix.smul_apply, smul_eq_mul, minkowskiMat, Matrix.of_apply, hpd]
      rw [Finset.sum_eq_single (0 : Fin 4)]
      · rw [Finset.sum_eq_single (0 : Fin 4)]
        · simp only [minkowskiDiag, ↓reduceIte, mul_one]
          linear_combination -(1 / 2) * Real.exp (-(2 * x 0)) * hsq2
        · intro b _ hb; simp [hb]
        · simp
      · intro a _ ha; simp [ha]
      · simp
    have hVx : V (φ x) = 2 * Real.exp (-(2 * x 0)) := by
      simp only [V, φ]
      have harg : -(Real.sqrt 2 * (Real.sqrt 2 * x 0)) = -(2 * x 0) := by
        rw [← mul_assoc, hsq2]
      rw [harg]
    have hexp : Real.exp (2 * x 0) * Real.exp (-(2 * x 0)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    ext a b
    simp only [scalarStressEnergy, Matrix.of_apply, hpd, hkin, hVx, g, expFLRW, Matrix.smul_apply,
      smul_eq_mul, minkowskiMat, coastingFluid, minkowskiDiag]
    by_cases hab : a = b
    · subst hab
      by_cases ha : a = 0
      · subst ha
        simp only [↓reduceIte]
        have hlhs : Real.sqrt 2 * Real.sqrt 2 -
            Real.exp (2 * 1 * x 0) * -1 * (-Real.exp (-(2 * x 0)) + 2 * Real.exp (-(2 * x 0))) =
            Real.sqrt 2 * Real.sqrt 2 + Real.exp (2 * x 0) * Real.exp (-(2 * x 0)) := by
          simp only [mul_one]; ring
        rw [hlhs, hsq2, hexp]
        norm_num
      · simp only [ha, ↓reduceIte]
        have hlhs : 0 * 0 -
            Real.exp (2 * 1 * x 0) * 1 * (-Real.exp (-(2 * x 0)) + 2 * Real.exp (-(2 * x 0))) =
            -(Real.exp (2 * x 0) * Real.exp (-(2 * x 0))) := by
          simp only [mul_one]; ring
        rw [hlhs, hexp]
        norm_num
    · by_cases ha : a = 0
      · subst ha; simp [hab, Ne.symm hab]
      · simp [ha, hab]
  have hein : ∀ x : Fin 4 → ℝ,
      ricciMatrix g x - (scalarCurvature g x / 2) • g x = scalarStressEnergy g φ V x := by
    intro x
    rw [hTeq x]
    simpa only [one_smul] using expFLRW_einstein_tensor_eq (d := 4) (α := 1) (c := 1) one_ne_zero x
  refine ⟨fun x y hxy => expFLRW_nonconstant one_ne_zero hxy,
    (expFLRW_curved_null_to_tensor_witness (d := 4) (by omega)
      (α := 1) (c := 1) one_ne_zero one_ne_zero).2.1,
    ?_, heom, hcons, hein⟩
  intro h
  simp only [φ, Pi.zero_apply, Pi.single_eq_same, mul_zero, mul_one] at h
  have : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  linarith

theorem hubble_damped_free_scalar_4d_witness :
    let g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ := expFLRW 1
    let φ : (Fin 4 → ℝ) → ℝ := fun x => Real.exp (-2 * x 0)
    let V : ℝ → ℝ := fun _ => 0
    φ 0 ≠ φ (Pi.single 0 1) ∧
    (∀ x : Fin 4 → ℝ, covariantDalembertian g φ x = 0) ∧
    (∀ x : Fin 4 → ℝ, ∀ e : Fin 4, divergence g (scalarStressEnergy g φ V) e x = 0) := by
  intro g φ V
  let ψ : ℝ → ℝ := fun t => Real.exp (-2 * t)
  have hψ : ContDiff ℝ ∞ ψ := Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hφ : ContDiffOn ℝ ∞ φ univ :=
    (Real.contDiff_exp.comp (contDiff_const.mul
      (ContinuousLinearMap.proj (0 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff)).contDiffOn
  have hdψ : ∀ t, deriv ψ t = -2 * Real.exp (-2 * t) := fun t => by
    have h1 : HasDerivAt (fun u => (-2 : ℝ) * u) (-2 * 1) t := (hasDerivAt_id t).const_mul (-2)
    rw [h1.exp.deriv]; ring
  have hddψ : ∀ t, deriv (deriv ψ) t = 4 * Real.exp (-2 * t) := fun t => by
    have hfun : deriv ψ = fun u => -2 * Real.exp (-2 * u) := funext hdψ
    rw [hfun]
    have h1 : HasDerivAt (fun u => (-2 : ℝ) * u) (-2 * 1) t := (hasDerivAt_id t).const_mul (-2)
    rw [(h1.exp.const_mul (-2)).deriv]; ring
  have heom : ∀ x : Fin 4 → ℝ, covariantDalembertian g φ x = 0 := by
    intro x
    change covariantDalembertian (expFLRW 1) (fun y => ψ (y 0)) x = 0
    rw [covariantDalembertian_expFLRW_time 1 hψ x, hdψ, hddψ]
    norm_num
    ring
  refine ⟨?_, heom, fun x e => ?_⟩
  · intro h
    have heq := Real.exp_injective h
    simp at heq
  · exact scalarStressEnergy_conserved_on_shell (expFLRW_isMetricOn 1) hφ contDiff_const
      (fun y _ => by rw [heom y, deriv_const]) x (mem_univ x) e

theorem off_shell_nonconserved_4d_counterexample :
    let g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ := expFLRW 1
    let φ : (Fin 4 → ℝ) → ℝ := fun x => x 0
    let V : ℝ → ℝ := fun _ => 0
    ∀ x : Fin 4 → ℝ,
      covariantDalembertian g φ x = -2 * Real.exp (-(2 * x 0)) ∧
      covariantDalembertian g φ x ≠ deriv V (φ x) ∧
      divergence g (scalarStressEnergy g φ V) 0 x = -2 * Real.exp (-(2 * x 0)) ∧
      divergence g (scalarStressEnergy g φ V) 0 x ≠ 0 := by
  intro g φ V x
  have hφ : ContDiffOn ℝ ∞ φ univ :=
    (ContinuousLinearMap.proj (0 : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ).contDiff.contDiffOn
  have hbox : covariantDalembertian g φ x = -2 * Real.exp (-(2 * x 0)) := by
    have h := covariantDalembertian_expFLRW_time (d := 4) 1 (ψ := id) contDiff_id x
    have hd1 : deriv (id : ℝ → ℝ) (x 0) = 1 := congrFun deriv_id' (x 0)
    have hd2 : deriv (deriv (id : ℝ → ℝ)) (x 0) = 0 := by
      rw [deriv_id', deriv_const]
    rw [hd1, hd2] at h
    norm_num at h
    linarith
  have hpd0 : pd 0 φ x = 1 := by
    have h := pd_time_fn (d := 4) (ψ := id) contDiff_id 0 x
    simpa [deriv_id'] using h
  have hdiv : divergence g (scalarStressEnergy g φ V) 0 x = -2 * Real.exp (-(2 * x 0)) := by
    rw [divergence_scalarStressEnergy (expFLRW_isMetricOn 1) hφ contDiff_const (mem_univ x) 0,
      hbox, deriv_const, hpd0]
    ring
  have hne : -2 * Real.exp (-(2 * x 0)) ≠ 0 :=
    mul_ne_zero (by norm_num) (Real.exp_pos _).ne'
  exact ⟨hbox, by rw [hbox, deriv_const]; exact hne, hdiv, by rw [hdiv]; exact hne⟩

end Curved4DWitnesses

end PhysProof.CurvedFieldConservation

namespace PhysProof.CurvedFieldConservation
assert_no_sorry scalarStressEnergy_symm
assert_no_sorry scalarStressEnergy_smooth
assert_no_sorry divergence_scalarStressEnergy
assert_no_sorry scalarStressEnergy_conserved_on_shell
assert_no_sorry curved_einstein_equation_of_null_and_scalar_field
assert_no_sorry curved_trace_reversed_einstein_of_scalar_field
assert_no_sorry quintessence_4d_einstein_scalar_witness
assert_no_sorry hubble_damped_free_scalar_4d_witness
assert_no_sorry off_shell_nonconserved_4d_counterexample
assert_pure_kernel scalarStressEnergy_symm
assert_pure_kernel scalarStressEnergy_smooth
assert_pure_kernel divergence_scalarStressEnergy
assert_pure_kernel scalarStressEnergy_conserved_on_shell
assert_pure_kernel curved_einstein_equation_of_null_and_scalar_field
assert_pure_kernel curved_trace_reversed_einstein_of_scalar_field
assert_pure_kernel quintessence_4d_einstein_scalar_witness
assert_pure_kernel hubble_damped_free_scalar_4d_witness
assert_pure_kernel off_shell_nonconserved_4d_counterexample
end PhysProof.CurvedFieldConservation
