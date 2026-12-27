import PhysProof.Linter
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.NoncommRing
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Contracted Bianchi Identity — The divergence of the Ricci tensor is half the gradient of the scalar curvature, for a smooth nondegenerate metric in coordinates, with Christoffel symbols, Riemann and Ricci tensors built from it. -/

noncomputable section

open Set Filter Topology Matrix
open scoped ContDiff

namespace PhysProof.CoordinateCurvature

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def pd (c : ι) (f : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ := fderiv ℝ f x (Pi.single c 1)

def christoffel (g : (ι → ℝ) → Matrix ι ι ℝ) (a b c : ι) (x : ι → ℝ) : ℝ :=
  1 / 2 * ∑ d, (g x)⁻¹ a d *
    (pd b (fun y => g y c d) x + pd c (fun y => g y b d) x - pd d (fun y => g y b c) x)

def riemann (g : (ι → ℝ) → Matrix ι ι ℝ) (a b c d : ι) (x : ι → ℝ) : ℝ :=
  pd c (christoffel g a d b) x - pd d (christoffel g a c b) x +
    ∑ e, (christoffel g a c e x * christoffel g e d b x -
      christoffel g a d e x * christoffel g e c b x)

def ricci (g : (ι → ℝ) → Matrix ι ι ℝ) (b d : ι) (x : ι → ℝ) : ℝ :=
  ∑ a, riemann g a b a d x

def ricciMatrix (g : (ι → ℝ) → Matrix ι ι ℝ) (x : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun b d => ricci g b d x

def scalarCurvature (g : (ι → ℝ) → Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  ∑ b, ∑ d, (g x)⁻¹ b d * ricci g b d x

def raise (g : (ι → ℝ) → Matrix ι ι ℝ) (T : (ι → ℝ) → Matrix ι ι ℝ) (x : ι → ℝ) :
    Matrix ι ι ℝ := (g x)⁻¹ * T x

def divergence (g : (ι → ℝ) → Matrix ι ι ℝ) (T : (ι → ℝ) → Matrix ι ι ℝ) (e : ι)
    (x : ι → ℝ) : ℝ :=
  ∑ d, pd d (fun y => raise g T y d e) x +
    ∑ d, ∑ f, christoffel g d d f x * raise g T x f e -
      ∑ d, ∑ f, christoffel g f d e x * raise g T x d f

structure IsMetricOn (g : (ι → ℝ) → Matrix ι ι ℝ) (U : Set (ι → ℝ)) : Prop where
  isOpen : IsOpen U
  smooth : ∀ a b, ContDiffOn ℝ ∞ (fun x => g x a b) U
  symm : ∀ x ∈ U, (g x)ᵀ = g x
  det_ne_zero : ∀ x ∈ U, (g x).det ≠ 0

def Smooth (U : Set (ι → ℝ)) (M : (ι → ℝ) → Matrix ι ι ℝ) : Prop :=
  ∀ a b, ContDiffOn ℝ ∞ (fun x => M x a b) U

def mpd (c : ι) (M : (ι → ℝ) → Matrix ι ι ℝ) (x : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun a b => pd c (fun y => M y a b) x

section Calculus

variable {U : Set (ι → ℝ)} {x : ι → ℝ} {f h : (ι → ℝ) → ℝ} {M N : (ι → ℝ) → Matrix ι ι ℝ}

omit [DecidableEq ι] in
theorem differentiableAt_of_smoothOn (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hx : x ∈ U) :
    DifferentiableAt ℝ f x :=
  (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)

omit [Fintype ι] in
theorem pd_congr (hU : IsOpen U) (hfh : ∀ y ∈ U, f y = h y) (hx : x ∈ U) (c : ι) :
    pd c f x = pd c h x := by
  have : f =ᶠ[𝓝 x] h := Filter.eventually_of_mem (hU.mem_nhds hx) hfh
  rw [pd, pd, this.fderiv_eq]

omit [Fintype ι] in
theorem pd_add (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) (c : ι) :
    pd c (fun y => f y + h y) x = pd c f x + pd c h x := by
  rw [pd, fderiv_fun_add hf hh]; rfl

omit [Fintype ι] in
theorem pd_sub (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) (c : ι) :
    pd c (fun y => f y - h y) x = pd c f x - pd c h x := by
  rw [pd, fderiv_fun_sub hf hh]; rfl

theorem pd_mul (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) (c : ι) :
    pd c (fun y => f y * h y) x = pd c f x * h x + f x * pd c h x := by
  rw [pd, fderiv_fun_mul hf hh, pd, pd]
  change f x * fderiv ℝ h x (Pi.single c 1) + h x * fderiv ℝ f x (Pi.single c 1) = _
  ring

omit [Fintype ι] in
theorem pd_const (r : ℝ) (c : ι) : pd c (fun _ => r) x = 0 := by simp [pd]

theorem pd_const_mul (r : ℝ) (hf : DifferentiableAt ℝ f x) (c : ι) :
    pd c (fun y => r * f y) x = r * pd c f x := by
  rw [pd_mul (differentiableAt_const r) hf, pd_const]; ring

theorem pd_sum {κ : Type*} (s : Finset κ) {F : κ → (ι → ℝ) → ℝ}
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) x) (c : ι) :
    pd c (fun y => ∑ i ∈ s, F i y) x = ∑ i ∈ s, pd c (F i) x := by
  rw [pd, fderiv_fun_sum hF]
  exact map_sum (ContinuousLinearMap.apply ℝ ℝ (Pi.single c 1 : ι → ℝ)) _ s

theorem smooth_pd (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (c : ι) :
    ContDiffOn ℝ ∞ (pd c f) U :=
  (hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

theorem pd_comm (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hx : x ∈ U) (c d : ι) :
    pd c (pd d f) x = pd d (pd c f) x := by
  have hat : ContDiffAt ℝ ∞ f x := hf.contDiffAt (hU.mem_nhds hx)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hat.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have key : ∀ u v : ι, pd u (pd v f) x =
      fderiv ℝ (fderiv ℝ f) x (Pi.single u 1) (Pi.single v 1) := by
    intro u v
    have h1 : pd v f = fun y => fderiv ℝ f y (Pi.single v 1) := rfl
    rw [h1, pd, fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [key, key]
  exact (hat.isSymmSndFDerivAt (by simp)).eq _ _

omit [DecidableEq ι] in
theorem Smooth.apply_differentiableAt (hU : IsOpen U) (hM : Smooth U M) (hx : x ∈ U) (a b : ι) :
    DifferentiableAt ℝ (fun y => M y a b) x :=
  differentiableAt_of_smoothOn hU (hM a b) hx

omit [DecidableEq ι] in
theorem Smooth.add (hM : Smooth U M) (hN : Smooth U N) : Smooth U fun y => M y + N y :=
  fun a b => (hM a b).add (hN a b)

omit [DecidableEq ι] in
theorem Smooth.sub (hM : Smooth U M) (hN : Smooth U N) : Smooth U fun y => M y - N y :=
  fun a b => (hM a b).sub (hN a b)

omit [DecidableEq ι] in
theorem Smooth.mul (hM : Smooth U M) (hN : Smooth U N) : Smooth U fun y => M y * N y := by
  intro a b
  simp only [Matrix.mul_apply]
  exact ContDiffOn.sum fun i _ => (hM a i).mul (hN i b)

omit [DecidableEq ι] in
theorem Smooth.transpose (hM : Smooth U M) : Smooth U fun y => (M y)ᵀ := fun a b => hM b a

theorem Smooth.deriv (hU : IsOpen U) (hM : Smooth U M) (c : ι) : Smooth U (mpd c M) :=
  fun a b => smooth_pd hU (hM a b) c

omit [Fintype ι] in
theorem mpd_congr (hU : IsOpen U) (hMN : ∀ y ∈ U, M y = N y) (hx : x ∈ U) (c : ι) :
    mpd c M x = mpd c N x := by
  ext a b
  exact pd_congr hU (fun y hy => by rw [hMN y hy]) hx c

theorem mpd_add (hU : IsOpen U) (hM : Smooth U M) (hN : Smooth U N) (hx : x ∈ U) (c : ι) :
    mpd c (fun y => M y + N y) x =
      mpd c M x + mpd c N x := by
  ext a b
  exact pd_add (hM.apply_differentiableAt hU hx a b) (hN.apply_differentiableAt hU hx a b) c

theorem mpd_sub (hU : IsOpen U) (hM : Smooth U M) (hN : Smooth U N) (hx : x ∈ U) (c : ι) :
    mpd c (fun y => M y - N y) x =
      mpd c M x - mpd c N x := by
  ext a b
  exact pd_sub (hM.apply_differentiableAt hU hx a b) (hN.apply_differentiableAt hU hx a b) c

theorem mpd_mul (hU : IsOpen U) (hM : Smooth U M) (hN : Smooth U N) (hx : x ∈ U) (c : ι) :
    mpd c (fun y => M y * N y) x =
      mpd c M x * N x + M x * mpd c N x := by
  ext a b
  have h : mpd c (fun y => M y * N y) x a b =
      pd c (fun y => ∑ i, M y a i * N y i b) x := rfl
  have hs := pd_sum Finset.univ (F := fun i y => M y a i * N y i b) (fun i _ =>
    (hM.apply_differentiableAt hU hx a i).mul (hN.apply_differentiableAt hU hx i b)) c
  rw [h, hs, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    pd_mul (hM.apply_differentiableAt hU hx a i) (hN.apply_differentiableAt hU hx i b) c

omit [Fintype ι] in
theorem mpd_transpose (c : ι) :
    mpd c (fun y => (M y)ᵀ) x = (mpd c M x)ᵀ := rfl

theorem mpd_comm (hU : IsOpen U) (hM : Smooth U M) (hx : x ∈ U) (c d : ι) :
    mpd c (mpd d M) x =
      mpd d (mpd c M) x := by
  ext a b
  exact pd_comm hU (hM a b) hx c d

omit [Fintype ι] in
theorem mpd_const (A : Matrix ι ι ℝ) (c : ι) :
    mpd c (fun _ => A) x = 0 := by
  ext a b
  exact pd_const (A a b) c

theorem smoothOn_det (hM : Smooth U M) : ContDiffOn ℝ ∞ (fun y => (M y).det) U := by
  simp only [Matrix.det_apply']
  exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun i _ => hM (σ i) i)

theorem Smooth.inv (hM : Smooth U M) (hdet : ∀ y ∈ U, (M y).det ≠ 0) :
    Smooth U fun y => (M y)⁻¹ := by
  intro a b
  have hadj : ContDiffOn ℝ ∞ (fun y => (M y).adjugate a b) U := by
    simp only [Matrix.adjugate_apply]
    refine smoothOn_det (M := fun y => (M y).updateRow b (Pi.single a 1)) fun i j => ?_
    by_cases hib : i = b
    · subst hib
      simp only [Matrix.updateRow_self]
      exact contDiffOn_const
    · simp only [Matrix.updateRow_ne hib]
      exact hM i j
  refine (((smoothOn_det hM).inv hdet).mul hadj).congr fun y _ => ?_
  change (M y)⁻¹ a b = ((M y).det)⁻¹ * (M y).adjugate a b
  rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]

end Calculus

section Curvature

variable {U : Set (ι → ℝ)} {x : ι → ℝ} {g : (ι → ℝ) → Matrix ι ι ℝ}

def conn (g : (ι → ℝ) → Matrix ι ι ℝ) (c : ι) (x : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun a b => christoffel g a c b x

def curv (g : (ι → ℝ) → Matrix ι ι ℝ) (c d : ι) (x : ι → ℝ) : Matrix ι ι ℝ :=
  mpd c (conn g d) x - mpd d (conn g c) x + (conn g c x * conn g d x - conn g d x * conn g c x)

theorem curv_apply (a b c d : ι) : curv g c d x a b = riemann g a b c d x := by
  simp only [curv, riemann, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
    Finset.sum_sub_distrib]
  rfl

theorem curv_antisymm (c d : ι) : curv g d c x = -curv g c d x := by
  unfold curv; abel

theorem IsMetricOn.smooth_inv (hg : IsMetricOn g U) : Smooth U fun y => (g y)⁻¹ :=
  Smooth.inv hg.smooth hg.det_ne_zero

theorem IsMetricOn.mul_inv (hg : IsMetricOn g U) (hx : x ∈ U) : g x * (g x)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hg.det_ne_zero x hx))

theorem IsMetricOn.inv_mul (hg : IsMetricOn g U) (hx : x ∈ U) : (g x)⁻¹ * g x = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hg.det_ne_zero x hx))

theorem IsMetricOn.symm_apply (hg : IsMetricOn g U) (hx : x ∈ U) (a b : ι) :
    g x a b = g x b a := congrFun (congrFun (hg.symm x hx) b) a

theorem IsMetricOn.inv_transpose (hg : IsMetricOn g U) (hx : x ∈ U) :
    ((g x)⁻¹)ᵀ = (g x)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, hg.symm x hx]

theorem IsMetricOn.smooth_christoffel (hg : IsMetricOn g U) (a b c : ι) :
    ContDiffOn ℝ ∞ (christoffel g a b c) U := by
  unfold christoffel
  exact contDiffOn_const.mul (ContDiffOn.sum fun d _ => (hg.smooth_inv a d).mul
    (((smooth_pd hg.isOpen (hg.smooth c d) b).add (smooth_pd hg.isOpen (hg.smooth b d) c)).sub
      (smooth_pd hg.isOpen (hg.smooth b c) d)))

theorem IsMetricOn.smooth_conn (hg : IsMetricOn g U) (c : ι) : Smooth U (conn g c) :=
  fun a b => hg.smooth_christoffel a c b

theorem IsMetricOn.smooth_curv (hg : IsMetricOn g U) (c d : ι) : Smooth U (curv g c d) :=
  (((hg.smooth_conn d).deriv hg.isOpen c).sub ((hg.smooth_conn c).deriv hg.isOpen d)).add
    (((hg.smooth_conn c).mul (hg.smooth_conn d)).sub ((hg.smooth_conn d).mul (hg.smooth_conn c)))

theorem IsMetricOn.christoffel_symm (hg : IsMetricOn g U) (hx : x ∈ U) (a b c : ι) :
    christoffel g a b c x = christoffel g a c b x := by
  unfold christoffel
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [pd_congr hg.isOpen (fun y hy => hg.symm_apply hy b c) hx d]
  ring

theorem IsMetricOn.lower_christoffel (hg : IsMetricOn g U) (hx : x ∈ U) (a b c : ι) :
    ∑ e, g x a e * christoffel g e b c x =
      1 / 2 * (pd b (fun y => g y c a) x + pd c (fun y => g y b a) x -
        pd a (fun y => g y b c) x) := by
  unfold christoffel
  set v : ι → ℝ := fun d => pd b (fun y => g y c d) x + pd c (fun y => g y b d) x -
    pd d (fun y => g y b c) x with hv
  have h : ∑ e, g x a e * ∑ d, (g x)⁻¹ e d * v d = v a := by
    have : (g x *ᵥ ((g x)⁻¹ *ᵥ v)) a = v a := by
      rw [Matrix.mulVec_mulVec, hg.mul_inv hx, Matrix.one_mulVec]
    exact this
  calc ∑ e, g x a e * (1 / 2 * ∑ d, (g x)⁻¹ e d * v d)
      = 1 / 2 * ∑ e, g x a e * ∑ d, (g x)⁻¹ e d * v d := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ => by ring
    _ = 1 / 2 * v a := by rw [h]

theorem IsMetricOn.mpd_metric (hg : IsMetricOn g U) (hx : x ∈ U) (c : ι) :
    mpd c g x = g x * conn g c x + (conn g c x)ᵀ * g x := by
  ext a b
  have h1 : (g x * conn g c x) a b = ∑ e, g x a e * christoffel g e c b x := rfl
  have h2 : ((conn g c x)ᵀ * g x) a b = ∑ e, g x b e * christoffel g e c a x := by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun e _ => by
      rw [hg.symm_apply hx b e, mul_comm]; rfl
  rw [Matrix.add_apply, h1, h2, hg.lower_christoffel hx, hg.lower_christoffel hx,
    pd_congr hg.isOpen (fun y hy => hg.symm_apply hy b a) hx c]
  change pd c (fun y => g y a b) x = _
  ring

theorem IsMetricOn.mpd_inv (hg : IsMetricOn g U) (hx : x ∈ U) (c : ι) :
    mpd c (fun y => (g y)⁻¹) x =
      -(conn g c x * (g x)⁻¹) - (g x)⁻¹ * (conn g c x)ᵀ := by
  have h0 : mpd c g x * (g x)⁻¹ + g x * mpd c (fun y => (g y)⁻¹) x = 0 := by
    rw [← mpd_mul hg.isOpen hg.smooth hg.smooth_inv hx,
      mpd_congr hg.isOpen (fun y hy => hg.mul_inv hy) hx, mpd_const]
  have h1 := congrArg (fun A => (g x)⁻¹ * A) h0
  simp only [Matrix.mul_add, Matrix.mul_zero, ← Matrix.mul_assoc] at h1
  rw [hg.inv_mul hx, Matrix.one_mul, hg.mpd_metric hx, Matrix.mul_add, Matrix.add_mul,
    ← Matrix.mul_assoc, hg.inv_mul hx, Matrix.one_mul, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ (g x), hg.mul_inv hx, Matrix.mul_one] at h1
  rw [eq_neg_of_add_eq_zero_right h1]
  abel

theorem IsMetricOn.curv_mul_inv (hg : IsMetricOn g U) (hx : x ∈ U) (c d : ι) :
    curv g c d x * (g x)⁻¹ + (g x)⁻¹ * (curv g c d x)ᵀ = 0 := by
  have second : ∀ u v : ι, mpd u (mpd v fun y => (g y)⁻¹) x =
      -(mpd u (conn g v) x * (g x)⁻¹ + conn g v x * mpd u (fun y => (g y)⁻¹) x) -
        (mpd u (fun y => (g y)⁻¹) x * (conn g v x)ᵀ + (g x)⁻¹ * (mpd u (conn g v) x)ᵀ) := by
    intro u v
    have hA := (hg.smooth_conn v).mul hg.smooth_inv
    have hB := hg.smooth_inv.mul (hg.smooth_conn v).transpose
    have hz : Smooth U fun _ : ι → ℝ => (0 : Matrix ι ι ℝ) := fun _ _ => contDiffOn_const
    rw [mpd_congr hg.isOpen (N := fun y => (0 - conn g v y * (g y)⁻¹) - (g y)⁻¹ * (conn g v y)ᵀ)
      (fun y hy => by rw [hg.mpd_inv hy v, zero_sub]) hx u,
      mpd_sub hg.isOpen (hz.sub hA) hB hx, mpd_sub hg.isOpen hz hA hx, mpd_const,
      mpd_mul hg.isOpen (hg.smooth_conn v) hg.smooth_inv hx,
      mpd_mul hg.isOpen hg.smooth_inv (hg.smooth_conn v).transpose hx, mpd_transpose, zero_sub]
  have h := mpd_comm hg.isOpen hg.smooth_inv hx c d
  rw [second, second, hg.mpd_inv hx, hg.mpd_inv hx] at h
  rw [← sub_eq_zero] at h
  rw [← neg_eq_zero, ← h]
  simp only [curv, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_mul]
  noncomm_ring

theorem IsMetricOn.second_bianchi (hg : IsMetricOn g U) (hx : x ∈ U) (e c d : ι) :
    (mpd e (curv g c d) x + (conn g e x * curv g c d x - curv g c d x * conn g e x)) +
    (mpd c (curv g d e) x + (conn g c x * curv g d e x - curv g d e x * conn g c x)) +
    (mpd d (curv g e c) x + (conn g d x * curv g e c x - curv g e c x * conn g d x)) = 0 := by
  have expand : ∀ u v w : ι, mpd u (curv g v w) x =
      mpd u (mpd v (conn g w)) x - mpd u (mpd w (conn g v)) x +
        ((mpd u (conn g v) x * conn g w x + conn g v x * mpd u (conn g w) x) -
          (mpd u (conn g w) x * conn g v x + conn g w x * mpd u (conn g v) x)) := by
    intro u v w
    have a := hg.smooth_conn v
    have b := hg.smooth_conn w
    unfold curv
    rw [mpd_add hg.isOpen ((b.deriv hg.isOpen v).sub (a.deriv hg.isOpen w))
        ((a.mul b).sub (b.mul a)) hx,
      mpd_sub hg.isOpen (b.deriv hg.isOpen v) (a.deriv hg.isOpen w) hx,
      mpd_sub hg.isOpen (a.mul b) (b.mul a) hx, mpd_mul hg.isOpen a b hx,
      mpd_mul hg.isOpen b a hx]
  rw [expand, expand, expand, mpd_comm hg.isOpen (hg.smooth_conn d) hx c e,
    mpd_comm hg.isOpen (hg.smooth_conn e) hx d c, mpd_comm hg.isOpen (hg.smooth_conn c) hx e d]
  simp only [curv]
  noncomm_ring

def raisedCurv (g : (ι → ℝ) → Matrix ι ι ℝ) (c d : ι) (x : ι → ℝ) : Matrix ι ι ℝ :=
  curv g c d x * (g x)⁻¹

theorem IsMetricOn.smooth_raisedCurv (hg : IsMetricOn g U) (c d : ι) :
    Smooth U (raisedCurv g c d) := (hg.smooth_curv c d).mul hg.smooth_inv

theorem IsMetricOn.raisedCurv_transpose (hg : IsMetricOn g U) (hx : x ∈ U) (c d : ι) :
    (raisedCurv g c d x)ᵀ = -raisedCurv g c d x := by
  rw [raisedCurv, Matrix.transpose_mul, hg.inv_transpose hx]
  exact eq_neg_of_add_eq_zero_right (hg.curv_mul_inv hx c d)

theorem raisedCurv_swap (c d : ι) : raisedCurv g d c x = -raisedCurv g c d x := by
  rw [raisedCurv, raisedCurv, curv_antisymm c d, Matrix.neg_mul]

theorem IsMetricOn.raised_bianchi (hg : IsMetricOn g U) (hx : x ∈ U) (e c d : ι) :
    (mpd e (raisedCurv g c d) x + conn g e x * raisedCurv g c d x +
      raisedCurv g c d x * (conn g e x)ᵀ) +
    (mpd c (raisedCurv g d e) x + conn g c x * raisedCurv g d e x +
      raisedCurv g d e x * (conn g c x)ᵀ) +
    (mpd d (raisedCurv g e c) x + conn g d x * raisedCurv g e c x +
      raisedCurv g e c x * (conn g d x)ᵀ) = 0 := by
  have expand : ∀ u v w : ι, mpd u (raisedCurv g v w) x =
      mpd u (curv g v w) x * (g x)⁻¹ +
        curv g v w x * (-(conn g u x * (g x)⁻¹) - (g x)⁻¹ * (conn g u x)ᵀ) := by
    intro u v w
    unfold raisedCurv
    rw [mpd_mul hg.isOpen (hg.smooth_curv v w) hg.smooth_inv hx, hg.mpd_inv hx]
  have h := congrArg (fun A => A * (g x)⁻¹) (hg.second_bianchi hx e c d)
  simp only [Matrix.zero_mul] at h
  rw [expand, expand, expand, ← h]
  simp only [raisedCurv]
  noncomm_ring

theorem raise_ricci_apply (hg : IsMetricOn g U) (hx : x ∈ U) (d e : ι) :
    raise g (ricciMatrix g) x d e = ∑ a, raisedCurv g a e x a d := by
  have h1 : raise g (ricciMatrix g) x d e = ∑ b, (g x)⁻¹ d b * ∑ a, riemann g a b a e x := rfl
  have h2 : ∀ a, raisedCurv g a e x a d = ∑ b, riemann g a b a e x * (g x)⁻¹ b d := by
    intro a
    rw [raisedCurv, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun b _ => by rw [curv_apply]
  rw [h1, Finset.sum_congr rfl fun a _ => h2 a, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have : (g x)⁻¹ d b = (g x)⁻¹ b d := congrFun (congrFun (hg.inv_transpose hx) b) d
  rw [this, mul_comm]

theorem scalarCurvature_eq (hg : IsMetricOn g U) (hx : x ∈ U) :
    scalarCurvature g x = ∑ d, raise g (ricciMatrix g) x d d := by
  have h : ∀ d, raise g (ricciMatrix g) x d d = ∑ b, (g x)⁻¹ d b * ricci g b d x := fun _ => rfl
  rw [Finset.sum_congr rfl fun d _ => h d, scalarCurvature, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b _ => ?_
  have : (g x)⁻¹ d b = (g x)⁻¹ b d := congrFun (congrFun (hg.inv_transpose hx) b) d
  rw [this]

theorem IsMetricOn.smooth_raise_ricci (hg : IsMetricOn g U) :
    Smooth U (raise g (ricciMatrix g)) := by
  intro d e
  exact (ContDiffOn.sum fun a _ => hg.smooth_raisedCurv a e a d).congr
    fun y hy => raise_ricci_apply hg hy d e

theorem IsMetricOn.smooth_scalarCurvature (hg : IsMetricOn g U) :
    ContDiffOn ℝ ∞ (scalarCurvature g) U :=
  (ContDiffOn.sum fun d _ => hg.smooth_raise_ricci d d).congr
    fun _ hy => scalarCurvature_eq hg hy

theorem IsMetricOn.trace_curv (hg : IsMetricOn g U) (hx : x ∈ U) (c d : ι) :
    ∑ a, riemann g a a c d x = 0 := by
  have h1 : ∑ a, riemann g a a c d x = (raisedCurv g c d x * g x).trace := by
    rw [raisedCurv, Matrix.mul_assoc, hg.inv_mul hx, Matrix.mul_one, Matrix.trace]
    exact Finset.sum_congr rfl fun a _ => (curv_apply a a c d).symm
  have h2 : (raisedCurv g c d x * g x).trace = -(raisedCurv g c d x * g x).trace := by
    nth_rw 1 [← Matrix.trace_transpose]
    rw [Matrix.transpose_mul, hg.symm x hx, hg.raisedCurv_transpose hx, Matrix.mul_neg,
      Matrix.trace_neg, Matrix.trace_mul_comm]
  rw [h1]
  linarith

theorem IsMetricOn.first_bianchi (hg : IsMetricOn g U) (hx : x ∈ U) (a b c d : ι) :
    riemann g a b c d x + riemann g a c d b x + riemann g a d b c x = 0 := by
  have hs : ∀ i j k, christoffel g i j k x = christoffel g i k j x := fun i j k =>
    hg.christoffel_symm hx i j k
  have hd : ∀ u i j k, pd u (christoffel g i j k) x = pd u (christoffel g i k j) x :=
    fun u i j k => pd_congr hg.isOpen (fun y hy => hg.christoffel_symm hy i j k) hx u
  have hq : ∑ e, (christoffel g a c e x * christoffel g e d b x -
      christoffel g a d e x * christoffel g e c b x) +
      ∑ e, (christoffel g a d e x * christoffel g e b c x -
        christoffel g a b e x * christoffel g e d c x) +
      ∑ e, (christoffel g a b e x * christoffel g e c d x -
        christoffel g a c e x * christoffel g e b d x) = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [hs e d b, hs e c b, hs e d c]
    ring
  unfold riemann
  rw [hd c a d b, hd d a c b, hd b a d c]
  linarith

theorem IsMetricOn.ricci_symm (hg : IsMetricOn g U) (hx : x ∈ U) (b d : ι) :
    ricci g b d x = ricci g d b x := by
  have hanti : ∀ a, riemann g a d b a x = -riemann g a d a b x := fun a => by
    rw [← curv_apply, ← curv_apply, curv_antisymm a b, Matrix.neg_apply]
  have h : ∑ a, (riemann g a b a d x + riemann g a a d b x + riemann g a d b a x) = 0 :=
    Finset.sum_eq_zero fun a _ => hg.first_bianchi hx a b a d
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hg.trace_curv hx,
    Finset.sum_congr rfl fun a _ => hanti a, Finset.sum_neg_distrib] at h
  unfold ricci
  linarith

omit [DecidableEq ι] in
theorem sum_antisymm_symm (S : ι → ι → ℝ) (Γ : ι → ι → ℝ) (hS : ∀ a b, S b a = -S a b)
    (hΓ : ∀ a b, Γ a b = Γ b a) : ∑ a, ∑ b, S a b * Γ a b = 0 := by
  have h : ∑ a, ∑ b, S a b * Γ a b = -∑ a, ∑ b, S a b * Γ a b := by
    nth_rw 1 [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b _ => by rw [hS a b, hΓ b a]; ring
  linarith

theorem contracted_bianchi (hg : IsMetricOn g U) (hx : x ∈ U) (e : ι) :
    divergence g (ricciMatrix g) e x = 1 / 2 * pd e (scalarCurvature g) x := by
  set S : ι → ι → ι → ι → ℝ := fun c d a b => raisedCurv g c d x a b with hS
  set D : ι → ι → ι → ι → ι → ℝ := fun u c d a b => mpd u (raisedCurv g c d) x a b with hD
  set Γ : ι → ι → ι → ℝ := fun a b c => christoffel g a b c x with hΓ
  have S_swap : ∀ c d a b, S d c a b = -S c d a b := fun c d a b =>
    congrFun (congrFun (raisedCurv_swap (g := g) (x := x) c d) a) b
  have S_tr : ∀ c d a b, S c d b a = -S c d a b := fun c d a b =>
    congrFun (congrFun (hg.raisedCurv_transpose hx c d) a) b
  have D_swap : ∀ u c d a b, D u d c a b = -D u c d a b := by
    intro u c d a b
    have h : pd u (fun y => raisedCurv g d c y a b) x =
        pd u (fun y => (-1) * raisedCurv g c d y a b) x :=
      pd_congr hg.isOpen (fun y _ => by
        rw [raisedCurv_swap (g := g) (x := y) c d, Matrix.neg_apply]; ring) hx u
    change pd u (fun y => raisedCurv g d c y a b) x = -pd u (fun y => raisedCurv g c d y a b) x
    rw [h, pd_const_mul _ ((hg.smooth_raisedCurv c d).apply_differentiableAt hg.isOpen hx a b)]
    ring
  have D_tr : ∀ u c d a b, D u c d b a = -D u c d a b := by
    intro u c d a b
    have h : pd u (fun y => raisedCurv g c d y b a) x =
        pd u (fun y => (-1) * raisedCurv g c d y a b) x :=
      pd_congr hg.isOpen (fun y hy => by
        have := congrFun (congrFun (hg.raisedCurv_transpose hy c d) a) b
        rw [Matrix.transpose_apply, Matrix.neg_apply] at this
        rw [this]; ring) hx u
    change pd u (fun y => raisedCurv g c d y b a) x = -pd u (fun y => raisedCurv g c d y a b) x
    rw [h, pd_const_mul _ ((hg.smooth_raisedCurv c d).apply_differentiableAt hg.isOpen hx a b)]
    ring
  have Γ_symm : ∀ a b c, Γ a b c = Γ a c b := fun a b c => hg.christoffel_symm hx a b c
  have M_eq : ∀ d f, raise g (ricciMatrix g) x d f = ∑ a, S a f a d := fun d f =>
    raise_ricci_apply hg hx d f
  have dM_eq : ∀ u d f, pd u (fun y => raise g (ricciMatrix g) y d f) x = ∑ a, D u a f a d := by
    intro u d f
    rw [pd_congr hg.isOpen (fun y hy => raise_ricci_apply hg hy d f) hx u,
      pd_sum _ fun a _ => (hg.smooth_raisedCurv a f).apply_differentiableAt hg.isOpen hx a d]
    rfl
  have dR_eq : pd e (scalarCurvature g) x = ∑ d, ∑ a, D e a d a d := by
    rw [pd_congr hg.isOpen (fun y hy => scalarCurvature_eq hg hy) hx e,
      pd_sum _ fun d _ => hg.smooth_raise_ricci.apply_differentiableAt hg.isOpen hx d d]
    exact Finset.sum_congr rfl fun d _ => dM_eq e d d
  have cyc : ∀ c d,
      (D e c d c d + ∑ f, Γ c e f * S c d f d + ∑ f, S c d c f * Γ d e f) +
      (D c d e c d + ∑ f, Γ c c f * S d e f d + ∑ f, S d e c f * Γ d c f) +
      (D d e c c d + ∑ f, Γ c d f * S e c f d + ∑ f, S e c c f * Γ d d f) = 0 := fun c d =>
    congrFun (congrFun (hg.raised_bianchi hx e c d) c) d
  have total : ∑ c, ∑ d,
      ((D e c d c d + ∑ f, Γ c e f * S c d f d + ∑ f, S c d c f * Γ d e f) +
      (D c d e c d + ∑ f, Γ c c f * S d e f d + ∑ f, S d e c f * Γ d c f) +
      (D d e c c d + ∑ f, Γ c d f * S e c f d + ∑ f, S e c c f * Γ d d f)) = 0 :=
    Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => cyc c d
  simp only [Finset.sum_add_distrib] at total
  have t1 : ∑ c, ∑ d, D e c d c d = pd e (scalarCurvature g) x := by
    rw [dR_eq, Finset.sum_comm]
  have t2 : ∑ c, ∑ d, ∑ f, Γ c e f * S c d f d = ∑ d, ∑ f, Γ f d e * ∑ a, S a f a d := by
    calc ∑ c, ∑ d, ∑ f, Γ c e f * S c d f d
        = ∑ c, ∑ f, Γ c e f * ∑ d, S d c d f := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun d _ => by rw [S_swap d c, S_tr d c d f, neg_neg]
      _ = ∑ d, ∑ f, Γ f d e * ∑ a, S a f a d := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun f _ => by
            rw [Γ_symm f d e]
  have t3 : ∑ c, ∑ d, ∑ f, S c d c f * Γ d e f = ∑ d, ∑ f, Γ f d e * ∑ a, S a f a d := by
    calc ∑ c, ∑ d, ∑ f, S c d c f * Γ d e f
        = ∑ d, ∑ f, ∑ c, S c d c f * Γ d e f := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun d _ => Finset.sum_comm
      _ = ∑ d, ∑ f, Γ f d e * ∑ a, S a f a d := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun f _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by rw [Γ_symm f d e]; ring
  have t4 : ∑ c, ∑ d, D c d e c d =
      -∑ d, pd d (fun y => raise g (ricciMatrix g) y d e) x := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [dM_eq, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun d _ => by rw [D_tr c d e d c]
  have t5 : ∑ c, ∑ d, ∑ f, Γ c c f * S d e f d = -∑ d, ∑ f, Γ d d f * ∑ a, S a e a f := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun d _ => by rw [S_tr d e d f]; ring
  have t6 : ∑ c, ∑ d, ∑ f, S d e c f * Γ d c f = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun d _ =>
      sum_antisymm_symm (fun c f => S d e c f) (fun c f => Γ d c f)
        (fun a b => S_tr d e a b) (fun a b => Γ_symm d a b)
  have t7 : ∑ c, ∑ d, D d e c c d =
      -∑ d, pd d (fun y => raise g (ricciMatrix g) y d e) x := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [dM_eq, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun c _ => by rw [D_swap d c e c d]
  have t8 : ∑ c, ∑ d, ∑ f, Γ c d f * S e c f d = 0 := by
    refine Finset.sum_eq_zero fun c _ => ?_
    have := sum_antisymm_symm (fun d f => S e c f d) (fun d f => Γ c d f)
      (fun a b => S_tr e c b a) (fun a b => Γ_symm c a b)
    rw [← this]
    exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun f _ => mul_comm _ _
  have t9 : ∑ c, ∑ d, ∑ f, S e c c f * Γ d d f = -∑ d, ∑ f, Γ d d f * ∑ a, S a e a f := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun c _ => by rw [S_swap c e c f]; ring
  rw [t1, t2, t3, t4, t5, t6, t7, t8, t9] at total
  have goal_eq : divergence g (ricciMatrix g) e x =
      ∑ d, pd d (fun y => raise g (ricciMatrix g) y d e) x +
        ∑ d, ∑ f, Γ d d f * ∑ a, S a e a f - ∑ d, ∑ f, Γ f d e * ∑ a, S a f a d := by
    unfold divergence
    simp only [M_eq]
    rfl
  rw [goal_eq]
  linarith

theorem divergence_smul_metric (hg : IsMetricOn g U) (hx : x ∈ U) {f : (ι → ℝ) → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (e : ι) :
    divergence g (fun y => f y • g y) e x = pd e f x := by
  have hr : ∀ y ∈ U, ∀ d j, raise g (fun y => f y • g y) y d j = if d = j then f y else 0 := by
    intro y hy d j
    rw [raise, Matrix.mul_smul, hg.inv_mul hy, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
  have h1 : ∑ d, pd d (fun y => raise g (fun y => f y • g y) y d e) x = pd e f x := by
    rw [Finset.sum_eq_single e]
    · exact pd_congr hg.isOpen (fun y hy => by rw [hr y hy, ite_eq_left rfl]) hx e
    · intro d _ hde
      rw [pd_congr hg.isOpen (fun y hy => by rw [hr y hy, ite_eq_right hde]) hx d, pd_const]
    · simp
  have h2 : ∑ d, ∑ j, christoffel g d d j x * raise g (fun y => f y • g y) x j e =
      ∑ d, christoffel g d d e x * f x :=
    Finset.sum_congr rfl fun d _ => by simp [hr x hx]
  have h3 : ∑ d, ∑ j, christoffel g j d e x * raise g (fun y => f y • g y) x d j =
      ∑ d, christoffel g d d e x * f x :=
    Finset.sum_congr rfl fun d _ => by simp [hr x hx]
  rw [divergence, h1, h2, h3]
  ring

end Curvature

end PhysProof.CoordinateCurvature

assert_no_sorry PhysProof.CoordinateCurvature.contracted_bianchi
assert_pure_kernel PhysProof.CoordinateCurvature.contracted_bianchi
assert_no_sorry PhysProof.CoordinateCurvature.IsMetricOn.ricci_symm
assert_pure_kernel PhysProof.CoordinateCurvature.IsMetricOn.ricci_symm
assert_no_sorry PhysProof.CoordinateCurvature.divergence_smul_metric
assert_pure_kernel PhysProof.CoordinateCurvature.divergence_smul_metric
