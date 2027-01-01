import PhysProof.Physics.Gravity.ContractedBianchi

/-! Change of Coordinates — Under a smooth change of coordinates with invertible Jacobian, the Christoffel symbols of a metric change by the usual rule and the Ricci tensor changes like a tensor, so vacuum does not depend on the coordinates. -/

noncomputable section

open Set Filter Topology Matrix
open scoped ContDiff

namespace PhysProof.CoordinateCurvature

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def jacobian (f : (ι → ℝ) → ι → ℝ) (x : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun a b => pd b (fun y => f y a) x

def pullbackMetric (f : (ι → ℝ) → ι → ℝ) (g : (ι → ℝ) → Matrix ι ι ℝ) (x : ι → ℝ) :
    Matrix ι ι ℝ :=
  (jacobian f x)ᵀ * g (f x) * jacobian f x

structure IsCoordinateChange (f : (ι → ℝ) → ι → ℝ) (U V : Set (ι → ℝ)) : Prop where
  isOpen : IsOpen U
  smooth : ContDiffOn ℝ ∞ f U
  mapsTo : MapsTo f U V
  det_ne_zero : ∀ x ∈ U, (jacobian f x).det ≠ 0

variable {f : (ι → ℝ) → ι → ℝ} {g : (ι → ℝ) → Matrix ι ι ℝ} {U V : Set (ι → ℝ)} {x : ι → ℝ}
  {M : (ι → ℝ) → Matrix ι ι ℝ}

theorem pd_comp (hV : IsOpen V) (hf : IsCoordinateChange f U V) (hx : x ∈ U)
    {h : (ι → ℝ) → ℝ} (hh : ContDiffOn ℝ ∞ h V) (c : ι) :
    pd c (fun y => h (f y)) x = ∑ m, jacobian f x m c * pd m h (f x) := by
  have hdh : DifferentiableAt ℝ h (f x) := differentiableAt_of_smoothOn hV hh (hf.mapsTo hx)
  have hdf : DifferentiableAt ℝ f x :=
    (hf.smooth.contDiffAt (hf.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have hcomp : fderiv ℝ (fun y => h (f y)) x = (fderiv ℝ h (f x)).comp (fderiv ℝ f x) :=
    fderiv_comp x hdh hdf
  have hcol : fderiv ℝ f x (Pi.single c 1) =
      ∑ m, jacobian f x m c • (Pi.single m 1 : ι → ℝ) := by
    ext a
    have ha : fderiv ℝ f x (Pi.single c 1) a = jacobian f x a c := by
      have h1 : fderiv ℝ (fun y => f y a) x = (ContinuousLinearMap.proj a).comp (fderiv ℝ f x) :=
        ((hasFDerivAt_pi'.mp hdf.hasFDerivAt) a).fderiv
      change _ = fderiv ℝ (fun y => f y a) x (Pi.single c 1)
      rw [h1]; rfl
    rw [ha, Finset.sum_apply, Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      simp [Pi.single_eq_of_ne hb.symm]
    · simp
  rw [pd, hcomp]
  change fderiv ℝ h (f x) (fderiv ℝ f x (Pi.single c 1)) = _
  rw [hcol, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul, smul_eq_mul, pd]

theorem IsCoordinateChange.smooth_comp (hf : IsCoordinateChange f U V) (hM : Smooth V M) :
    Smooth U fun y => M (f y) :=
  fun a b => (hM a b).comp hf.smooth hf.mapsTo

theorem IsCoordinateChange.smooth_apply (hf : IsCoordinateChange f U V) (a : ι) :
    ContDiffOn ℝ ∞ (fun y => f y a) U :=
  contDiffOn_pi.mp hf.smooth a

theorem IsCoordinateChange.smooth_jacobian (hf : IsCoordinateChange f U V) :
    Smooth U (jacobian f) :=
  fun a b => smooth_pd hf.isOpen (hf.smooth_apply a) b

theorem mpd_comp (hV : IsOpen V) (hf : IsCoordinateChange f U V) (hx : x ∈ U)
    (hM : Smooth V M) (c : ι) :
    mpd c (fun y => M (f y)) x = ∑ m, jacobian f x m c • mpd m M (f x) := by
  ext a b
  rw [Matrix.sum_apply]
  exact pd_comp hV hf hx (hM a b) c

theorem IsCoordinateChange.mpd_jacobian_symm (hf : IsCoordinateChange f U V) (hx : x ∈ U)
    (a b c : ι) : mpd c (jacobian f) x a b = mpd b (jacobian f) x a c :=
  pd_comm hf.isOpen (hf.smooth_apply a) hx c b

theorem IsCoordinateChange.inv_mul (hf : IsCoordinateChange f U V) (hx : x ∈ U) :
    (jacobian f x)⁻¹ * jacobian f x = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hf.det_ne_zero x hx))

theorem IsCoordinateChange.mul_inv (hf : IsCoordinateChange f U V) (hx : x ∈ U) :
    jacobian f x * (jacobian f x)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hf.det_ne_zero x hx))

theorem IsMetricOn.pullback (hg : IsMetricOn g V) (hf : IsCoordinateChange f U V) :
    IsMetricOn (pullbackMetric f g) U where
  isOpen := hf.isOpen
  smooth := (hf.smooth_jacobian.transpose.mul (hf.smooth_comp hg.smooth)).mul hf.smooth_jacobian
  symm x hx := by
    rw [pullbackMetric, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hg.symm _ (hf.mapsTo hx), Matrix.mul_assoc]
  det_ne_zero x hx := by
    rw [pullbackMetric, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero (hf.det_ne_zero x hx) (hg.det_ne_zero _ (hf.mapsTo hx)))
      (hf.det_ne_zero x hx)

theorem IsMetricOn.conn_unique (hg : IsMetricOn g U) (hx : x ∈ U) (K : ι → Matrix ι ι ℝ)
    (hK : ∀ c, mpd c g x = g x * K c + (K c)ᵀ * g x) (hs : ∀ a b c, K c a b = K b a c) (c : ι) :
    conn g c x = K c := by
  have hL : ∀ a b c, (g x * K c) a b = (g x * K b) a c := fun a b c => by
    simp only [Matrix.mul_apply, hs _ b c]
  have hm : ∀ a b c, pd c (fun y => g y a b) x = (g x * K c) a b + (g x * K c) b a := by
    intro a b c
    have h := congrFun (congrFun (hK c) a) b
    have ht : ((K c)ᵀ * g x) a b = (g x * K c) b a := by
      rw [← Matrix.transpose_apply (g x * K c), Matrix.transpose_mul, hg.symm x hx]
    rw [Matrix.add_apply, ht] at h
    exact h
  have h : g x * conn g c x = g x * K c := by
    ext a b
    have h1 : (g x * conn g c x) a b = ∑ e, g x a e * christoffel g e c b x := rfl
    rw [h1, hg.lower_christoffel hx, hm, hm, hm, hL b a c, hL c a b, hL a b c]
    ring
  calc conn g c x = ((g x)⁻¹ * g x) * conn g c x := by rw [hg.inv_mul hx, Matrix.one_mul]
    _ = ((g x)⁻¹ * g x) * K c := by rw [Matrix.mul_assoc, h, Matrix.mul_assoc]
    _ = K c := by rw [hg.inv_mul hx, Matrix.one_mul]

def pulledConn (f : (ι → ℝ) → ι → ℝ) (g : (ι → ℝ) → Matrix ι ι ℝ) (c : ι) (x : ι → ℝ) :
    Matrix ι ι ℝ :=
  ∑ m, jacobian f x m c • conn g m (f x)

theorem conn_pullback (hg : IsMetricOn g V) (hf : IsCoordinateChange f U V) (hx : x ∈ U)
    (c : ι) :
    conn (pullbackMetric f g) c x =
      (jacobian f x)⁻¹ * (pulledConn f g c x * jacobian f x + mpd c (jacobian f) x) := by
  have hfx := hf.mapsTo hx
  have hJ := hf.smooth_jacobian
  have hG := hf.smooth_comp hg.smooth
  refine (hg.pullback hf).conn_unique hx (fun c => (jacobian f x)⁻¹ *
    (pulledConn f g c x * jacobian f x + mpd c (jacobian f) x)) (fun c => ?_) (fun a b c => ?_) c
  · have hmetric : mpd c (fun y => g (f y)) x =
        g (f x) * pulledConn f g c x + (pulledConn f g c x)ᵀ * g (f x) := by
      rw [mpd_comp hg.isOpen hf hx hg.smooth, pulledConn, Matrix.transpose_sum, Matrix.mul_sum,
        Matrix.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hg.mpd_metric hfx, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_add]
    have hd : mpd c (pullbackMetric f g) x =
        ((mpd c (jacobian f) x)ᵀ * g (f x) + (jacobian f x)ᵀ * mpd c (fun y => g (f y)) x) *
          jacobian f x + (jacobian f x)ᵀ * g (f x) * mpd c (jacobian f) x := by
      change mpd c (fun y => ((jacobian f y)ᵀ * g (f y)) * jacobian f y) x = _
      rw [mpd_mul hf.isOpen (hJ.transpose.mul hG) hJ hx, mpd_mul hf.isOpen hJ.transpose hG hx,
        mpd_transpose]
    have hcancel : ∀ N : Matrix ι ι ℝ, jacobian f x * ((jacobian f x)⁻¹ * N) = N := fun N => by
      rw [← Matrix.mul_assoc, hf.mul_inv hx, Matrix.one_mul]
    have hleft : pullbackMetric f g x * ((jacobian f x)⁻¹ *
        (pulledConn f g c x * jacobian f x + mpd c (jacobian f) x)) =
        (jacobian f x)ᵀ * g (f x) *
          (pulledConn f g c x * jacobian f x + mpd c (jacobian f) x) := by
      rw [pullbackMetric, Matrix.mul_assoc _ (jacobian f x), hcancel]
    have hright : ((jacobian f x)⁻¹ *
        (pulledConn f g c x * jacobian f x + mpd c (jacobian f) x))ᵀ * pullbackMetric f g x =
        (pulledConn f g c x * jacobian f x + mpd c (jacobian f) x)ᵀ *
          (g (f x) * jacobian f x) := by
      rw [← (hg.pullback hf).symm x hx, ← Matrix.transpose_mul, hleft, Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_transpose, hg.symm _ hfx]
    rw [hleft, hright, hd, hmetric, Matrix.transpose_add, Matrix.transpose_mul]
    noncomm_ring
  · have hsym : ∀ i, (pulledConn f g c x * jacobian f x + mpd c (jacobian f) x) i b =
        (pulledConn f g b x * jacobian f x + mpd b (jacobian f) x) i c := by
      intro i
      have hsum : ∀ b c, (pulledConn f g c x * jacobian f x) i b =
          ∑ e, ∑ m, jacobian f x m c * christoffel g i m e (f x) * jacobian f x e b := by
        intro b c
        simp only [Matrix.mul_apply, pulledConn, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          Finset.sum_mul]
        rfl
      rw [Matrix.add_apply, Matrix.add_apply, hf.mpd_jacobian_symm hx, hsum, hsum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun e _ => ?_
      rw [hg.christoffel_symm hfx i m e]
      ring
    simp only [Matrix.mul_apply (M := (jacobian f x)⁻¹), hsym]

theorem mpd_jacobian (hg : IsMetricOn g V) (hf : IsCoordinateChange f U V) (hx : x ∈ U) (c : ι) :
    mpd c (jacobian f) x =
      jacobian f x * conn (pullbackMetric f g) c x - pulledConn f g c x * jacobian f x := by
  rw [conn_pullback hg hf hx, ← Matrix.mul_assoc, hf.mul_inv hx, Matrix.one_mul, add_sub_cancel_left]

theorem IsCoordinateChange.smooth_pulledConn (hg : IsMetricOn g V) (hf : IsCoordinateChange f U V)
    (c : ι) : Smooth U (pulledConn f g c) := by
  intro a b
  simp only [pulledConn, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact ContDiffOn.sum fun m _ =>
    (hf.smooth_jacobian m c).mul (hf.smooth_comp (hg.smooth_conn m) a b)

def pulledCurv (f : (ι → ℝ) → ι → ℝ) (g : (ι → ℝ) → Matrix ι ι ℝ) (c d : ι) (x : ι → ℝ) :
    Matrix ι ι ℝ :=
  ∑ n, ∑ m, (jacobian f x n c * jacobian f x m d) • curv g n m (f x)

theorem mpd_pulledConn (hg : IsMetricOn g V) (hf : IsCoordinateChange f U V) (hx : x ∈ U)
    (c d : ι) :
    mpd c (pulledConn f g d) x = ∑ m, mpd c (jacobian f) x m d • conn g m (f x) +
      ∑ n, ∑ m, (jacobian f x n c * jacobian f x m d) • mpd n (conn g m) (f x) := by
  ext a b
  have h1 : mpd c (pulledConn f g d) x a b =
      pd c (fun y => ∑ m, jacobian f y m d * conn g m (f y) a b) x := by
    change pd c (fun y => pulledConn f g d y a b) x = _
    simp only [pulledConn, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hJ := fun m => hf.smooth_jacobian.apply_differentiableAt hf.isOpen hx m d
  have hC := fun m =>
    (hf.smooth_comp (hg.smooth_conn m)).apply_differentiableAt hf.isOpen hx a b
  have h2 := pd_sum (F := fun m y => jacobian f y m d * conn g m (f y) a b) Finset.univ
    (fun m _ => (hJ m).mul (hC m)) c
  rw [h1, h2, Finset.sum_comm (γ := ι)]
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [pd_mul (hJ m) (hC m), pd_comp hg.isOpen hf hx (hg.smooth_conn m a b), Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  change _ = _ * pd n (fun y => conn g m y a b) (f x)
  ring

theorem curv_pulledConn (hg : IsMetricOn g V) (hf : IsCoordinateChange f U V) (hx : x ∈ U)
    (c d : ι) :
    mpd c (pulledConn f g d) x - mpd d (pulledConn f g c) x +
      (pulledConn f g c x * pulledConn f g d x - pulledConn f g d x * pulledConn f g c x) =
      pulledCurv f g c d x := by
  have hs : ∑ m, mpd c (jacobian f) x m d • conn g m (f x) =
      ∑ m, mpd d (jacobian f) x m c • conn g m (f x) :=
    Finset.sum_congr rfl fun m _ => by rw [hf.mpd_jacobian_symm hx]
  have hprod : ∀ c d, pulledConn f g c x * pulledConn f g d x = ∑ n, ∑ m,
      (jacobian f x n c * jacobian f x m d) • (conn g n (f x) * conn g m (f x)) := by
    intro c d
    simp only [pulledConn, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
    rw [mul_comm]
  have hswap : ∀ F : ι → ι → Matrix ι ι ℝ,
      ∑ n, ∑ m, (jacobian f x n d * jacobian f x m c) • F n m =
        ∑ n, ∑ m, (jacobian f x n c * jacobian f x m d) • F m n := by
    intro F
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => by rw [mul_comm]
  rw [mpd_pulledConn hg hf hx, mpd_pulledConn hg hf hx, hs, hprod c d, hprod d c,
    hswap fun n m => mpd n (conn g m) (f x), hswap fun n m => conn g n (f x) * conn g m (f x),
    pulledCurv, add_sub_add_left_eq_sub]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← smul_sub, ← smul_add]
  rfl

theorem curv_pullback (hg : IsMetricOn g V) (hf : IsCoordinateChange f U V) (hx : x ∈ U)
    (c d : ι) :
    curv (pullbackMetric f g) c d x =
      (jacobian f x)⁻¹ * pulledCurv f g c d x * jacobian f x := by
  have hJ := hf.smooth_jacobian
  have hK := (hg.pullback hf).smooth_conn
  have hA := IsCoordinateChange.smooth_pulledConn hg hf
  have second : ∀ u v, mpd u (mpd v (jacobian f)) x =
      (mpd u (jacobian f) x * conn (pullbackMetric f g) v x +
        jacobian f x * mpd u (conn (pullbackMetric f g) v) x) -
      (mpd u (pulledConn f g v) x * jacobian f x +
        pulledConn f g v x * mpd u (jacobian f) x) := by
    intro u v
    rw [mpd_congr hf.isOpen (fun y hy => mpd_jacobian hg hf hy v) hx u,
      mpd_sub hf.isOpen (hJ.mul (hK v)) ((hA v).mul hJ) hx, mpd_mul hf.isOpen hJ (hK v) hx,
      mpd_mul hf.isOpen (hA v) hJ hx]
  have hcomm := mpd_comm hf.isOpen hJ hx c d
  rw [second c d, second d c, mpd_jacobian hg hf hx c, mpd_jacobian hg hf hx d] at hcomm
  have h : jacobian f x * curv (pullbackMetric f g) c d x =
      pulledCurv f g c d x * jacobian f x := by
    rw [← curv_pulledConn hg hf hx, curv, ← sub_eq_zero]
    rw [← sub_eq_zero] at hcomm
    rw [← hcomm]
    noncomm_ring
  rw [Matrix.mul_assoc, ← h, ← Matrix.mul_assoc, hf.inv_mul hx, Matrix.one_mul]

theorem ricciMatrix_pullback (hg : IsMetricOn g V) (hf : IsCoordinateChange f U V) (hx : x ∈ U) :
    ricciMatrix (pullbackMetric f g) x =
      (jacobian f x)ᵀ * ricciMatrix g (f x) * jacobian f x := by
  ext b d
  have hdelta : ∀ p n, ∑ a, (jacobian f x)⁻¹ a p * jacobian f x n a = if n = p then 1 else 0 := by
    intro p n
    have h := congrFun (congrFun (hf.mul_inv hx) n) p
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    rw [← h]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hleft : ricciMatrix (pullbackMetric f g) x b d =
      ∑ a, ∑ q, ∑ p, ∑ n, ∑ m, (jacobian f x)⁻¹ a p * jacobian f x n a *
        (jacobian f x m d * curv g n m (f x) p q * jacobian f x q b) := by
    change ∑ a, riemann (pullbackMetric f g) a b a d x = _
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← curv_apply, curv_pullback hg hf hx, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [pulledCurv, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => by ring
  have hright : ((jacobian f x)ᵀ * ricciMatrix g (f x) * jacobian f x) b d =
      ∑ q, ∑ p, ∑ m, jacobian f x m d * curv g p m (f x) p q * jacobian f x q b := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    change jacobian f x q b * (∑ a, riemann g a q a m (f x)) * jacobian f x m d = _
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← curv_apply]
    ring
  rw [hleft, hright, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← Finset.mul_sum]
  simp only [hdelta, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem ricciMatrix_pullback_eq_zero_iff (hg : IsMetricOn g V) (hf : IsCoordinateChange f U V)
    (hx : x ∈ U) :
    ricciMatrix (pullbackMetric f g) x = 0 ↔ ricciMatrix g (f x) = 0 := by
  rw [ricciMatrix_pullback hg hf hx]
  refine ⟨fun h => ?_, fun h => by rw [h, Matrix.mul_zero, Matrix.zero_mul]⟩
  have ht : ((jacobian f x)⁻¹)ᵀ * (jacobian f x)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hf.mul_inv hx, Matrix.transpose_one]
  calc ricciMatrix g (f x) = (((jacobian f x)⁻¹)ᵀ * (jacobian f x)ᵀ) * ricciMatrix g (f x) *
        (jacobian f x * (jacobian f x)⁻¹) := by rw [ht, hf.mul_inv hx, Matrix.one_mul, Matrix.mul_one]
    _ = ((jacobian f x)⁻¹)ᵀ * ((jacobian f x)ᵀ * ricciMatrix g (f x) * jacobian f x) *
        (jacobian f x)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [h, Matrix.mul_zero, Matrix.zero_mul]

end PhysProof.CoordinateCurvature

end
