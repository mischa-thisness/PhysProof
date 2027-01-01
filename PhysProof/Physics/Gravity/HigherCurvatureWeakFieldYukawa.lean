import PhysProof.Physics.Gravity.ChainObservationalEquivalence

/-! Higher-Curvature Weak-Field Yukawa — Linearizes smooth quadratic f(R) families around flat space, derives range √(3α) and strength 1/3 on static Yukawa families, and maps strength-1/3 Eöt-Wash bounds; Λ = 0 exterior only, no raw fit. -/

noncomputable section

open Set Filter Topology Matrix
open PhysProof
open PhysProof.CoordinateCurvature
open PhysProof.EinsteinFromClausius
open PhysProof.LinearizedGravitationalWaves
open PhysProof.ChainObservationalEquivalence
open scoped ContDiff

namespace PhysProof.HigherCurvatureWeakFieldYukawa

section Definitions

def flatTrace (A : StressField) (x : Coordinates) : ℝ :=
  ∑ a : Fin 4, ∑ b : Fin 4, CurvedNullToTensor.minkowskiMat a b * A x a b

def linQuadraticFR (h : MetricField) (a b : Fin 4) (x : Coordinates) : ℝ :=
  flatDalembertian (linScalarCurvature h) x * CurvedNullToTensor.minkowskiMat a b -
    pd a (pd b (linScalarCurvature h)) x

def linHigherCurvatureOp (α : ℝ) (h : MetricField) (a b : Fin 4) (x : Coordinates) : ℝ :=
  linEinstein h a b x + α * linQuadraticFR h a b x

def spatialLaplacian (f : Coordinates → ℝ) (x : Coordinates) : ℝ :=
  pd 1 (pd 1 f) x + pd 2 (pd 2 f) x + pd 3 (pd 3 f) x

def spatialRadius (x : Coordinates) : ℝ :=
  Real.sqrt (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)

def exteriorDomain : Set Coordinates :=
  {x | 0 < x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2}

def staticIsotropicPerturbation (Φ Ψ : Coordinates → ℝ) : MetricField :=
  fun x => Matrix.diagonal ![-2 * Φ x, -2 * Ψ x, -2 * Ψ x, -2 * Ψ x]

def yukawaRange (α : ℝ) : ℝ :=
  Real.sqrt (3 * α)

def staticYukawaProfile (c b lam r : ℝ) : ℝ :=
  -(c + b * Real.exp (-(r / lam))) / r

def staticSphericalYukawaPerturbation (cPhi cPsi bPhi bPsi lam : ℝ) : MetricField :=
  staticIsotropicPerturbation
    (fun x => staticYukawaProfile cPhi bPhi lam (spatialRadius x))
    (fun x => staticYukawaProfile cPsi bPsi lam (spatialRadius x))

def eotWash2020LambdaStrengthOne : ℝ :=
  386 / 10000000

def eotWash2020LambdaTwoSidedOneThirdGrid : ℝ :=
  56 / 1000000

def eotWash2020LambdaPosOneThirdGrid : ℝ :=
  63 / 1000000

end Definitions

section Statements

private theorem pd_eq_fderiv_prod {W : Set (ℝ × Coordinates)} (hW : IsOpen W)
    {F : ℝ × Coordinates → ℝ} (hF : ContDiffOn ℝ ∞ F W)
    {ε : ℝ} {x : Coordinates} (hp : (ε, x) ∈ W) (c : Fin 4) :
    pd c (fun y => F (ε, y)) x = fderiv ℝ F (ε, x) (0, Pi.single c 1) := by
  have hF_at : HasFDerivAt F (fderiv ℝ F (ε, x)) (ε, x) :=
    ((hF.contDiffAt (hW.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hι : HasFDerivAt (fun y : Coordinates => (ε, y))
      ((0 : Coordinates →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Coordinates)) x :=
    (hasFDerivAt_const ε x).prodMk (hasFDerivAt_id x)
  have hcomp := hF_at.comp x hι
  change fderiv ℝ (F ∘ Prod.mk ε) x (Pi.single c 1) = _
  rw [hcomp.fderiv]
  rfl

private theorem contDiffOn_prod_pd {W : Set (ℝ × Coordinates)} (hW : IsOpen W)
    {F : ℝ × Coordinates → ℝ} (hF : ContDiffOn ℝ ∞ F W) (c : Fin 4) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Coordinates => pd c (fun y => F (p.1, y)) p.2) W := by
  have hfd : ContDiffOn ℝ ∞ (fun p : ℝ × Coordinates => fderiv ℝ F p (0, Pi.single c 1)) W :=
    (hF.fderiv_of_isOpen hW (by simp)).clm_apply contDiffOn_const
  exact hfd.congr fun p hp => pd_eq_fderiv_prod hW hF hp c

private theorem hasDerivAt_prod_zero {W : Set (ℝ × Coordinates)} (hW : IsOpen W)
    {F : ℝ × Coordinates → ℝ} (hF : ContDiffOn ℝ ∞ F W)
    {x : Coordinates} (hx : (0, x) ∈ W) :
    HasDerivAt (fun ε => F (ε, x)) (fderiv ℝ F (0, x) (1, 0)) 0 := by
  have hF_at : HasFDerivAt F (fderiv ℝ F (0, x)) (0, x) :=
    ((hF.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hγ : HasDerivAt (fun ε : ℝ => (ε, x)) ((1 : ℝ), (0 : Coordinates)) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) x)
  exact hF_at.comp_hasDerivAt 0 hγ

private theorem hasDerivAt_prod_pd {r : ℝ} (hr : 0 < r) {V : Set Coordinates} (hV : IsOpen V)
    {F : ℝ × Coordinates → ℝ} (hF : ContDiffOn ℝ ∞ F (Ioo (-r) r ×ˢ V))
    {dF : Coordinates → ℝ} (hdF : ∀ y ∈ V, HasDerivAt (fun ε => F (ε, y)) (dF y) 0)
    {x : Coordinates} (hx : x ∈ V) (c : Fin 4) :
    HasDerivAt (fun ε => pd c (fun y => F (ε, y)) x) (pd c dF x) 0 := by
  have hW : IsOpen (Ioo (-r) r ×ˢ V) := isOpen_Ioo.prod hV
  have h0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr hr, hr⟩
  have hxW : (0, x) ∈ Ioo (-r) r ×ˢ V := ⟨h0, hx⟩
  let v : ℝ × Coordinates := (0, Pi.single c 1)
  let u : ℝ × Coordinates := (1, 0)
  let G : ℝ × Coordinates → ℝ := fun p => fderiv ℝ F p v
  let H : ℝ × Coordinates → ℝ := fun p => fderiv ℝ F p u
  have hG : ContDiffOn ℝ ∞ G (Ioo (-r) r ×ˢ V) :=
    (hF.fderiv_of_isOpen hW (by simp)).clm_apply contDiffOn_const
  have hH : ContDiffOn ℝ ∞ H (Ioo (-r) r ×ˢ V) :=
    (hF.fderiv_of_isOpen hW (by simp)).clm_apply contDiffOn_const
  have hG_deriv : HasDerivAt (fun ε => G (ε, x)) (fderiv ℝ G (0, x) u) 0 :=
    hasDerivAt_prod_zero hW hG hxW
  have hEv : (fun ε => pd c (fun y => F (ε, y)) x) =ᶠ[𝓝 (0 : ℝ)] fun ε => G (ε, x) := by
    filter_upwards [isOpen_Ioo.mem_nhds h0] with ε hε
    exact pd_eq_fderiv_prod hW hF ⟨hε, hx⟩ c
  have hstep : HasDerivAt (fun ε => pd c (fun y => F (ε, y)) x) (fderiv ℝ G (0, x) u) 0 :=
    hG_deriv.congr_of_eventuallyEq hEv
  have hat : ContDiffAt ℝ ∞ F (0, x) := hF.contDiffAt (hW.mem_nhds hxW)
  have hdfd : DifferentiableAt ℝ (fderiv ℝ F) (0, x) :=
    (hat.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hGu : fderiv ℝ G (0, x) u = fderiv ℝ (fderiv ℝ F) (0, x) u v := by
    change fderiv ℝ (fun p => fderiv ℝ F p v) (0, x) u = _
    rw [fderiv_clm_apply hdfd (differentiableAt_const _)]
    simp
  have hHv : fderiv ℝ H (0, x) v = fderiv ℝ (fderiv ℝ F) (0, x) v u := by
    change fderiv ℝ (fun p => fderiv ℝ F p u) (0, x) v = _
    rw [fderiv_clm_apply hdfd (differentiableAt_const _)]
    simp
  have hdF_eq : ∀ y ∈ V, dF y = H (0, y) := fun y hy =>
    (hdF y hy).unique (hasDerivAt_prod_zero hW hF ⟨h0, hy⟩)
  have hpd_dF : pd c dF x = fderiv ℝ H (0, x) v := by
    rw [pd_congr hV hdF_eq hx c]
    exact pd_eq_fderiv_prod hW hH hxW c
  have hsymm : fderiv ℝ (fderiv ℝ F) (0, x) u v = fderiv ℝ (fderiv ℝ F) (0, x) v u :=
    (hat.isSymmSndFDerivAt (by simp)).eq u v
  rw [hpd_dF, hHv, ← hsymm, ← hGu]
  exact hstep

private theorem contDiffOn_prod_det {W : Set (ℝ × Coordinates)}
    {M : ℝ × Coordinates → Matrix (Fin 4) (Fin 4) ℝ}
    (hM : ∀ a b : Fin 4, ContDiffOn ℝ ∞ (fun p => M p a b) W) :
    ContDiffOn ℝ ∞ (fun p => (M p).det) W := by
  simp only [Matrix.det_apply']
  exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun i _ => hM (σ i) i)

private theorem contDiffOn_prod_inv {W : Set (ℝ × Coordinates)}
    {M : ℝ × Coordinates → Matrix (Fin 4) (Fin 4) ℝ}
    (hM : ∀ a b : Fin 4, ContDiffOn ℝ ∞ (fun p => M p a b) W)
    (hdet : ∀ p ∈ W, (M p).det ≠ 0) (a b : Fin 4) :
    ContDiffOn ℝ ∞ (fun p => (M p)⁻¹ a b) W := by
  have hadj : ContDiffOn ℝ ∞ (fun p => (M p).adjugate a b) W := by
    simp only [Matrix.adjugate_apply]
    refine contDiffOn_prod_det (M := fun p => (M p).updateRow b (Pi.single a 1)) fun i j => ?_
    by_cases hib : i = b
    · subst hib
      simp only [Matrix.updateRow_self]
      exact contDiffOn_const
    · simp only [Matrix.updateRow_ne hib]
      exact hM i j
  refine (((contDiffOn_prod_det hM).inv hdet).mul hadj).congr fun p _ => ?_
  change (M p)⁻¹ a b = ((M p).det)⁻¹ * (M p).adjugate a b
  rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]

private theorem family_christoffel_linearization
    {r : ℝ} (hr : 0 < r) {V : Set Coordinates} (hV : IsOpen V)
    {gFam : ℝ → MetricField} {h : MetricField}
    (hg0 : ∀ y ∈ V, gFam 0 y = CurvedNullToTensor.minkowskiMat)
    (hg_smooth : ∀ a b : Fin 4,
      ContDiffOn ℝ ∞ (fun p : ℝ × Coordinates => gFam p.1 p.2 a b) (Ioo (-r) r ×ˢ V))
    (hdet : ∀ p ∈ Ioo (-r) r ×ˢ V, (gFam p.1 p.2).det ≠ 0)
    (hg_deriv : ∀ y ∈ V, ∀ a b : Fin 4, HasDerivAt (fun ε => gFam ε y a b) (h y a b) 0) :
    (∀ i j k : Fin 4,
      ContDiffOn ℝ ∞ (fun p : ℝ × Coordinates => christoffel (gFam p.1) i j k p.2)
        (Ioo (-r) r ×ˢ V)) ∧
    (∀ y ∈ V, ∀ i j k : Fin 4, christoffel (gFam 0) i j k y = 0) ∧
    (∀ y ∈ V, ∀ i j k : Fin 4,
      HasDerivAt (fun ε => christoffel (gFam ε) i j k y) (linChristoffel h i j k y) 0) := by
  have hW : IsOpen (Ioo (-r) r ×ˢ V) := isOpen_Ioo.prod hV
  have h0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr hr, hr⟩
  have hinv_sm : ∀ i j : Fin 4,
      ContDiffOn ℝ ∞ (fun p : ℝ × Coordinates => (gFam p.1 p.2)⁻¹ i j) (Ioo (-r) r ×ˢ V) :=
    fun i j => contDiffOn_prod_inv (M := fun p => gFam p.1 p.2) hg_smooth hdet i j
  have hinv0 : ∀ y ∈ V, ∀ i j : Fin 4, (gFam 0 y)⁻¹ i j = CurvedNullToTensor.minkowskiMat i j :=
    fun y hy i j => by rw [hg0 y hy, minkowskiMat_inv_four]
  have hpd_sm : ∀ c i j : Fin 4,
      ContDiffOn ℝ ∞ (fun p : ℝ × Coordinates => pd c (fun y => gFam p.1 y i j) p.2)
        (Ioo (-r) r ×ˢ V) :=
    fun c i j => contDiffOn_prod_pd hW (hg_smooth i j) c
  have hpd0 : ∀ y ∈ V, ∀ c i j : Fin 4, pd c (fun z => gFam 0 z i j) y = 0 :=
    fun y hy c i j => by
      rw [pd_congr hV (fun z hz => by rw [hg0 z hz]) hy c, pd_const]
  have hpd_deriv : ∀ y ∈ V, ∀ c i j : Fin 4,
      HasDerivAt (fun ε => pd c (fun z => gFam ε z i j) y) (pd c (fun z => h z i j) y) 0 :=
    fun y hy c i j =>
      hasDerivAt_prod_pd hr hV (hg_smooth i j) (fun z hz => hg_deriv z hz i j) hy c
  refine ⟨?_, ?_, ?_⟩
  · intro i j k
    unfold christoffel
    exact contDiffOn_const.mul (ContDiffOn.sum fun d _ => (hinv_sm i d).mul
      (((hpd_sm j k d).add (hpd_sm k j d)).sub (hpd_sm d j k)))
  · intro y hy i j k
    unfold christoffel
    simp [hpd0 y hy]
  · intro y hy i j k
    unfold christoffel linChristoffel metricDerivComb
    refine HasDerivAt.const_mul (1 / 2) ?_
    refine HasDerivAt.fun_sum fun d _ => ?_
    have hcomb0 :
        pd j (fun z => gFam 0 z k d) y + pd k (fun z => gFam 0 z j d) y -
          pd d (fun z => gFam 0 z j k) y = 0 := by
      simp [hpd0 y hy]
    have hcomb_d := ((hpd_deriv y hy j k d).fun_add (hpd_deriv y hy k j d)).fun_sub
      (hpd_deriv y hy d j k)
    have hmul := (hasDerivAt_prod_zero hW (hinv_sm i d) ⟨h0, hy⟩).fun_mul hcomb_d
    simpa only [hcomb0, hinv0 y hy, mul_zero, zero_add] using hmul

private theorem family_riemann_linearization
    {r : ℝ} (hr : 0 < r) {V : Set Coordinates} (hV : IsOpen V)
    {gFam : ℝ → MetricField} {h : MetricField}
    (hg0 : ∀ y ∈ V, gFam 0 y = CurvedNullToTensor.minkowskiMat)
    (hg_smooth : ∀ a b : Fin 4,
      ContDiffOn ℝ ∞ (fun p : ℝ × Coordinates => gFam p.1 p.2 a b) (Ioo (-r) r ×ˢ V))
    (hdet : ∀ p ∈ Ioo (-r) r ×ˢ V, (gFam p.1 p.2).det ≠ 0)
    (hg_deriv : ∀ y ∈ V, ∀ a b : Fin 4, HasDerivAt (fun ε => gFam ε y a b) (h y a b) 0) :
    (∀ i j k l : Fin 4,
      ContDiffOn ℝ ∞ (fun p : ℝ × Coordinates => riemann (gFam p.1) i j k l p.2)
        (Ioo (-r) r ×ˢ V)) ∧
    (∀ y ∈ V, ∀ i j k l : Fin 4, riemann (gFam 0) i j k l y = 0) ∧
    (∀ y ∈ V, ∀ i j k l : Fin 4,
      HasDerivAt (fun ε => riemann (gFam ε) i j k l y) (linRiemann h i j k l y) 0) := by
  have hW : IsOpen (Ioo (-r) r ×ˢ V) := isOpen_Ioo.prod hV
  obtain ⟨hΓ_sm, hΓ0, hΓ_deriv⟩ :=
    family_christoffel_linearization hr hV hg0 hg_smooth hdet hg_deriv
  refine ⟨?_, ?_, ?_⟩
  · intro i j k l
    unfold riemann
    exact ((contDiffOn_prod_pd hW (hΓ_sm i l j) k).sub
      (contDiffOn_prod_pd hW (hΓ_sm i k j) l)).add
      (ContDiffOn.sum fun e _ => ((hΓ_sm i k e).mul (hΓ_sm e l j)).sub
        ((hΓ_sm i l e).mul (hΓ_sm e k j)))
  · intro y hy i j k l
    have hpdΓ0 : ∀ c u v w : Fin 4, pd c (christoffel (gFam 0) u v w) y = 0 :=
      fun c u v w => by rw [pd_congr hV (fun z hz => hΓ0 z hz u v w) hy c, pd_const]
    simp [riemann, hpdΓ0, hΓ0 y hy]
  · intro y hy i j k l
    have hd1 := hasDerivAt_prod_pd hr hV (hΓ_sm i l j) (fun z hz => hΓ_deriv z hz i l j) hy k
    have hd2 := hasDerivAt_prod_pd hr hV (hΓ_sm i k j) (fun z hz => hΓ_deriv z hz i k j) hy l
    have hq : ∀ e : Fin 4,
        HasDerivAt (fun ε =>
          christoffel (gFam ε) i k e y * christoffel (gFam ε) e l j y -
          christoffel (gFam ε) i l e y * christoffel (gFam ε) e k j y) 0 0 := by
      intro e
      have h1 := (hΓ_deriv y hy i k e).fun_mul (hΓ_deriv y hy e l j)
      have h2 := (hΓ_deriv y hy i l e).fun_mul (hΓ_deriv y hy e k j)
      simpa only [hΓ0 y hy, zero_mul, mul_zero, add_zero, sub_zero] using h1.fun_sub h2
    have hsum : HasDerivAt (fun ε => ∑ e : Fin 4,
        (christoffel (gFam ε) i k e y * christoffel (gFam ε) e l j y -
          christoffel (gFam ε) i l e y * christoffel (gFam ε) e k j y)) 0 0 := by
      simpa only [Finset.sum_const_zero] using HasDerivAt.fun_sum fun e _ => hq e
    simpa only [riemann, linRiemann, add_zero] using (hd1.fun_sub hd2).fun_add hsum

private theorem family_ricci_scalar_linearization
    {r : ℝ} (hr : 0 < r) {V : Set Coordinates} (hV : IsOpen V)
    {gFam : ℝ → MetricField} {h : MetricField}
    (hg0 : ∀ y ∈ V, gFam 0 y = CurvedNullToTensor.minkowskiMat)
    (hg_smooth : ∀ a b : Fin 4,
      ContDiffOn ℝ ∞ (fun p : ℝ × Coordinates => gFam p.1 p.2 a b) (Ioo (-r) r ×ˢ V))
    (hdet : ∀ p ∈ Ioo (-r) r ×ˢ V, (gFam p.1 p.2).det ≠ 0)
    (hg_deriv : ∀ y ∈ V, ∀ a b : Fin 4, HasDerivAt (fun ε => gFam ε y a b) (h y a b) 0) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Coordinates => scalarCurvature (gFam p.1) p.2) (Ioo (-r) r ×ˢ V) ∧
    (∀ y ∈ V, ∀ i j : Fin 4, ricci (gFam 0) i j y = 0) ∧
    (∀ y ∈ V, ∀ i j : Fin 4, HasDerivAt (fun ε => ricci (gFam ε) i j y) (linRicci h i j y) 0) ∧
    (∀ y ∈ V, scalarCurvature (gFam 0) y = 0) ∧
    (∀ y ∈ V, HasDerivAt (fun ε => scalarCurvature (gFam ε) y) (linScalarCurvature h y) 0) := by
  have hW : IsOpen (Ioo (-r) r ×ˢ V) := isOpen_Ioo.prod hV
  have h0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr hr, hr⟩
  have hinv_sm : ∀ i j : Fin 4,
      ContDiffOn ℝ ∞ (fun p : ℝ × Coordinates => (gFam p.1 p.2)⁻¹ i j) (Ioo (-r) r ×ˢ V) :=
    fun i j => contDiffOn_prod_inv (M := fun p => gFam p.1 p.2) hg_smooth hdet i j
  have hinv0 : ∀ y ∈ V, ∀ i j : Fin 4, (gFam 0 y)⁻¹ i j = CurvedNullToTensor.minkowskiMat i j :=
    fun y hy i j => by rw [hg0 y hy, minkowskiMat_inv_four]
  obtain ⟨hRiem_sm, hRiem0, hRiem_deriv⟩ :=
    family_riemann_linearization hr hV hg0 hg_smooth hdet hg_deriv
  have hRic_sm : ∀ i j : Fin 4,
      ContDiffOn ℝ ∞ (fun p : ℝ × Coordinates => ricci (gFam p.1) i j p.2) (Ioo (-r) r ×ˢ V) :=
    fun i j => ContDiffOn.sum fun e _ => hRiem_sm e i e j
  have hRic0 : ∀ y ∈ V, ∀ i j : Fin 4, ricci (gFam 0) i j y = 0 :=
    fun y hy i j => by simp [ricci, hRiem0 y hy]
  have hRic_deriv : ∀ y ∈ V, ∀ i j : Fin 4,
      HasDerivAt (fun ε => ricci (gFam ε) i j y) (linRicci h i j y) 0 :=
    fun y hy i j => by
      simpa only [ricci, linRicci] using
        HasDerivAt.fun_sum fun e (_ : e ∈ Finset.univ) => hRiem_deriv y hy e i e j
  refine ⟨ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => (hinv_sm i j).mul (hRic_sm i j),
    hRic0, hRic_deriv, fun y hy => by simp [scalarCurvature, hRic0 y hy], ?_⟩
  intro y hy
  have hterm : ∀ i j : Fin 4,
      HasDerivAt (fun ε => (gFam ε y)⁻¹ i j * ricci (gFam ε) i j y)
        (CurvedNullToTensor.minkowskiMat i j * linRicci h i j y) 0 := fun i j => by
    have hm := (hasDerivAt_prod_zero hW (hinv_sm i j) ⟨h0, hy⟩).fun_mul (hRic_deriv y hy i j)
    simpa only [hRic0 y hy, hinv0 y hy, mul_zero, zero_add] using hm
  have hrow : ∀ i : Fin 4,
      HasDerivAt (fun ε => ∑ j : Fin 4, (gFam ε y)⁻¹ i j * ricci (gFam ε) i j y)
        (∑ j : Fin 4, CurvedNullToTensor.minkowskiMat i j * linRicci h i j y) 0 :=
    fun i => HasDerivAt.fun_sum fun j _ => hterm i j
  simpa only [scalarCurvature, linScalarCurvature] using
    HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => hrow i

private theorem family_covHessian_covBox_linearization
    {r : ℝ} (hr : 0 < r) {V : Set Coordinates} (hV : IsOpen V)
    {gFam : ℝ → MetricField} {h : MetricField}
    (hg0 : ∀ y ∈ V, gFam 0 y = CurvedNullToTensor.minkowskiMat)
    (hg_smooth : ∀ a b : Fin 4,
      ContDiffOn ℝ ∞ (fun p : ℝ × Coordinates => gFam p.1 p.2 a b) (Ioo (-r) r ×ˢ V))
    (hdet : ∀ p ∈ Ioo (-r) r ×ˢ V, (gFam p.1 p.2).det ≠ 0)
    (hg_deriv : ∀ y ∈ V, ∀ a b : Fin 4, HasDerivAt (fun ε => gFam ε y a b) (h y a b) 0)
    {x : Coordinates} (hx : x ∈ V) :
    (∀ i j : Fin 4,
      HasDerivAt (fun ε => covHessian (gFam ε) (scalarCurvature (gFam ε)) i j x)
        (pd i (pd j (linScalarCurvature h)) x) 0) ∧
    covBox (gFam 0) (scalarCurvature (gFam 0)) x = 0 ∧
    HasDerivAt (fun ε => covBox (gFam ε) (scalarCurvature (gFam ε)) x)
      (flatDalembertian (linScalarCurvature h) x) 0 := by
  have hW : IsOpen (Ioo (-r) r ×ˢ V) := isOpen_Ioo.prod hV
  have h0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr hr, hr⟩
  have hinv_cont : ∀ i j : Fin 4, ContinuousAt (fun ε => (gFam ε x)⁻¹ i j) 0 := fun i j =>
    (hasDerivAt_prod_zero hW
      (contDiffOn_prod_inv (M := fun p => gFam p.1 p.2) hg_smooth hdet i j) ⟨h0, hx⟩).continuousAt
  have hinv0 : ∀ i j : Fin 4, (gFam 0 x)⁻¹ i j = CurvedNullToTensor.minkowskiMat i j :=
    fun i j => by rw [hg0 x hx, minkowskiMat_inv_four]
  obtain ⟨_, hΓ0, hΓ_deriv⟩ :=
    family_christoffel_linearization hr hV hg0 hg_smooth hdet hg_deriv
  obtain ⟨hR_sm, _, _, hR0, hR_deriv⟩ :=
    family_ricci_scalar_linearization hr hV hg0 hg_smooth hdet hg_deriv
  have hpdR_sm : ∀ c : Fin 4,
      ContDiffOn ℝ ∞ (fun p : ℝ × Coordinates => pd c (scalarCurvature (gFam p.1)) p.2)
        (Ioo (-r) r ×ˢ V) :=
    fun c => contDiffOn_prod_pd hW hR_sm c
  have hpdR0 : ∀ y ∈ V, ∀ c : Fin 4, pd c (scalarCurvature (gFam 0)) y = 0 :=
    fun y hy c => by rw [pd_congr hV hR0 hy c, pd_const]
  have hpdR_deriv : ∀ y ∈ V, ∀ c : Fin 4,
      HasDerivAt (fun ε => pd c (scalarCurvature (gFam ε)) y)
        (pd c (linScalarCurvature h) y) 0 :=
    fun y hy c => hasDerivAt_prod_pd hr hV hR_sm hR_deriv hy c
  have hpd2R0 : ∀ i j : Fin 4, pd i (pd j (scalarCurvature (gFam 0))) x = 0 :=
    fun i j => by rw [pd_congr hV (fun z hz => hpdR0 z hz j) hx i, pd_const]
  have hpd2R_deriv : ∀ i j : Fin 4,
      HasDerivAt (fun ε => pd i (pd j (scalarCurvature (gFam ε))) x)
        (pd i (pd j (linScalarCurvature h)) x) 0 :=
    fun i j => hasDerivAt_prod_pd hr hV (hpdR_sm j) (fun z hz => hpdR_deriv z hz j) hx i
  have hHess0 : ∀ i j : Fin 4, covHessian (gFam 0) (scalarCurvature (gFam 0)) i j x = 0 :=
    fun i j => by simp [covHessian, hpd2R0 i j, hΓ0 x hx]
  have hHess_deriv : ∀ i j : Fin 4,
      HasDerivAt (fun ε => covHessian (gFam ε) (scalarCurvature (gFam ε)) i j x)
        (pd i (pd j (linScalarCurvature h)) x) 0 := by
    intro i j
    unfold covHessian
    have hq : ∀ c : Fin 4,
        HasDerivAt (fun ε => christoffel (gFam ε) c i j x * pd c (scalarCurvature (gFam ε)) x)
          0 0 := fun c => by
      have hm := (hΓ_deriv x hx c i j).fun_mul (hpdR_deriv x hx c)
      simpa only [hΓ0 x hx, hpdR0 x hx, zero_mul, mul_zero, add_zero] using hm
    have hsum : HasDerivAt (fun ε => ∑ c : Fin 4,
        christoffel (gFam ε) c i j x * pd c (scalarCurvature (gFam ε)) x) 0 0 := by
      simpa only [Finset.sum_const_zero] using HasDerivAt.fun_sum fun c _ => hq c
    simpa only [sub_zero] using (hpd2R_deriv i j).fun_sub hsum
  have hBox0 : covBox (gFam 0) (scalarCurvature (gFam 0)) x = 0 := by
    simp [covBox, hHess0]
  have hBox_deriv :
      HasDerivAt (fun ε => covBox (gFam ε) (scalarCurvature (gFam ε)) x)
        (flatDalembertian (linScalarCurvature h) x) 0 := by
    have hterm : ∀ i j : Fin 4,
        HasDerivAt
          (fun ε => (gFam ε x)⁻¹ i j * covHessian (gFam ε) (scalarCurvature (gFam ε)) i j x)
          (CurvedNullToTensor.minkowskiMat i j * pd i (pd j (linScalarCurvature h)) x) 0 :=
      fun i j => by
        have hm := hasDerivAt_continuous_mul_zero (hinv_cont i j) (hHess0 i j) (hHess_deriv i j)
        rwa [hinv0 i j] at hm
    have hrow : ∀ i : Fin 4,
        HasDerivAt
          (fun ε => ∑ j : Fin 4,
            (gFam ε x)⁻¹ i j * covHessian (gFam ε) (scalarCurvature (gFam ε)) i j x)
          (∑ j : Fin 4,
            CurvedNullToTensor.minkowskiMat i j * pd i (pd j (linScalarCurvature h)) x) 0 :=
      fun i => HasDerivAt.fun_sum fun j _ => hterm i j
    have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => hrow i
    have hdiag :
        ∑ i : Fin 4, ∑ j : Fin 4,
          CurvedNullToTensor.minkowskiMat i j * pd i (pd j (linScalarCurvature h)) x =
        flatDalembertian (linScalarCurvature h) x := by
      unfold flatDalembertian
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · intro j _ hji; rw [minkowskiMat_offdiag (Ne.symm hji), zero_mul]
      · simp
    simpa only [covBox, hdiag] using hsum
  exact ⟨hHess_deriv, hBox0, hBox_deriv⟩

private theorem family_quadraticFR_linearization
    {r : ℝ} (hr : 0 < r) {V : Set Coordinates} (hV : IsOpen V)
    {gFam : ℝ → MetricField} {h : MetricField}
    (hg0 : ∀ y ∈ V, gFam 0 y = CurvedNullToTensor.minkowskiMat)
    (hg_smooth : ∀ a b : Fin 4,
      ContDiffOn ℝ ∞ (fun p : ℝ × Coordinates => gFam p.1 p.2 a b) (Ioo (-r) r ×ˢ V))
    (hdet : ∀ p ∈ Ioo (-r) r ×ˢ V, (gFam p.1 p.2).det ≠ 0)
    (hg_deriv : ∀ y ∈ V, ∀ a b : Fin 4, HasDerivAt (fun ε => gFam ε y a b) (h y a b) 0)
    {x : Coordinates} (hx : x ∈ V) (a b : Fin 4) :
    HasDerivAt (fun ε => quadraticFRTensor (gFam ε) x a b) (linQuadraticFR h a b x) 0 := by
  obtain ⟨_, hRic0, hRic_deriv, hR0, hR_deriv⟩ :=
    family_ricci_scalar_linearization hr hV hg0 hg_smooth hdet hg_deriv
  obtain ⟨hHess_deriv, hBox0, hBox_deriv⟩ :=
    family_covHessian_covBox_linearization hr hV hg0 hg_smooth hdet hg_deriv hx
  have h0ab : gFam 0 x a b = CurvedNullToTensor.minkowskiMat a b := by rw [hg0 x hx]
  have ht1 : HasDerivAt (fun ε => scalarCurvature (gFam ε) x * ricci (gFam ε) a b x) 0 0 := by
    have hm := (hR_deriv x hx).fun_mul (hRic_deriv x hx a b)
    simpa only [hR0 x hx, hRic0 x hx, zero_mul, mul_zero, add_zero] using hm
  have hR2 : HasDerivAt (fun ε => scalarCurvature (gFam ε) x ^ 2 / 4) 0 0 := by
    have hsq := (hR_deriv x hx).fun_mul (hR_deriv x hx)
    have hsq' : HasDerivAt (fun ε => scalarCurvature (gFam ε) x ^ 2) 0 0 := by
      have heq : (fun ε => scalarCurvature (gFam ε) x ^ 2) =
          fun ε => scalarCurvature (gFam ε) x * scalarCurvature (gFam ε) x :=
        funext fun ε => sq _
      rw [heq]
      simpa only [hR0 x hx, zero_mul, mul_zero, add_zero] using hsq
    simpa only [zero_div] using hsq'.div_const 4
  have ht2 : HasDerivAt (fun ε => (scalarCurvature (gFam ε) x ^ 2 / 4) * gFam ε x a b) 0 0 := by
    have hm := hR2.fun_mul (hg_deriv x hx a b)
    simpa only [hR0 x hx, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      zero_mul, add_zero] using hm
  have ht3 : HasDerivAt
      (fun ε => covBox (gFam ε) (scalarCurvature (gFam ε)) x * gFam ε x a b)
      (flatDalembertian (linScalarCurvature h) x * CurvedNullToTensor.minkowskiMat a b) 0 := by
    have hm := hBox_deriv.fun_mul (hg_deriv x hx a b)
    simpa only [hBox0, h0ab, zero_mul, add_zero] using hm
  have heq : (fun ε => quadraticFRTensor (gFam ε) x a b) =
      fun ε => (scalarCurvature (gFam ε) x * ricci (gFam ε) a b x -
          (scalarCurvature (gFam ε) x ^ 2 / 4) * gFam ε x a b +
          covBox (gFam ε) (scalarCurvature (gFam ε)) x * gFam ε x a b) -
        covHessian (gFam ε) (scalarCurvature (gFam ε)) a b x := by
    ext ε
    rfl
  rw [heq, linQuadraticFR]
  simpa only [sub_zero, zero_add] using ((ht1.fun_sub ht2).fun_add ht3).fun_sub (hHess_deriv a b)

private theorem hasDerivAt_linearize_higherCurvature_local
    {r : ℝ} (hr : 0 < r) {V : Set Coordinates} (hV : IsOpen V)
    {gFam : ℝ → MetricField} {h : MetricField}
    (hg0 : ∀ y ∈ V, gFam 0 y = CurvedNullToTensor.minkowskiMat)
    (hg_smooth : ∀ a b : Fin 4,
      ContDiffOn ℝ ∞ (fun p : ℝ × Coordinates => gFam p.1 p.2 a b) (Ioo (-r) r ×ˢ V))
    (hdet : ∀ p ∈ Ioo (-r) r ×ˢ V, (gFam p.1 p.2).det ≠ 0)
    (hg_deriv : ∀ y ∈ V, ∀ a b : Fin 4, HasDerivAt (fun ε => gFam ε y a b) (h y a b) 0)
    (α : ℝ) {x : Coordinates} (hx : x ∈ V) (a b : Fin 4) :
    HasDerivAt
      (fun ε => einsteinMatrix (gFam ε) x a b + α * quadraticFRTensor (gFam ε) x a b)
      (linHigherCurvatureOp α h a b x) 0 := by
  obtain ⟨_, _, hRic_deriv, hR0, hR_deriv⟩ :=
    family_ricci_scalar_linearization hr hV hg0 hg_smooth hdet hg_deriv
  have hEin_deriv :
      HasDerivAt (fun ε => einsteinMatrix (gFam ε) x a b) (linEinstein h a b x) 0 := by
    have hg_cont : ContinuousAt (fun ε => gFam ε x a b) 0 := (hg_deriv x hx a b).continuousAt
    have h0ab : gFam 0 x a b = CurvedNullToTensor.minkowskiMat a b := by rw [hg0 x hx]
    have heq : (fun ε => einsteinMatrix (gFam ε) x a b) =
        fun ε => ricci (gFam ε) a b x - (scalarCurvature (gFam ε) x / 2) * gFam ε x a b :=
      funext fun ε => einsteinMatrix_apply (gFam ε) x a b
    rw [heq, linEinstein, ← h0ab]
    exact hasDerivAt_sub_half_mul (hRic_deriv x hx a b) (hR_deriv x hx) (hR0 x hx) hg_cont
  have hQ_deriv := family_quadraticFR_linearization hr hV hg0 hg_smooth hdet hg_deriv hx a b
  exact hEin_deriv.fun_add (hQ_deriv.const_mul α)

private theorem metricTrace_quadraticFRTensor {g : MetricField} {U : Set Coordinates}
    (hg : IsMetricOn g U) {x : Coordinates} (hx : x ∈ U) :
    metricTrace g (quadraticFRTensor g) x = 3 * covBox g (scalarCurvature g) x := by
  have htr_ric : ∑ d : Fin 4, ((g x)⁻¹ * ricciMatrix g x) d d = scalarCurvature g x :=
    (scalarCurvature_eq hg hx).symm
  have htr_g : ∑ d : Fin 4, ((g x)⁻¹ * g x) d d = 4 := by
    rw [hg.inv_mul hx]
    simp
  have htr_H :
      ∑ d : Fin 4,
        ((g x)⁻¹ * Matrix.of fun a b => covHessian g (scalarCurvature g) a b x) d d =
      covBox g (scalarCurvature g) x := by
    unfold covBox
    simp only [Matrix.mul_apply, Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
    have hsymm : (g x)⁻¹ d a = (g x)⁻¹ a d := congrFun (congrFun (hg.inv_transpose hx) a) d
    rw [hsymm]
  unfold metricTrace raise quadraticFRTensor
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  rw [htr_ric, htr_g, htr_H]
  ring

private theorem flatTrace_linHigherCurvatureOp (α : ℝ) (h : MetricField) (x : Coordinates) :
    flatTrace (fun y => Matrix.of fun a b => linHigherCurvatureOp α h a b y) x =
      -linScalarCurvature h x + 3 * α * flatDalembertian (linScalarCurvature h) x := by
  have hη2 : ∑ a : Fin 4, ∑ b : Fin 4,
      CurvedNullToTensor.minkowskiMat a b * CurvedNullToTensor.minkowskiMat a b = 4 := by
    simp only [Fin.sum_univ_four, CurvedNullToTensor.minkowskiMat, Matrix.of_apply,
      CurvedNullToTensor.minkowskiDiag]
    norm_num
  have hηpd : ∑ a : Fin 4, ∑ b : Fin 4,
      CurvedNullToTensor.minkowskiMat a b * pd a (pd b (linScalarCurvature h)) x =
      flatDalembertian (linScalarCurvature h) x := by
    unfold flatDalembertian
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · intro b _ hba; rw [minkowskiMat_offdiag (Ne.symm hba), zero_mul]
    · simp
  unfold flatTrace linHigherCurvatureOp linEinstein linQuadraticFR
  simp only [Matrix.of_apply, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ a : Fin 4, ∑ b : Fin 4,
      CurvedNullToTensor.minkowskiMat a b * linRicci h a b x = linScalarCurvature h x := rfl
  have h2 : ∑ a : Fin 4, ∑ b : Fin 4,
      CurvedNullToTensor.minkowskiMat a b *
        (linScalarCurvature h x / 2 * CurvedNullToTensor.minkowskiMat a b) =
      linScalarCurvature h x / 2 * 4 := by
    rw [← hη2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  have h3 : ∑ a : Fin 4, ∑ b : Fin 4,
      CurvedNullToTensor.minkowskiMat a b *
        (α * (flatDalembertian (linScalarCurvature h) x * CurvedNullToTensor.minkowskiMat a b)) =
      α * flatDalembertian (linScalarCurvature h) x * 4 := by
    rw [← hη2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  have h4 : ∑ a : Fin 4, ∑ b : Fin 4,
      CurvedNullToTensor.minkowskiMat a b * (α * pd a (pd b (linScalarCurvature h)) x) =
      α * flatDalembertian (linScalarCurvature h) x := by
    rw [← hηpd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [h1, h2, h3, h4]
  ring

theorem higherCurvature_linearized_from_solutions
    {U : Set Coordinates} (hconn : IsPreconnected U) {x₀ : Coordinates} (hx₀ : x₀ ∈ U)
    {δ : ℝ} (hδ : 0 < δ)
    {gFam : ℝ → MetricField} {TFam : ℝ → StressField} {h : MetricField} {T : StressField}
    {ħ G α : ℝ}
    (hg0 : ∀ x ∈ U, gFam 0 x = CurvedNullToTensor.minkowskiMat)
    (hg_smooth : ∀ a b : Fin 4,
      ContDiffOn ℝ ∞ (fun p : ℝ × Coordinates => gFam p.1 p.2 a b) (Ioo (-δ) δ ×ˢ U))
    (hg_deriv : ∀ x ∈ U, ∀ a b : Fin 4, HasDerivAt (fun ε => gFam ε x a b) (h x a b) 0)
    (hT_deriv : ∀ x ∈ U, ∀ a b : Fin 4, HasDerivAt (fun ε => TFam ε x a b) (T x a b) 0)
    (hsol : ∀ ε ∈ Ioo (-δ) δ, (gFam ε, TFam ε) ∈ HigherCurvatureSolutions U ħ G α)
    (hzeroΛ : ∀ ε ∈ Ioo (-δ) δ,
      scalarCurvature (gFam ε) x₀ -
        3 * α * covBox (gFam ε) (scalarCurvature (gFam ε)) x₀ +
        (8 * Real.pi * G) * metricTrace (gFam ε) (TFam ε) x₀ = 0) :
    (∀ x ∈ U, ∀ a b : Fin 4,
      HasDerivAt
        (fun ε => einsteinMatrix (gFam ε) x a b + α * quadraticFRTensor (gFam ε) x a b)
        (linHigherCurvatureOp α h a b x) 0) ∧
    (∀ x ∈ U, ∀ a b : Fin 4,
      linHigherCurvatureOp α h a b x = 8 * Real.pi * G * T x a b) ∧
    (∀ x ∈ U,
      -linScalarCurvature h x + 3 * α * flatDalembertian (linScalarCurvature h) x =
        8 * Real.pi * G * flatTrace T x) := by
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
  have hg_metric : ∀ ε ∈ Ioo (-δ) δ, IsMetricOn (gFam ε) U := fun ε hε => (hsol ε hε).2.2.1.1
  have hU : IsOpen U := (hg_metric 0 h0).isOpen
  have hdet : ∀ p ∈ Ioo (-δ) δ ×ˢ U, (gFam p.1 p.2).det ≠ 0 :=
    fun p hp => (hg_metric p.1 hp.1).det_ne_zero p.2 hp.2
  have hderiv : ∀ x ∈ U, ∀ a b : Fin 4,
      HasDerivAt
        (fun ε => einsteinMatrix (gFam ε) x a b + α * quadraticFRTensor (gFam ε) x a b)
        (linHigherCurvatureOp α h a b x) 0 :=
    fun x hx a b =>
      hasDerivAt_linearize_higherCurvature_local hδ hU hg0 hg_smooth hdet hg_deriv α hx a b
  have hfeq : ∀ ε ∈ Ioo (-δ) δ, ∀ x ∈ U, ∀ a b : Fin 4,
      einsteinMatrix (gFam ε) x a b + α * quadraticFRTensor (gFam ε) x a b =
        8 * Real.pi * G * TFam ε x a b := by
    intro ε hε
    obtain ⟨_, _, hadm, Λ, hE⟩ := (higherCurvature_iff_modified_einstein hconn).mp (hsol ε hε)
    have hE0 := hE x₀ hx₀
    have htr := congrArg (fun M => ∑ d : Fin 4, ((gFam ε x₀)⁻¹ * M) d d) hE0
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum] at htr
    have hR : ∑ d : Fin 4, ((gFam ε x₀)⁻¹ * ricciMatrix (gFam ε) x₀) d d =
        scalarCurvature (gFam ε) x₀ := (scalarCurvature_eq hadm.1 hx₀).symm
    have hg1 : ∑ d : Fin 4, ((gFam ε x₀)⁻¹ * gFam ε x₀) d d = 4 := by
      rw [hadm.1.inv_mul hx₀]; simp
    have hQ : ∑ d : Fin 4, ((gFam ε x₀)⁻¹ * quadraticFRTensor (gFam ε) x₀) d d =
        3 * covBox (gFam ε) (scalarCurvature (gFam ε)) x₀ :=
      metricTrace_quadraticFRTensor hadm.1 hx₀
    have hT : ∑ d : Fin 4, ((gFam ε x₀)⁻¹ * TFam ε x₀) d d =
        metricTrace (gFam ε) (TFam ε) x₀ := rfl
    rw [hR, hg1, hQ, hT] at htr
    have hΛ0 : Λ = 0 := by linarith [hzeroΛ ε hε]
    intro x hx a b
    have hab := congrFun (congrFun (hE x hx) a) b
    rw [hΛ0, zero_smul, add_zero] at hab
    simpa only [einsteinMatrix, ricciMatrix, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul] using hab
  have hlin : ∀ x ∈ U, ∀ a b : Fin 4,
      linHigherCurvatureOp α h a b x = 8 * Real.pi * G * T x a b := by
    intro x hx a b
    have hEv : (fun ε => einsteinMatrix (gFam ε) x a b + α * quadraticFRTensor (gFam ε) x a b) =ᶠ[
        𝓝 (0 : ℝ)] fun ε => 8 * Real.pi * G * TFam ε x a b := by
      filter_upwards [isOpen_Ioo.mem_nhds h0] with ε hε
      exact hfeq ε hε x hx a b
    have hrhs : HasDerivAt (fun ε => 8 * Real.pi * G * TFam ε x a b)
        (8 * Real.pi * G * T x a b) 0 := (hT_deriv x hx a b).const_mul (8 * Real.pi * G)
    exact ((hderiv x hx a b).congr_of_eventuallyEq hEv.symm).unique hrhs
  refine ⟨hderiv, hlin, fun x hx => ?_⟩
  rw [← flatTrace_linHigherCurvatureOp α h x]
  unfold flatTrace
  simp only [Matrix.of_apply]
  calc ∑ a : Fin 4, ∑ b : Fin 4,
        CurvedNullToTensor.minkowskiMat a b * linHigherCurvatureOp α h a b x
      = ∑ a : Fin 4, ∑ b : Fin 4,
        CurvedNullToTensor.minkowskiMat a b * (8 * Real.pi * G * T x a b) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hlin x hx a b]
    _ = 8 * Real.pi * G *
          ∑ a : Fin 4, ∑ b : Fin 4, CurvedNullToTensor.minkowskiMat a b * T x a b := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring

private theorem hasDerivAt_linearize_perturbedMetric
    {U : Set Coordinates} (hU : IsOpen U) {h : MetricField} (hh : Smooth U h)
    (α : ℝ) {x : Coordinates} (hx : x ∈ U) (a b : Fin 4) :
    HasDerivAt
      (fun ε => einsteinMatrix (perturbedMetric h ε) x a b +
        α * quadraticFRTensor (perturbedMetric h ε) x a b)
      (linHigherCurvatureOp α h a b x) 0 := by
  have hg_sm : ∀ i j : Fin 4,
      ContDiffOn ℝ ∞ (fun p : ℝ × Coordinates => perturbedMetric h p.1 p.2 i j) (univ ×ˢ U) :=
    fun i j =>
      contDiffOn_const.add
        (contDiffOn_fst.mul ((hh i j).comp contDiffOn_snd fun _ hp => hp.2))
  have hdet_cont :
      ContinuousOn (fun p : ℝ × Coordinates => (perturbedMetric h p.1 p.2).det) (univ ×ˢ U) :=
    (contDiffOn_prod_det hg_sm).continuousOn
  have hdet0 : (perturbedMetric h 0 x).det ≠ 0 := by
    simp [perturbedMetric, minkowskiMat_det_four]
  let W₀ : Set (ℝ × Coordinates) :=
    (univ ×ˢ U) ∩ {p : ℝ × Coordinates | (perturbedMetric h p.1 p.2).det ≠ 0}
  have hW₀_open : IsOpen W₀ :=
    hdet_cont.isOpen_inter_preimage (isOpen_univ.prod hU) isOpen_ne
  have h0x_W₀ : ((0 : ℝ), x) ∈ W₀ := ⟨⟨mem_univ 0, hx⟩, hdet0⟩
  obtain ⟨s, hs, t, ht, hst⟩ := mem_nhds_prod_iff.mp (hW₀_open.mem_nhds h0x_W₀)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨V, hVt, hVopen, hxV⟩ := mem_nhds_iff.mp ht
  have hsub : Ioo (-r) r ×ˢ V ⊆ W₀ := by
    intro p hp
    refine hst ⟨hball ?_, hVt hp.2⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact hp.1
  have hg0 : ∀ y ∈ V, perturbedMetric h 0 y = CurvedNullToTensor.minkowskiMat := fun y _ => by
    simp [perturbedMetric]
  have hg_sm' : ∀ i j : Fin 4,
      ContDiffOn ℝ ∞ (fun p : ℝ × Coordinates => perturbedMetric h p.1 p.2 i j) (Ioo (-r) r ×ˢ V) :=
    fun i j => (hg_sm i j).mono fun p hp => (hsub hp).1
  have hdet' : ∀ p ∈ Ioo (-r) r ×ˢ V, (perturbedMetric h p.1 p.2).det ≠ 0 :=
    fun p hp => (hsub hp).2
  have hg_deriv : ∀ y ∈ V, ∀ i j : Fin 4,
      HasDerivAt (fun ε => perturbedMetric h ε y i j) (h y i j) 0 := fun y _ i j => by
    have hfun : (fun ε => perturbedMetric h ε y i j) =
        fun ε => CurvedNullToTensor.minkowskiMat i j + ε * h y i j := rfl
    rw [hfun]
    simpa only [one_mul] using
      ((hasDerivAt_id' (0 : ℝ)).mul_const (h y i j)).const_add
        (CurvedNullToTensor.minkowskiMat i j)
  exact hasDerivAt_linearize_higherCurvature_local hr hVopen hg0 hg_sm' hdet' hg_deriv α hxV a b

private theorem static_pd_zero_rules {U : Set Coordinates} (hU : IsOpen U) {f : Coordinates → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hf0 : ∀ y ∈ U, pd 0 f y = 0) {x : Coordinates} (hx : x ∈ U) :
    (∀ a : Fin 4, pd a (pd 0 f) x = 0 ∧ pd 0 (pd a f) x = 0) ∧
    flatDalembertian f x = spatialLaplacian f x := by
  have hpa : ∀ a : Fin 4, pd a (pd 0 f) x = 0 ∧ pd 0 (pd a f) x = 0 := fun a => by
    have h1 : pd a (pd 0 f) x = 0 := by rw [pd_congr hU hf0 hx a, pd_const]
    exact ⟨h1, (pd_comm hU hf hx 0 a).trans h1⟩
  refine ⟨hpa, ?_⟩
  unfold flatDalembertian spatialLaplacian
  simp only [Fin.sum_univ_four, CurvedNullToTensor.minkowskiMat, Matrix.of_apply,
    CurvedNullToTensor.minkowskiDiag, (hpa 0).1]
  norm_num

private theorem spatialLaplacian_smooth {U : Set Coordinates} (hU : IsOpen U) {f : Coordinates → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (spatialLaplacian f) U :=
  ((smooth_pd hU (smooth_pd hU hf 1) 1).add (smooth_pd hU (smooth_pd hU hf 2) 2)).add
    (smooth_pd hU (smooth_pd hU hf 3) 3)

private theorem spatialLaplacian_add {U : Set Coordinates} (hU : IsOpen U)
    {f g : Coordinates → ℝ} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    {x : Coordinates} (hx : x ∈ U) :
    spatialLaplacian (fun y => f y + g y) x = spatialLaplacian f x + spatialLaplacian g x := by
  have h1 : ∀ c : Fin 4, pd c (pd c (fun y => f y + g y)) x = pd c (pd c f) x + pd c (pd c g) x :=
    fun c => by
      rw [pd_congr hU (fun y hy => pd_add (differentiableAt_of_smoothOn hU hf hy)
          (differentiableAt_of_smoothOn hU hg hy) c) hx c,
        pd_add (differentiableAt_of_smoothOn hU (smooth_pd hU hf c) hx)
          (differentiableAt_of_smoothOn hU (smooth_pd hU hg c) hx) c]
  unfold spatialLaplacian
  rw [h1 1, h1 2, h1 3]
  ring

private theorem spatialLaplacian_sub {U : Set Coordinates} (hU : IsOpen U)
    {f g : Coordinates → ℝ} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    {x : Coordinates} (hx : x ∈ U) :
    spatialLaplacian (fun y => f y - g y) x = spatialLaplacian f x - spatialLaplacian g x := by
  have h1 : ∀ c : Fin 4, pd c (pd c (fun y => f y - g y)) x = pd c (pd c f) x - pd c (pd c g) x :=
    fun c => by
      rw [pd_congr hU (fun y hy => pd_sub (differentiableAt_of_smoothOn hU hf hy)
          (differentiableAt_of_smoothOn hU hg hy) c) hx c,
        pd_sub (differentiableAt_of_smoothOn hU (smooth_pd hU hf c) hx)
          (differentiableAt_of_smoothOn hU (smooth_pd hU hg c) hx) c]
  unfold spatialLaplacian
  rw [h1 1, h1 2, h1 3]
  ring

private theorem spatialLaplacian_const_mul {U : Set Coordinates} (hU : IsOpen U)
    (c : ℝ) {f : Coordinates → ℝ} (hf : ContDiffOn ℝ ∞ f U) {x : Coordinates} (hx : x ∈ U) :
    spatialLaplacian (fun y => c * f y) x = c * spatialLaplacian f x := by
  have h1 : ∀ a : Fin 4, pd a (pd a (fun y => c * f y)) x = c * pd a (pd a f) x := fun a => by
    rw [pd_congr hU (fun y hy => pd_const_mul c (differentiableAt_of_smoothOn hU hf hy) a) hx a,
      pd_const_mul c (differentiableAt_of_smoothOn hU (smooth_pd hU hf a) hx) a]
  unfold spatialLaplacian
  rw [h1 1, h1 2, h1 3]
  ring

theorem staticIsotropic_linHigherCurvatureOp_eq
    {U : Set Coordinates} (hU : IsOpen U) {Φ Ψ : Coordinates → ℝ}
    (hΦ : ContDiffOn ℝ ∞ Φ U) (hΨ : ContDiffOn ℝ ∞ Ψ U)
    (hΦ_stat : ∀ y ∈ U, pd 0 Φ y = 0) (hΨ_stat : ∀ y ∈ U, pd 0 Ψ y = 0)
    (α : ℝ) :
    let h := staticIsotropicPerturbation Φ Ψ
    ∀ x ∈ U,
      (∀ a b : Fin 4,
        HasDerivAt
          (fun ε => einsteinMatrix (perturbedMetric h ε) x a b +
            α * quadraticFRTensor (perturbedMetric h ε) x a b)
          (linHigherCurvatureOp α h a b x) 0) ∧
      linScalarCurvature h x = 4 * spatialLaplacian Ψ x - 2 * spatialLaplacian Φ x ∧
      linHigherCurvatureOp α h 0 0 x =
        2 * spatialLaplacian Ψ x - α * spatialLaplacian (linScalarCurvature h) x ∧
      (∀ i : Fin 3,
        linHigherCurvatureOp α h 0 i.succ x = 0 ∧
        linHigherCurvatureOp α h i.succ 0 x = 0) ∧
      (∀ i j : Fin 3,
        linHigherCurvatureOp α h i.succ j.succ x =
          pd i.succ (pd j.succ (fun y => Ψ y - Φ y - α * linScalarCurvature h y)) x -
            (if i = j then
              spatialLaplacian (fun y => Ψ y - Φ y - α * linScalarCurvature h y) x
            else 0)) ∧
      flatTrace (fun y => Matrix.of fun a b => linHigherCurvatureOp α h a b y) x =
        -linScalarCurvature h x + 3 * α * spatialLaplacian (linScalarCurvature h) x := by
  intro h
  have hh : Smooth U h := by
    intro a b
    by_cases hab : a = b
    · subst hab
      fin_cases a
      · change ContDiffOn ℝ ∞ (fun x => -2 * Φ x) U
        exact contDiffOn_const.mul hΦ
      · change ContDiffOn ℝ ∞ (fun x => -2 * Ψ x) U
        exact contDiffOn_const.mul hΨ
      · change ContDiffOn ℝ ∞ (fun x => -2 * Ψ x) U
        exact contDiffOn_const.mul hΨ
      · change ContDiffOn ℝ ∞ (fun x => -2 * Ψ x) U
        exact contDiffOn_const.mul hΨ
    · have h0 : (fun x => h x a b) = fun _ => 0 :=
        funext fun x => Matrix.diagonal_apply_ne _ hab
      rw [h0]
      exact contDiffOn_const
  have hsymm : ∀ y ∈ U, (h y)ᵀ = h y := fun y _ => by
    simp [h, staticIsotropicPerturbation]
  have hΨΦ : ContDiffOn ℝ ∞ (fun y => Ψ y - Φ y) U := hΨ.sub hΦ
  have hΨΦ_stat : ∀ y ∈ U, pd 0 (fun z => Ψ z - Φ z) y = 0 := fun y hy => by
    rw [pd_sub (differentiableAt_of_smoothOn hU hΨ hy) (differentiableAt_of_smoothOn hU hΦ hy) 0,
      hΨ_stat y hy, hΦ_stat y hy, sub_self]
  have htr_h : ∀ y : Coordinates, metricTraceFlat h y = 2 * Φ y - 6 * Ψ y := fun y => by
    rw [metricTraceFlat_eq_diag]
    simp only [Fin.sum_univ_four, h, staticIsotropicPerturbation, Matrix.diagonal,
      CurvedNullToTensor.minkowskiMat, Matrix.of_apply, CurvedNullToTensor.minkowskiDiag]
    norm_num
    ring
  have hrev_diag0 : ∀ y : Coordinates, traceReversed h y 0 0 = -(Φ y) + (-3) * Ψ y := fun y => by
    simp only [traceReversed, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, htr_h,
      h, staticIsotropicPerturbation, Matrix.diagonal, CurvedNullToTensor.minkowskiMat,
      Matrix.of_apply, CurvedNullToTensor.minkowskiDiag]
    norm_num
    ring
  have hrev_diagi : ∀ (i : Fin 3) (y : Coordinates),
      traceReversed h y i.succ i.succ = Ψ y - Φ y := fun i y => by
    fin_cases i <;>
      (simp only [traceReversed, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, htr_h,
        h, staticIsotropicPerturbation, Matrix.diagonal, CurvedNullToTensor.minkowskiMat,
        Matrix.of_apply, CurvedNullToTensor.minkowskiDiag]; norm_num; ring)
  have hrev_off : ∀ {a b : Fin 4}, a ≠ b → ∀ y : Coordinates, traceReversed h y a b = 0 := by
    intro a b hab y
    simp only [traceReversed, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      h, staticIsotropicPerturbation, Matrix.diagonal_apply_ne _ hab,
      minkowskiMat_offdiag hab, mul_zero, sub_zero]
  have hlor0 : ∀ y ∈ U, lorenzDiv h 0 y = 0 := by
    intro y hy
    rw [lorenzDiv_eq_diag, Finset.sum_eq_single (0 : Fin 4)]
    · have h0eq : pd 0 (fun z => traceReversed h z 0 0) y = 0 := by
        rw [pd_congr hU (fun z _ => hrev_diag0 z) hy 0,
          pd_add (differentiableAt_of_smoothOn hU hΦ hy).fun_neg
            ((differentiableAt_of_smoothOn hU hΨ hy).const_mul (-3)) 0,
          pd_const_mul (-3) (differentiableAt_of_smoothOn hU hΨ hy) 0, hΨ_stat y hy]
        have hneg : pd 0 (fun z => -Φ z) y = 0 := by
          have : (fun z => -Φ z) = fun z => (-1 : ℝ) * Φ z := funext fun _ => by ring
          rw [this, pd_const_mul (-1) (differentiableAt_of_smoothOn hU hΦ hy) 0, hΦ_stat y hy]
          ring
        rw [hneg]; ring
      rw [h0eq, mul_zero]
    · intro a _ ha0
      rw [pd_congr hU (fun z _ => hrev_off ha0 z) hy a, pd_const, mul_zero]
    · simp
  have hlori : ∀ (i : Fin 3), ∀ y ∈ U,
      lorenzDiv h i.succ y = pd i.succ (fun z => Ψ z - Φ z) y := by
    intro i y hy
    rw [lorenzDiv_eq_diag, Finset.sum_eq_single i.succ]
    · have hη : CurvedNullToTensor.minkowskiMat (d := 4) i.succ i.succ = 1 := by
        simp [CurvedNullToTensor.minkowskiMat, CurvedNullToTensor.minkowskiDiag]
      rw [hη, one_mul, pd_congr hU (fun z _ => hrev_diagi i z) hy i.succ]
    · intro a _ hai
      rw [pd_congr hU (fun z _ => hrev_off hai z) hy a, pd_const, mul_zero]
    · simp
  have hdiv_lor : ∀ y ∈ U,
      ∑ a : Fin 4, CurvedNullToTensor.minkowskiMat a a * pd a (lorenzDiv h a) y =
        spatialLaplacian (fun z => Ψ z - Φ z) y := by
    intro y hy
    simp only [Fin.sum_univ_four, CurvedNullToTensor.minkowskiMat, Matrix.of_apply,
      CurvedNullToTensor.minkowskiDiag]
    have hp0 : pd 0 (lorenzDiv h 0) y = 0 := by rw [pd_congr hU hlor0 hy 0, pd_const]
    have hp1 : pd 1 (lorenzDiv h 1) y = pd 1 (pd 1 (fun z => Ψ z - Φ z)) y :=
      pd_congr hU (hlori 0) hy 1
    have hp2 : pd 2 (lorenzDiv h 2) y = pd 2 (pd 2 (fun z => Ψ z - Φ z)) y :=
      pd_congr hU (hlori 1) hy 2
    have hp3 : pd 3 (lorenzDiv h 3) y = pd 3 (pd 3 (fun z => Ψ z - Φ z)) y :=
      pd_congr hU (hlori 2) hy 3
    rw [hp0, hp1, hp2, hp3]
    unfold spatialLaplacian
    norm_num
  have hEin00 : ∀ y ∈ U, linEinstein h 0 0 y = 2 * spatialLaplacian Ψ y := by
    intro y hy
    rw [linEinstein_eq_dalembertian_add_lorenz hU hh hsymm hy 0 0, hdiv_lor y hy]
    have hp0 : pd 0 (lorenzDiv h 0) y = 0 := by rw [pd_congr hU hlor0 hy 0, pd_const]
    have hbox : flatDalembertian (fun z => traceReversed h z 0 0) y =
        -spatialLaplacian Φ y - 3 * spatialLaplacian Ψ y := by
      have hf : ContDiffOn ℝ ∞ (fun z => -(Φ z) + (-3) * Ψ z) U :=
        hΦ.neg.add (contDiffOn_const.mul hΨ)
      have hf0 : ∀ z ∈ U, pd 0 (fun w => -(Φ w) + (-3) * Ψ w) z = 0 := fun z hz => by
        rw [pd_add (differentiableAt_of_smoothOn hU hΦ hz).fun_neg
            ((differentiableAt_of_smoothOn hU hΨ hz).const_mul (-3)) 0,
          pd_const_mul (-3) (differentiableAt_of_smoothOn hU hΨ hz) 0, hΨ_stat z hz]
        have hneg : pd 0 (fun w => -Φ w) z = 0 := by
          have : (fun w => -Φ w) = fun w => (-1 : ℝ) * Φ w := funext fun _ => by ring
          rw [this, pd_const_mul (-1) (differentiableAt_of_smoothOn hU hΦ hz) 0, hΦ_stat z hz]
          ring
        rw [hneg]; ring
      have heq_box : flatDalembertian (fun z => traceReversed h z 0 0) y =
          flatDalembertian (fun z => -(Φ z) + (-3) * Ψ z) y := by
        unfold flatDalembertian
        refine Finset.sum_congr rfl fun a _ => congrArg _ ?_
        exact pd_congr hU (fun z hz => pd_congr hU (fun w _ => hrev_diag0 w) hz a) hy a
      rw [heq_box, (static_pd_zero_rules hU hf hf0 hy).2,
        spatialLaplacian_add hU hΦ.neg (contDiffOn_const.mul hΨ) hy,
        spatialLaplacian_const_mul hU (-3) hΨ hy]
      have hneg_lap : spatialLaplacian (fun z => -Φ z) y = -spatialLaplacian Φ y := by
        have : (fun z => -Φ z) = fun z => (-1 : ℝ) * Φ z := funext fun _ => by ring
        rw [this, spatialLaplacian_const_mul hU (-1) hΦ hy]; ring
      rw [hneg_lap]; ring
    rw [hbox, hp0, spatialLaplacian_sub hU hΨ hΦ hy]
    have hη00 : CurvedNullToTensor.minkowskiMat (d := 4) 0 0 = -1 := by
      simp [CurvedNullToTensor.minkowskiMat, CurvedNullToTensor.minkowskiDiag]
    rw [hη00]
    ring
  have hEin0i : ∀ y ∈ U, ∀ i : Fin 3,
      linEinstein h 0 i.succ y = 0 ∧ linEinstein h i.succ 0 y = 0 := by
    intro y hy i
    have hne : (0 : Fin 4) ≠ i.succ := (Fin.succ_ne_zero i).symm
    have hbox0i : flatDalembertian (fun z => traceReversed h z 0 i.succ) y = 0 := by
      unfold flatDalembertian
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [pd_congr hU (fun z hz => by rw [pd_congr hU (fun w _ => hrev_off hne w) hz a, pd_const])
        hy a, pd_const, mul_zero]
    have hboxi0 : flatDalembertian (fun z => traceReversed h z i.succ 0) y = 0 := by
      unfold flatDalembertian
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [pd_congr hU (fun z hz => by
        rw [pd_congr hU (fun w _ => hrev_off hne.symm w) hz a, pd_const]) hy a, pd_const, mul_zero]
    have hp_i0 : pd i.succ (lorenzDiv h 0) y = 0 := by rw [pd_congr hU hlor0 hy i.succ, pd_const]
    have hp_0i : pd 0 (lorenzDiv h i.succ) y = 0 := by
      rw [pd_congr hU (hlori i) hy 0, ((static_pd_zero_rules hU hΨΦ hΨΦ_stat hy).1 i.succ).2]
    constructor
    · rw [linEinstein_eq_dalembertian_add_lorenz hU hh hsymm hy 0 i.succ, hbox0i, hp_0i, hp_i0,
        minkowskiMat_offdiag hne]
      ring
    · rw [linEinstein_eq_dalembertian_add_lorenz hU hh hsymm hy i.succ 0, hboxi0, hp_0i, hp_i0,
        minkowskiMat_offdiag hne.symm]
      ring
  have hEinij : ∀ y ∈ U, ∀ i j : Fin 3,
      linEinstein h i.succ j.succ y =
        pd i.succ (pd j.succ (fun z => Ψ z - Φ z)) y -
          (if i = j then spatialLaplacian (fun z => Ψ z - Φ z) y else 0) := by
    intro y hy i j
    rw [linEinstein_eq_dalembertian_add_lorenz hU hh hsymm hy i.succ j.succ, hdiv_lor y hy]
    have hpij : pd i.succ (lorenzDiv h j.succ) y = pd i.succ (pd j.succ (fun z => Ψ z - Φ z)) y :=
      pd_congr hU (hlori j) hy i.succ
    have hpji : pd j.succ (lorenzDiv h i.succ) y =
        pd i.succ (pd j.succ (fun z => Ψ z - Φ z)) y := by
      rw [pd_congr hU (hlori i) hy j.succ, pd_comm hU hΨΦ hy j.succ i.succ]
    rw [hpij, hpji]
    by_cases hij : i = j
    · subst hij
      have hbox : flatDalembertian (fun z => traceReversed h z i.succ i.succ) y =
          spatialLaplacian (fun z => Ψ z - Φ z) y := by
        have heq_box : flatDalembertian (fun z => traceReversed h z i.succ i.succ) y =
            flatDalembertian (fun z => Ψ z - Φ z) y := by
          unfold flatDalembertian
          refine Finset.sum_congr rfl fun a _ => congrArg _ ?_
          exact pd_congr hU (fun z hz => pd_congr hU (fun w _ => hrev_diagi i w) hz a) hy a
        rw [heq_box, (static_pd_zero_rules hU hΨΦ hΨΦ_stat hy).2]
      have hη : CurvedNullToTensor.minkowskiMat (d := 4) i.succ i.succ = 1 := by
        simp [CurvedNullToTensor.minkowskiMat, CurvedNullToTensor.minkowskiDiag]
      rw [hbox, hη]
      simp
      ring
    · have hne : i.succ ≠ j.succ := fun he => hij (Fin.succ_injective _ he)
      have hbox : flatDalembertian (fun z => traceReversed h z i.succ j.succ) y = 0 := by
        unfold flatDalembertian
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [pd_congr hU (fun z hz => by
          rw [pd_congr hU (fun w _ => hrev_off hne w) hz a, pd_const]) hy a, pd_const, mul_zero]
      rw [hbox, minkowskiMat_offdiag hne, ite_eq_right hij]
      ring
  have hR_eq : ∀ y ∈ U,
      linScalarCurvature h y = 4 * spatialLaplacian Ψ y - 2 * spatialLaplacian Φ y := by
    intro y hy
    have htr0 := flatTrace_linHigherCurvatureOp 0 h y
    simp only [linHigherCurvatureOp, zero_mul, add_zero] at htr0
    unfold flatTrace at htr0
    simp only [Matrix.of_apply, Fin.sum_univ_four, CurvedNullToTensor.minkowskiMat,
      CurvedNullToTensor.minkowskiDiag] at htr0
    have h00 := hEin00 y hy
    have h11 := hEinij y hy 0 0
    have h22 := hEinij y hy 1 1
    have h33 := hEinij y hy 2 2
    simp only [↓reduceIte] at h11 h22 h33
    change linEinstein h 1 1 y =
      pd 1 (pd 1 (fun z => Ψ z - Φ z)) y - spatialLaplacian (fun z => Ψ z - Φ z) y at h11
    change linEinstein h 2 2 y =
      pd 2 (pd 2 (fun z => Ψ z - Φ z)) y - spatialLaplacian (fun z => Ψ z - Φ z) y at h22
    change linEinstein h 3 3 y =
      pd 3 (pd 3 (fun z => Ψ z - Φ z)) y - spatialLaplacian (fun z => Ψ z - Φ z) y at h33
    have hlap_sub := spatialLaplacian_sub hU hΨ hΦ hy
    have hlap_def : spatialLaplacian (fun z => Ψ z - Φ z) y =
        pd 1 (pd 1 (fun z => Ψ z - Φ z)) y + pd 2 (pd 2 (fun z => Ψ z - Φ z)) y +
          pd 3 (pd 3 (fun z => Ψ z - Φ z)) y := rfl
    norm_num at htr0
    linarith
  have hR_sm : ContDiffOn ℝ ∞ (linScalarCurvature h) U :=
    ((contDiffOn_const.mul (spatialLaplacian_smooth hU hΨ)).sub
      (contDiffOn_const.mul (spatialLaplacian_smooth hU hΦ))).congr fun y hy => hR_eq y hy
  have hR_stat : ∀ y ∈ U, pd 0 (linScalarCurvature h) y = 0 := by
    intro y hy
    have hlap0 : ∀ (f : Coordinates → ℝ), ContDiffOn ℝ ∞ f U → (∀ z ∈ U, pd 0 f z = 0) →
        pd 0 (spatialLaplacian f) y = 0 := by
      intro f hf hf0
      have hterm : ∀ c : Fin 4, pd 0 (pd c (pd c f)) y = 0 := fun c => by
        rw [pd_comm hU (smooth_pd hU hf c) hy 0 c,
          pd_congr hU (fun z hz => ((static_pd_zero_rules hU hf hf0 hz).1 c).2) hy c, pd_const]
      unfold spatialLaplacian
      rw [pd_add (differentiableAt_of_smoothOn hU ((smooth_pd hU (smooth_pd hU hf 1) 1).add
            (smooth_pd hU (smooth_pd hU hf 2) 2)) hy)
          (differentiableAt_of_smoothOn hU (smooth_pd hU (smooth_pd hU hf 3) 3) hy) 0,
        pd_add (differentiableAt_of_smoothOn hU (smooth_pd hU (smooth_pd hU hf 1) 1) hy)
          (differentiableAt_of_smoothOn hU (smooth_pd hU (smooth_pd hU hf 2) 2) hy) 0,
        hterm 1, hterm 2, hterm 3]
      ring
    rw [pd_congr hU hR_eq hy 0,
      pd_sub ((differentiableAt_of_smoothOn hU (spatialLaplacian_smooth hU hΨ) hy).const_mul 4)
        ((differentiableAt_of_smoothOn hU (spatialLaplacian_smooth hU hΦ) hy).const_mul 2) 0,
      pd_const_mul 4 (differentiableAt_of_smoothOn hU (spatialLaplacian_smooth hU hΨ) hy) 0,
      pd_const_mul 2 (differentiableAt_of_smoothOn hU (spatialLaplacian_smooth hU hΦ) hy) 0,
      hlap0 Ψ hΨ hΨ_stat, hlap0 Φ hΦ hΦ_stat]
    ring
  intro x hx
  have hR_rules := static_pd_zero_rules hU hR_sm hR_stat hx
  refine ⟨fun a b => hasDerivAt_linearize_perturbedMetric hU hh α hx a b, hR_eq x hx,
    ?_, ?_, ?_, ?_⟩
  · unfold linHigherCurvatureOp linQuadraticFR
    rw [hEin00 x hx, hR_rules.2, (hR_rules.1 0).1]
    have hη00 : CurvedNullToTensor.minkowskiMat (d := 4) 0 0 = -1 := by
      simp [CurvedNullToTensor.minkowskiMat, CurvedNullToTensor.minkowskiDiag]
    rw [hη00]
    ring
  · intro i
    have hne : (0 : Fin 4) ≠ i.succ := (Fin.succ_ne_zero i).symm
    constructor
    · unfold linHigherCurvatureOp linQuadraticFR
      rw [(hEin0i x hx i).1, minkowskiMat_offdiag hne, (hR_rules.1 i.succ).2]
      ring
    · unfold linHigherCurvatureOp linQuadraticFR
      rw [(hEin0i x hx i).2, minkowskiMat_offdiag hne.symm, (hR_rules.1 i.succ).1]
      ring
  · intro i j
    unfold linHigherCurvatureOp linQuadraticFR
    rw [hEinij x hx i j, hR_rules.2]
    have hpd_comb : pd i.succ (pd j.succ (fun y => Ψ y - Φ y - α * linScalarCurvature h y)) x =
        pd i.succ (pd j.succ (fun y => Ψ y - Φ y)) x -
          α * pd i.succ (pd j.succ (linScalarCurvature h)) x := by
      rw [pd_congr hU (fun y hy => by
          rw [pd_sub (differentiableAt_of_smoothOn hU hΨΦ hy)
              ((differentiableAt_of_smoothOn hU hR_sm hy).const_mul α) j.succ,
            pd_const_mul α (differentiableAt_of_smoothOn hU hR_sm hy) j.succ]) hx i.succ,
        pd_sub (differentiableAt_of_smoothOn hU (smooth_pd hU hΨΦ j.succ) hx)
          ((differentiableAt_of_smoothOn hU (smooth_pd hU hR_sm j.succ) hx).const_mul α) i.succ,
        pd_const_mul α (differentiableAt_of_smoothOn hU (smooth_pd hU hR_sm j.succ) hx) i.succ]
    have hlap_comb :
        spatialLaplacian (fun y => Ψ y - Φ y - α * linScalarCurvature h y) x =
          spatialLaplacian (fun y => Ψ y - Φ y) x -
            α * spatialLaplacian (linScalarCurvature h) x := by
      rw [spatialLaplacian_sub hU hΨΦ (contDiffOn_const.mul hR_sm) hx,
        spatialLaplacian_const_mul hU α hR_sm hx]
    rw [hpd_comb]
    by_cases hij : i = j
    · subst hij
      have hη : CurvedNullToTensor.minkowskiMat (d := 4) i.succ i.succ = 1 := by
        simp [CurvedNullToTensor.minkowskiMat, CurvedNullToTensor.minkowskiDiag]
      rw [hη, ite_eq_left rfl, ite_eq_left rfl, hlap_comb]
      ring
    · have hne : i.succ ≠ j.succ := fun he => hij (Fin.succ_injective _ he)
      rw [minkowskiMat_offdiag hne, ite_eq_right hij, ite_eq_right hij]
      ring
  · rw [flatTrace_linHigherCurvatureOp α h x, hR_rules.2]

private theorem exteriorDomain_isOpen : IsOpen exteriorDomain := by
  have hcont : Continuous (fun x : Coordinates => x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) := by fun_prop
  exact isOpen_lt continuous_const hcont

private theorem axisPoint_mem_exteriorDomain {r : ℝ} (hr : 0 < r) :
    (![0, r, 0, 0] : Coordinates) ∈ exteriorDomain ∧ spatialRadius ![0, r, 0, 0] = r := by
  have hsum : (![0, r, 0, 0] : Coordinates) 1 ^ 2 + (![0, r, 0, 0] : Coordinates) 2 ^ 2 +
      (![0, r, 0, 0] : Coordinates) 3 ^ 2 = r ^ 2 := by
    simp
  refine ⟨?_, ?_⟩
  · unfold exteriorDomain
    rw [Set.mem_ofPred_eq, hsum]
    exact sq_pos_of_pos hr
  · unfold spatialRadius
    rw [hsum, Real.sqrt_sq hr.le]

private theorem contDiffOn_spatialRadius : ContDiffOn ℝ ∞ spatialRadius exteriorDomain := by
  have hsq : ContDiffOn ℝ ∞ (fun x : Coordinates => x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) exteriorDomain :=
    ((((ContinuousLinearMap.proj (1 : Fin 4) : Coordinates →L[ℝ] ℝ).contDiff.pow 2).add
      ((ContinuousLinearMap.proj (2 : Fin 4) : Coordinates →L[ℝ] ℝ).contDiff.pow 2)).add
      ((ContinuousLinearMap.proj (3 : Fin 4) : Coordinates →L[ℝ] ℝ).contDiff.pow 2)).contDiffOn
  exact hsq.sqrt fun x hx => ne_of_gt hx

private theorem pd_coord (c k : Fin 4) (x : Coordinates) :
    pd c (fun y : Coordinates => y k) x = if c = k then 1 else 0 := by
  have h : HasFDerivAt (fun y : Coordinates => y k)
      (ContinuousLinearMap.proj k : Coordinates →L[ℝ] ℝ) x :=
    (ContinuousLinearMap.proj k : Coordinates →L[ℝ] ℝ).hasFDerivAt
  rw [pd, h.fderiv, ContinuousLinearMap.proj_apply, Pi.single_apply]
  simp [eq_comm]

private theorem pd_spatialRadius {x : Coordinates} (hx : x ∈ exteriorDomain) :
    pd 0 spatialRadius x = 0 ∧
    ∀ i : Fin 3, spatialRadius x * pd i.succ spatialRadius x = x i.succ := by
  have hr : 0 < spatialRadius x := Real.sqrt_pos.mpr hx
  have hdiff_r : DifferentiableAt ℝ spatialRadius x :=
    differentiableAt_of_smoothOn exteriorDomain_isOpen contDiffOn_spatialRadius hx
  have hsq_eq : ∀ y ∈ exteriorDomain,
      spatialRadius y * spatialRadius y = y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 := fun y hy => by
    have hy' : 0 ≤ y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 := le_of_lt hy
    rw [← sq, spatialRadius, Real.sq_sqrt hy']
  have hpd_sq : ∀ c k : Fin 4, pd c (fun y : Coordinates => y k ^ 2) x =
      2 * x k * (if c = k then 1 else 0) := fun c k => by
    have hproj : DifferentiableAt ℝ (fun y : Coordinates => y k) x :=
      (ContinuousLinearMap.proj k : Coordinates →L[ℝ] ℝ).differentiableAt
    have heq : (fun y : Coordinates => y k ^ 2) = fun y => y k * y k := funext fun y => sq _
    rw [heq, pd_mul hproj hproj c, pd_coord]
    ring
  have hpd_sum : ∀ c : Fin 4,
      pd c (fun y : Coordinates => y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) x =
        2 * (if c = 0 then 0 else x c) := fun c => by
    have hd1 : DifferentiableAt ℝ (fun y : Coordinates => y 1 ^ 2) x :=
      ((ContinuousLinearMap.proj (1 : Fin 4) : Coordinates →L[ℝ] ℝ).differentiableAt).pow 2
    have hd2 : DifferentiableAt ℝ (fun y : Coordinates => y 2 ^ 2) x :=
      ((ContinuousLinearMap.proj (2 : Fin 4) : Coordinates →L[ℝ] ℝ).differentiableAt).pow 2
    have hd3 : DifferentiableAt ℝ (fun y : Coordinates => y 3 ^ 2) x :=
      ((ContinuousLinearMap.proj (3 : Fin 4) : Coordinates →L[ℝ] ℝ).differentiableAt).pow 2
    rw [pd_add (hd1.fun_add hd2) hd3 c, pd_add hd1 hd2 c, hpd_sq, hpd_sq, hpd_sq]
    fin_cases c <;> simp
  have hmain : ∀ c : Fin 4, spatialRadius x * pd c spatialRadius x =
      if c = 0 then 0 else x c := fun c => by
    have h1 := pd_congr exteriorDomain_isOpen hsq_eq hx c
    rw [pd_mul hdiff_r hdiff_r c, hpd_sum c] at h1
    linarith
  refine ⟨?_, fun i => ?_⟩
  · have h0 := hmain 0
    simp only [↓reduceIte] at h0
    exact (mul_eq_zero.mp h0).resolve_left hr.ne'
  · have hi := hmain i.succ
    simpa only [Fin.succ_ne_zero, ↓reduceIte] using hi

private theorem radial_chain_pd {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioi 0)) :
    ContDiffOn ℝ ∞ (fun y => f (spatialRadius y)) exteriorDomain ∧
    (∀ x ∈ exteriorDomain, pd 0 (fun y => f (spatialRadius y)) x = 0) ∧
    (∀ x ∈ exteriorDomain, ∀ i : Fin 3,
      spatialRadius x * pd i.succ (fun y => f (spatialRadius y)) x =
        deriv f (spatialRadius x) * x i.succ) := by
  have hcomp_sm : ContDiffOn ℝ ∞ (fun y => f (spatialRadius y)) exteriorDomain :=
    hf.comp contDiffOn_spatialRadius fun y hy => Real.sqrt_pos.mpr hy
  have hpd_chain : ∀ x ∈ exteriorDomain, ∀ c : Fin 4,
      pd c (fun y => f (spatialRadius y)) x = deriv f (spatialRadius x) * pd c spatialRadius x := by
    intro x hx c
    have hr : 0 < spatialRadius x := Real.sqrt_pos.mpr hx
    have hf_at : HasDerivAt f (deriv f (spatialRadius x)) (spatialRadius x) :=
      ((hf.contDiffAt (isOpen_Ioi.mem_nhds hr)).differentiableAt (by simp)).hasDerivAt
    have hr_at : HasFDerivAt spatialRadius (fderiv ℝ spatialRadius x) x :=
      (differentiableAt_of_smoothOn exteriorDomain_isOpen contDiffOn_spatialRadius hx).hasFDerivAt
    have hcomp := hf_at.comp_hasFDerivAt x hr_at
    change fderiv ℝ (f ∘ spatialRadius) x (Pi.single c 1) = _
    rw [hcomp.fderiv]
    rfl
  refine ⟨hcomp_sm, fun x hx => ?_, fun x hx i => ?_⟩
  · rw [hpd_chain x hx 0, (pd_spatialRadius hx).1, mul_zero]
  · rw [hpd_chain x hx i.succ]
    have hi := (pd_spatialRadius hx).2 i
    linear_combination deriv f (spatialRadius x) * hi

private theorem contDiffOn_deriv_Ioi {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioi 0)) :
    ContDiffOn ℝ ∞ (deriv f) (Ioi 0) := by
  have heq : ∀ t ∈ Ioi (0 : ℝ), deriv f t = fderiv ℝ f t 1 := fun t ht => by
    have hd := ((hf.contDiffAt (isOpen_Ioi.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
    rw [hd.hasFDerivAt.fderiv]
    simp
  exact ((hf.fderiv_of_isOpen isOpen_Ioi (by simp)).clm_apply contDiffOn_const).congr heq

private theorem radial_second_pd_and_laplacian {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioi 0))
    {x : Coordinates} (hx : x ∈ exteriorDomain) :
    (∀ i j : Fin 3,
      spatialRadius x ^ 3 * pd i.succ (pd j.succ (fun y => f (spatialRadius y))) x =
        (spatialRadius x * deriv (deriv f) (spatialRadius x) - deriv f (spatialRadius x)) *
          (x i.succ * x j.succ) +
        (if i = j then spatialRadius x ^ 2 * deriv f (spatialRadius x) else 0)) ∧
    spatialRadius x * spatialLaplacian (fun y => f (spatialRadius y)) x =
      spatialRadius x * deriv (deriv f) (spatialRadius x) + 2 * deriv f (spatialRadius x) := by
  have hr : 0 < spatialRadius x := Real.sqrt_pos.mpr hx
  have hf1 : ContDiffOn ℝ ∞ (deriv f) (Ioi 0) := contDiffOn_deriv_Ioi hf
  let g : ℝ → ℝ := fun t => deriv f t / t
  have hg : ContDiffOn ℝ ∞ g (Ioi 0) := hf1.div contDiffOn_id fun t ht => ne_of_gt ht
  have hg_chain := radial_chain_pd hg
  have hg_deriv : deriv g (spatialRadius x) =
      (deriv (deriv f) (spatialRadius x) * spatialRadius x - deriv f (spatialRadius x)) /
        spatialRadius x ^ 2 := by
    have hf1_at : HasDerivAt (deriv f) (deriv (deriv f) (spatialRadius x)) (spatialRadius x) :=
      ((hf1.contDiffAt (isOpen_Ioi.mem_nhds hr)).differentiableAt (by simp)).hasDerivAt
    have hd := hf1_at.fun_div (hasDerivAt_id' (spatialRadius x)) hr.ne'
    simpa only [g, mul_one] using hd.deriv
  have hpd2 : ∀ i j : Fin 3,
      spatialRadius x ^ 3 * pd i.succ (pd j.succ (fun y => f (spatialRadius y))) x =
        (spatialRadius x * deriv (deriv f) (spatialRadius x) - deriv f (spatialRadius x)) *
          (x i.succ * x j.succ) +
        (if i = j then spatialRadius x ^ 2 * deriv f (spatialRadius x) else 0) := by
    intro i j
    have hcongr : ∀ y ∈ exteriorDomain,
        pd j.succ (fun z => f (spatialRadius z)) y = g (spatialRadius y) * y j.succ := by
      intro y hy
      have hry : 0 < spatialRadius y := Real.sqrt_pos.mpr hy
      have hch := (radial_chain_pd hf).2.2 y hy j
      dsimp only [g]
      field_simp [hry.ne']
      linarith
    have hdiff_g : DifferentiableAt ℝ (fun y => g (spatialRadius y)) x :=
      differentiableAt_of_smoothOn exteriorDomain_isOpen hg_chain.1 hx
    have hdiff_xj : DifferentiableAt ℝ (fun y : Coordinates => y j.succ) x :=
      (ContinuousLinearMap.proj j.succ : Coordinates →L[ℝ] ℝ).differentiableAt
    rw [pd_congr exteriorDomain_isOpen hcongr hx i.succ, pd_mul hdiff_g hdiff_xj i.succ, pd_coord]
    have hpd_g : spatialRadius x * pd i.succ (fun y => g (spatialRadius y)) x =
        deriv g (spatialRadius x) * x i.succ := hg_chain.2.2 x hx i
    have hmul_g : spatialRadius x ^ 3 * pd i.succ (fun y => g (spatialRadius y)) x =
        (spatialRadius x * deriv (deriv f) (spatialRadius x) - deriv f (spatialRadius x)) *
          x i.succ := by
      have h1 : spatialRadius x ^ 3 * pd i.succ (fun y => g (spatialRadius y)) x =
          spatialRadius x ^ 2 * (spatialRadius x * pd i.succ (fun y => g (spatialRadius y)) x) := by
        ring
      rw [h1, hpd_g, hg_deriv]
      field_simp [hr.ne']
    have hmul_g0 : spatialRadius x ^ 3 * g (spatialRadius x) =
        spatialRadius x ^ 2 * deriv f (spatialRadius x) := by
      dsimp only [g]
      field_simp [hr.ne']
    have hsucc_eq : (i.succ = j.succ) ↔ (i = j) := Fin.succ_inj
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, mul_one]
      linear_combination x i.succ * hmul_g + hmul_g0
    · have hne : i.succ ≠ j.succ := fun he => hij (hsucc_eq.mp he)
      simp only [hne, hij, ↓reduceIte, mul_zero, add_zero]
      linear_combination x j.succ * hmul_g
  refine ⟨hpd2, ?_⟩
  have h11 := hpd2 0 0
  have h22 := hpd2 1 1
  have h33 := hpd2 2 2
  simp only [↓reduceIte] at h11 h22 h33
  change spatialRadius x ^ 3 * pd 1 (pd 1 (fun y => f (spatialRadius y))) x =
    (spatialRadius x * deriv (deriv f) (spatialRadius x) - deriv f (spatialRadius x)) *
      (x 1 * x 1) + spatialRadius x ^ 2 * deriv f (spatialRadius x) at h11
  change spatialRadius x ^ 3 * pd 2 (pd 2 (fun y => f (spatialRadius y))) x =
    (spatialRadius x * deriv (deriv f) (spatialRadius x) - deriv f (spatialRadius x)) *
      (x 2 * x 2) + spatialRadius x ^ 2 * deriv f (spatialRadius x) at h22
  change spatialRadius x ^ 3 * pd 3 (pd 3 (fun y => f (spatialRadius y))) x =
    (spatialRadius x * deriv (deriv f) (spatialRadius x) - deriv f (spatialRadius x)) *
      (x 3 * x 3) + spatialRadius x ^ 2 * deriv f (spatialRadius x) at h33
  have hsq : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = spatialRadius x ^ 2 := (Real.sq_sqrt hx.le).symm
  have hcube : spatialRadius x ^ 2 *
      (spatialRadius x * spatialLaplacian (fun y => f (spatialRadius y)) x) =
      spatialRadius x ^ 2 *
        (spatialRadius x * deriv (deriv f) (spatialRadius x) + 2 * deriv f (spatialRadius x)) := by
    unfold spatialLaplacian
    linear_combination h11 + h22 + h33 +
      (spatialRadius x * deriv (deriv f) (spatialRadius x) - deriv f (spatialRadius x)) * hsq
  exact mul_left_cancel₀ (pow_ne_zero 2 hr.ne') hcube

private theorem staticYukawaProfile_smooth_and_derivs (c b : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ContDiffOn ℝ ∞ (staticYukawaProfile c b lam) (Ioi 0) ∧
    (∀ {r : ℝ}, 0 < r →
      r ^ 2 * deriv (staticYukawaProfile c b lam) r =
        c + b * Real.exp (-(r / lam)) * (1 + r / lam)) ∧
    (∀ {r : ℝ}, 0 < r →
      lam ^ 2 * (r * deriv (deriv (staticYukawaProfile c b lam)) r +
          2 * deriv (staticYukawaProfile c b lam) r) =
        -b * Real.exp (-(r / lam))) := by
  let f : ℝ → ℝ := staticYukawaProfile c b lam
  let g : ℝ → ℝ := fun t => -(c + b * Real.exp (-(t / lam)))
  have hf_sm : ContDiffOn ℝ ∞ f (Ioi 0) := by
    have hg_sm : ContDiff ℝ ∞ g :=
      (contDiff_const.add (contDiff_const.mul
        (Real.contDiff_exp.comp ((contDiff_id.div_const lam).neg)))).neg
    exact hg_sm.contDiffOn.div contDiffOn_id fun t ht => ne_of_gt ht
  have hf1_sm : ContDiffOn ℝ ∞ (deriv f) (Ioi 0) := contDiffOn_deriv_Ioi hf_sm
  have hg1 : ∀ t : ℝ, HasDerivAt g ((b / lam) * Real.exp (-(t / lam))) t := fun t => by
    have h1 : HasDerivAt (fun u : ℝ => -(u / lam)) (-(1 / lam)) t :=
      ((hasDerivAt_id t).div_const lam).neg
    have h2 : HasDerivAt (fun u : ℝ => Real.exp (-(u / lam)))
        (Real.exp (-(t / lam)) * -(1 / lam)) t := h1.exp
    have h3 := ((h2.const_mul b).const_add c).neg
    convert h3 using 1
    ring
  have hg1_eq : deriv g = fun t => (b / lam) * Real.exp (-(t / lam)) :=
    funext fun t => (hg1 t).deriv
  have hg2 : ∀ t : ℝ, HasDerivAt (deriv g) (-(b / lam ^ 2) * Real.exp (-(t / lam))) t := fun t => by
    rw [hg1_eq]
    have h1 : HasDerivAt (fun u : ℝ => -(u / lam)) (-(1 / lam)) t :=
      ((hasDerivAt_id t).div_const lam).neg
    have h2 := (h1.exp).const_mul (b / lam)
    convert h2 using 1
    ring
  have hmul_eq : ∀ t ∈ Ioi (0 : ℝ), t * f t = g t := fun t ht => by
    dsimp only [f, g, staticYukawaProfile]
    exact mul_div_cancel₀ _ ht.ne'
  have hprod1 : ∀ t ∈ Ioi (0 : ℝ), f t + t * deriv f t = deriv g t := by
    intro t ht
    have hf_at : HasDerivAt f (deriv f t) t :=
      ((hf_sm.contDiffAt (isOpen_Ioi.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
    have htf : HasDerivAt (fun u => u * f u) (1 * f t + t * deriv f t) t :=
      (hasDerivAt_id t).fun_mul hf_at
    have hEv : (fun u => u * f u) =ᶠ[𝓝 t] g :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht) hmul_eq
    have hEq := (htf.congr_of_eventuallyEq hEv.symm).unique (hg1 t)
    rw [← (hg1 t).deriv] at hEq
    linarith
  refine ⟨hf_sm, ?_, ?_⟩
  · intro r hr
    have h1 := hprod1 r hr
    rw [hg1_eq] at h1
    have h2 : r * (f r + r * deriv f r) = r * ((b / lam) * Real.exp (-(r / lam))) :=
      congrArg (r * ·) h1
    have hrf : r * f r = -(c + b * Real.exp (-(r / lam))) := hmul_eq r hr
    have h3 : r ^ 2 * deriv f r = r * ((b / lam) * Real.exp (-(r / lam))) - r * f r := by
      linear_combination h2
    rw [h3, hrf]
    ring
  · intro r hr
    have hr' : r ∈ Ioi (0 : ℝ) := hr
    have hf_at : HasDerivAt f (deriv f r) r :=
      ((hf_sm.contDiffAt (isOpen_Ioi.mem_nhds hr')).differentiableAt (by simp)).hasDerivAt
    have hf1_at : HasDerivAt (deriv f) (deriv (deriv f) r) r :=
      ((hf1_sm.contDiffAt (isOpen_Ioi.mem_nhds hr')).differentiableAt (by simp)).hasDerivAt
    have hlhs : HasDerivAt (fun u => f u + u * deriv f u)
        (deriv f r + (1 * deriv f r + r * deriv (deriv f) r)) r :=
      hf_at.fun_add ((hasDerivAt_id' r).fun_mul hf1_at)
    have hEv : (fun u => f u + u * deriv f u) =ᶠ[𝓝 r] deriv g :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hr') hprod1
    have hEq := (hlhs.congr_of_eventuallyEq hEv.symm).unique (hg2 r)
    have hmul := congrArg (lam ^ 2 * ·) hEq
    have hcancel : lam ^ 2 * (-(b / lam ^ 2) * Real.exp (-(r / lam))) =
        -b * Real.exp (-(r / lam)) := by
      field_simp [hlam.ne']
    linarith

private theorem spatialLaplacian_staticYukawaProfile (c b : ℝ) {lam : ℝ} (hlam : 0 < lam)
    {x : Coordinates} (hx : x ∈ exteriorDomain) :
    spatialLaplacian (fun y => staticYukawaProfile c b lam (spatialRadius y)) x =
      staticYukawaProfile 0 (b / lam ^ 2) lam (spatialRadius x) := by
  have hr : 0 < spatialRadius x := Real.sqrt_pos.mpr hx
  obtain ⟨hsm, _, hlap_ode⟩ := staticYukawaProfile_smooth_and_derivs c b hlam
  have hrad := (radial_second_pd_and_laplacian hsm hx).2
  have hode := hlap_ode hr
  have hmul : lam ^ 2 * (spatialRadius x *
      spatialLaplacian (fun y => staticYukawaProfile c b lam (spatialRadius y)) x) =
      lam ^ 2 * (spatialRadius x * staticYukawaProfile 0 (b / lam ^ 2) lam (spatialRadius x)) := by
    rw [hrad, hode]
    unfold staticYukawaProfile
    field_simp [hr.ne', hlam.ne']
    ring
  exact mul_left_cancel₀ hr.ne' (mul_left_cancel₀ (pow_ne_zero 2 hlam.ne') hmul)

private theorem tendsto_mul_staticYukawaProfile (c b : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun r : ℝ => r * staticYukawaProfile c b lam r) (𝓝[>] 0) (𝓝 (-(c + b))) ∧
    Tendsto (fun r : ℝ => r * staticYukawaProfile c b lam r) atTop (𝓝 (-c)) := by
  let g : ℝ → ℝ := fun r => -(c + b * Real.exp (-(r / lam)))
  have heq_pos : ∀ r : ℝ, 0 < r → r * staticYukawaProfile c b lam r = g r := fun r hr => by
    dsimp only [g, staticYukawaProfile]
    exact mul_div_cancel₀ _ hr.ne'
  constructor
  · have hg_cont : ContinuousAt g 0 := by fun_prop
    have hg0 : g 0 = -(c + b) := by simp [g]
    have hgt : Tendsto g (𝓝[>] 0) (𝓝 (-(c + b))) := by
      rw [← hg0]
      exact hg_cont.tendsto.mono_left nhdsWithin_le_nhds
    refine hgt.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (heq_pos r hr).symm
  · have hdiv : Tendsto (fun r : ℝ => r / lam) atTop atTop :=
      tendsto_id.atTop_div_const hlam
    have hexp : Tendsto (fun r : ℝ => Real.exp (-(r / lam))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hdiv)
    have hgt : Tendsto g atTop (𝓝 (-c)) := by
      have h1 := ((hexp.const_mul b).const_add c).neg
      simpa only [g, mul_zero, add_zero] using h1
    refine hgt.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact (heq_pos r hr).symm

theorem higherCurvature_static_spherical_yukawa_family
    {G M α cPhi cPsi bPhi bPsi lam : ℝ} (hlam : 0 < lam) :
    let h := staticSphericalYukawaPerturbation cPhi cPsi bPhi bPsi lam
    ((∀ x ∈ exteriorDomain, ∀ a b : Fin 4, linHigherCurvatureOp α h a b x = 0) ↔
      cPhi = cPsi ∧ ((bPhi = 0 ∧ bPsi = 0) ∨ (0 < α ∧ lam = yukawaRange α ∧ bPsi = -bPhi))) ∧
    (0 < α → lam = yukawaRange α →
      (((∀ x ∈ exteriorDomain, ∀ a b : Fin 4, linHigherCurvatureOp α h a b x = 0) ∧
        (∀ r : ℝ, 0 < r →
          4 * Real.pi * r ^ 2 *
            (pd 1 (fun x => staticYukawaProfile cPhi bPhi lam (spatialRadius x)) ![0, r, 0, 0] +
              pd 1 (fun x => staticYukawaProfile cPsi bPsi lam (spatialRadius x)) ![0, r, 0, 0]) =
            8 * Real.pi * G * M) ∧
        Tendsto
          (fun r : ℝ => 4 * Real.pi * r ^ 2 * pd 1 (linScalarCurvature h) ![0, r, 0, 0])
          (𝓝[>] 0) (𝓝 (-(8 * Real.pi * G * M / (3 * α))))) ↔
        (cPhi = G * M ∧ cPsi = G * M ∧ bPhi = G * M / 3 ∧ bPsi = -(G * M / 3))) ∧
      (∀ r : ℝ, 0 < r →
        staticYukawaProfile (G * M) (G * M / 3) lam r +
            staticYukawaProfile (G * M) (-(G * M / 3)) lam r =
          -(2 * G * M / r) ∧
        (3 + Real.exp (-(r / lam))) * staticYukawaProfile (G * M) (-(G * M / 3)) lam r =
          (3 - Real.exp (-(r / lam))) * staticYukawaProfile (G * M) (G * M / 3) lam r) ∧
      Tendsto (fun r : ℝ => r * staticYukawaProfile (G * M) (G * M / 3) lam r)
        (𝓝[>] 0) (𝓝 (-(4 / 3) * G * M)) ∧
      Tendsto (fun r : ℝ => r * staticYukawaProfile (G * M) (-(G * M / 3)) lam r)
        (𝓝[>] 0) (𝓝 (-(2 / 3) * G * M)) ∧
      Tendsto (fun r : ℝ => r * staticYukawaProfile (G * M) (G * M / 3) lam r)
        atTop (𝓝 (-(G * M))) ∧
      Tendsto (fun r : ℝ => r * staticYukawaProfile (G * M) (-(G * M / 3)) lam r)
        atTop (𝓝 (-(G * M)))) := by
  intro h
  let Φ : Coordinates → ℝ := fun x => staticYukawaProfile cPhi bPhi lam (spatialRadius x)
  let Ψ : Coordinates → ℝ := fun x => staticYukawaProfile cPsi bPsi lam (spatialRadius x)
  have hΦ_sm1 := (staticYukawaProfile_smooth_and_derivs cPhi bPhi hlam).1
  have hΨ_sm1 := (staticYukawaProfile_smooth_and_derivs cPsi bPsi hlam).1
  have hΦ_ch := radial_chain_pd hΦ_sm1
  have hΨ_ch := radial_chain_pd hΨ_sm1
  have hstatic := staticIsotropic_linHigherCurvatureOp_eq exteriorDomain_isOpen
    hΦ_ch.1 hΨ_ch.1 hΦ_ch.2.1 hΨ_ch.2.1 α
  let bR : ℝ := (4 * bPsi - 2 * bPhi) / lam ^ 2
  have hR_eq : ∀ x ∈ exteriorDomain,
      linScalarCurvature h x = staticYukawaProfile 0 bR lam (spatialRadius x) := by
    intro x hx
    have h1 : linScalarCurvature h x = 4 * spatialLaplacian Ψ x - 2 * spatialLaplacian Φ x :=
      (hstatic x hx).2.1
    rw [h1, spatialLaplacian_staticYukawaProfile cPsi bPsi hlam hx,
      spatialLaplacian_staticYukawaProfile cPhi bPhi hlam hx]
    unfold staticYukawaProfile
    dsimp only [bR]
    ring
  have hlapR_eq : ∀ x ∈ exteriorDomain,
      spatialLaplacian (linScalarCurvature h) x =
        staticYukawaProfile 0 (bR / lam ^ 2) lam (spatialRadius x) := by
    intro x hx
    have heq : spatialLaplacian (linScalarCurvature h) x =
        spatialLaplacian (fun y => staticYukawaProfile 0 bR lam (spatialRadius y)) x := by
      unfold spatialLaplacian
      have hp : ∀ c : Fin 4, pd c (pd c (linScalarCurvature h)) x =
          pd c (pd c (fun y => staticYukawaProfile 0 bR lam (spatialRadius y))) x := fun c =>
        pd_congr exteriorDomain_isOpen
          (fun y hy => pd_congr exteriorDomain_isOpen hR_eq hy c) hx c
      rw [hp 1, hp 2, hp 3]
    rw [heq, spatialLaplacian_staticYukawaProfile 0 bR hlam hx]
  have h00_eq : ∀ x ∈ exteriorDomain,
      linHigherCurvatureOp α h 0 0 x =
        -((2 * bPsi * lam ^ 2 - α * (4 * bPsi - 2 * bPhi)) / lam ^ 4) *
          Real.exp (-(spatialRadius x / lam)) / spatialRadius x := by
    intro x hx
    have h1 : linHigherCurvatureOp α h 0 0 x =
        2 * spatialLaplacian Ψ x - α * spatialLaplacian (linScalarCurvature h) x :=
      (hstatic x hx).2.2.1
    rw [h1, spatialLaplacian_staticYukawaProfile cPsi bPsi hlam hx, hlapR_eq x hx]
    unfold staticYukawaProfile
    dsimp only [bR]
    have hr : 0 < spatialRadius x := Real.sqrt_pos.mpr hx
    field_simp [hlam.ne', hr.ne']
    ring
  let cW : ℝ := cPsi - cPhi
  let bW : ℝ := bPsi - bPhi - α * bR
  let W : Coordinates → ℝ := fun x => staticYukawaProfile cW bW lam (spatialRadius x)
  have hW_eq : ∀ x ∈ exteriorDomain,
      Ψ x - Φ x - α * linScalarCurvature h x = W x := by
    intro x hx
    rw [hR_eq x hx]
    dsimp only [Ψ, Φ, W, cW, bW]
    unfold staticYukawaProfile
    ring
  have hij_eq : ∀ x ∈ exteriorDomain, ∀ i j : Fin 3,
      linHigherCurvatureOp α h i.succ j.succ x =
        pd i.succ (pd j.succ W) x - (if i = j then spatialLaplacian W x else 0) := by
    intro x hx i j
    have h1 : linHigherCurvatureOp α h i.succ j.succ x =
        pd i.succ (pd j.succ (fun y => Ψ y - Φ y - α * linScalarCurvature h y)) x -
          (if i = j then
            spatialLaplacian (fun y => Ψ y - Φ y - α * linScalarCurvature h y) x
          else 0) :=
      (hstatic x hx).2.2.2.2.1 i j
    have hpd : pd i.succ (pd j.succ (fun y => Ψ y - Φ y - α * linScalarCurvature h y)) x =
        pd i.succ (pd j.succ W) x :=
      pd_congr exteriorDomain_isOpen
        (fun y hy => pd_congr exteriorDomain_isOpen hW_eq hy j.succ) hx i.succ
    have hlap : spatialLaplacian (fun y => Ψ y - Φ y - α * linScalarCurvature h y) x =
        spatialLaplacian W x := by
      unfold spatialLaplacian
      have hp : ∀ c : Fin 4,
          pd c (pd c (fun y => Ψ y - Φ y - α * linScalarCurvature h y)) x =
            pd c (pd c W) x := fun c =>
        pd_congr exteriorDomain_isOpen
          (fun y hy => pd_congr exteriorDomain_isOpen hW_eq hy c) hx c
      rw [hp 1, hp 2, hp 3]
    rw [h1, hpd, hlap]
  have hpart1 :
      (∀ x ∈ exteriorDomain, ∀ a b : Fin 4, linHigherCurvatureOp α h a b x = 0) ↔
        cPhi = cPsi ∧
          ((bPhi = 0 ∧ bPsi = 0) ∨ (0 < α ∧ lam = yukawaRange α ∧ bPsi = -bPhi)) := by
    constructor
    · intro hzero
      have h11_at : ∀ r : ℝ, 0 < r →
          cW + bW * Real.exp (-(r / lam)) * (1 + r / lam) = 0 := by
        intro r hr
        have hax := axisPoint_mem_exteriorDomain hr
        have h11 := hij_eq ![0, r, 0, 0] hax.1 0 0
        rw [hzero ![0, r, 0, 0] hax.1 (Fin.succ 0) (Fin.succ 0)] at h11
        simp only [↓reduceIte] at h11
        change 0 = pd 1 (pd 1 W) ![0, r, 0, 0] - spatialLaplacian W ![0, r, 0, 0] at h11
        obtain ⟨hW_sm, hW_d1, _⟩ := staticYukawaProfile_smooth_and_derivs cW bW hlam
        have hrad := radial_second_pd_and_laplacian hW_sm hax.1
        have hrad11 := hrad.1 0 0
        have hradL := hrad.2
        simp only [↓reduceIte, hax.2] at hrad11 hradL
        change r ^ 3 * pd 1 (pd 1 W) ![0, r, 0, 0] =
          (r * deriv (deriv (staticYukawaProfile cW bW lam)) r -
            deriv (staticYukawaProfile cW bW lam) r) * (r * r) +
          r ^ 2 * deriv (staticYukawaProfile cW bW lam) r at hrad11
        change r * spatialLaplacian W ![0, r, 0, 0] =
          r * deriv (deriv (staticYukawaProfile cW bW lam)) r +
            2 * deriv (staticYukawaProfile cW bW lam) r at hradL
        have hdiff0 : r ^ 3 * (pd 1 (pd 1 W) ![0, r, 0, 0] - spatialLaplacian W ![0, r, 0, 0]) =
            0 := by
          rw [← h11, mul_zero]
        have hderiv0 : r ^ 2 * deriv (staticYukawaProfile cW bW lam) r = 0 := by
          linear_combination -(1 / 2 : ℝ) * (hdiff0 - hrad11 + r ^ 2 * hradL)
        rw [hW_d1 hr] at hderiv0
        exact hderiv0
      have heq1 := h11_at lam hlam
      have heq2 := h11_at (2 * lam) (by positivity)
      have hdiv1 : lam / lam = 1 := div_self hlam.ne'
      have hdiv2 : (2 * lam) / lam = 2 := by field_simp [hlam.ne']
      rw [hdiv1] at heq1
      rw [hdiv2] at heq2
      have hbW_mul : bW * (2 * Real.exp (-1) - 3 * Real.exp (-2)) = 0 := by linarith
      have hexp_pos : 0 < 2 * Real.exp (-1) - 3 * Real.exp (-2) := by
        have he1 : (2 : ℝ) < Real.exp 1 := by
          have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
          linarith
        have hmul : Real.exp 2 * (2 * Real.exp (-1) - 3 * Real.exp (-2)) = 2 * Real.exp 1 - 3 := by
          rw [mul_sub, show Real.exp 2 * (2 * Real.exp (-1)) = 2 * (Real.exp 2 * Real.exp (-1)) by
              ring,
            show Real.exp 2 * (3 * Real.exp (-2)) = 3 * (Real.exp 2 * Real.exp (-2)) by ring,
            ← Real.exp_add, ← Real.exp_add]
          norm_num
        have hpos2 : 0 < Real.exp 2 := Real.exp_pos 2
        nlinarith
      have hbW0 : bW = 0 := (mul_eq_zero.mp hbW_mul).resolve_right hexp_pos.ne'
      have hcW0 : cW = 0 := by rw [hbW0, zero_mul, zero_mul, add_zero] at heq1; exact heq1
      have hax1 := axisPoint_mem_exteriorDomain hlam
      have h00_val := h00_eq ![0, lam, 0, 0] hax1.1
      rw [hzero ![0, lam, 0, 0] hax1.1 0 0, hax1.2] at h00_val
      have hnum00 : 2 * bPsi * lam ^ 2 - α * (4 * bPsi - 2 * bPhi) = 0 := by
        have hfact : -(2 * bPsi * lam ^ 2 - α * (4 * bPsi - 2 * bPhi)) *
            (Real.exp (-(lam / lam)) / lam ^ 5) = 0 := by
          have : -((2 * bPsi * lam ^ 2 - α * (4 * bPsi - 2 * bPhi)) / lam ^ 4) *
              Real.exp (-(lam / lam)) / lam =
              -(2 * bPsi * lam ^ 2 - α * (4 * bPsi - 2 * bPhi)) *
                (Real.exp (-(lam / lam)) / lam ^ 5) := by
            field_simp [hlam.ne']
          rw [← this]
          exact h00_val.symm
        have hnz : Real.exp (-(lam / lam)) / lam ^ 5 ≠ 0 :=
          div_ne_zero (Real.exp_ne_zero _) (pow_ne_zero 5 hlam.ne')
        have hneg0 := (mul_eq_zero.mp hfact).resolve_right hnz
        linarith
      have hnumW : (bPsi - bPhi) * lam ^ 2 - α * (4 * bPsi - 2 * bPhi) = 0 := by
        have hmul := congrArg (lam ^ 2 * ·) hbW0
        dsimp only [bW, bR] at hmul
        have heq : lam ^ 2 * (bPsi - bPhi - α * ((4 * bPsi - 2 * bPhi) / lam ^ 2)) =
            (bPsi - bPhi) * lam ^ 2 - α * (4 * bPsi - 2 * bPhi) := by
          field_simp [hlam.ne']
        rw [heq, mul_zero] at hmul
        exact hmul
      have hsum_b : (bPhi + bPsi) * lam ^ 2 = 0 := by linarith
      have hbPsi_eq : bPsi = -bPhi := by
        have := (mul_eq_zero.mp hsum_b).resolve_right (pow_ne_zero 2 hlam.ne')
        linarith
      refine ⟨by dsimp only [cW] at hcW0; linarith, ?_⟩
      by_cases hbPhi0 : bPhi = 0
      · exact Or.inl ⟨hbPhi0, by rw [hbPsi_eq, hbPhi0, neg_zero]⟩
      · right
        have hα_eq : bPhi * (3 * α - lam ^ 2) = 0 := by
          rw [hbPsi_eq] at hnum00
          linarith
        have h3α : 3 * α = lam ^ 2 := by
          have := (mul_eq_zero.mp hα_eq).resolve_left hbPhi0
          linarith
        have hα_pos : 0 < α := by nlinarith [sq_pos_of_pos hlam]
        refine ⟨hα_pos, ?_, hbPsi_eq⟩
        unfold yukawaRange
        rw [h3α, Real.sqrt_sq hlam.le]
    · rintro ⟨hcEq, hbranch⟩
      have h00_coeff : 2 * bPsi * lam ^ 2 - α * (4 * bPsi - 2 * bPhi) = 0 := by
        rcases hbranch with ⟨rfl, rfl⟩ | ⟨hα, hlam_eq, rfl⟩
        · ring
        · have h3α : lam ^ 2 = 3 * α := by
            rw [hlam_eq, yukawaRange, Real.sq_sqrt (by linarith)]
          linear_combination -2 * bPhi * h3α
      have hcW0 : cW = 0 := by dsimp only [cW]; linarith
      have hbW0 : bW = 0 := by
        dsimp only [bW, bR]
        rcases hbranch with ⟨rfl, rfl⟩ | ⟨hα, hlam_eq, rfl⟩
        · simp
        · have h3α : lam ^ 2 = 3 * α := by
            rw [hlam_eq, yukawaRange, Real.sq_sqrt (by linarith)]
          field_simp [hlam.ne']
          linear_combination -2 * bPhi * h3α
      have hW0 : ∀ y : Coordinates, W y = 0 := fun y => by
        dsimp only [W]
        rw [hcW0, hbW0]
        simp [staticYukawaProfile]
      intro x hx a b
      refine Fin.cases ?_ (fun i => ?_) a
      · refine Fin.cases ?_ (fun j => ?_) b
        · rw [h00_eq x hx, h00_coeff]
          simp
        · exact ((hstatic x hx).2.2.2.1 j).1
      · refine Fin.cases ?_ (fun j => ?_) b
        · exact ((hstatic x hx).2.2.2.1 i).2
        · rw [hij_eq x hx i j]
          have hpd0 : ∀ c d : Fin 4, pd c (pd d W) x = 0 := fun c d => by
            rw [pd_congr exteriorDomain_isOpen
              (fun y hy => by rw [pd_congr exteriorDomain_isOpen (fun z _ => hW0 z) hy d,
                pd_const]) hx c, pd_const]
          have hlap0 : spatialLaplacian W x = 0 := by
            unfold spatialLaplacian
            rw [hpd0 1 1, hpd0 2 2, hpd0 3 3]
            ring
          rw [hpd0 i.succ j.succ, hlap0]
          split_ifs <;> ring
  refine ⟨hpart1, ?_⟩
  intro hα hlam_eq
  have h3α : lam ^ 2 = 3 * α := by
    rw [hlam_eq, yukawaRange, Real.sq_sqrt (by linarith)]
  have hpd1_prof : ∀ (c b r : ℝ), 0 < r →
      4 * Real.pi * r ^ 2 *
        pd 1 (fun x => staticYukawaProfile c b lam (spatialRadius x)) ![0, r, 0, 0] =
      4 * Real.pi * (c + b * Real.exp (-(r / lam)) * (1 + r / lam)) := by
    intro c b r hr
    have hax := axisPoint_mem_exteriorDomain hr
    obtain ⟨hsm, hd1, _⟩ := staticYukawaProfile_smooth_and_derivs c b hlam
    have hch := (radial_chain_pd hsm).2.2 ![0, r, 0, 0] hax.1 0
    simp only [hax.2] at hch
    change r * pd 1 (fun x => staticYukawaProfile c b lam (spatialRadius x)) ![0, r, 0, 0] =
      deriv (staticYukawaProfile c b lam) r * r at hch
    have hpd : pd 1 (fun x => staticYukawaProfile c b lam (spatialRadius x)) ![0, r, 0, 0] =
        deriv (staticYukawaProfile c b lam) r := by
      exact mul_left_cancel₀ hr.ne' (by linarith)
    rw [hpd, show 4 * Real.pi * r ^ 2 * deriv (staticYukawaProfile c b lam) r =
        4 * Real.pi * (r ^ 2 * deriv (staticYukawaProfile c b lam) r) by ring, hd1 hr]
  have hR_tendsto :
      Tendsto (fun r : ℝ => 4 * Real.pi * r ^ 2 * pd 1 (linScalarCurvature h) ![0, r, 0, 0])
        (𝓝[>] 0) (𝓝 (4 * Real.pi * bR)) := by
    have hcont : ContinuousAt
        (fun r : ℝ => 4 * Real.pi * (bR * Real.exp (-(r / lam)) * (1 + r / lam))) 0 := by
      fun_prop
    have hval0 : 4 * Real.pi * (bR * Real.exp (-(0 / lam)) * (1 + 0 / lam)) = 4 * Real.pi * bR := by
      simp
    have ht : Tendsto
        (fun r : ℝ => 4 * Real.pi * (bR * Real.exp (-(r / lam)) * (1 + r / lam)))
        (𝓝[>] 0) (𝓝 (4 * Real.pi * bR)) := by
      rw [← hval0]
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hax := axisPoint_mem_exteriorDomain hr
    have hpdR : pd 1 (linScalarCurvature h) ![0, r, 0, 0] =
        pd 1 (fun y => staticYukawaProfile 0 bR lam (spatialRadius y)) ![0, r, 0, 0] :=
      pd_congr exteriorDomain_isOpen hR_eq hax.1 1
    rw [hpdR, hpd1_prof 0 bR r hr, zero_add]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · rintro ⟨hvac, hflux, htend⟩
      obtain ⟨hcEq, hbr⟩ := hpart1.mp hvac
      have hbPsi_eq : bPsi = -bPhi := by
        rcases hbr with ⟨rfl, rfl⟩ | ⟨_, _, hneg⟩
        · simp
        · exact hneg
      have hflux1 := hflux 1 one_pos
      have hpPhi := hpd1_prof cPhi bPhi 1 one_pos
      have hpPsi := hpd1_prof cPsi bPsi 1 one_pos
      have hflux_val : 4 * Real.pi * (cPhi + cPsi) = 8 * Real.pi * G * M := by
        have hsum : 4 * Real.pi * 1 ^ 2 *
            (pd 1 (fun x => staticYukawaProfile cPhi bPhi lam (spatialRadius x)) ![0, 1, 0, 0] +
              pd 1 (fun x => staticYukawaProfile cPsi bPsi lam (spatialRadius x)) ![0, 1, 0, 0]) =
            4 * Real.pi * (cPhi + bPhi * Real.exp (-(1 / lam)) * (1 + 1 / lam)) +
            4 * Real.pi * (cPsi + bPsi * Real.exp (-(1 / lam)) * (1 + 1 / lam)) := by
          linear_combination hpPhi + hpPsi
        rw [hflux1, hbPsi_eq] at hsum
        linarith
      have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
      have hcPhi_eq : cPhi = G * M := by
        have h8π : 8 * Real.pi ≠ 0 := mul_ne_zero (by norm_num) hπ
        exact mul_left_cancel₀ h8π (by linear_combination hflux_val + 4 * Real.pi * hcEq)
      have hlim_eq : 4 * Real.pi * bR = -(8 * Real.pi * G * M / (3 * α)) :=
        tendsto_nhds_unique hR_tendsto htend
      have hbR_val : bR = -(2 * bPhi / α) := by
        dsimp only [bR]
        rw [hbPsi_eq, h3α]
        field_simp [hα.ne']
        ring
      rw [hbR_val] at hlim_eq
      have hbPhi_eq : bPhi = G * M / 3 := by
        have h8π : 8 * Real.pi ≠ 0 := mul_ne_zero (by norm_num) hπ
        have hmul := congrArg (α * ·) hlim_eq
        have hl : α * (4 * Real.pi * -(2 * bPhi / α)) = -(8 * Real.pi * bPhi) := by
          field_simp [hα.ne']; ring
        have hr : α * -(8 * Real.pi * G * M / (3 * α)) = -(8 * Real.pi * (G * M / 3)) := by
          field_simp [hα.ne']
        rw [hl, hr] at hmul
        exact mul_left_cancel₀ h8π (by linarith)
      exact ⟨hcPhi_eq, hcEq.symm.trans hcPhi_eq, hbPhi_eq, by rw [hbPsi_eq, hbPhi_eq]⟩
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      refine ⟨hpart1.mpr ⟨rfl, Or.inr ⟨hα, hlam_eq, rfl⟩⟩, ?_, ?_⟩
      · intro r hr
        have hpPhi := hpd1_prof (G * M) (G * M / 3) r hr
        have hpPsi := hpd1_prof (G * M) (-(G * M / 3)) r hr
        linear_combination hpPhi + hpPsi
      · have hlim_val : 4 * Real.pi * bR = -(8 * Real.pi * G * M / (3 * α)) := by
          dsimp only [bR]
          rw [h3α]
          field_simp [hα.ne']
          ring
        rwa [hlim_val] at hR_tendsto
  · intro r hr
    unfold staticYukawaProfile
    constructor <;> field_simp [hr.ne'] <;> ring
  · have h1 := (tendsto_mul_staticYukawaProfile (G * M) (G * M / 3) hlam).1
    convert h1 using 2
    ring
  · have h2 := (tendsto_mul_staticYukawaProfile (G * M) (-(G * M / 3)) hlam).1
    convert h2 using 2
    ring
  · exact (tendsto_mul_staticYukawaProfile (G * M) (G * M / 3) hlam).2
  · exact (tendsto_mul_staticYukawaProfile (G * M) (-(G * M / 3)) hlam).2

theorem higherCurvature_yukawa_range_bound_and_strength_comparison :
    (∀ α lam_max : ℝ, 0 < α → 0 < lam_max →
      (yukawaRange α ≤ lam_max ↔ α ≤ lam_max ^ 2 / 3) ∧
      (yukawaRange α < lam_max ↔ α < lam_max ^ 2 / 3)) ∧
    (∀ lam₁ lam₃ : ℝ, 0 < lam₁ → lam₁ < lam₃ →
      ∃ α : ℝ, 0 < α ∧ lam₁ < yukawaRange α ∧ yukawaRange α < lam₃ ∧
        lam₁ ^ 2 / 3 < α ∧ α < lam₃ ^ 2 / 3) ∧
    (∀ α : ℝ, 0 < α →
      (yukawaRange α ≤ eotWash2020LambdaPosOneThirdGrid ↔ α ≤ 1323 / 1000000000000) ∧
      (yukawaRange α ≤ eotWash2020LambdaTwoSidedOneThirdGrid ↔ α ≤ 3136 / 3000000000000)) ∧
    eotWash2020LambdaStrengthOne < yukawaRange (1 / 1000000000) ∧
    yukawaRange (1 / 1000000000) < eotWash2020LambdaTwoSidedOneThirdGrid ∧
    eotWash2020LambdaTwoSidedOneThirdGrid < eotWash2020LambdaPosOneThirdGrid := by
  have hbound : ∀ α lam_max : ℝ, 0 < α → 0 < lam_max →
      (yukawaRange α ≤ lam_max ↔ α ≤ lam_max ^ 2 / 3) ∧
      (yukawaRange α < lam_max ↔ α < lam_max ^ 2 / 3) := by
    intro α lam_max hα hlam
    unfold yukawaRange
    constructor
    · rw [Real.sqrt_le_left hlam.le]
      constructor <;> intro h <;> linarith
    · rw [Real.sqrt_lt' hlam]
      constructor <;> intro h <;> linarith
  refine ⟨hbound, ?_, ?_, ?_, ?_, ?_⟩
  · intro lam₁ lam₃ h₁ h₁₃
    refine ⟨(lam₁ ^ 2 + lam₃ ^ 2) / 6, by positivity, ?_, ?_, ?_, ?_⟩
    · unfold yukawaRange
      rw [Real.lt_sqrt h₁.le]
      nlinarith
    · exact (hbound _ _ (by positivity) (lt_trans h₁ h₁₃)).2.mpr (by nlinarith)
    · nlinarith
    · nlinarith
  · intro α hα
    have hpos1 : (0 : ℝ) < eotWash2020LambdaPosOneThirdGrid := by
      unfold eotWash2020LambdaPosOneThirdGrid; norm_num
    have hpos2 : (0 : ℝ) < eotWash2020LambdaTwoSidedOneThirdGrid := by
      unfold eotWash2020LambdaTwoSidedOneThirdGrid; norm_num
    constructor
    · rw [(hbound α _ hα hpos1).1]
      unfold eotWash2020LambdaPosOneThirdGrid
      norm_num
    · rw [(hbound α _ hα hpos2).1]
      unfold eotWash2020LambdaTwoSidedOneThirdGrid
      norm_num
  · unfold eotWash2020LambdaStrengthOne yukawaRange
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · exact (hbound (1 / 1000000000) eotWash2020LambdaTwoSidedOneThirdGrid (by norm_num)
      (by unfold eotWash2020LambdaTwoSidedOneThirdGrid; norm_num)).2.mpr (by
        unfold eotWash2020LambdaTwoSidedOneThirdGrid; norm_num)
  · unfold eotWash2020LambdaTwoSidedOneThirdGrid eotWash2020LambdaPosOneThirdGrid
    norm_num

end Statements

assert_pure_kernel flatTrace
assert_pure_kernel linQuadraticFR
assert_pure_kernel linHigherCurvatureOp
assert_pure_kernel spatialLaplacian
assert_pure_kernel spatialRadius
assert_pure_kernel exteriorDomain
assert_pure_kernel staticIsotropicPerturbation
assert_pure_kernel yukawaRange
assert_pure_kernel staticYukawaProfile
assert_pure_kernel staticSphericalYukawaPerturbation
assert_pure_kernel eotWash2020LambdaStrengthOne
assert_pure_kernel eotWash2020LambdaTwoSidedOneThirdGrid
assert_pure_kernel eotWash2020LambdaPosOneThirdGrid

assert_no_sorry higherCurvature_linearized_from_solutions
assert_pure_kernel higherCurvature_linearized_from_solutions
assert_statement_coupled higherCurvature_linearized_from_solutions
  [HigherCurvatureSolutions, einsteinMatrix, quadraticFRTensor, linHigherCurvatureOp,
    linScalarCurvature, flatDalembertian, flatTrace]

assert_no_sorry staticIsotropic_linHigherCurvatureOp_eq
assert_pure_kernel staticIsotropic_linHigherCurvatureOp_eq
assert_statement_coupled staticIsotropic_linHigherCurvatureOp_eq
  [staticIsotropicPerturbation, perturbedMetric, einsteinMatrix, quadraticFRTensor,
    linHigherCurvatureOp, linScalarCurvature, spatialLaplacian, flatTrace]

assert_no_sorry higherCurvature_static_spherical_yukawa_family
assert_pure_kernel higherCurvature_static_spherical_yukawa_family
assert_statement_coupled higherCurvature_static_spherical_yukawa_family
  [staticSphericalYukawaPerturbation, exteriorDomain, linHigherCurvatureOp, yukawaRange,
    staticYukawaProfile, spatialRadius, linScalarCurvature]

assert_no_sorry higherCurvature_yukawa_range_bound_and_strength_comparison
assert_pure_kernel higherCurvature_yukawa_range_bound_and_strength_comparison
assert_statement_coupled higherCurvature_yukawa_range_bound_and_strength_comparison
  [yukawaRange, eotWash2020LambdaStrengthOne, eotWash2020LambdaTwoSidedOneThirdGrid,
    eotWash2020LambdaPosOneThirdGrid]

end PhysProof.HigherCurvatureWeakFieldYukawa
