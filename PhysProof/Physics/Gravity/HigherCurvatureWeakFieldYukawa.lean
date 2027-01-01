import PhysProof.Physics.Gravity.ChainObservationalEquivalence

/-! Higher-Curvature Weak-Field Yukawa — Linearizes Λ=0 flat-origin R² families (assuming R² Clausius+∇T=0; curved witness), derives √(3α) & R₀→0+ 1/3 pull in exterior Yukawa ansatz, maps Lee 2020 rows to α; no raw fit. -/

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

def staticRadialDustStress (ρ : ℝ → ℝ) : StressField :=
  fun x => Matrix.of fun a b => if a = 0 ∧ b = 0 then ρ (spatialRadius x) else 0

def yukawaFormFactor (lam R : ℝ) : ℝ :=
  Real.sinh (R / lam) / (R / lam)

def yukawaForceEnhancement (s lam r : ℝ) : ℝ :=
  s * (1 + r / lam) * Real.exp (-(r / lam))

def exampleCurvedMetricFamily (ε : ℝ) : MetricField :=
  fun x => Real.exp (2 * ε * Real.sin (x 1)) • CurvedNullToTensor.minkowskiMat

def exampleCurvedMetricField : MetricField :=
  exampleCurvedMetricFamily 1

def exampleDustStressField : StressField :=
  staticRadialDustStress (fun r => Real.exp (-(r ^ 2)))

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

private theorem exampleCurvedMetricFamily_isMetricOn (ε : ℝ) :
    IsMetricOn (exampleCurvedMetricFamily ε) univ := by
  refine ⟨isOpen_univ, fun a b => ?_, fun x _ => ?_, fun x _ => ?_⟩
  · have hsin : ContDiff ℝ ∞ (fun x : Coordinates => Real.sin (x 1)) :=
      Real.contDiff_sin.comp
        (ContinuousLinearMap.proj (1 : Fin 4) : Coordinates →L[ℝ] ℝ).contDiff
    have hexp : ContDiff ℝ ∞ (fun x : Coordinates => Real.exp (2 * ε * Real.sin (x 1))) :=
      Real.contDiff_exp.comp (contDiff_const.mul hsin)
    exact (hexp.mul contDiff_const).contDiffOn
  · unfold exampleCurvedMetricFamily
    rw [Matrix.transpose_smul]
    congr 1
    ext a b
    simp [CurvedNullToTensor.minkowskiMat, CurvedNullToTensor.minkowskiDiag_symm]
  · unfold exampleCurvedMetricFamily
    rw [Matrix.det_smul, Fintype.card_fin, minkowskiMat_det_four]
    exact mul_ne_zero (pow_ne_zero 4 (Real.exp_ne_zero _)) (by norm_num)

private theorem exampleCurvedMetricFamily_isLorentzianAt (ε : ℝ) (x : Coordinates) :
    IsLorentzianAt (exampleCurvedMetricFamily ε) x := by
  let P : Matrix (Fin 4) (Fin 4) ℝ :=
    Real.exp (-(ε * Real.sin (x 1))) • (1 : Matrix (Fin 4) (Fin 4) ℝ)
  have hmink_eta : CurvedNullToTensor.minkowskiMat (d := 4) = eta := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [CurvedNullToTensor.minkowskiMat, CurvedNullToTensor.minkowskiDiag, eta, Matrix.diagonal]
  refine ⟨P, ?_, ?_⟩
  · rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
    exact pow_ne_zero 4 (Real.exp_ne_zero _)
  · simp only [P, exampleCurvedMetricFamily, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
    have hexp : Real.exp (-(ε * Real.sin (x 1))) *
        (Real.exp (2 * ε * Real.sin (x 1)) * Real.exp (-(ε * Real.sin (x 1)))) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add]
      have h0 : -(ε * Real.sin (x 1)) +
          (2 * ε * Real.sin (x 1) + -(ε * Real.sin (x 1))) = 0 := by ring
      rw [h0, Real.exp_zero]
    rw [hexp, one_smul, hmink_eta]

private theorem smooth_and_symm_einstein_add_quadraticFR {g : MetricField} {U : Set Coordinates}
    (hg : IsMetricOn g U) (α : ℝ) :
    Smooth U (fun x => einsteinMatrix g x + α • quadraticFRTensor g x) ∧
    ∀ x ∈ U, (einsteinMatrix g x + α • quadraticFRTensor g x)ᵀ =
      einsteinMatrix g x + α • quadraticFRTensor g x := by
  have hR := hg.smooth_scalarCurvature
  have hRic : ∀ a b : Fin 4, ContDiffOn ℝ ∞ (fun y => ricci g a b y) U := fun a b => by
    have hfun : (fun y => ricci g a b y) = fun y => ∑ c : Fin 4, curv g c b y c a := by
      funext y
      simp [ricci, curv_apply]
    rw [hfun]
    exact ContDiffOn.sum fun c _ => hg.smooth_curv c b c a
  have hHess : ∀ a b : Fin 4, ContDiffOn ℝ ∞ (fun y => covHessian g (scalarCurvature g) a b y) U :=
    fun a b => by
      have hfun : (fun y => covHessian g (scalarCurvature g) a b y) =
          fun y => pd a (pd b (scalarCurvature g)) y -
            ∑ c : Fin 4, christoffel g c a b y * pd c (scalarCurvature g) y := rfl
      rw [hfun]
      exact (smooth_pd hg.isOpen (smooth_pd hg.isOpen hR b) a).sub
        (ContDiffOn.sum fun c _ => (hg.smooth_christoffel c a b).mul (smooth_pd hg.isOpen hR c))
  have hBox : ContDiffOn ℝ ∞ (fun y => covBox g (scalarCurvature g) y) U := by
    have hfun : (fun y => covBox g (scalarCurvature g) y) =
        fun y => ∑ a : Fin 4, ∑ b : Fin 4,
          (g y)⁻¹ a b * covHessian g (scalarCurvature g) a b y := rfl
    rw [hfun]
    exact ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => (hg.smooth_inv a b).mul (hHess a b)
  refine ⟨fun a b => ?_, fun x hx => ?_⟩
  · have hfun : (fun y => (einsteinMatrix g y + α • quadraticFRTensor g y) a b) =
        fun y => (ricci g a b y - scalarCurvature g y / 2 * g y a b) +
          α * (scalarCurvature g y * ricci g a b y -
            scalarCurvature g y ^ 2 / 4 * g y a b +
            covBox g (scalarCurvature g) y * g y a b -
            covHessian g (scalarCurvature g) a b y) := by
      funext y
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, einsteinMatrix,
        quadraticFRTensor, ricciMatrix, Matrix.sub_apply, Matrix.of_apply]
    rw [hfun]
    exact ((hRic a b).sub ((hR.div_const 2).mul (hg.smooth a b))).add
      (contDiffOn_const.mul ((((hR.mul (hRic a b)).sub
        (((hR.pow 2).div_const 4).mul (hg.smooth a b))).add
          (hBox.mul (hg.smooth a b))).sub (hHess a b)))
  · ext a b
    have hHsymm : covHessian g (scalarCurvature g) b a x =
        covHessian g (scalarCurvature g) a b x := by
      unfold covHessian
      rw [pd_comm hg.isOpen hR hx b a]
      exact congrArg (pd a (pd b (scalarCurvature g)) x - ·)
        (Finset.sum_congr rfl fun c _ => by rw [hg.christoffel_symm hx c b a])
    have hRic_symm : ricci g b a x = ricci g a b x := hg.ricci_symm hx b a
    have hg_symm : g x b a = g x a b := hg.symm_apply hx b a
    simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      einsteinMatrix, quadraticFRTensor, ricciMatrix, Matrix.sub_apply, Matrix.of_apply]
    generalize scalarCurvature g x = R0
    generalize covBox g (scalarCurvature g) x = B0
    rw [hRic_symm, hg_symm, hHsymm]

theorem higherCurvature_linearized_from_solutions_witness (α : ℝ) :
    let gFam := exampleCurvedMetricFamily
    let h : MetricField := fun x => (2 * Real.sin (x 1)) • CurvedNullToTensor.minkowskiMat
    let TFam : ℝ → StressField := fun ε x =>
      (1 / (8 * Real.pi)) • (einsteinMatrix (gFam ε) x + α • quadraticFRTensor (gFam ε) x)
    let T : StressField := fun x =>
      (1 / (8 * Real.pi)) • Matrix.of fun a b => linHigherCurvatureOp α h a b x
    (∀ x ∈ (univ : Set Coordinates), gFam 0 x = CurvedNullToTensor.minkowskiMat) ∧
    (∀ a b : Fin 4,
      ContDiffOn ℝ ∞ (fun p : ℝ × Coordinates => gFam p.1 p.2 a b)
        (Ioo (-1 : ℝ) 1 ×ˢ univ)) ∧
    (∀ x ∈ (univ : Set Coordinates), ∀ a b : Fin 4,
      HasDerivAt (fun ε => gFam ε x a b) (h x a b) 0) ∧
    (∀ x ∈ (univ : Set Coordinates), ∀ a b : Fin 4,
      HasDerivAt (fun ε => TFam ε x a b) (T x a b) 0) ∧
    (∀ ε ∈ Ioo (-1 : ℝ) 1, (gFam ε, TFam ε) ∈ HigherCurvatureSolutions univ 1 1 α) ∧
    (∀ ε ∈ Ioo (-1 : ℝ) 1,
      scalarCurvature (gFam ε) 0 -
        3 * α * covBox (gFam ε) (scalarCurvature (gFam ε)) 0 +
        (8 * Real.pi * 1) * metricTrace (gFam ε) (TFam ε) 0 = 0) ∧
    linScalarCurvature h ![0, Real.pi / 2, 0, 0] = 6 ∧
    linScalarCurvature h ![0, Real.pi / 2, 0, 0] ≠ 0 ∧
    (∀ x : Coordinates, ∀ a b : Fin 4,
      linHigherCurvatureOp α h a b x = 8 * Real.pi * 1 * T x a b) ∧
    (∀ x : Coordinates,
      -linScalarCurvature h x + 3 * α * flatDalembertian (linScalarCurvature h) x =
        8 * Real.pi * 1 * flatTrace T x) := by
  intro gFam h TFam T
  have h8π : (8 * Real.pi : ℝ) ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  have hg0 : ∀ x ∈ (univ : Set Coordinates), gFam 0 x = CurvedNullToTensor.minkowskiMat :=
    fun x _ => by simp [gFam, exampleCurvedMetricFamily]
  have hg_smooth : ∀ a b : Fin 4,
      ContDiffOn ℝ ∞ (fun p : ℝ × Coordinates => gFam p.1 p.2 a b)
        (Ioo (-1 : ℝ) 1 ×ˢ univ) := by
    intro a b
    have hsin : ContDiff ℝ ∞ (fun p : ℝ × Coordinates => Real.sin (p.2 1)) :=
      Real.contDiff_sin.comp
        ((ContinuousLinearMap.proj (1 : Fin 4) : Coordinates →L[ℝ] ℝ).contDiff.comp contDiff_snd)
    have hexp : ContDiff ℝ ∞ (fun p : ℝ × Coordinates => Real.exp (2 * p.1 * Real.sin (p.2 1))) :=
      Real.contDiff_exp.comp ((contDiff_const.mul contDiff_fst).mul hsin)
    exact (hexp.mul contDiff_const).contDiffOn
  have hdet : ∀ p ∈ Ioo (-1 : ℝ) 1 ×ˢ (univ : Set Coordinates), (gFam p.1 p.2).det ≠ 0 :=
    fun p _ => (exampleCurvedMetricFamily_isMetricOn p.1).det_ne_zero p.2 (mem_univ _)
  have hg_deriv : ∀ x ∈ (univ : Set Coordinates), ∀ a b : Fin 4,
      HasDerivAt (fun ε => gFam ε x a b) (h x a b) 0 := by
    intro x _ a b
    have hlin : HasDerivAt (fun ε : ℝ => 2 * ε * Real.sin (x 1)) (2 * Real.sin (x 1)) 0 := by
      have h1 := ((hasDerivAt_id' (0 : ℝ)).const_mul 2).mul_const (Real.sin (x 1))
      simpa only [mul_one] using h1
    have hexp : HasDerivAt (fun ε : ℝ => Real.exp (2 * ε * Real.sin (x 1)))
        (2 * Real.sin (x 1)) 0 := by
      simpa only [mul_zero, zero_mul, Real.exp_zero, one_mul] using hlin.exp
    simpa only [gFam, exampleCurvedMetricFamily, h, Matrix.smul_apply, smul_eq_mul] using
      hexp.mul_const (CurvedNullToTensor.minkowskiMat a b)
  have hT_deriv : ∀ x ∈ (univ : Set Coordinates), ∀ a b : Fin 4,
      HasDerivAt (fun ε => TFam ε x a b) (T x a b) 0 := by
    intro x hx a b
    have hd := hasDerivAt_linearize_higherCurvature_local one_pos isOpen_univ hg0 hg_smooth
      hdet hg_deriv α hx a b
    simpa only [TFam, T, Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply, smul_eq_mul] using
      hd.const_mul (1 / (8 * Real.pi))
  have hsol : ∀ ε ∈ Ioo (-1 : ℝ) 1, (gFam ε, TFam ε) ∈ HigherCurvatureSolutions univ 1 1 α := by
    intro ε _
    rw [higherCurvature_iff_modified_einstein isPreconnected_univ]
    have hg := exampleCurvedMetricFamily_isMetricOn ε
    have hsm_sy := smooth_and_symm_einstein_add_quadraticFR hg α
    refine ⟨one_pos, one_pos, ⟨hg, fun x _ => exampleCurvedMetricFamily_isLorentzianAt ε x,
      fun a b => contDiffOn_const.mul (hsm_sy.1 a b), fun x hx => ?_⟩, 0, fun x _ => ?_⟩
    · dsimp only [TFam]
      rw [Matrix.transpose_smul, hsm_sy.2 x hx]
    · dsimp only [TFam]
      rw [zero_smul, add_zero, smul_smul, mul_one, mul_one_div_cancel h8π, one_smul]
      rfl
  have hzeroΛ : ∀ ε ∈ Ioo (-1 : ℝ) 1,
      scalarCurvature (gFam ε) 0 -
        3 * α * covBox (gFam ε) (scalarCurvature (gFam ε)) 0 +
        (8 * Real.pi * 1) * metricTrace (gFam ε) (TFam ε) 0 = 0 := by
    intro ε _
    have hg := exampleCurvedMetricFamily_isMetricOn ε
    have htr_ric : ∑ d : Fin 4, ((gFam ε 0)⁻¹ * ricciMatrix (gFam ε) 0) d d =
        scalarCurvature (gFam ε) 0 := (scalarCurvature_eq hg (mem_univ 0)).symm
    have htr_g : ∑ d : Fin 4, ((gFam ε 0)⁻¹ * gFam ε 0) d d = 4 := by
      rw [hg.inv_mul (mem_univ 0)]; simp
    have htr_Q : ∑ d : Fin 4, ((gFam ε 0)⁻¹ * quadraticFRTensor (gFam ε) 0) d d =
        3 * covBox (gFam ε) (scalarCurvature (gFam ε)) 0 :=
      metricTrace_quadraticFRTensor hg (mem_univ 0)
    have htr_T : (8 * Real.pi * 1) * metricTrace (gFam ε) (TFam ε) 0 =
        -scalarCurvature (gFam ε) 0 + 3 * α * covBox (gFam ε) (scalarCurvature (gFam ε)) 0 := by
      have hsc : (8 * Real.pi * 1) * metricTrace (gFam ε) (TFam ε) 0 =
          ∑ d : Fin 4, ((gFam ε 0)⁻¹ *
            (einsteinMatrix (gFam ε) 0 + α • quadraticFRTensor (gFam ε) 0)) d d := by
        unfold metricTrace raise
        dsimp only [TFam]
        simp only [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        rw [← mul_assoc, mul_one, mul_one_div_cancel h8π, one_mul]
      rw [hsc]
      unfold einsteinMatrix
      simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.add_apply,
        Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [htr_ric, htr_g, htr_Q]
      ring
    linarith
  have hmain := higherCurvature_linearized_from_solutions isPreconnected_univ (mem_univ 0) one_pos
    hg0 hg_smooth hg_deriv hT_deriv hsol hzeroΛ
  have hR_val : linScalarCurvature h ![0, Real.pi / 2, 0, 0] = 6 := by
    let Φ : Coordinates → ℝ := fun x => Real.sin (x 1)
    let Ψ : Coordinates → ℝ := fun x => -Real.sin (x 1)
    have hh_eq : h = staticIsotropicPerturbation Φ Ψ := by
      funext x
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [h, staticIsotropicPerturbation, Φ, Ψ, CurvedNullToTensor.minkowskiMat,
          CurvedNullToTensor.minkowskiDiag, Matrix.diagonal]
    have hΦ_sm : ContDiffOn ℝ ∞ Φ univ :=
      (Real.contDiff_sin.comp
        (ContinuousLinearMap.proj (1 : Fin 4) : Coordinates →L[ℝ] ℝ).contDiff).contDiffOn
    have hpd_sin : ∀ (c : Fin 4) (y : Coordinates),
        pd c Φ y = (if c = 1 then 1 else 0) * Real.cos (y 1) := fun c y => by
      have h1 : HasFDerivAt (fun z : Coordinates => z 1)
          (ContinuousLinearMap.proj (1 : Fin 4) : Coordinates →L[ℝ] ℝ) y :=
        (ContinuousLinearMap.proj (1 : Fin 4) : Coordinates →L[ℝ] ℝ).hasFDerivAt
      have hcomp := (Real.hasDerivAt_sin (y 1)).comp_hasFDerivAt y h1
      change fderiv ℝ (Real.sin ∘ fun z : Coordinates => z 1) y (Pi.single c 1) = _
      rw [hcomp.fderiv]
      change Real.cos (y 1) * (Pi.single c (1 : ℝ) : Coordinates) 1 = _
      fin_cases c <;> simp [mul_comm]
    have hpd_cos : ∀ (c : Fin 4) (y : Coordinates),
        pd c (fun z : Coordinates => Real.cos (z 1)) y =
          -(if c = 1 then 1 else 0) * Real.sin (y 1) := fun c y => by
      have h1 : HasFDerivAt (fun z : Coordinates => z 1)
          (ContinuousLinearMap.proj (1 : Fin 4) : Coordinates →L[ℝ] ℝ) y :=
        (ContinuousLinearMap.proj (1 : Fin 4) : Coordinates →L[ℝ] ℝ).hasFDerivAt
      have hcomp := (Real.hasDerivAt_cos (y 1)).comp_hasFDerivAt y h1
      change fderiv ℝ (Real.cos ∘ fun z : Coordinates => z 1) y (Pi.single c 1) = _
      rw [hcomp.fderiv]
      change (-Real.sin (y 1)) * (Pi.single c (1 : ℝ) : Coordinates) 1 = _
      fin_cases c <;> simp [mul_comm]
    have hΦ_stat : ∀ y ∈ (univ : Set Coordinates), pd 0 Φ y = 0 := fun y _ => by
      rw [hpd_sin 0 y]; simp
    have hΨ_stat : ∀ y ∈ (univ : Set Coordinates), pd 0 Ψ y = 0 := fun y _ => by
      have hneg : Ψ = fun z => (-1 : ℝ) * Φ z := funext fun _ => by simp [Ψ, Φ]
      rw [hneg, pd_const_mul (-1) (differentiableAt_of_smoothOn isOpen_univ hΦ_sm (mem_univ y)) 0,
        hΦ_stat y (mem_univ y), mul_zero]
    have hlapΦ : spatialLaplacian Φ ![0, Real.pi / 2, 0, 0] = -1 := by
      have h1 : pd 1 (pd 1 Φ) ![0, Real.pi / 2, 0, 0] = -1 := by
        have hf : pd 1 Φ = fun y => Real.cos (y 1) := funext fun y => by rw [hpd_sin 1 y]; simp
        rw [hf, hpd_cos 1 ![0, Real.pi / 2, 0, 0]]
        simp [Real.sin_pi_div_two]
      have h2 : pd 2 (pd 2 Φ) ![0, Real.pi / 2, 0, 0] = 0 := by
        have hf : pd 2 Φ = fun _ => 0 := funext fun y => by rw [hpd_sin 2 y]; simp
        rw [hf, pd_const]
      have h3 : pd 3 (pd 3 Φ) ![0, Real.pi / 2, 0, 0] = 0 := by
        have hf : pd 3 Φ = fun _ => 0 := funext fun y => by rw [hpd_sin 3 y]; simp
        rw [hf, pd_const]
      unfold spatialLaplacian
      rw [h1, h2, h3]
      ring
    have hlapΨ : spatialLaplacian Ψ ![0, Real.pi / 2, 0, 0] = 1 := by
      have hneg : Ψ = fun z => (-1 : ℝ) * Φ z := funext fun _ => by simp [Ψ, Φ]
      rw [hneg, spatialLaplacian_const_mul isOpen_univ (-1) hΦ_sm (mem_univ _), hlapΦ]
      ring
    have hst := (staticIsotropic_linHigherCurvatureOp_eq isOpen_univ hΦ_sm hΦ_sm.neg hΦ_stat
      hΨ_stat α ![0, Real.pi / 2, 0, 0] (mem_univ _)).2.1
    rw [hh_eq, hst, hlapΨ, hlapΦ]
    ring
  exact ⟨hg0, hg_smooth, hg_deriv, hT_deriv, hsol, hzeroΛ, hR_val, by rw [hR_val]; norm_num,
    fun x => hmain.2.1 x (mem_univ x), fun x => hmain.2.2 x (mem_univ x)⟩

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

private theorem ballExterior_isOpen (R₀ : ℝ) : IsOpen {x : Coordinates | R₀ < spatialRadius x} := by
  have hcont : Continuous spatialRadius := by
    unfold spatialRadius
    fun_prop
  exact isOpen_lt continuous_const hcont

private theorem mem_exteriorDomain_of_radius_gt {R₀ : ℝ} (hR₀ : 0 ≤ R₀) {x : Coordinates}
    (hx : R₀ < spatialRadius x) : x ∈ exteriorDomain := by
  have hpos : 0 < spatialRadius x := lt_of_le_of_lt hR₀ hx
  unfold exteriorDomain
  rw [Set.mem_ofPred_eq]
  by_contra hle
  push Not at hle
  have h0 : spatialRadius x = 0 := Real.sqrt_eq_zero_of_nonpos hle
  linarith

private theorem yukawa_vacuum_classification_on_ball_exterior
    {α cPhi cPsi bPhi bPsi lam R₀ : ℝ} (hlam : 0 < lam) (hR₀ : 0 ≤ R₀) :
    (∀ x : Coordinates, R₀ < spatialRadius x → ∀ a b : Fin 4,
      linHigherCurvatureOp α (staticSphericalYukawaPerturbation cPhi cPsi bPhi bPsi lam) a b x =
        0) ↔
      cPhi = cPsi ∧ ((bPhi = 0 ∧ bPsi = 0) ∨ (0 < α ∧ lam = yukawaRange α ∧ bPsi = -bPhi)) := by
  let h := staticSphericalYukawaPerturbation cPhi cPsi bPhi bPsi lam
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
  constructor
  · intro hzero
    have h11_at : ∀ r : ℝ, R₀ < r →
        cW + bW * Real.exp (-(r / lam)) * (1 + r / lam) = 0 := by
      intro r hrR
      have hr : 0 < r := lt_of_le_of_lt hR₀ hrR
      have hax := axisPoint_mem_exteriorDomain hr
      have h11 := hij_eq ![0, r, 0, 0] hax.1 0 0
      rw [hzero ![0, r, 0, 0] (by rw [hax.2]; exact hrR) (Fin.succ 0) (Fin.succ 0)] at h11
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
    set t : ℝ := R₀ / lam
    have ht0 : 0 ≤ t := div_nonneg hR₀ hlam.le
    have heq1 := h11_at (R₀ + lam) (by linarith)
    have heq2 := h11_at (R₀ + 2 * lam) (by linarith)
    have hd1 : (R₀ + lam) / lam = t + 1 := by dsimp only [t]; field_simp [hlam.ne']
    have hd2 : (R₀ + 2 * lam) / lam = t + 2 := by dsimp only [t]; field_simp [hlam.ne']
    rw [hd1] at heq1
    rw [hd2] at heq2
    have hbW_mul : bW * ((t + 2) * Real.exp (-(t + 1)) - (t + 3) * Real.exp (-(t + 2))) = 0 := by
      linarith
    have hexp_pos : 0 < (t + 2) * Real.exp (-(t + 1)) - (t + 3) * Real.exp (-(t + 2)) := by
      have he1 : (2 : ℝ) < Real.exp 1 := by
        have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
        linarith
      have hmul : Real.exp (t + 2) *
          ((t + 2) * Real.exp (-(t + 1)) - (t + 3) * Real.exp (-(t + 2))) =
          (t + 2) * Real.exp 1 - (t + 3) := by
        rw [mul_sub,
          show Real.exp (t + 2) * ((t + 2) * Real.exp (-(t + 1))) =
            (t + 2) * (Real.exp (t + 2) * Real.exp (-(t + 1))) by ring,
          show Real.exp (t + 2) * ((t + 3) * Real.exp (-(t + 2))) =
            (t + 3) * (Real.exp (t + 2) * Real.exp (-(t + 2))) by ring,
          ← Real.exp_add, ← Real.exp_add,
          show (t + 2) + -(t + 1) = (1 : ℝ) by ring,
          show (t + 2) + -(t + 2) = (0 : ℝ) by ring, Real.exp_zero, mul_one]
      have hpos : 0 < Real.exp (t + 2) := Real.exp_pos (t + 2)
      nlinarith
    have hbW0 : bW = 0 := (mul_eq_zero.mp hbW_mul).resolve_right hexp_pos.ne'
    have hcW0 : cW = 0 := by rw [hbW0, zero_mul, zero_mul, add_zero] at heq1; exact heq1
    have hr1 : 0 < R₀ + lam := by linarith
    have hax1 := axisPoint_mem_exteriorDomain hr1
    have h00_val := h00_eq ![0, R₀ + lam, 0, 0] hax1.1
    rw [hzero ![0, R₀ + lam, 0, 0] (by rw [hax1.2]; linarith) 0 0, hax1.2] at h00_val
    have hnum00 : 2 * bPsi * lam ^ 2 - α * (4 * bPsi - 2 * bPhi) = 0 := by
      have hfact : -(2 * bPsi * lam ^ 2 - α * (4 * bPsi - 2 * bPhi)) *
          (Real.exp (-((R₀ + lam) / lam)) / (lam ^ 4 * (R₀ + lam))) = 0 := by
        have : -((2 * bPsi * lam ^ 2 - α * (4 * bPsi - 2 * bPhi)) / lam ^ 4) *
            Real.exp (-((R₀ + lam) / lam)) / (R₀ + lam) =
            -(2 * bPsi * lam ^ 2 - α * (4 * bPsi - 2 * bPhi)) *
              (Real.exp (-((R₀ + lam) / lam)) / (lam ^ 4 * (R₀ + lam))) := by
          field_simp [hlam.ne', hr1.ne']
        rw [← this]
        exact h00_val.symm
      have hnz : Real.exp (-((R₀ + lam) / lam)) / (lam ^ 4 * (R₀ + lam)) ≠ 0 :=
        div_ne_zero (Real.exp_ne_zero _) (mul_ne_zero (pow_ne_zero 4 hlam.ne') hr1.ne')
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
    intro x hxR a b
    have hx : x ∈ exteriorDomain := mem_exteriorDomain_of_radius_gt hR₀ hxR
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

theorem higherCurvature_static_spherical_yukawa_family
    {G M α cPhi cPsi bPhi bPsi lam : ℝ} (hlam : 0 < lam) :
    let h := staticSphericalYukawaPerturbation cPhi cPsi bPhi bPsi lam
    ((∀ x ∈ exteriorDomain, ∀ a b : Fin 4, linHigherCurvatureOp α h a b x = 0) ↔
      cPhi = cPsi ∧ ((bPhi = 0 ∧ bPsi = 0) ∨ (0 < α ∧ lam = yukawaRange α ∧ bPsi = -bPhi))) ∧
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
      atTop (𝓝 (-(G * M))) := by
  intro h
  have hpart1 :
      (∀ x ∈ exteriorDomain, ∀ a b : Fin 4, linHigherCurvatureOp α h a b x = 0) ↔
        cPhi = cPsi ∧ ((bPhi = 0 ∧ bPsi = 0) ∨ (0 < α ∧ lam = yukawaRange α ∧ bPsi = -bPhi)) := by
    rw [← yukawa_vacuum_classification_on_ball_exterior (R₀ := 0) hlam le_rfl]
    exact forall_congr' fun x => imp_congr
      ⟨fun hx => Real.sqrt_pos.mpr hx, fun hx => mem_exteriorDomain_of_radius_gt le_rfl hx⟩ Iff.rfl
  refine ⟨hpart1, ?_, ?_, ?_, ?_, ?_⟩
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

private theorem sinh_le_mul_sinh_ratio {u u₀ : ℝ} (hu : 0 ≤ u) (huu₀ : u ≤ u₀) :
    u₀ * Real.sinh u ≤ u * Real.sinh u₀ := by
  rcases hu.eq_or_lt with rfl | hu_pos
  · simp
  have hu₀_pos : 0 < u₀ := lt_of_lt_of_le hu_pos huu₀
  have hucosh : ∀ t : ℝ, 0 ≤ t → Real.sinh t ≤ t * Real.cosh t := by
    intro t ht
    let p : ℝ → ℝ := fun s => s * Real.cosh s - Real.sinh s
    have hp_deriv : ∀ s : ℝ, HasDerivAt p (s * Real.sinh s) s := fun s => by
      have hd := ((hasDerivAt_id' s).fun_mul (Real.hasDerivAt_cosh s)).fun_sub
        (Real.hasDerivAt_sinh s)
      convert hd using 1
      ring
    have hp_mono : MonotoneOn p (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun s _ => (hp_deriv s).continuousAt.continuousWithinAt)
        (fun s _ => (hp_deriv s).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [(hp_deriv s).deriv]
          have hs0 : 0 ≤ s := le_of_lt (by simpa [interior_Ici] using hs)
          exact mul_nonneg hs0 (Real.sinh_nonneg_iff.mpr hs0))
    have h0le := hp_mono (Set.mem_Ici.mpr le_rfl) ht ht
    dsimp only [p] at h0le
    simp only [zero_mul, Real.sinh_zero, sub_zero] at h0le
    linarith
  let q : ℝ → ℝ := fun s => Real.sinh s / s
  have hq_deriv : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt q ((s * Real.cosh s - Real.sinh s) / s ^ 2) s := by
    intro s hs
    have hd := (Real.hasDerivAt_sinh s).fun_div (hasDerivAt_id' s) (ne_of_gt hs)
    convert hd using 1
    ring
  have hq_mono : MonotoneOn q (Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun s hs => (hq_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hq_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        have hs0 : s ∈ Ioi (0 : ℝ) := by simpa [interior_Ioi] using hs
        rw [(hq_deriv s hs0).deriv]
        exact div_nonneg (sub_nonneg.mpr (hucosh s (le_of_lt hs0))) (sq_nonneg s))
  have hle := hq_mono hu_pos hu₀_pos huu₀
  dsimp only [q] at hle
  rwa [div_le_div_iff₀ hu_pos hu₀_pos, mul_comm (Real.sinh u) u₀, mul_comm (Real.sinh u₀) u] at hle

private theorem tendsto_yukawaFormFactor {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (yukawaFormFactor lam) (𝓝[>] 0) (𝓝 1) := by
  have hslope : Tendsto (fun u : ℝ => Real.sinh u / u) (𝓝[≠] 0) (𝓝 1) := by
    have hd := hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_sinh 0)
    rw [Real.cosh_zero] at hd
    refine hd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u _
    simp [div_eq_inv_mul]
  have hmap : Tendsto (fun R : ℝ => R / lam) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : ContinuousAt (fun R : ℝ => R / lam) 0 := by fun_prop
      simpa only [zero_div] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with R hR
      exact (div_pos hR hlam).ne'
  exact hslope.comp hmap

private theorem radial_smooth_axis_laplacian {f : Coordinates → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf_rad : ∀ x ∈ exteriorDomain, f x = f ![0, spatialRadius x, 0, 0]) :
    ContDiff ℝ ∞ (fun r : ℝ => f ![0, r, 0, 0]) ∧
    (∀ {r : ℝ}, 0 < r →
      r * spatialLaplacian f ![0, r, 0, 0] =
        r * deriv (deriv (fun t => f ![0, t, 0, 0])) r + 2 * deriv (fun t => f ![0, t, 0, 0]) r) ∧
    (∀ x ∈ exteriorDomain,
      spatialLaplacian f x = spatialLaplacian f ![0, spatialRadius x, 0, 0]) := by
  have hax_sm : ContDiff ℝ ∞ (fun r : ℝ => (![0, r, 0, 0] : Coordinates)) := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · exact contDiff_const
    · exact contDiff_id
    · exact contDiff_const
    · exact contDiff_const
  have hf_ax : ContDiff ℝ ∞ (fun r : ℝ => f ![0, r, 0, 0]) := hf.comp hax_sm
  have hlap_eq : ∀ x ∈ exteriorDomain,
      spatialLaplacian f x =
        spatialLaplacian (fun y => f ![0, spatialRadius y, 0, 0]) x := fun x hx => by
    unfold spatialLaplacian
    have hp : ∀ c : Fin 4, pd c (pd c f) x =
        pd c (pd c (fun y => f ![0, spatialRadius y, 0, 0])) x := fun c =>
      pd_congr exteriorDomain_isOpen
        (fun y hy => pd_congr exteriorDomain_isOpen hf_rad hy c) hx c
    rw [hp 1, hp 2, hp 3]
  refine ⟨hf_ax, ?_, ?_⟩
  · intro r hr
    have hax := axisPoint_mem_exteriorDomain hr
    rw [hlap_eq ![0, r, 0, 0] hax.1]
    have hrad := (radial_second_pd_and_laplacian hf_ax.contDiffOn hax.1).2
    simpa only [hax.2] using hrad
  · intro x hx
    have hr : 0 < spatialRadius x := Real.sqrt_pos.mpr hx
    have hax := axisPoint_mem_exteriorDomain hr
    rw [hlap_eq x hx, hlap_eq ![0, spatialRadius x, 0, 0] hax.1]
    have hrad1 := (radial_second_pd_and_laplacian hf_ax.contDiffOn hx).2
    have hrad2 := (radial_second_pd_and_laplacian hf_ax.contDiffOn hax.1).2
    rw [hax.2] at hrad2
    exact mul_left_cancel₀ hr.ne' (hrad1.trans hrad2.symm)

private theorem linHigherCurvatureOp_congr_on_open {U : Set Coordinates} (hU : IsOpen U)
    {h₁ h₂ : MetricField} (heq : ∀ y ∈ U, h₁ y = h₂ y) (α : ℝ)
    {x : Coordinates} (hx : x ∈ U) :
    linScalarCurvature h₁ x = linScalarCurvature h₂ x ∧
    ∀ a b : Fin 4, linHigherCurvatureOp α h₁ a b x = linHigherCurvatureOp α h₂ a b x := by
  have hcomb : ∀ y ∈ U, ∀ e b c : Fin 4, metricDerivComb h₁ e b c y = metricDerivComb h₂ e b c y :=
    fun y hy e b c => by
      unfold metricDerivComb
      rw [pd_congr hU (fun z hz => by rw [heq z hz]) hy b,
        pd_congr hU (fun z hz => by rw [heq z hz]) hy c,
        pd_congr hU (fun z hz => by rw [heq z hz]) hy e]
  have hΓ : ∀ y ∈ U, ∀ a b c : Fin 4, linChristoffel h₁ a b c y = linChristoffel h₂ a b c y :=
    fun y hy a b c => by
      unfold linChristoffel
      congr 1
      exact Finset.sum_congr rfl fun e _ => by rw [hcomb y hy e b c]
  have hRiem : ∀ y ∈ U, ∀ a b c d : Fin 4, linRiemann h₁ a b c d y = linRiemann h₂ a b c d y :=
    fun y hy a b c d => by
      unfold linRiemann
      rw [pd_congr hU (fun z hz => hΓ z hz a d b) hy c,
        pd_congr hU (fun z hz => hΓ z hz a c b) hy d]
  have hRic : ∀ y ∈ U, ∀ b d : Fin 4, linRicci h₁ b d y = linRicci h₂ b d y :=
    fun y hy b d => Finset.sum_congr rfl fun a _ => hRiem y hy a b a d
  have hR : ∀ y ∈ U, linScalarCurvature h₁ y = linScalarCurvature h₂ y :=
    fun y hy => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => by
      rw [hRic y hy b d]
  have hpd2 : ∀ c d : Fin 4,
      pd c (pd d (linScalarCurvature h₁)) x = pd c (pd d (linScalarCurvature h₂)) x :=
    fun c d => pd_congr hU (fun y hy => pd_congr hU hR hy d) hx c
  have hbox : flatDalembertian (linScalarCurvature h₁) x =
      flatDalembertian (linScalarCurvature h₂) x := by
    unfold flatDalembertian
    exact Finset.sum_congr rfl fun c _ => by rw [hpd2 c c]
  refine ⟨hR x hx, fun a b => ?_⟩
  unfold linHigherCurvatureOp linEinstein linQuadraticFR
  rw [hRic x hx a b, hR x hx, hbox, hpd2 a b]

private theorem dust_body_laplacian_and_trace {α G : ℝ} {Φ Ψ : Coordinates → ℝ} {ρ : ℝ → ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) (hΨ : ContDiff ℝ ∞ Ψ)
    (hΦ_stat : ∀ x : Coordinates, pd 0 Φ x = 0)
    (hΨ_stat : ∀ x : Coordinates, pd 0 Ψ x = 0)
    (hfield : ∀ x : Coordinates, ∀ a b : Fin 4,
      linHigherCurvatureOp α (staticIsotropicPerturbation Φ Ψ) a b x =
        8 * Real.pi * G * staticRadialDustStress ρ x a b) :
    (∀ x : Coordinates,
      spatialLaplacian (fun y => Φ y + Ψ y) x = 8 * Real.pi * G * ρ (spatialRadius x)) ∧
    (∀ x : Coordinates,
      -linScalarCurvature (staticIsotropicPerturbation Φ Ψ) x +
          3 * α * spatialLaplacian (linScalarCurvature (staticIsotropicPerturbation Φ Ψ)) x =
        -(8 * Real.pi * G * ρ (spatialRadius x))) := by
  let h : MetricField := staticIsotropicPerturbation Φ Ψ
  have hstatic := staticIsotropic_linHigherCurvatureOp_eq isOpen_univ
    hΦ.contDiffOn hΨ.contDiffOn (fun y _ => hΦ_stat y) (fun y _ => hΨ_stat y) α
  refine ⟨fun x => ?_, fun x => ?_⟩
  · have hst := hstatic x (mem_univ x)
    have h00 : 2 * spatialLaplacian Ψ x - α * spatialLaplacian (linScalarCurvature h) x =
        8 * Real.pi * G * ρ (spatialRadius x) := by
      have hf0 := hfield x 0 0
      rw [hst.2.2.1] at hf0
      simpa only [staticRadialDustStress, Matrix.of_apply, and_self, ↓reduceIte] using hf0
    have hsp : ∀ i : Fin 3,
        pd i.succ (pd i.succ (fun y => Ψ y - Φ y - α * linScalarCurvature h y)) x -
          spatialLaplacian (fun y => Ψ y - Φ y - α * linScalarCurvature h y) x = 0 := fun i => by
      have hfi := hfield x i.succ i.succ
      rw [hst.2.2.2.2.1 i i] at hfi
      simpa only [↓reduceIte, staticRadialDustStress, Matrix.of_apply, Fin.succ_ne_zero,
        and_self, mul_zero] using hfi
    have hsp1 := hsp 0
    have hsp2 := hsp 1
    have hsp3 := hsp 2
    change pd 1 (pd 1 (fun y => Ψ y - Φ y - α * linScalarCurvature h y)) x -
      spatialLaplacian (fun y => Ψ y - Φ y - α * linScalarCurvature h y) x = 0 at hsp1
    change pd 2 (pd 2 (fun y => Ψ y - Φ y - α * linScalarCurvature h y)) x -
      spatialLaplacian (fun y => Ψ y - Φ y - α * linScalarCurvature h y) x = 0 at hsp2
    change pd 3 (pd 3 (fun y => Ψ y - Φ y - α * linScalarCurvature h y)) x -
      spatialLaplacian (fun y => Ψ y - Φ y - α * linScalarCurvature h y) x = 0 at hsp3
    have hlapW0 : spatialLaplacian (fun y => Ψ y - Φ y - α * linScalarCurvature h y) x = 0 := by
      have hdef : spatialLaplacian (fun y => Ψ y - Φ y - α * linScalarCurvature h y) x =
          pd 1 (pd 1 (fun y => Ψ y - Φ y - α * linScalarCurvature h y)) x +
          pd 2 (pd 2 (fun y => Ψ y - Φ y - α * linScalarCurvature h y)) x +
          pd 3 (pd 3 (fun y => Ψ y - Φ y - α * linScalarCurvature h y)) x := rfl
      linarith
    have hR_sm : ContDiffOn ℝ ∞ (linScalarCurvature h) univ :=
      ((contDiffOn_const.mul (spatialLaplacian_smooth isOpen_univ hΨ.contDiffOn)).sub
        (contDiffOn_const.mul (spatialLaplacian_smooth isOpen_univ hΦ.contDiffOn))).congr
        fun y hy => (hstatic y hy).2.1
    rw [spatialLaplacian_sub isOpen_univ (hΨ.contDiffOn.sub hΦ.contDiffOn)
        (contDiffOn_const.mul hR_sm) (mem_univ x),
      spatialLaplacian_sub isOpen_univ hΨ.contDiffOn hΦ.contDiffOn (mem_univ x),
      spatialLaplacian_const_mul isOpen_univ α hR_sm (mem_univ x)] at hlapW0
    rw [spatialLaplacian_add isOpen_univ hΦ.contDiffOn hΨ.contDiffOn (mem_univ x)]
    linarith
  · have htr := (hstatic x (mem_univ x)).2.2.2.2.2
    rw [← htr]
    unfold flatTrace
    simp only [Matrix.of_apply]
    have hsub : ∑ a : Fin 4, ∑ b : Fin 4,
        CurvedNullToTensor.minkowskiMat a b * linHigherCurvatureOp α h a b x =
        ∑ a : Fin 4, ∑ b : Fin 4,
          CurvedNullToTensor.minkowskiMat a b *
            (8 * Real.pi * G * staticRadialDustStress ρ x a b) :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hfield x a b]
    rw [hsub]
    simp only [Fin.sum_univ_four, staticRadialDustStress, Matrix.of_apply,
      CurvedNullToTensor.minkowskiMat, CurvedNullToTensor.minkowskiDiag]
    norm_num

private theorem dust_body_mass_matching
    {G cPhi cPsi bPhi bPsi lam R₀ : ℝ} (hlam : 0 < lam) (hR₀ : 0 < R₀)
    {Φ Ψ : Coordinates → ℝ} {ρ : ℝ → ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) (hΨ : ContDiff ℝ ∞ Ψ)
    (hΦ_rad : ∀ x : Coordinates, Φ x = Φ ![0, spatialRadius x, 0, 0])
    (hΨ_rad : ∀ x : Coordinates, Ψ x = Ψ ![0, spatialRadius x, 0, 0])
    (hρ_cont : ContinuousOn ρ (Icc 0 R₀))
    (hρ_supp : ∀ r : ℝ, R₀ < r → ρ r = 0)
    (hext_Phi : ∀ x : Coordinates, R₀ < spatialRadius x →
      Φ x = staticYukawaProfile cPhi bPhi lam (spatialRadius x))
    (hext_Psi : ∀ x : Coordinates, R₀ < spatialRadius x →
      Ψ x = staticYukawaProfile cPsi bPsi lam (spatialRadius x))
    (hcEq : cPhi = cPsi) (hbPsi_eq : bPsi = -bPhi)
    (hlap_sum : ∀ x : Coordinates,
      spatialLaplacian (fun y => Φ y + Ψ y) x = 8 * Real.pi * G * ρ (spatialRadius x)) :
    cPhi = G * (4 * Real.pi * ∫ s in (0 : ℝ)..R₀, s ^ 2 * ρ s) ∧
    cPsi = G * (4 * Real.pi * ∫ s in (0 : ℝ)..R₀, s ^ 2 * ρ s) := by
  let M : ℝ := 4 * Real.pi * ∫ s in (0 : ℝ)..R₀, s ^ 2 * ρ s
  let s : ℝ → ℝ := fun r => Φ ![0, r, 0, 0] + Ψ ![0, r, 0, 0]
  have hs_rad_ax := radial_smooth_axis_laplacian (hΦ.add hΨ)
    (fun x _ => by rw [hΦ_rad x, hΨ_rad x])
  have hs_sm : ContDiff ℝ ∞ s := hs_rad_ax.1
  let F : ℝ → ℝ := fun r => r ^ 2 * deriv s r
  have hF_deriv_nonneg : ∀ r : ℝ, 0 ≤ r → HasDerivAt F (8 * Real.pi * G * r ^ 2 * ρ r) r := by
    intro r hr0
    have hs1_sm : ContDiff ℝ ∞ (deriv s) := contDiff_deriv_infty_gw hs_sm
    have hd1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r)
    have hd2 : HasDerivAt (deriv s) (deriv (deriv s) r) r :=
      (hs1_sm.differentiable (by simp) r).hasDerivAt
    have hFp : HasDerivAt F (2 * r * deriv s r + r ^ 2 * deriv (deriv s) r) r :=
      hd1.fun_mul hd2
    rcases hr0.eq_or_lt with rfl | hr_pos
    · convert hFp using 1
      ring
    · have hax := axisPoint_mem_exteriorDomain hr_pos
      have hlap := hs_rad_ax.2.1 hr_pos
      have hlap2 := hlap_sum ![0, r, 0, 0]
      rw [hax.2] at hlap2
      convert hFp using 1
      linear_combination r * hlap - r ^ 2 * hlap2
  have hF_R₀ : F R₀ = 2 * G * M := by
    have hint : IntervalIntegrable
        (fun r : ℝ => 8 * Real.pi * G * r ^ 2 * ρ r) MeasureTheory.volume 0 R₀ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hR₀.le]
      exact (continuousOn_const.mul (continuousOn_pow 2)).mul hρ_cont
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r hr => hF_deriv_nonneg r (by rw [uIcc_of_le hR₀.le] at hr; exact hr.1)) hint
    have hF0 : F 0 = 0 := by simp [F]
    have hpull : (∫ r in (0 : ℝ)..R₀, 8 * Real.pi * G * r ^ 2 * ρ r) = 2 * G * M := by
      have heq : (fun r : ℝ => 8 * Real.pi * G * r ^ 2 * ρ r) =
          fun r => (8 * Real.pi * G) * (r ^ 2 * ρ r) := funext fun r => by ring
      rw [heq, intervalIntegral.integral_const_mul]
      dsimp only [M]
      ring
    linarith
  have hF_ext : F (R₀ + 1) = F R₀ := by
    have hF_cont : ContinuousOn F (Icc R₀ (R₀ + 1)) := by
      have hsm : ContDiff ℝ ∞ F := (contDiff_id.pow 2).mul (contDiff_deriv_infty_gw hs_sm)
      exact hsm.continuous.continuousOn
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith : R₀ ≤ R₀ + 1)
      hF_cont
      (fun r hr => by
        have h0 := hF_deriv_nonneg r (by linarith [hr.1])
        rw [hρ_supp r hr.1, mul_zero] at h0
        exact h0)
      intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hftc
    linarith
  have hF_R1 : F (R₀ + 1) = cPhi + cPsi := by
    have hR1_pos : 0 < R₀ + 1 := by linarith
    have hs_ev : s =ᶠ[𝓝 (R₀ + 1)]
        fun r => staticYukawaProfile cPhi bPhi lam r + staticYukawaProfile cPsi bPsi lam r := by
      filter_upwards [isOpen_Ioi.mem_nhds (show R₀ < R₀ + 1 by linarith)] with r hr
      have hrp : 0 < r := lt_trans hR₀ hr
      have hax := axisPoint_mem_exteriorDomain hrp
      dsimp only [s]
      rw [hext_Phi ![0, r, 0, 0] (by rw [hax.2]; exact hr),
        hext_Psi ![0, r, 0, 0] (by rw [hax.2]; exact hr), hax.2]
    obtain ⟨hsmPhi, hdPhi, _⟩ := staticYukawaProfile_smooth_and_derivs cPhi bPhi hlam
    obtain ⟨hsmPsi, hdPsi, _⟩ := staticYukawaProfile_smooth_and_derivs cPsi bPsi hlam
    have h1 := ((hsmPhi.contDiffAt (isOpen_Ioi.mem_nhds hR1_pos)).differentiableAt
      (by simp)).hasDerivAt
    have h2 := ((hsmPsi.contDiffAt (isOpen_Ioi.mem_nhds hR1_pos)).differentiableAt
      (by simp)).hasDerivAt
    have hs_deriv : deriv s (R₀ + 1) =
        deriv (staticYukawaProfile cPhi bPhi lam) (R₀ + 1) +
          deriv (staticYukawaProfile cPsi bPsi lam) (R₀ + 1) := by
      rw [hs_ev.deriv_eq]
      exact (h1.fun_add h2).deriv
    dsimp only [F]
    rw [hs_deriv, mul_add, hdPhi hR1_pos, hdPsi hR1_pos, hbPsi_eq]
    ring
  exact ⟨by linarith, by linarith⟩

private theorem dust_body_sinh_integral_bounds {lam R₀ : ℝ} (hlam : 0 < lam) (hR₀ : 0 < R₀)
    {ρ : ℝ → ℝ} (hρ_cont : ContinuousOn ρ (Icc 0 R₀)) (hρ_nonneg : ∀ s ∈ Icc 0 R₀, 0 ≤ ρ s) :
    (∫ s in (0 : ℝ)..R₀, s ^ 2 * ρ s) ≤
      lam * ∫ s in (0 : ℝ)..R₀, s * ρ s * Real.sinh (s / lam) ∧
    R₀ * (lam * ∫ s in (0 : ℝ)..R₀, s * ρ s * Real.sinh (s / lam)) ≤
      lam * Real.sinh (R₀ / lam) * ∫ s in (0 : ℝ)..R₀, s ^ 2 * ρ s := by
  have hsc : ContinuousOn (fun s : ℝ => Real.sinh (s / lam)) (Icc 0 R₀) :=
    (Real.continuous_sinh.comp (continuous_id.div_const lam)).continuousOn
  have hint_sq : IntervalIntegrable (fun s : ℝ => s ^ 2 * ρ s) MeasureTheory.volume 0 R₀ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hR₀.le]
    exact (continuousOn_pow 2).mul hρ_cont
  have hint_sh : IntervalIntegrable
      (fun s : ℝ => s * ρ s * Real.sinh (s / lam)) MeasureTheory.volume 0 R₀ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hR₀.le]
    exact (continuousOn_id.mul hρ_cont).mul hsc
  constructor
  · rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hR₀.le hint_sq (hint_sh.const_mul lam) fun s hs => ?_
    have hsle : s / lam ≤ Real.sinh (s / lam) :=
      Real.self_le_sinh_iff.mpr (div_nonneg hs.1 hlam.le)
    have hmul : s ≤ lam * Real.sinh (s / lam) := by
      have h1 := mul_le_mul_of_nonneg_left hsle hlam.le
      rwa [mul_div_cancel₀ _ hlam.ne'] at h1
    have hsr : 0 ≤ s * ρ s := mul_nonneg hs.1 (hρ_nonneg s hs)
    calc s ^ 2 * ρ s = (s * ρ s) * s := by ring
      _ ≤ (s * ρ s) * (lam * Real.sinh (s / lam)) := mul_le_mul_of_nonneg_left hmul hsr
      _ = lam * (s * ρ s * Real.sinh (s / lam)) := by ring
  · rw [← mul_assoc, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hR₀.le (hint_sh.const_mul (R₀ * lam))
      (hint_sq.const_mul (lam * Real.sinh (R₀ / lam))) fun s hs => ?_
    have hsr := sinh_le_mul_sinh_ratio (div_nonneg hs.1 hlam.le)
      (div_le_div_of_nonneg_right hs.2 hlam.le)
    have hscale : R₀ * Real.sinh (s / lam) ≤ s * Real.sinh (R₀ / lam) := by
      have h1 := mul_le_mul_of_nonneg_left hsr hlam.le
      have hl : lam * (R₀ / lam * Real.sinh (s / lam)) = R₀ * Real.sinh (s / lam) := by
        field_simp [hlam.ne']
      have hr : lam * (s / lam * Real.sinh (R₀ / lam)) = s * Real.sinh (R₀ / lam) := by
        field_simp [hlam.ne']
      linarith
    have hnonneg : 0 ≤ lam * (s * ρ s) := mul_nonneg hlam.le (mul_nonneg hs.1 (hρ_nonneg s hs))
    calc R₀ * lam * (s * ρ s * Real.sinh (s / lam))
        = lam * (s * ρ s) * (R₀ * Real.sinh (s / lam)) := by ring
      _ ≤ lam * (s * ρ s) * (s * Real.sinh (R₀ / lam)) :=
          mul_le_mul_of_nonneg_left hscale hnonneg
      _ = lam * Real.sinh (R₀ / lam) * (s ^ 2 * ρ s) := by ring

private theorem dust_body_wronskian_deriv {α G lam_α : ℝ}
    (hα : 0 < α) (hlam_α : 0 < lam_α) (hlam_α_sq : lam_α ^ 2 = 3 * α)
    {R : Coordinates → ℝ} {ρ : ℝ → ℝ}
    (hR_sm : ContDiff ℝ ∞ R)
    (hR_rad : ∀ x ∈ exteriorDomain, R x = R ![0, spatialRadius x, 0, 0])
    (htrace_eq : ∀ x : Coordinates,
      -R x + 3 * α * spatialLaplacian R x = -(8 * Real.pi * G * ρ (spatialRadius x))) :
    let u : ℝ → ℝ := fun r => r * R ![0, r, 0, 0]
    let B : ℝ → ℝ := fun r =>
      deriv u r * Real.sinh (r / lam_α) - (u r / lam_α) * Real.cosh (r / lam_α)
    ContDiff ℝ ∞ B ∧
    ∀ r : ℝ, 0 ≤ r →
      HasDerivAt B (-(8 * Real.pi * G / (3 * α)) * r * ρ r * Real.sinh (r / lam_α)) r := by
  intro u B
  have hR_rad_ax := radial_smooth_axis_laplacian hR_sm hR_rad
  have hRax := hR_rad_ax.1
  have hRax1 := contDiff_deriv_infty_gw hRax
  have hu_sm : ContDiff ℝ ∞ u := contDiff_id.mul hRax
  have hB_sm : ContDiff ℝ ∞ B := by
    have hdiv : ContDiff ℝ ∞ (fun r : ℝ => r / lam_α) := contDiff_id.div_const lam_α
    exact ((contDiff_deriv_infty_gw hu_sm).mul (Real.contDiff_sinh.comp hdiv)).sub
      ((hu_sm.div_const lam_α).mul (Real.contDiff_cosh.comp hdiv))
  refine ⟨hB_sm, fun r hr0 => ?_⟩
  have hu1_eq : deriv u = fun t =>
      R ![0, t, 0, 0] + t * deriv (fun s => R ![0, s, 0, 0]) t := by
    funext t
    have hd := (hasDerivAt_id' t).fun_mul ((hRax.differentiable (by simp) t).hasDerivAt)
    simpa only [u, one_mul] using hd.deriv
  have hu2_eq : ∀ t : ℝ, HasDerivAt (deriv u)
      (2 * deriv (fun s => R ![0, s, 0, 0]) t +
        t * deriv (deriv (fun s => R ![0, s, 0, 0])) t) t := fun t => by
    rw [hu1_eq]
    have h1 := (hRax.differentiable (by simp) t).hasDerivAt
    have h2 := (hasDerivAt_id' t).fun_mul ((hRax1.differentiable (by simp) t).hasDerivAt)
    convert h1.fun_add h2 using 1
    ring
  have hdiv : HasDerivAt (fun t : ℝ => t / lam_α) (1 / lam_α) r :=
    (hasDerivAt_id' r).div_const lam_α
  have hsinh : HasDerivAt (fun t : ℝ => Real.sinh (t / lam_α))
      (Real.cosh (r / lam_α) * (1 / lam_α)) r := (Real.hasDerivAt_sinh _).comp r hdiv
  have hcosh : HasDerivAt (fun t : ℝ => Real.cosh (t / lam_α))
      (Real.sinh (r / lam_α) * (1 / lam_α)) r := (Real.hasDerivAt_cosh _).comp r hdiv
  have hu_at : HasDerivAt u (deriv u r) r := (hu_sm.differentiable (by simp) r).hasDerivAt
  have hB_at := ((hu2_eq r).fun_mul hsinh).fun_sub ((hu_at.div_const lam_α).fun_mul hcosh)
  rcases hr0.eq_or_lt with rfl | hr_pos
  · convert hB_at using 1
    simp [u]
    ring
  · have hax := axisPoint_mem_exteriorDomain hr_pos
    have hlap := hR_rad_ax.2.1 hr_pos
    have htr := htrace_eq ![0, r, 0, 0]
    rw [hax.2] at htr
    convert hB_at using 1
    have hode : 2 * deriv (fun s => R ![0, s, 0, 0]) r +
        r * deriv (deriv (fun s => R ![0, s, 0, 0])) r - u r / lam_α ^ 2 =
        -(8 * Real.pi * G / (3 * α)) * r * ρ r := by
      dsimp only [u]
      rw [hlam_α_sq]
      have hmul : 3 * α *
          (2 * deriv (fun s => R ![0, s, 0, 0]) r +
            r * deriv (deriv (fun s => R ![0, s, 0, 0])) r -
            r * R ![0, r, 0, 0] / (3 * α)) =
          3 * α * (-(8 * Real.pi * G / (3 * α)) * r * ρ r) := by
        have h1 : 3 * α * (r * R ![0, r, 0, 0] / (3 * α)) =
            r * R ![0, r, 0, 0] := mul_div_cancel₀ _ (by positivity)
        have h2 : 3 * α * (-(8 * Real.pi * G / (3 * α)) * r * ρ r) =
            -(8 * Real.pi * G * r * ρ r) := by
          field_simp [hα.ne']
        rw [h2]
        linear_combination -3 * α * hlap + r * htr - h1
      exact mul_left_cancel₀ (by positivity : (3 * α : ℝ) ≠ 0) hmul
    have hsimp :
        (2 * deriv (fun s => R ![0, s, 0, 0]) r +
          r * deriv (deriv (fun s => R ![0, s, 0, 0])) r) *
            Real.sinh (r / lam_α) +
          deriv u r * (Real.cosh (r / lam_α) * (1 / lam_α)) -
        (deriv u r / lam_α * Real.cosh (r / lam_α) +
          u r / lam_α * (Real.sinh (r / lam_α) * (1 / lam_α))) =
        (2 * deriv (fun s => R ![0, s, 0, 0]) r +
          r * deriv (deriv (fun s => R ![0, s, 0, 0])) r -
          u r / lam_α ^ 2) * Real.sinh (r / lam_α) := by
      field_simp [hlam_α.ne']
      ring
    rw [hsimp, hode]

theorem higherCurvature_static_dust_body_yukawa_strength
    {α G cPhi cPsi bPhi bPsi lam R₀ : ℝ}
    (hα : 0 < α) (hG : 0 < G) (hlam : 0 < lam) (hR₀ : 0 < R₀)
    {Φ Ψ : Coordinates → ℝ} {ρ : ℝ → ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) (hΨ : ContDiff ℝ ∞ Ψ)
    (hΦ_stat : ∀ x : Coordinates, pd 0 Φ x = 0)
    (hΨ_stat : ∀ x : Coordinates, pd 0 Ψ x = 0)
    (hΦ_rad : ∀ x : Coordinates, Φ x = Φ ![0, spatialRadius x, 0, 0])
    (hΨ_rad : ∀ x : Coordinates, Ψ x = Ψ ![0, spatialRadius x, 0, 0])
    (hρ_cont : ContinuousOn ρ (Icc 0 R₀))
    (hρ_nonneg : ∀ s ∈ Icc 0 R₀, 0 ≤ ρ s)
    (hρ_supp : ∀ r : ℝ, R₀ < r → ρ r = 0)
    (hM_pos : 0 < 4 * Real.pi * ∫ s in (0 : ℝ)..R₀, s ^ 2 * ρ s)
    (hext_Phi : ∀ x : Coordinates, R₀ < spatialRadius x →
      Φ x = staticYukawaProfile cPhi bPhi lam (spatialRadius x))
    (hext_Psi : ∀ x : Coordinates, R₀ < spatialRadius x →
      Ψ x = staticYukawaProfile cPsi bPsi lam (spatialRadius x))
    (hfield : ∀ x : Coordinates, ∀ a b : Fin 4,
      linHigherCurvatureOp α (staticIsotropicPerturbation Φ Ψ) a b x =
        8 * Real.pi * G * staticRadialDustStress ρ x a b) :
    let M := 4 * Real.pi * ∫ s in (0 : ℝ)..R₀, s ^ 2 * ρ s
    lam = yukawaRange α ∧
    cPhi = G * M ∧
    cPsi = G * M ∧
    bPsi = -bPhi ∧
    bPhi = (G / 3) * (4 * Real.pi * lam * ∫ s in (0 : ℝ)..R₀, s * ρ s * Real.sinh (s / lam)) ∧
    (1 / 3) * (G * M) ≤ bPhi ∧
    bPhi ≤ (1 / 3) * (G * M) * yukawaFormFactor lam R₀ ∧
    Tendsto (yukawaFormFactor lam) (𝓝[>] 0) (𝓝 1) := by
  intro M
  let h : MetricField := staticIsotropicPerturbation Φ Ψ
  let h_ext : MetricField := staticSphericalYukawaPerturbation cPhi cPsi bPhi bPsi lam
  have hstatic := staticIsotropic_linHigherCurvatureOp_eq isOpen_univ
    hΦ.contDiffOn hΨ.contDiffOn (fun y _ => hΦ_stat y) (fun y _ => hΨ_stat y) α
  have hext_eq_h : ∀ y ∈ {x : Coordinates | R₀ < spatialRadius x}, h y = h_ext y := fun y hy => by
    dsimp only [h, h_ext, staticSphericalYukawaPerturbation, staticIsotropicPerturbation]
    rw [hext_Phi y hy, hext_Psi y hy]
  have hext_vac : ∀ x : Coordinates, R₀ < spatialRadius x →
      ∀ a b : Fin 4, linHigherCurvatureOp α h_ext a b x = 0 := by
    intro x hxR a b
    have hcongr := (linHigherCurvatureOp_congr_on_open (ballExterior_isOpen R₀) hext_eq_h α hxR).2
      a b
    rw [← hcongr, hfield x a b]
    unfold staticRadialDustStress
    simp only [Matrix.of_apply]
    split_ifs
    · rw [hρ_supp (spatialRadius x) hxR, mul_zero]
    · rw [mul_zero]
  obtain ⟨hcEq, hbranch⟩ :=
    (yukawa_vacuum_classification_on_ball_exterior hlam hR₀.le).mp hext_vac
  have hbPsi_eq : bPsi = -bPhi := by
    rcases hbranch with ⟨rfl, rfl⟩ | ⟨_, _, hneg⟩
    · simp
    · exact hneg
  obtain ⟨hlap_sum, htrace_eq⟩ := dust_body_laplacian_and_trace hΦ hΨ hΦ_stat hΨ_stat hfield
  obtain ⟨hcPhi_eq, hcPsi_eq⟩ := dust_body_mass_matching hlam hR₀ hΦ hΨ hΦ_rad hΨ_rad
    hρ_cont hρ_supp hext_Phi hext_Psi hcEq hbPsi_eq hlap_sum
  have hΦ_rad_ax := radial_smooth_axis_laplacian hΦ (fun x _ => hΦ_rad x)
  have hΨ_rad_ax := radial_smooth_axis_laplacian hΨ (fun x _ => hΨ_rad x)
  have hR_sm : ContDiff ℝ ∞ (linScalarCurvature h) := by
    have hsmOn : ContDiffOn ℝ ∞ (linScalarCurvature h) univ :=
      ((contDiffOn_const.mul (spatialLaplacian_smooth isOpen_univ hΨ.contDiffOn)).sub
        (contDiffOn_const.mul (spatialLaplacian_smooth isOpen_univ hΦ.contDiffOn))).congr
        fun y hy => (hstatic y hy).2.1
    exact contDiffOn_univ.mp hsmOn
  have hR_rad : ∀ x ∈ exteriorDomain,
      linScalarCurvature h x = linScalarCurvature h ![0, spatialRadius x, 0, 0] := by
    intro x hx
    rw [(hstatic x (mem_univ x)).2.1, (hstatic ![0, spatialRadius x, 0, 0] (mem_univ _)).2.1,
      hΨ_rad_ax.2.2 x hx, hΦ_rad_ax.2.2 x hx]
  let lam_α : ℝ := yukawaRange α
  have hlam_α_pos : 0 < lam_α := Real.sqrt_pos.mpr (by linarith)
  have hlam_α_sq : lam_α ^ 2 = 3 * α := Real.sq_sqrt (by linarith)
  let u : ℝ → ℝ := fun r => r * linScalarCurvature h ![0, r, 0, 0]
  let B : ℝ → ℝ := fun r =>
    deriv u r * Real.sinh (r / lam_α) - (u r / lam_α) * Real.cosh (r / lam_α)
  obtain ⟨hB_sm, hB_deriv_nonneg⟩ :=
    dust_body_wronskian_deriv hα hlam_α_pos hlam_α_sq hR_sm hR_rad htrace_eq
  have hB_R₀ : B R₀ =
      -(8 * Real.pi * G / (3 * α)) * ∫ s in (0 : ℝ)..R₀, s * ρ s * Real.sinh (s / lam_α) := by
    have hint : IntervalIntegrable
        (fun s : ℝ => -(8 * Real.pi * G / (3 * α)) * s * ρ s * Real.sinh (s / lam_α))
        MeasureTheory.volume 0 R₀ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hR₀.le]
      have hsc : ContinuousOn (fun s : ℝ => Real.sinh (s / lam_α)) (Icc 0 R₀) :=
        (Real.continuous_sinh.comp (continuous_id.div_const lam_α)).continuousOn
      exact ((continuousOn_const.mul continuousOn_id).mul hρ_cont).mul hsc
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r hr => hB_deriv_nonneg r (by rw [uIcc_of_le hR₀.le] at hr; exact hr.1)) hint
    have hB0 : B 0 = 0 := by simp [B, u]
    have hpull : (∫ s in (0 : ℝ)..R₀,
        -(8 * Real.pi * G / (3 * α)) * s * ρ s * Real.sinh (s / lam_α)) =
        -(8 * Real.pi * G / (3 * α)) * ∫ s in (0 : ℝ)..R₀, s * ρ s * Real.sinh (s / lam_α) := by
      have heq : (fun s : ℝ => -(8 * Real.pi * G / (3 * α)) * s * ρ s * Real.sinh (s / lam_α)) =
          fun s => -(8 * Real.pi * G / (3 * α)) * (s * ρ s * Real.sinh (s / lam_α)) :=
        funext fun s => by ring
      rw [heq, intervalIntegral.integral_const_mul]
    linarith
  have hB_ext : B (R₀ + 1) = B R₀ := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith : R₀ ≤ R₀ + 1)
      hB_sm.continuous.continuousOn
      (fun r hr => by
        have h0 := hB_deriv_nonneg r (by linarith [hr.1])
        rw [hρ_supp r hr.1, mul_zero, zero_mul] at h0
        exact h0)
      intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hftc
    linarith
  obtain ⟨hInt_sinh_lb, hInt_sinh_ub⟩ :=
    dust_body_sinh_integral_bounds hlam_α_pos hR₀ hρ_cont hρ_nonneg
  have hB_R1_neg : B (R₀ + 1) < 0 := by
    have hM1 : 0 < ∫ s in (0 : ℝ)..R₀, s ^ 2 * ρ s := by
      have h4π : 0 < 4 * Real.pi := by have := Real.pi_pos; positivity
      nlinarith
    have hInt_pos : 0 < ∫ s in (0 : ℝ)..R₀, s * ρ s * Real.sinh (s / lam_α) :=
      (mul_pos_iff_of_pos_left hlam_α_pos).mp (lt_of_lt_of_le hM1 hInt_sinh_lb)
    rw [hB_ext, hB_R₀]
    have hc : 0 < 8 * Real.pi * G / (3 * α) := by have := Real.pi_pos; positivity
    nlinarith
  have hbPhi_ne : bPhi ≠ 0 := by
    intro hbPhi0
    have hbPsi0 : bPsi = 0 := by rw [hbPsi_eq, hbPhi0, neg_zero]
    have hu_ev : u =ᶠ[𝓝 (R₀ + 1)] fun _ => 0 := by
      filter_upwards [isOpen_Ioi.mem_nhds (show R₀ < R₀ + 1 by linarith)] with r hr
      have hrp : 0 < r := lt_trans hR₀ hr
      have hax := axisPoint_mem_exteriorDomain hrp
      have hR_c := (linHigherCurvatureOp_congr_on_open (ballExterior_isOpen R₀) hext_eq_h α
        (x := ![0, r, 0, 0]) (by change R₀ < spatialRadius ![0, r, 0, 0]; rw [hax.2]; exact hr)).1
      have hΦ_sm1 := (staticYukawaProfile_smooth_and_derivs cPhi bPhi hlam).1
      have hΨ_sm1 := (staticYukawaProfile_smooth_and_derivs cPsi bPsi hlam).1
      have hΦ_ch := radial_chain_pd hΦ_sm1
      have hΨ_ch := radial_chain_pd hΨ_sm1
      have hst_e := (staticIsotropic_linHigherCurvatureOp_eq exteriorDomain_isOpen
        hΦ_ch.1 hΨ_ch.1 hΦ_ch.2.1 hΨ_ch.2.1 α ![0, r, 0, 0] hax.1).2.1
      have hR0 : linScalarCurvature h_ext ![0, r, 0, 0] = 0 := by
        change linScalarCurvature (staticIsotropicPerturbation
          (fun x => staticYukawaProfile cPhi bPhi lam (spatialRadius x))
          (fun x => staticYukawaProfile cPsi bPsi lam (spatialRadius x))) ![0, r, 0, 0] = 0
        rw [hst_e, spatialLaplacian_staticYukawaProfile cPsi bPsi hlam hax.1,
          spatialLaplacian_staticYukawaProfile cPhi bPhi hlam hax.1, hbPhi0, hbPsi0]
        simp [staticYukawaProfile]
      dsimp only [u]
      rw [hR_c, hR0, mul_zero]
    have hu0 : u (R₀ + 1) = 0 := hu_ev.eq_of_nhds
    have hdu0 : deriv u (R₀ + 1) = 0 := by rw [hu_ev.deriv_eq, deriv_const]
    have hB0 : B (R₀ + 1) = 0 := by simp [B, hu0, hdu0]
    linarith
  have hlam_eq : lam = lam_α := by
    rcases hbranch with ⟨h0, _⟩ | ⟨_, hle, _⟩
    · exact (hbPhi_ne h0).elim
    · exact hle
  have hB_R1_val : B (R₀ + 1) = -(2 * bPhi / (α * lam_α)) := by
    have hu_ev : u =ᶠ[𝓝 (R₀ + 1)] fun r => (2 * bPhi / α) * Real.exp (-(r / lam_α)) := by
      filter_upwards [isOpen_Ioi.mem_nhds (show R₀ < R₀ + 1 by linarith)] with r hr
      have hrp : 0 < r := lt_trans hR₀ hr
      have hax := axisPoint_mem_exteriorDomain hrp
      have hR_c := (linHigherCurvatureOp_congr_on_open (ballExterior_isOpen R₀) hext_eq_h α
        (x := ![0, r, 0, 0]) (by change R₀ < spatialRadius ![0, r, 0, 0]; rw [hax.2]; exact hr)).1
      have hΦ_sm1 := (staticYukawaProfile_smooth_and_derivs cPhi bPhi hlam).1
      have hΨ_sm1 := (staticYukawaProfile_smooth_and_derivs cPsi bPsi hlam).1
      have hΦ_ch := radial_chain_pd hΦ_sm1
      have hΨ_ch := radial_chain_pd hΨ_sm1
      have hst_e := (staticIsotropic_linHigherCurvatureOp_eq exteriorDomain_isOpen
        hΦ_ch.1 hΨ_ch.1 hΦ_ch.2.1 hΨ_ch.2.1 α ![0, r, 0, 0] hax.1).2.1
      have hR_val : linScalarCurvature h_ext ![0, r, 0, 0] =
          (2 * bPhi / α) * Real.exp (-(r / lam_α)) / r := by
        change linScalarCurvature (staticIsotropicPerturbation
          (fun x => staticYukawaProfile cPhi bPhi lam (spatialRadius x))
          (fun x => staticYukawaProfile cPsi bPsi lam (spatialRadius x))) ![0, r, 0, 0] = _
        rw [hst_e, spatialLaplacian_staticYukawaProfile cPsi bPsi hlam hax.1,
          spatialLaplacian_staticYukawaProfile cPhi bPhi hlam hax.1, hax.2, hbPsi_eq, hlam_eq]
        unfold staticYukawaProfile
        rw [hlam_α_sq]
        field_simp [hα.ne', hrp.ne']
        ring
      dsimp only [u]
      rw [hR_c, hR_val, mul_div_cancel₀ _ hrp.ne']
    have hu_val : u (R₀ + 1) = (2 * bPhi / α) * Real.exp (-((R₀ + 1) / lam_α)) := hu_ev.eq_of_nhds
    have hdu_val : deriv u (R₀ + 1) =
        -(2 * bPhi / (α * lam_α)) * Real.exp (-((R₀ + 1) / lam_α)) := by
      rw [hu_ev.deriv_eq]
      have hd : HasDerivAt (fun r : ℝ => (2 * bPhi / α) * Real.exp (-(r / lam_α)))
          (-(2 * bPhi / (α * lam_α)) * Real.exp (-((R₀ + 1) / lam_α))) (R₀ + 1) := by
        have h1 :=
          (((hasDerivAt_id' (R₀ + 1)).div_const lam_α).fun_neg.exp).const_mul (2 * bPhi / α)
        convert h1 using 1
        field_simp [hα.ne', hlam_α_pos.ne']
      exact hd.deriv
    dsimp only [B]
    rw [hu_val, hdu_val]
    have hsc : Real.sinh ((R₀ + 1) / lam_α) + Real.cosh ((R₀ + 1) / lam_α) =
        Real.exp ((R₀ + 1) / lam_α) := by
      rw [Real.sinh_eq, Real.cosh_eq]
      ring
    have hexp1 : Real.exp (-((R₀ + 1) / lam_α)) * Real.exp ((R₀ + 1) / lam_α) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have halg : -(2 * bPhi / (α * lam_α)) * Real.exp (-((R₀ + 1) / lam_α)) *
          Real.sinh ((R₀ + 1) / lam_α) -
        (2 * bPhi / α) * Real.exp (-((R₀ + 1) / lam_α)) / lam_α *
          Real.cosh ((R₀ + 1) / lam_α) =
        -(2 * bPhi / (α * lam_α)) *
          (Real.exp (-((R₀ + 1) / lam_α)) *
            (Real.sinh ((R₀ + 1) / lam_α) + Real.cosh ((R₀ + 1) / lam_α))) := by
      field_simp [hα.ne', hlam_α_pos.ne']
      ring
    rw [halg, hsc, hexp1, mul_one]
  have hbPhi_exact :
      bPhi = (G / 3) * (4 * Real.pi * lam * ∫ s in (0 : ℝ)..R₀, s * ρ s * Real.sinh (s / lam)) := by
    have hEq := hB_R1_val.symm.trans (hB_ext.trans hB_R₀)
    have hmul := congrArg (fun z => (-(α * lam_α / 2)) * z) hEq
    have hlhs : -(α * lam_α / 2) * -(2 * bPhi / (α * lam_α)) = bPhi := by
      field_simp [hα.ne', hlam_α_pos.ne']
    have hrhs : -(α * lam_α / 2) *
        (-(8 * Real.pi * G / (3 * α)) * ∫ s in (0 : ℝ)..R₀, s * ρ s * Real.sinh (s / lam_α)) =
        (G / 3) * (4 * Real.pi * lam_α * ∫ s in (0 : ℝ)..R₀, s * ρ s * Real.sinh (s / lam_α)) := by
      field_simp [hα.ne']
      ring
    rw [hlhs, hrhs] at hmul
    rwa [← hlam_eq] at hmul
  have hbPhi_lb : (1 / 3) * (G * M) ≤ bPhi := by
    rw [hbPhi_exact, hlam_eq]
    have h4πG : 0 ≤ 4 * Real.pi * G / 3 := by have := Real.pi_pos; positivity
    calc (1 / 3) * (G * M)
        = (4 * Real.pi * G / 3) * ∫ s in (0 : ℝ)..R₀, s ^ 2 * ρ s := by
            dsimp only [M]; ring
      _ ≤ (4 * Real.pi * G / 3) *
            (lam_α * ∫ s in (0 : ℝ)..R₀, s * ρ s * Real.sinh (s / lam_α)) :=
            mul_le_mul_of_nonneg_left hInt_sinh_lb h4πG
      _ = (G / 3) *
            (4 * Real.pi * lam_α * ∫ s in (0 : ℝ)..R₀, s * ρ s * Real.sinh (s / lam_α)) := by
            ring
  have hbPhi_ub : bPhi ≤ (1 / 3) * (G * M) * yukawaFormFactor lam R₀ := by
    have h4πG : 0 ≤ 4 * Real.pi * G / 3 := by have := Real.pi_pos; positivity
    have hR₀_le : R₀ * bPhi ≤ R₀ * ((1 / 3) * (G * M) * yukawaFormFactor lam R₀) := by
      rw [hbPhi_exact, hlam_eq]
      unfold yukawaFormFactor
      calc R₀ * ((G / 3) *
              (4 * Real.pi * lam_α * ∫ s in (0 : ℝ)..R₀, s * ρ s * Real.sinh (s / lam_α)))
          = (4 * Real.pi * G / 3) *
              (R₀ * (lam_α * ∫ s in (0 : ℝ)..R₀, s * ρ s * Real.sinh (s / lam_α))) := by ring
        _ ≤ (4 * Real.pi * G / 3) *
              (lam_α * Real.sinh (R₀ / lam_α) * ∫ s in (0 : ℝ)..R₀, s ^ 2 * ρ s) :=
              mul_le_mul_of_nonneg_left hInt_sinh_ub h4πG
        _ = R₀ * ((1 / 3) * (G * M) * (Real.sinh (R₀ / lam_α) / (R₀ / lam_α))) := by
              dsimp only [M]
              field_simp [hR₀.ne', hlam_α_pos.ne']
    exact le_of_mul_le_mul_left hR₀_le hR₀
  exact ⟨hlam_eq, hcPhi_eq, hcPsi_eq, hbPsi_eq, hbPhi_exact, hbPhi_lb, hbPhi_ub,
    tendsto_yukawaFormFactor hlam⟩

private theorem strictAntiOn_yukawaForceKernel :
    StrictAntiOn (fun u : ℝ => (1 + u) * Real.exp (-u)) (Ioi 0) := by
  have hd : ∀ u : ℝ, HasDerivAt (fun t : ℝ => (1 + t) * Real.exp (-t)) (-u * Real.exp (-u)) u :=
    fun u => by
      have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 u := (hasDerivAt_id' u).const_add 1
      have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-u)) u := by
        simpa using (hasDerivAt_id' u).neg.exp
      convert h1.fun_mul h2 using 1
      ring
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun u _ => (hd u).continuousAt.continuousWithinAt) fun u hu => ?_
  have hu0 : 0 < u := by simpa [interior_Ioi] using hu
  rw [(hd u).deriv]
  have hexp : 0 < Real.exp (-u) := Real.exp_pos (-u)
  nlinarith

theorem higherCurvature_yukawa_force_strength_relaxation_and_bounds :
    (∀ c b lam r : ℝ, 0 < c → 0 < lam → 0 < r →
      pd 1 (fun x => staticYukawaProfile c b lam (spatialRadius x)) ![0, r, 0, 0] =
        (c / r ^ 2) * (1 + yukawaForceEnhancement (b / c) lam r)) ∧
    (∀ c lam r : ℝ, 0 < c → 0 < lam → 0 < r →
      pd 1 (fun x => staticYukawaProfile c (c / 3) lam (spatialRadius x)) ![0, r, 0, 0] =
        (c / r ^ 2) * (1 + yukawaForceEnhancement (1 / 3) lam r)) ∧
    (∀ s₁ s₂ lam r : ℝ, 0 < lam → 0 < r →
      (s₁ < s₂ ↔ yukawaForceEnhancement s₁ lam r < yukawaForceEnhancement s₂ lam r)) ∧
    (∀ s lam₁ lam₂ r : ℝ, 0 < s → 0 < lam₁ → lam₁ < lam₂ → 0 < r →
      yukawaForceEnhancement s lam₁ r < yukawaForceEnhancement s lam₂ r) ∧
    (∀ s₁ s₂ lam₁ lam₂ r : ℝ, 0 < s₁ → s₁ < s₂ → 0 < lam₁ → 0 < lam₂ → 0 < r →
      yukawaForceEnhancement s₂ lam₁ r = yukawaForceEnhancement s₁ lam₂ r → lam₁ < lam₂) ∧
    (∀ lam₁ lam₃ r : ℝ, 0 < lam₁ → 0 < lam₃ → 0 < r →
      yukawaForceEnhancement 1 lam₁ r = yukawaForceEnhancement (1 / 3) lam₃ r → lam₁ < lam₃) ∧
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
  have hforce : ∀ c b lam r : ℝ, 0 < c → 0 < lam → 0 < r →
      pd 1 (fun x => staticYukawaProfile c b lam (spatialRadius x)) ![0, r, 0, 0] =
        (c / r ^ 2) * (1 + yukawaForceEnhancement (b / c) lam r) := by
    intro c b lam r hc hlam hr
    have hax := axisPoint_mem_exteriorDomain hr
    obtain ⟨hsm, hd1, _⟩ := staticYukawaProfile_smooth_and_derivs c b hlam
    have hch := (radial_chain_pd hsm).2.2 ![0, r, 0, 0] hax.1 0
    simp only [hax.2] at hch
    change r * pd 1 (fun x => staticYukawaProfile c b lam (spatialRadius x)) ![0, r, 0, 0] =
      deriv (staticYukawaProfile c b lam) r * r at hch
    have hpd : pd 1 (fun x => staticYukawaProfile c b lam (spatialRadius x)) ![0, r, 0, 0] =
        deriv (staticYukawaProfile c b lam) r := mul_left_cancel₀ hr.ne' (by linarith)
    rw [hpd]
    have hmul : r ^ 2 * deriv (staticYukawaProfile c b lam) r =
        r ^ 2 * ((c / r ^ 2) * (1 + yukawaForceEnhancement (b / c) lam r)) := by
      rw [hd1 hr]
      unfold yukawaForceEnhancement
      field_simp [hc.ne', hr.ne']
    exact mul_left_cancel₀ (pow_ne_zero 2 hr.ne') hmul
  have hmono_s : ∀ s₁ s₂ lam r : ℝ, 0 < lam → 0 < r →
      (s₁ < s₂ ↔ yukawaForceEnhancement s₁ lam r < yukawaForceEnhancement s₂ lam r) := by
    intro s₁ s₂ lam r hlam hr
    have hker : 0 < (1 + r / lam) * Real.exp (-(r / lam)) :=
      mul_pos (by positivity) (Real.exp_pos _)
    unfold yukawaForceEnhancement
    rw [mul_assoc s₁, mul_assoc s₂]
    exact (mul_lt_mul_iff_of_pos_right hker).symm
  have hmono_lam : ∀ s lam₁ lam₂ r : ℝ, 0 < s → 0 < lam₁ → lam₁ < lam₂ → 0 < r →
      yukawaForceEnhancement s lam₁ r < yukawaForceEnhancement s lam₂ r := by
    intro s lam₁ lam₂ r hs h₁ h₁₂ hr
    have hdiv : r / lam₂ < r / lam₁ := div_lt_div_of_pos_left hr h₁ h₁₂
    have hk := strictAntiOn_yukawaForceKernel (div_pos hr (lt_trans h₁ h₁₂)) (div_pos hr h₁) hdiv
    unfold yukawaForceEnhancement
    rw [mul_assoc s, mul_assoc s]
    exact mul_lt_mul_of_pos_left hk hs
  have hrelax : ∀ s₁ s₂ lam₁ lam₂ r : ℝ, 0 < s₁ → s₁ < s₂ → 0 < lam₁ → 0 < lam₂ → 0 < r →
      yukawaForceEnhancement s₂ lam₁ r = yukawaForceEnhancement s₁ lam₂ r → lam₁ < lam₂ := by
    intro s₁ s₂ lam₁ lam₂ r hs₁ hs₁₂ h₁ h₂ hr heq
    by_contra hle
    push Not at hle
    have hstep1 : yukawaForceEnhancement s₁ lam₂ r ≤ yukawaForceEnhancement s₁ lam₁ r := by
      rcases hle.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact (hmono_lam s₁ lam₂ lam₁ r hs₁ h₂ hlt hr).le
    have hstep2 : yukawaForceEnhancement s₁ lam₁ r < yukawaForceEnhancement s₂ lam₁ r :=
      (hmono_s s₁ s₂ lam₁ r h₁ hr).mp hs₁₂
    linarith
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
  refine ⟨hforce, ?_, hmono_s, hmono_lam, hrelax, ?_, hbound, ?_, ?_, ?_, ?_, ?_⟩
  · intro c lam r hc hlam hr
    rw [hforce c (c / 3) lam r hc hlam hr]
    have hdiv : c / 3 / c = 1 / 3 := by field_simp [hc.ne']
    rw [hdiv]
  · intro lam₁ lam₃ r h₁ h₃ hr heq
    exact hrelax (1 / 3) 1 lam₁ lam₃ r (by norm_num) (by norm_num) h₁ h₃ hr heq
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
assert_pure_kernel staticRadialDustStress
assert_pure_kernel yukawaFormFactor
assert_pure_kernel yukawaForceEnhancement
assert_pure_kernel exampleCurvedMetricFamily
assert_pure_kernel exampleCurvedMetricField
assert_pure_kernel exampleDustStressField

assert_no_sorry higherCurvature_linearized_from_solutions
assert_pure_kernel higherCurvature_linearized_from_solutions
assert_statement_coupled higherCurvature_linearized_from_solutions
  [HigherCurvatureSolutions, einsteinMatrix, quadraticFRTensor, linHigherCurvatureOp,
    linScalarCurvature, flatDalembertian, flatTrace]

assert_no_sorry higherCurvature_linearized_from_solutions_witness
assert_pure_kernel higherCurvature_linearized_from_solutions_witness
assert_statement_coupled higherCurvature_linearized_from_solutions_witness
  [exampleCurvedMetricFamily, HigherCurvatureSolutions, einsteinMatrix, quadraticFRTensor,
    linHigherCurvatureOp, linScalarCurvature, flatDalembertian, flatTrace]

assert_no_sorry staticIsotropic_linHigherCurvatureOp_eq
assert_pure_kernel staticIsotropic_linHigherCurvatureOp_eq
assert_statement_coupled staticIsotropic_linHigherCurvatureOp_eq
  [staticIsotropicPerturbation, perturbedMetric, einsteinMatrix, quadraticFRTensor,
    linHigherCurvatureOp, linScalarCurvature, spatialLaplacian, flatTrace]

assert_no_sorry higherCurvature_static_spherical_yukawa_family
assert_pure_kernel higherCurvature_static_spherical_yukawa_family
assert_statement_coupled higherCurvature_static_spherical_yukawa_family
  [staticSphericalYukawaPerturbation, exteriorDomain, linHigherCurvatureOp, yukawaRange,
    staticYukawaProfile]

assert_no_sorry higherCurvature_static_dust_body_yukawa_strength
assert_pure_kernel higherCurvature_static_dust_body_yukawa_strength
assert_statement_coupled higherCurvature_static_dust_body_yukawa_strength
  [staticIsotropicPerturbation, staticRadialDustStress, staticYukawaProfile, spatialRadius,
    linHigherCurvatureOp, yukawaRange, yukawaFormFactor]

assert_no_sorry higherCurvature_yukawa_force_strength_relaxation_and_bounds
assert_pure_kernel higherCurvature_yukawa_force_strength_relaxation_and_bounds
assert_statement_coupled higherCurvature_yukawa_force_strength_relaxation_and_bounds
  [staticYukawaProfile, spatialRadius, yukawaForceEnhancement, yukawaRange,
    eotWash2020LambdaStrengthOne, eotWash2020LambdaTwoSidedOneThirdGrid,
    eotWash2020LambdaPosOneThirdGrid]

end PhysProof.HigherCurvatureWeakFieldYukawa
