import PhysProof.Physics.QFT.LCQFTFreeScalar.ConformalRegion
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Scalar curvature in two coordinates from Christoffel symbols, its value `box2 (log w) / w` for the metric `w · (-dt² + dx²)`, and three curved conformal regions: a de Sitter patch, expanding universes, and a Gaussian plane. -/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace PhysProof.LCQFT.FreeScalar.Minkowski2

section Coordinates

def coordVec : Fin 2 → ℝ × ℝ
  | 0 => (1, 0)
  | 1 => (0, 1)

def coordDeriv (i : Fin 2) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ f p (coordVec i)

def christoffel2 (g : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (k i j : Fin 2) (p : ℝ × ℝ) : ℝ :=
  1 / 2 * ∑ l, (g p)⁻¹ k l * (coordDeriv i (fun q => g q j l) p +
    coordDeriv j (fun q => g q i l) p - coordDeriv l (fun q => g q i j) p)

def riemann2 (g : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (r s m n : Fin 2) (p : ℝ × ℝ) : ℝ :=
  coordDeriv m (christoffel2 g r n s) p - coordDeriv n (christoffel2 g r m s) p +
    ∑ l, (christoffel2 g r m l p * christoffel2 g l n s p -
      christoffel2 g r n l p * christoffel2 g l m s p)

def ricci2 (g : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (s n : Fin 2) (p : ℝ × ℝ) : ℝ :=
  ∑ r, riemann2 g r s r n p

def scalarCurvature2 (g : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑ s, ∑ n, (g p)⁻¹ s n * ricci2 g s n p

def conformalMetric2 (w : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-w p, 0; 0, w p]

theorem conformalMetric2_inv {w : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hw : w p ≠ 0) :
    (conformalMetric2 w p)⁻¹ = !![-(w p)⁻¹, 0; 0, (w p)⁻¹] := by
  apply Matrix.inv_eq_right_inv
  rw [conformalMetric2, Matrix.mul_fin_two, Matrix.one_fin_two]
  congr 1
  simp [hw]

theorem coordDeriv_local {φ ψ : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (heq : ∀ y ∈ U, φ y = ψ y) (i : Fin 2) {x : ℝ × ℝ} (hx : x ∈ U) :
    coordDeriv i φ x = coordDeriv i ψ x :=
  fderiv_eval_local hU heq (coordVec i) x hx

theorem coordDeriv_neg (i : Fin 2) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    coordDeriv i (fun q => -f q) p = -coordDeriv i f p := by
  rw [coordDeriv, fderiv_fun_neg]
  rfl

theorem coordDeriv_zero (i : Fin 2) (p : ℝ × ℝ) : coordDeriv i (fun _ => (0 : ℝ)) p = 0 := by
  simp [coordDeriv]

theorem coordDeriv_log {w : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hd : DifferentiableAt ℝ w p)
    (hw : w p ≠ 0) (i : Fin 2) :
    coordDeriv i (fun q => Real.log (w q)) p = (w p)⁻¹ * coordDeriv i w p := by
  rw [coordDeriv, (hd.hasFDerivAt.log hw).fderiv]
  rfl

theorem christoffel2_conformal {w : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hd : DifferentiableAt ℝ w p)
    (hw : w p ≠ 0) (k i j : Fin 2) :
    christoffel2 (conformalMetric2 w) k i j p =
      1 / 2 * coordDeriv (k + i + j) (fun q => Real.log (w q)) p := by
  rw [coordDeriv_log hd hw, christoffel2, conformalMetric2_inv hw]
  have h00 : (fun q => conformalMetric2 w q 0 0) = fun q => -w q := rfl
  have h01 : (fun q => conformalMetric2 w q 0 1) = fun _ => (0 : ℝ) := rfl
  have h10 : (fun q => conformalMetric2 w q 1 0) = fun _ => (0 : ℝ) := rfl
  have h11 : (fun q => conformalMetric2 w q 1 1) = fun q => w q := rfl
  have e2 : (1 + 1 : Fin 2) = 0 := rfl
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_two, h00, h01, h10, h11, e2, coordDeriv_neg, coordDeriv_zero] <;> ring

theorem differentiableAt_coordDeriv {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : ContDiffAt ℝ ∞ f p)
    (i : Fin 2) : DifferentiableAt ℝ (coordDeriv i f) p := by
  have h : ContDiffAt ℝ ∞ (fderiv ℝ f) p := hf.fderiv_right (by simp)
  exact (h.differentiableAt (by simp)).clm_apply (differentiableAt_const _)

theorem coordDeriv_const_mul (c : ℝ) {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p)
    (i : Fin 2) : coordDeriv i (fun q => c * f q) p = c * coordDeriv i f p := by
  rw [coordDeriv, (hf.hasFDerivAt.const_mul c).fderiv]
  rfl

theorem coordDeriv_christoffel2_conformal {w : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hw_sm : ContDiffOn ℝ ∞ w U) (hw : ∀ p ∈ U, w p ≠ 0) {p : ℝ × ℝ} (hp : p ∈ U)
    (m k i j : Fin 2) :
    coordDeriv m (christoffel2 (conformalMetric2 w) k i j) p =
      1 / 2 * coordDeriv m (coordDeriv (k + i + j) fun q => Real.log (w q)) p := by
  have hlog : ContDiffAt ℝ ∞ (fun q => Real.log (w q)) p :=
    (hw_sm.contDiffAt (hU.mem_nhds hp)).log (hw p hp)
  rw [coordDeriv_local hU (fun q hq => christoffel2_conformal
    ((hw_sm.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)) (hw q hq) k i j) m hp]
  exact coordDeriv_const_mul (1 / 2) (differentiableAt_coordDeriv hlog (k + i + j)) m

theorem scalarCurvature2_conformal {w : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hw_sm : ContDiffOn ℝ ∞ w U) (hw : ∀ p ∈ U, w p ≠ 0) {p : ℝ × ℝ} (hp : p ∈ U) :
    scalarCurvature2 (conformalMetric2 w) p =
      (w p)⁻¹ * box2 (fun q => Real.log (w q)) p := by
  have hΓ := christoffel2_conformal
    ((hw_sm.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)) (hw p hp)
  have hdΓ := coordDeriv_christoffel2_conformal hU hw_sm hw hp
  have hbox : box2 (fun q => Real.log (w q)) p =
      coordDeriv 0 (coordDeriv 0 fun q => Real.log (w q)) p -
        coordDeriv 1 (coordDeriv 1 fun q => Real.log (w q)) p := rfl
  have a1 : (0 + 0 : Fin 2) = 0 := rfl
  have a2 : (0 + 1 : Fin 2) = 1 := rfl
  have a3 : (1 + 0 : Fin 2) = 1 := rfl
  have a4 : (1 + 1 : Fin 2) = 0 := rfl
  have i00 : (!![-(w p)⁻¹, 0; 0, (w p)⁻¹] : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = -(w p)⁻¹ := rfl
  have i01 : (!![-(w p)⁻¹, 0; 0, (w p)⁻¹] : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := rfl
  have i10 : (!![-(w p)⁻¹, 0; 0, (w p)⁻¹] : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := rfl
  have i11 : (!![-(w p)⁻¹, 0; 0, (w p)⁻¹] : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = (w p)⁻¹ := rfl
  rw [hbox]
  simp only [scalarCurvature2, ricci2, riemann2, Fin.sum_univ_two, conformalMetric2_inv (hw p hp),
    hΓ, hdΓ, a1, a2, a3, a4, i00, i01, i10, i11]
  ring

end Coordinates

section RegionCurvature

def ConformalRegion.scalarCurvature (A : ConformalRegion) (p : ℝ × ℝ) : ℝ :=
  scalarCurvature2 (conformalMetric2 A.factor) p

theorem ConformalRegion.metric_eq_matrix (A : ConformalRegion) (p v w : ℝ × ℝ) :
    A.metric p v w = conformalMetric2 A.factor p 0 0 * (v.1 * w.1) +
      conformalMetric2 A.factor p 0 1 * (v.1 * w.2) +
      conformalMetric2 A.factor p 1 0 * (v.2 * w.1) +
      conformalMetric2 A.factor p 1 1 * (v.2 * w.2) := by
  change A.factor p * (-(v.1 * w.1) + v.2 * w.2) = -A.factor p * (v.1 * w.1) +
    0 * (v.1 * w.2) + 0 * (v.2 * w.1) + A.factor p * (v.2 * w.2)
  ring

theorem ConformalRegion.scalarCurvature_eq_box (A : ConformalRegion) {p : ℝ × ℝ}
    (hp : p ∈ A.region.carrier) :
    A.scalarCurvature p = A.box (fun q => Real.log (A.factor q)) p :=
  scalarCurvature2_conformal A.region.isOpen A.factor_smooth
    (fun q hq => (A.factor_pos q hq).ne') hp

theorem box2_of_time {f f₁ f₂ : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (h1 : ∀ t ∈ I, HasDerivAt f (f₁ t) t) (h2 : ∀ t ∈ I, HasDerivAt f₁ (f₂ t) t)
    {p : ℝ × ℝ} (hp : p.1 ∈ I) : box2 (fun q => f q.1) p = f₂ p.1 := by
  have hU : IsOpen ((Prod.fst : ℝ × ℝ → ℝ) ⁻¹' I) := hI.preimage continuous_fst
  have key : ∀ (h h' : ℝ → ℝ), (∀ t ∈ I, HasDerivAt h (h' t) t) →
      ∀ q ∈ (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' I, ∀ v : ℝ × ℝ,
        fderiv ℝ (fun r : ℝ × ℝ => h r.1) q v = h' q.1 * v.1 := by
    intro h h' hh q hq v
    have hc : HasFDerivAt (fun r : ℝ × ℝ => h r.1)
        (h' q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
      (hh q.1 hq).comp_hasFDerivAt q hasFDerivAt_fst
    rw [hc.fderiv]
    rfl
  have ht : ∀ q ∈ (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' I, dTime (fun r => f r.1) q = f₁ q.1 := by
    intro q hq
    rw [dTime, key f f₁ h1 q hq, mul_one]
  have hs : ∀ q ∈ (Prod.fst : ℝ × ℝ → ℝ) ⁻¹' I,
      dSpace (fun r => f r.1) q = (fun _ : ℝ × ℝ => (0 : ℝ)) q := by
    intro q hq
    rw [dSpace, key f f₁ h1 q hq, mul_zero]
  have htt : dTime (dTime fun r => f r.1) p = f₂ p.1 := by
    have h := fderiv_eval_local hU ht (1, 0) p hp
    rw [key f₁ f₂ h2 p hp, mul_one] at h
    exact h
  have hss : dSpace (dSpace fun r => f r.1) p = 0 := by
    have h := fderiv_eval_local hU hs (0, 1) p hp
    rw [fderiv_fun_const] at h
    exact h
  rw [box2, htt, hss, sub_zero]

end RegionCurvature

section Examples

def flatRegion (U : Minkowski2Region) : ConformalRegion where
  region := U
  factor _ := 1
  factor_smooth := contDiffOn_const
  factor_pos _ _ := one_pos

theorem flatRegion_scalarCurvature (U : Minkowski2Region) {p : ℝ × ℝ} (hp : p ∈ U.carrier) :
    (flatRegion U).scalarCurvature p = 0 := by
  rw [ConformalRegion.scalarCurvature_eq_box (flatRegion U) hp, ConformalRegion.box]
  have h : (fun q => Real.log ((flatRegion U).factor q)) = 0 := by
    ext q
    exact Real.log_one
  rw [h, box2_zero, Pi.zero_apply, mul_zero]

def expandingUniverse (a : ℝ → ℝ) (t₀ t₁ : ℝ) (ha : ContDiffOn ℝ ∞ a (Ioo t₀ t₁))
    (hpos : ∀ t ∈ Ioo t₀ t₁, 0 < a t) : ConformalRegion where
  region := timeSlab t₀ t₁
  factor p := a p.1 ^ 2
  factor_smooth := (ha.comp contDiff_fst.contDiffOn fun _ hp => hp).pow 2
  factor_pos p hp := pow_pos (hpos p.1 hp) 2

theorem expandingUniverse_scalarCurvature {a : ℝ → ℝ} {t₀ t₁ : ℝ}
    (ha : ContDiffOn ℝ ∞ a (Ioo t₀ t₁)) (hpos : ∀ t ∈ Ioo t₀ t₁, 0 < a t) {p : ℝ × ℝ}
    (hp : p.1 ∈ Ioo t₀ t₁) :
    (expandingUniverse a t₀ t₁ ha hpos).scalarCurvature p =
      2 * (a p.1 * deriv (deriv a) p.1 - deriv a p.1 ^ 2) / a p.1 ^ 4 := by
  rw [ConformalRegion.scalarCurvature_eq_box _ (show p ∈ (timeSlab t₀ t₁).carrier from hp),
    ConformalRegion.box]
  have hd1 : ∀ t ∈ Ioo t₀ t₁, HasDerivAt a (deriv a t) t := fun t ht =>
    ((ha.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
  have hda : ContDiffOn ℝ ∞ (deriv a) (Ioo t₀ t₁) := ha.deriv_of_isOpen isOpen_Ioo (by simp)
  have hd2 : ∀ t ∈ Ioo t₀ t₁, HasDerivAt (deriv a) (deriv (deriv a) t) t := fun t ht =>
    ((hda.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
  have hf1 : ∀ t ∈ Ioo t₀ t₁,
      HasDerivAt (fun s => Real.log (a s ^ 2)) (2 * (deriv a t / a t)) t := by
    intro t ht
    have hne := (hpos t ht).ne'
    refine (((hd1 t ht).fun_pow 2).log (pow_ne_zero 2 hne)).congr_deriv ?_
    field_simp
    rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one]
    push_cast
    ring
  have hf2 : ∀ t ∈ Ioo t₀ t₁, HasDerivAt (fun s => 2 * (deriv a s / a s))
      (2 * ((deriv (deriv a) t * a t - deriv a t * deriv a t) / a t ^ 2)) t :=
    fun t ht => ((hd2 t ht).fun_div (hd1 t ht) (hpos t ht).ne').const_mul 2
  have hbox := box2_of_time isOpen_Ioo hf1 hf2 hp
  have hne := (hpos p.1 hp).ne'
  change (a p.1 ^ 2)⁻¹ * box2 (fun q => Real.log (a q.1 ^ 2)) p = _
  rw [hbox]
  field_simp

def deSitterRegion : Minkowski2Region where
  carrier := {p : ℝ × ℝ | p.1 < 0}
  isOpen := isOpen_lt continuous_fst continuous_const
  causallyConvex _ _ _ hy _ _ hzy := lt_of_le_of_lt hzy.1 hy

def deSitterPatch : ConformalRegion where
  region := deSitterRegion
  factor p := (p.1 ^ 2)⁻¹
  factor_smooth := (contDiff_fst.pow 2).contDiffOn.inv fun _ hp => pow_ne_zero 2 (ne_of_lt hp)
  factor_pos _ hp := inv_pos.2 (sq_pos_of_neg hp)

theorem deSitterPatch_scalarCurvature {p : ℝ × ℝ} (hp : p.1 < 0) :
    deSitterPatch.scalarCurvature p = 2 := by
  rw [ConformalRegion.scalarCurvature_eq_box _ (show p ∈ deSitterRegion.carrier from hp),
    ConformalRegion.box]
  have hf1 : ∀ t ∈ Iio (0 : ℝ),
      HasDerivAt (fun s : ℝ => Real.log ((s ^ 2)⁻¹)) (-2 * t⁻¹) t := by
    intro t ht
    have hne : t ≠ 0 := ne_of_lt ht
    have h := ((Real.hasDerivAt_log hne).const_mul (-2 : ℝ))
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    change Real.log ((s ^ 2)⁻¹) = -2 * Real.log s
    rw [Real.log_inv, Real.log_pow]
    push_cast
    ring
  have hf2 : ∀ t ∈ Iio (0 : ℝ), HasDerivAt (fun s : ℝ => -2 * s⁻¹) (2 * (t ^ 2)⁻¹) t := by
    intro t ht
    refine ((hasDerivAt_inv (ne_of_lt ht)).const_mul (-2 : ℝ)).congr_deriv ?_
    ring
  have hbox := box2_of_time isOpen_Iio hf1 hf2 hp
  have hne : p.1 ≠ 0 := ne_of_lt hp
  change ((p.1 ^ 2)⁻¹)⁻¹ * box2 (fun q => Real.log ((q.1 ^ 2)⁻¹)) p = 2
  rw [hbox]
  field_simp

def gaussianPatch : ConformalRegion where
  region := fullPlane
  factor p := Real.exp (p.1 ^ 2)
  factor_smooth := (Real.contDiff_exp.comp (contDiff_fst.pow 2)).contDiffOn
  factor_pos _ _ := Real.exp_pos _

theorem gaussianPatch_scalarCurvature (p : ℝ × ℝ) :
    gaussianPatch.scalarCurvature p = 2 * Real.exp (-p.1 ^ 2) := by
  rw [ConformalRegion.scalarCurvature_eq_box _ (show p ∈ fullPlane.carrier from mem_univ p),
    ConformalRegion.box]
  have hf1 : ∀ t ∈ (univ : Set ℝ),
      HasDerivAt (fun s : ℝ => Real.log (Real.exp (s ^ 2))) (2 * t) t := by
    intro t _
    simp_rw [Real.log_exp]
    simpa using hasDerivAt_pow 2 t
  have hf2 : ∀ t ∈ (univ : Set ℝ), HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
    intro t _
    simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
  have hbox := box2_of_time isOpen_univ hf1 hf2 (mem_univ p.1)
  change (Real.exp (p.1 ^ 2))⁻¹ * box2 (fun q => Real.log (Real.exp (q.1 ^ 2))) p = _
  rw [hbox, ← Real.exp_neg, mul_comm]

theorem deSitterPatch_curved {p : ℝ × ℝ} (hp : p ∈ deSitterPatch.region.carrier) :
    deSitterPatch.scalarCurvature p ≠ 0 := by
  rw [deSitterPatch_scalarCurvature hp]
  exact two_ne_zero

theorem gaussianPatch_curved (p : ℝ × ℝ) : gaussianPatch.scalarCurvature p ≠ 0 := by
  rw [gaussianPatch_scalarCurvature]
  exact mul_ne_zero two_ne_zero (Real.exp_pos _).ne'

theorem gaussianPatch_scalarCurvature_not_constant :
    gaussianPatch.scalarCurvature (0, 0) ≠ gaussianPatch.scalarCurvature (1, 0) := by
  rw [gaussianPatch_scalarCurvature, gaussianPatch_scalarCurvature]
  intro h
  have h' := Real.exp_injective (mul_left_cancel₀ two_ne_zero h)
  norm_num at h'

end Examples

end PhysProof.LCQFT.FreeScalar.Minkowski2

assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.scalarCurvature2_conformal
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.ConformalRegion.metric_eq_matrix
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.ConformalRegion.scalarCurvature_eq_box
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.expandingUniverse_scalarCurvature
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.deSitterPatch_scalarCurvature
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.gaussianPatch_scalarCurvature
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.gaussianPatch_scalarCurvature_not_constant
