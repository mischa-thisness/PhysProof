import PhysProof.Linter
import PhysProof.Physics.Gravity.LinearizedGravitationalWaves
import PhysProof.Physics.Gravity.EinsteinFromClausius
import PhysProof.Physics.QFT.Axioms.PoincareGroup
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Linearized Area Identity — Under transverse decay, null Ricci plane integral equals minus area acceleration; gauge invariance and area linearization for first-order perturbations of flat Minkowski space only. -/

noncomputable section

open Set Filter Topology Matrix MeasureTheory Asymptotics
open PhysProof.CoordinateCurvature
open PhysProof.CurvedNullToTensor
open PhysProof.LinearizedGravitationalWaves
open PhysProof.EinsteinFromClausius
open scoped ContDiff

namespace PhysProof.LinearizedAreaIdentity

section Definitions

def stdNullVec : Fin 4 → ℝ := ![1, 1, 0, 0]

def stdEdgeParam (s : ℝ) (y : Fin 2 → ℝ) : Fin 4 → ℝ := ![s, s, y 0, y 1]

def edgePoint (x₀ : Fin 4 → ℝ) (s : ℝ) (y : Fin 2 → ℝ) : Fin 4 → ℝ :=
  ![x₀ 0 + s, x₀ 1 + s, x₀ 2 + y 0, x₀ 3 + y 1]

def poincareEdgeParam (g : PoincareCover) (s : ℝ) (y : Fin 2 → ℝ) : Fin 4 → ℝ :=
  lorentzAction (sl2c_to_lorentz g.2) (stdEdgeParam s y) + g.1

def poincareNullDir (g : PoincareCover) : Fin 4 → ℝ :=
  lorentzAction (sl2c_to_lorentz g.2) stdNullVec

def pullbackPerturbation (g : PoincareCover)
    (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let Λ := (sl2c_to_lorentz g.2).val
  Λᵀ * h (Λ *ᵥ x + g.1) * Λ

def linRicciMatrix (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun b d => linRicci h b d x

def linEinsteinMatrix (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun b d => linEinstein h b d x

def nullDeriv (f : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  pd 0 f x + pd 1 f x

def transverseDivField (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (i : Fin 4) (x : Fin 4 → ℝ) : ℝ :=
  nullDeriv (fun z => h z i 0 + h z i 1) x -
    (1 / 2) * pd i (fun z => quad (h z) stdNullVec stdNullVec) x

def inducedPlaneMetric (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (ε : ℝ)
    (x : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => perturbedMetric h ε x (Fin.natAdd 2 i) (Fin.natAdd 2 j)

def inducedAreaDensity (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (ε : ℝ)
    (x : Fin 4 → ℝ) : ℝ :=
  Real.sqrt (inducedPlaneMetric h ε x).det

def poincareInducedPlaneMetric (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (g : PoincareCover) (ε s : ℝ) (y : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let Λ := (sl2c_to_lorentz g.2).val
  Matrix.of fun i j =>
    quad (perturbedMetric h ε (poincareEdgeParam g s y))
      (Λ *ᵥ Pi.single (Fin.natAdd 2 i) 1) (Λ *ᵥ Pi.single (Fin.natAdd 2 j) 1)

def firstOrderArea (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (x₀ : Fin 4 → ℝ) (s : ℝ) : ℝ :=
  (1 / 2) * ∫ y : Fin 2 → ℝ, (h (edgePoint x₀ s y) 2 2 + h (edgePoint x₀ s y) 3 3)

def areaFirstDeriv (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (x₀ : Fin 4 → ℝ) (s : ℝ) : ℝ :=
  (1 / 2) * ∫ y : Fin 2 → ℝ,
    nullDeriv (fun z => h z 2 2 + h z 3 3) (edgePoint x₀ s y)

def areaSecondDeriv (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (x₀ : Fin 4 → ℝ) (s : ℝ) : ℝ :=
  (1 / 2) * ∫ y : Fin 2 → ℝ,
    nullDeriv (nullDeriv (fun z => h z 2 2 + h z 3 3)) (edgePoint x₀ s y)

def areaAccel (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (g : PoincareCover) (s : ℝ) : ℝ :=
  (1 / 2) * ∫ y : Fin 2 → ℝ,
    deriv (deriv (fun τ =>
      pullbackPerturbation g h (stdEdgeParam τ y) 2 2 +
      pullbackPerturbation g h (stdEdgeParam τ y) 3 3)) s

def pureGauge (ξ : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b => pd a (fun z => ξ z b) x + pd b (fun z => ξ z a) x

def gaugeTransform (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (ξ : (Fin 4 → ℝ) → Fin 4 → ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  h x + pureGauge ξ x

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure AdmissiblePerturbation (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) : Prop where
  smooth : Smooth Set.univ h
  symm : ∀ x, (h x)ᵀ = h x
  plane_deriv_decay : ∀ (g : PoincareCover) (s : ℝ),
    ∃ C : ℝ, ∀ (y : Fin 2 → ℝ) (a b c d : Fin 4),
      |pd c (fun z => h z a b) (poincareEdgeParam g s y)| ≤ C / (1 + ‖y‖) ^ 2 ∧
      |pd c (pd d (fun z => h z a b)) (poincareEdgeParam g s y)| ≤ C / (1 + ‖y‖) ^ 3
  ricci_null_hyperplane_integrable : ∀ (g : PoincareCover),
    Integrable (fun z : ℝ × (Fin 2 → ℝ) =>
      quad (linRicciMatrix h (poincareEdgeParam g z.1 z.2))
        (poincareNullDir g) (poincareNullDir g))

end Definitions

section AreaElementLinearization

theorem inducedPlaneMetric_det (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (ε : ℝ) (x : Fin 4 → ℝ) :
    (inducedPlaneMetric h ε x).det =
      1 + ε * (h x 2 2 + h x 3 3) +
        ε ^ 2 * (h x 2 2 * h x 3 3 - h x 2 3 * h x 3 2) := by
  sorry

theorem hasDerivAt_inducedAreaDensity (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (x : Fin 4 → ℝ) :
    HasDerivAt (fun ε => inducedAreaDensity h ε x)
      ((1 / 2) * (h x 2 2 + h x 3 3)) 0 := by
  sorry

theorem inducedAreaDensity_isLittleO (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (x : Fin 4 → ℝ) :
    (fun ε => inducedAreaDensity h ε x - (1 + (1 / 2) * ε * (h x 2 2 + h x 3 3)))
      =o[𝓝 (0 : ℝ)] id := by
  sorry

theorem poincareInducedPlaneMetric_eq_pullback
    (h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (g : PoincareCover)
    (ε s : ℝ) (y : Fin 2 → ℝ) :
    poincareInducedPlaneMetric h g ε s y =
      inducedPlaneMetric (pullbackPerturbation g h) ε (stdEdgeParam s y) := by
  sorry

theorem hasDerivAt_compactRegionArea
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} {x₀ : Fin 4 → ℝ} {s : ℝ}
    (hcont : ∀ i j : Fin 2,
      Continuous (fun y : Fin 2 → ℝ => h (edgePoint x₀ s y) (Fin.natAdd 2 i) (Fin.natAdd 2 j)))
    {K : Set (Fin 2 → ℝ)} (hK : IsCompact K) :
    HasDerivAt (fun ε => ∫ y in K, inducedAreaDensity h ε (edgePoint x₀ s y))
      ((1 / 2) * ∫ y in K, (h (edgePoint x₀ s y) 2 2 + h (edgePoint x₀ s y) 3 3)) 0 := by
  sorry

theorem hasDerivAt_excessPlaneArea
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} {x₀ : Fin 4 → ℝ} {s : ℝ}
    (hbdd : ∃ M : ℝ, ∀ (y : Fin 2 → ℝ) (i j : Fin 2),
      |h (edgePoint x₀ s y) (Fin.natAdd 2 i) (Fin.natAdd 2 j)| ≤ M)
    (hint : ∀ i j : Fin 2,
      Integrable (fun y : Fin 2 → ℝ => h (edgePoint x₀ s y) (Fin.natAdd 2 i) (Fin.natAdd 2 j))) :
    HasDerivAt
      (fun ε => ∫ y : Fin 2 → ℝ, (inducedAreaDensity h ε (edgePoint x₀ s y) - 1))
      (firstOrderArea h x₀ s) 0 := by
  sorry

theorem excessPlaneArea_isLittleO
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ} {x₀ : Fin 4 → ℝ} {s : ℝ}
    (hbdd : ∃ M : ℝ, ∀ (y : Fin 2 → ℝ) (i j : Fin 2),
      |h (edgePoint x₀ s y) (Fin.natAdd 2 i) (Fin.natAdd 2 j)| ≤ M)
    (hint : ∀ i j : Fin 2,
      Integrable (fun y : Fin 2 → ℝ => h (edgePoint x₀ s y) (Fin.natAdd 2 i) (Fin.natAdd 2 j))) :
    (fun ε => (∫ y : Fin 2 → ℝ, (inducedAreaDensity h ε (edgePoint x₀ s y) - 1)) -
      ε * firstOrderArea h x₀ s) =o[𝓝 (0 : ℝ)] id := by
  sorry

end AreaElementLinearization

section LinearizedRicciAreaIdentity

theorem linRicci_null_eq_transverse_div_sub_area
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : Smooth Set.univ h) (hsymm : ∀ x, (h x)ᵀ = h x) (x : Fin 4 → ℝ) :
    quad (linRicciMatrix h x) stdNullVec stdNullVec =
      pd 2 (transverseDivField h 2) x + pd 3 (transverseDivField h 3) x -
        (1 / 2) * nullDeriv (nullDeriv (fun z => h z 2 2 + h z 3 3)) x := by
  sorry

theorem integral_plane_div_eq_zero_of_littleO
    {V₀ V₁ : (Fin 2 → ℝ) → ℝ}
    (hV₀ : ContDiff ℝ 1 V₀) (hV₁ : ContDiff ℝ 1 V₁)
    (hint : Integrable (fun y : Fin 2 → ℝ => pd 0 V₀ y + pd 1 V₁ y))
    (hdecay : Tendsto (fun y : Fin 2 → ℝ => ‖y‖ * (|V₀ y| + |V₁ y|))
      (cocompact (Fin 2 → ℝ)) (𝓝 0)) :
    ∫ y : Fin 2 → ℝ, (pd 0 V₀ y + pd 1 V₁ y) = 0 := by
  sorry

theorem integral_linRicci_null_eq_neg_areaSecondDeriv
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : Smooth Set.univ h) (hsymm : ∀ x, (h x)ᵀ = h x)
    (x₀ : Fin 4 → ℝ) (s : ℝ)
    (hintRicci : Integrable (fun y : Fin 2 → ℝ =>
      quad (linRicciMatrix h (edgePoint x₀ s y)) stdNullVec stdNullVec))
    (hintArea : Integrable (fun y : Fin 2 → ℝ =>
      nullDeriv (nullDeriv (fun z => h z 2 2 + h z 3 3)) (edgePoint x₀ s y)))
    (hdecay : Tendsto (fun y : Fin 2 → ℝ =>
      ‖y‖ * (|transverseDivField h 2 (edgePoint x₀ s y)| +
        |transverseDivField h 3 (edgePoint x₀ s y)|))
      (cocompact (Fin 2 → ℝ)) (𝓝 0)) :
    ∫ y : Fin 2 → ℝ,
      quad (linRicciMatrix h (edgePoint x₀ s y)) stdNullVec stdNullVec =
    -areaSecondDeriv h x₀ s := by
  sorry

theorem integral_linRicci_null_eq_neg_areaSecondDeriv_of_deriv_sq_decay
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : Smooth Set.univ h) (hsymm : ∀ x, (h x)ᵀ = h x)
    (x₀ : Fin 4 → ℝ) (s : ℝ)
    (hintRicci : Integrable (fun y : Fin 2 → ℝ =>
      quad (linRicciMatrix h (edgePoint x₀ s y)) stdNullVec stdNullVec))
    (hintArea : Integrable (fun y : Fin 2 → ℝ =>
      nullDeriv (nullDeriv (fun z => h z 2 2 + h z 3 3)) (edgePoint x₀ s y)))
    (hderiv : ∃ C : ℝ, ∀ (y : Fin 2 → ℝ) (a b c : Fin 4),
      |pd c (fun z => h z a b) (edgePoint x₀ s y)| ≤ C / (1 + ‖y‖) ^ 2) :
    ∫ y : Fin 2 → ℝ,
      quad (linRicciMatrix h (edgePoint x₀ s y)) stdNullVec stdNullVec =
    -areaSecondDeriv h x₀ s := by
  sorry

theorem integral_linRicci_null_eq_neg_areaSecondDeriv_of_decay
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : Smooth Set.univ h) (hsymm : ∀ x, (h x)ᵀ = h x)
    (x₀ : Fin 4 → ℝ) (s : ℝ)
    (hderiv1 : ∃ C₁ : ℝ, ∀ (y : Fin 2 → ℝ) (a b c : Fin 4),
      |pd c (fun z => h z a b) (edgePoint x₀ s y)| ≤ C₁ / (1 + ‖y‖) ^ 2)
    (hderiv2 : ∃ C₂ : ℝ, ∀ (y : Fin 2 → ℝ) (a b c d : Fin 4),
      |pd c (pd d (fun z => h z a b)) (edgePoint x₀ s y)| ≤ C₂ / (1 + ‖y‖) ^ 3) :
    Integrable (fun y : Fin 2 → ℝ =>
      quad (linRicciMatrix h (edgePoint x₀ s y)) stdNullVec stdNullVec) ∧
    Integrable (fun y : Fin 2 → ℝ =>
      nullDeriv (nullDeriv (fun z => h z 2 2 + h z 3 3)) (edgePoint x₀ s y)) ∧
    ∫ y : Fin 2 → ℝ,
      quad (linRicciMatrix h (edgePoint x₀ s y)) stdNullVec stdNullVec =
    -areaSecondDeriv h x₀ s := by
  sorry

theorem linRicciMatrix_pullbackPerturbation
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : Smooth Set.univ h)
    (g : PoincareCover) (x : Fin 4 → ℝ) :
    let Λ := (sl2c_to_lorentz g.2).val
    linRicciMatrix (pullbackPerturbation g h) x =
      Λᵀ * linRicciMatrix h (Λ *ᵥ x + g.1) * Λ := by
  sorry

theorem areaAccel_eq_areaSecondDeriv_pullback
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : Smooth Set.univ h) (g : PoincareCover) (s : ℝ) :
    areaAccel h g s = areaSecondDeriv (pullbackPerturbation g h) 0 s := by
  sorry

theorem integral_linRicci_poincare_eq_neg_areaAccel_of_plane_decay
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : Smooth Set.univ h) (hsymm : ∀ x, (h x)ᵀ = h x)
    (g : PoincareCover) (s : ℝ)
    (hdecay : ∃ C : ℝ, ∀ (y : Fin 2 → ℝ) (a b c d : Fin 4),
      |pd c (fun z => h z a b) (poincareEdgeParam g s y)| ≤ C / (1 + ‖y‖) ^ 2 ∧
      |pd c (pd d (fun z => h z a b)) (poincareEdgeParam g s y)| ≤ C / (1 + ‖y‖) ^ 3) :
    ∫ y : Fin 2 → ℝ,
      quad (linRicciMatrix h (poincareEdgeParam g s y))
        (poincareNullDir g) (poincareNullDir g) =
    -areaAccel h g s := by
  sorry

theorem integral_linRicci_poincare_eq_neg_areaAccel
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : AdmissiblePerturbation h) (g : PoincareCover) (s : ℝ) :
    ∫ y : Fin 2 → ℝ,
      quad (linRicciMatrix h (poincareEdgeParam g s y))
        (poincareNullDir g) (poincareNullDir g) =
    -areaAccel h g s := by
  sorry

end LinearizedRicciAreaIdentity

section ConvergentAreaDifferentiation

theorem hasDerivAt_firstOrderArea
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : Smooth Set.univ h) (x₀ : Fin 4 → ℝ) {s₀ δ : ℝ}
    (hint0 : Integrable (fun y : Fin 2 → ℝ =>
      h (edgePoint x₀ s₀ y) 2 2 + h (edgePoint x₀ s₀ y) 3 3))
    {B₁ : (Fin 2 → ℝ) → ℝ} (hB₁ : Integrable B₁)
    (hdom1 : ∀ s ∈ Ioo (s₀ - δ) (s₀ + δ), ∀ y : Fin 2 → ℝ,
      |nullDeriv (fun z => h z 2 2 + h z 3 3) (edgePoint x₀ s y)| ≤ B₁ y) :
    ∀ s ∈ Ioo (s₀ - δ) (s₀ + δ),
      HasDerivAt (firstOrderArea h x₀) (areaFirstDeriv h x₀ s) s := by
  sorry

theorem hasDerivAt_second_firstOrderArea
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : Smooth Set.univ h) (x₀ : Fin 4 → ℝ) {s₀ δ : ℝ} (hδ : 0 < δ)
    (hint0 : Integrable (fun y : Fin 2 → ℝ =>
      h (edgePoint x₀ s₀ y) 2 2 + h (edgePoint x₀ s₀ y) 3 3))
    {B₁ B₂ : (Fin 2 → ℝ) → ℝ} (hB₁ : Integrable B₁) (hB₂ : Integrable B₂)
    (hdom1 : ∀ s ∈ Ioo (s₀ - δ) (s₀ + δ), ∀ y : Fin 2 → ℝ,
      |nullDeriv (fun z => h z 2 2 + h z 3 3) (edgePoint x₀ s y)| ≤ B₁ y)
    (hdom2 : ∀ s ∈ Ioo (s₀ - δ) (s₀ + δ), ∀ y : Fin 2 → ℝ,
      |nullDeriv (nullDeriv (fun z => h z 2 2 + h z 3 3)) (edgePoint x₀ s y)| ≤ B₂ y) :
    HasDerivAt (deriv (firstOrderArea h x₀)) (areaSecondDeriv h x₀ s₀) s₀ ∧
      deriv (deriv (firstOrderArea h x₀)) s₀ = areaSecondDeriv h x₀ s₀ := by
  sorry

theorem integral_linRicci_null_eq_neg_second_deriv_firstOrderArea
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    (hh : Smooth Set.univ h) (hsymm : ∀ x, (h x)ᵀ = h x)
    (x₀ : Fin 4 → ℝ) {s₀ δ : ℝ} (hδ : 0 < δ)
    (hint0 : Integrable (fun y : Fin 2 → ℝ =>
      h (edgePoint x₀ s₀ y) 2 2 + h (edgePoint x₀ s₀ y) 3 3))
    {B₁ B₂ : (Fin 2 → ℝ) → ℝ} (hB₁ : Integrable B₁) (hB₂ : Integrable B₂)
    (hdom1 : ∀ s ∈ Ioo (s₀ - δ) (s₀ + δ), ∀ y : Fin 2 → ℝ,
      |nullDeriv (fun z => h z 2 2 + h z 3 3) (edgePoint x₀ s y)| ≤ B₁ y)
    (hdom2 : ∀ s ∈ Ioo (s₀ - δ) (s₀ + δ), ∀ y : Fin 2 → ℝ,
      |nullDeriv (nullDeriv (fun z => h z 2 2 + h z 3 3)) (edgePoint x₀ s y)| ≤ B₂ y)
    (hintRicci : Integrable (fun y : Fin 2 → ℝ =>
      quad (linRicciMatrix h (edgePoint x₀ s₀ y)) stdNullVec stdNullVec))
    (hdecay : Tendsto (fun y : Fin 2 → ℝ =>
      ‖y‖ * (|transverseDivField h 2 (edgePoint x₀ s₀ y)| +
        |transverseDivField h 3 (edgePoint x₀ s₀ y)|))
      (cocompact (Fin 2 → ℝ)) (𝓝 0)) :
    ∫ y : Fin 2 → ℝ,
      quad (linRicciMatrix h (edgePoint x₀ s₀ y)) stdNullVec stdNullVec =
    -deriv (deriv (firstOrderArea h x₀)) s₀ := by
  sorry

end ConvergentAreaDifferentiation

section GaugeInvariance

theorem firstOrderArea_pureGauge_eq_zero
    {ξ : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hξ : ∀ a : Fin 4, ContDiff ℝ ∞ (fun x => ξ x a))
    (hsupp : HasCompactSupport ξ) (x₀ : Fin 4 → ℝ) (s : ℝ) :
    firstOrderArea (pureGauge ξ) x₀ s = 0 := by
  sorry

theorem firstOrderArea_gaugeTransform
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    {ξ : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hξ : ∀ a : Fin 4, ContDiff ℝ ∞ (fun x => ξ x a))
    (hsupp : HasCompactSupport ξ) (x₀ : Fin 4 → ℝ) (s : ℝ)
    (hinth : Integrable (fun y : Fin 2 → ℝ =>
      h (edgePoint x₀ s y) 2 2 + h (edgePoint x₀ s y) 3 3)) :
    firstOrderArea (gaugeTransform h ξ) x₀ s = firstOrderArea h x₀ s := by
  sorry

theorem areaSecondDeriv_pureGauge_eq_zero
    {ξ : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hξ : ∀ a : Fin 4, ContDiff ℝ ∞ (fun x => ξ x a))
    (hsupp : HasCompactSupport ξ) (x₀ : Fin 4 → ℝ) (s : ℝ) :
    areaSecondDeriv (pureGauge ξ) x₀ s = 0 := by
  sorry

theorem areaSecondDeriv_gaugeTransform
    {h : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ}
    {ξ : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hh : Smooth Set.univ h)
    (hξ : ∀ a : Fin 4, ContDiff ℝ ∞ (fun x => ξ x a))
    (hsupp : HasCompactSupport ξ) (x₀ : Fin 4 → ℝ) (s : ℝ)
    (hinth : Integrable (fun y : Fin 2 → ℝ =>
      nullDeriv (nullDeriv (fun z => h z 2 2 + h z 3 3)) (edgePoint x₀ s y))) :
    areaSecondDeriv (gaugeTransform h ξ) x₀ s = areaSecondDeriv h x₀ s := by
  sorry

theorem linRicci_pureGauge_eq_zero
    {ξ : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hξ : ∀ a : Fin 4, ContDiff ℝ ∞ (fun x => ξ x a)) (b d : Fin 4) (x : Fin 4 → ℝ) :
    linRicci (pureGauge ξ) b d x = 0 := by
  sorry

end GaugeInvariance

section WitnessesAndControls

def smoothedNewtonianPerturbation (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (2 / Real.sqrt (1 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)) • (1 : Matrix (Fin 4) (Fin 4) ℝ)

def expandingGaussianPerturbation (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ((1 + (x 0 + x 1) + (x 0 + x 1) ^ 2) * Real.exp (-(x 2 ^ 2 + x 3 ^ 2))) •
    Matrix.of fun a b => if a = 2 ∧ b = 2 then 1 else 0

def invLinearDecayPerturbation (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b =>
    if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) then
      x 0 * x 2 / (1 + x 2 ^ 2 + x 3 ^ 2)
    else if (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) then
      x 0 * x 3 / (1 + x 2 ^ 2 + x 3 ^ 2)
    else 0

theorem smoothedNewtonian_admissible_witness :
    AdmissiblePerturbation smoothedNewtonianPerturbation ∧
    ¬ Integrable (fun y : Fin 2 → ℝ =>
      smoothedNewtonianPerturbation (stdEdgeParam 0 y) 2 2 +
      smoothedNewtonianPerturbation (stdEdgeParam 0 y) 3 3) ∧
    areaAccel smoothedNewtonianPerturbation 1 0 < 0 ∧
    ∫ y : Fin 2 → ℝ,
      quad (linRicciMatrix smoothedNewtonianPerturbation (stdEdgeParam 0 y))
        stdNullVec stdNullVec =
    -areaAccel smoothedNewtonianPerturbation 1 0 := by
  sorry

theorem expandingGaussian_convergent_area_witness :
    Smooth Set.univ expandingGaussianPerturbation ∧
    (∀ x, (expandingGaussianPerturbation x)ᵀ = expandingGaussianPerturbation x) ∧
    0 < firstOrderArea expandingGaussianPerturbation 0 0 ∧
    0 < areaFirstDeriv expandingGaussianPerturbation 0 0 ∧
    Tendsto (areaFirstDeriv expandingGaussianPerturbation 0) atTop atTop ∧
    0 < areaSecondDeriv expandingGaussianPerturbation 0 0 ∧
    deriv (deriv (firstOrderArea expandingGaussianPerturbation 0)) 0 =
      areaSecondDeriv expandingGaussianPerturbation 0 0 ∧
    ∫ y : Fin 2 → ℝ,
      quad (linRicciMatrix expandingGaussianPerturbation (stdEdgeParam 0 y))
        stdNullVec stdNullVec =
    -deriv (deriv (firstOrderArea expandingGaussianPerturbation 0)) 0 ∧
    HasDerivAt
      (fun ε => ∫ y : Fin 2 → ℝ,
        (inducedAreaDensity expandingGaussianPerturbation ε (stdEdgeParam 0 y) - 1))
      (firstOrderArea expandingGaussianPerturbation 0 0) 0 := by
  sorry

theorem compactGauge_nonzero_witness :
    ∃ ξ : (Fin 4 → ℝ) → Fin 4 → ℝ,
      (∀ a : Fin 4, ContDiff ℝ ∞ (fun x => ξ x a)) ∧
      HasCompactSupport ξ ∧
      pureGauge ξ 0 2 2 ≠ 0 ∧
      firstOrderArea (pureGauge ξ) 0 0 = 0 ∧
      areaSecondDeriv (pureGauge ξ) 0 0 = 0 := by
  sorry

theorem invLinearDecay_fails_area_identity :
    Smooth Set.univ invLinearDecayPerturbation ∧
    (∀ x, (invLinearDecayPerturbation x)ᵀ = invLinearDecayPerturbation x) ∧
    (∀ y : Fin 2 → ℝ, invLinearDecayPerturbation (stdEdgeParam 0 y) = 0) ∧
    (∀ (y : Fin 2 → ℝ) (a b c : Fin 4),
      |pd c (fun z => invLinearDecayPerturbation z a b) (stdEdgeParam 0 y)| ≤ 2 / (1 + ‖y‖)) ∧
    Integrable (fun y : Fin 2 → ℝ =>
      quad (linRicciMatrix invLinearDecayPerturbation (stdEdgeParam 0 y))
        stdNullVec stdNullVec) ∧
    areaSecondDeriv invLinearDecayPerturbation 0 0 = 0 ∧
    0 < ∫ y : Fin 2 → ℝ,
      quad (linRicciMatrix invLinearDecayPerturbation (stdEdgeParam 0 y))
        stdNullVec stdNullVec ∧
    ∫ y : Fin 2 → ℝ,
      quad (linRicciMatrix invLinearDecayPerturbation (stdEdgeParam 0 y))
        stdNullVec stdNullVec ≠
    -areaSecondDeriv invLinearDecayPerturbation 0 0 := by
  sorry

end WitnessesAndControls

end PhysProof.LinearizedAreaIdentity
