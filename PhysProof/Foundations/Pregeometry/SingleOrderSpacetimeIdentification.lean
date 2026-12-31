import PhysProof.Linter
import PhysProof.Foundations.Pregeometry.PoissonSprinklingGeometryRecovery

/-! Single-Order Spacetime Identification — One unlabelled Poisson order at known ρ → ∞ tells apart finitely many non-isometric finite-volume conformally flat 4D spacetimes; finite Ω·η families only, Hauptvermutung open. -/

noncomputable section

namespace PhysProof.Pregeometry.SingleOrderSpacetimeIdentification

open Set Filter Topology MeasureTheory ProbabilityTheory Function
open PhysProof.Pregeometry.PoissonSprinklingGeometryRecovery
open scoped ContDiff ENNReal NNReal ProbabilityTheory

def ConformallyFlatIsometric (Ω₁ Ω₂ : MinkowskiSpace → ℝ) : Prop :=
  ∃ f : MinkowskiSpace → MinkowskiSpace,
    Function.Bijective f ∧ ContDiff ℝ ∞ f ∧ IsHomeomorph f ∧
    (∀ x, 0 < fderiv ℝ f x (Pi.single 0 1) 0) ∧
    ∀ x u v,
      Ω₂ (f x) * AlexandrovZeeman.minkowskiInner (fderiv ℝ f x u) (fderiv ℝ f x v) =
        Ω₁ x * AlexandrovZeeman.minkowskiInner u v

theorem singleOrder_identifies_finite_conformallyFlat_family
    {m : ℕ} (hm : 0 < m)
    (Ω : Fin m → MinkowskiSpace → ℝ)
    (hΩ_cont : ∀ i, Continuous (Ω i))
    (hΩ_pos : ∀ i x, 0 < Ω i x)
    (hΩ_fin : ∀ i,
      CurvedVolumeMetricRecovery.lorentzianVolume
        (fun x => Ω i x • CurvedNullToTensor.minkowskiMat) Set.univ < ⊤)
    (hΩ_noniso : ∀ i j, i ≠ j → ¬ ConformallyFlatIsometric (Ω i) (Ω j)) :
    (∀ ρ : ℝ, 0 ≤ ρ → ∀ i : Fin m,
      IsProbabilityMeasure (unlabelledConformallyFlatPoissonLaw ρ (Ω i))) ∧
    ∃ classify : ℝ → (Σ k : ℕ, UnlabelledOrderTable k) → Fin m,
      (∀ ρ : ℝ, Measurable (classify ρ)) ∧
      ∀ i : Fin m,
        Tendsto
          (fun ρ : ℝ =>
            unlabelledConformallyFlatPoissonLaw ρ (Ω i) {p | classify ρ p ≠ i})
          atTop (𝓝 0) ∧
        Tendsto
          (fun ρ : ℝ =>
            unlabelledConformallyFlatPoissonLaw ρ (Ω i) {p | classify ρ p = i})
          atTop (𝓝 1) := by
  sorry

theorem singleOrder_identification_nonvacuity_and_controls :
    let Ω₀ : MinkowskiSpace → ℝ := fun x => Real.exp (-(∑ a : Fin 4, (x a) ^ 2))
    let Ω_aniso : MinkowskiSpace → ℝ :=
      fun x => Real.exp (-((x 0) ^ 2 + 4 * (x 1) ^ 2 + (1 / 4 : ℝ) * (x 2) ^ 2 + (x 3) ^ 2))
    let Ω_eq : Fin 2 → MinkowskiSpace → ℝ := ![Ω₀, Ω_aniso]
    let Λ := (AlexandrovZeeman.boost01_isOrthochronousLorentz 1).toLinearEquiv
    let fInv : MinkowskiSpace → MinkowskiSpace :=
      fun y => Λ.symm ((2 : ℝ)⁻¹ • (y - ![1, 2, 3, 4]))
    let Ω_iso : Fin 2 → MinkowskiSpace → ℝ := ![Ω₀, fun y => (1 / 4 : ℝ) * Ω₀ (fInv y)]
    let Ω_hom : Fin 2 → MinkowskiSpace → ℝ := ![Ω₀, fun x => 2 * Ω₀ x]
    (∀ i, Continuous (Ω_eq i)) ∧
    (∀ i x, 0 < Ω_eq i x) ∧
    (∀ i, CurvedVolumeMetricRecovery.lorentzianVolume
      (fun x => Ω_eq i x • CurvedNullToTensor.minkowskiMat) Set.univ < ⊤) ∧
    (∀ i j, i ≠ j → ¬ ConformallyFlatIsometric (Ω_eq i) (Ω_eq j)) ∧
    (CurvedVolumeMetricRecovery.lorentzianVolume
        (fun x => Ω_eq 0 x • CurvedNullToTensor.minkowskiMat) Set.univ =
      CurvedVolumeMetricRecovery.lorentzianVolume
        (fun x => Ω_eq 1 x • CurvedNullToTensor.minkowskiMat) Set.univ) ∧
    (∀ ρ : ℝ, 0 < ρ → ∀ f : ℕ → Fin 2,
      unlabelledConformallyFlatPoissonLaw ρ (Ω_eq 0) {p | f p.1 ≠ 0} +
        unlabelledConformallyFlatPoissonLaw ρ (Ω_eq 1) {p | f p.1 ≠ 1} = 1 ∧
      ∃ i : Fin 2,
        ENNReal.ofReal (1 / 2) ≤
          unlabelledConformallyFlatPoissonLaw ρ (Ω_eq i) {p | f p.1 ≠ i}) ∧
    (∀ ρ : ℝ, 0 < ρ → ∀ c : (Σ k : ℕ, UnlabelledOrderTable k) → Fin 2,
      0 < unlabelledConformallyFlatPoissonLaw ρ (Ω_eq 0) {p | c p ≠ 0} +
        unlabelledConformallyFlatPoissonLaw ρ (Ω_eq 1) {p | c p ≠ 1}) ∧
    (Ω_iso 0 ≠ Ω_iso 1) ∧
    (∀ i, Continuous (Ω_iso i)) ∧
    (∀ i x, 0 < Ω_iso i x) ∧
    (∀ i, CurvedVolumeMetricRecovery.lorentzianVolume
      (fun x => Ω_iso i x • CurvedNullToTensor.minkowskiMat) Set.univ < ⊤) ∧
    ConformallyFlatIsometric (Ω_iso 0) (Ω_iso 1) ∧
    (∀ ρ : ℝ, 0 < ρ → ∀ c : (Σ k : ℕ, UnlabelledOrderTable k) → Fin 2,
      unlabelledConformallyFlatPoissonLaw ρ (Ω_iso 0) {p | c p ≠ 0} +
        unlabelledConformallyFlatPoissonLaw ρ (Ω_iso 1) {p | c p ≠ 1} = 1 ∧
      ∃ i : Fin 2,
        ENNReal.ofReal (1 / 2) ≤
          unlabelledConformallyFlatPoissonLaw ρ (Ω_iso i) {p | c p ≠ i}) ∧
    (¬ ∃ classify : ℝ → (Σ k : ℕ, UnlabelledOrderTable k) → Fin 2,
      ∀ i : Fin 2,
        Tendsto
          (fun ρ : ℝ =>
            unlabelledConformallyFlatPoissonLaw ρ (Ω_iso i) {p | classify ρ p ≠ i})
          atTop (𝓝 0)) ∧
    (∀ ρ : ℝ, 0 < ρ → ∀ c : (Σ k : ℕ, UnlabelledOrderTable k) → Fin 2,
      ∃ i : Fin 2,
        ENNReal.ofReal (1 / 2) ≤
          unlabelledConformallyFlatPoissonLaw ρ Ω₀ {p | c p ≠ i}) ∧
    (∀ i, Continuous (Ω_hom i)) ∧
    (∀ i x, 0 < Ω_hom i x) ∧
    (∀ i, CurvedVolumeMetricRecovery.lorentzianVolume
      (fun x => Ω_hom i x • CurvedNullToTensor.minkowskiMat) Set.univ < ⊤) ∧
    (∀ i j, i ≠ j → ¬ ConformallyFlatIsometric (Ω_hom i) (Ω_hom j)) ∧
    (∀ c : (Σ k : ℕ, UnlabelledOrderTable k) → Fin 2,
      (∀ ρ : ℝ, 0 < ρ →
        unlabelledConformallyFlatPoissonLaw (4 * ρ) (Ω_hom 0) {p | c p ≠ 0} +
          unlabelledConformallyFlatPoissonLaw ρ (Ω_hom 1) {p | c p ≠ 1} = 1) ∧
      ¬ ∀ i : Fin 2,
        Tendsto
          (fun ρ : ℝ =>
            unlabelledConformallyFlatPoissonLaw ρ (Ω_hom i) {p | c p ≠ i})
          atTop (𝓝 0)) := by
  sorry

end PhysProof.Pregeometry.SingleOrderSpacetimeIdentification
