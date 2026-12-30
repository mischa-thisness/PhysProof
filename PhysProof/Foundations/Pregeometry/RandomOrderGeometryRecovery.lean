import PhysProof.Linter
import PhysProof.Foundations.Pregeometry.HauptvermutungMinkowskiDenseLimit
import PhysProof.Foundations.Pregeometry.HauptvermutungMinkowskiPlane
import PhysProof.Foundations.Pregeometry.CurvedVolumeMetricRecovery
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Util.AssertNoSorry

/-! Random Order Geometry Recovery — Equal k-point order-table laws fix full-support 4D Minkowski laws up to Lorentz-dilation and finite-volume Ω·η metrics up to isometry; flat/Ω·η laws only, fails in 1+1D, Hauptvermutung open. -/

noncomputable section

namespace PhysProof.Pregeometry.RandomOrderGeometryRecovery

open Set Filter Topology MeasureTheory
open scoped ContDiff ENNReal

section Definitions

open Classical in
def causalOrderTable {k : ℕ} (x : Fin k → MinkowskiSpace) : Fin k → Fin k → Bool :=
  fun i j => decide (MinkowskiPrecedes (x i) (x j))

def causalOrderTableLaw (μ : Measure MinkowskiSpace) (k : ℕ) :
    Measure (Fin k → Fin k → Bool) :=
  (Measure.pi fun _ : Fin k => μ).map causalOrderTable

def lorentzianVolumeMeasure (Ω : MinkowskiSpace → ℝ) : Measure MinkowskiSpace :=
  volume.withDensity fun x =>
    ENNReal.ofReal
      (CurvedVolumeMetricRecovery.volDensity (fun z => Ω z • CurvedNullToTensor.minkowskiMat) x)

def normalizedLorentzianMeasure (Ω : MinkowskiSpace → ℝ) : Measure MinkowskiSpace :=
  (CurvedVolumeMetricRecovery.lorentzianVolume
    (fun z => Ω z • CurvedNullToTensor.minkowskiMat) Set.univ)⁻¹ •
    lorentzianVolumeMeasure Ω

open Classical in
def curvedChronologicalOrderTable (Ω : MinkowskiSpace → ℝ) {k : ℕ}
    (x : Fin k → MinkowskiSpace) : Fin k → Fin k → Bool :=
  fun i j => decide (AlexandrovZeeman.CurvedChronological
    (fun z u v => Ω z * AlexandrovZeeman.minkowskiInner u v) (x i) (x j))

def conformallyFlatOrderTableLaw (Ω : MinkowskiSpace → ℝ) (k : ℕ) :
    Measure (Fin k → Fin k → Bool) :=
  (Measure.pi fun _ : Fin k => normalizedLorentzianMeasure Ω).map
    (curvedChronologicalOrderTable Ω)

open Classical in
def planeOrderTable {k : ℕ} (x : Fin k → ℝ × ℝ) : Fin k → Fin k → Bool :=
  fun i j => decide (LCQFT.PlanePrecedes (x i) (x j))

def planeOrderTableLaw (μ : Measure (ℝ × ℝ)) (k : ℕ) :
    Measure (Fin k → Fin k → Bool) :=
  (Measure.pi fun _ : Fin k => μ).map planeOrderTable

end Definitions

section FlatMinkowskiRecovery

theorem causalOrderTableLaw_eq_of_lorentz_dilation
    {μ ν : Measure MinkowskiSpace} [IsProbabilityMeasure μ]
    {c : ℝ} (hc : 0 < c) {L : MinkowskiSpace →ₗ[ℝ] MinkowskiSpace}
    (hL : LCQFT.IsOrthochronousLorentz L) {a : MinkowskiSpace}
    (hmap : ν = μ.map (fun x => c • L x + a)) (k : ℕ) :
    causalOrderTableLaw μ k = causalOrderTableLaw ν k := by
  sorry

theorem lorentz_dilation_of_causalOrderTableLaw_eq
    {μ ν : Measure MinkowskiSpace}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [Measure.IsOpenPosMeasure μ] [Measure.IsOpenPosMeasure ν]
    (hlaw : ∀ k : ℕ, causalOrderTableLaw μ k = causalOrderTableLaw ν k) :
    ∃ c : ℝ, 0 < c ∧ ∃ L : MinkowskiSpace →ₗ[ℝ] MinkowskiSpace,
      LCQFT.IsOrthochronousLorentz L ∧ ∃ a : MinkowskiSpace,
        ν = μ.map (fun x => c • L x + a) := by
  sorry

theorem random_order_table_law_eq_iff_lorentz_dilation_minkowski
    {μ ν : Measure MinkowskiSpace}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [Measure.IsOpenPosMeasure μ] [Measure.IsOpenPosMeasure ν] :
    (∀ k : ℕ, causalOrderTableLaw μ k = causalOrderTableLaw ν k) ↔
      ∃ c : ℝ, 0 < c ∧ ∃ L : MinkowskiSpace →ₗ[ℝ] MinkowskiSpace,
        LCQFT.IsOrthochronousLorentz L ∧ ∃ a : MinkowskiSpace,
          ν = μ.map (fun x => c • L x + a) := by
  sorry

theorem flat_4d_random_order_recovery_witness :
    let μ : Measure MinkowskiSpace :=
      Measure.pi fun _ : Fin 4 => ProbabilityTheory.gaussianReal 0 1
    let f : MinkowskiSpace → MinkowskiSpace :=
      fun x => (2 : ℝ) • AlexandrovZeeman.boost01 1 x + ![1, 2, 3, 4]
    let ν : Measure MinkowskiSpace := μ.map f
    IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      Measure.IsOpenPosMeasure μ ∧ Measure.IsOpenPosMeasure ν ∧
      μ ≠ ν ∧
      (∀ k : ℕ, causalOrderTableLaw μ k = causalOrderTableLaw ν k) ∧
      (∃ c : ℝ, 0 < c ∧ ∃ L : MinkowskiSpace →ₗ[ℝ] MinkowskiSpace,
        LCQFT.IsOrthochronousLorentz L ∧ ∃ a : MinkowskiSpace,
          ν = μ.map (fun x => c • L x + a)) := by
  sorry

end FlatMinkowskiRecovery

section ConformallyFlatRecovery

theorem conformallyFlat_orderTableLaw_eq_iff_homothety
    {Ω₁ Ω₂ : MinkowskiSpace → ℝ}
    (hΩ₁_cont : Continuous Ω₁) (hΩ₂_cont : Continuous Ω₂)
    (hΩ₁ : ∀ x, 0 < Ω₁ x) (hΩ₂ : ∀ y, 0 < Ω₂ y)
    (hfin₁ : CurvedVolumeMetricRecovery.lorentzianVolume
      (fun x => Ω₁ x • CurvedNullToTensor.minkowskiMat) Set.univ < ⊤)
    (hfin₂ : CurvedVolumeMetricRecovery.lorentzianVolume
      (fun y => Ω₂ y • CurvedNullToTensor.minkowskiMat) Set.univ < ⊤) :
    (∀ k : ℕ, conformallyFlatOrderTableLaw Ω₁ k = conformallyFlatOrderTableLaw Ω₂ k) ↔
      ∃ f : MinkowskiSpace → MinkowskiSpace,
        Function.Bijective f ∧ ContDiff ℝ ∞ f ∧ IsHomeomorph f ∧
        (∀ x, 0 < fderiv ℝ f x (Pi.single 0 1) 0) ∧
        ∃ s : ℝ, 0 < s ∧ ∀ x u v,
          Ω₂ (f x) * AlexandrovZeeman.minkowskiInner (fderiv ℝ f x u) (fderiv ℝ f x v) =
            s * (Ω₁ x * AlexandrovZeeman.minkowskiInner u v) := by
  sorry

theorem conformallyFlat_volume_orderTableLaw_eq_iff_isometry
    {Ω₁ Ω₂ : MinkowskiSpace → ℝ}
    (hΩ₁_cont : Continuous Ω₁) (hΩ₂_cont : Continuous Ω₂)
    (hΩ₁ : ∀ x, 0 < Ω₁ x) (hΩ₂ : ∀ y, 0 < Ω₂ y)
    (hfin₁ : CurvedVolumeMetricRecovery.lorentzianVolume
      (fun x => Ω₁ x • CurvedNullToTensor.minkowskiMat) Set.univ < ⊤) :
    (CurvedVolumeMetricRecovery.lorentzianVolume
        (fun x => Ω₁ x • CurvedNullToTensor.minkowskiMat) Set.univ =
      CurvedVolumeMetricRecovery.lorentzianVolume
        (fun y => Ω₂ y • CurvedNullToTensor.minkowskiMat) Set.univ ∧
      ∀ k : ℕ, conformallyFlatOrderTableLaw Ω₁ k = conformallyFlatOrderTableLaw Ω₂ k) ↔
      ∃ f : MinkowskiSpace → MinkowskiSpace,
        Function.Bijective f ∧ ContDiff ℝ ∞ f ∧ IsHomeomorph f ∧
        (∀ x, 0 < fderiv ℝ f x (Pi.single 0 1) 0) ∧
        ∀ x u v,
          Ω₂ (f x) * AlexandrovZeeman.minkowskiInner (fderiv ℝ f x u) (fderiv ℝ f x v) =
            Ω₁ x * AlexandrovZeeman.minkowskiInner u v := by
  sorry

theorem conformallyFlat_4d_random_order_isometry_witness :
    let Ω₁ : MinkowskiSpace → ℝ := fun x => Real.exp (-(∑ i : Fin 4, (x i) ^ 2))
    let Λ := (AlexandrovZeeman.boost01_isOrthochronousLorentz 1).toLinearEquiv
    let f : MinkowskiSpace → MinkowskiSpace := fun x => (2 : ℝ) • Λ x + ![1, 2, 3, 4]
    let fInv : MinkowskiSpace → MinkowskiSpace := fun y => Λ.symm ((2 : ℝ)⁻¹ • (y - ![1, 2, 3, 4]))
    let Ω₂ : MinkowskiSpace → ℝ := fun y => (1 / 4 : ℝ) * Ω₁ (fInv y)
    (∀ x, 0 < Ω₁ x) ∧ (∀ y, 0 < Ω₂ y) ∧
    Continuous Ω₁ ∧ Continuous Ω₂ ∧
    Ω₁ 0 ≠ Ω₁ (Pi.single 0 1) ∧ Ω₁ ≠ Ω₂ ∧
    CurvedVolumeMetricRecovery.lorentzianVolume
      (fun x => Ω₁ x • CurvedNullToTensor.minkowskiMat) Set.univ < ⊤ ∧
    CurvedVolumeMetricRecovery.lorentzianVolume
      (fun x => Ω₁ x • CurvedNullToTensor.minkowskiMat) Set.univ =
      CurvedVolumeMetricRecovery.lorentzianVolume
        (fun y => Ω₂ y • CurvedNullToTensor.minkowskiMat) Set.univ ∧
    (∀ k : ℕ, conformallyFlatOrderTableLaw Ω₁ k = conformallyFlatOrderTableLaw Ω₂ k) ∧
    Function.Bijective f ∧ ContDiff ℝ ∞ f ∧ IsHomeomorph f ∧
    (∀ x, 0 < fderiv ℝ f x (Pi.single 0 1) 0) ∧
    (∀ x u v,
      Ω₂ (f x) * AlexandrovZeeman.minkowskiInner (fderiv ℝ f x u) (fderiv ℝ f x v) =
        Ω₁ x * AlexandrovZeeman.minkowskiInner u v) := by
  sorry

theorem conformallyFlat_4d_homothety_not_isometry_control :
    let Ω₁ : MinkowskiSpace → ℝ := fun x => Real.exp (-(∑ i : Fin 4, (x i) ^ 2))
    let Ω₂ : MinkowskiSpace → ℝ := fun x => 2 * Ω₁ x
    (∀ x, 0 < Ω₁ x) ∧ (∀ y, 0 < Ω₂ y) ∧
    Continuous Ω₁ ∧ Continuous Ω₂ ∧
    CurvedVolumeMetricRecovery.lorentzianVolume
      (fun x => Ω₁ x • CurvedNullToTensor.minkowskiMat) Set.univ < ⊤ ∧
    CurvedVolumeMetricRecovery.lorentzianVolume
      (fun y => Ω₂ y • CurvedNullToTensor.minkowskiMat) Set.univ < ⊤ ∧
    (∀ k : ℕ, conformallyFlatOrderTableLaw Ω₁ k = conformallyFlatOrderTableLaw Ω₂ k) ∧
    CurvedVolumeMetricRecovery.lorentzianVolume
      (fun x => Ω₁ x • CurvedNullToTensor.minkowskiMat) Set.univ ≠
      CurvedVolumeMetricRecovery.lorentzianVolume
        (fun y => Ω₂ y • CurvedNullToTensor.minkowskiMat) Set.univ ∧
    ¬ ∃ f : MinkowskiSpace → MinkowskiSpace,
        Function.Bijective f ∧ ContDiff ℝ ∞ f ∧ IsHomeomorph f ∧
        (∀ x, 0 < fderiv ℝ f x (Pi.single 0 1) 0) ∧
        ∀ x u v,
          Ω₂ (f x) * AlexandrovZeeman.minkowskiInner (fderiv ℝ f x u) (fderiv ℝ f x v) =
            Ω₁ x * AlexandrovZeeman.minkowskiInner u v := by
  sorry

end ConformallyFlatRecovery

section Controls

theorem plane_random_order_not_affine_of_dense
    {x y : ℕ → ℝ × ℝ} (hx : DenseRange x) (hy : DenseRange y)
    (hxy : ∀ i j, LCQFT.PlanePrecedes (x i) (x j) ↔ LCQFT.PlanePrecedes (y i) (y j))
    (hna : ¬ ∃ (F : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) (a : ℝ × ℝ), ∀ i, y i = F (x i) + a) :
    ∃ μ ν : Measure (ℝ × ℝ),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      Measure.IsOpenPosMeasure μ ∧ Measure.IsOpenPosMeasure ν ∧
      (∀ k : ℕ, planeOrderTableLaw μ k = planeOrderTableLaw ν k) ∧
      ¬ ∃ (F : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) (a : ℝ × ℝ),
        ν = μ.map (fun z => F z + a) := by
  sorry

theorem plane_random_order_not_affine :
    ∃ μ ν : Measure (ℝ × ℝ),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      Measure.IsOpenPosMeasure μ ∧ Measure.IsOpenPosMeasure ν ∧
      (∀ k : ℕ, planeOrderTableLaw μ k = planeOrderTableLaw ν k) ∧
      ¬ ∃ (F : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) (a : ℝ × ℝ),
        ν = μ.map (fun z => F z + a) := by
  sorry

theorem plane_random_order_not_affine_absolutely_continuous :
    ∃ μ ν : Measure (ℝ × ℝ),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      Measure.IsOpenPosMeasure μ ∧ Measure.IsOpenPosMeasure ν ∧
      μ ≪ volume ∧ ν ≪ volume ∧
      (∀ k : ℕ, planeOrderTableLaw μ k = planeOrderTableLaw ν k) ∧
      ¬ ∃ (F : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) (a : ℝ × ℝ),
        ν = μ.map (fun z => F z + a) := by
  sorry

theorem full_support_necessary_for_random_order_recovery :
    ∃ μ ν : Measure MinkowskiSpace,
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      (∀ k : ℕ, causalOrderTableLaw μ k = causalOrderTableLaw ν k) ∧
      ¬ ∃ (F : MinkowskiSpace →ₗ[ℝ] MinkowskiSpace) (a : MinkowskiSpace),
        ν = μ.map (fun x => F x + a) := by
  sorry

end Controls

end PhysProof.Pregeometry.RandomOrderGeometryRecovery
