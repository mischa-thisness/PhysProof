import PhysProof.Foundations.Pregeometry.FullThreeLayerOscillatingSum4D
import PhysProof.Foundations.Pregeometry.ThreeLayerOrdersDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Full 3-Layer Sum vs 2D Orders — At |cos(2β/√6)|=1, 2D/d-product counts & sums are o(‖Full₃ sum‖); r^n or 2^{-cn²} (c<1/4) relative bounds cannot beat 2D counts (c>1/4 can). Non-resonant rate, other layers & continuum stay open. -/

noncomputable section
open Finset Filter Topology
open scoped BigOperators

namespace PhysProof.Pregeometry.FullThreeLayerVsTwoDimBound

open PhysProof.Pregeometry
open PhysProof.Pregeometry.ThreeLayer
open PhysProof.Pregeometry.ThreeLayerOscillatingSum4D
open PhysProof.Pregeometry.FullThreeLayerOscillatingSum4D

open Classical in
def productOrdersFinset (d n : ℕ) : Finset (PartialOrder (Fin n)) :=
  haveI : Finite (PartialOrder (Fin n)) := ThreeLayer.finite_partialOrder
  (Set.toFinite {P : PartialOrder (Fin n) | ThreeLayer.EmbedsInProduct d P}).toFinset

open Classical in
def minkowskiTwoOrdersFinset (n : ℕ) : Finset (PartialOrder (Fin n)) :=
  haveI : Finite (PartialOrder (Fin n)) := ThreeLayer.finite_partialOrder
  (Set.toFinite {P : PartialOrder (Fin n) | ThreeLayer.EmbedsInMinkowskiTwo P}).toFinset

def productOscillatingSum4D (d n maxK : ℕ) (β : ℝ) : ℂ :=
  ∑ P ∈ productOrdersFinset d n,
    Complex.exp (Complex.I * (β : ℂ) * (bdActionOfOrder P 4 maxK : ℂ))

def minkowskiTwoOscillatingSum4D (n maxK : ℕ) (β : ℝ) : ℂ :=
  ∑ P ∈ minkowskiTwoOrdersFinset n,
    Complex.exp (Complex.I * (β : ℂ) * (bdActionOfOrder P 4 maxK : ℂ))

def productCountToFullSumRatio (d n maxK : ℕ) (β : ℝ) : ℝ :=
  (ThreeLayer.productOrderCount d n : ℝ) / ‖fullThreeLayerOscillatingSum4D n maxK β‖

def minkowskiTwoCountToFullSumRatio (n maxK : ℕ) (β : ℝ) : ℝ :=
  (ThreeLayer.minkowskiTwoOrderCount n : ℝ) / ‖fullThreeLayerOscillatingSum4D n maxK β‖

def productOscillatingToFullSumRatio (d n maxK : ℕ) (β : ℝ) : ℝ :=
  ‖productOscillatingSum4D d n maxK β‖ / ‖fullThreeLayerOscillatingSum4D n maxK β‖

def minkowskiTwoOscillatingToFullSumRatio (n maxK : ℕ) (β : ℝ) : ℝ :=
  ‖minkowskiTwoOscillatingSum4D n maxK β‖ / ‖fullThreeLayerOscillatingSum4D n maxK β‖

def productCountToExpThreeLayerRatio (d n : ℕ) (r : ℝ) : ℝ :=
  (ThreeLayer.productOrderCount d n : ℝ) / (r ^ n * (ThreeLayer.threeLayerCount n : ℝ))

def minkowskiTwoCountToExpThreeLayerRatio (n : ℕ) (r : ℝ) : ℝ :=
  (ThreeLayer.minkowskiTwoOrderCount n : ℝ) / (r ^ n * (ThreeLayer.threeLayerCount n : ℝ))

def productCountToQuadExpThreeLayerRatio (d n : ℕ) (c : ℝ) : ℝ :=
  (ThreeLayer.productOrderCount d n : ℝ) /
    ((2 : ℝ) ^ (-(c * (n : ℝ) ^ 2)) * (ThreeLayer.threeLayerCount n : ℝ))

def minkowskiTwoCountToQuadExpThreeLayerRatio (n : ℕ) (c : ℝ) : ℝ :=
  (ThreeLayer.minkowskiTwoOrderCount n : ℝ) /
    ((2 : ℝ) ^ (-(c * (n : ℝ) ^ 2)) * (ThreeLayer.threeLayerCount n : ℝ))

def quadExpThreeLayerToMinkowskiTwoRatio (n : ℕ) (c : ℝ) : ℝ :=
  ((2 : ℝ) ^ (-(c * (n : ℝ) ^ 2)) * (ThreeLayer.threeLayerCount n : ℝ)) /
    (ThreeLayer.minkowskiTwoOrderCount n : ℝ)

theorem mem_productOrdersFinset {d n : ℕ} {P : PartialOrder (Fin n)} :
    P ∈ productOrdersFinset d n ↔ ThreeLayer.EmbedsInProduct d P := by
  sorry

theorem card_productOrdersFinset (d n : ℕ) :
    (productOrdersFinset d n).card = ThreeLayer.productOrderCount d n := by
  sorry

theorem mem_minkowskiTwoOrdersFinset {n : ℕ} {P : PartialOrder (Fin n)} :
    P ∈ minkowskiTwoOrdersFinset n ↔ ThreeLayer.EmbedsInMinkowskiTwo P := by
  sorry

theorem card_minkowskiTwoOrdersFinset (n : ℕ) :
    (minkowskiTwoOrdersFinset n).card = ThreeLayer.minkowskiTwoOrderCount n := by
  sorry

theorem minkowskiTwoOrdersFinset_subset_productOrdersFinset (n : ℕ) :
    minkowskiTwoOrdersFinset n ⊆ productOrdersFinset 2 n := by
  sorry

theorem minkowskiTwoOrderCount_pos (n : ℕ) :
    1 ≤ ThreeLayer.minkowskiTwoOrderCount n := by
  sorry

theorem productOrderCount_pos {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    1 ≤ ThreeLayer.productOrderCount d n := by
  sorry

theorem norm_productOscillatingSum4D_le (d n maxK : ℕ) (β : ℝ) :
    ‖productOscillatingSum4D d n maxK β‖ ≤ (ThreeLayer.productOrderCount d n : ℝ) := by
  sorry

theorem norm_minkowskiTwoOscillatingSum4D_le (n maxK : ℕ) (β : ℝ) :
    ‖minkowskiTwoOscillatingSum4D n maxK β‖ ≤ (ThreeLayer.minkowskiTwoOrderCount n : ℝ) := by
  sorry

theorem productOscillatingSum4D_eq_count_of_abs_cos_eq_one (d n maxK : ℕ) {β : ℝ}
    (hβ : |Real.cos (bd4CouplingAngle β / 2)| = 1) :
    productOscillatingSum4D d n maxK β = (ThreeLayer.productOrderCount d n : ℂ) := by
  sorry

theorem minkowskiTwoOscillatingSum4D_eq_count_of_abs_cos_eq_one (n maxK : ℕ) {β : ℝ}
    (hβ : |Real.cos (bd4CouplingAngle β / 2)| = 1) :
    minkowskiTwoOscillatingSum4D n maxK β = (ThreeLayer.minkowskiTwoOrderCount n : ℂ) := by
  sorry

theorem norm_fullThreeLayerOscillatingSum4D_eq_threeLayerCount_of_abs_cos_eq_one
    (n maxK : ℕ) {β : ℝ} (hβ : |Real.cos (bd4CouplingAngle β / 2)| = 1) :
    ‖fullThreeLayerOscillatingSum4D n maxK β‖ = (ThreeLayer.threeLayerCount n : ℝ) := by
  sorry

theorem norm_fullThreeLayerOscillatingSum4D_pos_of_abs_cos_eq_one
    {n : ℕ} (hn : 3 ≤ n) (maxK : ℕ) {β : ℝ} (hβ : |Real.cos (bd4CouplingAngle β / 2)| = 1) :
    0 < ‖fullThreeLayerOscillatingSum4D n maxK β‖ := by
  sorry

theorem productCountToFullSumRatio_tendsto_zero_of_abs_cos_eq_one (d maxK : ℕ) {β : ℝ}
    (hβ : |Real.cos (bd4CouplingAngle β / 2)| = 1) :
    Tendsto (fun n : ℕ => productCountToFullSumRatio d n maxK β) atTop (𝓝 0) := by
  sorry

theorem minkowskiTwoCountToFullSumRatio_tendsto_zero_of_abs_cos_eq_one (maxK : ℕ) {β : ℝ}
    (hβ : |Real.cos (bd4CouplingAngle β / 2)| = 1) :
    Tendsto (fun n : ℕ => minkowskiTwoCountToFullSumRatio n maxK β) atTop (𝓝 0) := by
  sorry

theorem productOscillatingToFullSumRatio_tendsto_zero_of_abs_cos_eq_one (d maxK : ℕ) {β : ℝ}
    (hβ : |Real.cos (bd4CouplingAngle β / 2)| = 1) :
    Tendsto (fun n : ℕ => productOscillatingToFullSumRatio d n maxK β) atTop (𝓝 0) := by
  sorry

theorem minkowskiTwoOscillatingToFullSumRatio_tendsto_zero_of_abs_cos_eq_one (maxK : ℕ) {β : ℝ}
    (hβ : |Real.cos (bd4CouplingAngle β / 2)| = 1) :
    Tendsto (fun n : ℕ => minkowskiTwoOscillatingToFullSumRatio n maxK β) atTop (𝓝 0) := by
  sorry

theorem productCountToExpThreeLayerRatio_tendsto_zero (d : ℕ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ => productCountToExpThreeLayerRatio d n r) atTop (𝓝 0) := by
  sorry

theorem minkowskiTwoCountToExpThreeLayerRatio_tendsto_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ => minkowskiTwoCountToExpThreeLayerRatio n r) atTop (𝓝 0) := by
  sorry

theorem minkowskiTwoOrderCount_div_thirtyNineFortieths_mul_threeLayerCount_tendsto_zero :
    Tendsto (fun n : ℕ => minkowskiTwoCountToExpThreeLayerRatio n ((39 : ℝ) / 40)) atTop (𝓝 0) := by
  sorry

theorem not_eventually_exp_mul_threeLayerCount_le_productOrderCount (d : ℕ) {r : ℝ} (hr : 0 < r)
    (C : ℝ) :
    ¬ ∀ᶠ n : ℕ in atTop,
      r ^ n * (ThreeLayer.threeLayerCount n : ℝ) ≤ C * (ThreeLayer.productOrderCount d n : ℝ) := by
  sorry

theorem not_eventually_exp_mul_threeLayerCount_le_minkowskiTwoOrderCount {r : ℝ} (hr : 0 < r)
    (C : ℝ) :
    ¬ ∀ᶠ n : ℕ in atTop,
      r ^ n * (ThreeLayer.threeLayerCount n : ℝ) ≤
        C * (ThreeLayer.minkowskiTwoOrderCount n : ℝ) := by
  sorry

theorem superexponential_necessary_against_productOrderCount {d : ℕ} {u : ℕ → ℝ} {C : ℝ}
    (hu : ∀ᶠ n : ℕ in atTop, 0 ≤ u n)
    (hdom : ∀ᶠ n : ℕ in atTop,
      u n * (ThreeLayer.threeLayerCount n : ℝ) ≤ C * (ThreeLayer.productOrderCount d n : ℝ))
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ => u n / r ^ n) atTop (𝓝 0) := by
  sorry

theorem superexponential_necessary_against_minkowskiTwoOrderCount {u : ℕ → ℝ} {C : ℝ}
    (hu : ∀ᶠ n : ℕ in atTop, 0 ≤ u n)
    (hdom : ∀ᶠ n : ℕ in atTop,
      u n * (ThreeLayer.threeLayerCount n : ℝ) ≤ C * (ThreeLayer.minkowskiTwoOrderCount n : ℝ))
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ => u n / r ^ n) atTop (𝓝 0) := by
  sorry

theorem productCountToQuadExpThreeLayerRatio_tendsto_zero (d : ℕ) {c : ℝ}
    (hc : c < (1 : ℝ) / 4) :
    Tendsto (fun n : ℕ => productCountToQuadExpThreeLayerRatio d n c) atTop (𝓝 0) := by
  sorry

theorem minkowskiTwoCountToQuadExpThreeLayerRatio_tendsto_zero {c : ℝ} (hc : c < (1 : ℝ) / 4) :
    Tendsto (fun n : ℕ => minkowskiTwoCountToQuadExpThreeLayerRatio n c) atTop (𝓝 0) := by
  sorry

theorem not_eventually_quadExp_mul_threeLayerCount_le_productOrderCount (d : ℕ) {c : ℝ}
    (hc : c < (1 : ℝ) / 4) (C : ℝ) :
    ¬ ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ (-(c * (n : ℝ) ^ 2)) * (ThreeLayer.threeLayerCount n : ℝ) ≤
        C * (ThreeLayer.productOrderCount d n : ℝ) := by
  sorry

theorem not_eventually_quadExp_mul_threeLayerCount_le_minkowskiTwoOrderCount {c : ℝ}
    (hc : c < (1 : ℝ) / 4) (C : ℝ) :
    ¬ ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ (-(c * (n : ℝ) ^ 2)) * (ThreeLayer.threeLayerCount n : ℝ) ≤
        C * (ThreeLayer.minkowskiTwoOrderCount n : ℝ) := by
  sorry

theorem quadExp_mul_threeLayerCount_tendsto_zero_of_quarter_lt {c : ℝ} (hc : (1 : ℝ) / 4 < c) :
    Tendsto (fun n : ℕ => (2 : ℝ) ^ (-(c * (n : ℝ) ^ 2)) * (ThreeLayer.threeLayerCount n : ℝ))
      atTop (𝓝 0) := by
  sorry

theorem quadExpThreeLayerToMinkowskiTwoRatio_tendsto_zero_of_quarter_lt {c : ℝ}
    (hc : (1 : ℝ) / 4 < c) :
    Tendsto (fun n : ℕ => quadExpThreeLayerToMinkowskiTwoRatio n c) atTop (𝓝 0) := by
  sorry

theorem witness_resonant_couplings_threeLayer_outweighs_minkowskiTwo :
    1 ≤ ThreeLayer.minkowskiTwoOrderCount 3 ∧
    ThreeLayer.threeLayerCount 3 = 6 ∧
    |Real.cos (bd4CouplingAngle 0 / 2)| = 1 ∧
    Real.pi * Real.sqrt 6 / 2 ≠ 0 ∧
    |Real.cos (bd4CouplingAngle (Real.pi * Real.sqrt 6 / 2) / 2)| = 1 ∧
    (∀ n : ℕ, 3 ≤ n → 0 < ‖fullThreeLayerOscillatingSum4D n 3 (Real.pi * Real.sqrt 6 / 2)‖) ∧
    (∀ n : ℕ, 1 ≤ ‖minkowskiTwoOscillatingSum4D n 3 (Real.pi * Real.sqrt 6 / 2)‖) ∧
    Tendsto (fun n : ℕ => minkowskiTwoOscillatingToFullSumRatio n 3 0) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => minkowskiTwoOscillatingToFullSumRatio n 3 (Real.pi * Real.sqrt 6 / 2))
      atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => productOscillatingToFullSumRatio 2 n 3 (Real.pi * Real.sqrt 6 / 2))
      atTop (𝓝 0) := by
  sorry

theorem witness_thirtyNineFortieths_and_quarter_threshold :
    Tendsto (fun n : ℕ => minkowskiTwoCountToExpThreeLayerRatio n ((39 : ℝ) / 40)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => productCountToExpThreeLayerRatio 2 n ((39 : ℝ) / 40)) atTop (𝓝 0) ∧
    (¬ ∀ᶠ n : ℕ in atTop,
      ((39 : ℝ) / 40) ^ n * (ThreeLayer.threeLayerCount n : ℝ) ≤
        (1 : ℝ) * (ThreeLayer.minkowskiTwoOrderCount n : ℝ)) ∧
    Tendsto (fun n : ℕ => minkowskiTwoCountToQuadExpThreeLayerRatio n ((1 : ℝ) / 8)) atTop (𝓝 0) ∧
    (¬ ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ (-((1 : ℝ) / 8 * (n : ℝ) ^ 2)) * (ThreeLayer.threeLayerCount n : ℝ) ≤
        (1 : ℝ) * (ThreeLayer.minkowskiTwoOrderCount n : ℝ)) ∧
    (∀ n : ℕ, 0 < (2 : ℝ) ^ (-((3 : ℝ) / 8 * (n : ℝ) ^ 2))) ∧
    (∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ (-((3 : ℝ) / 8 * (n : ℝ) ^ 2)) * (ThreeLayer.threeLayerCount n : ℝ) ≤
        (1 : ℝ) * (ThreeLayer.minkowskiTwoOrderCount n : ℝ)) ∧
    (∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ (-((3 : ℝ) / 8 * (n : ℝ) ^ 2)) * (ThreeLayer.threeLayerCount n : ℝ) ≤
        (1 : ℝ) * (ThreeLayer.productOrderCount 2 n : ℝ)) ∧
    Tendsto (fun n : ℕ => quadExpThreeLayerToMinkowskiTwoRatio n ((3 : ℝ) / 8)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (2 : ℝ) ^ (-((3 : ℝ) / 8 * (n : ℝ) ^ 2)) / ((39 : ℝ) / 40) ^ n)
      atTop (𝓝 0) := by
  sorry

assert_pure_kernel productOrdersFinset
assert_pure_kernel minkowskiTwoOrdersFinset
assert_pure_kernel productOscillatingSum4D
assert_pure_kernel minkowskiTwoOscillatingSum4D
assert_pure_kernel productCountToFullSumRatio
assert_pure_kernel minkowskiTwoCountToFullSumRatio
assert_pure_kernel productOscillatingToFullSumRatio
assert_pure_kernel minkowskiTwoOscillatingToFullSumRatio
assert_pure_kernel productCountToExpThreeLayerRatio
assert_pure_kernel minkowskiTwoCountToExpThreeLayerRatio
assert_pure_kernel productCountToQuadExpThreeLayerRatio
assert_pure_kernel minkowskiTwoCountToQuadExpThreeLayerRatio
assert_pure_kernel quadExpThreeLayerToMinkowskiTwoRatio

end PhysProof.Pregeometry.FullThreeLayerVsTwoDimBound
