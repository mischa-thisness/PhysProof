/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
/-
Copyright (c) 2025 ModularPhysics Contributors.
Released under Apache 2.0 license.
Authors: ModularPhysics Contributors
-/
module

public import Init
public import OSReconstruction.SCV.TubeDomainExtension
public import OSReconstruction.SCV.IdentityTheorem
public import OSReconstruction.SCV.LaplaceSchwartz
public import OSReconstruction.SCV.BochnerTubeTheorem
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import OSReconstruction.SCV.ConeDefs
public import OSReconstruction.SCV.DistributionalUniqueness
public import OSReconstruction.Wightman.Reconstruction.Core
public import OSReconstruction.Wightman.Reconstruction.DenseCLM
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.Algebra
public import OSReconstruction.Wightman.Reconstruction.SchwartzPartialEval
public import OSReconstruction.Wightman.Reconstruction.SliceIntegral
public import OSReconstruction.Wightman.Reconstruction.HeadTranslationInvariant
public import OSReconstruction.Wightman.Reconstruction.HeadBlockTranslationInvariant
public import OSReconstruction.Wightman.Reconstruction.SchwartzDensity
public import OSReconstruction.Wightman.Reconstruction.BlockIntegral
public import OSReconstruction.Wightman.Reconstruction.SchwartzCutoff
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import OSReconstruction.Wightman.Reconstruction.TranslationInvariantSchwartz
public import OSReconstruction.Wightman.Reconstruction.SchwingerOS
public import OSReconstruction.Wightman.SpectralCondition

@[expose] public section

noncomputable section

open Complex MeasureTheory Topology Metric Set

variable {d : ℕ} [NeZero d]

/-- The forward cone is open. -/
theorem continuous_minkowskiNormSq_ForwardTubeDistributions (d : ℕ) :
    Continuous (fun η : Fin (d + 1) → ℝ => MinkowskiSpace.minkowskiNormSq d η) := by
  simp only [MinkowskiSpace.minkowskiNormSq, MinkowskiSpace.minkowskiInner]
  apply continuous_finsetSum
  intro i _
  exact ((continuous_const.mul (continuous_apply i)).mul (continuous_apply i))

theorem isOpen_inOpenForwardCone (d : ℕ) [NeZero d] :
    IsOpen { η : Fin (d + 1) → ℝ | InOpenForwardCone d η } := by
  -- V₊ = { η | η 0 > 0 } ∩ { η | minkowskiNormSq d η < 0 }
  simp only [InOpenForwardCone, Set.setOf_and]
  apply IsOpen.inter
  · exact isOpen_lt continuous_const (continuous_apply 0)
  · exact isOpen_lt (continuous_minkowskiNormSq_ForwardTubeDistributions d) continuous_const

/-- The forward cone is convex. -/
-- The open forward light cone is convex.
-- Proof: For η, η' ∈ V₊ and a+b=1 with a,b ≥ 0:
--   (aη + bη')₀ = aη₀ + bη'₀ > 0  (convex combination of positives)
--   For the norm: ‖aη + bη'‖² = a²‖η‖² + 2ab⟨η,η'⟩ + b²‖η'‖² (spatial part)
--   while (aη₀ + bη'₀)² ≥ a²η₀² + b²η'₀² + 2abη₀η'₀ > a²‖η_sp‖² + b²‖η'_sp‖² + 2ab‖η_sp‖‖η'_sp‖
--   ≥ ‖aη_sp + bη'_sp‖² by Cauchy-Schwarz. So minkowskiNormSq (aη+bη') < 0.
-- Decompose minkowskiNormSq into time² and spatial² parts
theorem minkowskiNormSq_decomp (d : ℕ) [NeZero d] (η : Fin (d + 1) → ℝ) :
    MinkowskiSpace.minkowskiNormSq d η =
    -(η 0) ^ 2 + ∑ i : Fin d, (η (Fin.succ i)) ^ 2 := by
  simp only [MinkowskiSpace.minkowskiNormSq, MinkowskiSpace.minkowskiInner]
  rw [Fin.sum_univ_succ]; congr 1
  simp [MinkowskiSpace.metricSignature]; ring

@[simp] theorem flattenCLEquiv_apply (n d : ℕ) (f : Fin n → Fin d → ℂ) (k : Fin (n * d)) :
    flattenCLEquiv n d f k = f (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := rfl

@[simp] theorem flattenCLEquivReal_apply (n d : ℕ) (f : Fin n → Fin d → ℝ) (k : Fin (n * d)) :
    flattenCLEquivReal n d f k = f (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := rfl

@[simp] theorem flattenCLEquiv_symm_apply (n d : ℕ) (w : Fin (n * d) → ℂ) (i : Fin n) (j : Fin d) :
    (flattenCLEquiv n d).symm w i j = w (finProdFinEquiv (i, j)) := rfl

@[simp] theorem flattenCLEquivReal_symm_apply (n d : ℕ) (w : Fin (n * d) → ℝ) (i : Fin n) (j : Fin d) :
    (flattenCLEquivReal n d).symm w i j = w (finProdFinEquiv (i, j)) := rfl

/-- Imaginary parts commute with the concrete flattening. -/
theorem flattenCLEquiv_im (n d : ℕ) (z : Fin n → Fin d → ℂ) :
    (fun k => (flattenCLEquiv n d z k).im) =
      flattenCLEquivReal n d (fun i j => (z i j).im) := by
  ext k; simp

/-- Flattening transports a nested tube-domain point to the corresponding
flat SCV tube over the image cone. -/
theorem flattenCLEquiv_mem_tubeDomain_image
    {n r : ℕ} {C : Set (Fin n → Fin (r + 1) → ℝ)}
    {z : Fin n → Fin (r + 1) → ℂ}
    (hz : z ∈ TubeDomainSetPi C) :
    flattenCLEquiv n (r + 1) z ∈
      SCV.TubeDomain ((flattenCLEquivReal n (r + 1)) '' C) := by
  show (fun k => (flattenCLEquiv n (r + 1) z k).im) ∈
    (flattenCLEquivReal n (r + 1)) '' C
  rw [flattenCLEquiv_im]
  exact ⟨fun i j => (z i j).im, hz, rfl⟩

/-- The inverse flattening transports a flat SCV tube-domain point over an image
cone back to the nested tube-domain point. -/
theorem flattenCLEquiv_symm_mem_tubeDomainSetPi_of_mem_tubeDomain_image
    {n r : ℕ} {C : Set (Fin n → Fin (r + 1) → ℝ)}
    {w : Fin (n * (r + 1)) → ℂ}
    (hw : w ∈ SCV.TubeDomain ((flattenCLEquivReal n (r + 1)) '' C)) :
    (flattenCLEquiv n (r + 1)).symm w ∈ TubeDomainSetPi C := by
  show (fun i j => ((flattenCLEquiv n (r + 1)).symm w i j).im) ∈ C
  obtain ⟨η, hη, hηw⟩ := hw
  convert hη using 1
  ext i j
  have hcoord := congr_fun hηw (finProdFinEquiv (i, j))
  simpa [flattenCLEquiv_symm_apply, flattenCLEquivReal_apply] using hcoord.symm

/-- The flattening as a `MeasurableEquiv`. Composition of uncurrying
    `(Fin n → Fin d → ℝ) ≃ᵐ (Fin n × Fin d → ℝ)` with reindexing
    `(Fin n × Fin d → ℝ) ≃ᵐ (Fin (n * d) → ℝ)`. -/
def flattenMeasurableEquiv (n d : ℕ) : (Fin n → Fin d → ℝ) ≃ᵐ (Fin (n * d) → ℝ) :=
  (MeasurableEquiv.curry (Fin n) (Fin d) ℝ).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) finProdFinEquiv)

@[simp] theorem flattenMeasurableEquiv_apply (n d : ℕ) (f : Fin n → Fin d → ℝ)
    (k : Fin (n * d)) :
    flattenMeasurableEquiv n d f k =
      f (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by
  simp [flattenMeasurableEquiv, MeasurableEquiv.trans_apply,
    MeasurableEquiv.coe_curry_symm, MeasurableEquiv.piCongrLeft,
    Equiv.piCongrLeft, Function.uncurry]

/-- Uncurrying preserves the product Lebesgue measure. The measure on
    `Fin n → Fin d → ℝ` is `∏_i ∏_j λ`, and the measure on `Fin n × Fin d → ℝ`
    is `∏_{(i,j)} λ`. The curry map identifies these by associativity of
    finite products: `∏_i ∏_j aᵢⱼ = ∏_{(i,j)} aᵢⱼ`. -/
theorem volume_map_curry_symm (n d : ℕ) :
    (MeasureTheory.volume : MeasureTheory.Measure (Fin n → Fin d → ℝ)).map
      (MeasurableEquiv.curry (Fin n) (Fin d) ℝ).symm =
    (MeasureTheory.volume : MeasureTheory.Measure (Fin n × Fin d → ℝ)) := by
  symm; apply MeasureTheory.Measure.pi_eq; intro s hs
  rw [MeasureTheory.Measure.map_apply
    (MeasurableEquiv.curry (Fin n) (Fin d) ℝ).symm.measurable
    (MeasurableSet.univ_pi hs)]
  have h_preimage : (MeasurableEquiv.curry (Fin n) (Fin d) ℝ).symm ⁻¹'
      (Set.univ.pi s) = Set.univ.pi (fun i => Set.univ.pi (fun j => s (i, j))) := by
    ext f
    simp only [Set.mem_preimage, Set.mem_univ_pi, MeasurableEquiv.coe_curry_symm,
      Function.uncurry]
    exact ⟨fun h i j => h (i, j), fun h ⟨i, j⟩ => h i j⟩
  rw [h_preimage, MeasureTheory.volume_pi_pi]
  simp_rw [MeasureTheory.volume_pi_pi]
  rw [← Finset.prod_product', ← Finset.univ_product_univ]

/-- The flattening equivalence preserves Lebesgue measure. -/
theorem flattenMeasurableEquiv_measurePreserving (n d : ℕ) :
    MeasureTheory.MeasurePreserving (flattenMeasurableEquiv n d)
      MeasureTheory.volume MeasureTheory.volume := by
  exact (MeasureTheory.MeasurePreserving.mk
    (MeasurableEquiv.curry (Fin n) (Fin d) ℝ).symm.measurable
    (volume_map_curry_symm n d)).trans
    (MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ => ℝ) finProdFinEquiv)

/-- **Change of variables for the flatten equivalence.**

    For any function `g`, integrals are preserved under the flatten coordinate change:
    `∫ x, g(x) dx = ∫ y, g(flatten(y)) dy` where x ranges over `Fin (n*d) → ℝ`
    and y over `Fin n → Fin d → ℝ`.

    The flatten is a composition of:
    1. Uncurrying: `(Fin n → Fin d → ℝ) → (Fin n × Fin d → ℝ)` (associativity of
       product measures)
    2. Reindexing: `(Fin n × Fin d → ℝ) → (Fin (n*d) → ℝ)` via `finProdFinEquiv`
       (permutation of coordinates, measure-preserving by
       `volume_measurePreserving_piCongrLeft`) -/
theorem integral_flatten_change_of_variables (n d : ℕ) (g : (Fin (n * d) → ℝ) → ℂ) :
    ∫ x, g x = ∫ y, g (flattenCLEquivReal n d y) := by
  rw [show (fun y => g (flattenCLEquivReal n d y)) =
      (fun y => g (flattenMeasurableEquiv n d y)) from by
    ext y; congr 1; ext k; simp [flattenMeasurableEquiv_apply]]
  exact ((flattenMeasurableEquiv_measurePreserving n d).integral_comp' g).symm

/-- The real flattening preserves norms.
    Both sides are the sup norm over all components `|x i j|`, just indexed differently.
    Proof uses `Finset.sup_product_left` to relate `sup_{(i,j)} = sup_i (sup_j ...)`. -/
theorem flattenCLEquivReal_norm_eq (n d : ℕ) (x : Fin n → Fin d → ℝ) :
    ‖flattenCLEquivReal n d x‖ = ‖x‖ := by
  simp only [Pi.norm_def]
  congr 1
  -- Goal: sup_{k : Fin (n*d)} ‖eR x k‖₊ = sup_{i : Fin n} ‖x i‖₊
  simp only [Pi.nnnorm_def, flattenCLEquivReal_apply]
  -- Goal: sup_{k : Fin (n*d)} ‖x (k.divNat) (k.modNat)‖₊ =
  --       sup_{i : Fin n} sup_{j : Fin d} ‖x i j‖₊
  apply le_antisymm
  · apply Finset.sup_le
    intro b _
    exact Finset.le_sup_of_le (Finset.mem_univ (finProdFinEquiv.symm b).1)
      (Finset.le_sup_of_le (Finset.mem_univ (finProdFinEquiv.symm b).2) (by simp))
  · apply Finset.sup_le
    intro i _
    apply Finset.sup_le
    intro j _
    exact Finset.le_sup_of_le (Finset.mem_univ (finProdFinEquiv (i, j))) (by simp)

end
