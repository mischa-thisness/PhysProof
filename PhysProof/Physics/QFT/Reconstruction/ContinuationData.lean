import PhysProof.Physics.QFT.Reconstruction.MassGap
import PhysProof.Physics.QFT.Reconstruction.SchwingerBridge
import PhysProof.Physics.QFT.Reconstruction.SpinMatrices
import OSReconstruction.ChronologicalCore
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIForwardTubeFromSpectrum

/-! Continuation Data of a Tensor Family — The Hilbert space of the time shifts, the continued matrix elements between words of fields, and the holomorphic functions on the tube with their properties. -/

noncomputable section

open MeasureTheory OSReconstruction
open scoped SchwartzMap

namespace PhysProof.Bridge

variable {ι : Type} {d : ℕ} [NeZero d]

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure WordContinuation (S : FamilyFunctions ι d) (k : ℕ) (α : Fin (k + 1) → ι) where
  stage : OSIITimeContinuationStage d k
  growth : OSIIFullTimeStageVladimirovGrowthData stage
  boundary : OSIIFullTimeStageTemperedBoundaryData stage
  energy : Distribution.IsVanishingOn
    (osiiCanonicalFrequencyDistribution boundary.reducedBoundary)
    (osiiCanonicalFrequencyTemporalCylinder d k)ᶜ
  euclidean : ∀ f : _root_.ZeroDiagonalSchwartz d (k + 1),
    HasCompactSupport (f.1 : NPointDomain d (k + 1) → ℂ) →
      (∀ x ∈ tsupport (f.1 : NPointDomain d (k + 1) → ℂ),
        ∀ i j : Fin (k + 1), i < j → x i 0 < x j 0) →
        (∫ τ : Fin k → ℝ, stage.distribution (fun i => (τ i : ℂ))
          (osiiFullSourceSpatialSlice (diffVarReduction d k f.1) τ)) =
            S (k + 1) α (ofEqualTime f)

abbrev FamilyContinuation (S : FamilyFunctions ι d) : Type :=
  ∀ (k : ℕ) (α : Fin (k + 1) → ι), WordContinuation S k α

def HasFamilyContinuation (S : FamilyFunctions ι d) : Prop :=
  Nonempty (FamilyContinuation S)

end PhysProof.Bridge

end

noncomputable section

open OSReconstruction
open scoped SchwartzMap InnerProductSpace

namespace PhysProof.Bridge

variable {ι : Type} {d : ℕ} [NeZero d]

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure FamilyHilbert (S : FamilyFunctions ι d) where
  H : Type
  [normedAddCommGroup : NormedAddCommGroup H]
  [innerProductSpace : InnerProductSpace ℂ H]
  vec : ∀ (n : ℕ), (Fin n → ι) → euclideanPositiveTimeSubmodule (d := d) n →L[ℂ] H
  inner_vec : ∀ (n m : ℕ) (α : Fin n → ι) (β : Fin m → ι)
    (f : euclideanPositiveTimeSubmodule (d := d) n)
    (g : euclideanPositiveTimeSubmodule (d := d) m),
    ⟪vec n α f, vec m β g⟫_ℂ =
      S (n + m) (Fin.append α β) (ZeroDiagonalSchwartz.ofClassical (f.1.osConjTensorProduct g.1))
  translate : SpacetimeDim d → H →L[ℂ] H
  norm_translate_le : ∀ v : SpacetimeDim d, 0 ≤ v 0 → ‖translate v‖ ≤ 1
  translate_vec : ∀ (v : SpacetimeDim d), 0 ≤ v 0 → ∀ (n : ℕ) (α : Fin n → ι)
    (f g : euclideanPositiveTimeSubmodule (d := d) n),
    (∀ x, g.1 x = f.1 fun i => x i - v) → translate v (vec n α f) = vec n α g
  evolution : ℂ → H →L[ℂ] H
  norm_evolution_le : ∀ z : ℂ, 0 < z.re → ‖evolution z‖ ≤ 1
  differentiableOn_evolution : ∀ x y : H,
    DifferentiableOn ℂ (fun z => ⟪x, evolution z y⟫_ℂ) {z : ℂ | 0 < z.re}
  evolution_ofReal : ∀ t : ℝ, 0 < t →
    evolution t = translate fun μ => if μ = 0 then t else 0

attribute [instance] FamilyHilbert.normedAddCommGroup FamilyHilbert.innerProductSpace

end PhysProof.Bridge

end

noncomputable section

open MeasureTheory OSReconstruction PhysProof.OSSchwartz
open scoped SchwartzMap

namespace PhysProof.Bridge

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev CPt : Type := Fin 4 → ℂ

def gaps {k : ℕ} (z : Fin (k + 1) → CPt) : Fin k → CPt := fun j μ => z j.succ μ - z j.castSucc μ

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure TubeFamily (T : TensorType ι) (S : FamilyFunctions ι 3) where
  w : ∀ k : ℕ, (Fin (k + 1) → ι) → SchwartzNPoint 3 k →L[ℂ] ℂ
  support : ∀ (k : ℕ) (α : Fin (k + 1) → ι),
    HasFourierSupportInDualCone (osiiReducedForwardFlatCone 3 k)
      (osiiCanonicalFrequencyDistribution (w k α))
  covariant : ∀ (k : ℕ) (α : Fin (k + 1) → ι) (A : SL2C) (f : SchwartzNPoint 3 k),
    w k α f = ∑ β : Fin (k + 1) → ι, (∏ i, Spin.spin T A (α i) (β i)) *
      w k β (GNS.act (0, A) k f)
  euclidean : ∀ (k : ℕ) (α : Fin (k + 1) → ι) (f : _root_.ZeroDiagonalSchwartz 3 (k + 1)),
    HasCompactSupport (f.1 : NPointDomain 3 (k + 1) → ℂ) →
      (∀ x ∈ tsupport (f.1 : NPointDomain 3 (k + 1) → ℂ),
        ∀ i j : Fin (k + 1), i < j → x i 0 < x j 0) →
        (∫ x : NPointDomain 3 (k + 1),
          (OSIIReducedForwardTubeSpectralData.mk _ (support k α)).kernel (gaps (Gap.euclid x)) *
            f.1 x) = S (k + 1) α (ofEqualTime f)

namespace TubeFamily

variable {T : TensorType ι} {S : FamilyFunctions ι 3} (F : TubeFamily T S)

def spectral (k : ℕ) (α : Fin (k + 1) → ι) : OSIIReducedForwardTubeSpectralData 3 k :=
  ⟨_, F.support k α⟩

def kernel : (n : ℕ) → (Fin n → ι) → (Fin n → CPt) → ℂ
  | 0, _, _ => 1
  | k + 1, α, z => (F.spectral k α).kernel (gaps z)

def W : (n : ℕ) → (Fin n → ι) → GNS.NTest n →L[ℂ] ℂ
  | 0, _ => zeroGapNPointEvalCLM 3
  | k + 1, α => (F.w k α).comp (diffVarReduction 3 k)

end TubeFamily

end PhysProof.Bridge

end
