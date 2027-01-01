import PhysProof.Linter
import PhysProof.Physics.Gravity.PointSplitStressEnergyConservation
import PhysProof.Physics.Gravity.ChainObservationalEquivalence
import PhysProof.Physics.QFT.FreeField.NormalOrderedStressTensor

/-! Point-Split Clausius-Einstein Bridge — Smooth symmetric on-shell biscalar differences join L19 & match flat coherent T; reference-state energy, Hadamard smoothness & semiclassical backreaction stay open (L19 special case). -/

noncomputable section

open Set Filter Topology Matrix
open PhysProof
open PhysProof.CoordinateCurvature
open PhysProof.CurvedNullToTensor
open PhysProof.CurvedFieldConservation
open PhysProof.EinsteinFromClausius
open PhysProof.PointSplitStressEnergyConservation
open PhysProof.ChainObservationalEquivalence
open PhysProof.Physics.QFT.FreeField
open PhysProof.Physics.QFT.FreeField.ClassicalWaveModularEnergy
open PhysProof.Physics.QFT.FreeField.NormalOrderedStressTensor
open scoped ContDiff

namespace PhysProof.PointSplitClausiusEinsteinBridge

theorem pointSplit_clausius_iff_einstein_on_curved_patch
    {U : Set Coordinates} {V : Set (Coordinates × Coordinates)}
    {g : MetricField} {m ħ G : ℝ}
    {w : Coordinates → Coordinates → ℝ}
    (hg : IsMetricOn g U) (hconn : IsPreconnected U)
    (hsig : ∀ x ∈ U, IsLorentzianAt g x)
    (hV : IsOpen V) (hdiag : ∀ x ∈ U, (x, x) ∈ V)
    (hw : ContDiffOn ℝ ∞ (Function.uncurry w) V)
    (hsymm : ∀ x ∈ U, ∀ᶠ p : Coordinates × Coordinates in 𝓝 (x, x), w p.1 p.2 = w p.2 p.1)
    (hkg : ∀ x ∈ U, ∀ᶠ y in 𝓝 x, kleinGordonX g m w x y = 0)
    (hħ : 0 < ħ) (hG : 0 < G) :
    AdmissibleSpacetime U g (pointSplitStressEnergy g m w) ∧
    (∀ x ∈ U, ∀ e : Fin 4, divergence g (pointSplitStressEnergy g m w) e x = 0) ∧
    (ClausiusOnEveryLocalHorizon g (pointSplitStressEnergy g m w) U ħ (1 / (4 * G * ħ)) ↔
      ∃ Λ : ℝ, ∀ x ∈ U,
        ricciMatrix g x - (scalarCurvature g x / 2) • g x + Λ • g x =
          (8 * Real.pi * G) • pointSplitStressEnergy g m w x) ∧
    (ClausiusOnEveryLocalHorizon g (pointSplitStressEnergy g m w) U ħ (1 / (4 * G * ħ)) ↔
      (g, pointSplitStressEnergy g m w) ∈ NonlinearGRSolutions U G) ∧
    ((g, pointSplitStressEnergy g m w) ∈ NonlinearChainSolutions U ħ G ↔
      ClausiusOnEveryLocalHorizon g (pointSplitStressEnergy g m w) U ħ (1 / (4 * G * ħ))) := by
  sorry

theorem pointSplit_coherent_match_and_controls :
    (let g₀ : MetricField := fun _ => minkowskiMat (d := 4)
     (∀ (m ħ G : ℝ), 0 < ħ → 0 < G →
       ∀ φ : Coordinates → ℝ, ContDiffOn ℝ ∞ φ univ →
         (∀ x : Coordinates, covariantDalembertian g₀ φ x = m ^ 2 * φ x) →
         let w : Coordinates → Coordinates → ℝ := fun x y => φ x * φ y
         (∀ x : Coordinates,
           pointSplitStressEnergy g₀ m w x =
             scalarStressEnergy g₀ φ (fun s => 1 / 2 * m ^ 2 * s ^ 2) x) ∧
         (∀ x : Coordinates, ∀ e : Fin 4,
           divergence g₀ (pointSplitStressEnergy g₀ m w) e x = 0) ∧
         (ClausiusOnEveryLocalHorizon g₀ (pointSplitStressEnergy g₀ m w) univ ħ
             (1 / (4 * G * ħ)) ↔
           (g₀, pointSplitStressEnergy g₀ m w) ∈ NonlinearGRSolutions univ G)) ∧
     (∀ (m ħ G : ℝ) (hm : 0 < m), 0 < ħ → 0 < G →
       ∀ f : SchwartzSpace4,
         let w_coh : Coordinates → Coordinates → ℝ := fun x y =>
           (normalOrderedFieldProd m hm x y
             (wedgeWeylVec m hm f) (wedgeWeylVec m hm f)).re
         (∀ x y : Coordinates,
           normalOrderedFieldProd m hm x y
               (wedgeWeylVec m hm f) (wedgeWeylVec m hm f) =
             ((classicalWave m hm f x * classicalWave m hm f y : ℝ) : ℂ)) ∧
         (∀ x y : Coordinates, w_coh x y = classicalWave m hm f x * classicalWave m hm f y) ∧
         (∀ x : Coordinates,
           pointSplitStressEnergy g₀ (2 * Real.pi * m) w_coh x =
             normalOrderedStressAvg m hm f x ∧
           pointSplitStressEnergy g₀ (2 * Real.pi * m) w_coh x =
             classicalWaveStressEnergy m hm f x) ∧
         (∀ x : Coordinates, ∀ e : Fin 4,
           divergence g₀ (pointSplitStressEnergy g₀ (2 * Real.pi * m) w_coh) e x = 0) ∧
         (ClausiusOnEveryLocalHorizon g₀ (pointSplitStressEnergy g₀ (2 * Real.pi * m) w_coh)
             univ ħ (1 / (4 * G * ħ)) ↔
           (g₀, pointSplitStressEnergy g₀ (2 * Real.pi * m) w_coh) ∈
             NonlinearGRSolutions univ G) ∧
         (∀ h : Coordinates → Matrix (Fin 4) (Fin 4) ℝ,
           LinearizedAreaIdentity.AdmissiblePerturbation h →
             ((∀ (g : PoincareCover) (s : ℝ),
               deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy m hm f g)) s +
                 LinearizedAreaIdentity.areaAccel h g s / (4 * G) = 0) ↔
             (∀ (x : Coordinates) (a b : Fin 4),
               LinearizedGravitationalWaves.linEinstein h a b x =
                 8 * Real.pi * G *
                   pointSplitStressEnergy g₀ (2 * Real.pi * m) w_coh x a b)))) ∧
     (∀ (ħ G : ℝ), 0 < ħ → 0 < G →
       let w_vac : Coordinates → Coordinates → ℝ := fun x y =>
         (normalOrderedFieldProd 1 one_pos x y
           (wedgeWeylVec 1 one_pos 0) (wedgeWeylVec 1 one_pos 0)).re
       ClausiusOnEveryLocalHorizon g₀ (pointSplitStressEnergy g₀ (2 * Real.pi * 1) w_vac)
         univ ħ (1 / (4 * G * ħ)) ∧
       (g₀, pointSplitStressEnergy g₀ (2 * Real.pi * 1) w_vac) ∈
         NonlinearGRSolutions univ G) ∧
     (∀ (G : ℝ), 0 < G →
       ∃ (f : SchwartzSpace4) (h : Coordinates → Matrix (Fin 4) (Fin 4) ℝ),
         let w_coh : Coordinates → Coordinates → ℝ := fun x y =>
           (normalOrderedFieldProd 1 one_pos x y
             (wedgeWeylVec 1 one_pos f) (wedgeWeylVec 1 one_pos f)).re
         (∃ x : Coordinates,
           0 < pointSplitStressEnergy g₀ (2 * Real.pi * 1) w_coh x 0 0) ∧
         LinearizedAreaIdentity.AdmissiblePerturbation h ∧
         (∀ (g : PoincareCover) (s : ℝ),
           deriv (deriv (CoherentEntropyAreaEinsteinEquiv.wedgeArakiEntropy 1 one_pos f g)) s +
             LinearizedAreaIdentity.areaAccel h g s / (4 * G) = 0) ∧
         (∀ (x : Coordinates) (a b : Fin 4),
           LinearizedGravitationalWaves.linEinstein h a b x =
             8 * Real.pi * G *
               pointSplitStressEnergy g₀ (2 * Real.pi * 1) w_coh x a b))) ∧
    (let g : MetricField := expFLRW 1
     let w : Coordinates → Coordinates → ℝ :=
       fun x y => Real.exp (-(x 0 + y 0)) * Real.cos (x 1 - y 1)
     IsMetricOn g univ ∧
     IsPreconnected (univ : Set Coordinates) ∧
     (∀ x : Coordinates, IsLorentzianAt g x) ∧
     (∀ x : Coordinates, scalarCurvature g x ≠ 0) ∧
     ContDiffOn ℝ ∞ (Function.uncurry w) univ ∧
     (∀ x y : Coordinates, w x y = w y x) ∧
     (¬ ∃ φ ψ : Coordinates → ℝ, ∀ x y : Coordinates, w x y = φ x * ψ y) ∧
     (∀ x y : Coordinates, kleinGordonX g 0 w x y = 0) ∧
     (∀ x : Coordinates,
       pointSplitStressEnergy g 0 w x 0 0 = Real.exp (-(2 * x 0)) ∧
       pointSplitStressEnergy g 0 w x 0 0 ≠ 0) ∧
     AdmissibleSpacetime univ g (pointSplitStressEnergy g 0 w) ∧
     (∀ (ħ G : ℝ), 0 < ħ → 0 < G →
       (ClausiusOnEveryLocalHorizon g (pointSplitStressEnergy g 0 w) univ ħ (1 / (4 * G * ħ)) ↔
         (g, pointSplitStressEnergy g 0 w) ∈ NonlinearGRSolutions univ G)) ∧
     (∀ x : Coordinates,
       kleinGordonX g 1 w x x ≠ 0 ∧
       divergence g (pointSplitStressEnergy g 1 w) 0 x ≠ 0) ∧
     (∀ G : ℝ,
       (g, pointSplitStressEnergy g 1 w) ∉ NonlinearGRSolutions univ G)) ∧
    (let g₀ : MetricField := expFLRW 0
     let w_off : Coordinates → Coordinates → ℝ := fun x y => x 0 + y 0
     let w_asym : Coordinates → Coordinates → ℝ := fun x y =>
       -x 0 * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2) +
         2 * y 0 * (x 1 * y 1 + x 2 * y 2 + x 3 * y 3)
     (IsMetricOn g₀ univ ∧
      (∀ x : Coordinates, IsLorentzianAt g₀ x) ∧
      ContDiffOn ℝ ∞ (Function.uncurry w_off) univ ∧
      (∀ x y : Coordinates, w_off x y = w_off y x) ∧
      (∀ x y : Coordinates, kleinGordonX g₀ 1 w_off x y = -(x 0 + y 0)) ∧
      kleinGordonX g₀ 1 w_off (Pi.single 0 1) (Pi.single 0 1) ≠ 0 ∧
      (∀ x : Coordinates,
        pointSplitStressEnergy g₀ 1 w_off x = -(x 0) • g₀ x ∧
        divergence g₀ (pointSplitStressEnergy g₀ 1 w_off) 0 x = -1 ∧
        divergence g₀ (pointSplitStressEnergy g₀ 1 w_off) 0 x ≠ 0) ∧
      (∀ (ħ G : ℝ), 0 < ħ → 0 < G →
        ClausiusOnEveryLocalHorizon g₀ (pointSplitStressEnergy g₀ 1 w_off) univ ħ
          (1 / (4 * G * ħ)) ∧
        (g₀, pointSplitStressEnergy g₀ 1 w_off) ∉ NonlinearGRSolutions univ G)) ∧
     (ContDiffOn ℝ ∞ (Function.uncurry w_asym) univ ∧
      (∀ x y : Coordinates, kleinGordonX g₀ 0 w_asym x y = 0) ∧
      (∃ x y : Coordinates, w_asym x y ≠ w_asym y x) ∧
      (∀ x : Coordinates,
        pointSplitStressEnergy g₀ 0 w_asym x = -(2 * x 0) • g₀ x ∧
        divergence g₀ (pointSplitStressEnergy g₀ 0 w_asym) 0 x = -2 ∧
        divergence g₀ (pointSplitStressEnergy g₀ 0 w_asym) 0 x ≠ 0) ∧
      (∀ (ħ G : ℝ), 0 < ħ → 0 < G →
        ClausiusOnEveryLocalHorizon g₀ (pointSplitStressEnergy g₀ 0 w_asym) univ ħ
          (1 / (4 * G * ħ)) ∧
        (g₀, pointSplitStressEnergy g₀ 0 w_asym) ∉ NonlinearGRSolutions univ G))) := by
  sorry

end PhysProof.PointSplitClausiusEinsteinBridge
