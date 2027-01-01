import PhysProof.Analysis.ModularTheory.AlmostCentralUnitariesNoDensityMatrix
import PhysProof.Physics.QFT.FreeField.BoundedRegionRelativeEntropy

/-! Double Cone Has No Density Matrix — Flat 4D massive free scalar double cone: no B(K) isomorphism and DensityOperatorOn K reproduce the vacuum; this does not define or prove infinite entropy. -/

namespace PhysProof.Physics.QFT.FreeField.DoubleConeNoDensityMatrix

open Filter Topology
open PhysProof.BoseFockSpace
open PhysProof.Physics.QFT.FreeField.BisognanoWichmannFreeScalar
open PhysProof.Physics.QFT.FreeField.FreeScalarWedgeNoDensityMatrix
open PhysProof.Physics.QFT.FreeField.BoundedRegionRelativeEntropy
open PhysProof.Analysis.ModularTheory.AlmostCentralUnitariesNoDensityMatrix

noncomputable section

universe u

theorem doubleCone_no_density_matrix_of_wedge_almost_fixed_unitaries
    (m : ℝ) (hm : 0 < m) (g : PoincareCover) (O : Set MinkowskiSpace)
    (hOW : interior O ⊆ poincareActOnRegion g rightRindlerWedge)
    (c : ℂ) (hc : ‖c‖ < 1)
    (x : ℕ → ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
    (hx_mem : ∀ n, x n ∈ regionVN m hm O)
    (hx_iso : ∀ n, star (x n) * x n = 1)
    (d : ℕ → ScalarFockSpace m hm)
    (hd : ∀ n, (x n (vacuum (OneParticleSpace m hm)), d n) ∈
      (poincareWedgeStandardModularData m hm g).D.halfGraph)
    (hd_lim : Tendsto (fun n => ‖d n - x n (vacuum (OneParticleSpace m hm))‖) atTop (𝓝 0))
    (hweak : ∀ y : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
      y ∈ regionVN m hm O →
      Tendsto (fun n => inner ℂ (vacuum (OneParticleSpace m hm))
          ((x n * y) (vacuum (OneParticleSpace m hm))))
        atTop (𝓝 (c * inner ℂ (vacuum (OneParticleSpace m hm))
          (y (vacuum (OneParticleSpace m hm)))))) :
    (∀ (n : ℕ) (y : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm),
      y ∈ regionVN m hm O →
      ‖inner ℂ (vacuum (OneParticleSpace m hm))
        ((x n * y - y * x n) (vacuum (OneParticleSpace m hm)))‖ ≤
        2 * ‖d n - x n (vacuum (OneParticleSpace m hm))‖ * ‖y‖) ∧
    ¬ ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
        (_ : CompleteSpace K) (ρ : DensityOperatorOn K)
        (π : (regionVN m hm O).toStarSubalgebra ≃⋆ₐ[ℂ] (K →L[ℂ] K)),
        ∀ a : (regionVN m hm O).toStarSubalgebra,
          inner ℂ (vacuum (OneParticleSpace m hm))
            ((a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
              (vacuum (OneParticleSpace m hm))) =
            operatorTrace (ρ.op * π a) := by
  sorry

theorem freeScalar_doubleCone_no_density_matrix
    (m : ℝ) (hm : 0 < m) (a b : MinkowskiSpace)
    (ht : a 0 < b 0) (htl : lorentzInner (b - a) (b - a) < 0) :
    regionVN m hm (DoubleCone a b) = regionVN m hm (interior (DoubleCone a b)) ∧
    ¬ ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
        (_ : CompleteSpace K) (ρ : DensityOperatorOn K)
        (π : (regionVN m hm (DoubleCone a b)).toStarSubalgebra ≃⋆ₐ[ℂ] (K →L[ℂ] K)),
        ∀ x : (regionVN m hm (DoubleCone a b)).toStarSubalgebra,
          inner ℂ (vacuum (OneParticleSpace m hm))
            ((x : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
              (vacuum (OneParticleSpace m hm))) =
            operatorTrace (ρ.op * π x) := by
  sorry

end

end PhysProof.Physics.QFT.FreeField.DoubleConeNoDensityMatrix
