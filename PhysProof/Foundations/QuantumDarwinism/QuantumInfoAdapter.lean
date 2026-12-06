import PhysProof.Linter
import PhysProof.Foundations.QuantumDarwinism.DensityOperator
import QuantumInfo.Finite.MState
import QuantumInfo.Finite.CPTPMap.Bundled
import QuantumInfo.Finite.CPTPMap.CPTP
import QuantumInfo.Finite.Entropy.VonNeumann
import QuantumInfo.Finite.Entropy.SSA

/-! QuantumInfo Adapter — Bridges PhysProof's basis-free `DensityOperator` types with vendored `Lean-QuantumInfo` `MState`, CPTP channels, and entropy theorems. -/

open scoped ComplexOrder

namespace PhysProof.QuantumInfoBridge

theorem strongSubadditivity_matrix
    {dA dB dC : Type*} [Fintype dA] [Fintype dB] [Fintype dC]
    [DecidableEq dA] [DecidableEq dB] [DecidableEq dC]
    (ρ : MState (dA × dB × dC)) :
    0 ≤ qcmi ρ :=
  qcmi_nonneg ρ

noncomputable def densityOperator_equiv_MState
    {d : Type*} [Fintype d] [DecidableEq d]
    (b : OrthonormalBasis d ℂ (EuclideanSpace ℂ d)) :
    PhysProof.QuantumDarwinism.DensityOperator (EuclideanSpace ℂ d) → MState d :=
  fun ρ =>
    let M := LinearMap.toMatrix b.toBasis b.toBasis ρ.op
    let hpsd : M.PosSemidef := (LinearMap.posSemidef_toMatrix_iff b).mpr ρ.isPositive
    { M := ⟨M, hpsd.isHermitian⟩
      nonneg := HermitianMat.zero_le_iff.mpr hpsd
      tr := by
        change (Matrix.trace M).re = 1
        have h : Matrix.trace M = LinearMap.trace ℂ _ ρ.op :=
          (LinearMap.trace_eq_matrix_trace ℂ b.toBasis ρ.op).symm
        rw [h, ρ.trace_one]
        simp }

noncomputable example : CPTPMap (Fin 2) (Fin 2) := CPTPMap.id
noncomputable example : CPTPMap (Fin 2 × Fin 2) (Fin 2) := CPTPMap.traceRight

end PhysProof.QuantumInfoBridge
