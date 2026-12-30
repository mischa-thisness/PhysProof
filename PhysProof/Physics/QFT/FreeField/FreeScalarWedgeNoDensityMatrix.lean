import PhysProof.Physics.QFT.FreeField.BisognanoWichmannFreeScalar
import PhysProof.Physics.QFT.FreeField.FockWeakMixing
import PhysProof.Analysis.HilbertSchmidt
import PhysProof.Foundations.ItFromBit.InfiniteBuschTheorem
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel

/-! Vacuum Wedge Has No Density Matrix — One right Rindler wedge of one massive flat 4D free scalar field has no density-operator trace representation on B(K); usual entropy lacks a density matrix, not a finite value. -/

namespace PhysProof.Physics.QFT.FreeField.FreeScalarWedgeNoDensityMatrix

open Filter MeasureTheory Set Topology
open PhysProof.BoseFockSpace PhysProof.FockAntiunitary PhysProof.FreeScalarLocalAlgebras
open PhysProof.FreeScalarVacuumAlgebraNet
open PhysProof.ModularTheory.BoundedRecovery
open PhysProof.Analysis.ModularTheory.FiniteGNSBridge
open PhysProof.Physics.QFT.FreeField.BisognanoWichmannFreeScalar
open scoped BigOperators Matrix ComplexConjugate

noncomputable section

universe u v w

section Definitions

def InStateCentralizer {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) (xi : H) (a : H →L[ℂ] H) : Prop :=
  a ∈ M ∧ ∀ b : H →L[ℂ] H, b ∈ M →
    inner ℂ xi ((a * b) xi) = inner ℂ xi ((b * a) xi)

def InTomitaAdjointGraph {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) (xi : H) (x y : H) : Prop :=
  ∀ a : H →L[ℂ] H, a ∈ M → inner ℂ y (a xi) = inner ℂ ((star a) xi) x

def canonicalHilbertIndex (K : Type u) [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] : Set K :=
  Classical.choose (exists_hilbertBasis ℂ K)

def canonicalHilbertBasis (K : Type u) [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] :
    HilbertBasis (canonicalHilbertIndex K) ℂ K :=
  Classical.choose (Classical.choose_spec (exists_hilbertBasis ℂ K))

def operatorTrace {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (T : K →L[ℂ] K) : ℂ :=
  ∑' i : canonicalHilbertIndex K,
    inner ℂ (canonicalHilbertBasis K i) (T (canonicalHilbertBasis K i))

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure DensityOperatorOn (K : Type u) [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] where
  op : K →L[ℂ] K
  nonneg : 0 ≤ op
  traceClass : PhysProof.Analysis.IsTraceClass op
  trace_one : operatorTrace op = 1

end Definitions

section Part1Algebra

variable {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem inStateCentralizer_star (M : VonNeumannAlgebra H) (xi : H)
    {a : H →L[ℂ] H} (ha : InStateCentralizer M xi a) :
    InStateCentralizer M xi (star a) := by
  sorry

theorem inTomitaAdjointGraph_iff_halfGraph (S : StandardModularData H) (x y : H) :
    InTomitaAdjointGraph S.M S.xi x y ↔ (S.J x, y) ∈ S.D.halfGraph := by
  sorry

theorem tomita_adjoint_of_inStateCentralizer (S : StandardModularData H)
    {a : H →L[ℂ] H} (ha : InStateCentralizer S.M S.xi a) :
    InTomitaAdjointGraph S.M S.xi ((star a) S.xi) (a S.xi) ∧
    InTomitaAdjointGraph S.M S.xi (a S.xi) ((star a) S.xi) ∧
    (a S.xi, a S.xi) ∈ S.D.halfGraph := by
  sorry

theorem modularFlow_fixes_vector_of_inStateCentralizer (S : StandardModularData H)
    {a : H →L[ℂ] H} (ha : InStateCentralizer S.M S.xi a) (t : ℝ) :
    S.D.unitary t (a S.xi) = a S.xi := by
  sorry

theorem modularFlow_fixes_op_of_inStateCentralizer (S : StandardModularData H)
    {a : H →L[ℂ] H} (ha : InStateCentralizer S.M S.xi a) (t : ℝ) :
    S.sigma t a = a := by
  sorry

end Part1Algebra

section Part2Physics

theorem oneParticle_xBoost_weakMixing (m : ℝ) (hm : 0 < m)
    (u v : OneParticleSpace m hm) :
    Filter.Tendsto
      (fun s : ℝ => inner ℂ u (poincareOneParticle m hm (0, xBoost s) v))
      Filter.atTop (𝓝 0) := by
  sorry

theorem eq_smul_vacuum_of_xBoost_invariant (m : ℝ) (hm : 0 < m)
    (ψ : ScalarFockSpace m hm)
    (hψ : ∀ s : ℝ, poincare m hm (0, xBoost s) ψ = ψ) :
    ∃ c : ℂ, ψ = c • vacuum (OneParticleSpace m hm) := by
  sorry

theorem eq_smul_vacuum_of_wedgeModularFlow_invariant (m : ℝ) (hm : 0 < m)
    (ψ : ScalarFockSpace m hm)
    (hψ : ∀ t : ℝ, (wedgeStandardModularData m hm).D.unitary t ψ = ψ) :
    ∃ c : ℂ, ψ = c • vacuum (OneParticleSpace m hm) := by
  sorry

theorem eq_smul_one_of_mem_wedgeVN_modularFlow_fix_vacuum (m : ℝ) (hm : 0 < m)
    {a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm}
    (ha : a ∈ wedgeVN m hm)
    (hfix : ∀ t : ℝ,
      (wedgeStandardModularData m hm).D.unitary t (a (vacuum (OneParticleSpace m hm))) =
        a (vacuum (OneParticleSpace m hm))) :
    ∃ c : ℂ, a = c • (1 : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) := by
  sorry

theorem wedgeStandardModularData_scalarCentralizer (m : ℝ) (hm : 0 < m) :
    (wedgeStandardModularData m hm).ScalarCentralizer := by
  sorry

theorem wedge_state_centralizer_eq_scalars (m : ℝ) (hm : 0 < m)
    {a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm}
    (ha : InStateCentralizer (wedgeVN m hm) (vacuum (OneParticleSpace m hm)) a) :
    ∃ c : ℂ, a = c • (1 : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) := by
  sorry

theorem wedgeVN_trivial_center (m : ℝ) (hm : 0 < m)
    {a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm}
    (ha : a ∈ wedgeVN m hm) (hcomm : a ∈ (wedgeVN m hm).commutant) :
    ∃ c : ℂ, a = c • (1 : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) := by
  sorry

end Part2Physics

section Part3TraceAndNoDensityMatrix

theorem isTraceClass_of_nonneg_hasSum_trace {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {ι : Type v} (e : HilbertBasis ι ℂ K)
    {ρ : K →L[ℂ] K} (hρ : 0 ≤ ρ) {c : ℂ}
    (hsum : HasSum (fun i => inner ℂ (e i) (ρ (e i))) c) :
    PhysProof.Analysis.IsTraceClass ρ := by
  sorry

theorem traceClass_hasSum_operatorTrace {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {ι : Type v} (e : HilbertBasis ι ℂ K)
    {T : K →L[ℂ] K} (hT : PhysProof.Analysis.IsTraceClass T) :
    HasSum (fun i => inner ℂ (e i) (T (e i))) (operatorTrace T) := by
  sorry

theorem traceClass_mul_right {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {T : K →L[ℂ] K}
    (hT : PhysProof.Analysis.IsTraceClass T) (X : K →L[ℂ] K) :
    PhysProof.Analysis.IsTraceClass (T * X) := by
  sorry

theorem traceClass_mul_left {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {T : K →L[ℂ] K}
    (hT : PhysProof.Analysis.IsTraceClass T) (X : K →L[ℂ] K) :
    PhysProof.Analysis.IsTraceClass (X * T) := by
  sorry

theorem operatorTrace_mul_comm {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {T : K →L[ℂ] K}
    (hT : PhysProof.Analysis.IsTraceClass T) (X : K →L[ℂ] K) :
    operatorTrace (T * X) = operatorTrace (X * T) := by
  sorry

theorem operatorTrace_eq_linearMap_trace {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] (T : K →L[ℂ] K) :
    operatorTrace T = LinearMap.trace ℂ K T.toLinearMap := by
  sorry

theorem mem_stateCentralizer_of_comm_traceClass_rep {H : Type w} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H) (xi : H)
    (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (ρ : K →L[ℂ] K) (hρ : PhysProof.Analysis.IsTraceClass ρ)
    (π : M.toStarSubalgebra ≃⋆ₐ[ℂ] (K →L[ℂ] K))
    (hrep : ∀ a : M.toStarSubalgebra,
      operatorTrace (ρ * π a) = inner ℂ xi ((a : H →L[ℂ] H) xi))
    (X : K →L[ℂ] K) (hX : X * ρ = ρ * X) :
    InStateCentralizer M xi (π.symm X : H →L[ℂ] H) := by
  sorry

theorem no_traceClass_representation_of_scalar_modular_fixed {H : Type w}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : StandardModularData H)
    (hfix : ∀ ψ : H, (∀ t : ℝ, S.D.unitary t ψ = ψ) → ∃ c : ℂ, ψ = c • S.xi)
    (hnonscalar : ∃ a : H →L[ℂ] H, a ∈ S.M ∧ ∀ c : ℂ, a ≠ c • (1 : H →L[ℂ] H))
    (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (ρ : K →L[ℂ] K) (hρ : PhysProof.Analysis.IsTraceClass ρ)
    (π : S.M.toStarSubalgebra ≃⋆ₐ[ℂ] (K →L[ℂ] K)) :
    ¬ ∀ a : S.M.toStarSubalgebra,
        operatorTrace (ρ * π a) = inner ℂ S.xi ((a : H →L[ℂ] H) S.xi) := by
  sorry

theorem wedge_noncommuting_witness (m : ℝ) (hm : 0 < m) :
    ∃ a b : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
      a ∈ wedgeVN m hm ∧ b ∈ wedgeVN m hm ∧
      inner ℂ (vacuum (OneParticleSpace m hm))
        ((a * b) (vacuum (OneParticleSpace m hm))) ≠
      inner ℂ (vacuum (OneParticleSpace m hm))
        ((b * a) (vacuum (OneParticleSpace m hm))) ∧
      a * b ≠ b * a := by
  sorry

theorem wedge_exists_nonscalar (m : ℝ) (hm : 0 < m) :
    ∃ a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
      a ∈ wedgeVN m hm ∧
      ∀ c : ℂ, a ≠ c • (1 : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) := by
  sorry

theorem wedge_no_traceClass_representation (m : ℝ) (hm : 0 < m)
    (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (ρ : K →L[ℂ] K) (hρ : PhysProof.Analysis.IsTraceClass ρ)
    (π : (wedgeVN m hm).toStarSubalgebra ≃⋆ₐ[ℂ] (K →L[ℂ] K)) :
    ¬ ∀ a : (wedgeVN m hm).toStarSubalgebra,
        operatorTrace (ρ * π a) =
          inner ℂ (vacuum (OneParticleSpace m hm))
            ((a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
              (vacuum (OneParticleSpace m hm))) := by
  sorry

theorem wedge_no_positive_trace_representation (m : ℝ) (hm : 0 < m)
    (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {ι : Type v} (e : HilbertBasis ι ℂ K)
    (ρ : K →L[ℂ] K) (hρ : 0 ≤ ρ)
    (π : (wedgeVN m hm).toStarSubalgebra ≃⋆ₐ[ℂ] (K →L[ℂ] K)) :
    ¬ ∀ a : (wedgeVN m hm).toStarSubalgebra,
        HasSum (fun i => inner ℂ (e i) ((ρ * π a) (e i)))
          (inner ℂ (vacuum (OneParticleSpace m hm))
            ((a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
              (vacuum (OneParticleSpace m hm)))) := by
  sorry

theorem freeScalar_wedge_no_density_matrix (m : ℝ) (hm : 0 < m) :
    ¬ ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
        (_ : CompleteSpace K) (ρ : DensityOperatorOn K)
        (π : (wedgeVN m hm).toStarSubalgebra ≃⋆ₐ[ℂ] (K →L[ℂ] K)),
        ∀ a : (wedgeVN m hm).toStarSubalgebra,
          inner ℂ (vacuum (OneParticleSpace m hm))
            ((a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
              (vacuum (OneParticleSpace m hm))) =
            operatorTrace (ρ.op * π a) := by
  sorry

theorem wedge_no_spectral_mixture_representation (m : ℝ) (hm : 0 < m)
    (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {κ : Type v} (u : HilbertBasis κ ℂ K) (lam : κ → ℝ)
    (π : (wedgeVN m hm).toStarSubalgebra ≃⋆ₐ[ℂ] (K →L[ℂ] K)) :
    ¬ ∀ a : (wedgeVN m hm).toStarSubalgebra,
        HasSum (fun k => (lam k : ℂ) * inner ℂ (u k) (π a (u k)))
          (inner ℂ (vacuum (OneParticleSpace m hm))
            ((a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
              (vacuum (OneParticleSpace m hm)))) := by
  sorry

theorem wedge_no_finiteDim_trace_representation (m : ℝ) (hm : 0 < m)
    (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K]
    (ρ : K →L[ℂ] K)
    (π : (wedgeVN m hm).toStarSubalgebra ≃⋆ₐ[ℂ] (K →L[ℂ] K)) :
    ¬ ∀ a : (wedgeVN m hm).toStarSubalgebra,
        LinearMap.trace ℂ K ((ρ * π a).toLinearMap) =
          inner ℂ (vacuum (OneParticleSpace m hm))
            ((a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
              (vacuum (OneParticleSpace m hm))) := by
  sorry

theorem wedge_no_separable_countablyAdditive_effect_representation (m : ℝ) (hm : 0 < m)
    (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K]
    (π : (wedgeVN m hm).toStarSubalgebra ≃⋆ₐ[ℂ] (K →L[ℂ] K))
    (μ : PhysProof.ItFromBit.OpEffectMeasure K)
    (hμ : ∀ E : PhysProof.ItFromBit.OpEffect K,
      (μ.toFun E : ℂ) =
        inner ℂ (vacuum (OneParticleSpace m hm))
          (((π.symm E.val : (wedgeVN m hm).toStarSubalgebra) :
            ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
            (vacuum (OneParticleSpace m hm)))) :
    ¬ PhysProof.ItFromBit.IsCountablyAdditive μ := by
  sorry

end Part3TraceAndNoDensityMatrix

section WitnessesAndControls

theorem twoLevelModularData_has_density_matrix :
    ∃ (ρ : DensityOperatorOn (EuclideanSpace ℂ (Fin 2)))
      (π : twoLevelModularData.M.toStarSubalgebra ≃⋆ₐ[ℂ]
        (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))),
      ∀ a : twoLevelModularData.M.toStarSubalgebra,
        inner ℂ twoLevelModularData.xi
          ((a : HS (Fin 2) →L[ℂ] HS (Fin 2)) twoLevelModularData.xi) =
          operatorTrace (ρ.op * π a) := by
  sorry

theorem twoLevelModularData_centralizer_witness :
    ∃ a b : HS (Fin 2) →L[ℂ] HS (Fin 2),
      InStateCentralizer twoLevelModularData.M twoLevelModularData.xi a ∧
      (∀ c : ℂ, a ≠ c • (1 : HS (Fin 2) →L[ℂ] HS (Fin 2))) ∧
      (∀ t : ℝ, twoLevelModularData.D.unitary t (a twoLevelModularData.xi) =
        a twoLevelModularData.xi) ∧
      b ∈ twoLevelModularData.M ∧
      ¬ InStateCentralizer twoLevelModularData.M twoLevelModularData.xi b ∧
      twoLevelModularData.D.unitary 1 (b twoLevelModularData.xi) ≠
        b twoLevelModularData.xi := by
  sorry

theorem wedge_boost_vacuum_vs_oneParticle_control (m : ℝ) (hm : 0 < m) :
    (∀ s : ℝ, poincare m hm (0, xBoost s) (vacuum (OneParticleSpace m hm)) =
      vacuum (OneParticleSpace m hm)) ∧
    ∃ ψ : ScalarFockSpace m hm,
      ψ ≠ 0 ∧
      (∀ c : ℂ, ψ ≠ c • vacuum (OneParticleSpace m hm)) ∧
      ∃ s : ℝ, poincare m hm (0, xBoost s) ψ ≠ ψ := by
  sorry

end WitnessesAndControls

assert_pure_kernel InStateCentralizer
assert_pure_kernel InTomitaAdjointGraph
assert_pure_kernel canonicalHilbertIndex
assert_pure_kernel canonicalHilbertBasis
assert_pure_kernel operatorTrace
assert_pure_kernel DensityOperatorOn

end

end PhysProof.Physics.QFT.FreeField.FreeScalarWedgeNoDensityMatrix
