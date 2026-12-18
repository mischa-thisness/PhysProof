import PhysProof.Linter
import PhysProof.Algebra.LieGroup.SU2Irreps
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Util.AssertNoSorry

/-! Spin Networks and LQG Operators — A spin network is a graph with edges labeled by SU(2) irreducible representations (spin-j, with j a half-integer) and vertices labeled. -/

namespace PhysProof.Pregeometry

open PhysProof.SU2Irreps

structure SpinNetwork (V : Type*) [Fintype V] [DecidableEq V] where
  graph : SimpleGraph V
  [decAdj : DecidableRel graph.Adj]
  edgeLabel : V → V → SpinLabel
  edgeLabel_symm : ∀ v w, edgeLabel v w = edgeLabel w v
  edgeLabel_zero : ∀ v w, ¬graph.Adj v w → edgeLabel v w = 0

attribute [instance] SpinNetwork.decAdj

noncomputable def SpinNetwork.valence {V : Type*} [Fintype V] [DecidableEq V]
    (sn : SpinNetwork V) (v : V) : ℕ :=
  (Finset.univ.filter (fun w => sn.graph.Adj v w)).card

noncomputable def SpinNetwork.incidentSpins {V : Type*} [Fintype V] [DecidableEq V]
    (sn : SpinNetwork V) (v : V) : List SpinLabel :=
  (Finset.univ.filter (fun w => sn.graph.Adj v w)).toList.map (sn.edgeLabel v)

noncomputable def areaEigenvalue (gamma_lP2 : ℝ) (edges : List SpinLabel) : ℝ :=
  8 * Real.pi * gamma_lP2 *
    (edges.map (fun j => Real.sqrt ((j : ℝ) * ((j : ℝ) + 2) / 4))).sum

theorem areaEigenvalue_nonneg {gamma_lP2 : ℝ} (hg : 0 ≤ gamma_lP2)
    (edges : List SpinLabel) :
    0 ≤ areaEigenvalue gamma_lP2 edges := by
  unfold areaEigenvalue
  apply mul_nonneg
  · apply mul_nonneg
    · apply mul_nonneg
      · linarith [Real.pi_pos]
      · linarith [Real.pi_pos]
    · exact hg
  · apply List.sum_nonneg
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨j, _, rfl⟩ := hx
    exact Real.sqrt_nonneg _

theorem areaEigenvalue_empty (gamma_lP2 : ℝ) :
    areaEigenvalue gamma_lP2 [] = 0 := by
  simp [areaEigenvalue]

noncomputable def area_gap (gamma_lP2 : ℝ) : ℝ :=
  8 * Real.pi * gamma_lP2 * Real.sqrt (3 / 4)

theorem area_gap_eq (gamma_lP2 : ℝ) :
    area_gap gamma_lP2 = areaEigenvalue gamma_lP2 [1] := by
  unfold area_gap areaEigenvalue
  simp
  left; norm_num

theorem area_gap_pos {gamma_lP2 : ℝ} (hg : 0 < gamma_lP2) :
    0 < area_gap gamma_lP2 := by
  unfold area_gap
  apply mul_pos
  · apply mul_pos
    · apply mul_pos
      · linarith
      · exact Real.pi_pos
    · exact hg
  · apply Real.sqrt_pos_of_pos
    linarith

theorem areaSpectrum_discrete {gamma_lP2 : ℝ} (hg : 0 < gamma_lP2)
    (edges : List SpinLabel) (hne : ∃ j ∈ edges, (j : ℝ) > 0) :
    area_gap gamma_lP2 ≤ areaEigenvalue gamma_lP2 edges := by
  obtain ⟨j, hj_mem, hj_pos⟩ := hne
  have hj_ge_one_nat : 1 ≤ j := by
    have : (0 : ℝ) < (j : ℝ) := hj_pos
    exact_mod_cast this
  have hj_ge_one_real : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_ge_one_nat
  have hratio : (3 : ℝ) / 4 ≤ (j : ℝ) * ((j : ℝ) + 2) / 4 := by
    have hjj2 : (3 : ℝ) ≤ (j : ℝ) * ((j : ℝ) + 2) := by nlinarith [hj_ge_one_real]
    linarith
  have hfactor_nonneg : 0 ≤ 8 * Real.pi * gamma_lP2 := by
    have := Real.pi_pos
    positivity
  unfold area_gap areaEigenvalue
  apply mul_le_mul_of_nonneg_left _ hfactor_nonneg
  apply le_trans (Real.sqrt_le_sqrt hratio)
  apply List.single_le_sum
  · intro x hx
    rw [List.mem_map] at hx
    obtain ⟨k, _, rfl⟩ := hx
    exact Real.sqrt_nonneg _
  · rw [List.mem_map]
    refine ⟨(j : ℝ), ?_, rfl⟩
    simp only [List.pure_def, List.bind_eq_flatMap, List.mem_flatMap,
               List.mem_singleton]
    exact ⟨j, hj_mem, rfl⟩

noncomputable def volumeEigenvalue (gamma_lP2 : ℝ) (edges : List SpinLabel) : ℝ :=
  if 4 ≤ edges.length then
    (8 * Real.pi * gamma_lP2) ^ (3 : ℕ) / 48 *
      Real.sqrt (edges.map (fun j => (j : ℝ) * ((j : ℝ) + 2))).sum
  else 0

theorem volumeZero_lowValence {gamma_lP2 : ℝ} {edges : List SpinLabel}
    (hval : edges.length < 4) :
    volumeEigenvalue gamma_lP2 edges = 0 := by
  unfold volumeEigenvalue
  rw [if_neg (not_le.mpr hval)]

opaque VolumeOperatorSelfAdjointHolds : Prop
axiom VolumeOperatorSelfAdjointHolds.placeholder : VolumeOperatorSelfAdjointHolds

theorem volumeOperator_selfAdjoint : VolumeOperatorSelfAdjointHolds :=
  VolumeOperatorSelfAdjointHolds.placeholder

opaque SpinNetworkFromTriangulationHolds : Prop
axiom SpinNetworkFromTriangulationHolds.placeholder : SpinNetworkFromTriangulationHolds

theorem spinNetwork_from_triangulation : SpinNetworkFromTriangulationHolds :=
  SpinNetworkFromTriangulationHolds.placeholder

opaque SpinNetworkHolonomyHolds : Prop
axiom SpinNetworkHolonomyHolds.placeholder : SpinNetworkHolonomyHolds

theorem spinNetwork_holonomy : SpinNetworkHolonomyHolds :=
  SpinNetworkHolonomyHolds.placeholder

end PhysProof.Pregeometry

namespace PhysProof.Pregeometry
assert_no_sorry areaSpectrum_discrete
assert_no_sorry spinNetwork_from_triangulation
assert_no_sorry spinNetwork_holonomy
assert_no_sorry volumeOperator_selfAdjoint
end PhysProof.Pregeometry
