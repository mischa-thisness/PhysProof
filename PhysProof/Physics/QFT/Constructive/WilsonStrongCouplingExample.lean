import PhysProof.Physics.QFT.Constructive.WilsonStrongCouplingDecay
import PhysProof.Physics.QFT.Constructive.WilsonTorusNondegenerate

/-! An actual four-dimensional strong-coupling example — The normalized SU(2) traces of two full plaquettes on the side-four periodic four-dimensional lattice are local. -/

noncomputable section

namespace PhysProof.WilsonStrongCouplingExample

open MeasureTheory ProbabilityTheory WilsonConfiguration WilsonGibbs ActivatedPlaquette
open WilsonPlaquetteGraph WilsonActivatedConnectivity WilsonActivatedConnectionBound
open WilsonCovarianceComparison WilsonTorusGauge WilsonTorusNondegenerate
open WilsonStrongCouplingDecay LatticeRectangle

set_option maxRecDepth 16384 in
theorem four_separated_one :
    SeparatedAt (plaqEdges fourOriginSquare) (plaqEdges fourDisplacedSquare) 1 := by
  intro p hp r hr
  have hpr : p ≠ r := by
    intro h
    subst r
    exact Finset.disjoint_left.mp four_square_touching_disjoint hp hr
  exact Order.one_le_iff_pos.mpr ((plaqGraph 4 4).edist_pos_of_ne hpr)

theorem four_covariance_le_one_fifth :
    |covariance fourOriginObservable fourDisplacedObservable
      (wilsonGibbs (torusPlaquettes 4 4) (1 / 320))| ≤ 1 / 5 := by
  let q := activationBound (2 * (1 / 320 : ℝ))
  have hq0 : 0 ≤ q := activationBound_nonneg (by norm_num)
  have hq : q ≤ 1 / 80 := by
    dsimp [q]
    exact (activationBound_le_two_mul _).trans (by norm_num)
  have hden : 0 < 1 - 20 * q := by linarith
  have h := abs_covariance_four_geometric (N := 2)
    (plaqEdges fourOriginSquare) (plaqEdges fourDisplacedSquare)
    four_square_supports_disjoint 1 four_separated_one (K := 4)
    four_square_supports_card.1.le (by norm_num : (0 : ℝ) ≤ 1 / 320) (by norm_num)
    continuous_fourOriginObservable.measurable continuous_fourDisplacedObservable.measurable
    fourOriginObservable_dependsOn fourDisplacedObservable_dependsOn
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1)
    abs_fourOriginObservable_le_one abs_fourDisplacedObservable_le_one
  apply h.trans
  change 1 * 1 * (12 * (4 : ℝ) * q / (1 - 20 * q)) * (20 * q) ^ 1 ≤ 1 / 5
  rw [pow_one]
  have he : 1 * 1 * (12 * (4 : ℝ) * q / (1 - 20 * q)) * (20 * q) =
      960 * q ^ 2 / (1 - 20 * q) := by ring
  rw [he, div_le_iff₀ hden]
  have hq2 : q * q ≤ (1 / 80 : ℝ) * (1 / 80) := mul_self_le_mul_self hq0 hq
  nlinarith

theorem four_m2_witness :
    (0 : ℝ) < 1 / 320 ∧
    (plaqEdges fourOriginSquare).card = 4 ∧
    (plaqEdges fourDisplacedSquare).card = 4 ∧
    Disjoint (plaqEdges fourOriginSquare) (plaqEdges fourDisplacedSquare) ∧
    SeparatedAt (plaqEdges fourOriginSquare) (plaqEdges fourDisplacedSquare) 1 ∧
    Continuous fourOriginObservable ∧ Continuous fourDisplacedObservable ∧
    DependsOn fourOriginObservable (plaqEdges fourOriginSquare : Set (Edge 4 4)) ∧
    DependsOn fourDisplacedObservable (plaqEdges fourDisplacedSquare : Set (Edge 4 4)) ∧
    (∀ U, |fourOriginObservable U| ≤ 1) ∧
    (∀ U, |fourDisplacedObservable U| ≤ 1) ∧
    (∀ g U, fourOriginObservable (siteGauge g U) = fourOriginObservable U) ∧
    (∀ g U, fourDisplacedObservable (siteGauge g U) = fourDisplacedObservable U) ∧
    0 < variance fourOriginObservable (wilsonGibbs (torusPlaquettes 4 4) (1 / 320)) ∧
    0 < variance fourDisplacedObservable (wilsonGibbs (torusPlaquettes 4 4) (1 / 320)) ∧
    |covariance fourOriginObservable fourDisplacedObservable
      (wilsonGibbs (torusPlaquettes 4 4) (1 / 320))| ≤ 1 / 5 := by
  exact ⟨by norm_num, four_square_supports_card.1, four_square_supports_card.2,
    four_square_supports_disjoint, four_separated_one, continuous_fourOriginObservable,
    continuous_fourDisplacedObservable, fourOriginObservable_dependsOn,
    fourDisplacedObservable_dependsOn, abs_fourOriginObservable_le_one,
    abs_fourDisplacedObservable_le_one, fourOriginObservable_siteGauge,
    fourDisplacedObservable_siteGauge, fourOriginObservable_variance_pos _,
    fourDisplacedObservable_variance_pos _, four_covariance_le_one_fifth⟩

theorem four_zero_coupling_control :
    0 < variance fourOriginObservable (wilsonGibbs (torusPlaquettes 4 4) 0) ∧
    0 < variance fourDisplacedObservable (wilsonGibbs (torusPlaquettes 4 4) 0) ∧
    covariance fourOriginObservable fourDisplacedObservable
      (wilsonGibbs (torusPlaquettes 4 4) 0) = 0 := by
  refine ⟨fourOriginObservable_variance_pos 0, fourDisplacedObservable_variance_pos 0, ?_⟩
  exact covariance_zero_coupling _ _ four_square_supports_disjoint
    continuous_fourOriginObservable.measurable continuous_fourDisplacedObservable.measurable
    fourOriginObservable_dependsOn fourDisplacedObservable_dependsOn
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1)
    abs_fourOriginObservable_le_one abs_fourDisplacedObservable_le_one

theorem four_overlap_control :
    0 < covariance fourOriginObservable fourOriginObservable
      (wilsonGibbs (torusPlaquettes 4 4) 0) := by
  rw [covariance_self continuous_fourOriginObservable.measurable.aemeasurable]
  exact fourOriginObservable_variance_pos 0

theorem m2_four_uniform (K : ℕ) :
    ∃ C a β₀ : ℝ, C = 3 * K / 5 ∧ a = Real.log 2 ∧ β₀ = 1 / 160 ∧
      0 ≤ C ∧ 0 < a ∧ 0 < β₀ ∧
      ∀ (N L : ℕ) [NeZero L] (S T : Finset (Edge 4 L)) (m : ℕ) (β : ℝ)
        (F G : ConfigSpace N (Edge 4 L) → ℝ) (MF MG : ℝ),
        Disjoint S T → SeparatedAt S T m → S.card ≤ K → 0 ≤ β → β ≤ β₀ →
        Measurable F → Measurable G → DependsOn F (S : Set _) → DependsOn G (T : Set _) →
        0 ≤ MF → 0 ≤ MG → (∀ U, |F U| ≤ MF) → (∀ U, |G U| ≤ MG) →
        |covariance F G (wilsonGibbs (torusPlaquettes 4 L) β)| ≤
          MF * MG * C * Real.exp (-a * (m : ℝ)) := by
  refine ⟨3 * K / 5, Real.log 2, 1 / 160, rfl, rfl, rfl,
    by positivity, log_two_pos, by norm_num, ?_⟩
  intro N L _ S T m β F G MF MG hST hsep hK hβ hsmall hF hG hFS hGT hMF hMG hFb hGb
  exact abs_covariance_four_uniform S T hST m hsep hK hβ hsmall
    hF hG hFS hGT hMF hMG hFb hGb

example : (0 : ℝ) < 1 / 320 ∧ (1 / 320 : ℝ) ≤ 1 / 160 := by norm_num
example : SeparatedAt (plaqEdges fourOriginSquare) (plaqEdges fourDisplacedSquare) 1 :=
  four_separated_one
example : ¬ covariance fourOriginObservable fourOriginObservable
    (wilsonGibbs (torusPlaquettes 4 4) 0) = 0 := ne_of_gt four_overlap_control

assert_no_sorry four_covariance_le_one_fifth
assert_no_sorry four_m2_witness
assert_no_sorry m2_four_uniform
assert_pure_kernel four_separated_one
assert_pure_kernel four_covariance_le_one_fifth
assert_pure_kernel four_m2_witness
assert_pure_kernel four_zero_coupling_control
assert_pure_kernel four_overlap_control
assert_pure_kernel m2_four_uniform

end PhysProof.WilsonStrongCouplingExample
