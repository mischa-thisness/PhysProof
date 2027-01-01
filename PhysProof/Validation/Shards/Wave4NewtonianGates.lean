module

public meta import PhysProof.Linter
public meta import PhysProof.Axioms.LiveAxiomInventory
public meta import PhysProof.Util.AssertPureKernel
public meta import PhysProof.Util.HeadlineScope
public meta import PhysProof.Util.PhysTagAttribute
public meta import PhysProof.Util.ProbePremises
public meta import PhysProof.Util.SorryCarriers
import all PhysProof.Foundations.AlgorithmicInfo.KraftBookBridge
import all PhysProof.Foundations.AlgorithmicInfo.NewtonianGravityHaltingBridge
import all PhysProof.Foundations.Pregeometry.DiscreteCurvatureOrbitBridge
import all PhysProof.Physics.Classical.Symplectic.ThreeBodySymplecticApproximationBridge
import all PhysProof.Physics.Gravity.NewtonianEscapeThresholdsBridge
import all PhysProof.Physics.Gravity.SixBodyGravitationalEntanglementBridge

/-! Sharded Wave 4 Newtonian Verification Root — Gates for Dec 31 OAIMath bridges. -/

set_option linter.style.longLine false

namespace PhysProof.Validation.Shards.Wave4Newtonian

headline_scope PhysProof.Gravity.SixBodyGravitationalEntanglement.six_body_gravitational_entanglement_divergence
  (pillar := "gravity-holography")
  (source := "OpenAI (Dec 2026): 6 3D G=1 mass-1/6: exists Schrodinger U with product launch; if unit pure states have scaled stdGaussian Husimi limit, nontrivial-cut entropy diverges on compact J off 0 as h->0+.")
  (grade := whole)
  (not_verified := "Mixed states (pure states only) and explicit divergence rate in h -> 0+.")
  (axioms := [])

headline_scope PhysProof.Gravity.SixBodyGravitationalEntanglement.semiclassical_newtonian_escape_limit
  (pillar := "gravity-holography")
  (source := "OpenAI Math (Dec 2026): if n>=2 d=2,3 masses>0 (G=1), exists Schrodinger U: if normalized Husimi->mu<<vol and t>0, lim_h detect=classical->survival (vs lim_r=1); if vol<<mu, survival!=1 iff n>=6.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.AlgorithmicInfo.NewtonianGravityHalting.newtonian_gravity_gaussian_halting_probability
  (pillar := "compute-info-silicon")
  (source := "OpenAI Math (Dec 2026): if n>=6 d=2,3 masses 1/n (G=1) & i.i.d. stdGaussian starts, for each t=1 pos/vel coord (v2-log-log decoded), some universal prefix machine matches [0,1] survival/output probs.")
  (grade := whole)
  (not_verified := "Arbitrary decoders beyond v2(log2 log2 floor |x|) and a single prefix machine shared across all coordinates.")
  (axioms := [])

headline_scope PhysProof.Gravity.NewtonianEscapeThresholds.newtonian_sharp_escape_thresholds
  (pillar := "classical-pde")
  (source := "OpenAI Math (Dec 2026): if d=2,3 masses>0 (G=1): a.e. global flow (2<=n<=5), pos-vol finite-time escape (n>=6), a.e. mean asymptotic velocity (2<=n<=4), pos-vol superhyperbolic growth (n>=5).")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.Symplectic.ThreeBodyApproximation.three_body_symplectic_return_approximation
  (pillar := "classical-pde")
  (source := "OpenAI Dec 2026: if d=2,3 h<0, 3 monotone m>0, finite C^inf symp embeddings (disjoint compact convex sets/images), eps,delta>0, compact K: exists return R (0<j<delta,K<=cut), n>0: R^n C^k-eps-close.")
  (grade := whole)
  (not_verified := "First-return property, collision-free flight (isolated Moser binary collisions allowed; azimuthal return), and c=1 section scale (c>0 allowed; G=1).")
  (axioms := [])

headline_scope PhysProof.Pregeometry.DiscreteCurvature.positive_curvature_triangulation_finite_orbit
  (pillar := "gravity-holography")
  (source := "OpenAI Math (Dec 2026): if dart maps (r,s) obey r^[10]=id, s involutive, (r o s)^[3]=id, and every edge has an endpoint fixing darts under r^[5] (valence div 5), connected orbits are finite.")
  (grade := whole)
  (axioms := [])

assert_headline_scope_count 6

/--
info:
-/
#guard_msgs (whitespace := lax) in
#headline_scope_flags

add_to_phys_tag "PP-0551" "6-body grav entanglement" PhysProof.Gravity.SixBodyGravitationalEntanglement.six_body_gravitational_entanglement_divergence
add_to_phys_tier kernel_pure "gravity-holography" PhysProof.Gravity.SixBodyGravitationalEntanglement.six_body_gravitational_entanglement_divergence
add_to_lit_ref BIB "OpenAIMath2026" "6-body entanglement div" PhysProof.Gravity.SixBodyGravitationalEntanglement.six_body_gravitational_entanglement_divergence

add_to_phys_tag "PP-0552" "Semiclassical escape" PhysProof.Gravity.SixBodyGravitationalEntanglement.semiclassical_newtonian_escape_limit
add_to_phys_tier kernel_pure "gravity-holography" PhysProof.Gravity.SixBodyGravitationalEntanglement.semiclassical_newtonian_escape_limit
add_to_lit_ref BIB "OpenAIMath2026" "Semiclassical escape" PhysProof.Gravity.SixBodyGravitationalEntanglement.semiclassical_newtonian_escape_limit

add_to_phys_tag "PP-0553" "Gravity halting prob" PhysProof.AlgorithmicInfo.NewtonianGravityHalting.newtonian_gravity_gaussian_halting_probability
add_to_phys_tier kernel_pure "compute-info-silicon" PhysProof.AlgorithmicInfo.NewtonianGravityHalting.newtonian_gravity_gaussian_halting_probability
add_to_lit_ref BIB "OpenAIMath2026" "Newtonian halting prob" PhysProof.AlgorithmicInfo.NewtonianGravityHalting.newtonian_gravity_gaussian_halting_probability

add_to_phys_tag "PP-0554" "Newtonian escape thresh" PhysProof.Gravity.NewtonianEscapeThresholds.newtonian_sharp_escape_thresholds
add_to_phys_tier kernel_pure "classical-pde" PhysProof.Gravity.NewtonianEscapeThresholds.newtonian_sharp_escape_thresholds
add_to_lit_ref BIB "OpenAIMath2026" "Sharp 4-5/5-6 thresholds" PhysProof.Gravity.NewtonianEscapeThresholds.newtonian_sharp_escape_thresholds

add_to_phys_tag "PP-0555" "3-body symp approx" PhysProof.Symplectic.ThreeBodyApproximation.three_body_symplectic_return_approximation
add_to_phys_tier kernel_pure "classical-pde" PhysProof.Symplectic.ThreeBodyApproximation.three_body_symplectic_return_approximation
add_to_lit_ref BIB "OpenAIMath2026" "3-body symp return map" PhysProof.Symplectic.ThreeBodyApproximation.three_body_symplectic_return_approximation

add_to_phys_tag "PP-0556" "Discrete curv fin orbit" PhysProof.Pregeometry.DiscreteCurvature.positive_curvature_triangulation_finite_orbit
add_to_phys_tier kernel_pure "gravity-holography" PhysProof.Pregeometry.DiscreteCurvature.positive_curvature_triangulation_finite_orbit
add_to_lit_ref BIB "OpenAIMath2026" "No-adj non-div-5 orbits" PhysProof.Pregeometry.DiscreteCurvature.positive_curvature_triangulation_finite_orbit

assert_phys_tags_unique
verify_all_phys_tier_kernel_pure

assert_pure_kernel PhysProof.Gravity.SixBodyGravitationalEntanglement.six_body_gravitational_entanglement_divergence
assert_pure_kernel PhysProof.Gravity.SixBodyGravitationalEntanglement.semiclassical_newtonian_escape_limit
assert_pure_kernel PhysProof.AlgorithmicInfo.NewtonianGravityHalting.newtonian_gravity_gaussian_halting_probability
assert_pure_kernel PhysProof.Gravity.NewtonianEscapeThresholds.newtonian_five_body_almost_everywhere_complete
assert_pure_kernel PhysProof.Gravity.NewtonianEscapeThresholds.newtonian_six_body_positive_volume_escape
assert_pure_kernel PhysProof.Gravity.NewtonianEscapeThresholds.newtonian_four_body_almost_everywhere_asymptotic_velocity
assert_pure_kernel PhysProof.Gravity.NewtonianEscapeThresholds.newtonian_five_body_positive_volume_superhyperbolic
assert_pure_kernel PhysProof.Gravity.NewtonianEscapeThresholds.newtonian_sharp_escape_thresholds
assert_pure_kernel PhysProof.Symplectic.ThreeBodyApproximation.three_body_symplectic_return_approximation
assert_pure_kernel PhysProof.Pregeometry.DiscreteCurvature.positive_curvature_triangulation_finite_orbit
assert_pure_kernel PhysProof.Pregeometry.DiscreteCurvature.positive_curvature_triangulation_nonvacuous
assert_pure_kernel PhysProof.AlgorithmicInfo.KraftBook.kraftBook_combinators_sound
assert_pure_kernel PhysProof.AlgorithmicInfo.KraftBook.kraftBook_branch_sound
assert_pure_kernel PhysProof.AlgorithmicInfo.KraftBook.kraftBook_table_sound

assert_premises_not_refutable PhysProof.Gravity.SixBodyGravitationalEntanglement.six_body_gravitational_entanglement_divergence
assert_premises_not_refutable PhysProof.Gravity.SixBodyGravitationalEntanglement.semiclassical_newtonian_escape_limit
assert_premises_not_refutable PhysProof.AlgorithmicInfo.NewtonianGravityHalting.newtonian_gravity_gaussian_halting_probability
assert_premises_not_refutable PhysProof.Gravity.NewtonianEscapeThresholds.newtonian_sharp_escape_thresholds
assert_premises_not_refutable PhysProof.Symplectic.ThreeBodyApproximation.three_body_symplectic_return_approximation
assert_premises_not_refutable PhysProof.Pregeometry.DiscreteCurvature.positive_curvature_triangulation_finite_orbit

assert_imported_axioms_in_live_inventory
assert_vendored_axiom_inventory_matches_env
assert_vendored_openai_pi_exponent_zero_sorry
assert_shard_zero_native_axioms
assert_shard_nolint_and_underscore_hyps_confined

section PremiseWitnesses

noncomputable section

open Set Filter Metric
open scoped Topology ContDiff

def threeBodyWitnessMass : OAI.MathematicalPhysics.ThreeBody.Triple.M :=
  fun i => (i.val : ℝ) + 1

theorem threeBodyWitnessMass_pos :
    OAI.MathematicalPhysics.ThreeBody.Mass.Pos threeBodyWitnessMass := by
  intro i
  unfold threeBodyWitnessMass
  positivity

theorem threeBodyWitnessMass_nontrivial :
    Monotone threeBodyWitnessMass ∧
      threeBodyWitnessMass 0 < threeBodyWitnessMass 2 := by
  refine ⟨fun i j hij => ?_, ?_⟩
  · unfold threeBodyWitnessMass
    have h : (i.val : ℝ) ≤ (j.val : ℝ) := Nat.cast_le.mpr hij
    linarith
  · unfold threeBodyWitnessMass
    norm_num

def threeBodyPatchCenter (i : Fin 2) : OAI.MathematicalPhysics.ThreeBody.Two.PC 2 :=
  (fun _ => if i = 0 then (0 : ℝ) else 10, fun _ => 0)

def threeBodyPatchShift (i : Fin 2) : OAI.MathematicalPhysics.ThreeBody.Two.PC 2 :=
  (fun _ => if i = 0 then (20 : ℝ) else 40, fun _ => 0)

def threeBodyPatchDom (i : Fin 2) : Set (OAI.MathematicalPhysics.ThreeBody.Two.PC 2) :=
  Metric.closedBall (threeBodyPatchCenter i) 1

def threeBodyPatchMap (i : Fin 2) (z : OAI.MathematicalPhysics.ThreeBody.Two.PC 2) :
    OAI.MathematicalPhysics.ThreeBody.Two.PC 2 :=
  z + threeBodyPatchShift i

private theorem threeBodyPatch_fderiv (i : Fin 2) (x : OAI.MathematicalPhysics.ThreeBody.Two.PC 2) :
    fderiv ℝ (threeBodyPatchMap i) x =
      ContinuousLinearMap.id ℝ (OAI.MathematicalPhysics.ThreeBody.Two.PC 2) :=
  ((hasFDerivAt_id x).add_const (threeBodyPatchShift i)).fderiv

theorem threeBodyWitnessPatches :
    OAI.MathematicalPhysics.ThreeBody.Symp.Patches
      (OAI.MathematicalPhysics.ThreeBody.Two.std 2)
      threeBodyPatchDom threeBodyPatchMap := by
  refine ⟨fun i => ⟨isCompact_closedBall _ _, convex_closedBall _ _, ?_, ?_, ?_⟩, ?_⟩
  · exact Filter.Eventually.of_forall fun x =>
      (contDiff_id.add contDiff_const).contDiffAt
  · intro x _ y _ hxy
    exact add_right_cancel hxy
  · exact Filter.Eventually.of_forall fun x u v => by
      rw [threeBodyPatch_fderiv]
      rfl
  · intro i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have hx' : |x.1 0 - (if i = 0 then (0 : ℝ) else 10)| ≤ 1 := by
      have h1 : dist x.1 (threeBodyPatchCenter i).1 ≤ 1 :=
        (le_max_left _ _).trans (Metric.mem_closedBall.mp hx)
      have h2 := dist_le_pi_dist x.1 (threeBodyPatchCenter i).1 0
      simpa [Real.dist_eq, threeBodyPatchCenter] using h2.trans h1
    have hy' : |y.1 0 - (if j = 0 then (0 : ℝ) else 10)| ≤ 1 := by
      have h1 : dist y.1 (threeBodyPatchCenter j).1 ≤ 1 :=
        (le_max_left _ _).trans (Metric.mem_closedBall.mp hy)
      have h2 := dist_le_pi_dist y.1 (threeBodyPatchCenter j).1 0
      simpa [Real.dist_eq, threeBodyPatchCenter] using h2.trans h1
    have heq : y.1 0 + (if j = 0 then (20 : ℝ) else 40) =
        x.1 0 + (if i = 0 then (20 : ℝ) else 40) := by
      simpa [threeBodyPatchMap, threeBodyPatchShift] using congrFun (congrArg Prod.fst hxy) 0
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, Fin.mk_one, one_ne_zero] at hx' hy' heq
      rw [abs_le] at hx' hy'
      linarith
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, Fin.mk_one, one_ne_zero] at hx' hy' heq
      rw [abs_le] at hx' hy'
      linarith
    · exact hij rfl

theorem threeBodyWitnessPatches_nontrivial :
    (Pairwise fun a b => Disjoint (threeBodyPatchDom a) (threeBodyPatchDom b)) ∧
      threeBodyPatchMap 0 ≠ id ∧ threeBodyPatchMap 1 ≠ id := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro x hx hy
    have hx' : |x.1 0 - (if i = 0 then (0 : ℝ) else 10)| ≤ 1 := by
      have h1 : dist x.1 (threeBodyPatchCenter i).1 ≤ 1 :=
        (le_max_left _ _).trans (Metric.mem_closedBall.mp hx)
      have h2 := dist_le_pi_dist x.1 (threeBodyPatchCenter i).1 0
      simpa [Real.dist_eq, threeBodyPatchCenter] using h2.trans h1
    have hy' : |x.1 0 - (if j = 0 then (0 : ℝ) else 10)| ≤ 1 := by
      have h1 : dist x.1 (threeBodyPatchCenter j).1 ≤ 1 :=
        (le_max_left _ _).trans (Metric.mem_closedBall.mp hy)
      have h2 := dist_le_pi_dist x.1 (threeBodyPatchCenter j).1 0
      simpa [Real.dist_eq, threeBodyPatchCenter] using h2.trans h1
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, Fin.mk_one, one_ne_zero] at hx' hy'
      rw [abs_le] at hx' hy'
      linarith
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, Fin.mk_one, one_ne_zero] at hx' hy'
      rw [abs_le] at hx' hy'
      linarith
    · exact hij rfl
  · intro h
    have h0 := congrFun (congrArg Prod.fst (congrFun h 0)) 0
    simp [threeBodyPatchMap, threeBodyPatchShift] at h0
  · intro h
    have h0 := congrFun (congrArg Prod.fst (congrFun h 0)) 0
    simp [threeBodyPatchMap, threeBodyPatchShift] at h0

def threeBodyWitnessPC : OAI.MathematicalPhysics.ThreeBody.Two.PC 2 :=
  threeBodyPatchCenter 1

theorem threeBodyWitnessPC_nontrivial :
    threeBodyWitnessPC ≠ 0 := by
  intro h
  have h0 := congrFun (congrArg Prod.fst h) 0
  simp [threeBodyWitnessPC, threeBodyPatchCenter] at h0

register_nontrivial_witness
  OAI.MathematicalPhysics.ThreeBody.Triple.M
  PhysProof.Validation.Shards.Wave4Newtonian.threeBodyWitnessMass
  PhysProof.Validation.Shards.Wave4Newtonian.threeBodyWitnessMass_nontrivial
  "distinct monotone positive 3-body mass vector (1, 2, 3)"

register_nontrivial_witness
  OAI.MathematicalPhysics.ThreeBody.Mass.Pos
  PhysProof.Validation.Shards.Wave4Newtonian.threeBodyWitnessMass_pos
  PhysProof.Validation.Shards.Wave4Newtonian.threeBodyWitnessMass_nontrivial
  "distinct monotone positive 3-body masses (1, 2, 3)"

register_nontrivial_witness
  OAI.MathematicalPhysics.ThreeBody.Two.PC
  PhysProof.Validation.Shards.Wave4Newtonian.threeBodyWitnessPC
  PhysProof.Validation.Shards.Wave4Newtonian.threeBodyWitnessPC_nontrivial
  "nonzero phase-space coordinate point in PC 2 (d=2)"

register_nontrivial_witness
  OAI.MathematicalPhysics.ThreeBody.Symp.Patches
  PhysProof.Validation.Shards.Wave4Newtonian.threeBodyWitnessPatches
  PhysProof.Validation.Shards.Wave4Newtonian.threeBodyWitnessPatches_nontrivial
  "two disjoint unit balls translated symplectically to disjoint images in PC 2"

end

end PremiseWitnesses

assert_sorry_thm_carriers_confined to
assert_headline_premises_witnessed

#lint only vacuousDecl sorryInDef barePropField impossibleInstance synTaut checkUnivs universeBumpWitness tierZeroHygiene opaquePropField in PhysProof
#lint only unusedPhysicsHyp in PhysProof

/--
info: 6 headlines probed: 0 refutable, 0 bumped-universe, 4/4 project premise heads witnessed
-/
#guard_msgs (whitespace := lax) in
#probe_headline_premises

end PhysProof.Validation.Shards.Wave4Newtonian
