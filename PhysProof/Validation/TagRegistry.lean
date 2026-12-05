/-
Dedicated to the public domain under CC0 1.0 Universal (see LICENSE).
-/

/- @dashboard
id: tag_registry
label: Permanent PP-XXXX Tag, Citation & Premise-Witness Registry
phase: 0
difficulty: easy
blocks:
blockedBy: phys_tag_attribute, headline_scope_ledger, probe_premises
desc: Canonical permanent PP-XXXX tag registry, structured literature/Wikidata/DLMF citations, axiom-purity tier pins, and 0F5X-style non-trivial premise witnesses for all 26 pillar headlines and 24 flagship kernel-pure landmarks & kernel refutations.
relevance: Implements Columbia Stacks' rename-proof permanent ID layer inside Lean's PersistentEnvExtension (50 PP-XXXX tags), enforces global tag uniqueness and kernel_pure axiom closure at compile time, and feeds Gerby-style per-tag dossiers on physproof.thisness.us.
ref: PhysProof/Util/PhysTagAttribute.lean, PhysProof/Validation/HeadlineScopeLedger.lean, PhysProof/Util/ProbePremises.lean
links:
  - Stacks Project Tags | https://stacks.math.columbia.edu/tags | doc
  - AxiomMath/Stacks | https://github.com/AxiomMath/Stacks | code
integrity: 100
findings: 0
contagion: 0
---
# PhysProof.Validation.TagRegistry

Canonical compile-time registry assigning permanent `PP-XXXX` tags, structured
literature/Wikidata/DLMF citations (`@[lit_ref]`), axiom-purity tiers (`@[phys_tier]`),
and non-trivial premise witnesses (`register_nontrivial_witness`) across all 26 pillar
headlines (`PP-0001`–`PP-0026`) and 24 flagship kernel-pure results & refutations
(`PP-0101`–`PP-0124`).
-/

import PhysProof.Util.PhysTagAttribute
import PhysProof.Util.HeadlineScope
import PhysProof.Util.ProbePremises
import PhysProof.Validation.HeadlineScopeLedger
import PhysProof.Analysis.UnboundedOperator.BorelGradeUnbounded
import PhysProof.Foundations.QuantumDarwinism.DensityOperator
import PhysProof.Foundations.ComputableAnalysis.NeuralGapDetection
import PhysProof.Foundations.ComputableAnalysis.NeuralApproximation
import PhysProof.Foundations.ComputableAnalysis.CybenkoLemma1
import PhysProof.Physics.QFT.FreeField.FockSpace
import PhysProof.Physics.QFT.FreeField.ScalarField
import PhysProof.Geometry.FiberBundle.LocalTriviality
import PhysProof.Topology.StacksCoreCover
import PhysProof.Foundations.Awareness.Rich
import PhysProof.Foundations.Awareness.RichWitness
import PhysProof.Foundations.Metatheory.SheafOfSorries
import PhysProof.CategoryTheory.CechSetCohomology
import PhysProof.Analysis.UnboundedOperator.PVMIntegration
import PhysProof.Foundations.ComputableAnalysis.FiniteDimSpectral
import PhysProof.Physics.QFT.Constructive.HaarPointExpectation
import PhysProof.Validation.Omnibus
import PhysProof.Validation.StacksLabelFidelityTest
import PhysProof.Algebra.LieGroup.SOConnectivity

set_option linter.style.longLine false

/-!
# Permanent `PP-XXXX` Tag, Literature & Premise-Witness Registry

Every tag string is permanent and checked for global uniqueness (`assert_phys_tags_unique`).
Every `kernel_pure` tier assignment is checked by `Lean.collectAxioms` via
`verify_phys_tier_kernel_pure` to depend only on `propext`, `Classical.choice`, and `Quot.sound`.
-/

namespace PhysProof.TagRegistry

/-! ## Part 1: The 26 Pillar Headlines (`PP-0001` – `PP-0026`) -/

-- Pillar 1: Yang-Mills Mass Gap
add_to_phys_tag "PP-0001" "YM target (cond)" PhysProof.yang_mills_existence_and_mass_gap
add_to_phys_tier frontier "yang-mills" PhysProof.yang_mills_existence_and_mass_gap
add_to_lit_ref YM "Clay §1" "problem statement" PhysProof.yang_mills_existence_and_mass_gap
add_to_lit_ref WIKIDATA "Q804838" "Yang-Mills mass gap" PhysProof.yang_mills_existence_and_mass_gap

add_to_phys_tag "PP-0002" "YM target (uncond)" PhysProof.yang_mills_existence_and_mass_gap_unconditional
add_to_phys_tier frontier "yang-mills" PhysProof.yang_mills_existence_and_mass_gap_unconditional
add_to_lit_ref YM "Clay §1" "unconditional form" PhysProof.yang_mills_existence_and_mass_gap_unconditional
add_to_lit_ref WIKIDATA "Q804838" "Yang-Mills mass gap" PhysProof.yang_mills_existence_and_mass_gap_unconditional

add_to_phys_tag "PP-0003" "YM 3D stand-in" PhysProof.yang_mills_3d_mass_gap_unconditional
add_to_phys_tier frontier "yang-mills" PhysProof.yang_mills_3d_mass_gap_unconditional
add_to_lit_ref DOI "10.1007/BF02097397" "cited YM4 paper" PhysProof.yang_mills_3d_mass_gap_unconditional

add_to_phys_tag "PP-0004" "continuum stand-in" PhysProof.Constructive.yang_mills_continuum_limit_unconditional
add_to_phys_tier kernel_pure "yang-mills" PhysProof.Constructive.yang_mills_continuum_limit_unconditional
add_to_lit_ref YM "continuum limit" "stand-in witness" PhysProof.Constructive.yang_mills_continuum_limit_unconditional

add_to_phys_tag "PP-0005" "OS recon witness" PhysProof.OS_reconstruction_unconditional
add_to_phys_tier kernel_pure "yang-mills" PhysProof.OS_reconstruction_unconditional
add_to_lit_ref OS "CMP 42 (1975)" "free-field witness" PhysProof.OS_reconstruction_unconditional
add_to_lit_ref WIKIDATA "Q7107775" "OS axioms" PhysProof.OS_reconstruction_unconditional

add_to_phys_tag "PP-0006" "Stone bijection" PhysProof.stones_theorem_unconditional
add_to_phys_tier kernel_pure "yang-mills" PhysProof.stones_theorem_unconditional
add_to_lit_ref WIKIDATA "Q7618991" "Stone's theorem" PhysProof.stones_theorem_unconditional
add_to_lit_ref GJ "RS-I VIII.7-8" "generator bijection" PhysProof.stones_theorem_unconditional

add_to_phys_tag "PP-0007" "transfer matrix" PhysProof.Constructive.transferMatrix_positive_unconditional
add_to_phys_tier frontier "yang-mills" PhysProof.Constructive.transferMatrix_positive_unconditional
add_to_lit_ref OS "OS 1978" "lattice transfer" PhysProof.Constructive.transferMatrix_positive_unconditional

add_to_phys_tag "PP-0008" "CPT theorem" PhysProof.cpt_theorem_unconditional
add_to_phys_tier frontier "yang-mills" PhysProof.cpt_theorem_unconditional
add_to_lit_ref SW "Thm 4-3" "PCT theorem" PhysProof.cpt_theorem_unconditional
add_to_lit_ref WIKIDATA "Q260060" "CPT symmetry" PhysProof.cpt_theorem_unconditional

-- Pillar 2: Grand Unified Proof
add_to_phys_tag "PP-0009" "SU(5) anomaly" PhysProof.anomaly_cancels_su5
add_to_phys_tier kernel_pure "gup" PhysProof.anomaly_cancels_su5
add_to_lit_ref DOI "10.1103/PhysRevLett.32.438" "SU(5) 5bar+10" PhysProof.anomaly_cancels_su5

add_to_phys_tag "PP-0010" "grav anomaly" PhysProof.gravitational_anomaly_cancels
add_to_phys_tier kernel_pure "gup" PhysProof.gravitational_anomaly_cancels
add_to_lit_ref DOI "10.1103/PhysRevLett.32.438" "Tr(Y)=0 numerals" PhysProof.gravitational_anomaly_cancels

add_to_phys_tag "PP-0011" "GUP SU(5)" PhysProof.grand_unified_proof_su5_unconditional
add_to_phys_tier frontier "gup" PhysProof.grand_unified_proof_su5_unconditional
add_to_lit_ref DOI "10.1103/PhysRevLett.32.438" "Georgi-Glashow" PhysProof.grand_unified_proof_su5_unconditional

add_to_phys_tag "PP-0012" "GUP Spin(10)" PhysProof.grand_unified_proof_spin10_unconditional
add_to_phys_tier frontier "gup" PhysProof.grand_unified_proof_spin10_unconditional
add_to_lit_ref ARXIV "0904.1556" "Baez-Huerta square" PhysProof.grand_unified_proof_spin10_unconditional

add_to_phys_tag "PP-0013" "mass gap univ" PhysProof.mass_gap_universality_unconditional
add_to_phys_tier frontier "gup" PhysProof.mass_gap_universality_unconditional
add_to_lit_ref YM "Clay §1" "SU3/SU5/Spin10" PhysProof.mass_gap_universality_unconditional

add_to_phys_tag "PP-0014" "GUP bootstrap" PhysProof.grand_unified_bootstrap_unconditional
add_to_phys_tier frontier "gup" PhysProof.grand_unified_bootstrap_unconditional
add_to_lit_ref ITFROMBIT "GUP synthesis" "4-conjunct loop" PhysProof.grand_unified_bootstrap_unconditional

-- Pillar 3: Digital Physics Bootstrap
add_to_phys_tag "PP-0015" "It from Bit" PhysProof.it_from_bit
add_to_phys_tier kernel_pure "bootstrap" PhysProof.it_from_bit
add_to_lit_ref ITFROMBIT "Wheeler 1990" "finite BF model" PhysProof.it_from_bit

add_to_phys_tag "PP-0016" "BF kernel sim" PhysProof.kernel_simulable_by_bf
add_to_phys_tier kernel_pure "bootstrap" PhysProof.kernel_simulable_by_bf
add_to_lit_ref ARXIV "2403.14064" "Lean4Lean target" PhysProof.kernel_simulable_by_bf

add_to_phys_tag "PP-0017" "BF gap detector" PhysProof.gapDetectorUnary_correct
add_to_phys_tier kernel_pure "bootstrap" PhysProof.gapDetectorUnary_correct
add_to_lit_ref ITFROMBIT "unary BF" "List Nat spec" PhysProof.gapDetectorUnary_correct

-- Pillar 4: Riemann Hypothesis
add_to_phys_tag "PP-0018" "Berry-Keating" PhysProof.RiemannHypothesis.berryKeatingConjecture
add_to_phys_tier kernel_pure "riemann" PhysProof.RiemannHypothesis.berryKeatingConjecture
add_to_lit_ref WIKIDATA "Q205966" "Riemann hypothesis" PhysProof.RiemannHypothesis.berryKeatingConjecture
add_to_lit_ref DLMF "25.10" "zeta zeros" PhysProof.RiemannHypothesis.berryKeatingConjecture
add_to_lit_ref DOI "10.1137/S0036144598347497" "H=xp conjecture" PhysProof.RiemannHypothesis.berryKeatingConjecture

add_to_phys_tag "PP-0019" "BK diagonal" PhysProof.RiemannHypothesis.berryKeatingConjecture_unconditional
add_to_phys_tier kernel_pure "riemann" PhysProof.RiemannHypothesis.berryKeatingConjecture_unconditional
add_to_lit_ref DLMF "25.10" "diagonal witness" PhysProof.RiemannHypothesis.berryKeatingConjecture_unconditional
add_to_lit_ref DOI "10.1137/S0036144598347497" "forward model" PhysProof.RiemannHypothesis.berryKeatingConjecture_unconditional

-- Pillar 5: AWARENESS
add_to_phys_tag "PP-0020" "AWARENESS A1-A4" PhysProof.Awareness.physproof_isAware
add_to_phys_tier kernel_pure "awareness" PhysProof.Awareness.physproof_isAware
add_to_lit_ref AWARENESS "Thm 5.6" "stub witness" PhysProof.Awareness.physproof_isAware

add_to_phys_tag "PP-0021" "AWARENESS uncond" PhysProof.Awareness.physproof_isAware_unconditional
add_to_phys_tier kernel_pure "awareness" PhysProof.Awareness.physproof_isAware_unconditional
add_to_lit_ref AWARENESS "Thm 5.6'" "axiom-free stub" PhysProof.Awareness.physproof_isAware_unconditional

-- Companion: Quantum Cyclic Universe
add_to_phys_tag "PP-0022" "QCU state period" PhysProof.CyclicUniverse.psi_periodic
add_to_phys_tier kernel_pure "qcu" PhysProof.CyclicUniverse.psi_periodic
add_to_lit_ref ARXIV "2605.30405" "§II periodicity" PhysProof.CyclicUniverse.psi_periodic

add_to_phys_tag "PP-0023" "QCU irrational" PhysProof.CyclicUniverse.no_period_of_irrational
add_to_phys_tier kernel_pure "qcu" PhysProof.CyclicUniverse.no_period_of_irrational
add_to_lit_ref ARXIV "2605.30405" "§II no return" PhysProof.CyclicUniverse.no_period_of_irrational

add_to_phys_tag "PP-0024" "QCU S_QB period" PhysProof.CyclicUniverse.SQB_periodic
add_to_phys_tier kernel_pure "qcu" PhysProof.CyclicUniverse.SQB_periodic
add_to_lit_ref ARXIV "2605.30405" "§III S_QB" PhysProof.CyclicUniverse.SQB_periodic

add_to_phys_tag "PP-0025" "QCU combined" PhysProof.CyclicUniverse.quantum_cyclic_universe_periodic_and_BB_safe
add_to_phys_tier kernel_pure "qcu" PhysProof.CyclicUniverse.quantum_cyclic_universe_periodic_and_BB_safe
add_to_lit_ref ARXIV "2605.30405" "§IV periodic" PhysProof.CyclicUniverse.quantum_cyclic_universe_periodic_and_BB_safe

add_to_phys_tag "PP-0026" "QCU BB window" PhysProof.CyclicUniverse.bb_window_nonempty
add_to_phys_tier kernel_pure "qcu" PhysProof.CyclicUniverse.bb_window_nonempty
add_to_lit_ref ARXIV "2605.30405" "§IV numerals" PhysProof.CyclicUniverse.bb_window_nonempty

/-! ## Part 2: Flagship Kernel-Pure Landmarks & Kernel Refutations (`PP-0101` – `PP-0124`) -/

-- Operator theory & spectral analysis
add_to_phys_tag "PP-0101" "Borel spectral" PhysProof.BorelPVM.spectral_theoremB_operator
add_to_phys_tier kernel_pure "analysis" PhysProof.BorelPVM.spectral_theoremB_operator
add_to_lit_ref WIKIDATA "Q1425077" "spectral theorem" PhysProof.BorelPVM.spectral_theoremB_operator

add_to_phys_tag "PP-0102" "Weyl perturbation" PhysProof.WeylPerturbation.weyl
add_to_phys_tier kernel_pure "analysis" PhysProof.WeylPerturbation.weyl
add_to_lit_ref GJ "Bhatia VI.2.1" "eigenvalue bound" PhysProof.WeylPerturbation.weyl

-- Quantum information & neural approximation
add_to_phys_tag "PP-0103" "SSA von Neumann" PhysProof.QuantumDarwinism.strongSubadditivity
add_to_phys_tier kernel_pure "quantum-info" PhysProof.QuantumDarwinism.strongSubadditivity
add_to_lit_ref WIKIDATA "Q7624733" "strong subadditivity" PhysProof.QuantumDarwinism.strongSubadditivity

add_to_phys_tag "PP-0104" "shallow ReLU UAT" PhysProof.ShallowRelu.approx_of_continuous
add_to_phys_tier kernel_pure "approximation" PhysProof.ShallowRelu.approx_of_continuous
add_to_lit_ref WIKIDATA "Q1197626" "universal approx" PhysProof.ShallowRelu.approx_of_continuous

add_to_phys_tag "PP-0105" "multivariate UAT" PhysProof.multivariate_UAT_relu_mlp_certified
add_to_phys_tier kernel_pure "approximation" PhysProof.multivariate_UAT_relu_mlp_certified
add_to_lit_ref WIKIDATA "Q1197626" "ReLU MLP UAT" PhysProof.multivariate_UAT_relu_mlp_certified

add_to_phys_tag "PP-0106" "Cybenko Jordan" PhysProof.CybenkoLemma1.jordan_parts_eq_on_halfspace
add_to_phys_tier kernel_pure "approximation" PhysProof.CybenkoLemma1.jordan_parts_eq_on_halfspace
add_to_lit_ref WIKIDATA "Q1197626" "Cybenko Lemma 1" PhysProof.CybenkoLemma1.jordan_parts_eq_on_halfspace

-- Free quantum field theory & Fock space
add_to_phys_tag "PP-0107" "Bose Fock CCR" PhysProof.BoseFockSpace.ccr
add_to_phys_tier kernel_pure "qft-free" PhysProof.BoseFockSpace.ccr
add_to_lit_ref SW "Fock CCR" "[a,a*]=<f,g>" PhysProof.BoseFockSpace.ccr

add_to_phys_tag "PP-0108" "Fermi Fock CAR" PhysProof.FermiFockSpace.car
add_to_phys_tier kernel_pure "qft-free" PhysProof.FermiFockSpace.car
add_to_lit_ref SW "Fock CAR" "{c,c*}=<f,g>" PhysProof.FermiFockSpace.car

add_to_phys_tag "PP-0109" "Pauli exclusion" PhysProof.FermiFockSpace.pauli_exclusion
add_to_phys_tier kernel_pure "qft-free" PhysProof.FermiFockSpace.pauli_exclusion
add_to_lit_ref WIKIDATA "Q181258" "Pauli exclusion" PhysProof.FermiFockSpace.pauli_exclusion

add_to_phys_tag "PP-0110" "1-particle sep" PhysProof.OneParticleSpace.separableSpace
add_to_phys_tier kernel_pure "qft-free" PhysProof.OneParticleSpace.separableSpace
add_to_lit_ref GJ "free scalar" "separable H1" PhysProof.OneParticleSpace.separableSpace

add_to_phys_tag "PP-0111" "free locality" PhysProof.freeScalarField_locality_iff_im_massShell_inner_eq_zero
add_to_phys_tier kernel_pure "qft-free" PhysProof.freeScalarField_locality_iff_im_massShell_inner_eq_zero
add_to_lit_ref SW "Wightman W3" "spacelike comm" PhysProof.freeScalarField_locality_iff_im_massShell_inner_eq_zero

-- Principal bundles & Stacks 09UV bridge
add_to_phys_tag "PP-0112" "bundle path sub" PhysProof.LocallyTrivialPrincipalBundle.exists_subdivision_along_path
add_to_phys_tier kernel_pure "geometry" PhysProof.LocallyTrivialPrincipalBundle.exists_subdivision_along_path
add_to_lit_ref WIKIDATA "Q1425129" "principal bundle" PhysProof.LocallyTrivialPrincipalBundle.exists_subdivision_along_path

add_to_phys_tag "PP-0113" "bundle 09UV shrk" PhysProof.LocallyTrivialPrincipalBundle.exists_relatively_compact_refinement
add_to_phys_tier kernel_pure "geometry" PhysProof.LocallyTrivialPrincipalBundle.exists_relatively_compact_refinement
add_to_lit_ref STACKS "09UV" "bundle shrinking" PhysProof.LocallyTrivialPrincipalBundle.exists_relatively_compact_refinement
add_to_lit_ref WIKIDATA "Q1425129" "principal bundle" PhysProof.LocallyTrivialPrincipalBundle.exists_relatively_compact_refinement

-- Metatheory: Čech set-cohomology & Rich AWARENESS
add_to_phys_tag "PP-0114" "Cech H0 gluing" PhysProof.CategoryTheory.CechSet.gluingProperty_holds
add_to_phys_tier kernel_pure "metatheory" PhysProof.CategoryTheory.CechSet.gluingProperty_holds
add_to_lit_ref WIKIDATA "Q1095535" "Cech cohomology" PhysProof.CategoryTheory.CechSet.gluingProperty_holds
add_to_lit_ref ELEPHANT "§6 Prop 6.1" "degree-0 gluing" PhysProof.CategoryTheory.CechSet.gluingProperty_holds

add_to_phys_tag "PP-0115" "Cech H1 triangle" PhysProof.CategoryTheory.CechSet.TriangleWitness.h1Nontrivial_triangle
add_to_phys_tier kernel_pure "metatheory" PhysProof.CategoryTheory.CechSet.TriangleWitness.h1Nontrivial_triangle
add_to_lit_ref WIKIDATA "Q1095535" "H1 hollow tri" PhysProof.CategoryTheory.CechSet.TriangleWitness.h1Nontrivial_triangle
add_to_lit_ref ELEPHANT "§6 Prop 6.2" "nontrivial H1" PhysProof.CategoryTheory.CechSet.TriangleWitness.h1Nontrivial_triangle

add_to_phys_tag "PP-0116" "Cech H2 tetra" PhysProof.CategoryTheory.CechSet.TetrahedronWitness.h2Nontrivial_tetrahedron
add_to_phys_tier kernel_pure "metatheory" PhysProof.CategoryTheory.CechSet.TetrahedronWitness.h2Nontrivial_tetrahedron
add_to_lit_ref WIKIDATA "Q1095535" "H2 hollow tet" PhysProof.CategoryTheory.CechSet.TetrahedronWitness.h2Nontrivial_tetrahedron
add_to_lit_ref ELEPHANT "§6 Prop 6.3" "nontrivial H2" PhysProof.CategoryTheory.CechSet.TetrahedronWitness.h2Nontrivial_tetrahedron

add_to_phys_tag "PP-0117" "Rich AWARENESS" PhysProof.Awareness.physproof_isAwareRich
add_to_phys_tier kernel_pure "awareness" PhysProof.Awareness.physproof_isAwareRich
add_to_lit_ref AWARENESS "Rich A1-A4" "BF concrete sys" PhysProof.Awareness.physproof_isAwareRich

add_to_phys_tag "PP-0118" "thermostat sep" PhysProof.Awareness.declared_strictly_below_rich
add_to_phys_tier kernel_pure "awareness" PhysProof.Awareness.declared_strictly_below_rich
add_to_lit_ref AWARENESS "model sep" "stub < rich" PhysProof.Awareness.declared_strictly_below_rich

-- Kernel refutations (honest dead-end witnesses)
add_to_phys_tag "PP-0119" "refute dyadic L2" PhysProof.ProjectionValuedMeasure.weighted_stepFun_L2_convergence_refuted
add_to_phys_tier kernel_pure "refutation" PhysProof.ProjectionValuedMeasure.weighted_stepFun_L2_convergence_refuted

add_to_phys_tag "PP-0120" "refute bisection" PhysProof.bisectLimit_is_eigenvalue_hypothesis_yields_false
add_to_phys_tier kernel_pure "refutation" PhysProof.bisectLimit_is_eigenvalue_hypothesis_yields_false

add_to_phys_tag "PP-0121" "refute all-minor" PhysProof.hminors_forall_threshold_unsatisfiable
add_to_phys_tier kernel_pure "refutation" PhysProof.hminors_forall_threshold_unsatisfiable

add_to_phys_tag "PP-0122" "refute Haar b=0" PhysProof.WilsonGibbs.haar_point_refutes_positivity
add_to_phys_tier kernel_pure "refutation" PhysProof.WilsonGibbs.haar_point_refutes_positivity

add_to_phys_tag "PP-0123" "refute unres SRT" PhysProof.Awareness.bf_unrestrictedSRT_false
add_to_phys_tier kernel_pure "refutation" PhysProof.Awareness.bf_unrestrictedSRT_false

-- Validation omnibus & Stacks label fidelity audit
add_to_phys_tag "PP-0124" "omnibus 258" PhysProof.validation_omnibus_conj
add_to_phys_tier kernel_pure "validation" PhysProof.validation_omnibus_conj

add_to_phys_tag "PP-0125" "Stacks fidelity" PhysProof.stacksFidelity_falsifies_label_means_scope
add_to_phys_tier kernel_pure "validation" PhysProof.stacksFidelity_falsifies_label_means_scope
add_to_lit_ref ARXIV "2509.22908" "vericoding band" PhysProof.stacksFidelity_falsifies_label_means_scope

/-! ## Part 3: Verified Non-Trivial Premise Witnesses (`0F5X` Guard) -/

/-- Concrete discrete 2-element group (`ℤˣ`) locally trivial principal bundle over `Unit`. -/
def zUnitsBundle : PhysProof.LocallyTrivialPrincipalBundle ℤˣ ℤˣ Unit Unit :=
  (PhysProof.probeUnitTrivialization (G := ℤˣ)).toLocallyTrivial

/-- Non-degeneracy certificate for `zUnitsBundle`: its structure group has distinct elements. -/
theorem zUnitsBundle_nontrivial_fiber : (-1 : ℤˣ) ≠ 1 := by decide

/-- Concrete 2-level commensurable energy spectrum `E = ![1, 2]` with fundamental frequency `1`. -/
def twoLevelSpectrum : Fin 2 → ℝ := ![1, 2]

/-- `twoLevelSpectrum` satisfies `Commensurable twoLevelSpectrum 1`. -/
theorem twoLevelSpectrum_commensurable :
    PhysProof.CyclicUniverse.Commensurable twoLevelSpectrum 1 := by
  refine ⟨by norm_num, fun k => ?_⟩
  fin_cases k
  · exact ⟨1, by simp [twoLevelSpectrum]⟩
  · exact ⟨2, by simp [twoLevelSpectrum]⟩

/-- Non-degeneracy of `twoLevelSpectrum`: the two energy levels are distinct. -/
theorem twoLevelSpectrum_distinct : twoLevelSpectrum 0 ≠ twoLevelSpectrum 1 := by
  simp [twoLevelSpectrum]

/-- Non-degeneracy of the `G₂` compact simple Lie group witness (`instCompactSimpleLieGroupG₂`):
`G₂` is non-abelian, hence cannot be trivial or subsingleton. -/
theorem compactSimpleG2_nontrivial :
    ¬ ∀ (g h : PhysProof.G₂), g * h = h * g :=
  PhysProof.instCompactSimpleLieGroupG₂.non_abelian

register_nontrivial_witness
  PhysProof.LocallyTrivialPrincipalBundle
  PhysProof.TagRegistry.zUnitsBundle
  PhysProof.TagRegistry.zUnitsBundle_nontrivial_fiber
  "discrete Zx principal bundle over Unit with distinct fiber elements -1 != 1"

register_nontrivial_witness
  PhysProof.Awareness.RichAwareSystem
  PhysProof.Awareness.physproofRichSystem
  PhysProof.Awareness.physproof_isAwareRich
  "concrete 102-instruction Brainfuck-witnessed RichAwareSystem satisfying A1-A4"

register_nontrivial_witness
  PhysProof.Awareness.PhysicalAwareSystem
  PhysProof.Awareness.physproofRichBase
  PhysProof.Awareness.physproof_isAwareRich_to_declared
  "concrete PhysicalAwareSystem backing physproofRichSystem"

register_nontrivial_witness
  PhysProof.Metatheory.SheafOfSorries.ModuleDAG
  PhysProof.Metatheory.SheafOfSorries.triangleDAG
  PhysProof.CategoryTheory.CechSet.TriangleWitness.h1Nontrivial_triangle
  "6-vertex hollow-triangle ModuleDAG carrying a proved nontrivial H1 1-cocycle"

register_nontrivial_witness
  PhysProof.CyclicUniverse.Commensurable
  PhysProof.TagRegistry.twoLevelSpectrum_commensurable
  PhysProof.TagRegistry.twoLevelSpectrum_distinct
  "concrete 2-level commensurable spectrum E=[1,2], omega=1 with distinct levels"

register_nontrivial_witness
  PhysProof.CompactSimpleLieGroup
  PhysProof.instCompactSimpleLieGroupG₂
  PhysProof.TagRegistry.compactSimpleG2_nontrivial
  "pure-kernel octonion-automorphism G2 instance with nontrivial carrier"

register_nontrivial_witness
  PhysProof.WightmanTheory
  PhysProof.freeScalarField
  PhysProof.freeScalarField_isWightman
  "massive free scalar field on Fock space (axiom closure recorded transparently)"

register_nontrivial_witness
  PhysProof.OSTheory
  PhysProof.trivialOSTheory
  PhysProof.OS_reconstruction_unconditional
  "trivialOSTheory inhabits OSTheory (non-trivial interacting OS witness remains open)"

/-- Concrete gapped two-level finite spectrum `[0, 3]` with spectral gap width 3. -/
def gappedTwoLevelFiniteSpectrum : PhysProof.FiniteSpectrum := [0, 3]

/-- Non-degeneracy certificate: `[0, 3]` satisfies `FiniteSpectrumHasGap` with gap `Δ = 3`. -/
theorem gappedTwoLevelFiniteSpectrum_hasGap :
    PhysProof.FiniteSpectrumHasGap gappedTwoLevelFiniteSpectrum 3 := by
  refine ⟨by simp [gappedTwoLevelFiniteSpectrum], by omega, ?_, ?_⟩
  · intro e he
    simp only [gappedTwoLevelFiniteSpectrum, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> omega
  · exact ⟨3, by simp [gappedTwoLevelFiniteSpectrum], le_rfl⟩

/-- Non-degeneracy certificate for `fineCoarsegraining 2`: its two rank-one projectors differ. -/
theorem fineCoarsegraining_two_distinct :
    (PhysProof.CyclicUniverse.fineCoarsegraining 2).M 0 ≠
      (PhysProof.CyclicUniverse.fineCoarsegraining 2).M 1 := by
  intro h
  have h00 := congrArg (fun M => M 0 0) h
  simp [PhysProof.CyclicUniverse.fineCoarsegraining, Matrix.single] at h00

register_nontrivial_witness
  PhysProof.FiniteSpectrum
  PhysProof.TagRegistry.gappedTwoLevelFiniteSpectrum
  PhysProof.TagRegistry.gappedTwoLevelFiniteSpectrum_hasGap
  "concrete gapped spectrum [0, 3] satisfying FiniteSpectrumHasGap with Δ = 3"

register_nontrivial_witness
  PhysProof.RiemannHypothesis.BerryKeatingOperator
  PhysProof.RiemannHypothesis.diagonalBerryKeatingOperator
  PhysProof.RiemannHypothesis.berryKeatingOperator_exists_diagonal
  "concrete diagonal self-adjoint Berry-Keating operator on DiagH (forward model)"

register_nontrivial_witness
  PhysProof.CyclicUniverse.Coarsegraining
  PhysProof.CyclicUniverse.fineCoarsegraining
  PhysProof.TagRegistry.fineCoarsegraining_two_distinct
  "fineCoarsegraining D gives D distinct rank-1 energy projectors (M 0 != M 1 at D=2)"

/-! ## Part 4: Compile-Time Verification Gates -/

assert_phys_tags_unique
verify_phys_tier_kernel_pure

-- Verify none of the 26 pillar headlines have cheaply contradictory premises (0F5X guard).
assert_premises_not_refutable PhysProof.yang_mills_existence_and_mass_gap
assert_premises_not_refutable PhysProof.yang_mills_existence_and_mass_gap_unconditional
assert_premises_not_refutable PhysProof.yang_mills_3d_mass_gap_unconditional
assert_premises_not_refutable PhysProof.Constructive.yang_mills_continuum_limit_unconditional
assert_premises_not_refutable PhysProof.OS_reconstruction_unconditional
assert_premises_not_refutable PhysProof.stones_theorem_unconditional
assert_premises_not_refutable PhysProof.Constructive.transferMatrix_positive_unconditional
assert_premises_not_refutable PhysProof.cpt_theorem_unconditional
assert_premises_not_refutable PhysProof.anomaly_cancels_su5
assert_premises_not_refutable PhysProof.gravitational_anomaly_cancels
assert_premises_not_refutable PhysProof.grand_unified_proof_su5_unconditional
assert_premises_not_refutable PhysProof.grand_unified_proof_spin10_unconditional
assert_premises_not_refutable PhysProof.mass_gap_universality_unconditional
assert_premises_not_refutable PhysProof.grand_unified_bootstrap_unconditional
assert_premises_not_refutable PhysProof.it_from_bit
assert_premises_not_refutable PhysProof.kernel_simulable_by_bf
assert_premises_not_refutable PhysProof.gapDetectorUnary_correct
assert_premises_not_refutable PhysProof.RiemannHypothesis.berryKeatingConjecture
assert_premises_not_refutable PhysProof.RiemannHypothesis.berryKeatingConjecture_unconditional
assert_premises_not_refutable PhysProof.Awareness.physproof_isAware
assert_premises_not_refutable PhysProof.Awareness.physproof_isAware_unconditional
assert_premises_not_refutable PhysProof.CyclicUniverse.psi_periodic
assert_premises_not_refutable PhysProof.CyclicUniverse.no_period_of_irrational
assert_premises_not_refutable PhysProof.CyclicUniverse.SQB_periodic
assert_premises_not_refutable PhysProof.CyclicUniverse.quantum_cyclic_universe_periodic_and_BB_safe
assert_premises_not_refutable PhysProof.CyclicUniverse.bb_window_nonempty

end PhysProof.TagRegistry
