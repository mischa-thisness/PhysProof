import PhysProof.Linter
import PhysProof.Axioms.LiveAxiomInventory
import PhysProof.Util.AssertPureKernel
import PhysProof.Util.HeadlineScope
import PhysProof.Util.PhysTagAttribute
import PhysProof.Util.ProbePremises
import PhysProof.Validation.UnificationWavesCertificate
import PhysProof.Analysis.Measure.BrenierStabilityBridge
import PhysProof.Analysis.Measure.FKCRTBridge
import PhysProof.Analysis.Measure.RokhlinMixingBridge
import PhysProof.Analysis.Measure.SelfSimilarDimensionBridge
import PhysProof.Analysis.Measure.StronglyRayleighDPPBridge
import PhysProof.Analysis.SpectralTheory.CrouzeixHilbertBridge
import PhysProof.Analysis.SpectralTheory.FactorGenerationBridge
import PhysProof.Analysis.SpectralTheory.InterpolatedFactorsBridge
import PhysProof.Analysis.SpectralTheory.SharpLiebThirringBridge
import PhysProof.Foundations.Complexity.LogspaceBridge
import PhysProof.Foundations.Complexity.MemoryPrecisionBridge
import PhysProof.Foundations.Complexity.QACParityBridge
import PhysProof.Foundations.Computability.SingleFoldBridge
import PhysProof.Foundations.InformationTheory.CourtadeKumarBridge
import PhysProof.Foundations.QuantumCrypto.ZeroKeyBridge
import PhysProof.Physics.Classical.CoulombTransportBridge
import PhysProof.Physics.Classical.Symplectic.SymmetricPolarBridge
import PhysProof.Physics.CondensedMatter.CriticalSKBridge
import PhysProof.Physics.CondensedMatter.HeisenbergKMSBridge
import PhysProof.Physics.CondensedMatter.QuantumSpinPhaseDiagram
import PhysProof.Physics.CondensedMatter.RadialTransitionBridge
import PhysProof.Physics.QFT.VertexAlgebraNetBridge
import PhysProof.Physics.Quantum.EntangledGamesBridge
import PhysProof.Physics.Quantum.GridSubvolumeBridge

/-! Sharded Wave 1 Verification Root — Kernel and linter gates for 23 Wave 1 OAIMath cones. -/

set_option linter.style.longLine false

namespace PhysProof.Validation.Shards.Wave1

headline_scope PhysProof.Analysis.Measure.BrenierStability.brenier_one_third_stability
  (pillar := "operator-spectral")
  (source := "OpenAI Math (2026): 1/3 Wasserstein-2 Holder stability for quadratic Brenier optimal transport maps from uniform convex-body sources on R^d (d >= 2) to compact targets.")
  (grade := clauses "uniform convex source, compact target; sharp in sibling")
  (axioms := [])

headline_scope PhysProof.Analysis.Measure.FKCRT.finite_fk_maps_converge_to_brownian_crt
  (pillar := "many-body-condensed")
  (source := "OpenAI Math (2026): Gromov-Hausdorff-Prokhorov convergence of supercritical (q > 4) finite Fortuin-Kasteleyn weighted planar maps to the Brownian excursion CRT.")
  (grade := clauses "q > 4 supercritical FK-CRT regime only; excludes q <= 4")
  (axioms := [])

headline_scope PhysProof.Analysis.Measure.RokhlinMixing.mixing_all_finite_orders
  (pillar := "operator-spectral")
  (source := "OpenAI Math (2026): Rokhlin multiple mixing theorem — strong mixing implies mixing of all finite orders k >= 3 for probability-preserving measurable automorphisms.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.Analysis.Measure.SelfSimilarDimension.entropy_rate_dimension
  (pillar := "operator-spectral")
  (source := "OpenAI Math (2026): exact lower Hausdorff dimension min(1, h / chi) for self-similar probability measures on R via entropy rate and Lyapunov exponent.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.Analysis.Measure.StronglyRayleighDPP.countable_positive_contraction_dpp_exists_unique
  (pillar := "operator-spectral")
  (source := "OpenAI Math (2026): existence and uniqueness of determinantal point processes for all positive-contraction kernels on countable index sets.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.Analysis.SpectralTheory.CrouzeixHilbert.crouzeix_hilbert
  (pillar := "operator-spectral")
  (source := "OpenAI Math (2026): sharp Crouzeix constant-2 numerical-range functional calculus inequality for bounded operators on arbitrary complex Hilbert spaces.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.Analysis.SpectralTheory.FactorGeneration.single_generation_of_II1_separable_predual
  (pillar := "operator-spectral")
  (source := "OpenAI Math (2026): every finite diffuse Type II1 von Neumann factor with separable Banach predual is singly generated as a von Neumann algebra.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.Analysis.SpectralTheory.InterpolatedFactors.interpolated_free_group_factors_all_isomorphic
  (pillar := "operator-spectral")
  (source := "OpenAI Math (2026): universal isomorphism of all valid Dykema-Radulescu interpolated free group factors L(F_r) for r in (1, infinity].")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.Analysis.SpectralTheory.SharpLiebThirring.sharp_lieb_thirring
  (pillar := "operator-spectral")
  (source := "OpenAI Math (2026): sharp 1D full-spectrum Lieb-Thirring constant and explicit Poschl-Teller extremizer for gamma in (1/2, 3/2).")
  (grade := clauses "1D full-spectrum LT for gamma in (1/2, 3/2); not d>=2")
  (axioms := [])

headline_scope PhysProof.Foundations.Complexity.Logspace.exact_logarithmic_space_derandomization
  (pillar := "compute-info-silicon")
  (source := "OpenAI Math (2026): unconditional collapse L = RL = BPL for exact logarithmic-space deterministic and randomized computation.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.Foundations.Complexity.MemoryPrecision.memory_precision_cube_sample_lower_bound
  (pillar := "compute-info-silicon")
  (source := "OpenAI Math (2026): exponentially small high-precision (eps <= 1/10) streaming noiseless Gaussian linear learning success under memory M <= d^2.")
  (grade := clauses "noiseless Gaussian linear stream, M<=d^2, eps<=1/10 only")
  (axioms := [])

headline_scope PhysProof.Foundations.Complexity.QACParity.qac_parity_lower_bound
  (pillar := "quantum-info")
  (source := "OpenAI Math (2026): unconditional separation of parity from polynomial-ancilla constant-depth QAC quantum circuits.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.Foundations.Computability.SingleFold.single_fold_diophantine_universality
  (pillar := "compute-info-silicon")
  (source := "OpenAI Math (2026): every recursively enumerable relation admits an exponential-free single-fold Diophantine representation.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.InformationTheory.CourtadeKumar.courtade_kumar_bound
  (pillar := "compute-info-silicon")
  (source := "OpenAI Math (2026): unconditional Courtade-Kumar mutual information ceiling I(f(X); Y) <= 1 - h(eps) for all Boolean functions over BSC(eps) (eps in [0, 1/2]).")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.Foundations.QuantumCrypto.ZeroKey.explicit_zero_distillable_secret_key
  (pillar := "quantum-info")
  (source := "OpenAI Math (2026): explicit entangled bipartite density matrix with zero distillable secret key and uniform protocol gap.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.Physics.Classical.CoulombTransport.coulomb_counterexample_and_equal_infima
  (pillar := "classical-pde")
  (source := "OpenAI Math (2026): explicit 3D density counterexample to Monge-type optimality in multi-marginal Coulomb optimal transport with equal Monge and Kantorovich infima.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.Symplectic.SymmetricPolar.symmetric_polar_gromov_width
  (pillar := "classical-pde")
  (source := "OpenAI Math (2026): exact Gromov width c_G(K x K*) = 4 and symplectic ball embeddings for all centrally symmetric convex bodies in R^n (n >= 2).")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.Physics.CondensedMatter.CriticalSK.critical_mixing_lower_bounds
  (pillar := "many-body-condensed")
  (source := "OpenAI Math (2026): high-probability n^(2/3) continuous and n^(5/3) discrete Glauber mixing time lower bounds for the critical Sherrington-Kirkpatrick model.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.Physics.CondensedMatter.HeisenbergKMS.spontaneous_magnetization
  (pillar := "many-body-condensed")
  (source := "OpenAI Math (2026): convergent d >= 3 quantum Heisenberg ferromagnet dynamics and low-temperature translation-invariant ordered KMS states with spontaneous magnetization >= l/8.")
  (grade := clauses "ordered KMS magnetization >= l/8 for d>=3; no crit exp")
  (axioms := [])

headline_scope PhysProof.Physics.CondensedMatter.RadialTransition.radial_pair_potential_phase_transition
  (pillar := "many-body-condensed")
  (source := "OpenAI Math (2026): continuous bounded algebraically decaying stable radial pair potential exhibiting a strict canonical free-energy temperature corner.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.Physics.QFT.VertexAlgebraNet.strongly_rational_voa_conformal_net
  (pillar := "qft-gauge-geometry")
  (source := "OpenAI Math (2026): unconditional CKLW strong locality, polynomial energy bounds, and irreducible chiral conformal net for strongly rational simple unitary CFT-type VOAs.")
  (grade := clauses "strongly rational simple unitary CFT-type VOAs only")
  (axioms := [])

headline_scope PhysProof.EntangledGames.threshold_parallel_repetition
  (pillar := "quantum-info")
  (source := "OpenAI Math (2026): unconditional exponential threshold parallel-repetition bound bridged directly onto native PhysProof.EntangledGames.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.GridQuantumState.uniform_subvolume_square
  (pillar := "quantum-info")
  (source := "OpenAI Math (2026): unconditional 2D gapped square-box entanglement subvolume law S(Omega_box) <= C * n^(1+e) bridged directly onto PhysProof.GridQuantumState.")
  (grade := clauses "2D gapped subvolume S<=C*n^(1+e) only; not O(n) area law")
  (axioms := [])

assert_headline_scope_count 23

/--
info:
-/
#guard_msgs (whitespace := lax) in
#headline_scope_flags

add_to_phys_tag "PP-0182" "Brenier 1/3 stability" PhysProof.Analysis.Measure.BrenierStability.brenier_one_third_stability
add_to_phys_tier kernel_pure "operator-spectral" PhysProof.Analysis.Measure.BrenierStability.brenier_one_third_stability
add_to_lit_ref BIB "OpenAIMath2026" "Sharp 1/3 W2 Holder" PhysProof.Analysis.Measure.BrenierStability.brenier_one_third_stability

add_to_phys_tag "PP-0183" "FK planar maps -> CRT" PhysProof.Analysis.Measure.FKCRT.finite_fk_maps_converge_to_brownian_crt
add_to_phys_tier kernel_pure "many-body-condensed" PhysProof.Analysis.Measure.FKCRT.finite_fk_maps_converge_to_brownian_crt
add_to_lit_ref BIB "OpenAIMath2026" "GHP Brownian CRT limit" PhysProof.Analysis.Measure.FKCRT.finite_fk_maps_converge_to_brownian_crt

add_to_phys_tag "PP-0184" "Rokhlin multiple mix" PhysProof.Analysis.Measure.RokhlinMixing.mixing_all_finite_orders
add_to_phys_tier kernel_pure "operator-spectral" PhysProof.Analysis.Measure.RokhlinMixing.mixing_all_finite_orders
add_to_lit_ref BIB "OpenAIMath2026" "All finite orders k>=3" PhysProof.Analysis.Measure.RokhlinMixing.mixing_all_finite_orders

add_to_phys_tag "PP-0185" "Self-similar dim min" PhysProof.Analysis.Measure.SelfSimilarDimension.entropy_rate_dimension
add_to_phys_tier kernel_pure "operator-spectral" PhysProof.Analysis.Measure.SelfSimilarDimension.entropy_rate_dimension
add_to_lit_ref BIB "OpenAIMath2026" "Exact dim min(1, h/chi)" PhysProof.Analysis.Measure.SelfSimilarDimension.entropy_rate_dimension

add_to_phys_tag "PP-0186" "Countable DPP exists" PhysProof.Analysis.Measure.StronglyRayleighDPP.countable_positive_contraction_dpp_exists_unique
add_to_phys_tier kernel_pure "operator-spectral" PhysProof.Analysis.Measure.StronglyRayleighDPP.countable_positive_contraction_dpp_exists_unique
add_to_lit_ref BIB "OpenAIMath2026" "Positive-contraction DPP" PhysProof.Analysis.Measure.StronglyRayleighDPP.countable_positive_contraction_dpp_exists_unique

add_to_phys_tag "PP-0187" "Crouzeix constant 2" PhysProof.Analysis.SpectralTheory.CrouzeixHilbert.crouzeix_hilbert
add_to_phys_tier kernel_pure "operator-spectral" PhysProof.Analysis.SpectralTheory.CrouzeixHilbert.crouzeix_hilbert
add_to_lit_ref BIB "OpenAIMath2026" "Sharp W(A) bound C=2" PhysProof.Analysis.SpectralTheory.CrouzeixHilbert.crouzeix_hilbert

add_to_phys_tag "PP-0188" "II1 single generation" PhysProof.Analysis.SpectralTheory.FactorGeneration.single_generation_of_II1_separable_predual
add_to_phys_tier kernel_pure "operator-spectral" PhysProof.Analysis.SpectralTheory.FactorGeneration.single_generation_of_II1_separable_predual
add_to_lit_ref BIB "OpenAIMath2026" "Separable-predual II1" PhysProof.Analysis.SpectralTheory.FactorGeneration.single_generation_of_II1_separable_predual

add_to_phys_tag "PP-0189" "L(F_r) all isomorphic" PhysProof.Analysis.SpectralTheory.InterpolatedFactors.interpolated_free_group_factors_all_isomorphic
add_to_phys_tier kernel_pure "operator-spectral" PhysProof.Analysis.SpectralTheory.InterpolatedFactors.interpolated_free_group_factors_all_isomorphic
add_to_lit_ref BIB "OpenAIMath2026" "Free group factor iso" PhysProof.Analysis.SpectralTheory.InterpolatedFactors.interpolated_free_group_factors_all_isomorphic

add_to_phys_tag "PP-0190" "Sharp 1D Lieb-Thirring" PhysProof.Analysis.SpectralTheory.SharpLiebThirring.sharp_lieb_thirring
add_to_phys_tier kernel_pure "operator-spectral" PhysProof.Analysis.SpectralTheory.SharpLiebThirring.sharp_lieb_thirring
add_to_lit_ref BIB "OpenAIMath2026" "1D gamma in (1/2,3/2)" PhysProof.Analysis.SpectralTheory.SharpLiebThirring.sharp_lieb_thirring

add_to_phys_tag "PP-0191" "Exact L = RL = BPL" PhysProof.Foundations.Complexity.Logspace.exact_logarithmic_space_derandomization
add_to_phys_tier kernel_pure "compute-info-silicon" PhysProof.Foundations.Complexity.Logspace.exact_logarithmic_space_derandomization
add_to_lit_ref BIB "OpenAIMath2026" "Logspace derandomization" PhysProof.Foundations.Complexity.Logspace.exact_logarithmic_space_derandomization

add_to_phys_tag "PP-0192" "Memory-precision bound" PhysProof.Foundations.Complexity.MemoryPrecision.memory_precision_cube_sample_lower_bound
add_to_phys_tier kernel_pure "compute-info-silicon" PhysProof.Foundations.Complexity.MemoryPrecision.memory_precision_cube_sample_lower_bound
add_to_lit_ref BIB "OpenAIMath2026" "Streaming sample bound" PhysProof.Foundations.Complexity.MemoryPrecision.memory_precision_cube_sample_lower_bound

add_to_phys_tag "PP-0193" "QAC parity lower bound" PhysProof.Foundations.Complexity.QACParity.qac_parity_lower_bound
add_to_phys_tier kernel_pure "quantum-info" PhysProof.Foundations.Complexity.QACParity.qac_parity_lower_bound
add_to_lit_ref BIB "OpenAIMath2026" "Const-depth QAC sep" PhysProof.Foundations.Complexity.QACParity.qac_parity_lower_bound

add_to_phys_tag "PP-0196" "Single-fold Diophantine" PhysProof.Foundations.Computability.SingleFold.single_fold_diophantine_universality
add_to_phys_tier kernel_pure "compute-info-silicon" PhysProof.Foundations.Computability.SingleFold.single_fold_diophantine_universality
add_to_lit_ref BIB "OpenAIMath2026" "Exp-free RE Diophantine" PhysProof.Foundations.Computability.SingleFold.single_fold_diophantine_universality

add_to_phys_tag "PP-0197" "Courtade-Kumar 1-h(e)" PhysProof.InformationTheory.CourtadeKumar.courtade_kumar_bound
add_to_phys_tier kernel_pure "compute-info-silicon" PhysProof.InformationTheory.CourtadeKumar.courtade_kumar_bound
add_to_lit_ref BIB "OpenAIMath2026" "Most informative Bool" PhysProof.InformationTheory.CourtadeKumar.courtade_kumar_bound

add_to_phys_tag "PP-0198" "Zero distillable key" PhysProof.Foundations.QuantumCrypto.ZeroKey.explicit_zero_distillable_secret_key
add_to_phys_tier kernel_pure "quantum-info" PhysProof.Foundations.QuantumCrypto.ZeroKey.explicit_zero_distillable_secret_key
add_to_lit_ref BIB "OpenAIMath2026" "Bound entanglement gap" PhysProof.Foundations.QuantumCrypto.ZeroKey.explicit_zero_distillable_secret_key

add_to_phys_tag "PP-0199" "Coulomb OT Monge fail" PhysProof.Physics.Classical.CoulombTransport.coulomb_counterexample_and_equal_infima
add_to_phys_tier kernel_pure "classical-pde" PhysProof.Physics.Classical.CoulombTransport.coulomb_counterexample_and_equal_infima
add_to_lit_ref BIB "OpenAIMath2026" "3D multi-marginal OT" PhysProof.Physics.Classical.CoulombTransport.coulomb_counterexample_and_equal_infima

add_to_phys_tag "PP-0201" "Symmetric polar width 4" PhysProof.Symplectic.SymmetricPolar.symmetric_polar_gromov_width
add_to_phys_tier kernel_pure "classical-pde" PhysProof.Symplectic.SymmetricPolar.symmetric_polar_gromov_width
add_to_lit_ref BIB "OpenAIMath2026" "Gromov width K x K*" PhysProof.Symplectic.SymmetricPolar.symmetric_polar_gromov_width

add_to_phys_tag "PP-0202" "Critical SK mixing" PhysProof.Physics.CondensedMatter.CriticalSK.critical_mixing_lower_bounds
add_to_phys_tier kernel_pure "many-body-condensed" PhysProof.Physics.CondensedMatter.CriticalSK.critical_mixing_lower_bounds
add_to_lit_ref BIB "OpenAIMath2026" "n^(2/3) & n^(5/3) lower" PhysProof.Physics.CondensedMatter.CriticalSK.critical_mixing_lower_bounds

add_to_phys_tag "PP-0203" "d>=3 Heisenberg KMS" PhysProof.Physics.CondensedMatter.HeisenbergKMS.spontaneous_magnetization
add_to_phys_tier kernel_pure "many-body-condensed" PhysProof.Physics.CondensedMatter.HeisenbergKMS.spontaneous_magnetization
add_to_lit_ref BIB "OpenAIMath2026" "Ordered KMS d>=3 l>=1" PhysProof.Physics.CondensedMatter.HeisenbergKMS.spontaneous_magnetization

add_to_phys_tag "PP-0204" "Radial pair transition" PhysProof.Physics.CondensedMatter.RadialTransition.radial_pair_potential_phase_transition
add_to_phys_tier kernel_pure "many-body-condensed" PhysProof.Physics.CondensedMatter.RadialTransition.radial_pair_potential_phase_transition
add_to_lit_ref BIB "OpenAIMath2026" "Free-energy corner" PhysProof.Physics.CondensedMatter.RadialTransition.radial_pair_potential_phase_transition

add_to_phys_tag "PP-0205" "VOA -> conformal net" PhysProof.Physics.QFT.VertexAlgebraNet.strongly_rational_voa_conformal_net
add_to_phys_tier kernel_pure "qft-gauge-geometry" PhysProof.Physics.QFT.VertexAlgebraNet.strongly_rational_voa_conformal_net
add_to_lit_ref BIB "OpenAIMath2026" "CKLW strong locality" PhysProof.Physics.QFT.VertexAlgebraNet.strongly_rational_voa_conformal_net

add_to_phys_tag "PP-0207" "Entangled parallel rep" PhysProof.EntangledGames.threshold_parallel_repetition
add_to_phys_tier kernel_pure "quantum-info" PhysProof.EntangledGames.threshold_parallel_repetition
add_to_lit_ref BIB "OpenAIMath2026" "Native PhysProof bound" PhysProof.EntangledGames.threshold_parallel_repetition

add_to_phys_tag "PP-0208" "2D gapped subvolume" PhysProof.GridQuantumState.uniform_subvolume_square
add_to_phys_tier kernel_pure "quantum-info" PhysProof.GridQuantumState.uniform_subvolume_square
add_to_lit_ref BIB "OpenAIMath2026" "Square-box S<=C*n^(1+e)" PhysProof.GridQuantumState.uniform_subvolume_square

assert_phys_tags_unique
verify_all_phys_tier_kernel_pure

assert_pure_kernel PhysProof.Analysis.Measure.BrenierStability.brenier_one_third_stability
assert_pure_kernel PhysProof.Analysis.Measure.BrenierStability.brenier_one_third_sharp
assert_pure_kernel PhysProof.Analysis.Measure.FKCRT.finite_fk_maps_converge_to_brownian_crt
assert_pure_kernel PhysProof.Analysis.Measure.RokhlinMixing.mixing_all_finite_orders
assert_pure_kernel PhysProof.Analysis.Measure.SelfSimilarDimension.entropy_rate_dimension
assert_pure_kernel PhysProof.Analysis.Measure.StronglyRayleighDPP.countable_positive_contraction_dpp_exists_unique
assert_pure_kernel PhysProof.Analysis.SpectralTheory.CrouzeixHilbert.crouzeix_hilbert
assert_pure_kernel PhysProof.Analysis.SpectralTheory.FactorGeneration.single_generation_of_II1_separable_predual
assert_pure_kernel PhysProof.Analysis.SpectralTheory.InterpolatedFactors.interpolated_free_group_factors_all_isomorphic
assert_pure_kernel PhysProof.Analysis.SpectralTheory.SharpLiebThirring.sharp_lieb_thirring
assert_pure_kernel PhysProof.Foundations.Complexity.Logspace.exact_logarithmic_space_derandomization
assert_pure_kernel PhysProof.Foundations.Complexity.MemoryPrecision.memory_precision_cube_sample_lower_bound
assert_pure_kernel PhysProof.Foundations.Complexity.QACParity.qac_parity_lower_bound
assert_pure_kernel PhysProof.Foundations.Computability.SingleFold.single_fold_diophantine_universality
assert_pure_kernel PhysProof.InformationTheory.CourtadeKumar.courtade_kumar_bound
assert_pure_kernel PhysProof.Foundations.QuantumCrypto.ZeroKey.explicit_zero_distillable_secret_key
assert_pure_kernel PhysProof.Physics.Classical.CoulombTransport.coulomb_counterexample_and_equal_infima
assert_pure_kernel PhysProof.Symplectic.SymmetricPolar.symmetric_polar_gromov_width
assert_pure_kernel PhysProof.Physics.CondensedMatter.CriticalSK.critical_mixing_lower_bounds
assert_pure_kernel PhysProof.Physics.CondensedMatter.HeisenbergKMS.spontaneous_magnetization
assert_pure_kernel PhysProof.Physics.CondensedMatter.QuantumSpinPhaseDiagram.dimensional_spin_phase_dichotomy
assert_pure_kernel PhysProof.Physics.CondensedMatter.RadialTransition.radial_pair_potential_phase_transition
assert_pure_kernel PhysProof.Physics.QFT.VertexAlgebraNet.strongly_rational_voa_conformal_net
assert_pure_kernel PhysProof.EntangledGames.threshold_parallel_repetition
assert_pure_kernel PhysProof.GridQuantumState.uniform_subvolume_square

assert_premises_not_refutable PhysProof.Analysis.Measure.BrenierStability.brenier_one_third_stability
assert_premises_not_refutable PhysProof.Analysis.Measure.FKCRT.finite_fk_maps_converge_to_brownian_crt
assert_premises_not_refutable PhysProof.Analysis.Measure.RokhlinMixing.mixing_all_finite_orders
assert_premises_not_refutable PhysProof.Analysis.Measure.SelfSimilarDimension.entropy_rate_dimension
assert_premises_not_refutable PhysProof.Analysis.Measure.StronglyRayleighDPP.countable_positive_contraction_dpp_exists_unique
assert_premises_not_refutable PhysProof.Analysis.SpectralTheory.CrouzeixHilbert.crouzeix_hilbert
assert_premises_not_refutable PhysProof.Analysis.SpectralTheory.FactorGeneration.single_generation_of_II1_separable_predual
assert_premises_not_refutable PhysProof.Analysis.SpectralTheory.InterpolatedFactors.interpolated_free_group_factors_all_isomorphic
assert_premises_not_refutable PhysProof.Analysis.SpectralTheory.SharpLiebThirring.sharp_lieb_thirring
assert_premises_not_refutable PhysProof.Foundations.Complexity.Logspace.exact_logarithmic_space_derandomization
assert_premises_not_refutable PhysProof.Foundations.Complexity.MemoryPrecision.memory_precision_cube_sample_lower_bound
assert_premises_not_refutable PhysProof.Foundations.Complexity.QACParity.qac_parity_lower_bound
assert_premises_not_refutable PhysProof.Foundations.Computability.SingleFold.single_fold_diophantine_universality
assert_premises_not_refutable PhysProof.InformationTheory.CourtadeKumar.courtade_kumar_bound
assert_premises_not_refutable PhysProof.Foundations.QuantumCrypto.ZeroKey.explicit_zero_distillable_secret_key
assert_premises_not_refutable PhysProof.Physics.Classical.CoulombTransport.coulomb_counterexample_and_equal_infima
assert_premises_not_refutable PhysProof.Symplectic.SymmetricPolar.symmetric_polar_gromov_width
assert_premises_not_refutable PhysProof.Physics.CondensedMatter.CriticalSK.critical_mixing_lower_bounds
assert_premises_not_refutable PhysProof.Physics.CondensedMatter.HeisenbergKMS.spontaneous_magnetization
assert_premises_not_refutable PhysProof.Physics.CondensedMatter.RadialTransition.radial_pair_potential_phase_transition
assert_premises_not_refutable PhysProof.Physics.QFT.VertexAlgebraNet.strongly_rational_voa_conformal_net
assert_premises_not_refutable PhysProof.EntangledGames.threshold_parallel_repetition
assert_premises_not_refutable PhysProof.GridQuantumState.uniform_subvolume_square

assert_imported_axioms_in_live_inventory
assert_vendored_axiom_inventory_matches_env
assert_vendored_openai_pi_exponent_zero_sorry
assert_shard_zero_native_axioms
assert_shard_nolint_and_underscore_hyps_confined

#lint only vacuousDecl sorryInDef barePropField impossibleInstance synTaut checkUnivs universeBumpWitness tierZeroHygiene in PhysProof
#lint only unusedPhysicsHyp in PhysProof

/--
info: PhysProof.Analysis.Measure.RokhlinMixing.mixing_all_finite_orders: premises not cheaply refutable; witnessed 0/1 (unwitnessed: OAI.Rokhlin.IsMixing)
PhysProof.Analysis.Measure.SelfSimilarDimension.entropy_rate_dimension: premises not cheaply refutable; witnessed 0/2 (unwitnessed: OAI.EntropyRateDimension.System, OAI.EntropyRateDimension.System.SelfSimilar)
PhysProof.Analysis.Measure.StronglyRayleighDPP.countable_positive_contraction_dpp_exists_unique: premises not cheaply refutable; witnessed 0/1 (unwitnessed: OAI.Problem336AdditiveD139.PositiveContractionKernel)
PhysProof.Analysis.SpectralTheory.CrouzeixHilbert.crouzeix_hilbert: premises not cheaply refutable; witnessed 0/1 (unwitnessed: OAI.CrouzeixHilbert.Operator)
PhysProof.Analysis.SpectralTheory.FactorGeneration.single_generation_of_II1_separable_predual: premises not cheaply refutable; witnessed 0/2 (unwitnessed: OAI.Generator.IsII1Factor, OAI.Generator.HasSeparablePredual)
PhysProof.Analysis.SpectralTheory.InterpolatedFactors.interpolated_free_group_factors_all_isomorphic: premises not cheaply refutable; witnessed 0/2 (unwitnessed: OAI.FreeGroupFactorMain.Interpolation.Model, OAI.FreeGroupFactorMain.Interpolation.Model.Valid)
PhysProof.Symplectic.SymmetricPolar.symmetric_polar_gromov_width: premises not cheaply refutable; witnessed 0/1 (unwitnessed: OAI.SymmetricPolar.IsSymmetricConvexBody)
PhysProof.Physics.QFT.VertexAlgebraNet.strongly_rational_voa_conformal_net: premises not cheaply refutable; witnessed 0/4 (unwitnessed: OAI.StronglyRationalVOA.CFTTypeVOA, OAI.StronglyRationalVOA.CFTTypeVOA.UnitaryStructure, OAI.StronglyRationalVOA.VertexAlgebra.IsSimple, OAI.StronglyRationalVOA.CFTTypeVOA.IsStronglyRational)
23 headlines probed: 0 refutable, 0 bumped-universe, 0/14 project premise heads witnessed
-/
#guard_msgs (whitespace := lax) in
#probe_headline_premises

end PhysProof.Validation.Shards.Wave1
