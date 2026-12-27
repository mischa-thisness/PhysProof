import PhysProof.Linter
import PhysProof.Axioms.LiveAxiomInventory
import PhysProof.Util.AssertPureKernel
import PhysProof.Util.HeadlineScope
import PhysProof.Util.PhysTagAttribute
import PhysProof.Util.ProbePremises
import PhysProof.Util.SorryCarriers
import PhysProof.Validation.UnificationWavesCertificate
import PhysProof.Analysis.Measure.BrenierStabilityBridge
import PhysProof.Analysis.Measure.FKCRTBridge
import PhysProof.Analysis.Measure.RokhlinMixingBridge
import PhysProof.Analysis.Measure.RokhlinMixingControls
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
  (source := "OpenAI Math (2026): Gromov-Hausdorff-Prokhorov convergence of finite planar maps with self-dual (critical) Fortuin-Kasteleyn weights and q > 4 to the Brownian excursion CRT.")
  (grade := clauses "q > 4, self-dual FK weight only; excludes q <= 4")
  (axioms := [])
  (not_verified := "Edge weights away from the self-dual point, q <= 4, the value of the scale c, and a rate of convergence.")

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
  (source := "Macchi (1975), Soshnikov (2000), Lyons (2003): a positive-contraction kernel has exactly one determinantal law; here on any index set. Lean proof via openai/math (2026).")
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
  (source := "OpenAI Math (2026): noiseless Gaussian linear streams, M <= d^2 bits, eps <= 1/10: success >= 2/3 on every signal needs T >= c d log(1/eps). Also a cube-prior bound on success, for few samples.")
  (grade := clauses "M<=d^2, eps<=1/10, d>=d_0; success bound: small T, eps")
  (axioms := [])
  (not_verified := "d_0, D and c only shown to exist. The success bound is trivial once D^(4(B+1)) eps >= 1, where B is about 8T/d. Uniform prior: sibling theorem.")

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
  (source := "OpenAI Math (2026): some smooth, compactly supported density on R^3 has an optimal plan but no Monge optimizer for the 3-marginal Coulomb cost, with equal Monge and Kantorovich infima.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.Symplectic.SymmetricPolar.symmetric_polar_gromov_width
  (pillar := "classical-pde")
  (source := "OpenAI Math (2026): exact Gromov width c_G(K x K*) = 4 and symplectic ball embeddings for all centrally symmetric convex bodies in R^n (n >= 2).")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.Physics.CondensedMatter.CriticalSK.critical_mixing_lower_bounds
  (pillar := "many-body-condensed")
  (source := "OpenAI Math (2026): for every eps > 0, high-probability n^(2/3-eps) continuous and n^(5/3-eps) discrete Glauber mixing time lower bounds for the critical Sherrington-Kirkpatrick model.")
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
  (source := "OpenAI Math (2026), released Lean theorem: entangled players win at least a fraction omega + delta of k parallel rounds with chance at most exp(-c delta^13 k/(1 + log(|A||B|))), c > 0 universal.")
  (grade := whole)
  (axioms := [])
  (not_verified := "The better rate delta^5 of OpenAI's paper on the same theorem, and a stated value for the constant c.")

headline_scope PhysProof.GridQuantumState.uniform_subvolume_square
  (pillar := "quantum-info")
  (source := "OpenAI Math (2026): for 2D grid Hamiltonians with a uniform gap, some C and some e < 1 (set by q, J and the gap) bound square-box ground-state entropy by C * n^(1+e).")
  (grade := clauses "2D gapped S<=C*n^(1+e), some e<1; not O(n) area law")
  (axioms := [])
  (not_verified := "The area law S <= C*n, the bound for every small e (the proof's e is within 1e-60 of 1), useful constants, and regions other than square boxes.")

assert_headline_scope_count 23

/--
info:
-/
#guard_msgs (whitespace := lax) in
#headline_scope_flags

add_to_phys_tag "PP-0182" "Brenier 1/3 stability" PhysProof.Analysis.Measure.BrenierStability.brenier_one_third_stability
add_to_phys_tier kernel_pure "operator-spectral" PhysProof.Analysis.Measure.BrenierStability.brenier_one_third_stability
add_to_lit_ref BIB "OpenAIMath2026" "1/3 W2 Holder bound" PhysProof.Analysis.Measure.BrenierStability.brenier_one_third_stability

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
add_to_lit_ref BIB "OpenAIMath2026" "n^(2/3-e) & n^(5/3-e) lb" PhysProof.Physics.CondensedMatter.CriticalSK.critical_mixing_lower_bounds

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
add_to_lit_ref BIB "OpenAIMath2026" "Vendored OpenAI proof" PhysProof.EntangledGames.threshold_parallel_repetition

add_to_phys_tag "PP-0208" "2D gapped subvolume" PhysProof.GridQuantumState.uniform_subvolume_square
add_to_phys_tier kernel_pure "quantum-info" PhysProof.GridQuantumState.uniform_subvolume_square
add_to_lit_ref BIB "OpenAIMath2026" "S<=C*n^(1+e), some e<1" PhysProof.GridQuantumState.uniform_subvolume_square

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

section PremiseWitnesses

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal BigOperators ComplexConjugate InnerProductSpace

noncomputable def bernUniformBool : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

local instance : IsProbabilityMeasure bernUniformBool where
  measure_univ := by
    simp only [bernUniformBool, Measure.add_apply, Measure.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1

noncomputable def bernoulliZMeasure : Measure (ℤ → Bool) :=
  Measure.infinitePi (fun _ : ℤ => bernUniformBool)

local instance : IsProbabilityMeasure bernoulliZMeasure :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℤ => bernUniformBool)))

def bernoulliShift : (ℤ → Bool) ≃ᵐ (ℤ → Bool) where
  toFun ω n := ω (n + 1)
  invFun ω n := ω (n - 1)
  left_inv ω := funext fun n => by simp
  right_inv ω := funext fun n => by simp
  measurable_toFun := measurable_pi_iff.mpr fun n => measurable_pi_apply (n + 1)
  measurable_invFun := measurable_pi_iff.mpr fun n => measurable_pi_apply (n - 1)

private lemma bernoulliShift_timeMap (n : ℤ) (ω : ℤ → Bool) (k : ℤ) :
    OAI.Rokhlin.timeMap bernoulliShift n ω k = ω (k + n) := by
  induction n using Int.induction_on generalizing ω k with
  | zero =>
    simp [OAI.Rokhlin.timeMap]
  | succ m ih =>
    have hpow : ((bernoulliShift.toEquiv : Equiv.Perm (ℤ → Bool)) ^ ((m : ℤ) + 1)) ω =
        bernoulliShift (((bernoulliShift.toEquiv : Equiv.Perm (ℤ → Bool)) ^ (m : ℤ)) ω) := by
      rw [add_comm, zpow_add, zpow_one]; rfl
    change (((bernoulliShift.toEquiv : Equiv.Perm (ℤ → Bool)) ^ ((m : ℤ) + 1)) ω) k = _
    rw [hpow]
    change OAI.Rokhlin.timeMap bernoulliShift m ω (k + 1) = ω (k + ((m : ℤ) + 1))
    rw [ih]
    congr 1; ring
  | pred m ih =>
    have hpow : ((bernoulliShift.toEquiv : Equiv.Perm (ℤ → Bool)) ^ (-(m : ℤ) - 1)) ω =
        bernoulliShift.symm (((bernoulliShift.toEquiv : Equiv.Perm (ℤ → Bool)) ^ (-(m : ℤ))) ω) := by
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one]; rfl
    change (((bernoulliShift.toEquiv : Equiv.Perm (ℤ → Bool)) ^ (-(m : ℤ) - 1)) ω) k = _
    rw [hpow]
    change OAI.Rokhlin.timeMap bernoulliShift (-(m : ℤ)) ω (k - 1) = ω (k + (-(m : ℤ) - 1))
    rw [ih]
    congr 1; ring

private def resBool (s : Finset ℤ) : (ℤ → Bool) → (s → Bool) :=
  fun ω i => ω i.1

private def isFinCylinder (A : Set (ℤ → Bool)) : Prop :=
  ∃ (s : Finset ℤ) (S : Set (s → Bool)), A = resBool s ⁻¹' S

private lemma isFinCylinder_empty : isFinCylinder ∅ :=
  ⟨∅, ∅, by simp⟩

private lemma isFinCylinder_compl {A : Set (ℤ → Bool)} (h : isFinCylinder A) :
    isFinCylinder Aᶜ := by
  obtain ⟨s, S, rfl⟩ := h
  exact ⟨s, Sᶜ, rfl⟩

private lemma isFinCylinder_union {A B : Set (ℤ → Bool)}
    (hA : isFinCylinder A) (hB : isFinCylinder B) : isFinCylinder (A ∪ B) := by
  classical
  obtain ⟨s₁, S₁, rfl⟩ := hA
  obtain ⟨s₂, S₂, rfl⟩ := hB
  let s := s₁ ∪ s₂
  let p₁ : (s → Bool) → (s₁ → Bool) := fun f i => f ⟨i.1, Finset.mem_union_left _ i.2⟩
  let p₂ : (s → Bool) → (s₂ → Bool) := fun f i => f ⟨i.1, Finset.mem_union_right _ i.2⟩
  refine ⟨s, p₁ ⁻¹' S₁ ∪ p₂ ⁻¹' S₂, ?_⟩
  ext ω; rfl

private lemma isFinCylinder_inter {A B : Set (ℤ → Bool)}
    (hA : isFinCylinder A) (hB : isFinCylinder B) : isFinCylinder (A ∩ B) := by
  classical
  obtain ⟨s₁, S₁, rfl⟩ := hA
  obtain ⟨s₂, S₂, rfl⟩ := hB
  let s := s₁ ∪ s₂
  let p₁ : (s → Bool) → (s₁ → Bool) := fun f i => f ⟨i.1, Finset.mem_union_left _ i.2⟩
  let p₂ : (s → Bool) → (s₂ → Bool) := fun f i => f ⟨i.1, Finset.mem_union_right _ i.2⟩
  refine ⟨s, p₁ ⁻¹' S₁ ∩ p₂ ⁻¹' S₂, ?_⟩
  ext ω; rfl

private lemma resBool_measurable (s : Finset ℤ) : Measurable (resBool s) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply i.1

private lemma isFinCylinder_measurableSet {A : Set (ℤ → Bool)} (h : isFinCylinder A) :
    MeasurableSet A := by
  obtain ⟨s, S, rfl⟩ := h
  exact (MeasurableSet.of_discrete (s := S)).preimage (resBool_measurable s)

private lemma bernoulli_cylinder_mixing {A B : Set (ℤ → Bool)}
    (hA : isFinCylinder A) (hB : isFinCylinder B) :
    ∀ᶠ n : ℤ in comap Int.natAbs atTop,
      bernoulliZMeasure (A ∩ OAI.Rokhlin.timeMap bernoulliShift n ⁻¹' B) =
        bernoulliZMeasure A * bernoulliZMeasure B := by
  classical
  obtain ⟨s₁, S₁, rfl⟩ := hA
  obtain ⟨s₂, S₂, rfl⟩ := hB
  let M : ℕ := (s₁.sup Int.natAbs) + (s₂.sup Int.natAbs) + 1
  have hev : ∀ n : ℤ, M ≤ n.natAbs →
      bernoulliZMeasure (resBool s₁ ⁻¹' S₁ ∩
        OAI.Rokhlin.timeMap bernoulliShift n ⁻¹' (resBool s₂ ⁻¹' S₂)) =
        bernoulliZMeasure (resBool s₁ ⁻¹' S₁) * bernoulliZMeasure (resBool s₂ ⁻¹' S₂) := by
    intro n hn
    let s₂' : Finset ℤ := s₂.image (· + n)
    have hdisj : Disjoint s₁ s₂' := by
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      rcases Finset.mem_image.mp hi₂ with ⟨j, hj, rfl⟩
      have h1 : (j + n).natAbs ≤ s₁.sup Int.natAbs := Finset.le_sup hi₁
      have h2 : j.natAbs ≤ s₂.sup Int.natAbs := Finset.le_sup hj
      have htri : n.natAbs ≤ (j + n).natAbs + j.natAbs := by
        have := Int.natAbs_add_le (j + n) (-j)
        simpa [add_sub_cancel_left] using this
      omega
    have hpre : ∀ (f : s₁ → Bool) (g : s₂ → Bool),
        bernoulliZMeasure (resBool s₁ ⁻¹' {f} ∩
          OAI.Rokhlin.timeMap bernoulliShift n ⁻¹' (resBool s₂ ⁻¹' {g})) =
        bernoulliZMeasure (resBool s₁ ⁻¹' {f}) * bernoulliZMeasure (resBool s₂ ⁻¹' {g}) := by
      intro f g
      have hset : resBool s₁ ⁻¹' {f} ∩
          OAI.Rokhlin.timeMap bernoulliShift n ⁻¹' (resBool s₂ ⁻¹' {g}) =
          Set.pi ((s₁ ∪ s₂' : Finset ℤ) : Set ℤ) (fun k =>
            if hk : k ∈ s₁ then {f ⟨k, hk⟩}
            else if hk' : k - n ∈ s₂ then {g ⟨k - n, hk'⟩} else Set.univ) := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
          Set.mem_pi, Finset.mem_coe, Finset.mem_union, s₂', Finset.mem_image]
        constructor
        · rintro ⟨hf, hg⟩ k hk
          rcases hk with hk₁ | ⟨j, hj, rfl⟩
          · simp only [hk₁, ↓reduceDIte, Set.mem_singleton_iff]
            exact congrFun hf ⟨k, hk₁⟩
          · have hnot : j + n ∉ s₁ := fun hc => Finset.disjoint_left.mp hdisj hc
              (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
            simp only [hnot, ↓reduceDIte, add_sub_cancel_right, hj, Set.mem_singleton_iff]
            have := congrFun hg ⟨j, hj⟩
            simpa [resBool, bernoulliShift_timeMap] using this
        · intro hall
          refine ⟨funext fun i => ?_, funext fun j => ?_⟩
          · have hi := hall i.1 (Or.inl i.2)
            simpa [resBool, i.2] using hi
          · have hnot : j.1 + n ∉ s₁ := fun hc => Finset.disjoint_left.mp hdisj hc
              (Finset.mem_image.mpr ⟨j.1, j.2, rfl⟩)
            have hj := hall (j.1 + n) (Or.inr ⟨j.1, j.2, rfl⟩)
            simp only [hnot, ↓reduceDIte, add_sub_cancel_right, j.2, Set.mem_singleton_iff] at hj
            simpa [resBool, bernoulliShift_timeMap] using hj
      have hA_pi : resBool s₁ ⁻¹' {f} =
          Set.pi (s₁ : Set ℤ) (fun k => if hk : k ∈ s₁ then {f ⟨k, hk⟩} else Set.univ) := by
        ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Finset.mem_coe]
        constructor
        · intro hf k hk; simp [hk, show ω k = f ⟨k, hk⟩ from congrFun hf ⟨k, hk⟩]
        · intro h; exact funext fun i => by simpa [resBool, i.2] using h i.1 i.2
      have hB_pi : resBool s₂ ⁻¹' {g} =
          Set.pi (s₂ : Set ℤ) (fun k => if hk : k ∈ s₂ then {g ⟨k, hk⟩} else Set.univ) := by
        ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Finset.mem_coe]
        constructor
        · intro hg k hk; simp [hk, show ω k = g ⟨k, hk⟩ from congrFun hg ⟨k, hk⟩]
        · intro h; exact funext fun i => by simpa [resBool, i.2] using h i.1 i.2
      rw [hset, hA_pi, hB_pi, bernoulliZMeasure,
        Measure.infinitePi_pi (fun _ => bernUniformBool) (fun _ _ => MeasurableSet.of_discrete),
        Measure.infinitePi_pi (fun _ => bernUniformBool) (fun _ _ => MeasurableSet.of_discrete),
        Measure.infinitePi_pi (fun _ => bernUniformBool) (fun _ _ => MeasurableSet.of_discrete),
        Finset.prod_union hdisj]
      congr 1
      · refine Finset.prod_congr rfl fun k hk => by simp [hk]
      · rw [Finset.prod_image (fun a _ b _ h => by linarith)]
        refine Finset.prod_congr rfl fun j hj => ?_
        have hnot : j + n ∉ s₁ := fun hc => Finset.disjoint_left.mp hdisj hc
          (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
        simp [hnot, hj, add_sub_cancel_right]
    let F₁ : Finset (s₁ → Bool) := S₁.toFinset
    let F₂ : Finset (s₂ → Bool) := S₂.toFinset
    have hA_eq : resBool s₁ ⁻¹' S₁ = ⋃ f ∈ F₁, resBool s₁ ⁻¹' {f} := by
      ext ω; simp [F₁]
    have hB_eq : resBool s₂ ⁻¹' S₂ = ⋃ g ∈ F₂, resBool s₂ ⁻¹' {g} := by
      ext ω; simp [F₂]
    have hAB_eq : resBool s₁ ⁻¹' S₁ ∩
        OAI.Rokhlin.timeMap bernoulliShift n ⁻¹' (resBool s₂ ⁻¹' S₂) =
        ⋃ p ∈ F₁ ×ˢ F₂,
          (resBool s₁ ⁻¹' {p.1} ∩
            OAI.Rokhlin.timeMap bernoulliShift n ⁻¹' (resBool s₂ ⁻¹' {p.2})) := by
      ext ω; simp [F₁, F₂]
    have hA_m : bernoulliZMeasure (resBool s₁ ⁻¹' S₁) =
        ∑ f ∈ F₁, bernoulliZMeasure (resBool s₁ ⁻¹' {f}) := by
      rw [hA_eq, measure_biUnion_finset]
      · intro f₁ _ f₂ _ hne
        exact Set.disjoint_left.mpr fun ω h1 h2 => hne (h1.symm.trans h2)
      · intro f _; exact (MeasurableSet.of_discrete (s := {f})).preimage (resBool_measurable s₁)
    have hB_m : bernoulliZMeasure (resBool s₂ ⁻¹' S₂) =
        ∑ g ∈ F₂, bernoulliZMeasure (resBool s₂ ⁻¹' {g}) := by
      rw [hB_eq, measure_biUnion_finset]
      · intro g₁ _ g₂ _ hne
        exact Set.disjoint_left.mpr fun ω h1 h2 => hne (h1.symm.trans h2)
      · intro g _; exact (MeasurableSet.of_discrete (s := {g})).preimage (resBool_measurable s₂)
    rw [hAB_eq, measure_biUnion_finset]
    · rw [hA_m, hB_m, Finset.sum_mul_sum, ← Finset.sum_product']
      exact Finset.sum_congr rfl fun p _ => hpre p.1 p.2
    · intro p₁ _ p₂ _ hne
      refine Set.disjoint_left.mpr fun ω h1 h2 => hne (Prod.ext ?_ ?_)
      · exact h1.1.symm.trans h2.1
      · exact h1.2.symm.trans h2.2
    · intro p _
      have hm1 := (MeasurableSet.of_discrete (s := {p.1})).preimage (resBool_measurable s₁)
      have hm2 := (MeasurableSet.of_discrete (s := {p.2})).preimage (resBool_measurable s₂)
      have hmt : Measurable (OAI.Rokhlin.timeMap bernoulliShift n) :=
        measurable_pi_iff.mpr fun k => by
          simpa [bernoulliShift_timeMap] using measurable_pi_apply (k + n)
      exact hm1.inter (hm2.preimage hmt)
  exact Filter.mem_of_superset (Filter.preimage_mem_comap (Filter.eventually_ge_atTop M)) hev

private lemma bernoulli_approx_by_cylinder {A : Set (ℤ → Bool)} (hA : MeasurableSet A) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ C : Set (ℤ → Bool), isFinCylinder C ∧
      bernoulliZMeasure (symmDiff A C) ≤ ε := by
  let S : MeasurableSpace (ℤ → Bool) :=
    { MeasurableSet' := fun E => MeasurableSet E ∧ ∀ ε : ℝ≥0∞, 0 < ε →
        ∃ C, isFinCylinder C ∧ bernoulliZMeasure (symmDiff E C) ≤ ε
      measurableSet_empty := ⟨MeasurableSet.empty, fun ε _ => ⟨∅, isFinCylinder_empty, by simp⟩⟩
      measurableSet_compl := fun E hE => ⟨hE.1.compl, fun ε hε => by
        obtain ⟨C, hC, hle⟩ := hE.2 ε hε
        refine ⟨Cᶜ, isFinCylinder_compl hC, ?_⟩
        have hsd : symmDiff Eᶜ Cᶜ = symmDiff E C := by ext ω; simp [symmDiff_def]; tauto
        rwa [hsd]⟩
      measurableSet_iUnion := fun f hf => ⟨MeasurableSet.iUnion (fun n => (hf n).1), fun ε hε => by
        have hpos : ∀ n : ℕ, 0 < ε / (2 ^ (n + 2) : ℝ≥0∞) := fun n =>
          ENNReal.div_pos hε.ne' (ENNReal.pow_ne_top (by norm_num))
        choose C hC hle using fun n => (hf n).2 (ε / (2 ^ (n + 2) : ℝ≥0∞)) (hpos n)
        have hpart : Tendsto (fun N : ℕ => bernoulliZMeasure (⋃ n ∈ Finset.range N, f n))
            atTop (𝓝 (bernoulliZMeasure (⋃ n : ℕ, f n))) := by
          have hmon : Monotone (fun N : ℕ => ⋃ n ∈ Finset.range N, f n) := by
            intro a b hab ω hω
            rcases Set.mem_iUnion₂.mp hω with ⟨n, hn, hfn⟩
            exact Set.mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hn) hab), hfn⟩
          have hun : (⋃ N : ℕ, ⋃ n ∈ Finset.range N, f n) = ⋃ n : ℕ, f n := by
            ext ω; simp only [Set.mem_iUnion, Finset.mem_range]
            exact ⟨fun ⟨_, n, _, h⟩ => ⟨n, h⟩, fun ⟨n, h⟩ => ⟨n + 1, n, Nat.lt_succ_self n, h⟩⟩
          rw [← hun]
          exact tendsto_measure_iUnion_atTop hmon
        by_cases h0 : bernoulliZMeasure (⋃ n : ℕ, f n) = 0
        · refine ⟨∅, isFinCylinder_empty, ?_⟩
          rw [show symmDiff (⋃ n : ℕ, f n) ∅ = ⋃ n : ℕ, f n by ext ω; simp [symmDiff_def], h0]
          exact bot_le
        · have hlt : bernoulliZMeasure (⋃ n : ℕ, f n) - ε / 2 < bernoulliZMeasure (⋃ n : ℕ, f n) :=
            ENNReal.sub_lt_self (measure_ne_top _ _) h0
              (ENNReal.div_pos hε.ne' (by norm_num)).ne'
          obtain ⟨N, hN⟩ := (hpart.eventually (Ioi_mem_nhds hlt)).exists
          let D : Set (ℤ → Bool) := ⋃ n ∈ Finset.range N, C n
          have hD : isFinCylinder D := by
            clear hN hle hf hpart hlt h0
            have hD_aux : ∀ m : ℕ, isFinCylinder (⋃ n ∈ Finset.range m, C n) := fun m => by
              induction m with
              | zero => simpa using isFinCylinder_empty
              | succ k ih =>
                have heq : (⋃ n ∈ Finset.range (k + 1), C n) =
                    (⋃ n ∈ Finset.range k, C n) ∪ C k := by
                  ext ω
                  simp only [Finset.range_add_one, Finset.mem_insert, Set.mem_iUnion,
                    Set.mem_union]
                  constructor
                  · rintro ⟨n, rfl | hmem, hω⟩
                    · exact Or.inr hω
                    · exact Or.inl ⟨n, hmem, hω⟩
                  · rintro (⟨n, hmem, hω⟩ | hω)
                    · exact ⟨n, Or.inr hmem, hω⟩
                    · exact ⟨k, Or.inl rfl, hω⟩
                rw [heq]
                exact isFinCylinder_union ih (hC k)
            exact hD_aux N
          refine ⟨D, hD, ?_⟩
          have hsub : symmDiff (⋃ n : ℕ, f n) D ⊆
              ((⋃ n : ℕ, f n) \ (⋃ n ∈ Finset.range N, f n)) ∪
              ⋃ n ∈ Finset.range N, symmDiff (f n) (C n) := by
            intro ω hω
            rcases hω with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · by_cases hmem : ω ∈ ⋃ n ∈ Finset.range N, f n
              · rcases Set.mem_iUnion₂.mp hmem with ⟨n, hn, hfn⟩
                exact Or.inr (Set.mem_iUnion₂.mpr ⟨n, hn, Or.inl ⟨hfn, fun hc =>
                  h2 (Set.mem_iUnion₂.mpr ⟨n, hn, hc⟩)⟩⟩)
              · exact Or.inl ⟨h1, hmem⟩
            · rcases Set.mem_iUnion₂.mp h1 with ⟨n, hn, hcn⟩
              exact Or.inr (Set.mem_iUnion₂.mpr ⟨n, hn, Or.inr ⟨hcn, fun hf =>
                h2 (Set.mem_iUnion.mpr ⟨n, hf⟩)⟩⟩)
          have htail : bernoulliZMeasure ((⋃ n : ℕ, f n) \ (⋃ n ∈ Finset.range N, f n)) ≤ ε / 2 := by
            have hsub_u : (⋃ n ∈ Finset.range N, f n) ⊆ ⋃ n : ℕ, f n :=
              Set.iUnion₂_subset fun n _ => Set.subset_iUnion f n
            have hmeas_u : MeasurableSet (⋃ n ∈ Finset.range N, f n) :=
              (Finset.range N).measurableSet_biUnion fun n _ => (hf n).1
            rw [measure_diff hsub_u hmeas_u.nullMeasurableSet (measure_ne_top _ _)]
            exact tsub_le_iff_tsub_le.mpr hN.le
          have hfin_u : bernoulliZMeasure (⋃ n ∈ Finset.range N, symmDiff (f n) (C n)) ≤ ε / 2 := by
            calc bernoulliZMeasure (⋃ n ∈ Finset.range N, symmDiff (f n) (C n))
                ≤ ∑ n ∈ Finset.range N, bernoulliZMeasure (symmDiff (f n) (C n)) :=
                  measure_biUnion_finset_le _ _
              _ ≤ ∑ n ∈ Finset.range N, ε / (2 ^ (n + 2) : ℝ≥0∞) :=
                  Finset.sum_le_sum fun n _ => hle n
              _ ≤ ∑' n : ℕ, ε / (2 ^ (n + 2) : ℝ≥0∞) :=
                  ENNReal.sum_le_tsum _
              _ = ε / 2 := by
                  simp_rw [div_eq_mul_inv, ENNReal.tsum_mul_left]
                  have hgeom : (∑' n : ℕ, ((2 ^ (n + 2) : ℝ≥0∞))⁻¹) = (2 : ℝ≥0∞)⁻¹ := by
                    have hsplit : ∀ n : ℕ, ((2 ^ (n + 2) : ℝ≥0∞))⁻¹ =
                        (4 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹) ^ n := fun n => by
                      rw [pow_add, ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by norm_num)),
                        ENNReal.inv_pow, mul_comm]
                      norm_num
                    simp_rw [hsplit, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
                    have h1 : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
                      rw [ENNReal.sub_eq_of_eq_add (by norm_num)]
                      rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
                    rw [h1, inv_inv, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
                      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
                      mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
                  rw [hgeom]
          calc bernoulliZMeasure (symmDiff (⋃ n : ℕ, f n) D)
              ≤ bernoulliZMeasure ((⋃ n : ℕ, f n) \ (⋃ n ∈ Finset.range N, f n)) +
                bernoulliZMeasure (⋃ n ∈ Finset.range N, symmDiff (f n) (C n)) :=
                le_trans (measure_mono hsub) (measure_union_le _ _)
            _ ≤ ε / 2 + ε / 2 := add_le_add htail hfin_u
            _ = ε := ENNReal.add_halves ε ⟩ }
  have hle_m : (MeasurableSpace.pi : MeasurableSpace (ℤ → Bool)) ≤ S := by
    refine iSup_le fun i => ?_
    rintro E ⟨T, hT, rfl⟩
    refine ⟨hT.preimage (measurable_pi_apply i), fun ε _ => ?_⟩
    refine ⟨resBool {i} ⁻¹' (fun f => f ⟨i, Finset.mem_singleton_self i⟩) ⁻¹' T,
      ⟨{i}, (fun f => f ⟨i, Finset.mem_singleton_self i⟩) ⁻¹' T, rfl⟩, ?_⟩
    have heq : resBool {i} ⁻¹' ((fun f => f ⟨i, Finset.mem_singleton_self i⟩) ⁻¹' T) =
        Function.eval i ⁻¹' T := rfl
    rw [heq, symmDiff_self]
    exact show bernoulliZMeasure ∅ ≤ ε by rw [measure_empty]; exact bot_le
  exact (hle_m A hA).2

theorem bernoulliShift_isMixing :
    OAI.Rokhlin.IsMixing bernoulliZMeasure bernoulliShift := by
  intro A B hA hB
  rw [ENNReal.tendsto_nhds (by
    exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
  intro ε hε
  let δ : ℝ≥0∞ := min (ε / 4) 1
  have hδ : 0 < δ := lt_min (ENNReal.div_pos hε.ne' (by norm_num)) one_pos
  obtain ⟨A', hA', hdA⟩ := bernoulli_approx_by_cylinder hA δ hδ
  obtain ⟨B', hB', hdB⟩ := bernoulli_approx_by_cylinder hB δ hδ
  have hmp_n : ∀ n : ℤ, MeasurePreserving (OAI.Rokhlin.timeMap bernoulliShift n)
      bernoulliZMeasure bernoulliZMeasure := by
    intro n
    have hshift_mp : MeasurePreserving bernoulliShift bernoulliZMeasure bernoulliZMeasure :=
      ⟨bernoulliShift.measurable, by
        have hi : iIndepFun (fun k : ℤ => (@Function.eval ℤ (fun _ => Bool) k))
            bernoulliZMeasure := iIndepFun_infinitePi (fun _ : ℤ => measurable_id)
        have hh := (hi.precomp (Equiv.addRight (1 : ℤ)).injective).map_fun_eq_infinitePi_map
          (fun (k : ℤ) => measurable_pi_apply (k + 1))
        change Measure.map (fun ω : ℤ → Bool => fun k : ℤ => ω (k + 1))
          (Measure.infinitePi fun _ : ℤ => bernUniformBool) = _
        simpa only [bernoulliZMeasure, Measure.infinitePi_map_eval, Function.eval] using hh⟩
    induction n using Int.induction_on with
    | zero => exact MeasurePreserving.id _
    | succ m ih =>
      have : OAI.Rokhlin.timeMap bernoulliShift ((m : ℤ) + 1) =
          bernoulliShift ∘ OAI.Rokhlin.timeMap bernoulliShift m := by
        funext ω; funext k
        rw [bernoulliShift_timeMap]
        change ω (k + ((m : ℤ) + 1)) = OAI.Rokhlin.timeMap bernoulliShift m ω (k + 1)
        rw [bernoulliShift_timeMap]; congr 1; ring
      rw [this]; exact hshift_mp.comp ih
    | pred m ih =>
      have hinv_mp : MeasurePreserving bernoulliShift.symm bernoulliZMeasure bernoulliZMeasure :=
        hshift_mp.symm bernoulliShift
      have : OAI.Rokhlin.timeMap bernoulliShift (-(m : ℤ) - 1) =
          bernoulliShift.symm ∘ OAI.Rokhlin.timeMap bernoulliShift (-(m : ℤ)) := by
        funext ω; funext k
        rw [bernoulliShift_timeMap]
        change ω (k + (-(m : ℤ) - 1)) = OAI.Rokhlin.timeMap bernoulliShift (-(m : ℤ)) ω (k - 1)
        rw [bernoulliShift_timeMap]; congr 1; ring
      rw [this]; exact hinv_mp.comp ih
  filter_upwards [bernoulli_cylinder_mixing hA' hB'] with n hcyl
  have hsym_inter : bernoulliZMeasure (symmDiff (A ∩ OAI.Rokhlin.timeMap bernoulliShift n ⁻¹' B)
      (A' ∩ OAI.Rokhlin.timeMap bernoulliShift n ⁻¹' B')) ≤ 2 * δ := by
    have hsub : symmDiff (A ∩ OAI.Rokhlin.timeMap bernoulliShift n ⁻¹' B)
        (A' ∩ OAI.Rokhlin.timeMap bernoulliShift n ⁻¹' B') ⊆
        symmDiff A A' ∪ OAI.Rokhlin.timeMap bernoulliShift n ⁻¹' symmDiff B B' := by
      intro ω hω
      rcases hω with ⟨⟨ha, hb⟩, hnot⟩ | ⟨⟨ha', hb'⟩, hnot⟩
      · by_cases h : ω ∈ A'
        · exact Or.inr (Or.inl ⟨hb, fun hb' => hnot ⟨h, hb'⟩⟩)
        · exact Or.inl (Or.inl ⟨ha, h⟩)
      · by_cases h : ω ∈ A
        · exact Or.inr (Or.inr ⟨hb', fun hb => hnot ⟨h, hb⟩⟩)
        · exact Or.inl (Or.inr ⟨ha', h⟩)
    calc bernoulliZMeasure (symmDiff (A ∩ OAI.Rokhlin.timeMap bernoulliShift n ⁻¹' B)
            (A' ∩ OAI.Rokhlin.timeMap bernoulliShift n ⁻¹' B'))
        ≤ bernoulliZMeasure (symmDiff A A') +
          bernoulliZMeasure (OAI.Rokhlin.timeMap bernoulliShift n ⁻¹' symmDiff B B') :=
          le_trans (measure_mono hsub) (measure_union_le _ _)
      _ = bernoulliZMeasure (symmDiff A A') + bernoulliZMeasure (symmDiff B B') := by
          rw [(hmp_n n).measure_preimage (hB.symmDiff (isFinCylinder_measurableSet hB')).nullMeasurableSet]
      _ ≤ δ + δ := add_le_add hdA hdB
      _ = 2 * δ := (two_mul δ).symm
  have hdiff_set : ∀ (X Y : Set (ℤ → Bool)),
      bernoulliZMeasure X ≤ bernoulliZMeasure Y + bernoulliZMeasure (symmDiff X Y) := fun X Y =>
    calc bernoulliZMeasure X ≤ bernoulliZMeasure (Y ∪ symmDiff X Y) :=
          measure_mono (fun ω hω => by by_cases h : ω ∈ Y; exact Or.inl h; exact Or.inr (Or.inl ⟨hω, h⟩))
      _ ≤ bernoulliZMeasure Y + bernoulliZMeasure (symmDiff X Y) := measure_union_le _ _
  have h1 := hdiff_set (A ∩ OAI.Rokhlin.timeMap bernoulliShift n ⁻¹' B)
    (A' ∩ OAI.Rokhlin.timeMap bernoulliShift n ⁻¹' B')
  have h2 := hdiff_set (A' ∩ OAI.Rokhlin.timeMap bernoulliShift n ⁻¹' B')
    (A ∩ OAI.Rokhlin.timeMap bernoulliShift n ⁻¹' B)
  have hA1 := hdiff_set A' A
  have hA2 := hdiff_set A A'
  have hB1 := hdiff_set B' B
  have hB2 := hdiff_set B B'
  have h4δ : 4 * δ ≤ ε := by
    calc 4 * δ ≤ 4 * (ε / 4) := by gcongr; exact min_le_left _ _
      _ = ε := ENNReal.mul_div_cancel (by norm_num) (by norm_num)
  have hprod_u : bernoulliZMeasure A' * bernoulliZMeasure B' ≤
      bernoulliZMeasure A * bernoulliZMeasure B + 2 * δ := by
    have hμA1 : bernoulliZMeasure A ≤ 1 := prob_le_one
    have hμB1 : bernoulliZMeasure B ≤ 1 := prob_le_one
    have hμB'1 : bernoulliZMeasure B' ≤ 1 := prob_le_one
    calc bernoulliZMeasure A' * bernoulliZMeasure B'
        ≤ (bernoulliZMeasure A + δ) * bernoulliZMeasure B' := by
          gcongr; exact le_trans hA1 (by gcongr; simpa [symmDiff_comm] using hdA)
      _ = bernoulliZMeasure A * bernoulliZMeasure B' + δ * bernoulliZMeasure B' := add_mul _ _ _
      _ ≤ bernoulliZMeasure A * (bernoulliZMeasure B + δ) + δ * 1 := by
          gcongr
          exact le_trans hB1 (by gcongr; simpa [symmDiff_comm] using hdB)
      _ = bernoulliZMeasure A * bernoulliZMeasure B + bernoulliZMeasure A * δ + δ := by
          rw [mul_add, mul_one, add_assoc]
      _ ≤ bernoulliZMeasure A * bernoulliZMeasure B + 1 * δ + δ := by gcongr
      _ = bernoulliZMeasure A * bernoulliZMeasure B + 2 * δ := by rw [one_mul, add_assoc, two_mul]
  have hprod_l : bernoulliZMeasure A * bernoulliZMeasure B ≤
      bernoulliZMeasure A' * bernoulliZMeasure B' + 2 * δ := by
    have hμA'1 : bernoulliZMeasure A' ≤ 1 := prob_le_one
    have hμB1 : bernoulliZMeasure B ≤ 1 := prob_le_one
    calc bernoulliZMeasure A * bernoulliZMeasure B
        ≤ (bernoulliZMeasure A' + δ) * bernoulliZMeasure B := by
          gcongr; exact le_trans hA2 (by gcongr)
      _ = bernoulliZMeasure A' * bernoulliZMeasure B + δ * bernoulliZMeasure B := add_mul _ _ _
      _ ≤ bernoulliZMeasure A' * (bernoulliZMeasure B' + δ) + δ * 1 := by
          gcongr; exact le_trans hB2 (by gcongr)
      _ = bernoulliZMeasure A' * bernoulliZMeasure B' + bernoulliZMeasure A' * δ + δ := by
          rw [mul_add, mul_one, add_assoc]
      _ ≤ bernoulliZMeasure A' * bernoulliZMeasure B' + 1 * δ + δ := by gcongr
      _ = bernoulliZMeasure A' * bernoulliZMeasure B' + 2 * δ := by rw [one_mul, add_assoc, two_mul]
  refine ⟨?_, ?_⟩
  · refine tsub_le_iff_right.mpr ?_
    calc bernoulliZMeasure A * bernoulliZMeasure B
        ≤ bernoulliZMeasure A' * bernoulliZMeasure B' + 2 * δ := hprod_l
      _ = bernoulliZMeasure (A' ∩ OAI.Rokhlin.timeMap bernoulliShift n ⁻¹' B') + 2 * δ := by rw [hcyl]
      _ ≤ bernoulliZMeasure (A ∩ OAI.Rokhlin.timeMap bernoulliShift n ⁻¹' B) + 2 * δ + 2 * δ := by
          gcongr; exact le_trans h2 (by gcongr; simpa [symmDiff_comm] using hsym_inter)
      _ = bernoulliZMeasure (A ∩ OAI.Rokhlin.timeMap bernoulliShift n ⁻¹' B) + 4 * δ := by
          rw [add_assoc]; congr 1; ring
      _ ≤ bernoulliZMeasure (A ∩ OAI.Rokhlin.timeMap bernoulliShift n ⁻¹' B) + ε := by gcongr
  · calc bernoulliZMeasure (A ∩ OAI.Rokhlin.timeMap bernoulliShift n ⁻¹' B)
        ≤ bernoulliZMeasure (A' ∩ OAI.Rokhlin.timeMap bernoulliShift n ⁻¹' B') + 2 * δ := by
          exact le_trans h1 (by gcongr)
      _ = bernoulliZMeasure A' * bernoulliZMeasure B' + 2 * δ := by rw [hcyl]
      _ ≤ bernoulliZMeasure A * bernoulliZMeasure B + 2 * δ + 2 * δ := by gcongr
      _ = bernoulliZMeasure A * bernoulliZMeasure B + 4 * δ := by
          rw [add_assoc]; congr 1; ring
      _ ≤ bernoulliZMeasure A * bernoulliZMeasure B + ε := by gcongr

theorem bernoulliShift_nontrivial :
    bernoulliShift (fun _ => false) = (fun _ => false) ∧
    bernoulliShift (fun n => n == 0) ≠ (fun n => n == 0) := by
  refine ⟨rfl, fun h => ?_⟩
  have h0 := congrFun h 0
  simp [bernoulliShift] at h0

noncomputable def cantorSystem : OAI.EntropyRateDimension.System Bool where
  ratio _ := 1 / 3
  offset b := if b then 2 / 3 else 0
  weight _ := 1 / 2
  ratio_pos _ := by norm_num
  ratio_lt_one _ := by norm_num
  weight_pos _ := by norm_num
  weight_sum := by simp

theorem cantorSystem_offsets_distinct :
    cantorSystem.offset false ≠ cantorSystem.offset true := by
  simp [cantorSystem]; norm_num

theorem cantorSystem_law_selfSimilar :
    cantorSystem.SelfSimilar (OAI.EntropyRateDimension.Coding.law cantorSystem) :=
  OAI.EntropyRateDimension.Coding.law_selfSimilar cantorSystem

noncomputable def bernoulliHalfKernel (i j : ℕ) : ℂ :=
  if i = j then (1 / 2 : ℂ) else 0

theorem bernoulliHalfKernel_posContraction :
    OAI.Problem336AdditiveD139.PositiveContractionKernel bernoulliHalfKernel := by
  refine ⟨fun i j => ?_, fun S c => ?_⟩
  · unfold bernoulliHalfKernel
    by_cases h : i = j
    · subst h; simp only [↓reduceIte, map_div₀, map_one, map_ofNat]
    · simp [h, Ne.symm h]
  · have hsum : (∑ i : S, ∑ j : S, conj (c i) * bernoulliHalfKernel i.1 j.1 * c j) =
        ∑ i : S, (1 / 2 : ℂ) * (Complex.normSq (c i) : ℂ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp only [bernoulliHalfKernel, ↓reduceIte]
        have : conj (c i) * (1 / 2 : ℂ) * c i = (1 / 2 : ℂ) * (conj (c i) * c i) := by ring
        rw [this, Complex.conj_mul', Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      · intro j _ hji
        have : i.1 ≠ j.1 := fun h => hji (Subtype.ext h.symm)
        simp [bernoulliHalfKernel, this]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum, Complex.re_sum]
    have hre : (∑ i : S, ((1 / 2 : ℂ) * (Complex.normSq (c i) : ℂ)).re) =
        (1 / 2 : ℝ) * ∑ i : S, Complex.normSq (c i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul,
          Complex.ofReal_re]
    rw [hre]
    have hnn : 0 ≤ ∑ i : S, Complex.normSq (c i) :=
      Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    exact ⟨by linarith, by linarith⟩

theorem bernoulliHalfKernel_nontrivial :
    bernoulliHalfKernel 0 0 = 1 / 2 ∧ bernoulliHalfKernel 0 1 = 0 := by
  simp [bernoulliHalfKernel]

private abbrev C2 := EuclideanSpace ℂ (Fin 2)

noncomputable def nilpotentShift2 : OAI.CrouzeixHilbert.Operator C2 :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) ![![0, 1], ![0, 0]]

theorem nilpotentShift2_nonscalar :
    nilpotentShift2 ≠ 0 ∧ nilpotentShift2 * nilpotentShift2 = 0 := by
  refine ⟨fun h => ?_, ?_⟩
  · have h1 := congrArg (fun T : C2 →L[ℂ] C2 => (T (EuclideanSpace.single 1 1)) 0) h
    have hval : (nilpotentShift2 (EuclideanSpace.single 1 1)) 0 = 1 := by
      have hm := congrFun (Matrix.ofLp_toEuclideanCLM
        (![![0, 1], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℂ) (EuclideanSpace.single 1 1)) 0
      simpa [nilpotentShift2, Matrix.mulVec, dotProduct] using hm
    rw [hval] at h1
    exact one_ne_zero h1
  · ext v i
    have hval := congrFun (Matrix.ofLp_toEuclideanCLM
      (![![0, 1], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℂ) (nilpotentShift2 v)) i
    have hval2 := fun j => congrFun (Matrix.ofLp_toEuclideanCLM
      (![![0, 1], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℂ) v) j
    change (nilpotentShift2 (nilpotentShift2 v)) i = 0
    unfold nilpotentShift2 at *
    rw [hval]
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, hval2]

def fgfModelTwo : OAI.FreeGroupFactorMain.Interpolation.Model := .integer 2

theorem fgfModelTwo_valid : fgfModelTwo.Valid := le_rfl

theorem fgfModelTwo_not_infinity : fgfModelTwo ≠ .infinity := by
  intro h; cases h

noncomputable def unitDisk2 : Set (OAI.SymmetricPolar.Position 2) :=
  Metric.closedBall 0 1

theorem unitDisk2_isSymmetricConvexBody :
    OAI.SymmetricPolar.IsSymmetricConvexBody unitDisk2 :=
  ⟨isCompact_closedBall 0 1, convex_closedBall 0 1,
    ⟨0, by simp [unitDisk2, mem_interior_iff_mem_nhds,
      Metric.closedBall_mem_nhds]⟩,
    fun x => by simp [unitDisk2, Metric.mem_closedBall, dist_zero_right]⟩

theorem unitDisk2_nontrivial :
    (0 : OAI.SymmetricPolar.Position 2) ∈ unitDisk2 ∧
    EuclideanSpace.single 0 (1 : ℝ) ∈ unitDisk2 ∧
    EuclideanSpace.single 0 (2 : ℝ) ∉ unitDisk2 := by
  simp [unitDisk2, Metric.mem_closedBall, dist_zero_right, PiLp.norm_single]

noncomputable def trivialVOAFields : OAI.StronglyRationalVOA.StateField ℂ ℂ where
  toFun a :=
    { toFun := fun b => HahnModule.of ℂ (HahnSeries.single (0 : ℤ) (a * b))
      map_add' := fun b₁ b₂ => by
        apply (HahnModule.of ℂ).symm.injective
        ext n
        change (HahnSeries.single (0 : ℤ) (a * (b₁ + b₂))).coeff n =
          (HahnSeries.single (0 : ℤ) (a * b₁)).coeff n +
          (HahnSeries.single (0 : ℤ) (a * b₂)).coeff n
        simp only [HahnSeries.coeff_single, mul_add]
        split_ifs <;> ring
      map_smul' := fun c b => by
        apply (HahnModule.of ℂ).symm.injective
        ext n
        change (HahnSeries.single (0 : ℤ) (a * (c * b))).coeff n =
          c * (HahnSeries.single (0 : ℤ) (a * b)).coeff n
        simp only [HahnSeries.coeff_single]
        split_ifs <;> ring }
  map_add' a₁ a₂ := by
    apply LinearMap.ext; intro b
    apply (HahnModule.of ℂ).symm.injective
    ext n
    change (HahnSeries.single (0 : ℤ) ((a₁ + a₂) * b)).coeff n =
      (HahnSeries.single (0 : ℤ) (a₁ * b)).coeff n +
      (HahnSeries.single (0 : ℤ) (a₂ * b)).coeff n
    simp only [HahnSeries.coeff_single, add_mul]
    split_ifs <;> ring
  map_smul' c a := by
    apply LinearMap.ext; intro b
    apply (HahnModule.of ℂ).symm.injective
    ext n
    change (HahnSeries.single (0 : ℤ) ((c * a) * b)).coeff n =
      c * (HahnSeries.single (0 : ℤ) (a * b)).coeff n
    simp only [HahnSeries.coeff_single]
    split_ifs <;> ring

private lemma trivialVOA_mode (a : ℂ) (n : ℤ) (b : ℂ) :
    OAI.StronglyRationalVOA.mode trivialVOAFields a n b =
      if n = -1 then a * b else 0 := by
  change ((HahnModule.of ℂ).symm
    (HahnModule.of ℂ (HahnSeries.single (0 : ℤ) (a * b)))).coeff (-n - 1) = _
  simp only [Equiv.symm_apply_apply, HahnSeries.coeff_single]
  by_cases h : n = -1
  · subst h; simp
  · have hne : (-n - 1 : ℤ) ≠ 0 := by omega
    simp [h, hne]

noncomputable def trivialCFTTypeVOA : OAI.StronglyRationalVOA.CFTTypeVOA ℂ where
  vacuum := 1
  fields := trivialVOAFields
  vacuum_mode n := by
    apply LinearMap.ext; intro b
    simp only [trivialVOA_mode, one_mul]
    split_ifs <;> simp
  creation a := by simp [trivialVOA_mode]
  creation_truncation a n hn := by
    rw [trivialVOA_mode, if_neg (by omega)]
  jacobi a b c m n k := by
    have hL : (∑ᶠ j : ℕ, Ring.choose (m : ℂ) j •
        OAI.StronglyRationalVOA.mode trivialVOAFields
          (OAI.StronglyRationalVOA.mode trivialVOAFields a (n + j) b) (m + k - j) c) =
        if n ≤ -1 ∧ m + k + n + 1 = -1 then
          Ring.choose (m : ℂ) (-1 - n).toNat • (a * b * c)
        else 0 := by
      simp_rw [trivialVOA_mode]
      by_cases hn : n ≤ -1
      · let j₀ : ℕ := (-1 - n).toNat
        have hj₀_val : (j₀ : ℤ) = -1 - n := by omega
        have hj₀ : n + (j₀ : ℤ) = -1 := by omega
        rw [finsum_eq_single _ j₀ (fun j hj => by
          have : n + (j : ℤ) ≠ -1 := by omega
          simp [this])]
        simp only [hj₀, ↓reduceIte, hn, true_and]
        by_cases hmk : m + k - (j₀ : ℤ) = -1
        · have : m + k + n + 1 = -1 := by omega
          simp only [hmk, this, ↓reduceIte, hn, true_and, mul_assoc, j₀]
        · have : m + k + n + 1 ≠ -1 := by omega
          simp only [hmk, this, ↓reduceIte, hn, true_and, smul_zero]
      · simp only [hn, false_and, ↓reduceIte]
        have : ∀ j : ℕ, n + (j : ℤ) ≠ -1 := fun j => by omega
        simp [this]
    have hR : (∑ᶠ j : ℕ, ((-1 : ℂ) ^ j * Ring.choose (n : ℂ) j) •
        (OAI.StronglyRationalVOA.mode trivialVOAFields a (m + n - j)
          (OAI.StronglyRationalVOA.mode trivialVOAFields b (k + j) c) -
          (-1 : ℂ) ^ n • OAI.StronglyRationalVOA.mode trivialVOAFields b (n + k - j)
            (OAI.StronglyRationalVOA.mode trivialVOAFields a (m + j) c))) =
        (if k ≤ -1 ∧ m + n + k + 1 = -1 then
          ((-1 : ℂ) ^ (-1 - k).toNat * Ring.choose (n : ℂ) (-1 - k).toNat) • (a * (b * c))
        else 0) -
        (if m ≤ -1 ∧ m + n + k + 1 = -1 then
          ((-1 : ℂ) ^ (-1 - m).toNat * Ring.choose (n : ℂ) (-1 - m).toNat * (-1 : ℂ) ^ n) •
            (b * (a * c))
        else 0) := by
      simp_rw [smul_sub, trivialVOA_mode]
      rw [finsum_sub_distrib]
      · congr 1
        · by_cases hk : k ≤ -1
          · let j₁ : ℕ := (-1 - k).toNat
            have hj₁_val : (j₁ : ℤ) = -1 - k := by omega
            have hj₁ : k + (j₁ : ℤ) = -1 := by omega
            rw [finsum_eq_single _ j₁ (fun j hj => by
              have : k + (j : ℤ) ≠ -1 := by omega
              simp [this])]
            simp only [hj₁, ↓reduceIte, hk, true_and]
            by_cases hm : m + n - (j₁ : ℤ) = -1
            · rw [if_pos hm, if_pos (by omega : m + n + k + 1 = -1)]
            · rw [if_neg hm, if_neg (by omega : m + n + k + 1 ≠ -1)]; simp
          · simp only [hk, false_and, ↓reduceIte]
            exact finsum_eq_zero_of_forall_eq_zero fun j => by
              simp [show k + (j : ℤ) ≠ -1 by omega]
        · by_cases hm : m ≤ -1
          · let j₂ : ℕ := (-1 - m).toNat
            have hj₂_val : (j₂ : ℤ) = -1 - m := by omega
            have hj₂ : m + (j₂ : ℤ) = -1 := by omega
            rw [finsum_eq_single _ j₂ (fun j hj => by
              have : m + (j : ℤ) ≠ -1 := by omega
              simp [this])]
            simp only [hj₂, ↓reduceIte, hm, true_and]
            by_cases hk : n + k - (j₂ : ℤ) = -1
            · rw [if_pos hk, if_pos (by omega : m + n + k + 1 = -1)]
              simp only [smul_smul, mul_assoc, j₂]
            · rw [if_neg hk, if_neg (by omega : m + n + k + 1 ≠ -1)]; simp
          · simp only [hm, false_and, ↓reduceIte]
            exact finsum_eq_zero_of_forall_eq_zero fun j => by
              simp [show m + (j : ℤ) ≠ -1 by omega]
      · refine Set.Finite.subset (Set.finite_singleton (-1 - k).toNat) fun j hj => ?_
        by_contra hne
        have : k + (j : ℤ) ≠ -1 := by
          intro heq
          apply hne
          simp only [Set.mem_singleton_iff]
          omega
        simp [Function.mem_support, this] at hj
      · refine Set.Finite.subset (Set.finite_singleton (-1 - m).toNat) fun j hj => ?_
        by_contra hne
        have : m + (j : ℤ) ≠ -1 := by
          intro heq
          apply hne
          simp only [Set.mem_singleton_iff]
          omega
        simp [Function.mem_support, this] at hj
    have hneg_smul : ∀ (r : ℕ) (x : ℂ), (r : ℤ).negOnePow • x = (-1 : ℂ) ^ r * x := by
      intro r x
      rw [Units.smul_def, zsmul_eq_mul, Int.negOnePow_def, zpow_natCast]
      simp
    rw [hL, hR]
    by_cases hsum : m + n + k + 1 = -1
    · have hcomm : b * (a * c) = a * b * c := by ring
      have hassoc : a * (b * c) = a * b * c := by ring
      have hsumL : m + k + n + 1 = -1 := by omega
      simp only [hsum, hsumL, and_true, hcomm, hassoc]
      by_cases hm : m ≤ -1
      · by_cases hn : n ≤ -1
        · have hk : ¬ k ≤ -1 := by omega
          simp only [hm, hn, hk, ↓reduceIte, zero_sub, smul_eq_mul]
          have hchoose : Ring.choose (m : ℂ) (-1 - n).toNat =
              -((-1 : ℂ) ^ (-1 - m).toNat * Ring.choose (n : ℂ) (-1 - m).toNat *
                (-1 : ℂ) ^ n) := by
            let A : ℕ := (-1 - m).toNat
            let B : ℕ := (-1 - n).toNat
            have hA_to : (-1 - m).toNat = A := rfl
            have hB_to : (-1 - n).toNat = B := rfl
            have hm_eq : m = -((A + 1 : ℕ) : ℤ) := by omega
            have hn_eq : n = -((B + 1 : ℕ) : ℤ) := by omega
            rw [hA_to, hB_to, hm_eq, hn_eq]
            simp only [Int.cast_neg, Int.cast_natCast, Ring.choose_neg, hneg_smul]
            have hneg_pow : ∀ r : ℕ, (-1 : ℂ) ^ (-((r + 1 : ℕ) : ℤ)) = (-1 : ℂ) ^ (r + 1) := by
              intro r
              rw [zpow_neg, zpow_natCast, ← inv_pow]
              norm_num
            rw [hneg_pow B]
            have hcast1 : ((A + 1 : ℕ) : ℂ) + (B : ℂ) - 1 = ((A + B : ℕ) : ℂ) := by push_cast; ring
            have hcast2 : ((B + 1 : ℕ) : ℂ) + (A : ℂ) - 1 = ((B + A : ℕ) : ℂ) := by push_cast; ring
            rw [hcast1, hcast2, Ring.choose_natCast, Ring.choose_natCast]
            have hch : Nat.choose (B + A) A = Nat.choose (A + B) B := by
              rw [add_comm B A]; exact Nat.choose_symm_of_eq_add rfl
            rw [hch]
            have ha2 : (-1 : ℂ) ^ A * (-1 : ℂ) ^ A = 1 := by
              rw [← mul_pow]; norm_num
            rw [pow_succ (-1 : ℂ) B]
            calc (-1 : ℂ) ^ B * (Nat.choose (A + B) B : ℂ)
                = 1 * ((-1 : ℂ) ^ B * (Nat.choose (A + B) B : ℂ)) := (one_mul _).symm
              _ = ((-1 : ℂ) ^ A * (-1 : ℂ) ^ A) * ((-1 : ℂ) ^ B * (Nat.choose (A + B) B : ℂ)) := by
                  rw [ha2]
              _ = -((-1 : ℂ) ^ A * ((-1 : ℂ) ^ A * (Nat.choose (A + B) B : ℂ)) *
                  ((-1 : ℂ) ^ B * -1)) := by ring
          rw [hchoose]; ring
        · by_cases hk : k ≤ -1
          · simp only [hm, hn, hk, ↓reduceIte, smul_eq_mul]
            let A : ℕ := (-1 - m).toNat
            let C : ℕ := (-1 - k).toNat
            have hA_to : (-1 - m).toNat = A := rfl
            have hC_to : (-1 - k).toNat = C := rfl
            have hn_eq : n = ((A + C : ℕ) : ℤ) := by omega
            have hch : Nat.choose (A + C) C = Nat.choose (A + C) A :=
              (Nat.choose_symm_of_eq_add (rfl : A + C = A + C)).symm
            have hsign : (-1 : ℂ) ^ C = (-1 : ℂ) ^ A * (-1 : ℂ) ^ (A + C) := by
              rw [pow_add, ← mul_assoc, ← mul_pow]; norm_num
            rw [hA_to, hC_to, hn_eq, Int.cast_natCast, zpow_natCast, Ring.choose_natCast,
              Ring.choose_natCast, hch, hsign]
            ring
          · simp only [hm, hn, hk, ↓reduceIte, zero_sub, smul_eq_mul]
            let A : ℕ := (-1 - m).toNat
            let N : ℕ := n.toNat
            have hn_eq : n = (N : ℤ) := by omega
            have hlt : N < A := by omega
            rw [hn_eq, Int.cast_natCast, Ring.choose_natCast, Nat.choose_eq_zero_of_lt hlt]
            simp
      · by_cases hn : n ≤ -1
        · by_cases hk : k ≤ -1
          · simp only [hm, hn, hk, ↓reduceIte, sub_zero, smul_eq_mul]
            have : Ring.choose (m : ℂ) (-1 - n).toNat =
                (-1 : ℂ) ^ (-1 - k).toNat * Ring.choose (n : ℂ) (-1 - k).toNat := by
              let B : ℕ := (-1 - n).toNat
              let C : ℕ := (-1 - k).toNat
              have hB_to : (-1 - n).toNat = B := rfl
              have hC_to : (-1 - k).toNat = C := rfl
              have hm_eq : m = ((B + C : ℕ) : ℤ) := by omega
              have hn_eq : n = -((B + 1 : ℕ) : ℤ) := by omega
              rw [hB_to, hC_to, hm_eq, hn_eq]
              simp only [Int.cast_natCast, Int.cast_neg, Ring.choose_natCast, Ring.choose_neg,
                hneg_smul]
              have hcast : ((B + 1 : ℕ) : ℂ) + (C : ℂ) - 1 = ((B + C : ℕ) : ℂ) := by push_cast; ring
              rw [hcast, Ring.choose_natCast, Nat.choose_symm_of_eq_add (rfl : B + C = B + C),
                ← mul_assoc, ← mul_pow]
              norm_num
            rw [this]
          · simp only [hm, hn, hk, ↓reduceIte, sub_zero, smul_eq_mul]
            let M : ℕ := m.toNat
            let B : ℕ := (-1 - n).toNat
            have hm_eq : m = (M : ℤ) := by omega
            have hlt : M < B := by omega
            rw [hm_eq, Int.cast_natCast, Ring.choose_natCast, Nat.choose_eq_zero_of_lt hlt]
            simp
        · have hk : k ≤ -1 := by omega
          simp only [hm, hn, hk, ↓reduceIte, sub_zero, smul_eq_mul]
          let M : ℕ := m.toNat
          let N : ℕ := n.toNat
          have hm_eq : m = (M : ℤ) := by omega
          have hn_eq : n = (N : ℤ) := by omega
          have hC : (-1 - k).toNat = M + N + 1 := by omega
          simp only [hm_eq, hn_eq, hC, Int.cast_natCast, Ring.choose_natCast]
          have hlt : N < M + N + 1 := by omega
          rw [Nat.choose_eq_zero_of_lt hlt]
          simp
    · have hsum' : m + k + n + 1 ≠ -1 := by omega
      simp [hsum, hsum']
  conformalVector := 0
  centralCharge := 0
  grade d := if d = 0 then ⊤ else ⊥
  grading_internal := by
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
    · rw [iSupIndep_def]
      intro d
      by_cases hd : d = 0
      · subst hd
        simp only [↓reduceIte]
        have : (⨆ (j : ℕ) (_ : j ≠ 0), if j = 0 then (⊤ : Submodule ℂ ℂ) else ⊥) = ⊥ := by
          refine iSup_eq_bot.mpr fun j => iSup_eq_bot.mpr fun hj => by simp [hj]
        rw [this]; exact disjoint_bot_right
      · simp [hd]
    · exact eq_top_iff.mpr fun x _ =>
        Submodule.mem_iSup_of_mem 0 (by simp)
  grade_finite d := by
    by_cases hd : d = 0
    · change FiniteDimensional ℂ ↥(if d = 0 then (⊤ : Submodule ℂ ℂ) else ⊥)
      rw [if_pos hd]; infer_instance
    · change FiniteDimensional ℂ ↥(if d = 0 then (⊤ : Submodule ℂ ℂ) else ⊥)
      rw [if_neg hd]; infer_instance
  vacuum_ne_zero := one_ne_zero
  grade_zero := by
    ext z; simp [Submodule.mem_span_singleton]
  conformal_mem := by simp
  conformal_energy d a ha := by
    by_cases hd : d = 0
    · subst hd; simp [trivialVOA_mode]
    · simp only [hd, ↓reduceIte, Submodule.mem_bot] at ha
      subst ha; simp [trivialVOA_mode]
  conformal_translation := by
    apply LinearMap.ext; intro b
    simp [trivialVOA_mode, OAI.StronglyRationalVOA.VertexAlgebra.translation]
  translation_covariance a n := by
    apply LinearMap.ext; intro b
    by_cases hn : n = 0
    · subst hn; simp [trivialVOA_mode, OAI.StronglyRationalVOA.VertexAlgebra.translation]
    · by_cases h1 : n = -1
      · subst h1; simp [trivialVOA_mode, OAI.StronglyRationalVOA.VertexAlgebra.translation]
      · simp [trivialVOA_mode, OAI.StronglyRationalVOA.VertexAlgebra.translation, hn, h1]
  virasoro m n := by
    apply LinearMap.ext; intro b; simp [trivialVOA_mode]

theorem trivialCFTTypeVOA_vacuum_one :
    trivialCFTTypeVOA.vacuum = (1 : ℂ) := rfl

noncomputable def trivialVOAUnitary : trivialCFTTypeVOA.UnitaryStructure where
  pct :=
    { toFun := starRingEnd ℂ
      map_add' := map_add (starRingEnd ℂ)
      map_smul' := fun r x => by simp }
  pct_involutive := Complex.conj_conj
  pct_vacuum := map_one (starRingEnd ℂ)
  pct_conformal := map_zero (starRingEnd ℂ)
  pct_modes a b n := by
    by_cases h : n = -1 <;> simp [h, trivialCFTTypeVOA, trivialVOA_mode]
  vacuum_norm := norm_one
  invariant d a ha n b c := by
    by_cases hd : d = 0
    · subst hd
      simp only [pow_zero, one_mul, Finset.sum_singleton,
        Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, one_apply_eq_self,
        CharP.cast_eq_zero, mul_zero, zero_sub]
      have hmode : ∀ (x : ℂ) (m : ℤ) (y : ℂ),
          OAI.StronglyRationalVOA.mode trivialCFTTypeVOA.fields x m y =
            if m = -1 then x * y else 0 := trivialVOA_mode
      by_cases hn : n = -1
      · subst hn
        rw [Finset.range_one, Finset.sum_singleton]
        simp only [Nat.cast_zero, neg_zero, sub_neg_eq_add, show (0 : ℤ) + 1 - 2 = -1 by norm_num,
          Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_zero, one_apply_eq_self,
          hmode, ↓reduceIte, RCLike.inner_apply, map_mul]
        change c * (starRingEnd ℂ a * starRingEnd ℂ b) = starRingEnd ℂ a * c * starRingEnd ℂ b
        ring
      · have hne : (-n - 2 : ℤ) ≠ -1 := by omega
        rw [Finset.range_one, Finset.sum_singleton]
        simp only [Nat.cast_zero, neg_zero, zero_sub, Nat.factorial_zero, Nat.cast_one, inv_one,
          one_smul, pow_zero, one_apply_eq_self, hmode, hn, hne, ↓reduceIte,
          inner_zero_left, inner_zero_right]
    · simp only [trivialCFTTypeVOA, hd, ↓reduceIte, Submodule.mem_bot] at ha
      subst ha
      simp [trivialVOA_mode]

theorem trivialVOAUnitary_pct_I :
    trivialVOAUnitary.pct Complex.I = -Complex.I := by
  simp [trivialVOAUnitary]

theorem trivialVOA_isSimple :
    trivialCFTTypeVOA.toVertexAlgebra.IsSimple := by
  refine ⟨one_ne_zero, fun I _ => ?_⟩
  by_cases h : I = ⊥
  · exact Or.inl h
  · right
    obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    exact eq_top_iff.mpr fun y _ => by
      have : y = (y * x⁻¹) • x := by
        rw [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hx0, mul_one]
      rw [this]; exact I.smul_mem _ hxI

theorem trivialVOA_isStronglyRational :
    trivialCFTTypeVOA.IsStronglyRational.{0, 0} := by
  refine ⟨?_, ?_, ?_⟩
  · let mkDual : ℂ → Module.Dual ℂ (trivialCFTTypeVOA.grade 0) := fun z =>
      { toFun := fun a => z * a.1
        map_add' := fun _ _ => mul_add _ _ _
        map_smul' := fun c a => by simp [mul_left_comm] }
    let e : ℂ ≃ₗ[ℂ] trivialCFTTypeVOA.GradedDual :=
      { toFun := fun z => DirectSum.of (fun d => Module.Dual ℂ (trivialCFTTypeVOA.grade d)) 0
          (mkDual z)
        invFun := fun φ => φ 0 ⟨1, by simp [trivialCFTTypeVOA]⟩
        left_inv := fun z => by simp [mkDual]
        right_inv := fun φ => by
          ext d ⟨a, ha⟩
          by_cases hd : d = 0
          · subst hd
            simp only [DirectSum.of_eq_same]
            have : (⟨a, ha⟩ : trivialCFTTypeVOA.grade 0) = a • ⟨1, by simp [trivialCFTTypeVOA]⟩ :=
              Subtype.ext (by simp)
            conv_rhs => rw [this, map_smul, smul_eq_mul]
            change ((φ 0) ⟨1, _⟩) * a = a * (φ 0) ⟨1, _⟩
            ring
          · have ha' : a ∈ (⊥ : Submodule ℂ ℂ) := by
              simpa [trivialCFTTypeVOA, hd] using ha
            have hz : (⟨a, ha⟩ : trivialCFTTypeVOA.grade d) = 0 := Subtype.ext ha'
            rw [hz, map_zero, map_zero]
        map_add' := fun z₁ z₂ => by
          ext d ⟨a, ha⟩
          by_cases hd : d = 0
          · subst hd; simp [mkDual, add_mul]
          · change (DirectSum.of (fun d => Module.Dual ℂ (trivialCFTTypeVOA.grade d))
                0 (mkDual (z₁ + z₂))) d ⟨a, ha⟩ =
              (DirectSum.of (fun d => Module.Dual ℂ (trivialCFTTypeVOA.grade d))
                0 (mkDual z₁)) d ⟨a, ha⟩ +
              (DirectSum.of (fun d => Module.Dual ℂ (trivialCFTTypeVOA.grade d))
                0 (mkDual z₂)) d ⟨a, ha⟩
            rw [DirectSum.of_eq_of_ne (0 : ℕ) d _ hd,
              DirectSum.of_eq_of_ne (0 : ℕ) d _ hd,
              DirectSum.of_eq_of_ne (0 : ℕ) d _ hd]
            simp
        map_smul' := fun c z => by
          ext d ⟨a, ha⟩
          by_cases hd : d = 0
          · subst hd
            simp only [DirectSum.smul_apply, DirectSum.of_eq_same, LinearMap.smul_apply,
              smul_eq_mul, mkDual, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply]
            ring
          · change (DirectSum.of (fun d => Module.Dual ℂ (trivialCFTTypeVOA.grade d))
                0 (mkDual (c * z))) d ⟨a, ha⟩ =
              c * (DirectSum.of (fun d => Module.Dual ℂ (trivialCFTTypeVOA.grade d))
                0 (mkDual z)) d ⟨a, ha⟩
            rw [DirectSum.of_eq_of_ne (0 : ℕ) d _ hd,
              DirectSum.of_eq_of_ne (0 : ℕ) d _ hd]
            simp }
    refine ⟨e, fun d a ha n b c => ?_⟩
    have hpair : ∀ z w : ℂ, trivialCFTTypeVOA.gradedDualPairing (e z) w = z * w := fun z w => by
      classical
      unfold OAI.StronglyRationalVOA.CFTTypeVOA.gradedDualPairing
      have heq : (trivialCFTTypeVOA.gradingEquiv w 0).1 = w := by
        have hw0 : w ∈ trivialCFTTypeVOA.grade 0 := by
          change w ∈ (if (0 : ℕ) = 0 then (⊤ : Submodule ℂ ℂ) else ⊥)
          simp
        have hcomp : trivialCFTTypeVOA.gradeComponent 0 w = w :=
          trivialCFTTypeVOA.gradeComponent_of_mem hw0
        simpa [OAI.StronglyRationalVOA.CFTTypeVOA.gradeComponent_apply] using hcomp
      rw [DFinsupp.sum]
      by_cases h0 : (0 : ℕ) ∈ (e z).support
      · rw [Finset.sum_eq_single 0 (fun k _ hk => by
          have hk' := (trivialCFTTypeVOA.gradingEquiv w k).2
          simp only [trivialCFTTypeVOA, hk, ↓reduceIte, Submodule.mem_bot] at hk'
          have hz : trivialCFTTypeVOA.gradingEquiv w k = 0 := Subtype.ext hk'
          rw [hz, map_zero]) (fun hnot => absurd h0 hnot)]
        change ((DirectSum.of (fun d => Module.Dual ℂ (trivialCFTTypeVOA.grade d)) 0 (mkDual z)) 0)
          (trivialCFTTypeVOA.gradingEquiv w 0) = z * w
        rw [DirectSum.of_eq_same]
        change z * (trivialCFTTypeVOA.gradingEquiv w 0).1 = z * w
        rw [heq]
      · have hmk0 : mkDual z = 0 := by
          have hval : (e z) 0 = 0 := DFinsupp.notMem_support_iff.mp h0
          simpa [e] using hval
        have hz0 : z = 0 := by
          have h10 : (1 : ℂ) ∈ trivialCFTTypeVOA.grade 0 := by
            change (1 : ℂ) ∈ (if (0 : ℕ) = 0 then (⊤ : Submodule ℂ ℂ) else ⊥)
            simp
          have := congrArg (fun f : Module.Dual ℂ (trivialCFTTypeVOA.grade 0) =>
            f ⟨1, h10⟩) hmk0
          simpa [mkDual] using this
        subst hz0
        rw [zero_mul]
        exact Finset.sum_eq_zero fun k _ => by
          have hk' := (e 0) k
          have he0 : e 0 = 0 := map_zero e
          simp [he0]
    have hmode : ∀ (x : ℂ) (m : ℤ) (y : ℂ),
        OAI.StronglyRationalVOA.mode trivialCFTTypeVOA.fields x m y =
          if m = -1 then x * y else 0 := trivialVOA_mode
    by_cases hd : d = 0
    · subst hd
      simp only [pow_zero, one_mul, Finset.sum_singleton,
        Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, one_apply_eq_self,
        CharP.cast_eq_zero, mul_zero, zero_sub, hmode, hpair]
      by_cases hn : n = -1
      · subst hn; simp; ring
      · have hne : (-n - 2 : ℤ) ≠ -1 := by omega
        simp [hn, hne]
    · change a ∈ (if d = 0 then (⊤ : Submodule ℂ ℂ) else ⊥) at ha
      rw [if_neg hd] at ha
      change a = 0 at ha
      subst ha
      have hvir0 : ∀ j : ℕ, (trivialCFTTypeVOA.virasoroMode 1 ^ j) 0 = 0 := fun j => map_zero _
      simp only [hmode, hvir0, zero_mul, ite_self]
      rw [hpair, zero_mul]
      exact (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ => by
        rw [hpair, mul_zero, mul_zero])).symm
  · intro W _ _ M _ I _
    obtain ⟨J, hJ⟩ := Submodule.exists_isCompl I
    refine ⟨J, fun a n x hx => ?_, hJ⟩
    have ha_eq : a = a • trivialCFTTypeVOA.vacuum := by simp [trivialCFTTypeVOA]
    rw [ha_eq, OAI.StronglyRationalVOA.mode_smul, LinearMap.smul_apply, M.vacuum_mode n]
    split_ifs
    · exact J.smul_mem a hx
    · simp only [LinearMap.zero_apply, smul_zero]; exact J.zero_mem
  · exact Module.Finite.of_surjective (Submodule.mkQ trivialCFTTypeVOA.toVertexAlgebra.c2)
      (Submodule.mkQ_surjective _)

noncomputable def matTwoStarSub : StarSubalgebra ℂ (C2 →L[ℂ] C2) := ⊤

theorem matTwo_hasSeparablePredual :
    OAI.Generator.HasSeparablePredual matTwoStarSub := by
  let eTop : matTwoStarSub ≃ₗ[ℂ] (C2 →L[ℂ] C2) :=
    { toFun := Subtype.val
      invFun := fun T => ⟨T, trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  haveI : FiniteDimensional ℂ matTwoStarSub := eTop.symm.finiteDimensional
  let X := StrongDual ℂ matTwoStarSub
  have heval_iso : matTwoStarSub ≃ₗᵢ[ℂ] StrongDual ℂ X := by
    refine LinearIsometryEquiv.ofSurjective
      (NormedSpace.inclusionInDoubleDualLi ℂ (E := matTwoStarSub)) ?_
    have hdim1 : Module.finrank ℂ matTwoStarSub = Module.finrank ℂ X :=
      Subspace.dual_finrank_eq.symm.trans
        (LinearEquiv.finrank_eq (LinearMap.toContinuousLinearMap :
          Module.Dual ℂ matTwoStarSub ≃ₗ[ℂ] X))
    have hdim2 : Module.finrank ℂ X = Module.finrank ℂ (StrongDual ℂ X) :=
      Subspace.dual_finrank_eq.symm.trans
        (LinearEquiv.finrank_eq (LinearMap.toContinuousLinearMap :
          Module.Dual ℂ X ≃ₗ[ℂ] StrongDual ℂ X))
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hdim1.trans hdim2)).mp
      (NormedSpace.inclusionInDoubleDualLi ℂ (E := matTwoStarSub)).injective
  let starIso : StrongDual ℂ X ≃ₗᵢ⋆[ℂ] matTwoStarSub :=
    { toFun := fun φ => star (heval_iso.symm φ)
      invFun := fun a => heval_iso (star a)
      left_inv := fun φ => by simp
      right_inv := fun a => by simp
      map_add' := fun φ ψ => by simp [map_add, star_add]
      map_smul' := fun c φ => by simp [map_smul]
      norm_map' := fun φ => by simp [norm_star] }
  exact ⟨X, inferInstance, inferInstance, inferInstance, inferInstance, ⟨starIso⟩⟩

theorem matTwo_nonabelian :
    ∃ a b : matTwoStarSub, a * b ≠ b * a := by
  let E01 : matTwoStarSub := ⟨Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) ![![0, 1], ![0, 0]], trivial⟩
  let E10 : matTwoStarSub := ⟨Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) ![![0, 0], ![1, 0]], trivial⟩
  refine ⟨E01, E10, fun h => ?_⟩
  have h0 := congrArg (fun T : matTwoStarSub =>
    (T.1 (EuclideanSpace.single 0 1)) 0) h
  have hL : ((E01 * E10).1 (EuclideanSpace.single 0 1)) 0 = 1 := by
    have hm1 := congrFun (Matrix.ofLp_toEuclideanCLM
      (![![0, 1], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℂ) (E10.1 (EuclideanSpace.single 0 1))) 0
    have hm2 := fun j => congrFun (Matrix.ofLp_toEuclideanCLM
      (![![0, 0], ![1, 0]] : Matrix (Fin 2) (Fin 2) ℂ) (EuclideanSpace.single 0 1)) j
    change (E01.1 (E10.1 (EuclideanSpace.single 0 1))) 0 = 1
    simpa [E01, E10, Matrix.mulVec, dotProduct, hm2] using hm1
  have hR : ((E10 * E01).1 (EuclideanSpace.single 0 1)) 0 = 0 := by
    have hm1 := congrFun (Matrix.ofLp_toEuclideanCLM
      (![![0, 0], ![1, 0]] : Matrix (Fin 2) (Fin 2) ℂ) (E01.1 (EuclideanSpace.single 0 1))) 0
    have hm2 := fun j => congrFun (Matrix.ofLp_toEuclideanCLM
      (![![0, 1], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℂ) (EuclideanSpace.single 0 1)) j
    change (E10.1 (E01.1 (EuclideanSpace.single 0 1))) 0 = 0
    simpa [E01, E10, Matrix.mulVec, dotProduct, hm2] using hm1
  rw [hL, hR] at h0
  exact one_ne_zero h0

private abbrev FInf := FreeGroup ℕ

private abbrev HInf := OAI.FreeGroupFactorMain.GroupHilbert FInf

private noncomputable abbrev SInf : StarSubalgebra ℂ (HInf →L[ℂ] HInf) :=
  OAI.FreeGroupFactorMain.groupVonNeumann FInf

private lemma inner_self_eq_complex (x : HInf) :
    inner ℂ x x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
  push_cast
  rfl

private lemma inner_self_re (x : HInf) : (inner ℂ x x).re = ‖x‖ ^ 2 := by
  rw [inner_self_eq_complex, Complex.ofReal_re]

private lemma inner_self_im (x : HInf) : (inner ℂ x x).im = 0 := by
  rw [inner_self_eq_complex, Complex.ofReal_im]

private lemma lp_eq_of_eq_on_single {T₁ T₂ : HInf →L[ℂ] HInf}
    (h : ∀ g : FInf, T₁ (lp.single 2 g (1 : ℂ)) = T₂ (lp.single 2 g (1 : ℂ))) :
    T₁ = T₂ := by
  ext ξ k
  have hs := lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) ξ
  have h1 : HasSum (fun g : FInf => T₁ (lp.single 2 g (ξ g))) (T₁ ξ) :=
    hs.map T₁.toAddMonoidHom T₁.continuous
  have h2 : HasSum (fun g : FInf => T₂ (lp.single 2 g (ξ g))) (T₂ ξ) :=
    hs.map T₂.toAddMonoidHom T₂.continuous
  have hterm : ∀ g : FInf, T₁ (lp.single 2 g (ξ g)) = T₂ (lp.single 2 g (ξ g)) := fun g => by
    have : lp.single (E := fun _ : FInf => ℂ) 2 g (ξ g) =
        ξ g • lp.single (E := fun _ : FInf => ℂ) 2 g (1 : ℂ) := by
      ext j
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply]
      by_cases hj : j = g <;> simp [hj]
    rw [this, map_smul, map_smul, h g]
  have hT : T₁ ξ = T₂ ξ := by
    have h1' : HasSum (fun g : FInf => T₂ (lp.single 2 g (ξ g))) (T₁ ξ) := by
      simpa only [hterm] using h1
    exact h1'.unique h2
  exact congrFun (congrArg DFunLike.coe hT) k

private noncomputable def leftOp (g : FInf) : HInf →L[ℂ] HInf :=
  LinearMap.mkContinuous
    { toFun := fun ξ => ⟨fun h => ξ (g⁻¹ * h), by
        rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
        exact (Equiv.mulLeft g⁻¹).summable_iff.mpr
          ((memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp ξ))⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun ξ => by
      rw [one_mul]
      refine le_of_eq ?_
      rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal),
        lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
      congr 1
      exact (Equiv.mulLeft g⁻¹).tsum_eq (fun h => ‖ξ h‖ ^ (2 : ℝ)))

private noncomputable def rightOp (g : FInf) : HInf →L[ℂ] HInf :=
  LinearMap.mkContinuous
    { toFun := fun ξ => ⟨fun h => ξ (h * g), by
        rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
        exact (Equiv.mulRight g).summable_iff.mpr
          ((memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp ξ))⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun ξ => by
      rw [one_mul]
      refine le_of_eq ?_
      rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal),
        lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
      congr 1
      exact (Equiv.mulRight g).tsum_eq (fun h => ‖ξ h‖ ^ (2 : ℝ)))

private lemma leftOp_adjoint (g : FInf) :
    ContinuousLinearMap.adjoint (leftOp g) = leftOp g⁻¹ := by
  apply ContinuousLinearMap.ext; intro η
  refine ext_inner_left ℂ fun ξ => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, lp.inner_eq_tsum, lp.inner_eq_tsum]
  calc ∑' k : FInf, inner ℂ (leftOp g ξ k) (η k)
      = ∑' k : FInf, inner ℂ (ξ ((Equiv.mulLeft g⁻¹) k)) (η (g * (Equiv.mulLeft g⁻¹) k)) :=
        tsum_congr fun k => by
          change inner ℂ (ξ (g⁻¹ * k)) (η k) = inner ℂ (ξ (g⁻¹ * k)) (η (g * (g⁻¹ * k)))
          simp
    _ = ∑' k : FInf, inner ℂ (ξ k) (η (g * k)) :=
        (Equiv.mulLeft g⁻¹).tsum_eq (fun k => inner ℂ (ξ k) (η (g * k)))
    _ = ∑' k : FInf, inner ℂ (ξ k) (leftOp g⁻¹ η k) :=
        tsum_congr fun k => by
          change inner ℂ (ξ k) (η (g * k)) = inner ℂ (ξ k) (η ((g⁻¹)⁻¹ * k))
          simp

private lemma rightOp_adjoint (g : FInf) :
    ContinuousLinearMap.adjoint (rightOp g) = rightOp g⁻¹ := by
  apply ContinuousLinearMap.ext; intro η
  refine ext_inner_left ℂ fun ξ => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, lp.inner_eq_tsum, lp.inner_eq_tsum]
  calc ∑' k : FInf, inner ℂ (rightOp g ξ k) (η k)
      = ∑' k : FInf, inner ℂ (ξ ((Equiv.mulRight g) k)) (η ((Equiv.mulRight g) k * g⁻¹)) :=
        tsum_congr fun k => by
          change inner ℂ (ξ (k * g)) (η k) = inner ℂ (ξ (k * g)) (η ((k * g) * g⁻¹))
          simp
    _ = ∑' k : FInf, inner ℂ (ξ k) (η (k * g⁻¹)) :=
        (Equiv.mulRight g).tsum_eq (fun k => inner ℂ (ξ k) (η (k * g⁻¹)))
    _ = ∑' k : FInf, inner ℂ (ξ k) (rightOp g⁻¹ η k) := rfl

private lemma leftOp_mem (g : FInf) : leftOp g ∈ SInf := by
  change leftOp g ∈ StarSubalgebra.centralizer ℂ
    (StarSubalgebra.centralizer ℂ (OAI.FreeGroupFactorMain.leftTranslations FInf) :
      Set (HInf →L[ℂ] HInf))
  rw [StarSubalgebra.mem_centralizer_iff]
  intro T hT
  have hT' : T ∈ StarSubalgebra.centralizer ℂ (OAI.FreeGroupFactorMain.leftTranslations FInf) := hT
  have hst : star T ∈ StarSubalgebra.centralizer ℂ (OAI.FreeGroupFactorMain.leftTranslations FInf) :=
    star_mem hT'
  rw [StarSubalgebra.mem_centralizer_iff] at hT' hst
  exact ⟨(hT' (leftOp g) ⟨g, fun _ _ => rfl⟩).1.symm,
    (hst (leftOp g) ⟨g, fun _ _ => rfl⟩).1.symm⟩

private lemma leftOp_comm_rightOp (g k : FInf) : leftOp g * rightOp k = rightOp k * leftOp g := by
  ext ξ h; simp [leftOp, rightOp, mul_assoc]

private lemma SInf_comm_rightOp (x : SInf) (k : FInf) :
    (x : HInf →L[ℂ] HInf) * rightOp k = rightOp k * (x : HInf →L[ℂ] HInf) := by
  have hr : rightOp k ∈ StarSubalgebra.centralizer ℂ (OAI.FreeGroupFactorMain.leftTranslations FInf) := by
    rw [StarSubalgebra.mem_centralizer_iff]
    rintro T ⟨g, hg⟩
    refine ⟨?_, ?_⟩
    · ext ξ h
      change (T (rightOp k ξ)) h = (rightOp k (T ξ)) h
      rw [hg]; change ξ ((g⁻¹ * h) * k) = (T ξ) (h * k); rw [hg, mul_assoc]
    · have hT_eq : T = leftOp g := by ext ξ h; exact hg ξ h
      rw [hT_eq]
      change ContinuousLinearMap.adjoint (leftOp g) * rightOp k =
        rightOp k * ContinuousLinearMap.adjoint (leftOp g)
      rw [leftOp_adjoint]
      exact leftOp_comm_rightOp g⁻¹ k
  have hx : (x : HInf →L[ℂ] HInf) ∈
      StarSubalgebra.centralizer ℂ
        (StarSubalgebra.centralizer ℂ (OAI.FreeGroupFactorMain.leftTranslations FInf) :
          Set (HInf →L[ℂ] HInf)) := x.2
  rw [StarSubalgebra.mem_centralizer_iff] at hx
  exact (hx (rightOp k) hr).1.symm

private lemma freeInf_icc (h : FInf) (hne : h ≠ 1) :
    Function.Injective (fun k : ℕ =>
      let M := (h.toWord.map Prod.fst).foldr max 0 + 1
      FreeGroup.of (M + k) * h * (FreeGroup.of (M + k))⁻¹) := by
  intro k₁ k₂ heq
  let M : ℕ := (h.toWord.map Prod.fst).foldr max 0 + 1
  have hword_lt : ∀ p ∈ h.toWord, p.1 < M := fun p hp => by
    have hmem : p.1 ∈ h.toWord.map Prod.fst := List.mem_map.mpr ⟨p, hp, rfl⟩
    have hle : ∀ (l : List ℕ), ∀ a ∈ l, a ≤ l.foldr max 0 := fun l => by
      induction l with
      | nil => intro _ ha; cases ha
      | cons x xs ih =>
        intro a ha
        cases ha with
        | head => exact le_max_left x _
        | tail _ ht => exact le_trans (ih a ht) (le_max_right x _)
    exact Nat.lt_succ_of_le (hle _ p.1 hmem)
  have hhead : ∀ k : ℕ, (FreeGroup.of (M + k) * h * (FreeGroup.of (M + k))⁻¹).toWord =
      (M + k, true) :: h.toWord ++ [(M + k, false)] := fun k => by
    have hnot : ∀ p ∈ h.toWord, p.1 ≠ M + k := fun p hp => by
      have := hword_lt p hp; omega
    have hred_app : ∀ (L : List (ℕ × Bool)), FreeGroup.IsReduced L →
        (∀ x ∈ L, x.1 ≠ M + k) → FreeGroup.IsReduced (L ++ [(M + k, false)]) := fun L hL hna => by
      induction L with
      | nil => exact FreeGroup.IsReduced.singleton
      | cons x xs ih =>
        cases xs with
        | nil =>
          rw [List.cons_append, List.nil_append, FreeGroup.isReduced_cons_cons]
          exact ⟨fun he => (hna x (by simp) he).elim, FreeGroup.IsReduced.singleton⟩
        | cons y ys =>
          rw [FreeGroup.isReduced_cons_cons] at hL
          simp only [List.cons_append]
          rw [FreeGroup.isReduced_cons_cons]
          exact ⟨hL.1, ih hL.2 (fun z hz => hna z (List.mem_cons_of_mem _ hz))⟩
    have hred : FreeGroup.IsReduced ((M + k, true) :: (h.toWord ++ [(M + k, false)])) := by
      cases hw : h.toWord with
      | nil => exact absurd (FreeGroup.toWord_eq_nil_iff.mp hw) hne
      | cons p ps =>
        rw [List.cons_append, FreeGroup.isReduced_cons_cons]
        have hmid : FreeGroup.IsReduced (p :: ps) := hw ▸ FreeGroup.isReduced_toWord
        exact ⟨fun he => (hnot p (by rw [hw]; simp) he.symm).elim,
          hred_app (p :: ps) hmid (fun r hr => hnot r (by rw [hw]; exact hr))⟩
    have hmk : FreeGroup.of (M + k) * h * (FreeGroup.of (M + k))⁻¹ =
        FreeGroup.mk ((M + k, true) :: (h.toWord ++ [(M + k, false)])) := by
      rw [← List.singleton_append, ← List.append_assoc, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk,
        FreeGroup.mk_toWord]
      rfl
    rw [hmk, FreeGroup.toWord_mk]
    exact hred.reduce_eq
  have h1 := congrArg FreeGroup.toWord heq
  rw [hhead k₁, hhead k₂] at h1
  have h2 := congrArg Prod.fst (List.cons.inj h1).1
  omega

private noncomputable def τInf (x : SInf) : ℂ :=
  inner ℂ (lp.single 2 (1 : FInf) (1 : ℂ)) ((x : HInf →L[ℂ] HInf) (lp.single 2 1 1))

private lemma τInf_eq_apply (x : SInf) :
    τInf x = ((x : HInf →L[ℂ] HInf) (lp.single 2 1 1)) 1 := by
  simp [τInf, lp.inner_single_left]

private lemma τInf_tracial (x y : SInf) : τInf (x * y) = τInf (y * x) := by
  have hinner : ∀ (a b : SInf),
      τInf (a * b) = ∑' g : FInf, conj (((star a : SInf) : HInf →L[ℂ] HInf) (lp.single 2 1 1) g) *
        ((b : HInf →L[ℂ] HInf) (lp.single 2 1 1) g) := fun a b => by
    unfold τInf
    change inner ℂ (lp.single 2 1 1)
      ((a : HInf →L[ℂ] HInf) ((b : HInf →L[ℂ] HInf) (lp.single 2 1 1))) = _
    rw [← ContinuousLinearMap.adjoint_inner_left, lp.inner_eq_tsum]
    refine tsum_congr fun g => ?_
    rw [RCLike.inner_apply, mul_comm]; rfl
  have hcoord : ∀ (a : SInf) (g : FInf),
      (((star a : SInf) : HInf →L[ℂ] HInf) (lp.single 2 1 1)) g =
      conj (((a : HInf →L[ℂ] HInf) (lp.single 2 1 1)) g⁻¹) := fun a g => by
    have h1 : (((star a : SInf) : HInf →L[ℂ] HInf) (lp.single 2 1 1)) g =
        inner ℂ (lp.single 2 g 1) (((star a : SInf) : HInf →L[ℂ] HInf) (lp.single 2 1 1)) := by
      simp [lp.inner_single_left]
    rw [h1]
    change inner ℂ (lp.single 2 g 1)
      ((ContinuousLinearMap.adjoint (a : HInf →L[ℂ] HInf)) (lp.single 2 1 1)) = _
    rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm]
    have hsing : lp.single 2 g (1 : ℂ) = rightOp g⁻¹ (lp.single 2 1 1) := by
      ext h; simp [rightOp, lp.single_apply]
      by_cases hh : h = g
      · subst hh; simp
      · have : h * g⁻¹ ≠ 1 := fun he => hh (eq_of_mul_inv_eq_one he)
        simp [hh, this]
    have hcomm := congrArg (fun L : HInf →L[ℂ] HInf => L (lp.single 2 1 1))
      (SInf_comm_rightOp a g⁻¹)
    rw [hsing, show (a : HInf →L[ℂ] HInf) (rightOp g⁻¹ (lp.single 2 1 1)) =
      rightOp g⁻¹ ((a : HInf →L[ℂ] HInf) (lp.single 2 1 1)) from hcomm]
    simp [lp.inner_single_left, rightOp]
  rw [hinner x y, hinner y x]
  simp_rw [hcoord, Complex.conj_conj]
  have hsum_eq := (Equiv.inv FInf).tsum_eq
    (fun g => ((x : HInf →L[ℂ] HInf) (lp.single 2 1 1) g⁻¹) *
      ((y : HInf →L[ℂ] HInf) (lp.single 2 1 1) g))
  simpa [mul_comm] using hsum_eq.symm

private lemma τInf_faithful (x : SInf) (h : τInf (star x * x) = 0) : x = 0 := by
  have hnorm : ‖(x : HInf →L[ℂ] HInf) (lp.single 2 1 1)‖ ^ 2 = 0 := by
    have hre : (τInf (star x * x)).re = ‖(x : HInf →L[ℂ] HInf) (lp.single 2 1 1)‖ ^ 2 := by
      unfold τInf
      change (inner ℂ (lp.single 2 1 1)
        ((ContinuousLinearMap.adjoint (x : HInf →L[ℂ] HInf))
          ((x : HInf →L[ℂ] HInf) (lp.single 2 1 1)))).re = _
      rw [ContinuousLinearMap.adjoint_inner_right, inner_self_re]
    rw [← hre, h, Complex.zero_re]
  have hδ : (x : HInf →L[ℂ] HInf) (lp.single 2 1 1) = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  apply Subtype.ext
  refine lp_eq_of_eq_on_single fun g => ?_
  have he : lp.single 2 g (1 : ℂ) = rightOp g⁻¹ (lp.single 2 1 1) := by
    ext k; simp [rightOp, lp.single_apply]
    by_cases hk : k = g
    · subst hk; simp
    · have hne : k * g⁻¹ ≠ 1 := fun heq => hk (eq_of_mul_inv_eq_one heq)
      simp [hk, hne]
  have hcomm := congrArg (fun L : HInf →L[ℂ] HInf => L (lp.single 2 1 1))
    (SInf_comm_rightOp x g⁻¹)
  rw [he, show (x : HInf →L[ℂ] HInf) (rightOp g⁻¹ (lp.single 2 1 1)) =
    rightOp g⁻¹ ((x : HInf →L[ℂ] HInf) (lp.single 2 1 1)) from hcomm, hδ, map_zero]
  rfl

private lemma SInf_wotClosed : OAI.Generator.WOTClosed SInf := by
  unfold OAI.Generator.WOTClosed
  let C1 : Set (HInf →L[ℂ] HInf) :=
    (StarSubalgebra.centralizer ℂ (OAI.FreeGroupFactorMain.leftTranslations FInf) :
      Set (HInf →L[ℂ] HInf))
  have heq : {T : HInf →WOT[ℂ] HInf | T.toCLM ∈ SInf} =
      ⋂ (y : HInf →L[ℂ] HInf) (_ : y ∈ C1),
        {T : HInf →WOT[ℂ] HInf | ∀ ξ η : HInf,
          inner ℂ ξ (T.toCLM (y η)) = inner ℂ (ContinuousLinearMap.adjoint y ξ) (T.toCLM η)} := by
    ext T
    constructor
    · intro h
      simp only [Set.mem_iInter, Set.mem_setOf_eq]
      intro y hy ξ η
      have h' : T.toCLM ∈ StarSubalgebra.centralizer ℂ C1 := h
      rw [StarSubalgebra.mem_centralizer_iff] at h'
      have hcomm : T.toCLM * y = y * T.toCLM := (h' y hy).1.symm
      have happ : T.toCLM (y η) = y (T.toCLM η) :=
        congrArg (fun L : HInf →L[ℂ] HInf => L η) hcomm
      rw [happ]
      exact (ContinuousLinearMap.adjoint_inner_left y (T.toCLM η) ξ).symm
    · intro h
      simp only [Set.mem_iInter, Set.mem_setOf_eq] at h
      change T.toCLM ∈ StarSubalgebra.centralizer ℂ C1
      rw [StarSubalgebra.mem_centralizer_iff]
      intro y hy
      refine ⟨?_, ?_⟩
      · apply ContinuousLinearMap.ext; intro η
        refine ext_inner_left ℂ fun ξ => ?_
        change inner ℂ ξ (y (T.toCLM η)) = inner ℂ ξ (T.toCLM (y η))
        rw [← ContinuousLinearMap.adjoint_inner_left y (T.toCLM η) ξ, h y hy ξ η]
      · have hsy : star y ∈ C1 :=
          star_mem (show y ∈ StarSubalgebra.centralizer ℂ
            (OAI.FreeGroupFactorMain.leftTranslations FInf) from hy)
        apply ContinuousLinearMap.ext; intro η
        refine ext_inner_left ℂ fun ξ => ?_
        change inner ℂ ξ ((star y) (T.toCLM η)) = inner ℂ ξ (T.toCLM ((star y) η))
        rw [← ContinuousLinearMap.adjoint_inner_left (star y) (T.toCLM η) ξ, h (star y) hsy ξ η]
  rw [heq]
  refine isClosed_iInter fun y => isClosed_iInter fun _ => ?_
  have heq2 : {T : HInf →WOT[ℂ] HInf | ∀ ξ η : HInf,
      inner ℂ ξ (T.toCLM (y η)) = inner ℂ (ContinuousLinearMap.adjoint y ξ) (T.toCLM η)} =
      ⋂ (ξ : HInf) (η : HInf),
        {T : HInf →WOT[ℂ] HInf |
          inner ℂ ξ (T.toCLM (y η)) = inner ℂ (ContinuousLinearMap.adjoint y ξ) (T.toCLM η)} := by
    ext T; simp
  rw [heq2]
  refine isClosed_iInter fun ξ => isClosed_iInter fun η => ?_
  exact isClosed_eq
    (ContinuousLinearMapWOT.continuous_inner_apply continuous_id (y η) ξ)
    (ContinuousLinearMapWOT.continuous_inner_apply continuous_id η
      (ContinuousLinearMap.adjoint y ξ))

private lemma SInf_factor (x : SInf) (hx : ∀ y : SInf, y * x = x * y) :
    ∃ c : ℂ, x = algebraMap ℂ SInf c := by
  let a : HInf := (x : HInf →L[ℂ] HInf) (lp.single 2 1 1)
  have hconj : ∀ g h : FInf, a (g⁻¹ * h * g) = a h := fun g h => by
    have hl : (x : HInf →L[ℂ] HInf) * leftOp g = leftOp g * (x : HInf →L[ℂ] HInf) :=
      congrArg Subtype.val (hx ⟨leftOp g, leftOp_mem g⟩).symm
    have hr := SInf_comm_rightOp x g
    have hfix : leftOp g (rightOp g (lp.single 2 1 1)) = lp.single 2 1 1 := by
      ext k
      change (lp.single (E := fun _ : FInf => ℂ) 2 (1 : FInf) (1 : ℂ)) (g⁻¹ * k * g) =
        (lp.single (E := fun _ : FInf => ℂ) 2 (1 : FInf) (1 : ℂ)) k
      simp only [lp.single_apply]
      have hiff : g⁻¹ * k * g = 1 ↔ k = 1 :=
        ⟨fun he => by
          have hgk : g⁻¹ * k = g⁻¹ := eq_inv_of_mul_eq_one_left he
          exact mul_left_cancel (a := g⁻¹) (by simpa using hgk),
         fun hk => by subst hk; simp⟩
      by_cases hk : k = 1
      · subst hk; simp
      · have hne : g⁻¹ * k * g ≠ 1 := fun he => hk (hiff.mp he)
        simp [hk, hne]
    have h1 := congrArg (fun ξ : HInf => ξ h) (show (x : HInf →L[ℂ] HInf) (lp.single 2 1 1) =
        leftOp g (rightOp g ((x : HInf →L[ℂ] HInf) (lp.single 2 1 1))) by
      have hstep1 : (x : HInf →L[ℂ] HInf) (leftOp g (rightOp g (lp.single 2 1 1))) =
          leftOp g ((x : HInf →L[ℂ] HInf) (rightOp g (lp.single 2 1 1))) :=
        congrArg (fun T : HInf →L[ℂ] HInf => T (rightOp g (lp.single 2 1 1))) hl
      have hstep2 : (x : HInf →L[ℂ] HInf) (rightOp g (lp.single 2 1 1)) =
          rightOp g ((x : HInf →L[ℂ] HInf) (lp.single 2 1 1)) :=
        congrArg (fun T : HInf →L[ℂ] HInf => T (lp.single 2 1 1)) hr
      calc (x : HInf →L[ℂ] HInf) (lp.single 2 1 1)
          = (x : HInf →L[ℂ] HInf) (leftOp g (rightOp g (lp.single 2 1 1))) := by rw [hfix]
        _ = leftOp g ((x : HInf →L[ℂ] HInf) (rightOp g (lp.single 2 1 1))) := hstep1
        _ = leftOp g (rightOp g ((x : HInf →L[ℂ] HInf) (lp.single 2 1 1))) := by rw [hstep2])
    simpa [a, leftOp, rightOp, mul_assoc] using h1.symm
  have hzero : ∀ h : FInf, h ≠ 1 → a h = 0 := fun h hne => by
    by_contra ha
    have hpos : 0 < ‖a h‖ ^ (2 : ℝ) := Real.rpow_pos_of_pos (norm_pos_iff.mpr ha) _
    have hsumm : Summable (fun k : FInf => ‖a k‖ ^ (2 : ℝ)) :=
      (lp.memℓp a).summable (by norm_num)
    let M : ℕ := (h.toWord.map Prod.fst).foldr max 0 + 1
    let f : ℕ → FInf := fun k => FreeGroup.of (M + k) * h * (FreeGroup.of (M + k))⁻¹
    have hcomp : Summable (fun k : ℕ => ‖a (f k)‖ ^ (2 : ℝ)) :=
      hsumm.comp_injective (freeInf_icc h hne)
    have hconst : (fun k : ℕ => ‖a (f k)‖ ^ (2 : ℝ)) = fun _ => ‖a h‖ ^ (2 : ℝ) := by
      ext k
      have := hconj (FreeGroup.of (M + k))⁻¹ h
      simp only [inv_inv] at this
      change ‖a (FreeGroup.of (M + k) * h * (FreeGroup.of (M + k))⁻¹)‖ ^ (2 : ℝ) = _
      rw [this]
    rw [hconst] at hcomp
    exact absurd (hcomp.tendsto_atTop_zero) (by
      rw [tendsto_const_nhds_iff]; exact hpos.ne')
  refine ⟨a 1, ?_⟩
  have hδ : (x : HInf →L[ℂ] HInf) (lp.single 2 1 1) = a 1 • lp.single 2 1 1 := by
    ext h
    by_cases hh : h = 1
    · subst hh; simp [a]
    · simp [a, hzero h hh, lp.single_apply, hh]
  apply Subtype.ext
  refine lp_eq_of_eq_on_single fun g => ?_
  have he : lp.single 2 g (1 : ℂ) = rightOp g⁻¹ (lp.single 2 1 1) := by
    ext k; simp [rightOp, lp.single_apply]
    by_cases hk : k = g
    · subst hk; simp
    · have hne : k * g⁻¹ ≠ 1 := fun heq => hk (eq_of_mul_inv_eq_one heq)
      simp [hk, hne]
  have hcomm := congrArg (fun L : HInf →L[ℂ] HInf => L (lp.single 2 1 1))
    (SInf_comm_rightOp x g⁻¹)
  rw [he, show (x : HInf →L[ℂ] HInf) (rightOp g⁻¹ (lp.single 2 1 1)) =
    rightOp g⁻¹ ((x : HInf →L[ℂ] HInf) (lp.single 2 1 1)) from hcomm, hδ, map_smul]
  simp [← he]

private lemma positive_op_cs (A : HInf →L[ℂ] HInf) (hsa : ContinuousLinearMap.adjoint A = A)
    (hnn : ∀ η : HInf, 0 ≤ (inner ℂ η (A η)).re) (x y : HInf) :
    ‖inner ℂ x (A y)‖ ^ 2 ≤ (inner ℂ x (A x)).re * (inner ℂ y (A y)).re := by
  have hsym : ∀ u v : HInf, inner ℂ u (A v) = conj (inner ℂ v (A u)) := fun u v => by
    rw [← inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right, hsa]
  have him : ∀ u : HInf, (inner ℂ u (A u)).im = 0 := fun u => by
    have h1 := congrArg Complex.im (hsym u u)
    simp only [Complex.conj_im] at h1
    linarith
  have hquad : ∀ α : ℂ, 0 ≤ (inner ℂ x (A x)).re + 2 * (α * inner ℂ x (A y)).re +
      ‖α‖ ^ 2 * (inner ℂ y (A y)).re := fun α => by
    have hq := hnn (x + α • y)
    have hexp : inner ℂ (x + α • y) (A (x + α • y)) =
        inner ℂ x (A x) + α * inner ℂ x (A y) + conj (α * inner ℂ x (A y)) +
        ((‖α‖ ^ 2 : ℝ) : ℂ) * inner ℂ y (A y) := by
      rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        hsym y x, map_mul, ← mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow]
      ring
    rw [hexp, Complex.add_re, Complex.add_re, Complex.add_re, Complex.conj_re] at hq
    have hlast : (((‖α‖ ^ 2 : ℝ) : ℂ) * inner ℂ y (A y)).re =
        ‖α‖ ^ 2 * (inner ℂ y (A y)).re := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hlast] at hq
    linarith
  by_cases hy : (inner ℂ y (A y)).re = 0
  · have h0 : inner ℂ x (A y) = 0 := by
      by_contra hne
      have hpos : 0 < ‖inner ℂ x (A y)‖ ^ 2 := by positivity
      let t : ℝ := ((inner ℂ x (A x)).re + 1) / (2 * ‖inner ℂ x (A y)‖ ^ 2)
      let α : ℂ := -((t : ℂ) * conj (inner ℂ x (A y)))
      have hq := hquad α
      rw [hy, mul_zero, add_zero] at hq
      have hα : (α * inner ℂ x (A y)).re = -(t * ‖inner ℂ x (A y)‖ ^ 2) := by
        dsimp only [α]
        rw [neg_mul, mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
          Complex.neg_re, Complex.ofReal_re]
      rw [hα] at hq
      have hmul : 2 * (t * ‖inner ℂ x (A y)‖ ^ 2) = (inner ℂ x (A x)).re + 1 := by
        dsimp only [t]; field_simp [hpos.ne']
      linarith
    simp [h0, hy]
  · have hy_pos : 0 < (inner ℂ y (A y)).re := lt_of_le_of_ne (hnn y) (Ne.symm hy)
    let α : ℂ := -(conj (inner ℂ x (A y)) / ((inner ℂ y (A y)).re : ℂ))
    have hq := hquad α
    have hα : (α * inner ℂ x (A y)).re = -(‖inner ℂ x (A y)‖ ^ 2 / (inner ℂ y (A y)).re) := by
      dsimp only [α]
      rw [neg_mul, div_mul_eq_mul_div, Complex.conj_mul', ← Complex.ofReal_pow,
        ← Complex.ofReal_div, Complex.neg_re, Complex.ofReal_re]
    have hnα : ‖α‖ ^ 2 * (inner ℂ y (A y)).re = ‖inner ℂ x (A y)‖ ^ 2 / (inner ℂ y (A y)).re := by
      dsimp only [α]
      rw [norm_neg, norm_div, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg hy_pos.le, div_pow]
      field_simp [hy_pos.ne']
    rw [hα, hnα] at hq
    exact (div_le_iff₀ hy_pos).mp (by linarith)

private lemma wot_monotone_sot_limit (T : ℕ → HInf →L[ℂ] HInf)
    (hmem : ∀ n, T n ∈ SInf)
    (hsa : ∀ n, IsSelfAdjoint (T n))
    (hnn : ∀ n ξ, 0 ≤ (inner ℂ ξ (T n ξ)).re)
    (hle : ∀ n m ξ, n ≤ m → (inner ℂ ξ (T n ξ)).re ≤ (inner ℂ ξ (T m ξ)).re)
    (hub : ∀ n ξ, (inner ℂ ξ (T n ξ)).re ≤ ‖ξ‖ ^ 2) :
    ∃ Q : SInf, IsSelfAdjoint Q ∧
      (∀ ξ : HInf, Tendsto (fun n => T n ξ) atTop (𝓝 ((Q : HInf →L[ℂ] HInf) ξ))) ∧
      (∀ n ξ, (inner ℂ ξ (T n ξ)).re ≤ (inner ℂ ξ ((Q : HInf →L[ℂ] HInf) ξ)).re) := by
  have hre_tend : ∀ ξ : HInf, ∃ l : ℝ,
      Tendsto (fun n => (inner ℂ ξ (T n ξ)).re) atTop (𝓝 l) ∧
      0 ≤ l ∧ l ≤ ‖ξ‖ ^ 2 ∧ ∀ n, (inner ℂ ξ (T n ξ)).re ≤ l := by
    intro ξ
    have hmono : Monotone (fun n => (inner ℂ ξ (T n ξ)).re) := fun n m h => hle n m ξ h
    have hbdd : BddAbove (Set.range fun n => (inner ℂ ξ (T n ξ)).re) :=
      ⟨‖ξ‖ ^ 2, by rintro _ ⟨n, rfl⟩; exact hub n ξ⟩
    refine ⟨⨆ n, (inner ℂ ξ (T n ξ)).re, tendsto_atTop_ciSup hmono hbdd,
      le_trans (hnn 0 ξ) (le_ciSup hbdd 0),
      ciSup_le fun n => hub n ξ,
      fun n => le_ciSup hbdd n⟩
  have hnorm_T : ∀ n, ‖T n‖ ≤ 1 := fun n => by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ => ?_
    rw [one_mul]
    have hsq := positive_op_cs (T n) (hsa n) (hnn n) (T n ξ) ξ
    rw [inner_self_eq_complex, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at hsq
    have h1 := le_trans hsq (mul_le_mul (hub n (T n ξ)) (hub n ξ) (hnn n ξ) (sq_nonneg _))
    by_cases h0 : ‖T n ξ‖ = 0
    · simp [h0]
    · have hpos : 0 < ‖T n ξ‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
      have hsq2 : ‖T n ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by nlinarith
      nlinarith [norm_nonneg (T n ξ), norm_nonneg ξ]
  have hpol : ∀ ξ η : HInf, ∃ z : ℂ, Tendsto (fun n => inner ℂ ξ (T n η)) atTop (𝓝 z) ∧
      ‖z‖ ≤ ‖ξ‖ * ‖η‖ := by
    intro ξ η
    have h1 := (hre_tend (ξ + η)).choose_spec.1
    have h2 := (hre_tend (ξ - η)).choose_spec.1
    have h3 := (hre_tend (ξ + Complex.I • η)).choose_spec.1
    have h4 := (hre_tend (ξ - Complex.I • η)).choose_spec.1
    let z : ℂ := (((hre_tend (ξ + η)).choose - (hre_tend (ξ - η)).choose) / 4 : ℝ) +
      Complex.I * (((hre_tend (ξ - Complex.I • η)).choose -
        (hre_tend (ξ + Complex.I • η)).choose) / 4 : ℝ)
    have ht : Tendsto (fun n => inner ℂ ξ (T n η)) atTop (𝓝 z) := by
      have heq : ∀ n, inner ℂ ξ (T n η) =
          ((((inner ℂ (ξ + η) (T n (ξ + η))).re - (inner ℂ (ξ - η) (T n (ξ - η))).re) / 4 : ℝ) : ℂ) +
          Complex.I * ((((inner ℂ (ξ - Complex.I • η) (T n (ξ - Complex.I • η))).re -
            (inner ℂ (ξ + Complex.I • η) (T n (ξ + Complex.I • η))).re) / 4 : ℝ) : ℂ) := by
        intro n
        have hsym : inner ℂ η (T n ξ) = conj (inner ℂ ξ (T n η)) := by
          have ha : ContinuousLinearMap.adjoint (T n) = T n := hsa n
          rw [← inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right, ha]
        have hre_p : (inner ℂ (ξ + η) (T n (ξ + η))).re - (inner ℂ (ξ - η) (T n (ξ - η))).re =
            4 * (inner ℂ ξ (T n η)).re := by
          simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
            inner_sub_right, hsym, Complex.add_re, Complex.sub_re, Complex.conj_re]
          ring
        have him_p : (inner ℂ (ξ - Complex.I • η) (T n (ξ - Complex.I • η))).re -
            (inner ℂ (ξ + Complex.I • η) (T n (ξ + Complex.I • η))).re =
            4 * (inner ℂ ξ (T n η)).im := by
          simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
            inner_sub_right, inner_smul_left, inner_smul_right, hsym, Complex.add_re,
            Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
            Complex.conj_I, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im,
            Complex.sub_im, Complex.add_im]
          ring
        rw [hre_p, him_p]
        apply Complex.ext
        · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.ofReal_im]
          ring
        · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
            Complex.ofReal_re]
          ring
      simp_rw [heq]
      exact (Complex.continuous_ofReal.tendsto _ |>.comp ((h1.sub h2).div_const 4)).add
        ((Complex.continuous_ofReal.tendsto _ |>.comp ((h4.sub h3).div_const 4)).const_mul Complex.I)
    have hbd : ‖z‖ ≤ ‖ξ‖ * ‖η‖ :=
      le_of_tendsto ht.norm (Eventually.of_forall fun n =>
        calc ‖inner ℂ ξ (T n η)‖ ≤ ‖ξ‖ * ‖T n η‖ := norm_inner_le_norm _ _
          _ ≤ ‖ξ‖ * (1 * ‖η‖) := mul_le_mul_of_nonneg_left
              (le_trans (ContinuousLinearMap.le_opNorm (T n) η)
                (mul_le_mul_of_nonneg_right (hnorm_T n) (norm_nonneg η))) (norm_nonneg ξ)
          _ = ‖ξ‖ * ‖η‖ := by ring)
    exact ⟨z, ht, hbd⟩
  have hB_ex : ∃ B : HInf → HInf → ℂ,
      (∀ ξ η, Tendsto (fun n => inner ℂ ξ (T n η)) atTop (𝓝 (B ξ η))) ∧
      (∀ ξ η, ‖B ξ η‖ ≤ ‖ξ‖ * ‖η‖) :=
    ⟨fun ξ η => (hpol ξ η).choose,
      fun ξ η => (hpol ξ η).choose_spec.1,
      fun ξ η => (hpol ξ η).choose_spec.2⟩
  obtain ⟨B, hB_tend, hB_bd⟩ := hB_ex
  have hQ_ex : ∀ η : HInf, ∃ w : HInf, ∀ ξ : HInf, inner ℂ ξ w = B ξ η := by
    intro η
    let φ : StrongDual ℂ HInf := LinearMap.mkContinuous
      { toFun := fun ξ => conj (B ξ η)
        map_add' := fun x y => by
          have ht := (hB_tend (x + y) η).congr fun n => by rw [inner_add_left]
          have h1 := (hB_tend x η).add (hB_tend y η)
          have := tendsto_nhds_unique ht h1
          simp [this]
        map_smul' := fun c x => by
          have ht := (hB_tend (c • x) η).congr fun n => by rw [inner_smul_left]
          have h1 := (hB_tend x η).const_mul (conj c)
          have := tendsto_nhds_unique ht h1
          simp [this] }
      ‖η‖ (fun ξ => by simp only [LinearMap.coe_mk, AddHom.coe_mk, Complex.norm_conj]; linarith [hB_bd ξ η])
    let w : HInf := (InnerProductSpace.toDual ℂ HInf).symm φ
    refine ⟨w, fun ξ => ?_⟩
    have hw : inner ℂ w ξ = φ ξ := by simp [w]
    rw [← inner_conj_symm, hw]
    simp [φ]
  obtain ⟨Qf, hQf_ip⟩ : ∃ Qf : HInf → HInf, ∀ ξ η, inner ℂ ξ (Qf η) = B ξ η :=
    ⟨fun η => (hQ_ex η).choose, fun ξ η => (hQ_ex η).choose_spec ξ⟩
  have hQop_ex : ∃ Qop : HInf →L[ℂ] HInf,
      (∀ ξ η, inner ℂ ξ (Qop η) = B ξ η) ∧ ‖Qop‖ ≤ 1 := by
    let Qop : HInf →L[ℂ] HInf := LinearMap.mkContinuous
      { toFun := Qf
        map_add' := fun η₁ η₂ => ext_inner_left ℂ fun ξ => by
          rw [inner_add_right, hQf_ip, hQf_ip, hQf_ip]
          exact tendsto_nhds_unique
            ((hB_tend ξ (η₁ + η₂)).congr fun n => by rw [map_add, inner_add_right])
            ((hB_tend ξ η₁).add (hB_tend ξ η₂))
        map_smul' := fun c η => ext_inner_left ℂ fun ξ => by
          rw [inner_smul_right, hQf_ip, hQf_ip]
          exact tendsto_nhds_unique
            ((hB_tend ξ (c • η)).congr fun n => by rw [map_smul, inner_smul_right])
            ((hB_tend ξ η).const_mul c) }
      1 (fun η => by
        by_cases h0 : Qf η = 0
        · simp [h0]
        · have hpos : 0 < ‖Qf η‖ := norm_pos_iff.mpr h0
          have hsq : ‖Qf η‖ ^ 2 ≤ ‖Qf η‖ * ‖η‖ := by
            have := hB_bd (Qf η) η
            rw [← hQf_ip, inner_self_eq_complex, Complex.norm_real,
              Real.norm_of_nonneg (sq_nonneg _)] at this
            exact this
          change ‖Qf η‖ ≤ 1 * ‖η‖
          nlinarith)
    refine ⟨Qop, fun ξ η => hQf_ip ξ η, LinearMap.mkContinuous_norm_le _ zero_le_one _⟩
  obtain ⟨Qop, hQop_ip, hQ_norm⟩ := hQop_ex
  have hQ_mem : Qop ∈ SInf := by
    have hcl := SInf_wotClosed
    change IsClosed {T : HInf →WOT[ℂ] HInf | T.toCLM ∈ SInf} at hcl
    have ht_wot : Tendsto (fun n => ContinuousLinearMapWOT.ofCLM (T n)) atTop
        (𝓝 (ContinuousLinearMapWOT.ofCLM Qop)) := by
      rw [ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto]
      intro ξ η
      simpa [hQop_ip] using hB_tend η ξ
    exact hcl.mem_of_tendsto ht_wot (Eventually.of_forall hmem)
  have hQ_sa : IsSelfAdjoint Qop := by
    change ContinuousLinearMap.adjoint Qop = Qop
    apply ContinuousLinearMap.ext; intro η
    refine ext_inner_left ℂ fun ξ => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, hQop_ip, hQop_ip]
    have ht1 := (Complex.continuous_conj.tendsto (B η ξ)).comp (hB_tend η ξ)
    have ht2 := hB_tend ξ η
    refine tendsto_nhds_unique (ht1.congr fun n => ?_) ht2
    change conj (inner ℂ η (T n ξ)) = inner ℂ ξ (T n η)
    have ha : ContinuousLinearMap.adjoint (T n) = T n := hsa n
    rw [← inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right, ha, Complex.conj_conj]
  have hQ_ge : ∀ n ξ, (inner ℂ ξ (T n ξ)).re ≤ (inner ℂ ξ (Qop ξ)).re := fun n ξ => by
    have ht1 : Tendsto (fun n => (inner ℂ ξ (T n ξ)).re) atTop (𝓝 (B ξ ξ).re) :=
      (Complex.continuous_re.tendsto (B ξ ξ)).comp (hB_tend ξ ξ)
    have heq : (inner ℂ ξ (Qop ξ)).re = (hre_tend ξ).choose := by
      rw [hQop_ip]
      exact tendsto_nhds_unique ht1 (hre_tend ξ).choose_spec.1
    rw [heq]
    exact (hre_tend ξ).choose_spec.2.2.2 n
  have hQ_sot : ∀ ξ : HInf, Tendsto (fun n => T n ξ) atTop (𝓝 (Qop ξ)) := fun ξ => by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hdiff_bdd : ∀ n, ‖Qop - T n‖ ≤ 2 := fun n =>
      le_trans (norm_sub_le _ _) (by linarith [hQ_norm, hnorm_T n])
    have hsq_le : ∀ n, ‖(Qop - T n) ξ‖ ^ 2 ≤ 2 * (inner ℂ ξ ((Qop - T n) ξ)).re := fun n => by
      let D := Qop - T n
      have hD_sa : ContinuousLinearMap.adjoint D = D := by
        show ContinuousLinearMap.adjoint (Qop - T n) = Qop - T n
        rw [map_sub, show ContinuousLinearMap.adjoint Qop = Qop from hQ_sa,
          show ContinuousLinearMap.adjoint (T n) = T n from hsa n]
      have hD_nn : ∀ η, 0 ≤ (inner ℂ η (D η)).re := fun η => by
        change 0 ≤ (inner ℂ η (Qop η - T n η)).re
        rw [inner_sub_right, Complex.sub_re]
        linarith [hQ_ge n η]
      have hD_cs := positive_op_cs D hD_sa hD_nn ξ (D ξ)
      have hleft : inner ℂ ξ (D (D ξ)) = ((‖D ξ‖ ^ 2 : ℝ) : ℂ) := by
        rw [← ContinuousLinearMap.adjoint_inner_left, hD_sa, inner_self_eq_complex]
      rw [hleft, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at hD_cs
      have hrb : (inner ℂ (D ξ) (D (D ξ))).re ≤ 2 * ‖D ξ‖ ^ 2 := by
        calc (inner ℂ (D ξ) (D (D ξ))).re
            ≤ ‖inner ℂ (D ξ) (D (D ξ))‖ := Complex.re_le_norm _
          _ ≤ ‖D ξ‖ * ‖D (D ξ)‖ := norm_inner_le_norm _ _
          _ ≤ ‖D ξ‖ * (2 * ‖D ξ‖) := mul_le_mul_of_nonneg_left
              (le_trans (ContinuousLinearMap.le_opNorm D (D ξ))
                (mul_le_mul_of_nonneg_right (hdiff_bdd n) (norm_nonneg _))) (norm_nonneg _)
          _ = 2 * ‖D ξ‖ ^ 2 := by ring
      have hcomb := le_trans hD_cs (mul_le_mul_of_nonneg_left hrb (hD_nn ξ))
      by_cases h0 : ‖D ξ‖ ^ 2 = 0
      · rw [h0]; exact mul_nonneg (by norm_num) (hD_nn ξ)
      · have hpos : 0 < ‖D ξ‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm h0)
        nlinarith [show ‖D ξ‖ ^ 4 = (‖D ξ‖ ^ 2) ^ 2 by ring,
          show (‖D ξ‖ ^ 2) ^ 2 = ‖D ξ‖ ^ 2 * ‖D ξ‖ ^ 2 by ring]
    have hlim0 : Tendsto (fun n => 2 * (inner ℂ ξ ((Qop - T n) ξ)).re) atTop (𝓝 0) := by
      have ht1 : Tendsto (fun n => (inner ℂ ξ (T n ξ)).re) atTop (𝓝 (B ξ ξ).re) :=
        (Complex.continuous_re.tendsto (B ξ ξ)).comp (hB_tend ξ ξ)
      have ht := ht1.const_sub (inner ℂ ξ (Qop ξ)).re
      have hz : (inner ℂ ξ (Qop ξ)).re - (B ξ ξ).re = 0 := by rw [hQop_ip, sub_self]
      rw [hz] at ht
      have heq : ∀ n, 2 * ((inner ℂ ξ (Qop ξ)).re - (inner ℂ ξ (T n ξ)).re) =
          2 * (inner ℂ ξ ((Qop - T n) ξ)).re := fun n => by
        change 2 * ((inner ℂ ξ (Qop ξ)).re - (inner ℂ ξ (T n ξ)).re) =
          2 * (inner ℂ ξ (Qop ξ - T n ξ)).re
        rw [inner_sub_right, Complex.sub_re]
      have ht2 := ht.const_mul 2
      rw [mul_zero] at ht2
      exact ht2.congr heq
    have hsq_t : Tendsto (fun n => ‖(Qop - T n) ξ‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ => sq_nonneg _) hsq_le hlim0
    have hfin := (Real.continuous_sqrt.tendsto 0).comp hsq_t
    rw [Real.sqrt_zero] at hfin
    exact hfin.congr fun n => by
      dsimp only [Function.comp_def]
      change √(‖Qop ξ - T n ξ‖ ^ 2) = ‖T n ξ - Qop ξ‖
      rw [Real.sqrt_sq (norm_nonneg _), norm_sub_rev]
  exact ⟨⟨Qop, hQ_mem⟩, Subtype.ext hQ_sa, hQ_sot, hQ_ge⟩

private lemma SInf_corner_scalar_of_minimal (p : SInf) (hp : IsStarProjection p)
    (hmin : ∀ q : SInf, IsStarProjection q → q ≠ 0 → p * q = q → q * p = q → q = p)
    (hp0 : p ≠ 0) (a : SInf) (hsa : IsSelfAdjoint a) (hpa : p * a = a) (hap : a * p = a) :
    ∃ c : ℝ, a = (c : ℂ) • p := by
  let C := OAI.FreeGroupFactorMain.Amplification.Corner p hp
  let _ : CStarAlgebra C := inferInstance
  let instPO : PartialOrder C := CStarAlgebra.spectralOrder C
  let _ : LE C := instPO.toLE
  let _ : Preorder C := instPO.toPreorder
  let _ : PartialOrder C := instPO
  let _ : StarOrderedRing C := CStarAlgebra.spectralOrderedRing C
  let ac : C := ⟨a, hpa, hap⟩
  have hac_sa : IsSelfAdjoint ac := Subtype.ext hsa
  have _ : Nontrivial C := ⟨⟨⟨p, hp.isIdempotentElem.eq, hp.isIdempotentElem.eq⟩, 0,
    fun h => hp0 (congrArg Subtype.val h)⟩⟩
  have hspec_sub : ∀ r₁ r₂ : ℝ, r₁ ∈ spectrum ℝ ac → r₂ ∈ spectrum ℝ ac → r₁ < r₂ → False := by
    intro r₁ r₂ hr₁ hr₂ hlt
    let r : ℝ := (r₁ + r₂) / 2
    let ramp : ℕ → ℝ → ℝ := fun n t => max 0 (min 1 (((n : ℝ) + 1) * (t - r)))
    let rampL : ℝ → ℝ := fun t => max 0 (min 1 ((2 / (r - r₁)) * (r - t)))
    have hramp_c : ∀ n, Continuous (ramp n) := fun n => by fun_prop
    have hrampL_c : Continuous rampL := by fun_prop
    let Fc : ℕ → C := fun n => cfc (ramp n) ac
    let Tc : ℕ → SInf := fun n => (Fc n).val
    have hFc_sa : ∀ n, IsSelfAdjoint (Fc n) := fun n => cfc_predicate _ _
    have hTc_sa : ∀ n, IsSelfAdjoint (Tc n) := fun n => congrArg Subtype.val (hFc_sa n)
    have hFc_nn : ∀ n, 0 ≤ Fc n := fun n => cfc_nonneg (a := ac) fun t _ => le_max_left 0 _
    have hFc_le1 : ∀ n, Fc n ≤ (1 : C) := fun n => by
      calc Fc n = cfc (ramp n) ac := rfl
        _ ≤ cfc (fun _ : ℝ => (1 : ℝ)) ac :=
          cfc_mono (a := ac) fun t _ => max_le zero_le_one (min_le_left _ _)
        _ = 1 := cfc_const_one ℝ ac
    have hFc_mono : Monotone Fc := fun n m hnm => cfc_mono (a := ac) fun t _ => by
      by_cases ht : r ≤ t
      · exact max_le_max le_rfl (min_le_min le_rfl
          (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hnm 1) (by linarith)))
      · have h1 : ramp n t = 0 := max_eq_left (le_trans (min_le_right _ _)
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)))
        have h2 : ramp m t = 0 := max_eq_left (le_trans (min_le_right _ _)
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)))
        simp [h1, h2]
    have hTc_nn : ∀ n ξ, 0 ≤ (inner ℂ ξ (((Tc n) : HInf →L[ℂ] HInf) ξ)).re := fun n ξ => by
      obtain ⟨s, hs⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hFc_nn n)
      have : Tc n = star s.val * s.val := congrArg Subtype.val hs
      rw [this]
      change 0 ≤ (inner ℂ ξ ((ContinuousLinearMap.adjoint (s.val : HInf →L[ℂ] HInf))
        ((s.val : HInf →L[ℂ] HInf) ξ))).re
      rw [ContinuousLinearMap.adjoint_inner_right, inner_self_re]
      exact sq_nonneg _
    have hTc_mono : ∀ n m ξ, n ≤ m →
        (inner ℂ ξ (((Tc n) : HInf →L[ℂ] HInf) ξ)).re ≤
        (inner ℂ ξ (((Tc m) : HInf →L[ℂ] HInf) ξ)).re := fun n m ξ hnm => by
      have hdiff : 0 ≤ Fc m - Fc n := sub_nonneg.mpr (hFc_mono hnm)
      obtain ⟨s, hs⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hdiff
      have hval : Tc m - Tc n = star s.val * s.val := congrArg Subtype.val hs
      have h0 : 0 ≤ (inner ℂ ξ (((Tc m - Tc n) : HInf →L[ℂ] HInf) ξ)).re := by
        rw [show ((Tc m : HInf →L[ℂ] HInf) - (Tc n : HInf →L[ℂ] HInf)) =
          ((Tc m - Tc n : SInf) : HInf →L[ℂ] HInf) from rfl, hval]
        change 0 ≤ (inner ℂ ξ ((ContinuousLinearMap.adjoint (s.val : HInf →L[ℂ] HInf))
          ((s.val : HInf →L[ℂ] HInf) ξ))).re
        rw [ContinuousLinearMap.adjoint_inner_right, inner_self_re]
        exact sq_nonneg _
      change 0 ≤ (inner ℂ ξ ((Tc m : HInf →L[ℂ] HInf) ξ - (Tc n : HInf →L[ℂ] HInf) ξ)).re at h0
      rw [inner_sub_right, Complex.sub_re] at h0
      linarith
    have hTc_ub : ∀ n ξ, (inner ℂ ξ (((Tc n) : HInf →L[ℂ] HInf) ξ)).re ≤ ‖ξ‖ ^ 2 := fun n ξ => by
      have hdiff : 0 ≤ (1 : C) - Fc n := sub_nonneg.mpr (hFc_le1 n)
      obtain ⟨s, hs⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hdiff
      have hval : p - Tc n = star s.val * s.val := congrArg Subtype.val hs
      have h0 : 0 ≤ (inner ℂ ξ (((p - Tc n) : HInf →L[ℂ] HInf) ξ)).re := by
        rw [show ((p : HInf →L[ℂ] HInf) - (Tc n : HInf →L[ℂ] HInf)) =
          ((p - Tc n : SInf) : HInf →L[ℂ] HInf) from rfl, hval]
        change 0 ≤ (inner ℂ ξ ((ContinuousLinearMap.adjoint (s.val : HInf →L[ℂ] HInf))
          ((s.val : HInf →L[ℂ] HInf) ξ))).re
        rw [ContinuousLinearMap.adjoint_inner_right, inner_self_re]
        exact sq_nonneg _
      have hp_le : (inner ℂ ξ ((p : HInf →L[ℂ] HInf) ξ)).re ≤ ‖ξ‖ ^ 2 := by
        have hself : (inner ℂ ξ ((p : HInf →L[ℂ] HInf) ξ)).re = ‖(p : HInf →L[ℂ] HInf) ξ‖ ^ 2 := by
          have := congrArg (fun x : SInf => (inner ℂ ξ ((x : HInf →L[ℂ] HInf) ξ)).re)
            (show p = star p * p by rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq])
          rw [this]
          change (inner ℂ ξ ((ContinuousLinearMap.adjoint (p : HInf →L[ℂ] HInf))
            ((p : HInf →L[ℂ] HInf) ξ))).re = _
          rw [ContinuousLinearMap.adjoint_inner_right, inner_self_re]
        rw [hself]
        have hp_norm : ‖(p : HInf →L[ℂ] HInf)‖ ≤ 1 := by
          have := CStarRing.norm_star_mul_self (x := (p : HInf →L[ℂ] HInf))
          have hps : star (p : HInf →L[ℂ] HInf) = (p : HInf →L[ℂ] HInf) :=
            congrArg Subtype.val hp.isSelfAdjoint.star_eq
          have hpi : (p : HInf →L[ℂ] HInf) * (p : HInf →L[ℂ] HInf) = (p : HInf →L[ℂ] HInf) :=
            congrArg Subtype.val hp.isIdempotentElem.eq
          rw [hps, hpi] at this
          nlinarith [norm_nonneg (p : HInf →L[ℂ] HInf)]
        have h1 := le_trans (ContinuousLinearMap.le_opNorm (p : HInf →L[ℂ] HInf) ξ)
          (mul_le_mul_of_nonneg_right hp_norm (norm_nonneg ξ))
        nlinarith [norm_nonneg ((p : HInf →L[ℂ] HInf) ξ), norm_nonneg ξ]
      change 0 ≤ (inner ℂ ξ ((p : HInf →L[ℂ] HInf) ξ - (Tc n : HInf →L[ℂ] HInf) ξ)).re at h0
      rw [inner_sub_right, Complex.sub_re] at h0
      linarith
    obtain ⟨Q, hQ_sa, hQ_sot, hQ_ge⟩ :=
      wot_monotone_sot_limit (fun n => (Tc n : HInf →L[ℂ] HInf)) (fun n => (Tc n).2)
        (fun n => congrArg Subtype.val (hTc_sa n)) hTc_nn hTc_mono hTc_ub
    have hpQ : p * Q = Q := Subtype.ext (ContinuousLinearMap.ext fun ξ => by
      have h1 := ((p : HInf →L[ℂ] HInf).continuous.tendsto _).comp (hQ_sot ξ)
      have h2 := (hQ_sot ξ).congr fun n => by
        exact (congrArg (fun x : SInf => (x : HInf →L[ℂ] HInf) ξ) (Fc n).2.1).symm
      exact tendsto_nhds_unique h1 h2)
    have hQp : Q * p = Q := Subtype.ext (ContinuousLinearMap.ext fun ξ =>
      tendsto_nhds_unique (hQ_sot ((p : HInf →L[ℂ] HInf) ξ))
        ((hQ_sot ξ).congr fun n => by
          exact (congrArg (fun x : SInf => (x : HInf →L[ℂ] HInf) ξ) (Fc n).2.2).symm))
    have hTkQ : ∀ k, Tc k * Q = Tc k := fun k => by
      have hnorm_est : ∀ m : ℕ, ‖Tc k * (p - Tc m)‖ ≤ ((k : ℝ) + 1) / ((m : ℝ) + 1) := fun m => by
        have heq_c : (Fc k * (1 - Fc m)).val = Tc k * (p - Tc m) := rfl
        have hcfc : Fc k * (1 - Fc m) = cfc (fun t => ramp k t * (1 - ramp m t)) ac := by
          dsimp only [Fc]
          have hsub : (1 : C) - cfc (ramp m) ac = cfc (fun t => 1 - ramp m t) ac := by
            rw [← cfc_const_one ℝ ac,
              ← cfc_sub (a := ac) (f := fun _ : ℝ => (1 : ℝ)) (g := ramp m)
                continuous_const.continuousOn (hramp_c m).continuousOn]
          rw [hsub, ← cfc_mul (a := ac) (f := ramp k) (g := fun t => 1 - ramp m t)
            (hramp_c k).continuousOn (continuous_const.sub (hramp_c m)).continuousOn]
        have hbd : ∀ t ∈ spectrum ℝ ac, ‖ramp k t * (1 - ramp m t)‖ ≤ ((k : ℝ) + 1) / ((m : ℝ) + 1) := by
          intro t _
          have hrk0 : 0 ≤ ramp k t := le_max_left _ _
          have hrm1 : 0 ≤ 1 - ramp m t := sub_nonneg.mpr (max_le zero_le_one (min_le_left _ _))
          rw [Real.norm_of_nonneg (mul_nonneg hrk0 hrm1)]
          by_cases h1 : t ≤ r
          · have : ramp k t = 0 := max_eq_left (le_trans (min_le_right _ _)
              (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)))
            rw [this, zero_mul]; positivity
          · by_cases h2 : r + 1 / ((m : ℝ) + 1) ≤ t
            · have hm1 : 1 ≤ ((m : ℝ) + 1) * (t - r) := by
                have := mul_le_mul_of_nonneg_left (by linarith : 1 / ((m : ℝ) + 1) ≤ t - r)
                  (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)
                rwa [mul_one_div_cancel (by positivity : ((m : ℝ) + 1) ≠ 0)] at this
              have : ramp m t = 1 := by
                simp only [ramp, min_eq_left hm1, max_eq_right zero_le_one]
              rw [this, sub_self, mul_zero]; positivity
            · push Not at h1 h2
              have hrk_le : ramp k t ≤ ((k : ℝ) + 1) / ((m : ℝ) + 1) := by
                refine max_le (by positivity) (le_trans (min_le_right _ _) ?_)
                calc ((k : ℝ) + 1) * (t - r)
                    ≤ ((k : ℝ) + 1) * (1 / ((m : ℝ) + 1)) :=
                      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
                  _ = ((k : ℝ) + 1) / ((m : ℝ) + 1) := by ring
              have hrm_le : 1 - ramp m t ≤ 1 := by linarith [le_max_left 0 (min 1 (((m : ℝ) + 1) * (t - r)))]
              calc ramp k t * (1 - ramp m t)
                  ≤ (((k : ℝ) + 1) / ((m : ℝ) + 1)) * 1 := mul_le_mul hrk_le hrm_le hrm1 (by positivity)
                _ = ((k : ℝ) + 1) / ((m : ℝ) + 1) := mul_one _
        change ‖(Fc k * (1 - Fc m)).val‖ ≤ _
        rw [hcfc]
        exact norm_cfc_le (by positivity) hbd
      apply Subtype.ext; ext ξ
      have ht : Tendsto (fun m => ((Tc k * (p - Tc m) : SInf) : HInf →L[ℂ] HInf) ξ)
          atTop (𝓝 (((Tc k * (p - Q) : SInf) : HInf →L[ℂ] HInf) ξ)) := by
        have h1 := ((Tc k : HInf →L[ℂ] HInf).continuous.tendsto _).comp ((tendsto_const_nhds (x := (p : HInf →L[ℂ] HInf) ξ)).sub (hQ_sot ξ))
        exact h1
      have h0 : Tendsto (fun m => ((Tc k * (p - Tc m) : SInf) : HInf →L[ℂ] HInf) ξ) atTop (𝓝 0) :=
        squeeze_zero_norm (fun m => le_trans (ContinuousLinearMap.le_opNorm _ ξ)
          (mul_le_mul_of_nonneg_right (hnorm_est m) (norm_nonneg ξ)))
          (by simpa [div_eq_mul_inv] using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
            ((k : ℝ) + 1)).mul_const ‖ξ‖)
      have heq0 := tendsto_nhds_unique ht h0
      have : ((Tc k * p - Tc k * Q : SInf) : HInf →L[ℂ] HInf) ξ = 0 := by
        simpa [mul_sub] using heq0
      have hTp : Tc k * p = Tc k := (Fc k).2.2
      rw [hTp] at this
      exact congrArg (fun u : HInf => u _) (sub_eq_zero.mp this).symm
    have hQQ : Q * Q = Q := Subtype.ext (ContinuousLinearMap.ext fun ξ =>
      tendsto_nhds_unique (hQ_sot ((Q : HInf →L[ℂ] HInf) ξ))
        ((hQ_sot ξ).congr fun k => by
          exact (congrArg (fun x : SInf => (x : HInf →L[ℂ] HInf) ξ) (hTkQ k)).symm))
    have hQ_proj : IsStarProjection Q := ⟨hQQ, hQ_sa⟩
    have hQ_ne0 : Q ≠ 0 := by
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (r₂ - r))
      have hge1 : 1 ≤ ((n : ℝ) + 1) * (r₂ - r) := by
        have hpos : 0 < r₂ - r := by dsimp only [r]; linarith
        have := (div_lt_iff₀ hpos).mp hn
        nlinarith
      have hval1 : ramp n r₂ = 1 := by simp only [ramp, min_eq_left hge1, max_eq_right zero_le_one]
      have h1_mem : (1 : ℝ) ∈ spectrum ℝ (Fc n) := by
        rw [cfc_map_spectrum (ramp n) ac]
        exact ⟨r₂, hr₂, hval1⟩
      have hTn_ne0 : Tc n ≠ 0 := by
        intro h0
        have hFc0 : Fc n = 0 := Subtype.ext h0
        rw [hFc0, spectrum.zero_eq] at h1_mem
        exact one_ne_zero h1_mem
      intro hQ0
      have hTc0 : ∀ ξ, (inner ℂ ξ (((Tc n) : HInf →L[ℂ] HInf) ξ)).re = 0 := fun ξ =>
        le_antisymm (by simpa [hQ0] using hQ_ge n ξ) (hTc_nn n ξ)
      have hsq : ∃ s : C, Fc n = star s * s := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hFc_nn n)
      obtain ⟨s, hs⟩ := hsq
      have hs0 : s.val = 0 := Subtype.ext (ContinuousLinearMap.ext fun ξ => by
        have h0 := hTc0 ξ
        have hval : Tc n = star s.val * s.val := congrArg Subtype.val hs
        rw [hval] at h0
        change (inner ℂ ξ ((ContinuousLinearMap.adjoint (s.val : HInf →L[ℂ] HInf))
          ((s.val : HInf →L[ℂ] HInf) ξ))).re = 0 at h0
        rw [ContinuousLinearMap.adjoint_inner_right, inner_self_re] at h0
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
      apply hTn_ne0
      rw [show Tc n = star s.val * s.val from congrArg Subtype.val hs, hs0, mul_zero]
    have hQ_nep : Q ≠ p := by
      let hc : C := cfc rampL ac
      have hh_ne0 : hc.val ≠ 0 := by
        have hr1_eq : rampL r₁ = 1 := by
          have hpos : 0 < r - r₁ := by dsimp only [r]; linarith
          have h2 : 1 ≤ 2 / (r - r₁) * (r - r₁) := by rw [div_mul_cancel₀ _ hpos.ne']; norm_num
          simp only [rampL, min_eq_left h2, max_eq_right zero_le_one]
        have h1_mem : (1 : ℝ) ∈ spectrum ℝ hc := by
          rw [cfc_map_spectrum rampL ac]; exact ⟨r₁, hr₁, hr1_eq⟩
        intro h0
        have : hc = 0 := Subtype.ext h0
        rw [this, spectrum.zero_eq] at h1_mem
        exact one_ne_zero h1_mem
      have hmul0 : ∀ n, hc.val * Tc n = 0 := fun n => by
        change (hc * Fc n).val = 0
        have hprod : hc * Fc n = cfc (fun t => rampL t * ramp n t) ac := (cfc_mul ..).symm
        rw [hprod]
        have hz : (fun t => rampL t * ramp n t) = 0 := by
          ext t
          by_cases ht : t ≤ r
          · have : ramp n t = 0 := max_eq_left (le_trans (min_le_right _ _)
              (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)))
            simp [this]
          · have : rampL t = 0 := max_eq_left (le_trans (min_le_right _ _)
              (mul_nonpos_of_nonneg_of_nonpos
                (div_nonneg (by norm_num) (by dsimp only [r]; linarith)) (by linarith)))
            simp [this]
        rw [hz, cfc_zero]; rfl
      intro hQp_eq
      apply hh_ne0
      apply Subtype.ext; ext ξ
      have ht := ((hc.val : HInf →L[ℂ] HInf).continuous.tendsto _).comp (hQ_sot ξ)
      have h0 : Tendsto (fun n => ((hc.val * Tc n : SInf) : HInf →L[ℂ] HInf) ξ) atTop (𝓝 0) := by
        simp_rw [hmul0]; exact tendsto_const_nhds
      have hres := tendsto_nhds_unique ht h0
      rw [hQp_eq] at hres
      have hhp : hc.val * p = hc.val := hc.2.2
      change ((hc.val * p : SInf) : HInf →L[ℂ] HInf) ξ = 0 at hres
      rw [hhp] at hres
      exact congrArg (fun u : HInf => u _) hres
    exact hQ_nep (hmin Q hQ_proj hQ_ne0 hpQ hQp)
  obtain ⟨c, hc⟩ := ContinuousFunctionalCalculus.spectrum_nonempty (R := ℝ) ac hac_sa
  refine ⟨c, ?_⟩
  have hshift : ∀ r : ℝ, r ∈ spectrum ℝ (ac - c • (1 : C)) ↔ r + c ∈ spectrum ℝ ac := fun r => by
    simp only [spectrum.mem_iff]
    have heq : algebraMap ℝ C r - (ac - c • (1 : C)) = algebraMap ℝ C (r + c) - ac := by
      rw [Algebra.algebraMap_eq_smul_one r, Algebra.algebraMap_eq_smul_one (r + c), add_smul]
      abel
    rw [heq]
  have hspec_eq : spectrum ℝ (ac - c • (1 : C)) = {0} := by
    ext r
    simp only [Set.mem_singleton_iff, hshift]
    constructor
    · intro hr
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hspec_sub (r + c) c hr hc (by linarith)
      · exact hspec_sub c (r + c) hc hr (by linarith)
    · rintro rfl; simpa using hc
  have hcsa : IsSelfAdjoint (ac - c • (1 : C)) :=
    hac_sa.sub (by change star (c • (1 : C)) = c • (1 : C); rw [star_smul, star_one, star_trivial])
  have hzero : ac - c • (1 : C) = 0 := by
    rw [← cfc_id' ℝ (ac - c • (1 : C)) hcsa]
    calc cfc (fun t : ℝ => t) (ac - c • (1 : C))
        = cfc (fun _ : ℝ => (0 : ℝ)) (ac - c • (1 : C)) :=
          cfc_congr fun t ht => by simpa [hspec_eq] using ht
      _ = 0 := cfc_zero ℝ (ac - c • (1 : C))
  have : ac = c • (1 : C) := sub_eq_zero.mp hzero
  exact congrArg Subtype.val this

private lemma SInf_corner_scalar_all (p : SInf) (hp : IsStarProjection p)
    (hmin : ∀ q : SInf, IsStarProjection q → q ≠ 0 → p * q = q → q * p = q → q = p)
    (hp0 : p ≠ 0) (y : SInf) :
    ∃ c : ℂ, p * y * p = c • p := by
  let a : SInf := p * y * p
  have hpa : p * a = a := by simp [a, ← mul_assoc, hp.isIdempotentElem.eq]
  have hap : a * p = a := by simp [a, mul_assoc, hp.isIdempotentElem.eq]
  let reA : SInf := (1 / 2 : ℂ) • (a + star a)
  let imA : SInf := (-(Complex.I / 2)) • (a - star a)
  have hsa_re : IsSelfAdjoint reA := by
    change star reA = reA; simp [reA, star_smul, star_add, add_comm]
  have hsa_im : IsSelfAdjoint imA := by
    change star imA = imA
    simp only [imA, star_smul, star_sub, star_neg, star_div₀, star_ofNat, Complex.star_def,
      Complex.conj_I, neg_div, neg_neg, star_star]
    rw [show star a - a = -(a - star a) by abel, smul_neg, ← neg_smul]
  have hpa_s : p * star a = star a := by
    have := congrArg star hap; simpa [star_mul, hp.isSelfAdjoint.star_eq] using this
  have hap_s : star a * p = star a := by
    have := congrArg star hpa; simpa [star_mul, hp.isSelfAdjoint.star_eq] using this
  obtain ⟨r1, hr1⟩ := SInf_corner_scalar_of_minimal p hp hmin hp0 reA hsa_re
    (by simp [reA, mul_add, hpa, hpa_s]) (by simp [reA, add_mul, hap, hap_s])
  obtain ⟨r2, hr2⟩ := SInf_corner_scalar_of_minimal p hp hmin hp0 imA hsa_im
    (by simp [imA, mul_sub, hpa, hpa_s]) (by simp [imA, sub_mul, hap, hap_s])
  refine ⟨(r1 : ℂ) + Complex.I * (r2 : ℂ), ?_⟩
  have hdecomp : a = reA + Complex.I • imA := by
    simp only [reA, imA, smul_smul]
    have h1 : Complex.I * -(Complex.I / 2) = (1 / 2 : ℂ) := by
      have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
      calc Complex.I * -(Complex.I / 2) = -(Complex.I * Complex.I) / 2 := by ring
        _ = (1 / 2 : ℂ) := by rw [hII]; norm_num
    rw [h1]
    simp [smul_add, smul_sub, ← add_smul]
    module
  rw [show p * y * p = a from rfl, hdecomp, hr1, hr2, smul_smul, ← add_smul]

private lemma SInf_exists_cross (p e : SInf) (hp : IsStarProjection p) (he : IsStarProjection e)
    (hp0 : p ≠ 0) (he0 : e ≠ 0) :
    ∃ x : SInf, e * x * p ≠ 0 := by
  by_contra hall
  push Not at hall
  let I : Submodule ℂ HInf :=
    { carrier := {y | ∀ x : SInf, ((p * x : SInf) : HInf →L[ℂ] HInf) y = 0}
      zero_mem' := fun x => map_zero _
      add_mem' := fun ha hb x => by
        change ((p * x : SInf) : HInf →L[ℂ] HInf) (_ + _) = 0
        rw [map_add, ha x, hb x, add_zero]
      smul_mem' := fun c _ ha x => by
        change ((p * x : SInf) : HInf →L[ℂ] HInf) (c • _) = 0
        rw [map_smul, ha x, smul_zero] }
  have hI_cl : IsClosed (I : Set HInf) := by
    have : (I : Set HInf) = ⋂ x : SInf, {y | ((p * x : SInf) : HInf →L[ℂ] HInf) y = 0} := by
      ext y; simp [I]
    rw [this]
    exact isClosed_iInter fun x => isClosed_eq ((p * x : SInf) : HInf →L[ℂ] HInf).continuous continuous_const
  have _ : CompleteSpace I := hI_cl.completeSpace_coe
  let zOp : HInf →L[ℂ] HInf := I.subtypeL.comp I.orthogonalProjectionOnto
  have hsub_orth : ∀ u : HInf, u - zOp u ∈ Iᗮ := fun u => by
    rw [Submodule.mem_orthogonal]
    intro v hv
    rw [inner_sub_right, show zOp u = (I.orthogonalProjectionOnto u : HInf) from rfl]
    refine sub_eq_zero.mpr ?_
    rw [← inner_conj_symm v u, ← inner_conj_symm v (I.orthogonalProjectionOnto u : HInf)]
    congr 1
    change inner ℂ u v = inner ℂ (I.starProjection u) v
    conv_lhs => rw [← Submodule.starProjection_eq_self_iff.mpr hv]
    exact (Submodule.inner_starProjection_left_eq_right I u v).symm
  have hz_mem : zOp ∈ SInf := by
    let C1 : Set (HInf →L[ℂ] HInf) :=
      (StarSubalgebra.centralizer ℂ (OAI.FreeGroupFactorMain.leftTranslations FInf) :
        Set (HInf →L[ℂ] HInf))
    change zOp ∈ StarSubalgebra.centralizer ℂ C1
    rw [StarSubalgebra.mem_centralizer_iff]
    intro T hT
    have hT_inv : ∀ w ∈ I, T w ∈ I := fun w hw x => by
      have hpx : ((p * x : SInf) : HInf →L[ℂ] HInf) ∈ StarSubalgebra.centralizer ℂ C1 := (p * x).2
      rw [StarSubalgebra.mem_centralizer_iff] at hpx
      have hcomm : T * ((p * x : SInf) : HInf →L[ℂ] HInf) =
          ((p * x : SInf) : HInf →L[ℂ] HInf) * T := (hpx T hT).1
      have happ : ((p * x : SInf) : HInf →L[ℂ] HInf) (T w) =
          T (((p * x : SInf) : HInf →L[ℂ] HInf) w) :=
        congrArg (fun L : HInf →L[ℂ] HInf => L w) hcomm.symm
      rw [happ, hw x, map_zero]
    have hTs_inv : ∀ w ∈ I, ContinuousLinearMap.adjoint T w ∈ I := fun w hw x => by
      have hpx : ((p * x : SInf) : HInf →L[ℂ] HInf) ∈ StarSubalgebra.centralizer ℂ C1 := (p * x).2
      rw [StarSubalgebra.mem_centralizer_iff] at hpx
      have hcomm : star T * ((p * x : SInf) : HInf →L[ℂ] HInf) =
          ((p * x : SInf) : HInf →L[ℂ] HInf) * star T := (hpx T hT).2
      have happ : ((p * x : SInf) : HInf →L[ℂ] HInf) (ContinuousLinearMap.adjoint T w) =
          ContinuousLinearMap.adjoint T (((p * x : SInf) : HInf →L[ℂ] HInf) w) :=
        congrArg (fun L : HInf →L[ℂ] HInf => L w) hcomm.symm
      rw [happ, hw x, map_zero]
    have hz_comm : ∀ (L : HInf →L[ℂ] HInf), (∀ w ∈ I, L w ∈ I) →
        (∀ w ∈ I, ContinuousLinearMap.adjoint L w ∈ I) → L * zOp = zOp * L := fun L hL hLs => by
      apply ContinuousLinearMap.ext; intro y
      have hperp_inv : ∀ u ∈ Iᗮ, L u ∈ Iᗮ := fun u hu w hw => by
        rw [← ContinuousLinearMap.adjoint_inner_left]
        exact hu _ (hLs w hw)
      have h1 : zOp (L (zOp y)) = L (zOp y) :=
        congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
          ⟨L (zOp y), hL _ (I.orthogonalProjectionOnto y).2⟩)
      have h2 : zOp (L (y - zOp y)) = 0 :=
        congrArg Subtype.val (Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
          (hperp_inv _ (hsub_orth y)))
      change L (zOp y) = zOp (L y)
      have hsplit : y = zOp y + (y - zOp y) := by abel
      conv_rhs => rw [hsplit, map_add, map_add, h1, h2, add_zero]
    refine ⟨hz_comm T hT_inv hTs_inv, hz_comm (ContinuousLinearMap.adjoint T) hTs_inv
      (fun w hw => by simpa [ContinuousLinearMap.adjoint_adjoint] using hT_inv w hw)⟩
  have hz_center : ∀ y : SInf, y * ⟨zOp, hz_mem⟩ = ⟨zOp, hz_mem⟩ * y := fun y => by
    apply Subtype.ext; apply ContinuousLinearMap.ext; intro w
    have hinv : ∀ u ∈ I, (y : HInf →L[ℂ] HInf) u ∈ I := fun u hu x => by
      have := hu (x * y)
      simpa [mul_assoc] using this
    have hsinv : ∀ u ∈ I, ContinuousLinearMap.adjoint (y : HInf →L[ℂ] HInf) u ∈ I := fun u hu x => by
      have := hu (x * star y)
      change ((p * x : SInf) : HInf →L[ℂ] HInf) ((star y : SInf).val u) = 0
      simpa [mul_assoc] using this
    have hperp : ∀ u ∈ Iᗮ, (y : HInf →L[ℂ] HInf) u ∈ Iᗮ := fun u hu v hv => by
      rw [← ContinuousLinearMap.adjoint_inner_left]
      exact hu _ (hsinv v hv)
    have h1 : zOp ((y : HInf →L[ℂ] HInf) (zOp w)) = (y : HInf →L[ℂ] HInf) (zOp w) :=
      congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
        ⟨_, hinv _ (I.orthogonalProjectionOnto w).2⟩)
    have h2 : zOp ((y : HInf →L[ℂ] HInf) (w - zOp w)) = 0 :=
      congrArg Subtype.val (Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
        (hperp _ (hsub_orth w)))
    change (y : HInf →L[ℂ] HInf) (zOp w) = zOp ((y : HInf →L[ℂ] HInf) w)
    have hsplit : w = zOp w + (w - zOp w) := by abel
    conv_rhs => rw [hsplit, map_add, map_add, h1, h2, add_zero]
  obtain ⟨c, hc⟩ := SInf_factor ⟨zOp, hz_mem⟩ hz_center
  have hcz : zOp = c • (1 : HInf →L[ℂ] HInf) := congrArg Subtype.val hc
  have hI_eq_top : I = ⊤ := by
    by_contra hne
    have hI_bot : I = ⊥ := by
      have h0 : zOp * zOp = zOp := by
        apply ContinuousLinearMap.ext; intro w
        exact congrArg Subtype.val
          (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (I.orthogonalProjectionOnto w))
      rw [hcz, smul_mul_smul_comm, mul_one] at h0
      have hc2 : c * c = c := by
        have h1 := congrArg (fun L : HInf →L[ℂ] HInf => (L (lp.single 2 1 1)) 1) h0
        simpa [lp.single_apply] using h1
      have hc01 : c = 0 ∨ c = 1 := by
        have : c * (c - 1) = 0 := by linear_combination hc2
        exact mul_eq_zero.mp this |>.imp id sub_eq_zero.mp
      rcases hc01 with rfl | rfl
      · ext w
        simp only [Submodule.mem_bot]
        constructor
        · intro hw
          have hself : zOp w = w :=
            congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨w, hw⟩)
          simpa [hcz] using hself.symm
        · rintro rfl; exact I.zero_mem
      · exfalso; apply hne
        ext w; simp only [Submodule.mem_top, iff_true]
        have : zOp w = w := by simp [hcz]
        rw [← this]; exact (I.orthogonalProjectionOnto w).2
    have h_all_e : ∀ y : HInf, (e : HInf →L[ℂ] HInf) y ∈ I := fun y x => by
      have hadj : star (e * star x * p) = 0 := by rw [hall (star x), star_zero]
      have heq : p * x * e = 0 := by
        simpa [star_mul, hp.isSelfAdjoint.star_eq, he.isSelfAdjoint.star_eq, mul_assoc] using hadj
      exact congrArg (fun z : SInf => (z : HInf →L[ℂ] HInf) y) heq
    exact he0 (Subtype.ext (ContinuousLinearMap.ext fun y => by
      have := h_all_e y
      rw [hI_bot] at this
      exact this))
  apply hp0
  exact Subtype.ext (ContinuousLinearMap.ext fun y => by
    have hm : y ∈ I := by rw [hI_eq_top]; trivial
    simpa using hm 1)

theorem SInf_isII1Factor : OAI.Generator.IsII1Factor SInf := by
  refine ⟨?_, SInf_wotClosed, SInf_factor, ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun T : HInf →L[ℂ] HInf => (T (lp.single 2 1 1)) 1) h
    simp [lp.single_apply] at h1
  · intro v hv
    have hproj : star (1 - v * star v) * (1 - v * star v) = 1 - v * star v := by
      have hvv : v * (star v * (v * star v)) = v * star v := by
        rw [← mul_assoc (star v) v, hv, one_mul]
      calc star (1 - v * star v) * (1 - v * star v)
          = (1 - v * star v) * (1 - v * star v) := by simp [star_sub, star_mul]
        _ = 1 - v * star v - v * star v + v * (star v * (v * star v)) := by
            noncomm_ring
        _ = 1 - v * star v := by rw [hvv]; abel
    have hτ : τInf (star (1 - v * star v) * (1 - v * star v)) = 0 := by
      rw [hproj]
      have htr : τInf (v * star v) = τInf 1 := by
        rw [τInf_tracial v (star v), hv]
      have hsub : τInf (1 - v * star v) = τInf 1 - τInf (v * star v) := by
        unfold τInf
        change inner ℂ (lp.single 2 1 1)
          (lp.single 2 1 1 - ((v * star v : SInf) : HInf →L[ℂ] HInf) (lp.single 2 1 1)) = _
        rw [inner_sub_right]; rfl
      rw [hsub, htr, sub_self]
    have h0 := τInf_faithful (1 - v * star v) hτ
    exact (sub_eq_zero.mp h0).symm
  · intro p hp hp0
    by_contra hno
    push Not at hno
    have hmin : ∀ q : SInf, IsStarProjection q → q ≠ 0 → p * q = q → q * p = q → q = p :=
      fun q hq hq0 hpq hqp => by_contra fun hne => hno q hq hq0 hne hpq hqp
    have hvp_of_src : ∀ (u : SInf), star u * u = p → u * p = u := fun u hu => by
      have hd : star (u * (1 - p)) * (u * (1 - p)) = 0 := by
        rw [star_mul, star_sub, star_one, hp.isSelfAdjoint.star_eq]
        calc (1 - p) * star u * (u * (1 - p))
            = (1 - p) * (star u * u) * (1 - p) := by simp only [mul_assoc]
          _ = (1 - p) * p * (1 - p) := by rw [hu]
          _ = (p - p * p) * (1 - p) := by rw [sub_mul, one_mul]
          _ = 0 := by rw [hp.isIdempotentElem.eq, sub_self, zero_mul]
      have h0 : u * (1 - p) = 0 := τInf_faithful (u * (1 - p)) (by rw [hd]; simp [τInf])
      rw [mul_sub, mul_one] at h0
      exact (sub_eq_zero.mp h0).symm
    have hτp_pos : 0 < (τInf p).re := by
      have hre : (τInf p).re = ‖(p : HInf →L[ℂ] HInf) (lp.single 2 1 1)‖ ^ 2 := by
        have := congrArg (fun x : SInf => (τInf x).re)
          (show p = star p * p by rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq])
        rw [this]
        unfold τInf
        change (inner ℂ (lp.single 2 1 1)
          ((ContinuousLinearMap.adjoint (p : HInf →L[ℂ] HInf))
            ((p : HInf →L[ℂ] HInf) (lp.single 2 1 1)))).re = _
        rw [ContinuousLinearMap.adjoint_inner_right, inner_self_re]
      rw [hre]
      by_contra hle
      have h0 : τInf (star p * p) = 0 := by
        rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]
        apply Complex.ext
        · exact le_antisymm (hre ▸ not_lt.mp hle) (hre ▸ sq_nonneg _)
        · unfold τInf
          have := congrArg (fun x : SInf => (inner ℂ (lp.single 2 1 1)
            ((x : HInf →L[ℂ] HInf) (lp.single 2 1 1))).im)
            (show p = star p * p by rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq])
          rw [this]
          change (inner ℂ (lp.single 2 1 1)
            ((ContinuousLinearMap.adjoint (p : HInf →L[ℂ] HInf))
              ((p : HInf →L[ℂ] HInf) (lp.single 2 1 1)))).im = 0
          rw [ContinuousLinearMap.adjoint_inner_right, inner_self_im]
      exact hp0 (τInf_faithful p h0)
    let GoodK : ℕ → Prop := fun k => ∃ v : Fin k → SInf,
      (∀ i, star (v i) * v i = p) ∧
      (∀ i j, i ≠ j → (v i * star (v i)) * (v j * star (v j)) = 0)
    have hgood1 : GoodK 1 := ⟨fun _ => p,
      fun _ => by rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq],
      fun i j h => absurd (Subsingleton.elim i j) h⟩
    have hsum_proj : ∀ {k : ℕ} (v : Fin k → SInf),
        (∀ i, star (v i) * v i = p) →
        (∀ i j, i ≠ j → (v i * star (v i)) * (v j * star (v j)) = 0) →
        IsStarProjection (1 - ∑ i : Fin k, v i * star (v i)) := fun {k} v hsrc horth => by
      refine ⟨?_, ?_⟩
      · have hsq : (∑ i : Fin k, v i * star (v i)) * (∑ j : Fin k, v j * star (v j)) =
            ∑ i : Fin k, v i * star (v i) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.sum_eq_single i]
          · calc v i * star (v i) * (v i * star (v i))
                = v i * (star (v i) * v i) * star (v i) := by simp only [mul_assoc]
              _ = v i * p * star (v i) := by rw [hsrc i]
              _ = v i * star (v i) := by rw [hvp_of_src (v i) (hsrc i)]
          · intro j _ hji; exact horth i j hji.symm
          · intro hi; exact absurd (Finset.mem_univ i) hi
        change (1 - ∑ i : Fin k, v i * star (v i)) * (1 - ∑ i : Fin k, v i * star (v i)) =
          1 - ∑ i : Fin k, v i * star (v i)
        rw [sub_mul, one_mul, mul_sub, mul_one, hsq]
        abel
      · change star (1 - ∑ i : Fin k, v i * star (v i)) = 1 - ∑ i : Fin k, v i * star (v i)
        simp only [star_sub, star_one, star_sum, star_mul, star_star]
    have hτ_le1 : ∀ k, GoodK k → (k : ℝ) * (τInf p).re ≤ 1 := by
      rintro k ⟨v, hsrc, horth⟩
      let e : SInf := 1 - ∑ i : Fin k, v i * star (v i)
      have he_proj : IsStarProjection e := hsum_proj v hsrc horth
      have hτe_nn : 0 ≤ (τInf e).re := by
        have := congrArg (fun x : SInf => (τInf x).re)
          (show e = star e * e by rw [he_proj.isSelfAdjoint.star_eq, he_proj.isIdempotentElem.eq])
        rw [this]
        unfold τInf
        change 0 ≤ (inner ℂ (lp.single 2 1 1)
          ((ContinuousLinearMap.adjoint (e : HInf →L[ℂ] HInf))
            ((e : HInf →L[ℂ] HInf) (lp.single 2 1 1)))).re
        rw [ContinuousLinearMap.adjoint_inner_right, inner_self_re]
        exact sq_nonneg _
      have hsum_τ : (τInf (∑ i : Fin k, v i * star (v i))).re = (k : ℝ) * (τInf p).re := by
        have : τInf (∑ i : Fin k, v i * star (v i)) = ∑ i : Fin k, τInf (v i * star (v i)) := by
          unfold τInf
          have hcoe : ((∑ i : Fin k, v i * star (v i) : SInf) : HInf →L[ℂ] HInf) =
              ∑ i : Fin k, ((v i * star (v i) : SInf) : HInf →L[ℂ] HInf) :=
            map_sum (StarSubalgebra.subtype SInf) _ Finset.univ
          rw [hcoe, show (∑ i : Fin k, ((v i * star (v i) : SInf) : HInf →L[ℂ] HInf))
              (lp.single 2 1 1) =
              ∑ i : Fin k, ((v i * star (v i) : SInf) : HInf →L[ℂ] HInf) (lp.single 2 1 1) from
            map_sum (ContinuousLinearMap.apply ℂ HInf (lp.single 2 1 1)) _ Finset.univ, inner_sum]
        rw [this, Complex.re_sum]
        have hterm : ∀ i : Fin k, (τInf (v i * star (v i))).re = (τInf p).re := fun i => by
          rw [τInf_tracial, hsrc i]
        simp [hterm]
      have hτ1 : (τInf 1).re = 1 := by simp [τInf, lp.inner_single_left, lp.single_apply]
      have hsub : (τInf e).re = (τInf 1).re - (τInf (∑ i : Fin k, v i * star (v i))).re := by
        simp [e, τInf, inner_sub_right]
      linarith
    let Nmax : ℕ := Nat.floor (1 / (τInf p).re) + 1
    have hnot_big : ¬ GoodK Nmax := fun hg => by
      have h1 := hτ_le1 Nmax hg
      have h2 : 1 / (τInf p).re < (Nmax : ℝ) := by
        dsimp only [Nmax]
        push_cast
        exact Nat.lt_floor_add_one _
      have h3 := (div_lt_iff₀ hτp_pos).mp h2
      linarith
    have hex_max : ∃ k : ℕ, GoodK k ∧ ¬ GoodK (k + 1) := by
      by_contra hall
      push Not at hall
      have hind : ∀ n : ℕ, GoodK (n + 1) := fun n => by
        induction n with
        | zero => exact hgood1
        | succ m ih => exact hall (m + 1) ih
      exact hnot_big (hind (Nmax - 1) |> fun h => by
        have hpos : 1 ≤ Nmax := Nat.succ_le_succ (Nat.zero_le _)
        rwa [Nat.sub_add_cancel hpos] at h)
    obtain ⟨k, ⟨v, hsrc, horth⟩, hno_succ⟩ := hex_max
    let e : SInf := 1 - ∑ i : Fin k, v i * star (v i)
    have he_proj : IsStarProjection e := hsum_proj v hsrc horth
    have he0 : e = 0 := by
      by_contra hne
      obtain ⟨x, hx⟩ := SInf_exists_cross p e hp he_proj hp0 hne
      let w : SInf := e * x * p
      have hww_sa : IsSelfAdjoint (star w * w) := by
        change star (star w * w) = star w * w; simp [star_mul]
      obtain ⟨c, hc⟩ := SInf_corner_scalar_of_minimal p hp hmin hp0 (star w * w) hww_sa
        (by simp [w, star_mul, hp.isSelfAdjoint.star_eq, ← mul_assoc, hp.isIdempotentElem.eq])
        (by simp [w, star_mul, mul_assoc, hp.isIdempotentElem.eq])
      have hc_pos : 0 < c := by
        have hre : (τInf (star w * w)).re = c * (τInf p).re := by
          rw [hc]
          unfold τInf
          change (inner ℂ (lp.single 2 1 1)
            ((c : ℂ) • (p : HInf →L[ℂ] HInf) (lp.single 2 1 1))).re = _
          rw [inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero]
        have hpos_w : 0 < (τInf (star w * w)).re := by
          have hw_re : (τInf (star w * w)).re = ‖(w : HInf →L[ℂ] HInf) (lp.single 2 1 1)‖ ^ 2 := by
            unfold τInf
            change (inner ℂ (lp.single 2 1 1)
              ((ContinuousLinearMap.adjoint (w : HInf →L[ℂ] HInf))
                ((w : HInf →L[ℂ] HInf) (lp.single 2 1 1)))).re = _
            rw [ContinuousLinearMap.adjoint_inner_right, inner_self_re]
          by_contra hle
          have h0 : τInf (star w * w) = 0 := by
            apply Complex.ext
            · exact le_antisymm (not_lt.mp hle) (hw_re ▸ sq_nonneg _)
            · unfold τInf
              change (inner ℂ (lp.single 2 1 1)
                ((ContinuousLinearMap.adjoint (w : HInf →L[ℂ] HInf))
                  ((w : HInf →L[ℂ] HInf) (lp.single 2 1 1)))).im = 0
              rw [ContinuousLinearMap.adjoint_inner_right, inner_self_im]
          exact hx (τInf_faithful w h0)
        nlinarith
      let vn : SInf := (((Real.sqrt c)⁻¹ : ℝ) : ℂ) • w
      have hvn_src : star vn * vn = p := by
        simp only [vn, star_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_smul_comm, hc]
        have h1 : (((Real.sqrt c)⁻¹ * (Real.sqrt c)⁻¹ : ℝ) : ℂ) * (c : ℂ) = 1 := by
          norm_cast
          have hsq : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc_pos.le
          field_simp [(Real.sqrt_pos.mpr hc_pos).ne']
          linarith
        rw [smul_smul, ← Complex.ofReal_mul, h1, one_smul]
      have hvn_orth : ∀ i : Fin k, (v i * star (v i)) * (vn * star vn) = 0 := fun i => by
        have hve : (v i * star (v i)) * e = 0 := by
          have hsum : (v i * star (v i)) * ∑ j : Fin k, v j * star (v j) = v i * star (v i) := by
            rw [Finset.mul_sum, Finset.sum_eq_single i]
            · calc v i * star (v i) * (v i * star (v i))
                  = v i * (star (v i) * v i) * star (v i) := by simp only [mul_assoc]
                _ = v i * p * star (v i) := by rw [hsrc i]
                _ = v i * star (v i) := by rw [hvp_of_src (v i) (hsrc i)]
            · intro j _ hji; exact horth i j hji.symm
            · intro hi; exact absurd (Finset.mem_univ i) hi
          simp [e, mul_sub, hsum]
        simp only [vn, w, star_smul, star_mul, smul_mul_smul_comm, mul_smul_comm, smul_mul_assoc]
        rw [show (v i * star (v i)) * ((e * x * p) * (star p * (star x * star e))) =
            ((v i * star (v i)) * e) * (x * p * (star p * (star x * star e))) by simp only [mul_assoc],
          hve, zero_mul, smul_zero, smul_zero]
      apply hno_succ
      refine ⟨Fin.snoc v vn, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa [Fin.snoc_last] using hvn_src
        · simpa [Fin.snoc_castSucc] using hsrc j
      · intro i j
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · refine Fin.lastCases (fun h => absurd rfl h) (fun j' _ => ?_) j
          simp only [Fin.snoc_last, Fin.snoc_castSucc]
          have := congrArg star (hvn_orth j')
          simpa [star_mul] using this
        · refine Fin.lastCases (fun _ => ?_) (fun j' h => ?_) j
          · simpa [Fin.snoc_last, Fin.snoc_castSucc] using hvn_orth i'
          · simpa [Fin.snoc_castSucc] using horth i' j' (fun he => h (congrArg Fin.castSucc he))
    have hsum1 : ∑ i : Fin k, v i * star (v i) = 1 := (sub_eq_zero.mp he0).symm
    let spanVecs : Set HInf :=
      Set.range fun q : Fin k × Fin k => ((v q.1 * star (v q.2) : SInf) : HInf →L[ℂ] HInf) (lp.single 2 1 1)
    let V : Submodule ℂ HInf := Submodule.span ℂ spanVecs
    have hV_fin : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    have hmem_V : ∀ m : ℕ, lp.single 2 (FreeGroup.of m) (1 : ℂ) ∈ V := fun m => by
      have hdecomp : leftOp (FreeGroup.of m) =
          ∑ i : Fin k, ∑ j : Fin k, (v i * (p * (star (v i) * ⟨leftOp (FreeGroup.of m), leftOp_mem _⟩ * v j) * p) * star (v j)).val := by
        have hvp : ∀ i : Fin k, v i * p = v i := fun i => hvp_of_src (v i) (hsrc i)
        have hpvs : ∀ j : Fin k, p * star (v j) = star (v j) := fun j => by
          have := congrArg star (hvp j); simpa [star_mul, hp.isSelfAdjoint.star_eq] using this
        have hmid : (⟨leftOp (FreeGroup.of m), leftOp_mem _⟩ : SInf) =
            ∑ i : Fin k, ∑ j : Fin k,
              v i * (p * (star (v i) * ⟨leftOp (FreeGroup.of m), leftOp_mem _⟩ * v j) * p) * star (v j) := by
          have h1 : (⟨leftOp (FreeGroup.of m), leftOp_mem _⟩ : SInf) =
              (∑ i : Fin k, v i * star (v i)) * ⟨leftOp (FreeGroup.of m), leftOp_mem _⟩ *
              (∑ j : Fin k, v j * star (v j)) := by rw [hsum1, one_mul, mul_one]
          conv_lhs => rw [h1, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          calc v i * star (v i) * ⟨leftOp (FreeGroup.of m), leftOp_mem _⟩ * (v j * star (v j))
              = (v i * p) * star (v i) * ⟨leftOp (FreeGroup.of m), leftOp_mem _⟩ *
                  (v j * (p * star (v j))) := by rw [hvp i, hpvs j]
            _ = v i * (p * (star (v i) * ⟨leftOp (FreeGroup.of m), leftOp_mem _⟩ * v j) * p) *
                  star (v j) := by simp only [mul_assoc]
        have := congrArg (StarSubalgebra.subtype SInf) hmid
        simp only [map_sum] at this
        exact this
      have hsing : lp.single 2 (FreeGroup.of m) (1 : ℂ) =
          leftOp (FreeGroup.of m) (lp.single 2 1 1) := by
        ext h; simp [leftOp, lp.single_apply]
        by_cases hh : h = FreeGroup.of m
        · subst hh; simp
        · have hne : (FreeGroup.of m)⁻¹ * h ≠ 1 := fun heq =>
            hh (inv_mul_eq_one.mp heq).symm
          simp [hh, hne]
      have hsum_app : ∀ (f : Fin k → HInf →L[ℂ] HInf) (u : HInf),
          (∑ i : Fin k, f i) u = ∑ i : Fin k, f i u := fun f u =>
        map_sum (ContinuousLinearMap.apply ℂ HInf u) f Finset.univ
      rw [hsing, hdecomp, hsum_app]
      refine Submodule.sum_mem V fun i _ => ?_
      rw [hsum_app]
      refine Submodule.sum_mem V fun j _ => ?_
      obtain ⟨c, hc⟩ := SInf_corner_scalar_all p hp hmin hp0
        (star (v i) * ⟨leftOp (FreeGroup.of m), leftOp_mem _⟩ * v j)
      rw [hc]
      rw [mul_smul_comm, smul_mul_assoc, hvp_of_src (v i) (hsrc i)]
      exact V.smul_mem c (Submodule.subset_span ⟨(i, j), rfl⟩)
    let N : ℕ := Module.finrank ℂ V + 1
    let fam : Fin N → V := fun i => ⟨lp.single 2 (FreeGroup.of i.1) (1 : ℂ), hmem_V i.1⟩
    have hli : LinearIndependent ℂ fam := by
      rw [linearIndependent_iff']
      intro s g hsum i hi
      have hval := congrArg (fun x : V => (x.1 : HInf) (FreeGroup.of i.1)) hsum
      simp only [Submodule.coe_sum, Submodule.coe_smul, lp.coeFn_sum, lp.coeFn_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, lp.single_apply, fam] at hval
      rw [Finset.sum_eq_single i] at hval
      · simpa using hval
      · intro j _ hji
        have hne : FreeGroup.of i.1 ≠ FreeGroup.of j.1 := fun he =>
          hji (Fin.ext (FreeGroup.of_injective he).symm)
        simp [hne]
      · intro hc; exact absurd hi hc
    have hle := hli.fintype_card_le_finrank
    simp [N] at hle

theorem groupVN_freeInf_nonabelian :
    ∃ a b : SInf, a * b ≠ b * a := by
  let a : SInf := ⟨leftOp (FreeGroup.of 0), leftOp_mem _⟩
  let b : SInf := ⟨leftOp (FreeGroup.of 1), leftOp_mem _⟩
  refine ⟨a, b, fun h => ?_⟩
  have h1 := congrArg (fun T : SInf => (T.val (lp.single 2 1 1)) (FreeGroup.of 0 * FreeGroup.of 1)) h
  have hl : (a.val * b.val) (lp.single 2 1 1) (FreeGroup.of 0 * FreeGroup.of 1) = 1 := by
    simp [a, b, leftOp, lp.single_apply]
  have hr : (b.val * a.val) (lp.single 2 1 1) (FreeGroup.of 0 * FreeGroup.of 1) = 0 := by
    simp [a, b, leftOp, lp.single_apply]
    intro heq
    have hw := congrArg FreeGroup.toWord heq
    have h1 : ((FreeGroup.of (0 : ℕ))⁻¹ * ((FreeGroup.of (1 : ℕ))⁻¹ *
        (FreeGroup.of (0 : ℕ) * FreeGroup.of (1 : ℕ)))).toWord =
        [(0, false), (1, false), (0, true), (1, true)] := by
      have hmk : (FreeGroup.of (0 : ℕ))⁻¹ * ((FreeGroup.of (1 : ℕ))⁻¹ *
          (FreeGroup.of (0 : ℕ) * FreeGroup.of (1 : ℕ))) =
          FreeGroup.mk [(0, false), (1, false), (0, true), (1, true)] := by
        change FreeGroup.mk [(0, false)] * (FreeGroup.mk [(1, false)] *
          (FreeGroup.mk [(0, true)] * FreeGroup.mk [(1, true)])) = _
        rw [FreeGroup.mul_mk, FreeGroup.mul_mk, FreeGroup.mul_mk]
        rfl
      rw [hmk, FreeGroup.toWord_mk]
      rfl
    rw [h1] at hw
    cases hw
  change (a.val * b.val) (lp.single 2 1 1) (FreeGroup.of 0 * FreeGroup.of 1) =
    (b.val * a.val) (lp.single 2 1 1) (FreeGroup.of 0 * FreeGroup.of 1) at h1
  rw [hl, hr] at h1
  exact one_ne_zero h1

register_nontrivial_witness
  OAI.Rokhlin.IsMixing
  PhysProof.Validation.Shards.Wave1.bernoulliShift_isMixing
  PhysProof.Validation.Shards.Wave1.bernoulliShift_nontrivial
  "two-sided uniform Bernoulli shift on Z -> Bool"

register_nontrivial_witness
  OAI.EntropyRateDimension.System
  PhysProof.Validation.Shards.Wave1.cantorSystem
  PhysProof.Validation.Shards.Wave1.cantorSystem_offsets_distinct
  "middle-thirds Cantor IFS with distinct affine offsets 0 and 2/3"

register_nontrivial_witness
  OAI.EntropyRateDimension.System.SelfSimilar
  PhysProof.Validation.Shards.Wave1.cantorSystem_law_selfSimilar
  PhysProof.Validation.Shards.Wave1.cantorSystem_offsets_distinct
  "self-similar Cantor probability law over Cantor IFS"

register_nontrivial_witness
  OAI.Problem336AdditiveD139.PositiveContractionKernel
  PhysProof.Validation.Shards.Wave1.bernoulliHalfKernel_posContraction
  PhysProof.Validation.Shards.Wave1.bernoulliHalfKernel_nontrivial
  "Bernoulli(1/2) diagonal positive-contraction kernel on Nat"

register_nontrivial_witness
  OAI.CrouzeixHilbert.Operator
  PhysProof.Validation.Shards.Wave1.nilpotentShift2
  PhysProof.Validation.Shards.Wave1.nilpotentShift2_nonscalar
  "nonzero nilpotent 2x2 shift operator on C^2"

register_nontrivial_witness
  OAI.Generator.IsII1Factor
  PhysProof.Validation.Shards.Wave1.SInf_isII1Factor
  PhysProof.Validation.Shards.Wave1.groupVN_freeInf_nonabelian
  "group von Neumann algebra L(F_inf) type II1 factor"

register_nontrivial_witness
  OAI.Generator.HasSeparablePredual
  PhysProof.Validation.Shards.Wave1.matTwo_hasSeparablePredual
  PhysProof.Validation.Shards.Wave1.matTwo_nonabelian
  "non-abelian 4D matrix algebra M_2(C) with separable Banach predual"

register_nontrivial_witness
  OAI.FreeGroupFactorMain.Interpolation.Model
  PhysProof.Validation.Shards.Wave1.fgfModelTwo
  PhysProof.Validation.Shards.Wave1.fgfModelTwo_not_infinity
  "interpolated free group factor model L(F_2)"

register_nontrivial_witness
  OAI.FreeGroupFactorMain.Interpolation.Model.Valid
  PhysProof.Validation.Shards.Wave1.fgfModelTwo_valid
  PhysProof.Validation.Shards.Wave1.fgfModelTwo_not_infinity
  "validity proof 2 <= 2 for free group factor model L(F_2)"

register_nontrivial_witness
  OAI.SymmetricPolar.IsSymmetricConvexBody
  PhysProof.Validation.Shards.Wave1.unitDisk2_isSymmetricConvexBody
  PhysProof.Validation.Shards.Wave1.unitDisk2_nontrivial
  "closed Euclidean unit disk in R^2"

register_nontrivial_witness
  OAI.StronglyRationalVOA.CFTTypeVOA
  PhysProof.Validation.Shards.Wave1.trivialCFTTypeVOA
  PhysProof.Validation.Shards.Wave1.trivialCFTTypeVOA_vacuum_one
  "one-dimensional CFT-type vertex operator algebra over C"

register_nontrivial_witness
  OAI.StronglyRationalVOA.CFTTypeVOA.UnitaryStructure
  PhysProof.Validation.Shards.Wave1.trivialVOAUnitary
  PhysProof.Validation.Shards.Wave1.trivialVOAUnitary_pct_I
  "conjugation unitary structure on 1D CFT-type VOA"

register_nontrivial_witness
  OAI.StronglyRationalVOA.VertexAlgebra.IsSimple
  PhysProof.Validation.Shards.Wave1.trivialVOA_isSimple
  PhysProof.Validation.Shards.Wave1.trivialCFTTypeVOA_vacuum_one
  "simplicity of 1D vertex algebra over C"

register_nontrivial_witness
  OAI.StronglyRationalVOA.CFTTypeVOA.IsStronglyRational
  PhysProof.Validation.Shards.Wave1.trivialVOA_isStronglyRational
  PhysProof.Validation.Shards.Wave1.trivialCFTTypeVOA_vacuum_one
  "strong rationality of 1D CFT-type VOA (self-contragredient, rational, C2-cofinite)"

end PremiseWitnesses

assert_sorry_thm_carriers_confined to
assert_headline_premises_witnessed

#lint only vacuousDecl sorryInDef barePropField impossibleInstance synTaut checkUnivs universeBumpWitness tierZeroHygiene in PhysProof
#lint only unusedPhysicsHyp in PhysProof

/--
info: 23 headlines probed: 0 refutable, 0 bumped-universe, 14/14 project premise heads witnessed
-/
#guard_msgs (whitespace := lax) in
#probe_headline_premises

end PhysProof.Validation.Shards.Wave1
