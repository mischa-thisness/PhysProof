module

public meta import PhysProof.Linter
public meta import PhysProof.Axioms.LiveAxiomInventory
public meta import PhysProof.Util.AssertPureKernel
public meta import PhysProof.Util.HeadlineScope
public meta import PhysProof.Util.PhysTagAttribute
public meta import PhysProof.Util.ProbePremises
public meta import PhysProof.Util.SorryCarriers
import all PhysProof.Physics.Classical.VlasovMaxwellBridge
import all PhysProof.Physics.CondensedMatter.TriangularLatticeBridge
import all PhysProof.Physics.CondensedMatter.LaughlinFockBridge

/-! Sharded Wave 2A2 Verification Root — Module-sealed gates for 3 Wave 2A OAIMath cones. -/

set_option linter.style.longLine false

namespace PhysProof.Validation.Shards.Wave2A2

headline_scope PhysProof.Physics.Classical.VlasovMaxwell.global_classical_relativistic_vlasov_maxwell
  (pillar := "classical-pde")
  (source := "OpenAI Math (2026): global (t>=0) existence, smoothness, and uniqueness for one-species 3D relativistic Vlasov-Maxwell with C^inf_c f_0 >= 0 and compatible bounded-smooth L^2 fields.")
  (grade := clauses "one-species 3D RVM t>=0; C^inf_c f0>=0 & C^inf_b L^2 E0,B0")
  (axioms := [])

headline_scope PhysProof.Physics.CondensedMatter.TriangularLattice.triangular_lattice_universal_energy_minimum
  (pillar := "many-body-condensed")
  (source := "OpenAI Math (2026): universal optimality of the 2D triangular lattice among all locally finite density-one configurations for every nonnegative completely monotone potential of squared distance.")
  (grade := whole)
  (axioms := [])

headline_scope PhysProof.Physics.CondensedMatter.LaughlinFock.laughlin_fock_spectral_gap_inequality
  (pillar := "many-body-condensed")
  (source := "OpenAI Math (2026): spherical V_1 Haldane-pseudopotential Fock-space gap inequality H_Q^2 >= gamma H_Q for 0 < gamma < gammaStar (~0.04617) and all sufficiently large flux Q.")
  (grade := clauses "spherical V1 Fock gap H_Q^2>=gamma H_Q (gamma<gamma*, Q>>1)")
  (axioms := [])

assert_headline_scope_count 3

/--
info:
-/
#guard_msgs (whitespace := lax) in
#headline_scope_flags

add_to_phys_tag "PP-0216" "3D Vlasov-Maxwell global" PhysProof.Physics.Classical.VlasovMaxwell.global_classical_relativistic_vlasov_maxwell
add_to_phys_tier kernel_pure "classical-pde" PhysProof.Physics.Classical.VlasovMaxwell.global_classical_relativistic_vlasov_maxwell
add_to_lit_ref BIB "OpenAIMath2026" "Global classical 3D RVM" PhysProof.Physics.Classical.VlasovMaxwell.global_classical_relativistic_vlasov_maxwell

add_to_phys_tag "PP-0217" "Triangular lattice opt" PhysProof.Physics.CondensedMatter.TriangularLattice.triangular_lattice_universal_energy_minimum
add_to_phys_tier kernel_pure "many-body-condensed" PhysProof.Physics.CondensedMatter.TriangularLattice.triangular_lattice_universal_energy_minimum
add_to_lit_ref BIB "OpenAIMath2026" "2D universal optimality" PhysProof.Physics.CondensedMatter.TriangularLattice.triangular_lattice_universal_energy_minimum

add_to_phys_tag "PP-0218" "Laughlin Fock gap" PhysProof.Physics.CondensedMatter.LaughlinFock.laughlin_fock_spectral_gap_inequality
add_to_phys_tier kernel_pure "many-body-condensed" PhysProof.Physics.CondensedMatter.LaughlinFock.laughlin_fock_spectral_gap_inequality
add_to_lit_ref BIB "OpenAIMath2026" "FQHE Fock inequality" PhysProof.Physics.CondensedMatter.LaughlinFock.laughlin_fock_spectral_gap_inequality

assert_phys_tags_unique
verify_all_phys_tier_kernel_pure

assert_pure_kernel PhysProof.Physics.Classical.VlasovMaxwell.global_classical_relativistic_vlasov_maxwell
assert_pure_kernel PhysProof.Physics.CondensedMatter.TriangularLattice.triangular_lattice_universal_energy_minimum
assert_pure_kernel PhysProof.Physics.CondensedMatter.LaughlinFock.laughlin_fock_spectral_gap_inequality

assert_premises_not_refutable PhysProof.Physics.Classical.VlasovMaxwell.global_classical_relativistic_vlasov_maxwell
assert_premises_not_refutable PhysProof.Physics.CondensedMatter.TriangularLattice.triangular_lattice_universal_energy_minimum
assert_premises_not_refutable PhysProof.Physics.CondensedMatter.LaughlinFock.laughlin_fock_spectral_gap_inequality

assert_imported_axioms_in_live_inventory
assert_vendored_axiom_inventory_matches_env
assert_vendored_openai_pi_exponent_zero_sorry
assert_shard_zero_native_axioms
assert_shard_nolint_and_underscore_hyps_confined

section PremiseWitnesses

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators

def triExpPotential (t : ℝ) : ℝ := Real.exp (-t)

theorem triExpPotential_admissible :
    OAI.AtomicTriangular.AdmissiblePotential triExpPotential := by
  refine ⟨(Real.contDiff_exp.comp contDiff_neg).contDiffOn,
    fun t _ => (Real.exp_pos (-t)).le, ?_⟩
  intro r t _
  have hderiv : ∀ k : ℕ, iteratedDeriv k (fun s : ℝ => Real.exp (-s)) =
      fun s => (-1 : ℝ) ^ k * Real.exp (-s) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      ext s
      rw [iteratedDeriv_succ, ih]
      have hd : HasDerivAt (fun x : ℝ => (-1 : ℝ) ^ k * Real.exp (-x))
          ((-1 : ℝ) ^ k * (Real.exp (-s) * -1)) s :=
        ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)).const_mul _
      rw [hd.deriv, pow_succ]
      ring
  change 0 ≤ (-1 : ℝ) ^ r * iteratedDeriv r (fun s : ℝ => Real.exp (-s)) t
  rw [hderiv r]
  have hsq : (-1 : ℝ) ^ r * ((-1 : ℝ) ^ r * Real.exp (-t)) = Real.exp (-t) := by
    rw [← mul_assoc, ← mul_pow]
    norm_num
  rw [hsq]
  exact (Real.exp_pos (-t)).le

theorem triExpPotential_strictly_positive :
    0 < triExpPotential 1 := Real.exp_pos _

theorem triangularLattice_locallyFinite :
    OAI.AtomicTriangular.LocallyFinite OAI.TriangularUniversal.triangularLattice :=
  OAI.TriangularUniversal.triangular_locallyFinite

theorem triangularLattice_nonempty_nonzero :
    ∃ x ∈ OAI.TriangularUniversal.triangularLattice, x ≠ 0 := by
  refine ⟨OAI.TriangularUniversal.triangularPoint (1, 0), ⟨(1, 0), rfl⟩, ?_⟩
  intro h
  have h0 := congrArg (fun p : OAI.AtomicTriangular.Plane => p 0) h
  simp [OAI.TriangularUniversal.triangularPoint] at h0

theorem triangularLattice_densityOne :
    OAI.AtomicTriangular.DensityOne OAI.TriangularUniversal.triangularLattice :=
  OAI.TriangularUniversal.triangular_densityOne

def rvmBumpV : ContDiffBump (0 : OAI.RVM.Vec) :=
  ⟨1, 2, by norm_num, by norm_num⟩

def rvmInvCube (x : OAI.RVM.Vec) : OAI.RVM.Vec :=
  (‖x‖ ^ 3)⁻¹ • x

def rvmShellE0 (x : OAI.RVM.Vec) : OAI.RVM.Vec :=
  (Real.smoothTransition (‖x‖ ^ 2 - 1) * (‖x‖ ^ 3)⁻¹) • x

def rvmRho0 (x : OAI.RVM.Vec) : ℝ :=
  OAI.RVM.divergence rvmShellE0 x

def rvmF0 (z : OAI.RVM.Phase) : ℝ :=
  rvmRho0 z.1 * rvmBumpV.normed volume z.2

def rvmShellDatum : OAI.RVM.Datum where
  f₀ := rvmF0
  E₀ := rvmShellE0
  B₀ := fun _ => 0

private lemma rvm_norm_sq_eq_sum (x : OAI.RVM.Vec) :
    ‖x‖ ^ 2 = ∑ i : Fin 3, (x i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs]

private lemma rvm_contDiff_norm_of_ne_zero {x : OAI.RVM.Vec} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y : OAI.RVM.Vec => ‖y‖) x := by
  have hsq : ContDiffAt ℝ ∞ (fun y : OAI.RVM.Vec => ‖y‖ ^ 2) x := by
    have heq : (fun y : OAI.RVM.Vec => ‖y‖ ^ 2) = fun y => ∑ i : Fin 3, (y i) ^ 2 :=
      funext rvm_norm_sq_eq_sum
    rw [heq]
    exact ContDiffAt.sum fun i _ =>
      ((EuclideanSpace.proj i : OAI.RVM.Vec →L[ℝ] ℝ).contDiff.contDiffAt).pow 2
  have hpos : ‖x‖ ^ 2 ≠ 0 := by positivity
  have hsqrt := (Real.contDiffAt_sqrt hpos).comp x hsq
  have heq : (Real.sqrt ∘ fun y : OAI.RVM.Vec => ‖y‖ ^ 2) = fun y => ‖y‖ :=
    funext fun y => Real.sqrt_sq (norm_nonneg y)
  rwa [heq] at hsqrt

private lemma rvm_contDiff_invCube_of_ne_zero {x : OAI.RVM.Vec} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ rvmInvCube x := by
  unfold rvmInvCube
  have hn := rvm_contDiff_norm_of_ne_zero hx
  have hinv : ContDiffAt ℝ ∞ (fun y : OAI.RVM.Vec => (‖y‖ ^ 3)⁻¹) x :=
    (hn.pow 3).inv (by positivity)
  exact hinv.smul contDiffAt_id

private lemma rvm_shellE0_eq_zero_of_norm_le_one {x : OAI.RVM.Vec} (hx : ‖x‖ ≤ 1) :
    rvmShellE0 x = 0 := by
  unfold rvmShellE0
  have hle : ‖x‖ ^ 2 - 1 ≤ 0 := by nlinarith [norm_nonneg x]
  rw [Real.smoothTransition.zero_of_nonpos hle, zero_mul, zero_smul]

private lemma rvm_shellE0_eq_invCube_of_norm_ge_sqrt2 {x : OAI.RVM.Vec} (hx : 2 ≤ ‖x‖ ^ 2) :
    rvmShellE0 x = rvmInvCube x := by
  unfold rvmShellE0 rvmInvCube
  have hge : 1 ≤ ‖x‖ ^ 2 - 1 := by linarith
  rw [Real.smoothTransition.one_of_one_le hge, one_mul]

private lemma rvm_contDiff_shellE0 : ContDiff ℝ ∞ rvmShellE0 := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h : ‖x‖ < 1
  · have heq : rvmShellE0 =ᶠ[𝓝 x] (fun _ => (0 : OAI.RVM.Vec)) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with y hy
      exact rvm_shellE0_eq_zero_of_norm_le_one (le_of_lt hy)
    exact contDiffAt_const.congr_of_eventuallyEq heq
  · have hx : x ≠ 0 := fun h0 => h (by simp [h0])
    have hsq : ContDiffAt ℝ ∞ (fun y : OAI.RVM.Vec => ‖y‖ ^ 2 - 1) x := by
      have heq : (fun y : OAI.RVM.Vec => ‖y‖ ^ 2 - 1) =
          fun y => (∑ i : Fin 3, (y i) ^ 2) - 1 := funext fun y => by rw [rvm_norm_sq_eq_sum]
      rw [heq]
      exact (ContDiffAt.sum fun i _ =>
        ((EuclideanSpace.proj i : OAI.RVM.Vec →L[ℝ] ℝ).contDiff.contDiffAt).pow 2).sub
        contDiffAt_const
    have htrans := Real.smoothTransition.contDiff.contDiffAt.comp x hsq
    have hinv := ((rvm_contDiff_norm_of_ne_zero hx).pow 3).inv (by positivity)
    exact (htrans.mul hinv).smul contDiffAt_id

private lemma rvm_hasFDerivAt_norm_sq (x : OAI.RVM.Vec) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => ‖x + t • OAI.RVM.basis i‖ ^ 2) (2 * x i) 0 := by
  have heq : (fun t : ℝ => ‖x + t • OAI.RVM.basis i‖ ^ 2) =
      fun t => ∑ j : Fin 3, (x j + t * (OAI.RVM.basis i j)) ^ 2 := by
    ext t
    rw [rvm_norm_sq_eq_sum]
    refine Finset.sum_congr rfl fun j _ => by simp
  rw [heq]
  have hd : HasDerivAt (fun t : ℝ => ∑ j : Fin 3, (x j + t * OAI.RVM.basis i j) ^ 2)
      (∑ j : Fin 3, 2 * (x j + 0 * OAI.RVM.basis i j) * OAI.RVM.basis i j) 0 := by
    refine HasDerivAt.fun_sum (u := Finset.univ) fun j _ => ?_
    have hlin : HasDerivAt (fun t : ℝ => x j + t * OAI.RVM.basis i j) (OAI.RVM.basis i j) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (OAI.RVM.basis i j)).const_add (x j)
    simpa [mul_comm, mul_left_comm, mul_assoc] using (show HasDerivAt (fun t : ℝ => (x j + t * OAI.RVM.basis i j) ^ 2) _ 0 from hlin.pow 2)
  have hsum : (∑ j : Fin 3, 2 * (x j + 0 * OAI.RVM.basis i j) * OAI.RVM.basis i j) = 2 * x i := by
    rw [Finset.sum_eq_single i]
    · simp [OAI.RVM.basis]
    · intro j _ hji
      simp [OAI.RVM.basis, hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rwa [hsum] at hd

private lemma rvm_spatialPartial_eq_deriv {g : OAI.RVM.Vec → ℝ} {x : OAI.RVM.Vec} (i : Fin 3)
    (hg : DifferentiableAt ℝ g x) :
    OAI.RVM.spatialPartial g x i = deriv (fun t : ℝ => g (x + t • OAI.RVM.basis i)) 0 := by
  unfold OAI.RVM.spatialPartial
  have hcurve : HasDerivAt (fun t : ℝ => x + t • OAI.RVM.basis i) (OAI.RVM.basis i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (OAI.RVM.basis i)).const_add x
  have hg' : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • OAI.RVM.basis i) := by
    simpa using hg.hasFDerivAt
  exact (hg'.comp_hasDerivAt 0 hcurve).deriv.symm

private lemma rvm_rho0_eq (x : OAI.RVM.Vec) :
    rvmRho0 x = 2 * deriv Real.smoothTransition (‖x‖ ^ 2 - 1) / ‖x‖ := by
  unfold rvmRho0 OAI.RVM.divergence
  by_cases h : ‖x‖ < 1
  · have hle : ‖x‖ ^ 2 - 1 < 0 := by nlinarith [norm_nonneg x]
    have hderiv0 : deriv Real.smoothTransition (‖x‖ ^ 2 - 1) = 0 := by
      have heq : Real.smoothTransition =ᶠ[𝓝 (‖x‖ ^ 2 - 1)] (fun _ => (0 : ℝ)) := by
        filter_upwards [Iio_mem_nhds hle] with t ht
        exact Real.smoothTransition.zero_of_nonpos ht.le
      rw [heq.deriv_eq, deriv_const]
    rw [hderiv0, mul_zero, zero_div]
    refine Finset.sum_eq_zero fun i _ => ?_
    unfold OAI.RVM.spatialPartial
    have heq : (fun y : OAI.RVM.Vec => rvmShellE0 y i) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with y hy
      rw [rvm_shellE0_eq_zero_of_norm_le_one (le_of_lt hy)]
      rfl
    rw [heq.fderiv_eq, fderiv_const_apply]
    rfl
  · have hx : x ≠ 0 := fun h0 => h (by simp [h0])
    have hrpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hpart : ∀ i : Fin 3, OAI.RVM.spatialPartial (fun y => rvmShellE0 y i) x i =
        (2 * deriv Real.smoothTransition (‖x‖ ^ 2 - 1) * (x i) ^ 2) * (‖x‖ ^ 3)⁻¹ +
        Real.smoothTransition (‖x‖ ^ 2 - 1) *
          ((‖x‖ ^ 3)⁻¹ - 3 * (x i) ^ 2 * (‖x‖ ^ 5)⁻¹) := by
      intro i
      have hdiff : DifferentiableAt ℝ (fun y : OAI.RVM.Vec => rvmShellE0 y i) x :=
        ((EuclideanSpace.proj i : OAI.RVM.Vec →L[ℝ] ℝ).differentiableAt).comp x
          (rvm_contDiff_shellE0.contDiffAt.differentiableAt (by simp))
      rw [rvm_spatialPartial_eq_deriv i hdiff]
      have hnsq := rvm_hasFDerivAt_norm_sq x i
      have hnorm : HasDerivAt (fun t : ℝ => ‖x + t • OAI.RVM.basis i‖) (x i / ‖x‖) 0 := by
        have hsqrt := (show HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (‖x‖ ^ 2)))
            (‖x + (0 : ℝ) • OAI.RVM.basis i‖ ^ 2) by
              simpa using Real.hasDerivAt_sqrt (by positivity : ‖x‖ ^ 2 ≠ 0)).comp (0 : ℝ) hnsq
        have heq : (Real.sqrt ∘ fun t : ℝ => ‖x + t • OAI.RVM.basis i‖ ^ 2) =
            fun t => ‖x + t • OAI.RVM.basis i‖ := funext fun t => Real.sqrt_sq (norm_nonneg _)
        rw [heq, Real.sqrt_sq hrpos.le] at hsqrt
        convert hsqrt using 1
        field_simp [hrpos.ne']
      have hst : HasDerivAt (fun t : ℝ => Real.smoothTransition (‖x + t • OAI.RVM.basis i‖ ^ 2 - 1))
          (deriv Real.smoothTransition (‖x‖ ^ 2 - 1) * (2 * x i)) 0 := by
        have h1 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (‖x‖ ^ 2 - 1))
            (‖x + (0 : ℝ) • OAI.RVM.basis i‖ ^ 2 - 1) := by
          simpa using ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero).differentiableAt.hasDerivAt
        exact h1.comp 0 (hnsq.sub_const 1)
      have hinv3 : HasDerivAt (fun t : ℝ => (‖x + t • OAI.RVM.basis i‖ ^ 3)⁻¹)
          (-3 * x i * (‖x‖ ^ 5)⁻¹) 0 := by
        have hp3 := hnorm.pow 3
        have hne : (‖x + (0 : ℝ) • OAI.RVM.basis i‖ ^ 3) ≠ 0 := by simp [hrpos.ne']
        have hi := hp3.inv hne
        convert hi using 1
        simp only [Pi.pow_apply, zero_smul, add_zero]
        field_simp [hrpos.ne']
        ring
      have hcoord : HasDerivAt (fun t : ℝ => (x + t • OAI.RVM.basis i) i) 1 0 := by
        have heq : (fun t : ℝ => (x + t • OAI.RVM.basis i) i) = fun t => x i + t := by
          ext t; simp [OAI.RVM.basis]
        rw [heq]
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (x i)
      have hprod := (hst.mul hinv3).mul hcoord
      have hfun_eq : (fun t : ℝ => rvmShellE0 (x + t • OAI.RVM.basis i) i) =
          (((fun t => Real.smoothTransition (‖x + t • OAI.RVM.basis i‖ ^ 2 - 1)) *
            (fun t => (‖x + t • OAI.RVM.basis i‖ ^ 3)⁻¹)) *
            (fun t => (x + t • OAI.RVM.basis i) i)) := by
        ext t; simp [rvmShellE0]; ring
      rw [hfun_eq, hprod.deriv]
      simp only [Pi.mul_apply, zero_smul, add_zero]
      ring
    rw [Finset.sum_congr rfl fun i _ => hpart i, Finset.sum_add_distrib]
    have hsum_sq : (∑ i : Fin 3, (x i) ^ 2) = ‖x‖ ^ 2 := (rvm_norm_sq_eq_sum x).symm
    have h1 : (∑ i : Fin 3, (2 * deriv Real.smoothTransition (‖x‖ ^ 2 - 1) * (x i) ^ 2) *
        (‖x‖ ^ 3)⁻¹) = 2 * deriv Real.smoothTransition (‖x‖ ^ 2 - 1) / ‖x‖ := by
      have : ∀ i : Fin 3, (2 * deriv Real.smoothTransition (‖x‖ ^ 2 - 1) * (x i) ^ 2) *
          (‖x‖ ^ 3)⁻¹ = (2 * deriv Real.smoothTransition (‖x‖ ^ 2 - 1) * (‖x‖ ^ 3)⁻¹) * (x i) ^ 2 :=
        fun _ => by ring
      simp_rw [this, ← Finset.mul_sum, hsum_sq]
      field_simp [hrpos.ne']
    have h2 : (∑ i : Fin 3, Real.smoothTransition (‖x‖ ^ 2 - 1) *
        ((‖x‖ ^ 3)⁻¹ - 3 * (x i) ^ 2 * (‖x‖ ^ 5)⁻¹)) = 0 := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have : (∑ i : Fin 3, 3 * (x i) ^ 2 * (‖x‖ ^ 5)⁻¹) = 3 * (‖x‖ ^ 5)⁻¹ * ∑ i : Fin 3, (x i) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [this, hsum_sq]
      have hz : ((3 : ℕ) : ℝ) * (‖x‖ ^ 3)⁻¹ - 3 * (‖x‖ ^ 5)⁻¹ * ‖x‖ ^ 2 = 0 := by
        push_cast
        field_simp [hrpos.ne']
        ring
      rw [hz, mul_zero]
    rw [h1, h2, add_zero]

private lemma rvm_contDiff_rho0 : ContDiff ℝ ∞ rvmRho0 := by
  unfold rvmRho0 OAI.RVM.divergence OAI.RVM.spatialPartial
  refine ContDiff.sum fun i _ => ?_
  have hc : ContDiff ℝ ∞ (fun y : OAI.RVM.Vec => rvmShellE0 y i) :=
    (EuclideanSpace.proj i : OAI.RVM.Vec →L[ℝ] ℝ).contDiff.comp rvm_contDiff_shellE0
  exact (hc.fderiv_right (by simp)).clm_apply contDiff_const

private lemma rvm_rho0_nonneg (x : OAI.RVM.Vec) : 0 ≤ rvmRho0 x := by
  rw [rvm_rho0_eq]
  exact div_nonneg (mul_nonneg (by norm_num) Real.smoothTransition.monotone.deriv_nonneg)
    (norm_nonneg x)

private lemma rvm_rho0_support_sub : Function.support rvmRho0 ⊆ Metric.closedBall 0 2 := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt
  push Not at hgt
  apply hx
  rw [rvm_rho0_eq]
  have h1 : 1 < ‖x‖ ^ 2 - 1 := by nlinarith
  have hd0 : deriv Real.smoothTransition (‖x‖ ^ 2 - 1) = 0 := by
    have heq : Real.smoothTransition =ᶠ[𝓝 (‖x‖ ^ 2 - 1)] (fun _ => (1 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds h1] with t ht
      exact Real.smoothTransition.one_of_one_le ht.le
    rw [heq.deriv_eq, deriv_const]
  rw [hd0, mul_zero, zero_div]

private lemma rvm_hasCompactSupport_rho0 : HasCompactSupport rvmRho0 :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : OAI.RVM.Vec) 2)
    rvm_rho0_support_sub

private lemma rvm_invCube_scale {t : ℝ} (ht : 0 < t) (x : OAI.RVM.Vec) :
    rvmInvCube (t • x) = (t ^ (-2 : ℤ)) • rvmInvCube x := by
  unfold rvmInvCube
  rw [norm_smul, Real.norm_of_nonneg ht.le, mul_pow, mul_inv, smul_smul, smul_smul]
  congr 1
  rw [zpow_neg, zpow_ofNat]
  field_simp [ht.ne']

private lemma rvm_iteratedFDeriv_congr {f g : OAI.RVM.Vec → OAI.RVM.Vec} (n : ℕ) :
    ∀ {x : OAI.RVM.Vec}, f =ᶠ[𝓝 x] g →
      iteratedFDeriv ℝ n f x = iteratedFDeriv ℝ n g x := by
  induction n with
  | zero =>
    intro x h
    ext m
    simp [iteratedFDeriv_zero_apply, h.eq_of_nhds]
  | succ n ih =>
    intro x h
    have h_ev : iteratedFDeriv ℝ n f =ᶠ[𝓝 x] iteratedFDeriv ℝ n g := by
      filter_upwards [h.eventually_nhds] with y hy
      exact ih hy
    rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left]
    simp only [Function.comp_apply, h_ev.fderiv_eq]

private lemma rvm_iteratedFDeriv_invCube_eq (n : ℕ) {t : ℝ} (ht : 0 < t) :
    ∀ {x : OAI.RVM.Vec}, x ≠ 0 →
      iteratedFDeriv ℝ n rvmInvCube (t • x) =
        (t ^ (-(2 + n : ℤ))) • iteratedFDeriv ℝ n rvmInvCube x := by
  induction n with
  | zero =>
    intro x _
    ext m
    rw [smul_apply, iteratedFDeriv_zero_apply, iteratedFDeriv_zero_apply]
    simp only [Nat.cast_zero, add_zero, zpow_neg, zpow_ofNat]
    exact congrArg (fun v : OAI.RVM.Vec => v _) (rvm_invCube_scale ht x)
  | succ n ih =>
    intro x hx
    have htx : t • x ≠ 0 := smul_ne_zero ht.ne' hx
    have hcomp_eq : (fun y : OAI.RVM.Vec => iteratedFDeriv ℝ n rvmInvCube (t • y)) =ᶠ[𝓝 x]
        fun y => (t ^ (-(2 + n : ℤ))) • iteratedFDeriv ℝ n rvmInvCube y := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      exact ih hy
    have hd_tx : DifferentiableAt ℝ (iteratedFDeriv ℝ n rvmInvCube) (t • x) :=
      (rvm_contDiff_invCube_of_ne_zero htx).differentiableAt_iteratedFDeriv (by simp)
    have hd_x : DifferentiableAt ℝ (iteratedFDeriv ℝ n rvmInvCube) x :=
      (rvm_contDiff_invCube_of_ne_zero hx).differentiableAt_iteratedFDeriv (by simp)
    have hlin : HasFDerivAt (fun y : OAI.RVM.Vec => t • y)
        (t • ContinuousLinearMap.id ℝ OAI.RVM.Vec) x :=
      (hasFDerivAt_id x).const_smul t
    have h1 : HasFDerivAt (fun y : OAI.RVM.Vec => iteratedFDeriv ℝ n rvmInvCube (t • y))
        (t • fderiv ℝ (iteratedFDeriv ℝ n rvmInvCube) (t • x)) x := by
      have hc := hd_tx.hasFDerivAt.comp x hlin
      convert hc using 1
      · rfl
      · exact ContinuousLinearMap.ext fun v =>
          ((fderiv ℝ (iteratedFDeriv ℝ n rvmInvCube) (t • x)).map_smul t v).symm
    have h2 : HasFDerivAt (fun y : OAI.RVM.Vec =>
          (t ^ (-(2 + n : ℤ))) • iteratedFDeriv ℝ n rvmInvCube y)
        ((t ^ (-(2 + n : ℤ))) • fderiv ℝ (iteratedFDeriv ℝ n rvmInvCube) x) x :=
      hd_x.hasFDerivAt.const_smul (t ^ (-(2 + n : ℤ)))
    have hfd_eq : t • fderiv ℝ (iteratedFDeriv ℝ n rvmInvCube) (t • x) =
        (t ^ (-(2 + n : ℤ))) • fderiv ℝ (iteratedFDeriv ℝ n rvmInvCube) x :=
      (h1.congr_of_eventuallyEq hcomp_eq.symm).unique h2
    have hfd_sol : fderiv ℝ (iteratedFDeriv ℝ n rvmInvCube) (t • x) =
        (t ^ (-(2 + (n + 1 : ℕ) : ℤ))) • fderiv ℝ (iteratedFDeriv ℝ n rvmInvCube) x := by
      have hmul := congrArg (fun L => t⁻¹ • L) hfd_eq
      simp only [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at hmul
      rw [hmul]
      congr 1
      rw [show -(2 + (n + 1 : ℕ) : ℤ) = (-1 : ℤ) + -(2 + n : ℤ) by push_cast; ring,
        zpow_add₀ ht.ne', zpow_neg_one]
    rw [iteratedFDeriv_succ_eq_comp_left]
    simp only [Function.comp_apply, hfd_sol, map_smul]

private lemma rvm_iteratedFDeriv_invCube_scale (n : ℕ) {t : ℝ} (ht : 0 < t) {x : OAI.RVM.Vec}
    (hx : x ≠ 0) :
    ‖iteratedFDeriv ℝ n rvmInvCube (t • x)‖ =
      t ^ (-(2 + n : ℤ)) * ‖iteratedFDeriv ℝ n rvmInvCube x‖ := by
  rw [rvm_iteratedFDeriv_invCube_eq n ht hx, norm_smul,
    Real.norm_of_nonneg (zpow_nonneg ht.le _)]

private lemma rvm_shellE0_boundedSmooth : OAI.RVM.BoundedSmooth rvmShellE0 := by
  refine ⟨rvm_contDiff_shellE0, fun n => ?_⟩
  have hcont_ball : ContinuousOn (fun x => ‖iteratedFDeriv ℝ n rvmShellE0 x‖)
      (Metric.closedBall 0 2) :=
    (rvm_contDiff_shellE0.continuous_iteratedFDeriv (by simp)).norm.continuousOn
  obtain ⟨Cb, hCb⟩ := (isCompact_closedBall (0 : OAI.RVM.Vec) 2).exists_bound_of_continuousOn hcont_ball
  have hcont_sph : ContinuousOn (fun x => ‖iteratedFDeriv ℝ n rvmInvCube x‖)
      (Metric.sphere 0 1) := by
    intro x hx
    have hne : x ≠ 0 := fun h0 => by simp [h0] at hx
    exact (((rvm_contDiff_invCube_of_ne_zero hne).continuousAt_iteratedFDeriv (by simp)).norm).continuousWithinAt
  obtain ⟨Cs, hCs⟩ := (isCompact_sphere (0 : OAI.RVM.Vec) 1).exists_bound_of_continuousOn hcont_sph
  refine ⟨max Cb Cs, fun x => ?_⟩
  by_cases h : ‖x‖ ≤ 2
  · have hmem : x ∈ Metric.closedBall (0 : OAI.RVM.Vec) 2 := by
      simpa [Metric.mem_closedBall] using h
    have hb := hCb x hmem
    rw [Real.norm_of_nonneg (norm_nonneg _)] at hb
    exact le_trans hb (le_max_left _ _)
  · push Not at h
    have hgt : 2 < ‖x‖ ^ 2 := by nlinarith
    have heq_loc : rvmShellE0 =ᶠ[𝓝 x] rvmInvCube := by
      have hopen : IsOpen {y : OAI.RVM.Vec | 2 < ‖y‖ ^ 2} :=
        isOpen_lt continuous_const (continuous_norm.pow 2)
      filter_upwards [hopen.mem_nhds hgt] with y hy
      exact rvm_shellE0_eq_invCube_of_norm_ge_sqrt2 (le_of_lt hy)
    have hiter_eq : iteratedFDeriv ℝ n rvmShellE0 x = iteratedFDeriv ℝ n rvmInvCube x :=
      rvm_iteratedFDeriv_congr n heq_loc
    rw [hiter_eq]
    have ht : 0 < ‖x‖ := by linarith
    let u : OAI.RVM.Vec := (‖x‖⁻¹) • x
    have hu_sph : u ∈ Metric.sphere (0 : OAI.RVM.Vec) 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ ht.ne']
    have hu_ne : u ≠ 0 := fun h0 => by simp [h0] at hu_sph
    have hxu : x = ‖x‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ ht.ne']
    rw [hxu, rvm_iteratedFDeriv_invCube_scale n ht hu_ne]
    have hpow_le : ‖x‖ ^ (-(2 + n : ℤ)) ≤ 1 := by
      rw [zpow_neg, inv_le_one_iff₀]
      right
      exact one_le_zpow₀ (by linarith) (by omega)
    have hs := hCs u hu_sph
    rw [Real.norm_of_nonneg (norm_nonneg _)] at hs
    calc ‖x‖ ^ (-(2 + n : ℤ)) * ‖iteratedFDeriv ℝ n rvmInvCube u‖
        ≤ 1 * Cs := mul_le_mul hpow_le hs (norm_nonneg _) zero_le_one
      _ = Cs := one_mul Cs
      _ ≤ max Cb Cs := le_max_right _ _

private lemma rvm_shellE0_memLp : MemLp rvmShellE0 2 (volume : Measure OAI.RVM.Vec) := by
  have hmeas : AEStronglyMeasurable rvmShellE0 volume :=
    rvm_contDiff_shellE0.continuous.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  have hdom : Integrable (fun x : OAI.RVM.Vec => 4 * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ)) volume := by
    have h := (integrable_rpow_neg_one_add_norm_sq (E := OAI.RVM.Vec) (μ := volume) (r := (4 : ℝ))
      (by
        change (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) < 4
        rw [finrank_euclideanSpace_fin]
        norm_num)).const_mul 4
    simpa [show (-(4 : ℝ) / 2 : ℝ) = -2 by norm_num] using h
  refine hdom.mono' (hmeas.norm.pow 2) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  by_cases h : ‖x‖ ≤ 1
  · rw [rvm_shellE0_eq_zero_of_norm_le_one h, norm_zero, zero_pow (by norm_num)]
    positivity
  · push Not at h
    have hst_le : Real.smoothTransition (‖x‖ ^ 2 - 1) ≤ 1 := Real.smoothTransition.le_one _
    have hst_nn : 0 ≤ Real.smoothTransition (‖x‖ ^ 2 - 1) := Real.smoothTransition.nonneg _
    have hnorm_le : ‖rvmShellE0 x‖ ≤ (‖x‖ ^ 2)⁻¹ := by
      unfold rvmShellE0
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hst_nn (by positivity))]
      have : Real.smoothTransition (‖x‖ ^ 2 - 1) * (‖x‖ ^ 3)⁻¹ * ‖x‖ ≤
          1 * (‖x‖ ^ 3)⁻¹ * ‖x‖ := by
        gcongr
      calc Real.smoothTransition (‖x‖ ^ 2 - 1) * (‖x‖ ^ 3)⁻¹ * ‖x‖
          ≤ 1 * (‖x‖ ^ 3)⁻¹ * ‖x‖ := this
        _ = (‖x‖ ^ 2)⁻¹ := by field_simp [(by linarith : ‖x‖ ≠ 0)]
    have hsq_le : ‖rvmShellE0 x‖ ^ 2 ≤ ((‖x‖ ^ 2)⁻¹) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    have hcmp : ((‖x‖ ^ 2)⁻¹) ^ 2 ≤ 4 * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) := by
      have hpos : 0 < 1 + ‖x‖ ^ 2 := by positivity
      have hle2 : 1 + ‖x‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 := by nlinarith
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le, Real.rpow_natCast,
        inv_pow, ← one_div, ← div_eq_mul_inv,
        div_le_div_iff₀ (by positivity) (pow_pos hpos 2)]
      nlinarith
    exact le_trans hsq_le hcmp

theorem rvmShellDatum_admissible : OAI.RVM.Admissible rvmShellDatum := by
  refine ⟨?_, ?_, ?_, rvm_shellE0_boundedSmooth, ?_, rvm_shellE0_memLp, ?_, ?_, ?_⟩
  · exact (rvm_contDiff_rho0.comp contDiff_fst).mul
      (rvmBumpV.contDiff_normed.comp contDiff_snd)
  · exact HasCompactSupport.of_support_subset_isCompact
      (rvm_hasCompactSupport_rho0.isCompact.prod (rvmBumpV.hasCompactSupport_normed (μ := volume)).isCompact)
      (by
        rintro ⟨x, v⟩ hne
        simp only [Function.mem_support, rvmShellDatum, rvmF0, ne_eq, mul_eq_zero, not_or] at hne
        exact ⟨subset_tsupport _ hne.1, subset_tsupport _ hne.2⟩)
  · intro z
    exact mul_nonneg (rvm_rho0_nonneg z.1) (rvmBumpV.nonneg_normed z.2)
  · refine ⟨contDiff_const, fun n => ⟨0, fun x => ?_⟩⟩
    cases n with
    | zero => simp [rvmShellDatum]
    | succ n => simp [rvmShellDatum, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n)]
  · exact MemLp.zero
  · intro x
    unfold OAI.RVM.rho
    dsimp only [rvmShellDatum, rvmF0]
    rw [integral_const_mul, rvmBumpV.integral_normed (μ := volume), mul_one]
    rfl
  · intro x
    simp [OAI.RVM.divergence, OAI.RVM.spatialPartial, rvmShellDatum]

theorem rvmShellDatum_nonzero : ∃ z : OAI.RVM.Phase, 0 < rvmShellDatum.f₀ z := by
  have hmvt : ∃ t ∈ Ioo (0 : ℝ) 1,
      deriv Real.smoothTransition t =
        (Real.smoothTransition 1 - Real.smoothTransition 0) / (1 - 0) :=
    exists_deriv_eq_slope Real.smoothTransition zero_lt_one
      Real.smoothTransition.continuous.continuousOn
      ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero).differentiableOn
  obtain ⟨t, ⟨ht0, ht1⟩, hderiv⟩ := hmvt
  have hdt : 0 < deriv Real.smoothTransition t := by
    rw [hderiv, Real.smoothTransition.one_of_one_le le_rfl,
      Real.smoothTransition.zero_of_nonpos le_rfl]
    norm_num
  let x : OAI.RVM.Vec := Real.sqrt (t + 1) • OAI.RVM.basis 0
  have hx_norm : ‖x‖ = Real.sqrt (t + 1) := by
    have hb : ‖OAI.RVM.basis 0‖ = 1 := by
      simp [OAI.RVM.basis]
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), hb, mul_one]
  have hrho_pos : 0 < rvmRho0 x := by
    rw [rvm_rho0_eq, hx_norm, Real.sq_sqrt (by linarith), show t + 1 - 1 = t by ring]
    exact div_pos (mul_pos (by norm_num) hdt) (Real.sqrt_pos.mpr (by linarith))
  have hbump_pos : 0 < rvmBumpV.normed volume 0 := by
    unfold ContDiffBump.normed
    exact div_pos (by simp [rvmBumpV.one_of_mem_closedBall (Metric.mem_closedBall_self rvmBumpV.rIn_pos.le)])
      rvmBumpV.integral_pos
  exact ⟨(x, 0), mul_pos hrho_pos hbump_pos⟩

register_nontrivial_witness
  OAI.AtomicTriangular.AdmissiblePotential
  PhysProof.Validation.Shards.Wave2A2.triExpPotential_admissible
  PhysProof.Validation.Shards.Wave2A2.triExpPotential_strictly_positive
  "strictly positive completely monotone exponential potential exp(-t)"

register_nontrivial_witness
  OAI.AtomicTriangular.LocallyFinite
  PhysProof.Validation.Shards.Wave2A2.triangularLattice_locallyFinite
  PhysProof.Validation.Shards.Wave2A2.triangularLattice_nonempty_nonzero
  "unit-covolume 2D triangular lattice containing nonzero lattice vector"

register_nontrivial_witness
  OAI.AtomicTriangular.DensityOne
  PhysProof.Validation.Shards.Wave2A2.triangularLattice_densityOne
  PhysProof.Validation.Shards.Wave2A2.triangularLattice_nonempty_nonzero
  "unit-covolume 2D triangular lattice with asymptotic density 1"

register_nontrivial_witness
  OAI.RVM.Datum
  PhysProof.Validation.Shards.Wave2A2.rvmShellDatum
  PhysProof.Validation.Shards.Wave2A2.rvmShellDatum_nonzero
  "nonzero smooth compactly supported spherical-shell RVM charge datum"

register_nontrivial_witness
  OAI.RVM.Admissible
  PhysProof.Validation.Shards.Wave2A2.rvmShellDatum_admissible
  PhysProof.Validation.Shards.Wave2A2.rvmShellDatum_nonzero
  "admissible nonzero spherical-shell RVM datum with L2 Coulomb E0 field"

end

end PremiseWitnesses

assert_sorry_thm_carriers_confined to
assert_headline_premises_witnessed

#lint only vacuousDecl sorryInDef barePropField impossibleInstance synTaut checkUnivs universeBumpWitness tierZeroHygiene in PhysProof
#lint only unusedPhysicsHyp in PhysProof

/--
info: 3 headlines probed: 0 refutable, 0 bumped-universe, 5/5 project premise heads witnessed
-/
#guard_msgs (whitespace := lax) in
#probe_headline_premises

end PhysProof.Validation.Shards.Wave2A2
