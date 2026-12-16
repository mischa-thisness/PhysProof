import PhysProof.Validation.CondensedMatter.FQHEFractionalChargeTest
import PhysProof.Physics.CondensedMatter.LaughlinFockBridge
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Laughlin FQHE Bridge — Haldane Fock gap coupled with fractional charge tests. -/

namespace PhysProof

open scoped ComplexOrder

def laughlinSphereFlux (N : ℕ) : ℕ :=
  3 * (N - 1)

noncomputable def laughlinSphereFilling (N : ℕ) : ℝ :=
  ((N - 1 : ℕ) : ℝ) / ((laughlinSphereFlux N : ℕ) : ℝ)

theorem laughlinSphereFilling_eq_third {N : ℕ} (hN : 2 ≤ N) :
    laughlinSphereFilling N = 1 / 3 := by
  unfold laughlinSphereFilling laughlinSphereFlux
  have hpos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 1)
  have hne : ((N - 1 : ℕ) : ℝ) ≠ 0 := hpos.ne'
  push_cast
  field_simp [hne]

theorem laughlin_fock_concrete_gap_witness :
    (1 / 25 : ℝ) < OAI.LaughlinFock.gammaStar ∧
    ∃ Q₀ : ℤ, 1 ≤ Q₀ ∧ ∀ Q : ℤ, Q₀ ≤ Q →
      OAI.LaughlinFock.FockInequality Q.toNat (1 / 25) :=
  ⟨OAI.LaughlinFock.gammaStar_gt_one_twenty_fifth,
    PhysProof.Physics.CondensedMatter.LaughlinFock.laughlin_fock_spectral_gap_inequality
      (1 / 25) (by norm_num) OAI.LaughlinFock.gammaStar_gt_one_twenty_fifth⟩

theorem laughlin_fqhe_microscopic_empirical_bridge :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let Q := laughlinSphereFlux N
      let H := OAI.LaughlinFock.sectorHamiltonian Q N
      (H * H - (1 / 25 : ℝ) • H).PosSemidef ∧
      laughlinSphereFilling N = 1 / 3 ∧
      (∀ e h : ℝ, e ≠ 0 → h ≠ 0 →
        pumpedCharge (laughlinSphereFilling N) e h / e ∈
          depicciotto_1997_fqhe_quasiparticle_charge_third.interval ∧
        pumpedCharge (laughlinSphereFilling N) e h / e ∈
          laughlin_1983_fqhe_fractional_charge_third.interval) ∧
      TestablePrediction.isConsistent (alpha := DePicciotto1997FQHETest) ∧
      TestablePrediction.isConsistent (alpha := Laughlin1983FQHETest) ∧
      ¬ (depicciotto_1997_fqhe_quasiparticle_charge_third.consistentWith
          (Set.Ici (1 / 2 : ℝ))) := by
  obtain ⟨Q₀, hQ₀, hFock⟩ := laughlin_fock_concrete_gap_witness.2
  refine ⟨Q₀.toNat + 2, by omega, fun N hN => ?_⟩
  have hN2 : 2 ≤ N := by omega
  have hQ_ge : Q₀ ≤ (laughlinSphereFlux N : ℤ) := by
    unfold laughlinSphereFlux
    omega
  have hfi : OAI.LaughlinFock.FockInequality (laughlinSphereFlux N) (1 / 25) := by
    simpa only [Int.toNat_natCast] using hFock (laughlinSphereFlux N : ℤ) hQ_ge
  have hsec := OAI.LaughlinFock.sector_inequality_of_fock hfi N
  have hfill := laughlinSphereFilling_eq_third hN2
  refine ⟨hsec, hfill, fun e h he hh => ?_, dePicciotto1997FQHETest_consistent,
    laughlin1983FQHETest_consistent, fqhe_half_charge_falsified⟩
  rw [hfill]
  exact ⟨(fqhe_val_flux_pumping_bands_matches_derived e h he hh).2.1,
    (fqhe_val_flux_pumping_bands_matches_derived e h he hh).1⟩

assert_no_sorry laughlinSphereFilling_eq_third
assert_pure_kernel laughlinSphereFilling_eq_third
assert_no_sorry laughlin_fock_concrete_gap_witness
assert_pure_kernel laughlin_fock_concrete_gap_witness
assert_no_sorry laughlin_fqhe_microscopic_empirical_bridge
assert_pure_kernel laughlin_fqhe_microscopic_empirical_bridge

end PhysProof
