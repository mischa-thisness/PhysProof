import PhysProof.Physics.CondensedMatter.GappedFreeFermionAreaLaw
import PhysProof.Physics.CondensedMatter.FermionicFockEntropyBridge
import PhysProof.Util.AssertPureKernel

/-! 3D Gapless Fermion Bundle Area-Law Violation — Anisotropic 3D lattice L^2 ln L bounds for `fermiTraceFunctional` and Fock `Sᵥₙ`: chains do not touch on cube, weak hopping on slab; lattice model, not spacetime. -/

noncomputable section

open scoped BigOperators Matrix ComplexConjugate
open PhysProof.Physics.CondensedMatter.GappedFreeFermionAreaLaw
open PhysProof.Physics.CondensedMatter.FermionicFockEntropyBridge

namespace PhysProof.Physics.CondensedMatter.GaplessBundle3DAreaViolation

section LatticeAndHamiltonians

abbrev BundleSite3D (L : ℕ) : Type :=
  Fin (2 * L + 2) × Fin (2 * L + 2) × Fin (4 * L + 2)

def bundleSite3DOrder (L : ℕ) :
    BundleSite3D L ≃ Fin ((2 * L + 2) * ((2 * L + 2) * (4 * L + 2))) :=
  (Equiv.prodCongr (Equiv.refl (Fin (2 * L + 2))) finProdFinEquiv).trans finProdFinEquiv

def bundleTorusShift3D (L : ℕ) (s p : BundleSite3D L) : BundleSite3D L :=
  (⟨(p.1.val + s.1.val) % (2 * L + 2), Nat.mod_lt _ (by omega)⟩,
   ⟨(p.2.1.val + s.2.1.val) % (2 * L + 2), Nat.mod_lt _ (by omega)⟩,
   ⟨(p.2.2.val + s.2.2.val) % (4 * L + 2), Nat.mod_lt _ (by omega)⟩)

def bundleTorusDist3D (L : ℕ) : SiteMetric (BundleSite3D L) where
  dist := fun p q =>
    (ringDist (2 * L + 2)).dist p.1 q.1 +
      (ringDist (2 * L + 2)).dist p.2.1 q.2.1 +
      (ringDist (4 * L + 2)).dist p.2.2 q.2.2
  nonneg := fun p q =>
    add_nonneg (add_nonneg ((ringDist _).nonneg p.1 q.1) ((ringDist _).nonneg p.2.1 q.2.1))
      ((ringDist _).nonneg p.2.2 q.2.2)
  self_eq_zero := fun p => by
    simp only [(ringDist _).self_eq_zero, add_zero]
  symm := fun p q => by
    rw [(ringDist _).symm p.1 q.1, (ringDist _).symm p.2.1 q.2.1, (ringDist _).symm p.2.2 q.2.2]
  triangle := fun p q r => by
    linarith [(ringDist (2 * L + 2)).triangle p.1 q.1 r.1,
      (ringDist (2 * L + 2)).triangle p.2.1 q.2.1 r.2.1,
      (ringDist (4 * L + 2)).triangle p.2.2 q.2.2 r.2.2]

def bundleTorusAdj3D (L : ℕ) (p q : BundleSite3D L) : Prop :=
  (bundleTorusDist3D L).dist p q = 1

def bundleCube3D (L : ℕ) : Finset (BundleSite3D L) :=
  Finset.univ.filter fun p => p.1.val < L ∧ p.2.1.val < L ∧ p.2.2 ∈ ringInterval L

def bundleSlab3D (L : ℕ) : Finset (BundleSite3D L) :=
  Finset.univ.filter fun p => p.2.2 ∈ ringInterval L

def gaplessBundle3DHam (L : ℕ) : Matrix (BundleSite3D L) (BundleSite3D L) ℂ :=
  Matrix.of fun p q =>
    if p.1 = q.1 ∧ p.2.1 = q.2.1 then gaplessRingHam L p.2.2 q.2.2 else 0

open Classical in
def weaklyCoupledBundle3DHam (L : ℕ) (t_perp : ℝ) :
    Matrix (BundleSite3D L) (BundleSite3D L) ℂ :=
  Matrix.of fun p q =>
    gaplessBundle3DHam L p q +
    (if ringAdj (2 * L + 2) p.1 q.1 ∧ p.2.1 = q.2.1 ∧ p.2.2 = q.2.2 then (-t_perp : ℂ) else 0) +
    (if p.1 = q.1 ∧ ringAdj (2 * L + 2) p.2.1 q.2.1 ∧ p.2.2 = q.2.2 then (-t_perp : ℂ) else 0)

def staggeredBundle3DHam (L : ℕ) (m t_perp : ℝ) :
    Matrix (BundleSite3D L) (BundleSite3D L) ℂ :=
  weaklyCoupledBundle3DHam L t_perp +
    Matrix.diagonal fun p =>
      ((if (p.1.val + p.2.1.val + p.2.2.val) % 2 = 0 then m else -m : ℝ) : ℂ)

theorem weaklyCoupledBundle3DHam_zero (L : ℕ) :
    weaklyCoupledBundle3DHam L 0 = gaplessBundle3DHam L := by
  classical
  ext p q
  simp [weaklyCoupledBundle3DHam]

theorem gaplessBundle3DHam_isHermitian (L : ℕ) :
    (gaplessBundle3DHam L).IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply, gaplessBundle3DHam, Matrix.of_apply]
  by_cases h : p.1 = q.1 ∧ p.2.1 = q.2.1
  · have h' : q.1 = p.1 ∧ q.2.1 = p.2.1 := ⟨h.1.symm, h.2.symm⟩
    rw [if_pos h', if_pos h]
    exact congrFun₂ (gaplessRingHam_isHermitian L) p.2.2 q.2.2
  · have h' : ¬ (q.1 = p.1 ∧ q.2.1 = p.2.1) := fun hq => h ⟨hq.1.symm, hq.2.symm⟩
    rw [if_neg h', if_neg h, star_zero]

theorem weaklyCoupledBundle3DHam_isHermitian (L : ℕ) (t_perp : ℝ) :
    (weaklyCoupledBundle3DHam L t_perp).IsHermitian := by
  classical
  ext p q
  simp only [Matrix.conjTranspose_apply, weaklyCoupledBundle3DHam, Matrix.of_apply, star_add]
  congr 1
  · congr 1
    · exact congrFun₂ (gaplessBundle3DHam_isHermitian L) p q
    · have hiff : (ringAdj (2 * L + 2) q.1 p.1 ∧ q.2.1 = p.2.1 ∧ q.2.2 = p.2.2) ↔
          (ringAdj (2 * L + 2) p.1 q.1 ∧ p.2.1 = q.2.1 ∧ p.2.2 = q.2.2) := by
        simp only [ringAdj, (ringDist (2 * L + 2)).symm, eq_comm]
      by_cases h : ringAdj (2 * L + 2) p.1 q.1 ∧ p.2.1 = q.2.1 ∧ p.2.2 = q.2.2
      · rw [if_pos (hiff.mpr h), if_pos h]; simp
      · have h' : ¬ (ringAdj (2 * L + 2) q.1 p.1 ∧ q.2.1 = p.2.1 ∧ q.2.2 = p.2.2) :=
          fun hq => h (hiff.mp hq)
        rw [if_neg h', if_neg h, star_zero]
  · have hiff : (q.1 = p.1 ∧ ringAdj (2 * L + 2) q.2.1 p.2.1 ∧ q.2.2 = p.2.2) ↔
        (p.1 = q.1 ∧ ringAdj (2 * L + 2) p.2.1 q.2.1 ∧ p.2.2 = q.2.2) := by
      simp only [ringAdj, (ringDist (2 * L + 2)).symm, eq_comm]
    by_cases h : p.1 = q.1 ∧ ringAdj (2 * L + 2) p.2.1 q.2.1 ∧ p.2.2 = q.2.2
    · rw [if_pos (hiff.mpr h), if_pos h]; simp
    · have h' : ¬ (q.1 = p.1 ∧ ringAdj (2 * L + 2) q.2.1 p.2.1 ∧ q.2.2 = p.2.2) :=
        fun hq => h (hiff.mp hq)
      rw [if_neg h', if_neg h, star_zero]

theorem staggeredBundle3DHam_isHermitian (L : ℕ) (m t_perp : ℝ) :
    (staggeredBundle3DHam L m t_perp).IsHermitian := by
  unfold staggeredBundle3DHam
  rw [Matrix.IsHermitian, Matrix.conjTranspose_add, weaklyCoupledBundle3DHam_isHermitian L t_perp]
  congr 1
  ext p q
  simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases h : q = p
  · subst h
    simp only [ite_true]
    split_ifs <;> simp
  · simp [h, Ne.symm h]

private lemma add_mod_of_ge {a s N : ℕ} (ha : a < N) (hs : s < N) (h : N ≤ a + s) :
    (a + s) % N = a + s - N := by
  calc (a + s) % N
      = ((a + s - N) + N) % N := by rw [Nat.sub_add_cancel h]
    _ = (a + s - N) % N := Nat.add_mod_right _ _
    _ = a + s - N := Nat.mod_eq_of_lt (by omega)

private lemma ringShift_eq_iff {N : ℕ} (hN : 0 < N) (s a b : Fin N) :
    (⟨(a.val + s.val) % N, Nat.mod_lt _ hN⟩ : Fin N) =
      ⟨(b.val + s.val) % N, Nat.mod_lt _ hN⟩ ↔ a = b := by
  rw [Fin.ext_iff, Fin.ext_iff]
  dsimp only
  have ha := a.isLt
  have hb := b.isLt
  have hs := s.isLt
  by_cases h1 : a.val + s.val < N <;> by_cases h2 : b.val + s.val < N
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]; constructor <;> intro h <;> omega
  · rw [Nat.mod_eq_of_lt h1, add_mod_of_ge hb hs (by omega)]; constructor <;> intro h <;> omega
  · rw [add_mod_of_ge ha hs (by omega), Nat.mod_eq_of_lt h2]; constructor <;> intro h <;> omega
  · rw [add_mod_of_ge ha hs (by omega), add_mod_of_ge hb hs (by omega)]
    constructor <;> intro h <;> omega

private lemma ringDistNat_shift {N : ℕ} (hN : 0 < N) (s a b : Fin N) :
    ringDistNat N ⟨(a.val + s.val) % N, Nat.mod_lt _ hN⟩
      ⟨(b.val + s.val) % N, Nat.mod_lt _ hN⟩ = ringDistNat N a b := by
  have ha := a.isLt
  have hb := b.isLt
  have hs := s.isLt
  by_cases h1 : a.val + s.val < N <;> by_cases h2 : b.val + s.val < N
  · have hm1 : (a.val + s.val) % N = a.val + s.val := Nat.mod_eq_of_lt h1
    have hm2 : (b.val + s.val) % N = b.val + s.val := Nat.mod_eq_of_lt h2
    simp only [ringDistNat, natDiff, hm1, hm2]; split_ifs <;> omega
  · have hm1 : (a.val + s.val) % N = a.val + s.val := Nat.mod_eq_of_lt h1
    have hm2 : (b.val + s.val) % N = b.val + s.val - N := add_mod_of_ge hb hs (by omega)
    simp only [ringDistNat, natDiff, hm1, hm2]; split_ifs <;> omega
  · have hm1 : (a.val + s.val) % N = a.val + s.val - N := add_mod_of_ge ha hs (by omega)
    have hm2 : (b.val + s.val) % N = b.val + s.val := Nat.mod_eq_of_lt h2
    simp only [ringDistNat, natDiff, hm1, hm2]; split_ifs <;> omega
  · have hm1 : (a.val + s.val) % N = a.val + s.val - N := add_mod_of_ge ha hs (by omega)
    have hm2 : (b.val + s.val) % N = b.val + s.val - N := add_mod_of_ge hb hs (by omega)
    simp only [ringDistNat, natDiff, hm1, hm2]; split_ifs <;> omega

private lemma ringAdj_shift {N : ℕ} (hN : 0 < N) (s a b : Fin N) :
    ringAdj N ⟨(a.val + s.val) % N, Nat.mod_lt _ hN⟩
      ⟨(b.val + s.val) % N, Nat.mod_lt _ hN⟩ ↔ ringAdj N a b := by
  unfold ringAdj ringDist
  dsimp only
  rw [ringDistNat_shift hN s a b]

theorem weaklyCoupledBundle3DHam_translation_invariant (L : ℕ) (t_perp : ℝ)
    (s p q : BundleSite3D L) :
    weaklyCoupledBundle3DHam L t_perp (bundleTorusShift3D L s p) (bundleTorusShift3D L s q) =
      weaklyCoupledBundle3DHam L t_perp p q := by
  classical
  simp only [weaklyCoupledBundle3DHam, gaplessBundle3DHam, gaplessRingHam, bundleTorusShift3D,
    Matrix.of_apply, ringShift_eq_iff (by omega : 0 < 2 * L + 2),
    ringShift_eq_iff (by omega : 0 < 4 * L + 2),
    ringAdj_shift (by omega : 0 < 2 * L + 2),
    ringAdj_shift (by omega : 0 < 4 * L + 2)]

theorem gaplessBundle3DHam_translation_invariant (L : ℕ) (s p q : BundleSite3D L) :
    gaplessBundle3DHam L (bundleTorusShift3D L s p) (bundleTorusShift3D L s q) =
      gaplessBundle3DHam L p q := by
  have h := weaklyCoupledBundle3DHam_translation_invariant L 0 s p q
  simpa [weaklyCoupledBundle3DHam_zero] using h

theorem weaklyCoupledBundle3DHam_local_and_gapless (t_perp : ℝ) :
    (∀ (L : ℕ) (p q : BundleSite3D L),
      (1 : ℝ) < (bundleTorusDist3D L).dist p q → weaklyCoupledBundle3DHam L t_perp p q = 0) ∧
    (∀ (L : ℕ) (p : BundleSite3D L),
      ∑ q ∈ Finset.univ.erase p, ‖weaklyCoupledBundle3DHam L t_perp p q‖ ≤ 2 + 4 * |t_perp|) ∧
    (∀ ε : ℝ, 0 < ε →
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
        ∃ i : BundleSite3D L,
          |(weaklyCoupledBundle3DHam_isHermitian L t_perp).eigenvalues i| < ε) := by
  sorry

private lemma isHermitian_eigenvalues_congr {V : Type*} [Fintype V] [DecidableEq V]
    {A B : Matrix V V ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) (i : V) :
    hA.eigenvalues i = hB.eigenvalues i := by
  subst h
  rfl

theorem gaplessBundle3DHam_gap_vanishes (ε : ℝ) (hε : 0 < ε) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∃ i : BundleSite3D L, |(gaplessBundle3DHam_isHermitian L).eigenvalues i| < ε := by
  obtain ⟨L₀, hL₀, h⟩ := (weaklyCoupledBundle3DHam_local_and_gapless 0).2.2 ε hε
  refine ⟨L₀, hL₀, fun L hL => ?_⟩
  obtain ⟨i, hi⟩ := h L hL
  refine ⟨i, ?_⟩
  rwa [← isHermitian_eigenvalues_congr (weaklyCoupledBundle3DHam_isHermitian L 0)
    (gaplessBundle3DHam_isHermitian L) (weaklyCoupledBundle3DHam_zero L) i]

theorem bundleCube3D_and_slab_geometry (L : ℕ) :
    (bundleCube3D L).card = L ^ 3 ∧
    L ^ 2 ≤ (innerBoundary (bundleTorusAdj3D L) (bundleCube3D L)).card ∧
    (innerBoundary (bundleTorusAdj3D L) (bundleCube3D L)).card ≤ 6 * L ^ 2 ∧
    (2 ≤ L → 2 * L ^ 2 ≤ (innerBoundary (bundleTorusAdj3D L) (bundleCube3D L)).card) ∧
    (∀ k : ℕ, L = k + 2 →
      (innerBoundary (bundleTorusAdj3D L) (bundleCube3D L)).card + k ^ 3 = L ^ 3) ∧
    (bundleSlab3D L).card = (2 * L + 2) ^ 2 * L ∧
    (innerBoundary (bundleTorusAdj3D L) (bundleSlab3D L)).card ≤ 2 * (2 * L + 2) ^ 2 ∧
    (2 ≤ L →
      (innerBoundary (bundleTorusAdj3D L) (bundleSlab3D L)).card = 2 * (2 * L + 2) ^ 2) := by
  sorry

end LatticeAndHamiltonians

section UncoupledCubeAreaLawViolation

theorem gapless_bundle_3d_log_lower_bound (L : ℕ) :
    (4 * Real.log 2 / Real.pi ^ 2) * (L : ℝ) ^ 2 * oddHarmonicSum ((L + 1) / 2) ≤
      fermiTraceFunctional (fermiProj (gaplessBundle3DHam L) 0) (bundleCube3D L) ∧
    (2 * Real.log 2 / Real.pi ^ 2) * (L : ℝ) ^ 2 * Real.log ((L : ℝ) + 1) ≤
      fermiTraceFunctional (fermiProj (gaplessBundle3DHam L) 0) (bundleCube3D L) := by
  sorry

theorem gapless_bundle_3d_log_lower_bound_vonNeumann
    (L : ℕ) {n : ℕ} (ord : BundleSite3D L ≃ Fin n) :
    (4 * Real.log 2 / Real.pi ^ 2) * (L : ℝ) ^ 2 * oddHarmonicSum ((L + 1) / 2) ≤
      Sᵥₙ (fermiSeaReducedState ord (fermiProj (gaplessBundle3DHam L) 0)
        (fermiProj_isOrthogonalProj _ (gaplessBundle3DHam_isHermitian L) 0)
        (bundleCube3D L)) ∧
    (2 * Real.log 2 / Real.pi ^ 2) * (L : ℝ) ^ 2 * Real.log ((L : ℝ) + 1) ≤
      Sᵥₙ (fermiSeaReducedState ord (fermiProj (gaplessBundle3DHam L) 0)
        (fermiProj_isOrthogonalProj _ (gaplessBundle3DHam_isHermitian L) 0)
        (bundleCube3D L)) := by
  simp_rw [Sᵥₙ_fermiSeaReducedState_eq_fermiTraceFunctional]
  exact gapless_bundle_3d_log_lower_bound L

theorem gapless_bundle_3d_no_uniform_area_law_vonNeumann :
    ¬ ∃ (C : ℝ) (L₀ : ℕ), ∀ (L : ℕ), L₀ ≤ L →
      Sᵥₙ (fermiSeaReducedState (bundleSite3DOrder L)
        (fermiProj (gaplessBundle3DHam L) 0)
        (fermiProj_isOrthogonalProj _ (gaplessBundle3DHam_isHermitian L) 0)
        (bundleCube3D L)) ≤
        C * ((innerBoundary (bundleTorusAdj3D L) (bundleCube3D L)).card : ℝ) := by
  sorry

end UncoupledCubeAreaLawViolation

section WeaklyCoupledSlabAreaLawViolation

theorem weaklyCoupled_bundle_3d_slab_log_lower_bound
    (L : ℕ) (hL : 1 ≤ L) (t_perp : ℝ) (ht : |t_perp| < 1 / 4) :
    (Real.log 2 / (2 * Real.pi ^ 2)) * ((2 * L + 2 : ℕ) : ℝ) ^ 2 * oddHarmonicSum (L / 2) ≤
      fermiTraceFunctional (fermiProj (weaklyCoupledBundle3DHam L t_perp) 0)
        (bundleSlab3D L) ∧
    (Real.log 2 / (4 * Real.pi ^ 2)) * ((2 * L + 2 : ℕ) : ℝ) ^ 2 * Real.log (L : ℝ) ≤
      fermiTraceFunctional (fermiProj (weaklyCoupledBundle3DHam L t_perp) 0)
        (bundleSlab3D L) := by
  sorry

theorem weaklyCoupled_bundle_3d_slab_log_lower_bound_vonNeumann
    (L : ℕ) (hL : 1 ≤ L) (t_perp : ℝ) (ht : |t_perp| < 1 / 4)
    {n : ℕ} (ord : BundleSite3D L ≃ Fin n) :
    (Real.log 2 / (2 * Real.pi ^ 2)) * ((2 * L + 2 : ℕ) : ℝ) ^ 2 * oddHarmonicSum (L / 2) ≤
      Sᵥₙ (fermiSeaReducedState ord (fermiProj (weaklyCoupledBundle3DHam L t_perp) 0)
        (fermiProj_isOrthogonalProj _ (weaklyCoupledBundle3DHam_isHermitian L t_perp) 0)
        (bundleSlab3D L)) ∧
    (Real.log 2 / (4 * Real.pi ^ 2)) * ((2 * L + 2 : ℕ) : ℝ) ^ 2 * Real.log (L : ℝ) ≤
      Sᵥₙ (fermiSeaReducedState ord (fermiProj (weaklyCoupledBundle3DHam L t_perp) 0)
        (fermiProj_isOrthogonalProj _ (weaklyCoupledBundle3DHam_isHermitian L t_perp) 0)
        (bundleSlab3D L)) := by
  simp_rw [Sᵥₙ_fermiSeaReducedState_eq_fermiTraceFunctional]
  exact weaklyCoupled_bundle_3d_slab_log_lower_bound L hL t_perp ht

theorem weaklyCoupled_bundle_3d_slab_no_uniform_area_law_vonNeumann
    (t_perp : ℝ) (ht : |t_perp| < 1 / 4) :
    ¬ ∃ (C : ℝ) (L₀ : ℕ), ∀ (L : ℕ), L₀ ≤ L →
      Sᵥₙ (fermiSeaReducedState (bundleSite3DOrder L)
        (fermiProj (weaklyCoupledBundle3DHam L t_perp) 0)
        (fermiProj_isOrthogonalProj _ (weaklyCoupledBundle3DHam_isHermitian L t_perp) 0)
        (bundleSlab3D L)) ≤
        C * ((innerBoundary (bundleTorusAdj3D L) (bundleSlab3D L)).card : ℝ) := by
  sorry

end WeaklyCoupledSlabAreaLawViolation

section GappedContrastAndWitnesses

theorem staggeredBundle3DHam_uniform_area_law_vonNeumann
    (m t_perp : ℝ) (hmt : 2 + 4 * |t_perp| < m)
    (L : ℕ) {n : ℕ} (ord : BundleSite3D L ≃ Fin n) (A : Finset (BundleSite3D L)) :
    Sᵥₙ (fermiSeaReducedState ord (fermiProj (staggeredBundle3DHam L m t_perp) 0)
      (fermiProj_isOrthogonalProj _ (staggeredBundle3DHam_isHermitian L m t_perp) 0) A) ≤
      boxAreaLawConst 3 1 (2 + 4 * |t_perp|) (2 * (m - (2 + 4 * |t_perp|))) *
        ((innerBoundary (bundleTorusAdj3D L) A).card : ℝ) := by
  sorry

theorem gapless_bundle_3d_witnesses_and_controls :
    let ρ_cube1 := fermiSeaReducedState (bundleSite3DOrder 1)
      (fermiProj (gaplessBundle3DHam 1) 0)
      (fermiProj_isOrthogonalProj _ (gaplessBundle3DHam_isHermitian 1) 0)
      (bundleCube3D 1)
    let ρ_slab2 := fermiSeaReducedState (bundleSite3DOrder 2)
      (fermiProj (weaklyCoupledBundle3DHam 2 (1 / 8)) 0)
      (fermiProj_isOrthogonalProj _ (weaklyCoupledBundle3DHam_isHermitian 2 (1 / 8)) 0)
      (bundleSlab3D 2)
    let ρ_gapped := fun L : ℕ =>
      fermiSeaReducedState (bundleSite3DOrder L)
        (fermiProj (staggeredBundle3DHam L 4 0) 0)
        (fermiProj_isOrthogonalProj _ (staggeredBundle3DHam_isHermitian L 4 0) 0)
        (bundleCube3D L)
    (bundleCube3D 1).card = 1 ∧
    (innerBoundary (bundleTorusAdj3D 1) (bundleCube3D 1)).card = 1 ∧
    Sᵥₙ ρ_cube1 = Real.log 2 ∧
    0 < Sᵥₙ ρ_cube1 ∧
    weaklyCoupledBundle3DHam 2 (1 / 8)
      (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩)
      (⟨1, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩) = (-(1 / 8 : ℝ) : ℂ) ∧
    (innerBoundary (bundleTorusAdj3D 2) (bundleSlab3D 2)).card = 72 ∧
    18 * Real.log 2 / Real.pi ^ 2 ≤ Sᵥₙ ρ_slab2 ∧
    0 < Sᵥₙ ρ_slab2 ∧
    (∀ (L : ℕ) (i : BundleSite3D L),
      2 ≤ |(staggeredBundle3DHam_isHermitian L 4 0).eigenvalues i|) ∧
    (∀ L : ℕ, Sᵥₙ (ρ_gapped L) ≤ 6 * boxAreaLawConst 3 1 2 4 * (L : ℝ) ^ 2) ∧
    0 < Sᵥₙ (ρ_gapped 1) := by
  sorry

end GappedContrastAndWitnesses

assert_pure_kernel BundleSite3D
assert_pure_kernel bundleSite3DOrder
assert_pure_kernel bundleTorusShift3D
assert_pure_kernel bundleTorusDist3D
assert_pure_kernel bundleTorusAdj3D
assert_pure_kernel bundleCube3D
assert_pure_kernel bundleSlab3D
assert_pure_kernel gaplessBundle3DHam
assert_pure_kernel weaklyCoupledBundle3DHam
assert_pure_kernel staggeredBundle3DHam
assert_pure_kernel weaklyCoupledBundle3DHam_zero
assert_pure_kernel gaplessBundle3DHam_isHermitian
assert_pure_kernel weaklyCoupledBundle3DHam_isHermitian
assert_pure_kernel staggeredBundle3DHam_isHermitian
assert_pure_kernel weaklyCoupledBundle3DHam_translation_invariant
assert_pure_kernel gaplessBundle3DHam_translation_invariant

end PhysProof.Physics.CondensedMatter.GaplessBundle3DAreaViolation
