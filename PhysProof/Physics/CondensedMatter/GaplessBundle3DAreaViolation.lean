import PhysProof.Physics.CondensedMatter.GappedFreeFermionAreaLaw
import PhysProof.Physics.CondensedMatter.FermionicFockEntropyBridge
import PhysProof.Util.AssertPureKernel

/-! 3D Gapless Fermion Bundle Area-Law Violation — Growing finite 3D tori, half-filled free-fermion L^2 ln L lower bounds (Fock `Sᵥₙ`): uncoupled cube, weakly coupled slab (`|t_perp|<1/4`), gapped control (`m>2+4|t_perp|`). -/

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

private lemma weaklyCoupledBundle3DHam_zero (L : ℕ) :
    weaklyCoupledBundle3DHam L 0 = gaplessBundle3DHam L := by
  classical
  ext p q
  simp [weaklyCoupledBundle3DHam]

private lemma gaplessBundle3DHam_isHermitian (L : ℕ) :
    (gaplessBundle3DHam L).IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply, gaplessBundle3DHam, Matrix.of_apply]
  by_cases h : p.1 = q.1 ∧ p.2.1 = q.2.1
  · have h' : q.1 = p.1 ∧ q.2.1 = p.2.1 := ⟨h.1.symm, h.2.symm⟩
    rw [if_pos h', if_pos h]
    exact congrFun₂ (gaplessRingHam_isHermitian L) p.2.2 q.2.2
  · have h' : ¬ (q.1 = p.1 ∧ q.2.1 = p.2.1) := fun hq => h ⟨hq.1.symm, hq.2.symm⟩
    rw [if_neg h', if_neg h, star_zero]

private lemma weaklyCoupledBundle3DHam_isHermitian (L : ℕ) (t_perp : ℝ) :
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

private lemma staggeredBundle3DHam_isHermitian (L : ℕ) (m t_perp : ℝ) :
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

private lemma weaklyCoupledBundle3DHam_translation_invariant (L : ℕ) (t_perp : ℝ)
    (s p q : BundleSite3D L) :
    weaklyCoupledBundle3DHam L t_perp (bundleTorusShift3D L s p) (bundleTorusShift3D L s q) =
      weaklyCoupledBundle3DHam L t_perp p q := by
  classical
  simp only [weaklyCoupledBundle3DHam, gaplessBundle3DHam, gaplessRingHam, bundleTorusShift3D,
    Matrix.of_apply, ringShift_eq_iff (by omega : 0 < 2 * L + 2),
    ringShift_eq_iff (by omega : 0 < 4 * L + 2),
    ringAdj_shift (by omega : 0 < 2 * L + 2),
    ringAdj_shift (by omega : 0 < 4 * L + 2)]

private lemma gaplessBundle3DHam_translation_invariant (L : ℕ) (s p q : BundleSite3D L) :
    gaplessBundle3DHam L (bundleTorusShift3D L s p) (bundleTorusShift3D L s q) =
      gaplessBundle3DHam L p q := by
  have h := weaklyCoupledBundle3DHam_translation_invariant L 0 s p q
  simpa [weaklyCoupledBundle3DHam_zero] using h

private lemma ringAdj_iff_next_or_prev {N : ℕ} (hN : 2 ≤ N) (i j : Fin N) :
    ringAdj N i j ↔
      j.val = (i.val + 1) % N ∨ i.val = (j.val + 1) % N := by
  have hi := i.isLt
  have hj := j.isLt
  have h1 : ringAdj N i j ↔ ringDistNat N i j = 1 := by
    unfold ringAdj ringDist
    exact Nat.cast_eq_one
  rw [h1]
  unfold ringDistNat natDiff
  constructor
  · intro h
    by_cases hle : i.val ≤ j.val
    · rw [ite_eq_left_iff.mpr fun h' => absurd hle h'] at h
      have hcases : j.val - i.val = 1 ∨ N - (j.val - i.val) = 1 := by omega
      rcases hcases with h1 | h2
      · left
        rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < N)]
        omega
      · right
        have hi0 : i.val = 0 := by omega
        have hjN : j.val + 1 = N := by omega
        rw [hjN, Nat.mod_self, hi0]
    · rw [ite_eq_right_iff.mpr fun h' => absurd h' hle] at h
      have hcases : i.val - j.val = 1 ∨ N - (i.val - j.val) = 1 := by omega
      rcases hcases with h1 | h2
      · right
        rw [Nat.mod_eq_of_lt (by omega : j.val + 1 < N)]
        omega
      · left
        have hiN : i.val + 1 = N := by omega
        have hj0 : j.val = 0 := by omega
        rw [hiN, Nat.mod_self, hj0]
  · intro h
    rcases h with h | h
    · by_cases hiN : i.val + 1 < N
      · rw [Nat.mod_eq_of_lt hiN] at h
        split_ifs <;> omega
      · have hi1 : i.val + 1 = N := by omega
        rw [hi1, Nat.mod_self] at h
        split_ifs <;> omega
    · by_cases hjN : j.val + 1 < N
      · rw [Nat.mod_eq_of_lt hjN] at h
        split_ifs <;> omega
      · have hj1 : j.val + 1 = N := by omega
        rw [hj1, Nat.mod_self] at h
        split_ifs <;> omega

open Classical in
private lemma ringAdj_card_le_two {N : ℕ} (hN : 2 ≤ N) (i : Fin N) :
    (Finset.univ.filter fun j : Fin N => ringAdj N i j).card ≤ 2 := by
  let p_next : Fin N := ⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩
  let p_prev : Fin N := ⟨(i.val + N - 1) % N, Nat.mod_lt _ (by omega)⟩
  have hsub : (Finset.univ.filter fun j : Fin N => ringAdj N i j) ⊆ {p_next, p_prev} := by
    intro j hj
    have hadj := (ringAdj_iff_next_or_prev hN i j).mp (Finset.mem_filter.mp hj).2
    rw [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.ext_iff]
    rcases hadj with h1 | h2
    · exact Or.inl h1
    · right
      have hi := i.isLt
      have hj' := j.isLt
      by_cases hjN : j.val + 1 < N
      · rw [Nat.mod_eq_of_lt hjN] at h2
        have hm : (i.val + N - 1) % N = i.val - 1 := by
          rw [show i.val + N - 1 = (i.val - 1) + N by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        simp only [p_prev, hm]; omega
      · have hj1 : j.val + 1 = N := by omega
        rw [hj1, Nat.mod_self] at h2
        have hm : (i.val + N - 1) % N = N - 1 := by
          rw [h2, zero_add, Nat.mod_eq_of_lt (by omega)]
        simp only [p_prev, hm]; omega
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

private def bPhase (N : ℕ) (m : ℤ) : ℂ :=
  Complex.exp (((2 * Real.pi * (m : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I)

private lemma bPhase_zero (N : ℕ) : bPhase N 0 = 1 := by
  simp [bPhase]

private lemma bPhase_add (N : ℕ) (a b : ℤ) :
    bPhase N (a + b) = bPhase N a * bPhase N b := by
  unfold bPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma bPhase_neg (N : ℕ) (a : ℤ) :
    bPhase N (-a) = star (bPhase N a) := by
  unfold bPhase
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private lemma bPhase_mul_nat (N : ℕ) (a : ℤ) (k : ℕ) :
    bPhase N (a * (k : ℤ)) = (bPhase N a) ^ k := by
  unfold bPhase
  rw [← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

private lemma bPhase_add_mul_period {N : ℕ} (hN : 0 < N) (a c : ℤ) :
    bPhase N (a + c * (N : ℤ)) = bPhase N a := by
  rw [bPhase_add]
  suffices h : bPhase N (c * (N : ℤ)) = 1 by rw [h, mul_one]
  unfold bPhase
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg : (2 * Real.pi * ((c * (N : ℤ) : ℤ) : ℝ) / (N : ℝ)) = (c : ℝ) * (2 * Real.pi) := by
    push_cast
    field_simp [hNne]
  rw [harg]
  have h2 : (((c : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
      (c : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h2, Complex.exp_intCast_mul, Complex.exp_two_pi_mul_I, one_zpow]

private lemma bPhase_norm (N : ℕ) (m : ℤ) : ‖bPhase N m‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private lemma bPhase_eq_one_iff {N : ℕ} (hN : 0 < N) (k l : Fin N) :
    bPhase N ((k.val : ℤ) - (l.val : ℤ)) = 1 ↔ k = l := by
  constructor
  · intro h
    have hre := congrArg Complex.re h
    unfold bPhase at hre
    rw [Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hlt1 : -(2 * Real.pi) <
        2 * Real.pi * (((k.val : ℤ) - (l.val : ℤ) : ℤ) : ℝ) / (N : ℝ) := by
      have hkl : -(N : ℝ) < (k.val : ℝ) - (l.val : ℝ) := by
        have hl : (l.val : ℝ) < (N : ℝ) := Nat.cast_lt.mpr l.isLt
        linarith [Nat.cast_nonneg (α := ℝ) k.val]
      rw [lt_div_iff₀ hNpos]
      push_cast
      nlinarith [Real.pi_pos]
    have hlt2 : 2 * Real.pi * (((k.val : ℤ) - (l.val : ℤ) : ℤ) : ℝ) / (N : ℝ) <
        2 * Real.pi := by
      have hkl : (k.val : ℝ) - (l.val : ℝ) < (N : ℝ) := by
        have hk : (k.val : ℝ) < (N : ℝ) := Nat.cast_lt.mpr k.isLt
        linarith [Nat.cast_nonneg (α := ℝ) l.val]
      rw [div_lt_iff₀ hNpos]
      push_cast
      nlinarith [Real.pi_pos]
    have hzero := (Real.cos_eq_one_iff_of_lt_of_lt hlt1 hlt2).mp hre
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hdiff : ((k.val : ℤ) - (l.val : ℤ) : ℝ) = 0 := by
      rw [div_eq_zero_iff] at hzero
      rcases hzero with hmul | hN0
      · rcases mul_eq_zero.mp hmul with h2 | hd
        · exact absurd h2 h2pi
        · exact_mod_cast hd
      · exact absurd hN0 hNpos.ne'
    apply Fin.ext
    have hkl_r : (k.val : ℝ) = (l.val : ℝ) := by push_cast at hdiff; linarith
    exact_mod_cast hkl_r
  · intro h; subst h; simp [bPhase_zero]

private lemma sum_bPhase_fin {N : ℕ} (hN : 0 < N) (k l : Fin N) :
    ∑ x : Fin N, bPhase N ((x.val : ℤ) * ((k.val : ℤ) - (l.val : ℤ))) =
      if k = l then (N : ℂ) else 0 := by
  by_cases hkl : k = l
  · subst hkl
    simp [bPhase_zero]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hkl)]
    set ω := bPhase N ((k.val : ℤ) - (l.val : ℤ))
    have hω_ne : ω ≠ 1 := fun h => hkl ((bPhase_eq_one_iff hN k l).mp h)
    have hω_pow : ω ^ N = 1 := by
      rw [← bPhase_mul_nat]
      have h1 : ((k.val : ℤ) - (l.val : ℤ)) * (N : ℤ) =
          0 + ((k.val : ℤ) - (l.val : ℤ)) * (N : ℤ) := by ring
      rw [h1, bPhase_add_mul_period hN, bPhase_zero]
    have hsum_eq : ∑ x : Fin N, bPhase N ((x.val : ℤ) * ((k.val : ℤ) - (l.val : ℤ))) =
        ∑ x ∈ Finset.range N, ω ^ x := by
      rw [Fin.sum_univ_eq_sum_range (fun x : ℕ => bPhase N ((x : ℤ) * ((k.val : ℤ) - (l.val : ℤ))))]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_comm, bPhase_mul_nat]
    rw [hsum_eq]
    have hgeom := geom_sum_mul ω N
    rw [hω_pow, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hω_ne)

private def bDft (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun x k =>
    ((Real.sqrt (N : ℝ) : ℂ)⁻¹) * bPhase N ((x.val : ℤ) * (k.val : ℤ))

private def bCos1D (N : ℕ) (k : Fin N) : ℝ :=
  2 * Real.cos (2 * Real.pi * (k.val : ℝ) / (N : ℝ))

private lemma bDft_conjTranspose_mul {N : ℕ} (hN : 0 < N) :
    (bDft N)ᴴ * bDft N = 1 := by
  ext k l
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, bDft, Matrix.of_apply,
    Matrix.one_apply, star_mul, ← bPhase_neg]
  have hsqrt : star ((Real.sqrt (N : ℝ) : ℂ)⁻¹) * ((Real.sqrt (N : ℝ) : ℂ)⁻¹) = (N : ℂ)⁻¹ := by
    rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg N)]
    simp
  have hterm : ∀ x : Fin N,
      bPhase N (-((x.val : ℤ) * (k.val : ℤ))) * star ((Real.sqrt (N : ℝ) : ℂ)⁻¹) *
        (((Real.sqrt (N : ℝ) : ℂ)⁻¹) * bPhase N ((x.val : ℤ) * (l.val : ℤ))) =
      (N : ℂ)⁻¹ * bPhase N ((x.val : ℤ) * ((l.val : ℤ) - (k.val : ℤ))) := fun x => by
    calc bPhase N (-((x.val : ℤ) * (k.val : ℤ))) * star ((Real.sqrt (N : ℝ) : ℂ)⁻¹) *
          (((Real.sqrt (N : ℝ) : ℂ)⁻¹) * bPhase N ((x.val : ℤ) * (l.val : ℤ)))
        = (star ((Real.sqrt (N : ℝ) : ℂ)⁻¹) * ((Real.sqrt (N : ℝ) : ℂ)⁻¹)) *
          (bPhase N (-((x.val : ℤ) * (k.val : ℤ))) * bPhase N ((x.val : ℤ) * (l.val : ℤ))) := by
          ring
      _ = (N : ℂ)⁻¹ * bPhase N (-((x.val : ℤ) * (k.val : ℤ)) + (x.val : ℤ) * (l.val : ℤ)) := by
          rw [hsqrt, ← bPhase_add]
      _ = (N : ℂ)⁻¹ * bPhase N ((x.val : ℤ) * ((l.val : ℤ) - (k.val : ℤ))) := by
          congr 2; ring
  simp_rw [hterm, ← Finset.mul_sum, sum_bPhase_fin hN l k]
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hkl : k = l
  · subst hkl; simp [hNne]
  · simp [hkl, Ne.symm hkl]

private lemma bDft_mul_conjTranspose {N : ℕ} (hN : 0 < N) :
    bDft N * (bDft N)ᴴ = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, bDft, Matrix.of_apply,
    Matrix.one_apply, star_mul, ← bPhase_neg]
  have hsqrt : ((Real.sqrt (N : ℝ) : ℂ)⁻¹) * star ((Real.sqrt (N : ℝ) : ℂ)⁻¹) = (N : ℂ)⁻¹ := by
    rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg N)]
    simp
  have hterm : ∀ k : Fin N,
      ((Real.sqrt (N : ℝ) : ℂ)⁻¹) * bPhase N ((a.val : ℤ) * (k.val : ℤ)) *
        (bPhase N (-((b.val : ℤ) * (k.val : ℤ))) * star ((Real.sqrt (N : ℝ) : ℂ)⁻¹)) =
      (N : ℂ)⁻¹ * bPhase N ((k.val : ℤ) * ((a.val : ℤ) - (b.val : ℤ))) := fun k => by
    calc ((Real.sqrt (N : ℝ) : ℂ)⁻¹) * bPhase N ((a.val : ℤ) * (k.val : ℤ)) *
          (bPhase N (-((b.val : ℤ) * (k.val : ℤ))) * star ((Real.sqrt (N : ℝ) : ℂ)⁻¹))
        = (((Real.sqrt (N : ℝ) : ℂ)⁻¹) * star ((Real.sqrt (N : ℝ) : ℂ)⁻¹)) *
          (bPhase N ((a.val : ℤ) * (k.val : ℤ)) * bPhase N (-((b.val : ℤ) * (k.val : ℤ)))) := by
          ring
      _ = (N : ℂ)⁻¹ * bPhase N ((a.val : ℤ) * (k.val : ℤ) + -((b.val : ℤ) * (k.val : ℤ))) := by
          rw [hsqrt, ← bPhase_add]
      _ = (N : ℂ)⁻¹ * bPhase N ((k.val : ℤ) * ((a.val : ℤ) - (b.val : ℤ))) := by
          congr 2; ring
  simp_rw [hterm, ← Finset.mul_sum, sum_bPhase_fin hN a b]
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hab : a = b
  · subst hab; simp [hNne]
  · simp [hab]

open Classical in
private lemma ringAdj_sum_bDft {N : ℕ} (hN : 3 ≤ N) (x k : Fin N) :
    ∑ y : Fin N, (if ringAdj N x y then (1 : ℂ) else 0) * bDft N y k =
      bDft N x k * (bCos1D N k : ℂ) := by
  let x_next : Fin N := ⟨(x.val + 1) % N, Nat.mod_lt _ (by omega)⟩
  let x_prev : Fin N := ⟨(x.val + N - 1) % N, Nat.mod_lt _ (by omega)⟩
  have hprev_succ : (x_prev.val + 1) % N = x.val := by
    have hx := x.isLt
    by_cases hx0 : x.val = 0
    · have hp : x_prev.val = N - 1 := by
        simp [x_prev, hx0, Nat.mod_eq_of_lt (by omega : N - 1 < N)]
      rw [hp, show N - 1 + 1 = N by omega, Nat.mod_self, hx0]
    · have hp : x_prev.val = x.val - 1 := by
        simp only [x_prev, show x.val + N - 1 = (x.val - 1) + N by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : x.val - 1 < N)]
      rw [hp, show x.val - 1 + 1 = x.val by omega, Nat.mod_eq_of_lt hx]
  have hne_np : x_next ≠ x_prev := by
    intro heq
    have hv := congrArg Fin.val heq
    simp only [x_next, x_prev] at hv
    have hx := x.isLt
    by_cases hx0 : x.val = 0
    · rw [hx0] at hv
      have h1 : (0 + 1) % N = 1 := Nat.mod_eq_of_lt (by omega : 0 + 1 < N)
      have h2 : (0 + N - 1) % N = N - 1 := by
        rw [zero_add]; exact Nat.mod_eq_of_lt (by omega : N - 1 < N)
      rw [h1, h2] at hv; omega
    · by_cases hxN : x.val + 1 = N
      · have h1 : (x.val + 1) % N = 0 := by rw [hxN, Nat.mod_self]
        have h2 : (x.val + N - 1) % N = x.val - 1 := by
          rw [show x.val + N - 1 = (x.val - 1) + N by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : x.val - 1 < N)]
        rw [h1, h2] at hv; omega
      · have h1 : (x.val + 1) % N = x.val + 1 := Nat.mod_eq_of_lt (by omega : x.val + 1 < N)
        have h2 : (x.val + N - 1) % N = x.val - 1 := by
          rw [show x.val + N - 1 = (x.val - 1) + N by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : x.val - 1 < N)]
        rw [h1, h2] at hv; omega
  have hsum_two : ∑ y : Fin N, (if ringAdj N x y then (1 : ℂ) else 0) * bDft N y k =
      bDft N x_next k + bDft N x_prev k := by
    have hfilt : ∑ y : Fin N, (if ringAdj N x y then (1 : ℂ) else 0) * bDft N y k =
        ∑ y ∈ ({x_next, x_prev} : Finset (Fin N)),
          (if ringAdj N x y then (1 : ℂ) else 0) * bDft N y k := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
      have hny : ¬ ringAdj N x y := by
        intro hadj
        have hor := (ringAdj_iff_next_or_prev (by omega) x y).mp hadj
        apply hy
        rw [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.ext_iff]
        rcases hor with h1 | h2
        · exact Or.inl h1
        · right
          have hx := x.isLt
          have hy' := y.isLt
          by_cases hyN : y.val + 1 < N
          · rw [Nat.mod_eq_of_lt hyN] at h2
            have hm : (x.val + N - 1) % N = x.val - 1 := by
              rw [show x.val + N - 1 = (x.val - 1) + N by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
            simp only [x_prev, hm]; omega
          · have hy1 : y.val + 1 = N := by omega
            rw [hy1, Nat.mod_self] at h2
            have hm : (x.val + N - 1) % N = N - 1 := by
              rw [h2, zero_add, Nat.mod_eq_of_lt (by omega)]
            simp only [x_prev, hm]; omega
      simp [hny]
    rw [hfilt, Finset.sum_pair hne_np]
    have h1 : ringAdj N x x_next := (ringAdj_iff_next_or_prev (by omega) x x_next).mpr (Or.inl rfl)
    have h2 : ringAdj N x x_prev :=
      (ringAdj_iff_next_or_prev (by omega) x x_prev).mpr (Or.inr hprev_succ.symm)
    simp [h1, h2]
  rw [hsum_two]
  have hphase_next : bPhase N ((x_next.val : ℤ) * (k.val : ℤ)) =
      bPhase N ((x.val : ℤ) * (k.val : ℤ)) * bPhase N (k.val : ℤ) := by
    have hx := x.isLt
    by_cases hxN : x.val + 1 < N
    · have hv : x_next.val = x.val + 1 := Nat.mod_eq_of_lt hxN
      rw [hv, ← bPhase_add]
      congr 1; push_cast; ring
    · have hv : x_next.val = 0 := by
        have : x.val + 1 = N := by omega
        simp [x_next, this]
      rw [hv, ← bPhase_add]
      have harg : (x.val : ℤ) * (k.val : ℤ) + (k.val : ℤ) =
          0 + (k.val : ℤ) * (N : ℤ) := by
        have : (x.val : ℤ) + 1 = (N : ℤ) := by omega
        linarith [show ((x.val : ℤ) + 1) * (k.val : ℤ) = (N : ℤ) * (k.val : ℤ) by rw [this]]
      rw [harg, bPhase_add_mul_period (by omega)]
      simp
  have hphase_prev : bPhase N ((x_prev.val : ℤ) * (k.val : ℤ)) =
      bPhase N ((x.val : ℤ) * (k.val : ℤ)) * bPhase N (-(k.val : ℤ)) := by
    have hx := x.isLt
    by_cases hx0 : x.val = 0
    · have hv : x_prev.val = N - 1 := by
        simp [x_prev, hx0, Nat.mod_eq_of_lt (by omega : N - 1 < N)]
      rw [hv, hx0, ← bPhase_add]
      have harg : ((N - 1 : ℕ) : ℤ) * (k.val : ℤ) =
          ((0 : ℕ) : ℤ) * (k.val : ℤ) + -(k.val : ℤ) + (k.val : ℤ) * (N : ℤ) := by
        have : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by omega
        rw [this]; ring
      rw [harg, bPhase_add_mul_period (by omega)]
    · have hv : x_prev.val = x.val - 1 := by
        have : x.val + N - 1 = (x.val - 1) + N := by omega
        simp only [x_prev, this, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : x.val - 1 < N)]
      rw [hv, ← bPhase_add]
      congr 1
      have : ((x.val - 1 : ℕ) : ℤ) = (x.val : ℤ) - 1 := by omega
      rw [this]; ring
  have hcos : bPhase N (k.val : ℤ) + bPhase N (-(k.val : ℤ)) = (bCos1D N k : ℂ) := by
    rw [bPhase_neg, Complex.star_def]
    apply Complex.ext
    · simp only [bPhase, bCos1D, Complex.add_re, Complex.conj_re, Complex.exp_ofReal_mul_I_re,
        Complex.ofReal_re, Int.cast_natCast]
      ring
    · simp only [bPhase, bCos1D, Complex.add_im, Complex.conj_im, Complex.exp_ofReal_mul_I_im,
        Complex.ofReal_im, Int.cast_natCast]
      ring
  simp only [bDft, Matrix.of_apply, hphase_next, hphase_prev]
  calc ((Real.sqrt (N : ℝ) : ℂ)⁻¹) *
        (bPhase N ((x.val : ℤ) * (k.val : ℤ)) * bPhase N (k.val : ℤ)) +
      ((Real.sqrt (N : ℝ) : ℂ)⁻¹) *
        (bPhase N ((x.val : ℤ) * (k.val : ℤ)) * bPhase N (-(k.val : ℤ)))
      = ((Real.sqrt (N : ℝ) : ℂ)⁻¹) * bPhase N ((x.val : ℤ) * (k.val : ℤ)) *
          (bPhase N (k.val : ℤ) + bPhase N (-(k.val : ℤ))) := by ring
    _ = ((Real.sqrt (N : ℝ) : ℂ)⁻¹) * bPhase N ((x.val : ℤ) * (k.val : ℤ)) * (bCos1D N k : ℂ) := by
        rw [hcos]

private def bDft2D (L : ℕ) :
    Matrix (Fin (2 * L + 2) × Fin (2 * L + 2)) (Fin (2 * L + 2) × Fin (2 * L + 2)) ℂ :=
  Matrix.of fun x k => bDft (2 * L + 2) x.1 k.1 * bDft (2 * L + 2) x.2 k.2

private def bDft3D (L : ℕ) : Matrix (BundleSite3D L) (BundleSite3D L) ℂ :=
  Matrix.of fun p k =>
    bDft (2 * L + 2) p.1 k.1 * bDft (2 * L + 2) p.2.1 k.2.1 * bDft (4 * L + 2) p.2.2 k.2.2

private def bDisp3D (L : ℕ) (t_perp : ℝ) (k : BundleSite3D L) : ℝ :=
  -(bCos1D (4 * L + 2) k.2.2) - t_perp * bCos1D (2 * L + 2) k.1 -
    t_perp * bCos1D (2 * L + 2) k.2.1

private lemma bDft2D_conjTranspose_mul (L : ℕ) :
    (bDft2D L)ᴴ * bDft2D L = 1 := by
  ext k l
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have h1 := congrFun₂ (bDft_conjTranspose_mul (by omega : 0 < 2 * L + 2)) k.1 l.1
  have h2 := congrFun₂ (bDft_conjTranspose_mul (by omega : 0 < 2 * L + 2)) k.2 l.2
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h1 h2
  have hsplit : (∑ x₁ : Fin (2 * L + 2), ∑ x₂ : Fin (2 * L + 2),
      (bDft2D L)ᴴ k (x₁, x₂) * bDft2D L (x₁, x₂) l) =
      (∑ x₁ : Fin (2 * L + 2), star (bDft (2 * L + 2) x₁ k.1) * bDft (2 * L + 2) x₁ l.1) *
      (∑ x₂ : Fin (2 * L + 2), star (bDft (2 * L + 2) x₂ k.2) * bDft (2 * L + 2) x₂ l.2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    simp only [Matrix.conjTranspose_apply, bDft2D, Matrix.of_apply, star_mul']
    ring
  rw [hsplit, h1, h2, Matrix.one_apply]
  by_cases hk1 : k.1 = l.1 <;> by_cases hk2 : k.2 = l.2
  · rw [ite_eq_left hk1, ite_eq_left hk2, ite_eq_left (Prod.ext hk1 hk2), mul_one]
  · rw [ite_eq_left hk1, ite_eq_right hk2, ite_eq_right (fun h => hk2 (congrArg Prod.snd h)), mul_zero]
  · rw [ite_eq_right hk1, ite_eq_left hk2, ite_eq_right (fun h => hk1 (congrArg Prod.fst h)), zero_mul]
  · rw [ite_eq_right hk1, ite_eq_right hk2, ite_eq_right (fun h => hk1 (congrArg Prod.fst h)), mul_zero]

private lemma bDft2D_mul_conjTranspose (L : ℕ) :
    bDft2D L * (bDft2D L)ᴴ = 1 := by
  ext x y
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have h1 := congrFun₂ (bDft_mul_conjTranspose (by omega : 0 < 2 * L + 2)) x.1 y.1
  have h2 := congrFun₂ (bDft_mul_conjTranspose (by omega : 0 < 2 * L + 2)) x.2 y.2
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h1 h2
  have hsplit : (∑ k₁ : Fin (2 * L + 2), ∑ k₂ : Fin (2 * L + 2),
      bDft2D L x (k₁, k₂) * (bDft2D L)ᴴ (k₁, k₂) y) =
      (∑ k₁ : Fin (2 * L + 2), bDft (2 * L + 2) x.1 k₁ * star (bDft (2 * L + 2) y.1 k₁)) *
      (∑ k₂ : Fin (2 * L + 2), bDft (2 * L + 2) x.2 k₂ * star (bDft (2 * L + 2) y.2 k₂)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    simp only [Matrix.conjTranspose_apply, bDft2D, Matrix.of_apply, star_mul']
    ring
  rw [hsplit, h1, h2, Matrix.one_apply]
  by_cases hx1 : x.1 = y.1 <;> by_cases hx2 : x.2 = y.2
  · rw [ite_eq_left hx1, ite_eq_left hx2, ite_eq_left (Prod.ext hx1 hx2), mul_one]
  · rw [ite_eq_left hx1, ite_eq_right hx2, ite_eq_right (fun h => hx2 (congrArg Prod.snd h)), mul_zero]
  · rw [ite_eq_right hx1, ite_eq_left hx2, ite_eq_right (fun h => hx1 (congrArg Prod.fst h)), zero_mul]
  · rw [ite_eq_right hx1, ite_eq_right hx2, ite_eq_right (fun h => hx1 (congrArg Prod.fst h)), mul_zero]

private lemma bDft3D_conjTranspose_mul (L : ℕ) :
    (bDft3D L)ᴴ * bDft3D L = 1 := by
  ext k l
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have h1 := congrFun₂ (bDft_conjTranspose_mul (by omega : 0 < 2 * L + 2)) k.1 l.1
  have h2 := congrFun₂ (bDft_conjTranspose_mul (by omega : 0 < 2 * L + 2)) k.2.1 l.2.1
  have h3 := congrFun₂ (bDft_conjTranspose_mul (by omega : 0 < 4 * L + 2)) k.2.2 l.2.2
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h1 h2 h3
  have hsplit : (∑ x₁ : Fin (2 * L + 2), ∑ x₂ : Fin (2 * L + 2), ∑ x₃ : Fin (4 * L + 2),
      (bDft3D L)ᴴ k (x₁, x₂, x₃) * bDft3D L (x₁, x₂, x₃) l) =
      (∑ x₁ : Fin (2 * L + 2), star (bDft (2 * L + 2) x₁ k.1) * bDft (2 * L + 2) x₁ l.1) *
      (∑ x₂ : Fin (2 * L + 2), star (bDft (2 * L + 2) x₂ k.2.1) * bDft (2 * L + 2) x₂ l.2.1) *
      (∑ x₃ : Fin (4 * L + 2), star (bDft (4 * L + 2) x₃ k.2.2) * bDft (4 * L + 2) x₃ l.2.2) := by
    rw [mul_assoc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₃ _ => ?_
    simp only [Matrix.conjTranspose_apply, bDft3D, Matrix.of_apply, star_mul']
    ring
  rw [hsplit, h1, h2, h3, Matrix.one_apply]
  by_cases hk1 : k.1 = l.1 <;> by_cases hk2 : k.2.1 = l.2.1 <;> by_cases hk3 : k.2.2 = l.2.2
  · rw [ite_eq_left hk1, ite_eq_left hk2, ite_eq_left hk3,
      ite_eq_left (Prod.ext hk1 (Prod.ext hk2 hk3)), mul_one, mul_one]
  all_goals
    have hkl : k ≠ l := by intro h; subst h; simp_all
    rw [ite_eq_right hkl]
    first | rw [ite_eq_right hk1, zero_mul, zero_mul]
          | rw [ite_eq_right hk2, mul_zero, zero_mul]
          | rw [ite_eq_right hk3, mul_zero]

private lemma bDft3D_mul_conjTranspose (L : ℕ) :
    bDft3D L * (bDft3D L)ᴴ = 1 := by
  ext p q
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have h1 := congrFun₂ (bDft_mul_conjTranspose (by omega : 0 < 2 * L + 2)) p.1 q.1
  have h2 := congrFun₂ (bDft_mul_conjTranspose (by omega : 0 < 2 * L + 2)) p.2.1 q.2.1
  have h3 := congrFun₂ (bDft_mul_conjTranspose (by omega : 0 < 4 * L + 2)) p.2.2 q.2.2
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h1 h2 h3
  have hsplit : (∑ k₁ : Fin (2 * L + 2), ∑ k₂ : Fin (2 * L + 2), ∑ k₃ : Fin (4 * L + 2),
      bDft3D L p (k₁, k₂, k₃) * (bDft3D L)ᴴ (k₁, k₂, k₃) q) =
      (∑ k₁ : Fin (2 * L + 2), bDft (2 * L + 2) p.1 k₁ * star (bDft (2 * L + 2) q.1 k₁)) *
      (∑ k₂ : Fin (2 * L + 2), bDft (2 * L + 2) p.2.1 k₂ * star (bDft (2 * L + 2) q.2.1 k₂)) *
      (∑ k₃ : Fin (4 * L + 2), bDft (4 * L + 2) p.2.2 k₃ * star (bDft (4 * L + 2) q.2.2 k₃)) := by
    rw [mul_assoc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₃ _ => ?_
    simp only [Matrix.conjTranspose_apply, bDft3D, Matrix.of_apply, star_mul']
    ring
  rw [hsplit, h1, h2, h3, Matrix.one_apply]
  by_cases hp1 : p.1 = q.1 <;> by_cases hp2 : p.2.1 = q.2.1 <;> by_cases hp3 : p.2.2 = q.2.2
  · rw [ite_eq_left hp1, ite_eq_left hp2, ite_eq_left hp3,
      ite_eq_left (Prod.ext hp1 (Prod.ext hp2 hp3)), mul_one, mul_one]
  all_goals
    have hpq : p ≠ q := by intro h; subst h; simp_all
    rw [ite_eq_right hpq]
    first | rw [ite_eq_right hp1, zero_mul, zero_mul]
          | rw [ite_eq_right hp2, mul_zero, zero_mul]
          | rw [ite_eq_right hp3, mul_zero]

private lemma weaklyCoupledBundle3DHam_mul_bDft3D (L : ℕ) (hL : 1 ≤ L) (t_perp : ℝ) :
    weaklyCoupledBundle3DHam L t_perp * bDft3D L =
      bDft3D L * Matrix.diagonal fun k => (bDisp3D L t_perp k : ℂ) := by
  classical
  ext p k
  rw [Matrix.mul_diagonal, Matrix.mul_apply]
  have hsplit : ∑ q : BundleSite3D L, weaklyCoupledBundle3DHam L t_perp p q * bDft3D L q k =
      (∑ q : BundleSite3D L, gaplessBundle3DHam L p q * bDft3D L q k) +
      (∑ q : BundleSite3D L,
        (if ringAdj (2 * L + 2) p.1 q.1 ∧ p.2.1 = q.2.1 ∧ p.2.2 = q.2.2 then (-t_perp : ℂ) else 0) *
          bDft3D L q k) +
      (∑ q : BundleSite3D L,
        (if p.1 = q.1 ∧ ringAdj (2 * L + 2) p.2.1 q.2.1 ∧ p.2.2 = q.2.2 then (-t_perp : ℂ) else 0) *
          bDft3D L q k) := by
    simp only [weaklyCoupledBundle3DHam, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
  have hT1 : ∑ q : BundleSite3D L, gaplessBundle3DHam L p q * bDft3D L q k =
      bDft3D L p k * (-(bCos1D (4 * L + 2) k.2.2) : ℂ) := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single p.1]
    · rw [Finset.sum_eq_single p.2.1]
      · have hring := ringAdj_sum_bDft (by omega : 3 ≤ 4 * L + 2) p.2.2 k.2.2
        have hstep : ∑ q₃ : Fin (4 * L + 2),
            gaplessBundle3DHam L p (p.1, p.2.1, q₃) * bDft3D L (p.1, p.2.1, q₃) k =
            (-(bDft (2 * L + 2) p.1 k.1 * bDft (2 * L + 2) p.2.1 k.2.1)) *
              ∑ q₃ : Fin (4 * L + 2),
                (if ringAdj (4 * L + 2) p.2.2 q₃ then (1 : ℂ) else 0) * bDft (4 * L + 2) q₃ k.2.2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q₃ _ => ?_
          simp only [gaplessBundle3DHam, gaplessRingHam, bDft3D, Matrix.of_apply, and_self, ite_true]
          split_ifs <;> ring
        rw [hstep, hring]
        simp only [bDft3D, Matrix.of_apply]
        ring
      · intro q₂ _ hne
        refine Finset.sum_eq_zero fun q₃ _ => ?_
        simp [gaplessBundle3DHam, hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro q₁ _ hne
      refine Finset.sum_eq_zero fun q₂ _ => Finset.sum_eq_zero fun q₃ _ => ?_
      simp [gaplessBundle3DHam, hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hT2 : ∑ q : BundleSite3D L,
      (if ringAdj (2 * L + 2) p.1 q.1 ∧ p.2.1 = q.2.1 ∧ p.2.2 = q.2.2 then (-t_perp : ℂ) else 0) *
        bDft3D L q k =
      bDft3D L p k * (-(t_perp : ℂ) * (bCos1D (2 * L + 2) k.1 : ℂ)) := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hinner : ∀ q₁ : Fin (2 * L + 2),
        ∑ q₂ : Fin (2 * L + 2), ∑ q₃ : Fin (4 * L + 2),
          (if ringAdj (2 * L + 2) p.1 q₁ ∧ p.2.1 = q₂ ∧ p.2.2 = q₃ then (-t_perp : ℂ) else 0) *
            bDft3D L (q₁, q₂, q₃) k =
        (-(t_perp : ℂ) * (bDft (2 * L + 2) p.2.1 k.2.1 * bDft (4 * L + 2) p.2.2 k.2.2)) *
          ((if ringAdj (2 * L + 2) p.1 q₁ then (1 : ℂ) else 0) * bDft (2 * L + 2) q₁ k.1) := fun q₁ => by
      rw [Finset.sum_eq_single p.2.1]
      · rw [Finset.sum_eq_single p.2.2]
        · simp only [bDft3D, Matrix.of_apply, and_true]
          split_ifs <;> ring
        · intro q₃ _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro q₂ _ hne
        refine Finset.sum_eq_zero fun q₃ _ => ?_
        simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner, ← Finset.mul_sum, ringAdj_sum_bDft (by omega : 3 ≤ 2 * L + 2) p.1 k.1]
    simp only [bDft3D, Matrix.of_apply]
    ring
  have hT3 : ∑ q : BundleSite3D L,
      (if p.1 = q.1 ∧ ringAdj (2 * L + 2) p.2.1 q.2.1 ∧ p.2.2 = q.2.2 then (-t_perp : ℂ) else 0) *
        bDft3D L q k =
      bDft3D L p k * (-(t_perp : ℂ) * (bCos1D (2 * L + 2) k.2.1 : ℂ)) := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single p.1]
    · have hstep : ∑ q₂ : Fin (2 * L + 2), ∑ q₃ : Fin (4 * L + 2),
          (if p.1 = p.1 ∧ ringAdj (2 * L + 2) p.2.1 q₂ ∧ p.2.2 = q₃ then (-t_perp : ℂ) else 0) *
            bDft3D L (p.1, q₂, q₃) k =
          ∑ q₂ : Fin (2 * L + 2),
            (-(t_perp : ℂ) * (bDft (2 * L + 2) p.1 k.1 * bDft (4 * L + 2) p.2.2 k.2.2)) *
              ((if ringAdj (2 * L + 2) p.2.1 q₂ then (1 : ℂ) else 0) * bDft (2 * L + 2) q₂ k.2.1) := by
        refine Finset.sum_congr rfl fun q₂ _ => ?_
        rw [Finset.sum_eq_single p.2.2]
        · simp only [bDft3D, Matrix.of_apply, true_and, and_true]
          split_ifs <;> ring
        · intro q₃ _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hgoal : (∑ q₂ : Fin (2 * L + 2), ∑ q₃ : Fin (4 * L + 2),
          (if p.1 = p.1 ∧ ringAdj (2 * L + 2) p.2.1 q₂ ∧ p.2.2 = q₃ then (-t_perp : ℂ) else 0) *
            bDft3D L (p.1, q₂, q₃) k) =
          bDft3D L p k * (-(t_perp : ℂ) * (bCos1D (2 * L + 2) k.2.1 : ℂ)) := by
        rw [hstep, ← Finset.mul_sum, ringAdj_sum_bDft (by omega : 3 ≤ 2 * L + 2) p.2.1 k.2.1]
        simp only [bDft3D, Matrix.of_apply]
        ring
      exact hgoal
    · intro q₁ _ hne
      refine Finset.sum_eq_zero fun q₂ _ => Finset.sum_eq_zero fun q₃ _ => ?_
      simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsplit, hT1, hT2, hT3]
  simp only [bDisp3D, Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_mul]
  ring

private lemma sin_le_self_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x := by
  let f : ℝ → ℝ := fun t => t - Real.sin t
  have hmono : Monotone f := by
    apply monotone_of_deriv_nonneg
    · exact differentiable_id.sub Real.differentiable_sin
    · intro t
      have hd : HasDerivAt f (1 - Real.cos t) t :=
        (hasDerivAt_id t).sub (Real.hasDerivAt_sin t)
      rw [hd.deriv]
      linarith [Real.cos_le_one t]
  have h0 : f 0 ≤ f x := hmono hx
  simp only [f, Real.sin_zero, sub_zero] at h0
  linarith

private lemma ofLp_toEuclideanLin {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℂ) (x : EuclideanSpace ℂ κ) :
    (Matrix.toEuclideanLin M x).ofLp = M *ᵥ x.ofLp := rfl

private lemma exists_eigenvalue_of_eigenvector {V : Type*} [Fintype V] [DecidableEq V]
    {H : Matrix V V ℂ} (hH : H.IsHermitian) (v : EuclideanSpace ℂ V) (lam : ℝ)
    (hv_ne : v ≠ 0) (hHv : Matrix.toEuclideanLin H v = (lam : ℂ) • v) :
    ∃ i : V, hH.eigenvalues i = lam := by
  by_contra hnone
  push Not at hnone
  set b := hH.eigenvectorBasis
  have hHh : Hᴴ = H := hH
  have hto_b : ∀ i : V, Matrix.toEuclideanLin H (b i) = (hH.eigenvalues i : ℂ) • b i := fun i => by
    apply WithLp.ofLp_injective
    have hmv := hH.mulVec_eigenvectorBasis i
    ext j
    have hj := congrFun hmv j
    simpa only [ofLp_toEuclideanLin, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      Complex.real_smul, b] using hj
  have hadj : ∀ (x y : EuclideanSpace ℂ V),
      inner ℂ (Matrix.toEuclideanLin Hᴴ x) y = inner ℂ x (Matrix.toEuclideanLin H y) := fun x y => by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, ofLp_toEuclideanLin, dotProduct,
      Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply, star_sum, star_mul',
      star_star, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hc0 : ∀ i : V, inner ℂ (b i) v = 0 := fun i => by
    have h1 : inner ℂ (b i) (Matrix.toEuclideanLin H v) = (lam : ℂ) * inner ℂ (b i) v := by
      rw [hHv, inner_smul_right]
    have h2 : inner ℂ (b i) (Matrix.toEuclideanLin H v) =
        (hH.eigenvalues i : ℂ) * inner ℂ (b i) v := by
      rw [← hadj (b i) v, hHh, hto_b i, inner_smul_left, Complex.conj_ofReal]
    have hEq : (hH.eigenvalues i : ℂ) * inner ℂ (b i) v = (lam : ℂ) * inner ℂ (b i) v :=
      h2.symm.trans h1
    have hdiff : ((hH.eigenvalues i : ℂ) - (lam : ℂ)) * inner ℂ (b i) v = 0 := by
      linear_combination hEq
    have hne : (hH.eigenvalues i : ℂ) - (lam : ℂ) ≠ 0 := by
      intro h0
      apply hnone i
      exact_mod_cast sub_eq_zero.mp h0
    exact (mul_eq_zero.mp hdiff).resolve_left hne
  have hv_zero : v = 0 := by
    rw [← b.sum_repr' v]
    exact Finset.sum_eq_zero fun i _ => by rw [hc0 i, zero_smul]
  exact hv_ne hv_zero

theorem weaklyCoupledBundle3DHam_local_translation_invariant_gapless (t_perp : ℝ) :
    (t_perp = 0 → ∀ L : ℕ, weaklyCoupledBundle3DHam L t_perp = gaplessBundle3DHam L) ∧
    (∀ L : ℕ, (weaklyCoupledBundle3DHam L t_perp).IsHermitian) ∧
    (∀ (L : ℕ) (s p q : BundleSite3D L),
      weaklyCoupledBundle3DHam L t_perp (bundleTorusShift3D L s p) (bundleTorusShift3D L s q) =
        weaklyCoupledBundle3DHam L t_perp p q) ∧
    (∀ (L : ℕ) (p q : BundleSite3D L),
      (1 : ℝ) < (bundleTorusDist3D L).dist p q → weaklyCoupledBundle3DHam L t_perp p q = 0) ∧
    (∀ (L : ℕ) (p : BundleSite3D L),
      ∑ q ∈ Finset.univ.erase p, ‖weaklyCoupledBundle3DHam L t_perp p q‖ ≤ 2 + 4 * |t_perp|) ∧
    (∀ ε : ℝ, 0 < ε →
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
        ∃ i : BundleSite3D L,
          |(weaklyCoupledBundle3DHam_isHermitian L t_perp).eigenvalues i| < ε) := by
  refine ⟨fun ht L => ht ▸ weaklyCoupledBundle3DHam_zero L,
    fun L => weaklyCoupledBundle3DHam_isHermitian L t_perp,
    fun L s p q => weaklyCoupledBundle3DHam_translation_invariant L t_perp s p q,
    ?_, ?_, ?_⟩
  · classical
    intro L p q hdist
    simp only [weaklyCoupledBundle3DHam, gaplessBundle3DHam, gaplessRingHam, Matrix.of_apply]
    have hd1 : ¬ (p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ ringAdj (4 * L + 2) p.2.2 q.2.2) := by
      rintro ⟨h1, h2, h3⟩
      simp only [bundleTorusDist3D, h1, h2, (ringDist _).self_eq_zero, zero_add] at hdist
      unfold ringAdj at h3
      linarith
    have hd2 : ¬ (ringAdj (2 * L + 2) p.1 q.1 ∧ p.2.1 = q.2.1 ∧ p.2.2 = q.2.2) := by
      rintro ⟨h1, h2, h3⟩
      simp only [bundleTorusDist3D, h2, h3, (ringDist _).self_eq_zero, add_zero] at hdist
      unfold ringAdj at h1
      linarith
    have hd3 : ¬ (p.1 = q.1 ∧ ringAdj (2 * L + 2) p.2.1 q.2.1 ∧ p.2.2 = q.2.2) := by
      rintro ⟨h1, h2, h3⟩
      simp only [bundleTorusDist3D, h1, h3, (ringDist _).self_eq_zero, zero_add, add_zero] at hdist
      unfold ringAdj at h2
      linarith
    have h1z : (if p.1 = q.1 ∧ p.2.1 = q.2.1 then
        (if ringAdj (4 * L + 2) p.2.2 q.2.2 then (-1 : ℂ) else 0) else 0) = 0 := by
      by_cases h12 : p.1 = q.1 ∧ p.2.1 = q.2.1
      · have h3 : ¬ ringAdj (4 * L + 2) p.2.2 q.2.2 := fun hr => hd1 ⟨h12.1, h12.2, hr⟩
        simp [h12, h3]
      · simp [h12]
    rw [h1z, if_neg hd2, if_neg hd3, add_zero, add_zero]
  · classical
    intro L p
    have hle_univ : ∑ q ∈ Finset.univ.erase p, ‖weaklyCoupledBundle3DHam L t_perp p q‖ ≤
        ∑ q : BundleSite3D L, ‖weaklyCoupledBundle3DHam L t_perp p q‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset p Finset.univ)
        fun _ _ _ => norm_nonneg _
    have htri : ∑ q : BundleSite3D L, ‖weaklyCoupledBundle3DHam L t_perp p q‖ ≤
        (∑ q : BundleSite3D L, ‖gaplessBundle3DHam L p q‖) +
        (∑ q : BundleSite3D L,
          ‖if ringAdj (2 * L + 2) p.1 q.1 ∧ p.2.1 = q.2.1 ∧ p.2.2 = q.2.2 then (-t_perp : ℂ) else 0‖) +
        (∑ q : BundleSite3D L,
          ‖if p.1 = q.1 ∧ ringAdj (2 * L + 2) p.2.1 q.2.1 ∧ p.2.2 = q.2.2 then (-t_perp : ℂ) else 0‖) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun q _ => ?_
      simp only [weaklyCoupledBundle3DHam, Matrix.of_apply]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have hS1 : ∑ q : BundleSite3D L, ‖gaplessBundle3DHam L p q‖ ≤ 2 := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single p.1]
      · rw [Finset.sum_eq_single p.2.1]
        · have heq : ∑ q₃ : Fin (4 * L + 2), ‖gaplessBundle3DHam L p (p.1, p.2.1, q₃)‖ =
              ∑ _q₃ ∈ Finset.univ.filter (fun q₃ : Fin (4 * L + 2) => ringAdj (4 * L + 2) p.2.2 q₃),
                (1 : ℝ) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun q₃ _ => ?_
            simp only [gaplessBundle3DHam, gaplessRingHam, Matrix.of_apply, and_self, ite_true]
            split_ifs <;> simp
          rw [heq, Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast ringAdj_card_le_two (by omega : 2 ≤ 4 * L + 2) p.2.2
        · intro q₂ _ hne
          exact Finset.sum_eq_zero fun q₃ _ => by simp [gaplessBundle3DHam, hne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro q₁ _ hne
        exact Finset.sum_eq_zero fun q₂ _ => Finset.sum_eq_zero fun q₃ _ => by
          simp [gaplessBundle3DHam, hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hS2 : ∑ q : BundleSite3D L,
        ‖if ringAdj (2 * L + 2) p.1 q.1 ∧ p.2.1 = q.2.1 ∧ p.2.2 = q.2.2 then (-t_perp : ℂ) else 0‖ ≤
        2 * |t_perp| := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      have hinner : ∀ q₁ : Fin (2 * L + 2),
          ∑ q₂ : Fin (2 * L + 2), ∑ q₃ : Fin (4 * L + 2),
            ‖if ringAdj (2 * L + 2) p.1 q₁ ∧ p.2.1 = q₂ ∧ p.2.2 = q₃ then (-t_perp : ℂ) else 0‖ =
          if ringAdj (2 * L + 2) p.1 q₁ then |t_perp| else 0 := fun q₁ => by
        rw [Finset.sum_eq_single p.2.1]
        · rw [Finset.sum_eq_single p.2.2]
          · split_ifs <;> simp_all
          · intro q₃ _ hne; simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro q₂ _ hne
          exact Finset.sum_eq_zero fun q₃ _ => by simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.univ.filter fun q₁ : Fin (2 * L + 2) => ringAdj (2 * L + 2) p.1 q₁).card : ℝ) ≤ 2 := by
        exact_mod_cast ringAdj_card_le_two (by omega : 2 ≤ 2 * L + 2) p.1
      exact mul_le_mul_of_nonneg_right hcard (abs_nonneg t_perp)
    have hS3 : ∑ q : BundleSite3D L,
        ‖if p.1 = q.1 ∧ ringAdj (2 * L + 2) p.2.1 q.2.1 ∧ p.2.2 = q.2.2 then (-t_perp : ℂ) else 0‖ ≤
        2 * |t_perp| := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single p.1]
      · have hstep : ∑ q₂ : Fin (2 * L + 2), ∑ q₃ : Fin (4 * L + 2),
            ‖if p.1 = p.1 ∧ ringAdj (2 * L + 2) p.2.1 q₂ ∧ p.2.2 = q₃ then (-t_perp : ℂ) else 0‖ =
            ∑ q₂ : Fin (2 * L + 2), if ringAdj (2 * L + 2) p.2.1 q₂ then |t_perp| else 0 := by
          refine Finset.sum_congr rfl fun q₂ _ => ?_
          rw [Finset.sum_eq_single p.2.2]
          · split_ifs <;> simp_all
          · intro q₃ _ hne; simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hgoal : (∑ q₂ : Fin (2 * L + 2), ∑ q₃ : Fin (4 * L + 2),
            ‖if p.1 = p.1 ∧ ringAdj (2 * L + 2) p.2.1 q₂ ∧ p.2.2 = q₃ then (-t_perp : ℂ) else 0‖) ≤
            2 * |t_perp| := by
          rw [hstep, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hcard : ((Finset.univ.filter fun q₂ : Fin (2 * L + 2) =>
              ringAdj (2 * L + 2) p.2.1 q₂).card : ℝ) ≤ 2 := by
            exact_mod_cast ringAdj_card_le_two (by omega : 2 ≤ 2 * L + 2) p.2.1
          exact mul_le_mul_of_nonneg_right hcard (abs_nonneg t_perp)
        exact hgoal
      · intro q₁ _ hne
        exact Finset.sum_eq_zero fun q₂ _ => Finset.sum_eq_zero fun q₃ _ => by simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    linarith
  · intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (Real.pi / (2 * ε))
    refine ⟨max 1 M, le_max_left 1 M, fun L hL => ?_⟩
    have hL1 : 1 ≤ L := le_trans (le_max_left 1 M) hL
    have hML : (M : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr (le_trans (le_max_right 1 M) hL)
    let k₀ : BundleSite3D L := (⟨0, by omega⟩, ⟨L + 1, by omega⟩, ⟨L, by omega⟩)
    let v : EuclideanSpace ℂ (BundleSite3D L) := WithLp.toLp 2 (fun p => bDft3D L p k₀)
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hdiag := congrFun₂ (bDft3D_conjTranspose_mul L) k₀ k₀
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hdiag
      have hzero : ∀ p : BundleSite3D L, bDft3D L p k₀ = 0 := fun p =>
        congrArg (fun u : EuclideanSpace ℂ (BundleSite3D L) => u.ofLp p) hv0
      simp [hzero] at hdiag
    have hHv : Matrix.toEuclideanLin (weaklyCoupledBundle3DHam L t_perp) v =
        (bDisp3D L t_perp k₀ : ℂ) • v := by
      have hHU := weaklyCoupledBundle3DHam_mul_bDft3D L hL1 t_perp
      apply WithLp.ofLp_injective
      ext p
      have hp := congrFun₂ hHU p k₀
      rw [Matrix.mul_diagonal, Matrix.mul_apply, mul_comm (bDft3D L p k₀)] at hp
      simpa only [ofLp_toEuclideanLin, Matrix.mulVec, dotProduct, WithLp.ofLp_smul,
        Pi.smul_apply, smul_eq_mul, v] using hp
    obtain ⟨i, hi⟩ := exists_eigenvalue_of_eigenvector (weaklyCoupledBundle3DHam_isHermitian L t_perp)
      v (bDisp3D L t_perp k₀) hv_ne hHv
    refine ⟨i, ?_⟩
    rw [hi]
    have hcos1 : bCos1D (2 * L + 2) k₀.1 = 2 := by
      simp [bCos1D, k₀]
    have hcos2 : bCos1D (2 * L + 2) k₀.2.1 = -2 := by
      unfold bCos1D
      have harg : 2 * Real.pi * ((k₀.2.1.val : ℝ)) / ((2 * L + 2 : ℕ) : ℝ) = Real.pi := by
        have hne : ((2 * L + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        have hval : ((2 * L + 2 : ℕ) : ℝ) = 2 * ((L : ℝ) + 1) := by push_cast; ring
        have hk : (k₀.2.1.val : ℝ) = (L : ℝ) + 1 := by simp [k₀]
        rw [hk, hval]
        field_simp [hne]
      rw [harg, Real.cos_pi]; ring
    have hNpos : (0 : ℝ) < ((4 * L + 2 : ℕ) : ℝ) := by positivity
    have hangle : 2 * Real.pi * (k₀.2.2.val : ℝ) / ((4 * L + 2 : ℕ) : ℝ) =
        Real.pi / 2 - Real.pi / ((4 * L + 2 : ℕ) : ℝ) := by
      have hNval : ((4 * L + 2 : ℕ) : ℝ) = 4 * (L : ℝ) + 2 := by push_cast; ring
      have hk : (k₀.2.2.val : ℝ) = (L : ℝ) := by simp [k₀]
      rw [hk, hNval]
      have hne : 4 * (L : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hne]; ring
    have hdisp : bDisp3D L t_perp k₀ = -2 * Real.sin (Real.pi / ((4 * L + 2 : ℕ) : ℝ)) := by
      unfold bDisp3D
      rw [hcos1, hcos2]
      unfold bCos1D
      rw [hangle, Real.cos_pi_div_two_sub]
      ring
    have hsin_nonneg : 0 ≤ Real.sin (Real.pi / ((4 * L + 2 : ℕ) : ℝ)) := by
      apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      exact div_le_self Real.pi_pos.le (by exact_mod_cast (by omega : 1 ≤ 4 * L + 2))
    have habs : |bDisp3D L t_perp k₀| = 2 * Real.sin (Real.pi / ((4 * L + 2 : ℕ) : ℝ)) := by
      rw [hdisp, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_nonneg hsin_nonneg]
    have hsin_le : Real.sin (Real.pi / ((4 * L + 2 : ℕ) : ℝ)) ≤
        Real.pi / ((4 * L + 2 : ℕ) : ℝ) := sin_le_self_nonneg (by positivity)
    have hlt_eps : 2 * (Real.pi / ((4 * L + 2 : ℕ) : ℝ)) < ε := by
      have h1 : Real.pi / (2 * ε) < (L : ℝ) := lt_of_lt_of_le hM hML
      have h2 : Real.pi < (L : ℝ) * (2 * ε) := (div_lt_iff₀ (by positivity)).mp h1
      have hNval : ((4 * L + 2 : ℕ) : ℝ) = 4 * (L : ℝ) + 2 := by push_cast; ring
      rw [show 2 * (Real.pi / ((4 * L + 2 : ℕ) : ℝ)) = 2 * Real.pi / ((4 * L + 2 : ℕ) : ℝ) by ring,
        div_lt_iff₀ hNpos, hNval]
      nlinarith
    linarith

private lemma isHermitian_eigenvalues_congr {V : Type*} [Fintype V] [DecidableEq V]
    {A B : Matrix V V ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) (i : V) :
    hA.eigenvalues i = hB.eigenvalues i := by
  subst h
  rfl

private lemma gaplessBundle3DHam_gap_vanishes (ε : ℝ) (hε : 0 < ε) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∃ i : BundleSite3D L, |(gaplessBundle3DHam_isHermitian L).eigenvalues i| < ε := by
  obtain ⟨L₀, hL₀, h⟩ :=
    (weaklyCoupledBundle3DHam_local_translation_invariant_gapless 0).2.2.2.2.2 ε hε
  refine ⟨L₀, hL₀, fun L hL => ?_⟩
  obtain ⟨i, hi⟩ := h L hL
  refine ⟨i, ?_⟩
  rwa [← isHermitian_eigenvalues_congr (weaklyCoupledBundle3DHam_isHermitian L 0)
    (gaplessBundle3DHam_isHermitian L) (weaklyCoupledBundle3DHam_zero L) i]

private lemma ringDistNat_eq_zero_iff {N : ℕ} (a b : Fin N) :
    ringDistNat N a b = 0 ↔ a = b := by
  have ha := a.isLt
  have hb := b.isLt
  rw [Fin.ext_iff]
  unfold ringDistNat natDiff
  split_ifs <;> omega

private lemma bundleTorusAdj3D_iff (L : ℕ) (p q : BundleSite3D L) :
    bundleTorusAdj3D L p q ↔
      (ringAdj (2 * L + 2) p.1 q.1 ∧ p.2.1 = q.2.1 ∧ p.2.2 = q.2.2) ∨
      (p.1 = q.1 ∧ ringAdj (2 * L + 2) p.2.1 q.2.1 ∧ p.2.2 = q.2.2) ∨
      (p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ ringAdj (4 * L + 2) p.2.2 q.2.2) := by
  unfold bundleTorusAdj3D bundleTorusDist3D ringAdj ringDist
  dsimp only
  have hcast : ((ringDistNat (2 * L + 2) p.1 q.1 : ℝ) +
      (ringDistNat (2 * L + 2) p.2.1 q.2.1 : ℝ) +
      (ringDistNat (4 * L + 2) p.2.2 q.2.2 : ℝ) = 1) ↔
      ringDistNat (2 * L + 2) p.1 q.1 +
      ringDistNat (2 * L + 2) p.2.1 q.2.1 +
      ringDistNat (4 * L + 2) p.2.2 q.2.2 = 1 := by
    exact_mod_cast Iff.rfl
  rw [hcast]
  have h1 : (ringDistNat (2 * L + 2) p.1 q.1 : ℝ) = 1 ↔ ringDistNat (2 * L + 2) p.1 q.1 = 1 :=
    Nat.cast_eq_one
  have h2 : (ringDistNat (2 * L + 2) p.2.1 q.2.1 : ℝ) = 1 ↔ ringDistNat (2 * L + 2) p.2.1 q.2.1 = 1 :=
    Nat.cast_eq_one
  have h3 : (ringDistNat (4 * L + 2) p.2.2 q.2.2 : ℝ) = 1 ↔ ringDistNat (4 * L + 2) p.2.2 q.2.2 = 1 :=
    Nat.cast_eq_one
  rw [h1, h2, h3, ← ringDistNat_eq_zero_iff p.1 q.1, ← ringDistNat_eq_zero_iff p.2.1 q.2.1,
    ← ringDistNat_eq_zero_iff p.2.2 q.2.2]
  omega

private lemma mem_innerBoundary_cube_iff (L : ℕ) (hL : 1 ≤ L) (p : BundleSite3D L) :
    p ∈ innerBoundary (bundleTorusAdj3D L) (bundleCube3D L) ↔
      p ∈ bundleCube3D L ∧
        (p.1.val = 0 ∨ p.1.val + 1 = L ∨
         p.2.1.val = 0 ∨ p.2.1.val + 1 = L ∨
         p.2.2.val = 0 ∨ p.2.2.val + 1 = L) := by
  classical
  simp only [innerBoundary, Finset.mem_filter, Finset.mem_compl]
  constructor
  · rintro ⟨hp, q, hq, hadj⟩
    refine ⟨hp, ?_⟩
    simp only [bundleCube3D, ringInterval, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    by_contra hnot
    push Not at hnot
    rcases (bundleTorusAdj3D_iff L p q).mp hadj with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · apply hq
      refine ⟨?_, h2 ▸ hp.2.1, h3 ▸ hp.2.2⟩
      rcases (ringAdj_iff_next_or_prev (by omega) p.1 q.1).mp h1 with hnext | hprev
      · rw [hnext, Nat.mod_eq_of_lt (by omega)]; omega
      · have hqlt := q.1.isLt
        by_cases hqN : q.1.val + 1 < 2 * L + 2
        · rw [Nat.mod_eq_of_lt hqN] at hprev; omega
        · rw [show q.1.val + 1 = 2 * L + 2 by omega, Nat.mod_self] at hprev; omega
    · apply hq
      refine ⟨h1 ▸ hp.1, ?_, h3 ▸ hp.2.2⟩
      rcases (ringAdj_iff_next_or_prev (by omega) p.2.1 q.2.1).mp h2 with hnext | hprev
      · rw [hnext, Nat.mod_eq_of_lt (by omega)]; omega
      · have hqlt := q.2.1.isLt
        by_cases hqN : q.2.1.val + 1 < 2 * L + 2
        · rw [Nat.mod_eq_of_lt hqN] at hprev; omega
        · rw [show q.2.1.val + 1 = 2 * L + 2 by omega, Nat.mod_self] at hprev; omega
    · apply hq
      refine ⟨h1 ▸ hp.1, h2 ▸ hp.2.1, ?_⟩
      rcases (ringAdj_iff_next_or_prev (by omega) p.2.2 q.2.2).mp h3 with hnext | hprev
      · rw [hnext, Nat.mod_eq_of_lt (by omega)]; omega
      · have hqlt := q.2.2.isLt
        by_cases hqN : q.2.2.val + 1 < 4 * L + 2
        · rw [Nat.mod_eq_of_lt hqN] at hprev; omega
        · rw [show q.2.2.val + 1 = 4 * L + 2 by omega, Nat.mod_self] at hprev; omega
  · rintro ⟨hp, hbd⟩
    refine ⟨hp, ?_⟩
    rcases hbd with h1 | h2 | h3 | h4 | h5 | h6
    · refine ⟨(⟨2 * L + 1, by omega⟩, p.2.1, p.2.2), ?_, ?_⟩
      · simp only [bundleCube3D, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · exact (bundleTorusAdj3D_iff L p _).mpr (Or.inl ⟨(ringAdj_iff_next_or_prev (by omega) p.1 _).mpr
          (Or.inr (by rw [h1, show 2 * L + 1 + 1 = 2 * L + 2 by omega, Nat.mod_self])), rfl, rfl⟩)
    · refine ⟨(⟨L, by omega⟩, p.2.1, p.2.2), ?_, ?_⟩
      · simp only [bundleCube3D, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · exact (bundleTorusAdj3D_iff L p _).mpr (Or.inl ⟨(ringAdj_iff_next_or_prev (by omega) p.1 _).mpr
          (Or.inl (by rw [h2, Nat.mod_eq_of_lt (by omega)])), rfl, rfl⟩)
    · refine ⟨(p.1, ⟨2 * L + 1, by omega⟩, p.2.2), ?_, ?_⟩
      · simp only [bundleCube3D, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · exact (bundleTorusAdj3D_iff L p _).mpr (Or.inr (Or.inl ⟨rfl,
          (ringAdj_iff_next_or_prev (by omega) p.2.1 _).mpr
            (Or.inr (by rw [h3, show 2 * L + 1 + 1 = 2 * L + 2 by omega, Nat.mod_self])), rfl⟩))
    · refine ⟨(p.1, ⟨L, by omega⟩, p.2.2), ?_, ?_⟩
      · simp only [bundleCube3D, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · exact (bundleTorusAdj3D_iff L p _).mpr (Or.inr (Or.inl ⟨rfl,
          (ringAdj_iff_next_or_prev (by omega) p.2.1 _).mpr
            (Or.inl (by rw [h4, Nat.mod_eq_of_lt (by omega)])), rfl⟩))
    · refine ⟨(p.1, p.2.1, ⟨4 * L + 1, by omega⟩), ?_, ?_⟩
      · simp only [bundleCube3D, ringInterval, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · exact (bundleTorusAdj3D_iff L p _).mpr (Or.inr (Or.inr ⟨rfl, rfl,
          (ringAdj_iff_next_or_prev (by omega) p.2.2 _).mpr
            (Or.inr (by rw [h5, show 4 * L + 1 + 1 = 4 * L + 2 by omega, Nat.mod_self]))⟩))
    · refine ⟨(p.1, p.2.1, ⟨L, by omega⟩), ?_, ?_⟩
      · simp only [bundleCube3D, ringInterval, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · exact (bundleTorusAdj3D_iff L p _).mpr (Or.inr (Or.inr ⟨rfl, rfl,
          (ringAdj_iff_next_or_prev (by omega) p.2.2 _).mpr
            (Or.inl (by rw [h6, Nat.mod_eq_of_lt (by omega)]))⟩))

private lemma mem_innerBoundary_slab_iff (L : ℕ) (hL : 1 ≤ L) (p : BundleSite3D L) :
    p ∈ innerBoundary (bundleTorusAdj3D L) (bundleSlab3D L) ↔
      p.2.2.val = 0 ∨ p.2.2.val + 1 = L := by
  classical
  simp only [innerBoundary, Finset.mem_filter, Finset.mem_compl, bundleSlab3D, ringInterval,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hp, q, hq, hadj⟩
    by_contra hnot
    push Not at hnot
    rcases (bundleTorusAdj3D_iff L p q).mp hadj with ⟨_, _, h3⟩ | ⟨_, _, h3⟩ | ⟨_, _, h3⟩
    · exact hq (h3 ▸ hp)
    · exact hq (h3 ▸ hp)
    · apply hq
      rcases (ringAdj_iff_next_or_prev (by omega) p.2.2 q.2.2).mp h3 with hnext | hprev
      · rw [hnext, Nat.mod_eq_of_lt (by omega)]; omega
      · have hqlt := q.2.2.isLt
        by_cases hqN : q.2.2.val + 1 < 4 * L + 2
        · rw [Nat.mod_eq_of_lt hqN] at hprev; omega
        · rw [show q.2.2.val + 1 = 4 * L + 2 by omega, Nat.mod_self] at hprev; omega
  · intro hbd
    refine ⟨by omega, ?_⟩
    rcases hbd with h0 | h1
    · refine ⟨(p.1, p.2.1, ⟨4 * L + 1, by omega⟩), by dsimp only; omega, ?_⟩
      exact (bundleTorusAdj3D_iff L p _).mpr (Or.inr (Or.inr ⟨rfl, rfl,
        (ringAdj_iff_next_or_prev (by omega) p.2.2 _).mpr
          (Or.inr (by rw [h0, show 4 * L + 1 + 1 = 4 * L + 2 by omega, Nat.mod_self]))⟩))
    · refine ⟨(p.1, p.2.1, ⟨L, by omega⟩), by dsimp only; omega, ?_⟩
      exact (bundleTorusAdj3D_iff L p _).mpr (Or.inr (Or.inr ⟨rfl, rfl,
        (ringAdj_iff_next_or_prev (by omega) p.2.2 _).mpr
          (Or.inl (by rw [h1, Nat.mod_eq_of_lt (by omega)]))⟩))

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
  classical
  have hcube_card : (bundleCube3D L).card = L ^ 3 := by
    have hbij : (bundleCube3D L).card = (Finset.univ : Finset (Fin L × Fin L × Fin L)).card :=
      Finset.card_bij
        (fun p hp =>
          have h := (Finset.mem_filter.mp hp).2
          have h3 : p.2.2.val < L := (Finset.mem_filter.mp h.2.2).2
          (⟨p.1.val, h.1⟩, ⟨p.2.1.val, h.2.1⟩, ⟨p.2.2.val, h3⟩))
        (fun _ _ => Finset.mem_univ _)
        (fun p₁ _ p₂ _ h => Prod.ext (Fin.ext (congrArg (fun a : Fin L × Fin L × Fin L => a.1.val) h))
          (Prod.ext (Fin.ext (congrArg (fun a => a.2.1.val) h))
            (Fin.ext (congrArg (fun a => a.2.2.val) h))))
        (fun a _ => ⟨(⟨a.1.val, by omega⟩, ⟨a.2.1.val, by omega⟩, ⟨a.2.2.val, by omega⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.1.isLt, a.2.1.isLt,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2.2.isLt⟩⟩,
          Prod.ext (Fin.ext rfl) (Prod.ext (Fin.ext rfl) (Fin.ext rfl))⟩)
    rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    ring
  have hslab_card : (bundleSlab3D L).card = (2 * L + 2) ^ 2 * L := by
    have hbij : (bundleSlab3D L).card =
        (Finset.univ : Finset (Fin (2 * L + 2) × Fin (2 * L + 2) × Fin L)).card :=
      Finset.card_bij
        (fun p hp =>
          have h3 : p.2.2.val < L := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).2).2
          (p.1, p.2.1, ⟨p.2.2.val, h3⟩))
        (fun _ _ => Finset.mem_univ _)
        (fun p₁ _ p₂ _ h => Prod.ext (congrArg (fun a => a.1) h)
          (Prod.ext (congrArg (fun a => a.2.1) h) (Fin.ext (congrArg (fun a => a.2.2.val) h))))
        (fun a _ => ⟨(a.1, a.2.1, ⟨a.2.2.val, by omega⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2.2.isLt⟩⟩,
          Prod.ext rfl (Prod.ext rfl (Fin.ext rfl))⟩)
    rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
    ring
  have hcube_lo : L ^ 2 ≤ (innerBoundary (bundleTorusAdj3D L) (bundleCube3D L)).card := by
    cases L with
    | zero => simp
    | succ L' =>
      have hcard_fin : (Finset.univ : Finset (Fin (L' + 1) × Fin (L' + 1))).card = (L' + 1) ^ 2 := by
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; ring
      rw [← hcard_fin]
      refine Finset.card_le_card_of_injOn
        (fun a : Fin (L' + 1) × Fin (L' + 1) =>
          (⟨a.1.val, by omega⟩, ⟨a.2.val, by omega⟩, ⟨0, by omega⟩))
        (fun a _ => by
          rw [Finset.mem_coe, mem_innerBoundary_cube_iff (L' + 1) (by omega)]
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.1.isLt, a.2.isLt,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩⟩,
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩)
        (fun a _ b _ h => Prod.ext (Fin.ext (congrArg (fun p : BundleSite3D (L' + 1) => p.1.val) h))
          (Fin.ext (congrArg (fun p : BundleSite3D (L' + 1) => p.2.1.val) h)))
  have hcube_hi : (innerBoundary (bundleTorusAdj3D L) (bundleCube3D L)).card ≤ 6 * L ^ 2 := by
    cases L with
    | zero =>
      have hempty : innerBoundary (bundleTorusAdj3D 0) (bundleCube3D 0) = ∅ := by
        ext p; simp [innerBoundary, bundleCube3D]
      simp [hempty]
    | succ L' =>
      let F1 := (bundleCube3D (L' + 1)).filter fun p => p.1.val = 0
      let F2 := (bundleCube3D (L' + 1)).filter fun p => p.1.val = L'
      let F3 := (bundleCube3D (L' + 1)).filter fun p => p.2.1.val = 0
      let F4 := (bundleCube3D (L' + 1)).filter fun p => p.2.1.val = L'
      let F5 := (bundleCube3D (L' + 1)).filter fun p => p.2.2.val = 0
      let F6 := (bundleCube3D (L' + 1)).filter fun p => p.2.2.val = L'
      have hsub : innerBoundary (bundleTorusAdj3D (L' + 1)) (bundleCube3D (L' + 1)) ⊆
          F1 ∪ F2 ∪ F3 ∪ F4 ∪ F5 ∪ F6 := by
        intro p hp
        obtain ⟨hpc, hbd⟩ := (mem_innerBoundary_cube_iff (L' + 1) (by omega) p).mp hp
        simp only [Finset.mem_union, F1, F2, F3, F4, F5, F6, Finset.mem_filter]
        rcases hbd with h | h | h | h | h | h <;> first
          | exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hpc, h⟩))))
          | exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hpc, by omega⟩))))
          | exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hpc, h⟩)))
          | exact Or.inl (Or.inl (Or.inr ⟨hpc, by omega⟩))
          | exact Or.inl (Or.inr ⟨hpc, h⟩)
          | exact Or.inr ⟨hpc, by omega⟩
      have hcard_le : ∀ (S : Finset (BundleSite3D (L' + 1)))
          (f : BundleSite3D (L' + 1) → Fin (L' + 1) × Fin (L' + 1)),
          Set.InjOn f ↑S → S.card ≤ (L' + 1) ^ 2 := fun S f hinj => by
        calc S.card ≤ (Finset.univ : Finset (Fin (L' + 1) × Fin (L' + 1))).card :=
              Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
          _ = (L' + 1) ^ 2 := by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; ring
      have hF1 : F1.card ≤ (L' + 1) ^ 2 :=
        hcard_le F1 (fun p => (⟨p.2.1.val % (L' + 1), Nat.mod_lt _ (by omega)⟩,
          ⟨p.2.2.val % (L' + 1), Nat.mod_lt _ (by omega)⟩)) fun p hp q hq heq => by
            have hp' := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
            have hq' := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
            have hpc := (Finset.mem_filter.mp hp'.1).2
            have hqc := (Finset.mem_filter.mp hq'.1).2
            have hp3 : p.2.2.val < L' + 1 := (Finset.mem_filter.mp hpc.2.2).2
            have hq3 : q.2.2.val < L' + 1 := (Finset.mem_filter.mp hqc.2.2).2
            have h2 := congrArg (fun a : Fin (L' + 1) × Fin (L' + 1) => a.1.val) heq
            have h3 := congrArg (fun a : Fin (L' + 1) × Fin (L' + 1) => a.2.val) heq
            dsimp only at h2 h3
            rw [Nat.mod_eq_of_lt hpc.2.1, Nat.mod_eq_of_lt hqc.2.1] at h2
            rw [Nat.mod_eq_of_lt hp3, Nat.mod_eq_of_lt hq3] at h3
            exact Prod.ext (Fin.ext (hp'.2.trans hq'.2.symm)) (Prod.ext (Fin.ext h2) (Fin.ext h3))
      have hF2 : F2.card ≤ (L' + 1) ^ 2 :=
        hcard_le F2 (fun p => (⟨p.2.1.val % (L' + 1), Nat.mod_lt _ (by omega)⟩,
          ⟨p.2.2.val % (L' + 1), Nat.mod_lt _ (by omega)⟩)) fun p hp q hq heq => by
            have hp' := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
            have hq' := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
            have hpc := (Finset.mem_filter.mp hp'.1).2
            have hqc := (Finset.mem_filter.mp hq'.1).2
            have hp3 : p.2.2.val < L' + 1 := (Finset.mem_filter.mp hpc.2.2).2
            have hq3 : q.2.2.val < L' + 1 := (Finset.mem_filter.mp hqc.2.2).2
            have h2 := congrArg (fun a : Fin (L' + 1) × Fin (L' + 1) => a.1.val) heq
            have h3 := congrArg (fun a : Fin (L' + 1) × Fin (L' + 1) => a.2.val) heq
            dsimp only at h2 h3
            rw [Nat.mod_eq_of_lt hpc.2.1, Nat.mod_eq_of_lt hqc.2.1] at h2
            rw [Nat.mod_eq_of_lt hp3, Nat.mod_eq_of_lt hq3] at h3
            exact Prod.ext (Fin.ext (hp'.2.trans hq'.2.symm)) (Prod.ext (Fin.ext h2) (Fin.ext h3))
      have hF3 : F3.card ≤ (L' + 1) ^ 2 :=
        hcard_le F3 (fun p => (⟨p.1.val % (L' + 1), Nat.mod_lt _ (by omega)⟩,
          ⟨p.2.2.val % (L' + 1), Nat.mod_lt _ (by omega)⟩)) fun p hp q hq heq => by
            have hp' := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
            have hq' := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
            have hpc := (Finset.mem_filter.mp hp'.1).2
            have hqc := (Finset.mem_filter.mp hq'.1).2
            have hp3 : p.2.2.val < L' + 1 := (Finset.mem_filter.mp hpc.2.2).2
            have hq3 : q.2.2.val < L' + 1 := (Finset.mem_filter.mp hqc.2.2).2
            have h1 := congrArg (fun a : Fin (L' + 1) × Fin (L' + 1) => a.1.val) heq
            have h3 := congrArg (fun a : Fin (L' + 1) × Fin (L' + 1) => a.2.val) heq
            dsimp only at h1 h3
            rw [Nat.mod_eq_of_lt hpc.1, Nat.mod_eq_of_lt hqc.1] at h1
            rw [Nat.mod_eq_of_lt hp3, Nat.mod_eq_of_lt hq3] at h3
            exact Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext (hp'.2.trans hq'.2.symm)) (Fin.ext h3))
      have hF4 : F4.card ≤ (L' + 1) ^ 2 :=
        hcard_le F4 (fun p => (⟨p.1.val % (L' + 1), Nat.mod_lt _ (by omega)⟩,
          ⟨p.2.2.val % (L' + 1), Nat.mod_lt _ (by omega)⟩)) fun p hp q hq heq => by
            have hp' := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
            have hq' := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
            have hpc := (Finset.mem_filter.mp hp'.1).2
            have hqc := (Finset.mem_filter.mp hq'.1).2
            have hp3 : p.2.2.val < L' + 1 := (Finset.mem_filter.mp hpc.2.2).2
            have hq3 : q.2.2.val < L' + 1 := (Finset.mem_filter.mp hqc.2.2).2
            have h1 := congrArg (fun a : Fin (L' + 1) × Fin (L' + 1) => a.1.val) heq
            have h3 := congrArg (fun a : Fin (L' + 1) × Fin (L' + 1) => a.2.val) heq
            dsimp only at h1 h3
            rw [Nat.mod_eq_of_lt hpc.1, Nat.mod_eq_of_lt hqc.1] at h1
            rw [Nat.mod_eq_of_lt hp3, Nat.mod_eq_of_lt hq3] at h3
            exact Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext (hp'.2.trans hq'.2.symm)) (Fin.ext h3))
      have hF5 : F5.card ≤ (L' + 1) ^ 2 :=
        hcard_le F5 (fun p => (⟨p.1.val % (L' + 1), Nat.mod_lt _ (by omega)⟩,
          ⟨p.2.1.val % (L' + 1), Nat.mod_lt _ (by omega)⟩)) fun p hp q hq heq => by
            have hp' := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
            have hq' := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
            have hpc := (Finset.mem_filter.mp hp'.1).2
            have hqc := (Finset.mem_filter.mp hq'.1).2
            have h1 := congrArg (fun a : Fin (L' + 1) × Fin (L' + 1) => a.1.val) heq
            have h2 := congrArg (fun a : Fin (L' + 1) × Fin (L' + 1) => a.2.val) heq
            dsimp only at h1 h2
            rw [Nat.mod_eq_of_lt hpc.1, Nat.mod_eq_of_lt hqc.1] at h1
            rw [Nat.mod_eq_of_lt hpc.2.1, Nat.mod_eq_of_lt hqc.2.1] at h2
            exact Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Fin.ext (hp'.2.trans hq'.2.symm)))
      have hF6 : F6.card ≤ (L' + 1) ^ 2 :=
        hcard_le F6 (fun p => (⟨p.1.val % (L' + 1), Nat.mod_lt _ (by omega)⟩,
          ⟨p.2.1.val % (L' + 1), Nat.mod_lt _ (by omega)⟩)) fun p hp q hq heq => by
            have hp' := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
            have hq' := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
            have hpc := (Finset.mem_filter.mp hp'.1).2
            have hqc := (Finset.mem_filter.mp hq'.1).2
            have h1 := congrArg (fun a : Fin (L' + 1) × Fin (L' + 1) => a.1.val) heq
            have h2 := congrArg (fun a : Fin (L' + 1) × Fin (L' + 1) => a.2.val) heq
            dsimp only at h1 h2
            rw [Nat.mod_eq_of_lt hpc.1, Nat.mod_eq_of_lt hqc.1] at h1
            rw [Nat.mod_eq_of_lt hpc.2.1, Nat.mod_eq_of_lt hqc.2.1] at h2
            exact Prod.ext (Fin.ext h1) (Prod.ext (Fin.ext h2) (Fin.ext (hp'.2.trans hq'.2.symm)))
      have hu := Finset.card_le_card hsub
      have hu1 := Finset.card_union_le (F1 ∪ F2 ∪ F3 ∪ F4 ∪ F5) F6
      have hu2 := Finset.card_union_le (F1 ∪ F2 ∪ F3 ∪ F4) F5
      have hu3 := Finset.card_union_le (F1 ∪ F2 ∪ F3) F4
      have hu4 := Finset.card_union_le (F1 ∪ F2) F3
      have hu5 := Finset.card_union_le F1 F2
      omega
  have hcube_ge2 : 2 ≤ L → 2 * L ^ 2 ≤ (innerBoundary (bundleTorusAdj3D L) (bundleCube3D L)).card := by
    intro hL2
    have hcard_fin : (Finset.univ : Finset (Bool × Fin L × Fin L)).card = 2 * L ^ 2 := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool,
        Fintype.card_fin]
      ring
    rw [← hcard_fin]
    refine Finset.card_le_card_of_injOn
      (fun a : Bool × Fin L × Fin L =>
        (⟨a.2.1.val, by omega⟩, ⟨a.2.2.val, by omega⟩,
          match a.1 with
          | false => ⟨0, by omega⟩
          | true => ⟨L - 1, by omega⟩))
      (fun a _ => by
        rcases a with ⟨b, a1, a2⟩
        rw [Finset.mem_coe, mem_innerBoundary_cube_iff L (by omega)]
        cases b
        · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, a1.isLt, a2.isLt,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, show (0 : ℕ) < L by omega⟩⟩,
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
        · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, a1.isLt, a2.isLt,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, show L - 1 < L by omega⟩⟩,
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (show L - 1 + 1 = L by omega)))))⟩)
      (fun a _ b _ h => by
        rcases a with ⟨ba, a1, a2⟩
        rcases b with ⟨bb, b1, b2⟩
        have h1 := congrArg (fun p : BundleSite3D L => p.1.val) h
        have h2 := congrArg (fun p : BundleSite3D L => p.2.1.val) h
        have h3 := congrArg (fun p : BundleSite3D L => p.2.2.val) h
        dsimp only at h1 h2 h3
        have hab : ba = bb := by
          cases ba <;> cases bb <;> first | rfl | (dsimp only at h3; omega)
        exact Prod.ext hab (Prod.ext (Fin.ext h1) (Fin.ext h2)))
  have hcube_shell : ∀ k : ℕ, L = k + 2 →
      (innerBoundary (bundleTorusAdj3D L) (bundleCube3D L)).card + k ^ 3 = L ^ 3 := by
    intro k hk
    have hsub : innerBoundary (bundleTorusAdj3D L) (bundleCube3D L) ⊆ bundleCube3D L :=
      Finset.filter_subset _ _
    have hsdiff : (bundleCube3D L \ innerBoundary (bundleTorusAdj3D L) (bundleCube3D L)).card +
        (innerBoundary (bundleTorusAdj3D L) (bundleCube3D L)).card = (bundleCube3D L).card :=
      Finset.card_sdiff_add_card_eq_card hsub
    have hint_card : (bundleCube3D L \ innerBoundary (bundleTorusAdj3D L) (bundleCube3D L)).card =
        k ^ 3 := by
      have hbij : (bundleCube3D L \ innerBoundary (bundleTorusAdj3D L) (bundleCube3D L)).card =
          (Finset.univ : Finset (Fin k × Fin k × Fin k)).card :=
        Finset.card_bij
          (fun p hp =>
            have hmem := Finset.mem_sdiff.mp hp
            have hpc := (Finset.mem_filter.mp hmem.1).2
            have hp3 : p.2.2.val < L := (Finset.mem_filter.mp hpc.2.2).2
            have hnbd : ¬ (p.1.val = 0 ∨ p.1.val + 1 = L ∨ p.2.1.val = 0 ∨ p.2.1.val + 1 = L ∨
                p.2.2.val = 0 ∨ p.2.2.val + 1 = L) := fun h =>
              hmem.2 ((mem_innerBoundary_cube_iff L (by omega) p).mpr ⟨hmem.1, h⟩)
            (⟨p.1.val - 1, by omega⟩, ⟨p.2.1.val - 1, by omega⟩, ⟨p.2.2.val - 1, by omega⟩))
          (fun _ _ => Finset.mem_univ _)
          (fun p₁ hp₁ p₂ hp₂ h => by
            have hm1 := Finset.mem_sdiff.mp hp₁
            have hm2 := Finset.mem_sdiff.mp hp₂
            have hnb1 : ¬ (p₁.1.val = 0 ∨ p₁.1.val + 1 = L ∨ p₁.2.1.val = 0 ∨ p₁.2.1.val + 1 = L ∨
                p₁.2.2.val = 0 ∨ p₁.2.2.val + 1 = L) := fun hb =>
              hm1.2 ((mem_innerBoundary_cube_iff L (by omega) p₁).mpr ⟨hm1.1, hb⟩)
            have hnb2 : ¬ (p₂.1.val = 0 ∨ p₂.1.val + 1 = L ∨ p₂.2.1.val = 0 ∨ p₂.2.1.val + 1 = L ∨
                p₂.2.2.val = 0 ∨ p₂.2.2.val + 1 = L) := fun hb =>
              hm2.2 ((mem_innerBoundary_cube_iff L (by omega) p₂).mpr ⟨hm2.1, hb⟩)
            have h1 := congrArg (fun a : Fin k × Fin k × Fin k => a.1.val) h
            have h2 := congrArg (fun a : Fin k × Fin k × Fin k => a.2.1.val) h
            have h3 := congrArg (fun a : Fin k × Fin k × Fin k => a.2.2.val) h
            dsimp only at h1 h2 h3
            exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))
          (fun a _ => by
            let p : BundleSite3D L := (⟨a.1.val + 1, by omega⟩, ⟨a.2.1.val + 1, by omega⟩,
              ⟨a.2.2.val + 1, by omega⟩)
            have hp_cube : p ∈ bundleCube3D L :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [p]; omega,
                by dsimp only [p]; omega,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [p]; omega⟩⟩
            have hp_nbd : p ∉ innerBoundary (bundleTorusAdj3D L) (bundleCube3D L) := by
              rw [mem_innerBoundary_cube_iff L (by omega)]
              rintro ⟨_, hb⟩; simp only [p] at hb; omega
            refine ⟨p, Finset.mem_sdiff.mpr ⟨hp_cube, hp_nbd⟩,
              Prod.ext (Fin.ext (by simp [p])) (Prod.ext (Fin.ext (by simp [p])) (Fin.ext (by simp [p])))⟩)
      rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
      ring
    omega
  have hslab_hi : (innerBoundary (bundleTorusAdj3D L) (bundleSlab3D L)).card ≤ 2 * (2 * L + 2) ^ 2 := by
    cases L with
    | zero =>
      have hempty : innerBoundary (bundleTorusAdj3D 0) (bundleSlab3D 0) = ∅ := by
        ext p; simp [innerBoundary, bundleSlab3D, ringInterval]
      simp [hempty]
    | succ L' =>
      have hcard_fin : (Finset.univ : Finset (Bool × Fin (2 * (L' + 1) + 2) ×
          Fin (2 * (L' + 1) + 2))).card = 2 * (2 * (L' + 1) + 2) ^ 2 := by
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool,
          Fintype.card_fin]
        ring
      rw [← hcard_fin]
      refine Finset.card_le_card_of_injOn
        (fun p : BundleSite3D (L' + 1) => (decide (p.2.2.val ≠ 0), p.1, p.2.1))
        (fun _ _ => Finset.mem_univ _)
        (fun p hp q hq heq => by
          have hp' := (mem_innerBoundary_slab_iff (L' + 1) (by omega) p).mp (Finset.mem_coe.mp hp)
          have hq' := (mem_innerBoundary_slab_iff (L' + 1) (by omega) q).mp (Finset.mem_coe.mp hq)
          have hb := congrArg Prod.fst heq
          have h1 := congrArg (fun a => a.2.1) heq
          have h2 := congrArg (fun a => a.2.2) heq
          dsimp only at hb h1 h2
          have h3 : p.2.2.val = q.2.2.val := by
            rcases hp' with hp0 | hpL <;> rcases hq' with hq0 | hqL
            · omega
            · by_cases hL0 : L' = 0
              · omega
              · simp [hp0, show q.2.2.val ≠ 0 by omega] at hb
            · by_cases hL0 : L' = 0
              · omega
              · simp [hq0, show p.2.2.val ≠ 0 by omega] at hb
            · omega
          exact Prod.ext h1 (Prod.ext h2 (Fin.ext h3)))
  have hslab_eq : 2 ≤ L →
      (innerBoundary (bundleTorusAdj3D L) (bundleSlab3D L)).card = 2 * (2 * L + 2) ^ 2 := by
    intro hL2
    have hbij : (innerBoundary (bundleTorusAdj3D L) (bundleSlab3D L)).card =
        (Finset.univ : Finset (Bool × Fin (2 * L + 2) × Fin (2 * L + 2))).card :=
      Finset.card_bij
        (fun p _ => (decide (p.2.2.val ≠ 0), p.1, p.2.1))
        (fun _ _ => Finset.mem_univ _)
        (fun p hp q hq heq => by
          have hp' := (mem_innerBoundary_slab_iff L (by omega) p).mp hp
          have hq' := (mem_innerBoundary_slab_iff L (by omega) q).mp hq
          have hb := congrArg Prod.fst heq
          have h1 := congrArg (fun a => a.2.1) heq
          have h2 := congrArg (fun a => a.2.2) heq
          dsimp only at hb h1 h2
          have h3 : p.2.2.val = q.2.2.val := by
            rcases hp' with hp0 | hpL <;> rcases hq' with hq0 | hqL
            · omega
            · simp [hp0, show q.2.2.val ≠ 0 by omega] at hb
            · simp [hq0, show p.2.2.val ≠ 0 by omega] at hb
            · omega
          exact Prod.ext h1 (Prod.ext h2 (Fin.ext h3)))
        (fun a _ => by
          rcases a with ⟨b, a1, a2⟩
          cases b
          · let p : BundleSite3D L := (a1, a2, ⟨0, by omega⟩)
            refine ⟨p, (mem_innerBoundary_slab_iff L (by omega) p).mpr (Or.inl rfl), ?_⟩
            exact Prod.ext (by simp [p]) (Prod.ext rfl rfl)
          · let p : BundleSite3D L := (a1, a2, ⟨L - 1, by omega⟩)
            refine ⟨p, (mem_innerBoundary_slab_iff L (by omega) p).mpr (Or.inr (by dsimp only [p]; omega)), ?_⟩
            exact Prod.ext (by simp [p, show L - 1 ≠ 0 by omega]) (Prod.ext rfl rfl))
    rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fin]
    ring
  exact ⟨hcube_card, hcube_lo, hcube_hi, hcube_ge2, hcube_shell, hslab_card, hslab_hi, hslab_eq⟩

end LatticeAndHamiltonians

section UncoupledCubeAreaLawViolation

private lemma half_log_two_mul_add_one_le_oddHarmonicSum (n : ℕ) :
    Real.log ((2 * n + 1 : ℕ) : ℝ) ≤ 2 * oddHarmonicSum n := by
  induction n with
  | zero =>
    simp [oddHarmonicSum]
  | succ k ih =>
    unfold oddHarmonicSum at ih ⊢
    conv_rhs => rw [Finset.sum_range_succ, mul_add]
    have hpos1 : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
    have hpos2 : (0 : ℝ) < ((2 * (k + 1) + 1 : ℕ) : ℝ) := by positivity
    have hlog_step : Real.log (((2 * (k + 1) + 1 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) ≤
        2 * ((1 : ℝ) / (2 * (k : ℝ) + 1)) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hpos2 hpos1)
      have h2 : ((2 * (k + 1) + 1 : ℕ) : ℝ) / ((2 * k + 1 : ℕ) : ℝ) - 1 =
          2 * ((1 : ℝ) / (2 * (k : ℝ) + 1)) := by
        push_cast
        have hne : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hne]
        ring
      linarith
    rw [Real.log_div hpos2.ne' hpos1.ne'] at hlog_step
    linarith

private lemma cfc_blockDiag_equiv {V I J : Type*} [Fintype V] [DecidableEq V]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : V ≃ I × J) {A : Matrix V V ℂ} {B : Matrix J J ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hblock : ∀ p q : V, A p q = if (e p).1 = (e q).1 then B (e p).2 (e q).2 else 0)
    (f : ℝ → ℝ) (p q : V) :
    cfc f A p q = if (e p).1 = (e q).1 then cfc f B (e p).2 (e q).2 else 0 := by
  let b := hB.eigenvectorBasis
  let emb : I → EuclideanSpace ℂ J → EuclideanSpace ℂ V := fun i u =>
    WithLp.toLp 2 (fun r => if (e r).1 = i then u.ofLp (e r).2 else 0)
  have heig_B : ∀ k : J, Matrix.toEuclideanLin B (b k) = (hB.eigenvalues k : ℂ) • b k := fun k => by
    apply WithLp.ofLp_injective
    have hmv := hB.mulVec_eigenvectorBasis k
    ext j
    have hj := congrFun hmv j
    simpa only [ofLp_toEuclideanLin, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      Complex.real_smul, b] using hj
  have heig_A : ∀ (i : I) (k : J),
      Matrix.toEuclideanLin A (emb i (b k)) = (hB.eigenvalues k : ℂ) • emb i (b k) := by
    intro i k
    apply WithLp.ofLp_injective
    ext r
    simp only [ofLp_toEuclideanLin, Matrix.mulVec, dotProduct, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul, emb]
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    have hterm : ∀ i' : I, ∑ j' : J,
        A r (e.symm (i', j')) * (if (e (e.symm (i', j'))).1 = i then (b k).ofLp (e (e.symm (i', j'))).2 else 0) =
        if i' = i ∧ (e r).1 = i then
          ∑ j' : J, B (e r).2 j' * (b k).ofLp j'
        else 0 := fun i' => by
      by_cases hi' : i' = i
      · subst hi'
        by_cases hr : (e r).1 = i'
        · rw [if_pos ⟨rfl, hr⟩]
          refine Finset.sum_congr rfl fun j' _ => ?_
          rw [hblock r (e.symm (i', j')), Equiv.apply_symm_apply e (i', j')]
          simp [hr]
        · rw [if_neg (fun h => hr h.2)]
          refine Finset.sum_eq_zero fun j' _ => ?_
          rw [hblock r (e.symm (i', j')), Equiv.apply_symm_apply e (i', j')]
          simp [hr]
      · rw [if_neg (fun h => hi' h.1)]
        refine Finset.sum_eq_zero fun j' _ => ?_
        rw [Equiv.apply_symm_apply e (i', j')]
        simp [hi']
    simp_rw [hterm]
    rw [Finset.sum_eq_single i]
    · by_cases hr : (e r).1 = i
      · simp only [true_and, hr, ite_true]
        have hmv := congrArg (fun u : EuclideanSpace ℂ J => u.ofLp (e r).2) (heig_B k)
        simpa only [ofLp_toEuclideanLin, Matrix.mulVec, dotProduct, WithLp.ofLp_smul,
          Pi.smul_apply, smul_eq_mul] using hmv
      · simp [hr]
    · intro i' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hcfc_A : ∀ (i : I) (k : J),
      Matrix.toEuclideanLin (cfc f A) (emb i (b k)) = (f (hB.eigenvalues k) : ℂ) • emb i (b k) :=
    fun i k => hA.toEuclideanLin_cfc_apply_of_apply_eq_smul f (heig_A i k)
  have hcfc_B : ∀ k : J,
      Matrix.toEuclideanLin (cfc f B) (b k) = (f (hB.eigenvalues k) : ℂ) • b k :=
    fun k => hB.toEuclideanLin_cfc_apply_of_apply_eq_smul f (heig_B k)
  let eqJ : EuclideanSpace ℂ J := EuclideanSpace.single (e q).2 (1 : ℂ)
  let eqV : EuclideanSpace ℂ V := EuclideanSpace.single q (1 : ℂ)
  have hreprJ : ∑ k : J, (inner ℂ (b k) eqJ) • b k = eqJ := b.sum_repr' eqJ
  have hreprV : ∑ k : J, (inner ℂ (b k) eqJ) • emb (e q).1 (b k) = eqV := by
    apply WithLp.ofLp_injective
    ext r
    have hsum : (∑ k : J, (inner ℂ (b k) eqJ) • emb (e q).1 (b k)).ofLp r =
        ∑ k : J, inner ℂ (b k) eqJ * (emb (e q).1 (b k)).ofLp r := by
      simp [WithLp.ofLp_sum, WithLp.ofLp_smul]
    rw [hsum]
    have hJ : (∑ k : J, inner ℂ (b k) eqJ * (b k).ofLp (e r).2) = eqJ.ofLp (e r).2 := by
      have := congrArg (fun u : EuclideanSpace ℂ J => u.ofLp (e r).2) hreprJ
      simpa [WithLp.ofLp_sum, WithLp.ofLp_smul] using this
    by_cases hr : (e r).1 = (e q).1
    · simp only [emb, hr, ite_true]
      rw [hJ]
      simp only [eqJ, eqV, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply]
      have hiff : (e r).2 = (e q).2 ↔ r = q := by
        constructor
        · intro h2; exact e.injective (Prod.ext hr h2)
        · intro h; subst h; rfl
      by_cases h2 : (e r).2 = (e q).2
      · rw [ite_eq_left h2, ite_eq_left (hiff.mp h2)]
      · rw [ite_eq_right h2, ite_eq_right (fun h => h2 (hiff.mpr h))]
    · simp only [emb, hr, ite_false, mul_zero, Finset.sum_const_zero]
      have hne : r ≠ q := fun h => hr (by subst h; rfl)
      simp [eqV, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply, hne]
  have hL : (Matrix.toEuclideanLin (cfc f A) eqV).ofLp p = cfc f A p q := by
    rw [ofLp_toEuclideanLin, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single q]
    · simp [eqV, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply]
    · intro r _ hne; simp [eqV, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply, hne]
    · intro h; exact absurd (Finset.mem_univ q) h
  have hR : (Matrix.toEuclideanLin (cfc f B) eqJ).ofLp (e p).2 = cfc f B (e p).2 (e q).2 := by
    rw [ofLp_toEuclideanLin, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single (e q).2]
    · simp [eqJ, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply]
    · intro j _ hne; simp [eqJ, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply, hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [← hL, ← hreprV, map_sum]
  have happlyA : (∑ k : J, Matrix.toEuclideanLin (cfc f A) ((inner ℂ (b k) eqJ) • emb (e q).1 (b k))).ofLp p =
      ∑ k : J, inner ℂ (b k) eqJ * ((f (hB.eigenvalues k) : ℂ) * (emb (e q).1 (b k)).ofLp p) := by
    simp only [map_smul, hcfc_A, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
  rw [happlyA]
  by_cases hp : (e p).1 = (e q).1
  · have happlyB : cfc f B (e p).2 (e q).2 =
        ∑ k : J, inner ℂ (b k) eqJ * ((f (hB.eigenvalues k) : ℂ) * (b k).ofLp (e p).2) := by
      rw [← hR]
      conv_lhs => rw [← hreprJ]
      rw [map_sum]
      simp only [map_smul, hcfc_B, WithLp.ofLp_sum, WithLp.ofLp_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [if_pos hp, happlyB]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hpt : (emb (e q).1 (b k)).ofLp p = (b k).ofLp (e p).2 := by
      change (if (e p).1 = (e q).1 then (b k).ofLp (e p).2 else 0) = _
      exact if_pos hp
    rw [hpt]
  · rw [if_neg hp]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hpt : (emb (e q).1 (b k)).ofLp p = 0 := by
      change (if (e p).1 = (e q).1 then (b k).ofLp (e p).2 else 0) = 0
      exact if_neg hp
    rw [hpt, mul_zero, mul_zero]

private lemma fermiProj_gaplessBundle3DHam (L : ℕ) (p q : BundleSite3D L) :
    fermiProj (gaplessBundle3DHam L) 0 p q =
      if p.1 = q.1 ∧ p.2.1 = q.2.1 then fermiProj (gaplessRingHam L) 0 p.2.2 q.2.2 else 0 := by
  let e : BundleSite3D L ≃ (Fin (2 * L + 2) × Fin (2 * L + 2)) × Fin (4 * L + 2) :=
    (Equiv.prodAssoc (Fin (2 * L + 2)) (Fin (2 * L + 2)) (Fin (4 * L + 2))).symm
  have h := cfc_blockDiag_equiv e (gaplessBundle3DHam_isHermitian L)
    (gaplessRingHam_isHermitian L)
    (fun p q => by
      simp only [gaplessBundle3DHam, Matrix.of_apply, e, Equiv.prodAssoc_symm_apply, Prod.mk.injEq])
    ((Set.Iic (0 : ℝ)).indicator (1 : ℝ → ℝ)) p q
  simpa only [fermiProj, e, Equiv.prodAssoc_symm_apply, Prod.mk.injEq] using h

private lemma fermiTraceFunctional_gaplessBundle3D_cube (L : ℕ) :
    fermiTraceFunctional (fermiProj (gaplessBundle3DHam L) 0) (bundleCube3D L) =
      (L : ℝ) ^ 2 * fermiTraceFunctional (fermiProj (gaplessRingHam L) 0) (ringInterval L) := by
  let e : bundleCube3D L ≃ (Fin L × Fin L) × ringInterval L :=
    { toFun := fun p =>
        have h := (Finset.mem_filter.mp p.property).2
        ((⟨p.val.1.val, h.1⟩, ⟨p.val.2.1.val, h.2.1⟩), ⟨p.val.2.2, h.2.2⟩)
      invFun := fun a =>
        ⟨(⟨a.1.1.val, by omega⟩, ⟨a.1.2.val, by omega⟩, a.2.val),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.1.1.isLt, a.1.2.isLt, a.2.property⟩⟩
      left_inv := fun p => Subtype.ext (Prod.ext (Fin.ext rfl) (Prod.ext (Fin.ext rfl) rfl))
      right_inv := fun a => Prod.ext (Prod.ext (Fin.ext rfl) (Fin.ext rfl)) (Subtype.ext rfl) }
  have hPA := principalBlock_isHermitian
    (fermiProj_isOrthogonalProj _ (gaplessBundle3DHam_isHermitian L) 0).1 (bundleCube3D L)
  have hPR := principalBlock_isHermitian
    (fermiProj_isOrthogonalProj _ (gaplessRingHam_isHermitian L) 0).1 (ringInterval L)
  have hblock : ∀ p q : bundleCube3D L,
      principalBlock (fermiProj (gaplessBundle3DHam L) 0) (bundleCube3D L) p q =
        if (e p).1 = (e q).1 then
          principalBlock (fermiProj (gaplessRingHam L) 0) (ringInterval L) (e p).2 (e q).2
        else 0 := fun p q => by
    simp only [principalBlock, Matrix.submatrix_apply, fermiProj_gaplessBundle3DHam, e,
      Equiv.coe_fn_mk, Prod.mk.injEq, Fin.ext_iff]
  unfold fermiTraceFunctional
  simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
  have hdiag : ∀ p : bundleCube3D L,
      (cfc binaryLogFun (principalBlock (fermiProj (gaplessBundle3DHam L) 0) (bundleCube3D L)) p p).re =
        (cfc binaryLogFun (principalBlock (fermiProj (gaplessRingHam L) 0) (ringInterval L))
          (e p).2 (e p).2).re := fun p => by
    rw [cfc_blockDiag_equiv e hPA hPR hblock binaryLogFun p p, ite_eq_left rfl]
  simp_rw [hdiag]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, sq]

theorem gapless_bundle_3d_log_lower_bound (L : ℕ) :
    (4 * Real.log 2 / Real.pi ^ 2) * (L : ℝ) ^ 2 * oddHarmonicSum ((L + 1) / 2) ≤
      fermiTraceFunctional (fermiProj (gaplessBundle3DHam L) 0) (bundleCube3D L) ∧
    (2 * Real.log 2 / Real.pi ^ 2) * (L : ℝ) ^ 2 * Real.log ((L : ℝ) + 1) ≤
      fermiTraceFunctional (fermiProj (gaplessBundle3DHam L) 0) (bundleCube3D L) ∧
    ∀ {n : ℕ} (ord : BundleSite3D L ≃ Fin n),
      (4 * Real.log 2 / Real.pi ^ 2) * (L : ℝ) ^ 2 * oddHarmonicSum ((L + 1) / 2) ≤
        Sᵥₙ (fermiSeaReducedState ord (fermiProj (gaplessBundle3DHam L) 0)
          (fermiProj_isOrthogonalProj _ (gaplessBundle3DHam_isHermitian L) 0)
          (bundleCube3D L)) ∧
      (2 * Real.log 2 / Real.pi ^ 2) * (L : ℝ) ^ 2 * Real.log ((L : ℝ) + 1) ≤
        Sᵥₙ (fermiSeaReducedState ord (fermiProj (gaplessBundle3DHam L) 0)
          (fermiProj_isOrthogonalProj _ (gaplessBundle3DHam_isHermitian L) 0)
          (bundleCube3D L)) := by
  have h1 : (4 * Real.log 2 / Real.pi ^ 2) * (L : ℝ) ^ 2 * oddHarmonicSum ((L + 1) / 2) ≤
      fermiTraceFunctional (fermiProj (gaplessBundle3DHam L) 0) (bundleCube3D L) := by
    cases L with
    | zero =>
      simp only [Nat.cast_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_mul]
      exact fermiTraceFunctional_nonneg _
        (fermiProj_isOrthogonalProj _ (gaplessBundle3DHam_isHermitian 0) 0) _
    | succ L' =>
      rw [fermiTraceFunctional_gaplessBundle3D_cube (L' + 1)]
      have hring := gapless_ring_log_lower_bound (L' + 1) (by omega)
      have hmul := mul_le_mul_of_nonneg_left hring (sq_nonneg ((L' + 1 : ℕ) : ℝ))
      linarith
  have hlog : Real.log ((L : ℝ) + 1) ≤ 2 * oddHarmonicSum ((L + 1) / 2) := by
    have hL_le : (L : ℝ) + 1 ≤ ((2 * ((L + 1) / 2) + 1 : ℕ) : ℝ) := by
      have : L + 1 ≤ 2 * ((L + 1) / 2) + 1 := by omega
      exact_mod_cast this
    have hpos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
    exact (Real.log_le_log hpos hL_le).trans
      (half_log_two_mul_add_one_le_oddHarmonicSum ((L + 1) / 2))
  have h2 : (2 * Real.log 2 / Real.pi ^ 2) * (L : ℝ) ^ 2 * Real.log ((L : ℝ) + 1) ≤
      fermiTraceFunctional (fermiProj (gaplessBundle3DHam L) 0) (bundleCube3D L) := by
    have hc_nn : 0 ≤ (2 * Real.log 2 / Real.pi ^ 2) * (L : ℝ) ^ 2 := by
      have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      positivity
    have hstep := mul_le_mul_of_nonneg_left hlog hc_nn
    have heq : (2 * Real.log 2 / Real.pi ^ 2) * (L : ℝ) ^ 2 * (2 * oddHarmonicSum ((L + 1) / 2)) =
        (4 * Real.log 2 / Real.pi ^ 2) * (L : ℝ) ^ 2 * oddHarmonicSum ((L + 1) / 2) := by ring
    linarith
  refine ⟨h1, h2, fun ord => ?_⟩
  rw [Sᵥₙ_fermiSeaReducedState_eq_fermiTraceFunctional]
  exact ⟨h1, h2⟩

theorem gapless_bundle_3d_no_uniform_area_law_vonNeumann :
    ¬ ∃ (C : ℝ) (L₀ : ℕ), ∀ (L : ℕ), L₀ ≤ L →
      Sᵥₙ (fermiSeaReducedState (bundleSite3DOrder L)
        (fermiProj (gaplessBundle3DHam L) 0)
        (fermiProj_isOrthogonalProj _ (gaplessBundle3DHam_isHermitian L) 0)
        (bundleCube3D L)) ≤
        C * ((innerBoundary (bundleTorusAdj3D L) (bundleCube3D L)).card : ℝ) := by
  rintro ⟨C, L₀, hC⟩
  let C' : ℝ := max C 0
  have hC_le : C ≤ C' := le_max_left C 0
  have hC'_nn : 0 ≤ C' := le_max_right C 0
  set c₀ : ℝ := 2 * Real.log 2 / Real.pi ^ 2
  have hc₀_pos : 0 < c₀ := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    positivity
  obtain ⟨M, hM⟩ := exists_nat_gt (Real.exp (6 * C' / c₀))
  let L : ℕ := max (max L₀ 1) M
  have hL0 : L₀ ≤ L := le_trans (le_max_left L₀ 1) (le_max_left _ M)
  have hL1 : 1 ≤ L := le_trans (le_max_right L₀ 1) (le_max_left _ M)
  have hML : (M : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr (le_max_right _ M)
  have hlow := ((gapless_bundle_3d_log_lower_bound L).2.2 (bundleSite3DOrder L)).2
  have hupp := hC L hL0
  have hbd : ((innerBoundary (bundleTorusAdj3D L) (bundleCube3D L)).card : ℝ) ≤ 6 * (L : ℝ) ^ 2 := by
    exact_mod_cast (bundleCube3D_and_slab_geometry L).2.2.1
  have hupp2 : C * ((innerBoundary (bundleTorusAdj3D L) (bundleCube3D L)).card : ℝ) ≤
      6 * C' * (L : ℝ) ^ 2 := by
    calc C * ((innerBoundary (bundleTorusAdj3D L) (bundleCube3D L)).card : ℝ)
        ≤ C' * ((innerBoundary (bundleTorusAdj3D L) (bundleCube3D L)).card : ℝ) :=
          mul_le_mul_of_nonneg_right hC_le (Nat.cast_nonneg _)
      _ ≤ C' * (6 * (L : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hbd hC'_nn
      _ = 6 * C' * (L : ℝ) ^ 2 := by ring
  have hL2_pos : (0 : ℝ) < (L : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr (by omega))
  have hlog_gt : 6 * C' / c₀ < Real.log ((L : ℝ) + 1) := by
    rw [← Real.log_exp (6 * C' / c₀)]
    exact Real.log_lt_log (Real.exp_pos _) (by linarith)
  have hstrict : 6 * C' < c₀ * Real.log ((L : ℝ) + 1) := (div_lt_iff₀' hc₀_pos).mp hlog_gt
  have hmul_strict : 6 * C' * (L : ℝ) ^ 2 < c₀ * (L : ℝ) ^ 2 * Real.log ((L : ℝ) + 1) := by
    have := mul_lt_mul_of_pos_right hstrict hL2_pos
    linarith
  linarith

end UncoupledCubeAreaLawViolation

section WeaklyCoupledSlabAreaLawViolation

private lemma cfc_diagonal_ofReal_aux {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → ℝ) (f : ℝ → ℝ) :
    cfc f (Matrix.diagonal fun k => (d k : ℂ)) =
      Matrix.diagonal fun k => (f (d k) : ℂ) := by
  let D : Matrix V V ℂ := Matrix.diagonal fun k => (d k : ℂ)
  have hD : D.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, D, Matrix.diagonal_apply]
    by_cases hij : j = i
    · subst hij
      simp only [ite_true]
      rw [Complex.star_def, Complex.conj_ofReal]
    · simp [hij, Ne.symm hij]
  ext i j
  let ej : EuclideanSpace ℂ V := WithLp.toLp 2 (fun x => if x = j then (1 : ℂ) else 0)
  have hej : Matrix.toEuclideanLin D ej = (d j : ℂ) • ej := by
    apply WithLp.ofLp_injective
    ext x
    simp only [D, ofLp_toEuclideanLin, Matrix.mulVec_diagonal]
    change (d x : ℂ) * (if x = j then 1 else 0) = (d j : ℂ) * (if x = j then 1 else 0)
    by_cases hxj : x = j
    · subst hxj; simp
    · simp [hxj]
  have hcfc := hD.toEuclideanLin_cfc_apply_of_apply_eq_smul f hej
  have hi := congrArg (fun u : EuclideanSpace ℂ V => u.ofLp i) hcfc
  have hlhs : (Matrix.toEuclideanLin (cfc f D) ej).ofLp i = cfc f D i j := by
    rw [ofLp_toEuclideanLin, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single j]
    · simp [ej]
    · intro k _ hk; simp [ej, hk]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [hlhs] at hi
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ej] at hi
  simp only [Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simpa using hi
  · simpa [hij] using hi

private lemma sum_norm_sq_unitary_conj_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU1 : Uᴴ * U = 1) (d : ι → ℂ) :
    ∑ x : ι, ∑ y : ι, ‖(U * Matrix.diagonal d * Uᴴ) x y‖ ^ 2 = ∑ k : ι, ‖d k‖ ^ 2 := by
  set A : Matrix ι ι ℂ := U * Matrix.diagonal d * Uᴴ
  have hAA : A * Aᴴ = U * Matrix.diagonal (fun k => d k * star (d k)) * Uᴴ := by
    have hDstar : (Matrix.diagonal d)ᴴ = Matrix.diagonal (fun k => star (d k)) := by
      ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases h : j = i
      · subst h; simp
      · simp [h, Ne.symm h]
    calc A * Aᴴ
        = (U * Matrix.diagonal d * Uᴴ) * (U * (Matrix.diagonal d)ᴴ * Uᴴ) := by
          simp only [A, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = U * Matrix.diagonal d * (Uᴴ * U) * Matrix.diagonal (fun k => star (d k)) * Uᴴ := by
          rw [hDstar]; simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal d * Matrix.diagonal (fun k => star (d k))) * Uᴴ := by
          rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun k => d k * star (d k)) * Uᴴ := by
          rw [Matrix.diagonal_mul_diagonal]
  have htr1 : (Matrix.trace (A * Aᴴ)).re = ∑ x : ι, ∑ y : ι, ‖A x y‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have htr2 : (Matrix.trace (A * Aᴴ)).re = ∑ k : ι, ‖d k‖ ^ 2 := by
    rw [hAA, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU1, Matrix.one_mul,
      Matrix.trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  exact htr1.symm.trans htr2

private def channelProj (L : ℕ) (t_perp : ℝ) (kp : Fin (2 * L + 2) × Fin (2 * L + 2))
    (x₃ y₃ : Fin (4 * L + 2)) : ℂ :=
  ((4 * L + 2 : ℕ) : ℂ)⁻¹ *
    ∑ k₃ : Fin (4 * L + 2),
      if bDisp3D L t_perp (kp.1, kp.2, k₃) ≤ 0 then
        bPhase (4 * L + 2) (((x₃.val : ℤ) - (y₃.val : ℤ)) * (k₃.val : ℤ))
      else 0

private lemma weaklyCoupled_fermiProj_slab_parseval (L : ℕ) (hL : 1 ≤ L) (t_perp : ℝ) :
    ∑ p ∈ bundleSlab3D L, ∑ q ∈ (bundleSlab3D L)ᶜ,
        ‖fermiProj (weaklyCoupledBundle3DHam L t_perp) 0 p q‖ ^ 2 =
      ∑ kp : Fin (2 * L + 2) × Fin (2 * L + 2),
        ∑ x₃ ∈ ringInterval L, ∑ y₃ ∈ (ringInterval L)ᶜ,
          ‖channelProj L t_perp kp x₃ y₃‖ ^ 2 := by
  classical
  set H := weaklyCoupledBundle3DHam L t_perp
  have hH := weaklyCoupledBundle3DHam_isHermitian L t_perp
  set U := bDft3D L
  set D : Matrix (BundleSite3D L) (BundleSite3D L) ℂ :=
    Matrix.diagonal fun k => (bDisp3D L t_perp k : ℂ)
  have hD : D.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, D, Matrix.diagonal_apply]
    by_cases h : j = i
    · subst h; simp only [ite_true]; rw [Complex.star_def, Complex.conj_ofReal]
    · simp [h, Ne.symm h]
  have hHU : H * U = U * D := weaklyCoupledBundle3DHam_mul_bDft3D L hL t_perp
  have hPU : fermiProj H 0 * U = U * cfc ((Set.Iic (0 : ℝ)).indicator (1 : ℝ → ℝ)) D :=
    hH.cfc_mul_eq_mul_cfc hD hHU _
  have hP_eq : fermiProj H 0 =
      U * (Matrix.diagonal fun k => if bDisp3D L t_perp k ≤ 0 then (1 : ℂ) else 0) * Uᴴ := by
    have hcfcD : cfc ((Set.Iic (0 : ℝ)).indicator (1 : ℝ → ℝ)) D =
        Matrix.diagonal fun k => if bDisp3D L t_perp k ≤ 0 then (1 : ℂ) else 0 := by
      rw [show D = Matrix.diagonal (fun k => (bDisp3D L t_perp k : ℂ)) from rfl,
        cfc_diagonal_ofReal_aux]
      congr 1; ext k
      simp only [Set.indicator, Set.mem_Iic, Pi.one_apply]
      split_ifs <;> simp
    calc fermiProj H 0 = fermiProj H 0 * (U * Uᴴ) := by rw [bDft3D_mul_conjTranspose, Matrix.mul_one]
      _ = (fermiProj H 0 * U) * Uᴴ := by rw [Matrix.mul_assoc]
      _ = U * cfc ((Set.Iic (0 : ℝ)).indicator (1 : ℝ → ℝ)) D * Uᴴ := by rw [hPU]
      _ = U * (Matrix.diagonal fun k => if bDisp3D L t_perp k ≤ 0 then (1 : ℂ) else 0) * Uᴴ := by
          rw [hcfcD]
  have hentry : ∀ (x y : Fin (2 * L + 2) × Fin (2 * L + 2)) (x₃ y₃ : Fin (4 * L + 2)),
      fermiProj H 0 (x.1, x.2, x₃) (y.1, y.2, y₃) =
        (bDft2D L * Matrix.diagonal (fun kp => channelProj L t_perp kp x₃ y₃) * (bDft2D L)ᴴ) x y := by
    intro x y x₃ y₃
    have h1 := congrFun₂ hP_eq (x.1, x.2, x₃) (y.1, y.2, y₃)
    rw [h1, Matrix.mul_apply, Matrix.mul_apply]
    simp_rw [Matrix.mul_diagonal]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hsqrt : ((Real.sqrt ((4 * L + 2 : ℕ) : ℝ) : ℂ)⁻¹) *
        star ((Real.sqrt ((4 * L + 2 : ℕ) : ℝ) : ℂ)⁻¹) = ((4 * L + 2 : ℕ) : ℂ)⁻¹ := by
      rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (Nat.cast_nonneg (4 * L + 2))]
      simp
    refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
    simp only [channelProj, bDft2D, Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₃ _ => ?_
    simp only [U, bDft3D, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul']
    split_ifs with hk
    · have hph : bPhase (4 * L + 2) ((x₃.val : ℤ) * (k₃.val : ℤ)) *
          bPhase (4 * L + 2) (-((y₃.val : ℤ) * (k₃.val : ℤ))) =
          bPhase (4 * L + 2) (((x₃.val : ℤ) - (y₃.val : ℤ)) * (k₃.val : ℤ)) := by
        rw [← bPhase_add]; congr 1; ring
      have h3_prod : bDft (4 * L + 2) x₃ k₃ * star (bDft (4 * L + 2) y₃ k₃) =
          ((4 * L + 2 : ℕ) : ℂ)⁻¹ *
            bPhase (4 * L + 2) (((x₃.val : ℤ) - (y₃.val : ℤ)) * (k₃.val : ℤ)) := by
        simp only [bDft, Matrix.of_apply, star_mul', ← bPhase_neg]
        rw [← hsqrt, ← hph]; ring
      rw [← h3_prod]; ring
    · simp
  have hsum_slab : ∀ f : BundleSite3D L → ℝ,
      ∑ p ∈ bundleSlab3D L, f p =
        ∑ x₃ ∈ ringInterval L, ∑ x : Fin (2 * L + 2) × Fin (2 * L + 2), f (x.1, x.2, x₃) := by
    intro f
    have hbij : ∑ p ∈ bundleSlab3D L, f p =
        ∑ a ∈ (Finset.univ : Finset (Fin (2 * L + 2) × Fin (2 * L + 2))) ×ˢ ringInterval L,
          f (a.1.1, a.1.2, a.2) := by
      refine Finset.sum_bij (fun p _ => ((p.1, p.2.1), p.2.2))
        (fun p hp => Finset.mem_product.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
        (fun p₁ _ p₂ _ h => Prod.ext
          (congrArg (fun a : (Fin (2 * L + 2) × Fin (2 * L + 2)) × Fin (4 * L + 2) => a.1.1) h)
          (Prod.ext
            (congrArg (fun a : (Fin (2 * L + 2) × Fin (2 * L + 2)) × Fin (4 * L + 2) => a.1.2) h)
            (congrArg (fun a : (Fin (2 * L + 2) × Fin (2 * L + 2)) × Fin (4 * L + 2) => a.2) h)))
        (fun a ha => ⟨(a.1.1, a.1.2, a.2),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_product.mp ha).2⟩, rfl⟩)
        (fun _ _ => rfl)
    rw [hbij, Finset.sum_product_right]
  have hsum_compl : ∀ f : BundleSite3D L → ℝ,
      ∑ q ∈ (bundleSlab3D L)ᶜ, f q =
        ∑ y₃ ∈ (ringInterval L)ᶜ, ∑ y : Fin (2 * L + 2) × Fin (2 * L + 2), f (y.1, y.2, y₃) := by
    intro f
    have hbij : ∑ q ∈ (bundleSlab3D L)ᶜ, f q =
        ∑ b ∈ (Finset.univ : Finset (Fin (2 * L + 2) × Fin (2 * L + 2))) ×ˢ (ringInterval L)ᶜ,
          f (b.1.1, b.1.2, b.2) := by
      refine Finset.sum_bij (fun q _ => ((q.1, q.2.1), q.2.2))
        (fun q hq => by
          have hnc : q.2.2 ∉ ringInterval L := by
            intro hmem
            exact (Finset.mem_compl.mp hq) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
          exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_compl.mpr hnc⟩)
        (fun q₁ _ q₂ _ h => Prod.ext
          (congrArg (fun a : (Fin (2 * L + 2) × Fin (2 * L + 2)) × Fin (4 * L + 2) => a.1.1) h)
          (Prod.ext
            (congrArg (fun a : (Fin (2 * L + 2) × Fin (2 * L + 2)) × Fin (4 * L + 2) => a.1.2) h)
            (congrArg (fun a : (Fin (2 * L + 2) × Fin (2 * L + 2)) × Fin (4 * L + 2) => a.2) h)))
        (fun b hb => ⟨(b.1.1, b.1.2, b.2), by
          have hnc := Finset.mem_compl.mp (Finset.mem_product.mp hb).2
          exact Finset.mem_compl.mpr fun hm => hnc (Finset.mem_filter.mp hm).2, rfl⟩)
        (fun _ _ => rfl)
    rw [hbij, Finset.sum_product_right]
  rw [hsum_slab]
  simp_rw [hsum_compl]
  have hswap1 :
      (∑ x₃ ∈ ringInterval L, ∑ x : Fin (2 * L + 2) × Fin (2 * L + 2),
        ∑ y₃ ∈ (ringInterval L)ᶜ, ∑ y : Fin (2 * L + 2) × Fin (2 * L + 2),
          ‖fermiProj H 0 (x.1, x.2, x₃) (y.1, y.2, y₃)‖ ^ 2) =
      ∑ x₃ ∈ ringInterval L, ∑ y₃ ∈ (ringInterval L)ᶜ,
        ∑ x : Fin (2 * L + 2) × Fin (2 * L + 2), ∑ y : Fin (2 * L + 2) × Fin (2 * L + 2),
          ‖fermiProj H 0 (x.1, x.2, x₃) (y.1, y.2, y₃)‖ ^ 2 :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hswap1]
  have hparseval : ∀ x₃ y₃ : Fin (4 * L + 2),
      ∑ x : Fin (2 * L + 2) × Fin (2 * L + 2), ∑ y : Fin (2 * L + 2) × Fin (2 * L + 2),
          ‖fermiProj H 0 (x.1, x.2, x₃) (y.1, y.2, y₃)‖ ^ 2 =
        ∑ kp : Fin (2 * L + 2) × Fin (2 * L + 2), ‖channelProj L t_perp kp x₃ y₃‖ ^ 2 := by
    intro x₃ y₃
    simp_rw [hentry _ _ x₃ y₃]
    exact sum_norm_sq_unitary_conj_diagonal (bDft2D L) (bDft2D_conjTranspose_mul L)
      (fun kp => channelProj L t_perp kp x₃ y₃)
  simp_rw [hparseval]
  calc ∑ x₃ ∈ ringInterval L, ∑ y₃ ∈ (ringInterval L)ᶜ,
        ∑ kp : Fin (2 * L + 2) × Fin (2 * L + 2), ‖channelProj L t_perp kp x₃ y₃‖ ^ 2
      = ∑ x₃ ∈ ringInterval L, ∑ kp : Fin (2 * L + 2) × Fin (2 * L + 2),
          ∑ y₃ ∈ (ringInterval L)ᶜ, ‖channelProj L t_perp kp x₃ y₃‖ ^ 2 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ kp : Fin (2 * L + 2) × Fin (2 * L + 2),
          ∑ x₃ ∈ ringInterval L, ∑ y₃ ∈ (ringInterval L)ᶜ,
            ‖channelProj L t_perp kp x₃ y₃‖ ^ 2 := Finset.sum_comm

private lemma norm_exp_ofReal_mul_I_sub_one_le_aux (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have hpi_ge_two : (2 : ℝ) ≤ Real.pi := by
    have h1 := sin_le_self_nonneg (show 0 ≤ Real.pi / 2 by positivity)
    rw [Real.sin_pi_div_two] at h1
    linarith
  have habs_sin : ∀ x : ℝ, |Real.sin x| ≤ |x| := fun x => by
    have hnonneg : ∀ y : ℝ, 0 ≤ y → |Real.sin y| ≤ y := fun y hy => by
      by_cases hpi : y ≤ Real.pi
      · rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hy hpi)]
        exact sin_le_self_nonneg hy
      · have h1 := Real.abs_sin_le_one y
        linarith
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx]; exact hnonneg x hx
    · have hnx : 0 ≤ -x := by linarith
      rw [abs_of_neg (lt_of_not_ge hx), ← abs_neg, ← Real.sin_neg]
      exact hnonneg (-x) hnx
  have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |θ| ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im, sub_zero]
    have htrig : (Real.cos θ - 1) * (Real.cos θ - 1) + Real.sin θ * Real.sin θ =
        4 * (Real.sin (θ / 2)) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq θ
      have h2 := Real.cos_two_mul (θ / 2)
      have hsc2 := Real.sin_sq_add_cos_sq (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h2
      nlinarith
    rw [htrig]
    have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := habs_sin (θ / 2)
    have hsq2 : (Real.sin (θ / 2)) ^ 2 ≤ (θ / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
    rw [sq_abs]
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq

private lemma norm_exp_neg_two_mul_I_sub_one (φ : ℝ) :
    ‖Complex.exp (((-(2 * φ) : ℝ) : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin φ| := by
  have hsq : ‖Complex.exp (((-(2 * φ) : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 =
      (2 * |Real.sin φ|) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im, sub_zero,
      Real.cos_neg, Real.sin_neg]
    have hsc := Real.sin_sq_add_cos_sq (2 * φ)
    have h2 := Real.cos_two_mul φ
    have hsc1 := Real.sin_sq_add_cos_sq φ
    rw [mul_pow, sq_abs]
    nlinarith
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private lemma sin_sq_add_sin_sq_add_ge (θ α : ℝ) :
    1 - |Real.cos α| ≤ (Real.sin θ) ^ 2 + (Real.sin (θ + α)) ^ 2 := by
  have h1 : (Real.sin θ) ^ 2 = (1 - Real.cos (2 * θ)) / 2 := by
    have h := Real.cos_two_mul θ
    have hsc := Real.sin_sq_add_cos_sq θ
    linarith
  have h2 : (Real.sin (θ + α)) ^ 2 = (1 - Real.cos (2 * θ + 2 * α)) / 2 := by
    have h := Real.cos_two_mul (θ + α)
    have hsc := Real.sin_sq_add_cos_sq (θ + α)
    rw [show 2 * (θ + α) = 2 * θ + 2 * α by ring] at h
    linarith
  have hsum : Real.cos (2 * θ) + Real.cos (2 * θ + 2 * α) =
      2 * Real.cos (2 * θ + α) * Real.cos α := by
    have ha := Real.cos_sub (2 * θ + α) α
    have hb := Real.cos_add (2 * θ + α) α
    rw [show (2 * θ + α) - α = 2 * θ by ring] at ha
    rw [show (2 * θ + α) + α = 2 * θ + 2 * α by ring] at hb
    linarith
  have hprod : Real.cos (2 * θ + α) * Real.cos α ≤ |Real.cos α| := by
    calc Real.cos (2 * θ + α) * Real.cos α
        ≤ |Real.cos (2 * θ + α) * Real.cos α| := le_abs_self _
      _ = |Real.cos (2 * θ + α)| * |Real.cos α| := abs_mul _ _
      _ ≤ 1 * |Real.cos α| := mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)
      _ = |Real.cos α| := one_mul _
  linarith

private def channelAlpha (L M : ℕ) : ℝ :=
  Real.pi * ((2 * M + 1 : ℕ) : ℝ) / ((4 * L + 2 : ℕ) : ℝ)

private lemma channel_occ_window (L : ℕ) (hL : 1 ≤ L) (t_perp : ℝ) (ht : |t_perp| < 1 / 4)
    (kp : Fin (2 * L + 2) × Fin (2 * L + 2)) :
    ∃ M : ℕ, M ≤ 2 * L ∧
      (∀ k₃ : Fin (4 * L + 2),
        bDisp3D L t_perp (kp.1, kp.2, k₃) ≤ 0 ↔ k₃.val ≤ M ∨ 4 * L + 2 ≤ k₃.val + M) ∧
      3 * (4 * L + 2) ≤ 10 * (2 * M + 1) ∧
      10 * (2 * M + 1) ≤ 7 * (4 * L + 2) := by
  classical
  set μ : ℝ := -t_perp * bCos1D (2 * L + 2) kp.1 - t_perp * bCos1D (2 * L + 2) kp.2
  have hμ_abs : |μ| < 1 := by
    have hc1 : |bCos1D (2 * L + 2) kp.1| ≤ 2 := by
      unfold bCos1D
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [Real.abs_cos_le_one (2 * Real.pi * (kp.1.val : ℝ) / ((2 * L + 2 : ℕ) : ℝ))]
    have hc2 : |bCos1D (2 * L + 2) kp.2| ≤ 2 := by
      unfold bCos1D
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [Real.abs_cos_le_one (2 * Real.pi * (kp.2.val : ℝ) / ((2 * L + 2 : ℕ) : ℝ))]
    have hμ_eq : μ = -(t_perp * bCos1D (2 * L + 2) kp.1) + -(t_perp * bCos1D (2 * L + 2) kp.2) := by
      ring
    rw [hμ_eq]
    have h1 : |-(t_perp * bCos1D (2 * L + 2) kp.1)| ≤ 2 * |t_perp| := by
      rw [abs_neg, abs_mul]
      nlinarith [abs_nonneg t_perp]
    have h2 : |-(t_perp * bCos1D (2 * L + 2) kp.2)| ≤ 2 * |t_perp| := by
      rw [abs_neg, abs_mul]
      nlinarith [abs_nonneg t_perp]
    have htri := abs_add_le (-(t_perp * bCos1D (2 * L + 2) kp.1))
      (-(t_perp * bCos1D (2 * L + 2) kp.2))
    linarith
  have hμ_lo : -1 < μ := (abs_lt.mp hμ_abs).1
  have hμ_hi : μ < 1 := (abs_lt.mp hμ_abs).2
  have hdisp_iff : ∀ k₃ : Fin (4 * L + 2),
      bDisp3D L t_perp (kp.1, kp.2, k₃) ≤ 0 ↔
        -(bCos1D (4 * L + 2) k₃) ≤ -μ := fun k₃ => by
    unfold bDisp3D
    constructor <;> intro h <;> linarith
  have hNpos : (0 : ℝ) < ((4 * L + 2 : ℕ) : ℝ) := by positivity
  let S : Finset (Fin (2 * L + 2)) :=
    Finset.univ.filter fun k : Fin (2 * L + 2) =>
      -(bCos1D (4 * L + 2) ⟨k.val, by omega⟩) ≤ -μ
  have h0_mem : (⟨0, by omega⟩ : Fin (2 * L + 2)) ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    show -(2 * Real.cos (2 * Real.pi * ((0 : ℕ) : ℝ) / ((4 * L + 2 : ℕ) : ℝ))) ≤ -μ
    simp only [Nat.cast_zero, mul_zero, zero_div, Real.cos_zero, mul_one]
    linarith
  let Mfin : Fin (2 * L + 2) := S.max' ⟨⟨0, by omega⟩, h0_mem⟩
  let M : ℕ := Mfin.val
  have hM_mem : Mfin ∈ S := Finset.max'_mem S ⟨⟨0, by omega⟩, h0_mem⟩
  have hM_cond : -(bCos1D (4 * L + 2) ⟨M, by omega⟩) ≤ -μ := (Finset.mem_filter.mp hM_mem).2
  have hM_max : ∀ k : Fin (2 * L + 2), k ∈ S → k.val ≤ M := fun k hk =>
    Fin.le_iff_val_le_val.mp (Finset.le_max' S k hk)
  have htop_not : (⟨2 * L + 1, by omega⟩ : Fin (2 * L + 2)) ∉ S := by
    intro hmem
    have hle : -(2 * Real.cos (2 * Real.pi * ((2 * L + 1 : ℕ) : ℝ) / ((4 * L + 2 : ℕ) : ℝ))) ≤ -μ :=
      (Finset.mem_filter.mp hmem).2
    have harg : 2 * Real.pi * ((2 * L + 1 : ℕ) : ℝ) / ((4 * L + 2 : ℕ) : ℝ) = Real.pi := by
      have hval : ((4 * L + 2 : ℕ) : ℝ) = 2 * ((2 * L + 1 : ℕ) : ℝ) := by push_cast; ring
      have hne : ((2 * L + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [hval]; field_simp [hne]
    rw [harg, Real.cos_pi] at hle
    linarith
  have hM_le_2L : M ≤ 2 * L := by
    have hne : Mfin ≠ ⟨2 * L + 1, by omega⟩ := fun h => htop_not (h ▸ hM_mem)
    have hlt := Mfin.isLt
    have hval : M ≠ 2 * L + 1 := fun h => hne (Fin.ext h)
    omega
  have hmono_cos : ∀ (a b : ℕ), a ≤ b → b ≤ 2 * L + 1 →
      Real.cos (2 * Real.pi * (b : ℝ) / ((4 * L + 2 : ℕ) : ℝ)) ≤
        Real.cos (2 * Real.pi * (a : ℝ) / ((4 * L + 2 : ℕ) : ℝ)) := by
    intro a b hab hb
    have hθa0 : 0 ≤ 2 * Real.pi * (a : ℝ) / ((4 * L + 2 : ℕ) : ℝ) := by positivity
    have hθb_pi : 2 * Real.pi * (b : ℝ) / ((4 * L + 2 : ℕ) : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ hNpos]
      have hbr : (b : ℝ) ≤ 2 * (L : ℝ) + 1 := by exact_mod_cast hb
      have hNval : ((4 * L + 2 : ℕ) : ℝ) = 4 * (L : ℝ) + 2 := by push_cast; ring
      rw [hNval]; nlinarith [Real.pi_pos]
    have hθab : 2 * Real.pi * (a : ℝ) / ((4 * L + 2 : ℕ) : ℝ) ≤
        2 * Real.pi * (b : ℝ) / ((4 * L + 2 : ℕ) : ℝ) := by
      apply div_le_div_of_nonneg_right _ hNpos.le
      have har : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
      nlinarith [Real.pi_pos]
    exact Real.strictAntiOn_cos.antitoneOn ⟨hθa0, hθab.trans hθb_pi⟩
      ⟨hθa0.trans hθab, hθb_pi⟩ hθab
  have hcos_symm : ∀ (k₃ : Fin (4 * L + 2)) (_hk3 : 2 * L + 2 ≤ k₃.val),
      bCos1D (4 * L + 2) k₃ =
        bCos1D (4 * L + 2) ⟨4 * L + 2 - k₃.val, by omega⟩ := by
    intro k₃ hk3
    unfold bCos1D
    congr 1
    have hlt := k₃.isLt
    have harg : 2 * Real.pi * (k₃.val : ℝ) / ((4 * L + 2 : ℕ) : ℝ) =
        2 * Real.pi - 2 * Real.pi * ((4 * L + 2 - k₃.val : ℕ) : ℝ) / ((4 * L + 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hlt.le]
      field_simp [hNpos.ne']
      ring
    rw [harg, Real.cos_two_pi_sub]
  have hiff : ∀ k₃ : Fin (4 * L + 2),
      bDisp3D L t_perp (kp.1, kp.2, k₃) ≤ 0 ↔ k₃.val ≤ M ∨ 4 * L + 2 ≤ k₃.val + M := by
    intro k₃
    rw [hdisp_iff]
    by_cases hle : k₃.val ≤ 2 * L + 1
    · have hright : ¬ (4 * L + 2 ≤ k₃.val + M) := by omega
      simp only [hright, or_false]
      constructor
      · intro h
        exact hM_max ⟨k₃.val, by omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      · intro hleM
        have hcos := hmono_cos k₃.val M hleM (by omega)
        unfold bCos1D at hM_cond ⊢
        linarith
    · have hgt : 2 * L + 2 ≤ k₃.val := by omega
      have hleft : ¬ (k₃.val ≤ M) := by omega
      simp only [hleft, false_or]
      rw [hcos_symm k₃ hgt]
      set k' : ℕ := 4 * L + 2 - k₃.val
      have hk'_le : k' ≤ 2 * L + 1 := by omega
      have hk'_iff : 4 * L + 2 ≤ k₃.val + M ↔ k' ≤ M := by
        have := k₃.isLt; omega
      rw [hk'_iff]
      constructor
      · intro h
        exact hM_max ⟨k', by omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      · intro hleM
        have hcos := hmono_cos k' M hleM (by omega)
        unfold bCos1D at hM_cond ⊢
        linarith
  have hM_lo : (4 * L + 2) / 6 ≤ M := by
    let klo : ℕ := (4 * L + 2) / 6
    have hklo_le : klo ≤ 2 * L + 1 := by omega
    have hklo_mem : (⟨klo, by omega⟩ : Fin (2 * L + 2)) ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      show -(2 * Real.cos (2 * Real.pi * (klo : ℝ) / ((4 * L + 2 : ℕ) : ℝ))) ≤ -μ
      have hθ0 : 0 ≤ 2 * Real.pi * (klo : ℝ) / ((4 * L + 2 : ℕ) : ℝ) := by positivity
      have hθ_pi3 : 2 * Real.pi * (klo : ℝ) / ((4 * L + 2 : ℕ) : ℝ) ≤ Real.pi / 3 := by
        rw [div_le_iff₀ hNpos]
        have h6 : 6 * klo ≤ 4 * L + 2 := by omega
        have h6r : 6 * (klo : ℝ) ≤ ((4 * L + 2 : ℕ) : ℝ) := by exact_mod_cast h6
        nlinarith [Real.pi_pos]
      have hcos_ge : Real.cos (Real.pi / 3) ≤
          Real.cos (2 * Real.pi * (klo : ℝ) / ((4 * L + 2 : ℕ) : ℝ)) :=
        Real.strictAntiOn_cos.antitoneOn ⟨hθ0, hθ_pi3.trans (by linarith [Real.pi_pos])⟩
          ⟨by positivity, by linarith [Real.pi_pos]⟩ hθ_pi3
      rw [Real.cos_pi_div_three] at hcos_ge
      linarith
    exact hM_max ⟨klo, by omega⟩ hklo_mem
  have hM_hi : 3 * M < 4 * L + 2 := by
    by_contra hge
    push Not at hge
    have hθ_ge : 2 * Real.pi / 3 ≤ 2 * Real.pi * (M : ℝ) / ((4 * L + 2 : ℕ) : ℝ) := by
      rw [le_div_iff₀ hNpos]
      have h3r : ((4 * L + 2 : ℕ) : ℝ) ≤ 3 * (M : ℝ) := by exact_mod_cast hge
      nlinarith [Real.pi_pos]
    have hθ_le : 2 * Real.pi * (M : ℝ) / ((4 * L + 2 : ℕ) : ℝ) ≤ Real.pi := by
      rw [div_le_iff₀ hNpos]
      have hMr : (M : ℝ) ≤ 2 * (L : ℝ) + 1 := by exact_mod_cast (by omega : M ≤ 2 * L + 1)
      have hNval : ((4 * L + 2 : ℕ) : ℝ) = 4 * (L : ℝ) + 2 := by push_cast; ring
      rw [hNval]; nlinarith [Real.pi_pos]
    have hcos_le : Real.cos (2 * Real.pi * (M : ℝ) / ((4 * L + 2 : ℕ) : ℝ)) ≤
        Real.cos (2 * Real.pi / 3) :=
      Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith [Real.pi_pos]⟩
        ⟨by positivity, hθ_le⟩ hθ_ge
    have hcos_2pi3 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
      rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]
    rw [hcos_2pi3] at hcos_le
    unfold bCos1D at hM_cond
    linarith
  exact ⟨M, hM_le_2L, hiff, by omega, by omega⟩

private lemma channelProj_entry_lower_bound (L : ℕ) (hL : 1 ≤ L) (t_perp : ℝ)
    (kp : Fin (2 * L + 2) × Fin (2 * L + 2)) (M : ℕ) (hM : M ≤ 2 * L)
    (hiff : ∀ k₃ : Fin (4 * L + 2),
      bDisp3D L t_perp (kp.1, kp.2, k₃) ≤ 0 ↔ k₃.val ≤ M ∨ 4 * L + 2 ≤ k₃.val + M)
    (x₃ y₃ : Fin (4 * L + 2)) (r : ℕ) (hdiff : y₃.val = x₃.val + r) :
    |Real.sin (channelAlpha L M * (r : ℝ))| ≤
      Real.pi * (r : ℝ) * ‖channelProj L t_perp kp x₃ y₃‖ := by
  classical
  set S_occ : Finset (Fin (4 * L + 2)) :=
    Finset.univ.filter fun k₃ : Fin (4 * L + 2) => k₃.val ≤ M ∨ 4 * L + 2 - M ≤ k₃.val
  have hP_xy : ((4 * L + 2 : ℕ) : ℂ) * channelProj L t_perp kp x₃ y₃ =
      ∑ k₃ ∈ S_occ, bPhase (4 * L + 2) (-(r : ℤ) * (k₃.val : ℤ)) := by
    unfold channelProj
    have hNne : ((4 * L + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← mul_assoc, mul_inv_cancel₀ hNne, one_mul, ← Finset.sum_filter]
    have hfilt : (Finset.univ.filter fun k₃ : Fin (4 * L + 2) =>
        bDisp3D L t_perp (kp.1, kp.2, k₃) ≤ 0) = S_occ := by
      ext k₃
      simp only [S_occ, Finset.mem_filter, Finset.mem_univ, true_and, hiff]
      omega
    rw [hfilt]
    refine Finset.sum_congr rfl fun k₃ _ => ?_
    congr 1
    have hxy : (y₃.val : ℤ) = (x₃.val : ℤ) + (r : ℤ) := by exact_mod_cast hdiff
    rw [hxy]; ring
  let φ : ℕ → Fin (4 * L + 2) := fun j =>
    ⟨(4 * L + 2 - M + j) % (4 * L + 2), Nat.mod_lt _ (by omega)⟩
  have hφ_inj : Set.InjOn φ ↑(Finset.range (2 * M + 1)) := by
    intro a ha b hb hab
    have ha' : a < 2 * M + 1 := Finset.mem_range.mp (Finset.mem_coe.mp ha)
    have hb' : b < 2 * M + 1 := Finset.mem_range.mp (Finset.mem_coe.mp hb)
    have hv := congrArg Fin.val hab
    simp only [φ] at hv
    by_cases haM : a < M <;> by_cases hbM : b < M
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [Nat.mod_eq_of_lt (by omega),
        show 4 * L + 2 - M + b = (b - M) + (4 * L + 2) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [show 4 * L + 2 - M + a = (a - M) + (4 * L + 2) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [show 4 * L + 2 - M + a = (a - M) + (4 * L + 2) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega),
        show 4 * L + 2 - M + b = (b - M) + (4 * L + 2) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hφ_img : Finset.image φ (Finset.range (2 * M + 1)) = S_occ := by
    ext k
    simp only [Finset.mem_image, Finset.mem_range, S_occ, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩
      by_cases hjM : j < M
      · right
        have hval : (φ j).val = 4 * L + 2 - M + j := Nat.mod_eq_of_lt (by omega)
        omega
      · left
        have hval : (φ j).val = j - M := by
          simp only [φ]
          rw [show 4 * L + 2 - M + j = (j - M) + (4 * L + 2) by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        omega
    · intro hk
      rcases hk with hk | hk
      · refine ⟨k.val + M, by omega, Fin.ext ?_⟩
        simp only [φ]
        rw [show 4 * L + 2 - M + (k.val + M) = k.val + (4 * L + 2) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      · refine ⟨k.val - (4 * L + 2 - M), by have := k.isLt; omega, Fin.ext ?_⟩
        simp only [φ]
        have := k.isLt
        rw [show 4 * L + 2 - M + (k.val - (4 * L + 2 - M)) = k.val by omega,
          Nat.mod_eq_of_lt (by omega)]
  set q : ℂ := bPhase (4 * L + 2) (-(r : ℤ))
  have hsum_geom : ∑ k ∈ S_occ, bPhase (4 * L + 2) (-(r : ℤ) * (k.val : ℤ)) =
      bPhase (4 * L + 2) ((r : ℤ) * (M : ℤ)) * ∑ j ∈ Finset.range (2 * M + 1), q ^ j := by
    rw [← hφ_img, Finset.sum_image
      (f := fun k : Fin (4 * L + 2) => bPhase (4 * L + 2) (-(r : ℤ) * (k.val : ℤ)))
      (fun a ha b hb h => hφ_inj ha hb h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < 2 * M + 1 := Finset.mem_range.mp hj
    rw [← bPhase_mul_nat, ← bPhase_add]
    by_cases hjM : j < M
    · have hval : (φ j).val = 4 * L + 2 - M + j := Nat.mod_eq_of_lt (by omega)
      rw [hval]
      have hsub_z : ((4 * L + 2 - M + j : ℕ) : ℤ) =
          ((4 * L + 2 : ℕ) : ℤ) - (M : ℤ) + (j : ℤ) := by omega
      have harg : -(r : ℤ) * ((4 * L + 2 - M + j : ℕ) : ℤ) =
          ((r : ℤ) * (M : ℤ) + -(r : ℤ) * (j : ℤ)) + (-(r : ℤ)) * ((4 * L + 2 : ℕ) : ℤ) := by
        rw [hsub_z]; ring
      rw [harg, bPhase_add_mul_period (by omega)]
    · have hval : (φ j).val = j - M := by
        simp only [φ]
        rw [show 4 * L + 2 - M + j = (j - M) + (4 * L + 2) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [hval]
      congr 1
      have : ((j - M : ℕ) : ℤ) = (j : ℤ) - (M : ℤ) := by omega
      rw [this]; ring
  set α : ℝ := channelAlpha L M
  have hq_pow : q ^ (2 * M + 1) = Complex.exp (((-(2 * (α * (r : ℝ))) : ℝ) : ℂ) * Complex.I) := by
    rw [← bPhase_mul_nat]
    unfold bPhase
    congr 2
    simp only [α, channelAlpha]
    push_cast
    ring
  have hprod : ((4 * L + 2 : ℕ) : ℂ) * channelProj L t_perp kp x₃ y₃ * (q - 1) =
      bPhase (4 * L + 2) ((r : ℤ) * (M : ℤ)) * (q ^ (2 * M + 1) - 1) := by
    rw [hP_xy, hsum_geom, mul_assoc, geom_sum_mul]
  have hnorm_eq : ((4 * L + 2 : ℕ) : ℝ) * ‖channelProj L t_perp kp x₃ y₃‖ * ‖q - 1‖ =
      2 * |Real.sin (α * (r : ℝ))| := by
    have h1 := congrArg norm hprod
    simp only [norm_mul, Complex.norm_natCast, bPhase_norm, one_mul, hq_pow,
      norm_exp_neg_two_mul_I_sub_one] at h1
    exact h1
  have hq_le : ‖q - 1‖ ≤ 2 * Real.pi * (r : ℝ) / ((4 * L + 2 : ℕ) : ℝ) := by
    have h1 := norm_exp_ofReal_mul_I_sub_one_le_aux
      (2 * Real.pi * ((-(r : ℤ) : ℤ) : ℝ) / ((4 * L + 2 : ℕ) : ℝ))
    have habs : |2 * Real.pi * ((-(r : ℤ) : ℤ) : ℝ) / ((4 * L + 2 : ℕ) : ℝ)| =
        2 * Real.pi * (r : ℝ) / ((4 * L + 2 : ℕ) : ℝ) := by
      have hneg : 2 * Real.pi * ((-(r : ℤ) : ℤ) : ℝ) / ((4 * L + 2 : ℕ) : ℝ) =
          -(2 * Real.pi * (r : ℝ) / ((4 * L + 2 : ℕ) : ℝ)) := by push_cast; ring
      rw [hneg, abs_neg, abs_of_nonneg (by positivity)]
    exact h1.trans habs.le
  have hNpos : (0 : ℝ) < ((4 * L + 2 : ℕ) : ℝ) := by positivity
  have h2_le : 2 * |Real.sin (α * (r : ℝ))| ≤
      2 * Real.pi * (r : ℝ) * ‖channelProj L t_perp kp x₃ y₃‖ := by
    calc 2 * |Real.sin (α * (r : ℝ))|
        = ((4 * L + 2 : ℕ) : ℝ) * ‖channelProj L t_perp kp x₃ y₃‖ * ‖q - 1‖ := hnorm_eq.symm
      _ ≤ ((4 * L + 2 : ℕ) : ℝ) * ‖channelProj L t_perp kp x₃ y₃‖ *
            (2 * Real.pi * (r : ℝ) / ((4 * L + 2 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hq_le (by positivity)
      _ = 2 * Real.pi * (r : ℝ) * ‖channelProj L t_perp kp x₃ y₃‖ := by
          field_simp [hNpos.ne']
  linarith

private lemma sum_range_two_mul (k : ℕ) (f : ℕ → ℝ) :
    ∑ t ∈ Finset.range (2 * k), f t = ∑ m ∈ Finset.range k, (f (2 * m) + f (2 * m + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, add_assoc]

private lemma channelProj_cut_sum_lower_bound (L : ℕ) (hL : 1 ≤ L) (t_perp : ℝ)
    (ht : |t_perp| < 1 / 4) (kp : Fin (2 * L + 2) × Fin (2 * L + 2)) :
    oddHarmonicSum (L / 2) ≤
      8 * Real.pi ^ 2 *
        ∑ x₃ ∈ ringInterval L, ∑ y₃ ∈ (ringInterval L)ᶜ, ‖channelProj L t_perp kp x₃ y₃‖ ^ 2 := by
  classical
  obtain ⟨M, hM, hiff, hlo, hhi⟩ := channel_occ_window L hL t_perp ht kp
  set α : ℝ := channelAlpha L M
  have hNpos : (0 : ℝ) < ((4 * L + 2 : ℕ) : ℝ) := by positivity
  have hα_lo : Real.pi / 4 ≤ α := by
    rw [show α = Real.pi * ((2 * M + 1 : ℕ) : ℝ) / ((4 * L + 2 : ℕ) : ℝ) from rfl,
      le_div_iff₀ hNpos]
    have h4r : ((4 * L + 2 : ℕ) : ℝ) ≤ 4 * ((2 * M + 1 : ℕ) : ℝ) := by
      have : 4 * L + 2 ≤ 4 * (2 * M + 1) := by omega
      exact_mod_cast this
    nlinarith [Real.pi_pos]
  have hα_hi : α ≤ 3 * Real.pi / 4 := by
    rw [show α = Real.pi * ((2 * M + 1 : ℕ) : ℝ) / ((4 * L + 2 : ℕ) : ℝ) from rfl,
      div_le_iff₀ hNpos]
    have h4r : 4 * ((2 * M + 1 : ℕ) : ℝ) ≤ 3 * ((4 * L + 2 : ℕ) : ℝ) := by
      have : 4 * (2 * M + 1) ≤ 3 * (4 * L + 2) := by omega
      exact_mod_cast this
    nlinarith [Real.pi_pos]
  have hcos_le : |Real.cos α| ≤ 3 / 4 := by
    have h1 : Real.cos α ≤ Real.cos (Real.pi / 4) :=
      Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hα_lo
    have h2 : Real.cos (3 * Real.pi / 4) ≤ Real.cos α :=
      Real.strictAntiOn_cos.antitoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ hα_hi
    have h3 : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
      rw [show (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_four]
    rw [Real.cos_pi_div_four] at h1
    rw [h3] at h2
    have hsqrt : Real.sqrt 2 / 2 ≤ 3 / 4 := by
      have hsq : (Real.sqrt 2) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      have hs : Real.sqrt 2 ≤ 3 / 2 := (sq_le_sq₀ (Real.sqrt_nonneg 2) (by norm_num)).mp hsq
      linarith
    rw [abs_le]
    constructor <;> linarith
  let idx : Finset ((_ : ℕ) × ℕ) :=
    (Finset.range (2 * (L / 2))).sigma fun t => Finset.range (t + 1)
  let embed : ((_ : ℕ) × ℕ) → Fin (4 * L + 2) × Fin (4 * L + 2) := fun p =>
    if h : p.1 < 2 * (L / 2) ∧ p.2 < p.1 + 1 then
      (⟨L - (p.1 + 1) + p.2, by omega⟩, ⟨L + p.2, by omega⟩)
    else (⟨0, by omega⟩, ⟨0, by omega⟩)
  have hmaps : ∀ p ∈ idx, embed p ∈ ringInterval L ×ˢ (ringInterval L)ᶜ := by
    intro p hp
    simp only [idx, Finset.mem_sigma, Finset.mem_range] at hp
    simp only [embed, hp, and_self, dite_true, Finset.mem_product, ringInterval,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
    omega
  have hinj : Set.InjOn embed ↑idx := by
    rintro ⟨t1, j1⟩ hp ⟨t2, j2⟩ hq hpq
    simp only [Finset.mem_coe, idx, Finset.mem_sigma, Finset.mem_range] at hp hq
    simp only [embed, hp, hq, and_self, dite_true, Prod.mk.injEq, Fin.ext_iff] at hpq
    simp only [Sigma.mk.injEq, heq_eq_eq]
    exact ⟨by omega, by omega⟩
  have hterm_ge : ∀ p ∈ idx,
      (Real.sin (α * ((p.1 + 1 : ℕ) : ℝ))) ^ 2 / (Real.pi ^ 2 * ((p.1 + 1 : ℕ) : ℝ) ^ 2) ≤
        ‖channelProj L t_perp kp (embed p).1 (embed p).2‖ ^ 2 := by
    intro p hp
    simp only [idx, Finset.mem_sigma, Finset.mem_range] at hp
    have h1 := channelProj_entry_lower_bound L hL t_perp kp M hM hiff (embed p).1 (embed p).2
      (p.1 + 1) (by simp only [embed, hp, and_self, dite_true]; omega)
    have hden_pos : 0 < Real.pi * ((p.1 + 1 : ℕ) : ℝ) := by positivity
    have hdiv : |Real.sin (α * ((p.1 + 1 : ℕ) : ℝ))| / (Real.pi * ((p.1 + 1 : ℕ) : ℝ)) ≤
        ‖channelProj L t_perp kp (embed p).1 (embed p).2‖ :=
      (div_le_iff₀ hden_pos).mpr (by linarith)
    have hsq := pow_le_pow_left₀ (by positivity) hdiv 2
    rw [div_pow, sq_abs, mul_pow] at hsq
    exact hsq
  have hpair : ∀ m : ℕ,
      (1 / (8 * Real.pi ^ 2)) * ((1 : ℝ) / (2 * (m : ℝ) + 1)) ≤
        (Real.sin (α * ((2 * m + 1 : ℕ) : ℝ))) ^ 2 / (Real.pi ^ 2 * ((2 * m + 1 : ℕ) : ℝ)) +
        (Real.sin (α * ((2 * m + 1 + 1 : ℕ) : ℝ))) ^ 2 / (Real.pi ^ 2 * ((2 * m + 1 + 1 : ℕ) : ℝ)) := by
    intro m
    have hm1_pos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
    have hm2_pos : (0 : ℝ) < 2 * (m : ℝ) + 2 := by positivity
    have hpi2 : (0 : ℝ) < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    have hcast2 : ((2 * m + 1 + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 2 := by push_cast; ring
    have htrig := sin_sq_add_sin_sq_add_ge (α * ((2 * m + 1 : ℕ) : ℝ)) α
    have harg : α * ((2 * m + 1 : ℕ) : ℝ) + α = α * (2 * (m : ℝ) + 2) := by
      push_cast; ring
    rw [harg] at htrig
    have hsum_sin : (1 / 4 : ℝ) ≤ (Real.sin (α * ((2 * m + 1 : ℕ) : ℝ))) ^ 2 +
        (Real.sin (α * (2 * (m : ℝ) + 2))) ^ 2 := by linarith
    have hfirst : (Real.sin (α * ((2 * m + 1 : ℕ) : ℝ))) ^ 2 / (Real.pi ^ 2 * (2 * (m : ℝ) + 2)) ≤
        (Real.sin (α * ((2 * m + 1 : ℕ) : ℝ))) ^ 2 / (Real.pi ^ 2 * ((2 * m + 1 : ℕ) : ℝ)) := by
      apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      push_cast; nlinarith
    rw [hcast2]
    have hcomb : ((1 / 4 : ℝ)) / (Real.pi ^ 2 * (2 * (m : ℝ) + 2)) ≤
        (Real.sin (α * ((2 * m + 1 : ℕ) : ℝ))) ^ 2 / (Real.pi ^ 2 * (2 * (m : ℝ) + 2)) +
        (Real.sin (α * (2 * (m : ℝ) + 2))) ^ 2 / (Real.pi ^ 2 * (2 * (m : ℝ) + 2)) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right hsum_sin (by positivity)
    have hden_le : 2 * (m : ℝ) + 2 ≤ 2 * (2 * (m : ℝ) + 1) := by linarith
    have hfinal : (1 / (8 * Real.pi ^ 2)) * ((1 : ℝ) / (2 * (m : ℝ) + 1)) ≤
        (1 / 4 : ℝ) / (Real.pi ^ 2 * (2 * (m : ℝ) + 2)) := by
      rw [show (1 / (8 * Real.pi ^ 2)) * ((1 : ℝ) / (2 * (m : ℝ) + 1)) =
          (1 / 4 : ℝ) / (Real.pi ^ 2 * (2 * (2 * (m : ℝ) + 1))) by
        field_simp [hpi2.ne', hm1_pos.ne']; ring]
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      nlinarith
    linarith
  have hmain : (1 / (8 * Real.pi ^ 2)) * oddHarmonicSum (L / 2) ≤
      ∑ x₃ ∈ ringInterval L, ∑ y₃ ∈ (ringInterval L)ᶜ, ‖channelProj L t_perp kp x₃ y₃‖ ^ 2 := by
    calc (1 / (8 * Real.pi ^ 2)) * oddHarmonicSum (L / 2)
        = ∑ m ∈ Finset.range (L / 2), (1 / (8 * Real.pi ^ 2)) * ((1 : ℝ) / (2 * (m : ℝ) + 1)) := by
          unfold oddHarmonicSum; rw [Finset.mul_sum]
      _ ≤ ∑ m ∈ Finset.range (L / 2),
            ((Real.sin (α * ((2 * m + 1 : ℕ) : ℝ))) ^ 2 / (Real.pi ^ 2 * ((2 * m + 1 : ℕ) : ℝ)) +
             (Real.sin (α * ((2 * m + 1 + 1 : ℕ) : ℝ))) ^ 2 /
               (Real.pi ^ 2 * ((2 * m + 1 + 1 : ℕ) : ℝ))) :=
          Finset.sum_le_sum fun m _ => hpair m
      _ = ∑ t ∈ Finset.range (2 * (L / 2)),
            (Real.sin (α * ((t + 1 : ℕ) : ℝ))) ^ 2 / (Real.pi ^ 2 * ((t + 1 : ℕ) : ℝ)) :=
          (sum_range_two_mul (L / 2) (fun t =>
            (Real.sin (α * ((t + 1 : ℕ) : ℝ))) ^ 2 / (Real.pi ^ 2 * ((t + 1 : ℕ) : ℝ)))).symm
      _ = ∑ t ∈ Finset.range (2 * (L / 2)), ∑ _j ∈ Finset.range (t + 1),
            (Real.sin (α * ((t + 1 : ℕ) : ℝ))) ^ 2 / (Real.pi ^ 2 * ((t + 1 : ℕ) : ℝ) ^ 2) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hne : ((t + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
          field_simp [hne, hpi]
      _ = ∑ p ∈ idx,
            (Real.sin (α * ((p.1 + 1 : ℕ) : ℝ))) ^ 2 / (Real.pi ^ 2 * ((p.1 + 1 : ℕ) : ℝ) ^ 2) := by
          rw [Finset.sum_sigma']
      _ ≤ ∑ p ∈ idx, ‖channelProj L t_perp kp (embed p).1 (embed p).2‖ ^ 2 :=
          Finset.sum_le_sum hterm_ge
      _ = ∑ q ∈ Finset.image embed idx, ‖channelProj L t_perp kp q.1 q.2‖ ^ 2 :=
          (Finset.sum_image (f := fun q : Fin (4 * L + 2) × Fin (4 * L + 2) =>
            ‖channelProj L t_perp kp q.1 q.2‖ ^ 2) (fun a ha b hb h => hinj ha hb h)).symm
      _ ≤ ∑ q ∈ ringInterval L ×ˢ (ringInterval L)ᶜ, ‖channelProj L t_perp kp q.1 q.2‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
            (fun _ _ _ => sq_nonneg _)
      _ = ∑ x₃ ∈ ringInterval L, ∑ y₃ ∈ (ringInterval L)ᶜ, ‖channelProj L t_perp kp x₃ y₃‖ ^ 2 :=
          Finset.sum_product _ _ _
  have hpi8 : 0 < 8 * Real.pi ^ 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hmain hpi8.le
  have hcancel : 8 * Real.pi ^ 2 * ((1 / (8 * Real.pi ^ 2)) * oddHarmonicSum (L / 2)) =
      oddHarmonicSum (L / 2) := by
    field_simp [hpi8.ne']
  linarith

theorem weaklyCoupled_bundle_3d_slab_log_lower_bound
    (L : ℕ) (hL : 1 ≤ L) (t_perp : ℝ) (ht : |t_perp| < 1 / 4) :
    (Real.log 2 / (2 * Real.pi ^ 2)) * ((2 * L + 2 : ℕ) : ℝ) ^ 2 * oddHarmonicSum (L / 2) ≤
      fermiTraceFunctional (fermiProj (weaklyCoupledBundle3DHam L t_perp) 0)
        (bundleSlab3D L) ∧
    (Real.log 2 / (4 * Real.pi ^ 2)) * ((2 * L + 2 : ℕ) : ℝ) ^ 2 * Real.log (L : ℝ) ≤
      fermiTraceFunctional (fermiProj (weaklyCoupledBundle3DHam L t_perp) 0)
        (bundleSlab3D L) ∧
    ∀ {n : ℕ} (ord : BundleSite3D L ≃ Fin n),
      (Real.log 2 / (2 * Real.pi ^ 2)) * ((2 * L + 2 : ℕ) : ℝ) ^ 2 * oddHarmonicSum (L / 2) ≤
        Sᵥₙ (fermiSeaReducedState ord (fermiProj (weaklyCoupledBundle3DHam L t_perp) 0)
          (fermiProj_isOrthogonalProj _ (weaklyCoupledBundle3DHam_isHermitian L t_perp) 0)
          (bundleSlab3D L)) ∧
      (Real.log 2 / (4 * Real.pi ^ 2)) * ((2 * L + 2 : ℕ) : ℝ) ^ 2 * Real.log (L : ℝ) ≤
        Sᵥₙ (fermiSeaReducedState ord (fermiProj (weaklyCoupledBundle3DHam L t_perp) 0)
          (fermiProj_isOrthogonalProj _ (weaklyCoupledBundle3DHam_isHermitian L t_perp) 0)
          (bundleSlab3D L)) := by
  have hP := fermiProj_isOrthogonalProj _ (weaklyCoupledBundle3DHam_isHermitian L t_perp) 0
  have hbil := (fermiTraceFunctional_bilateral_bounds
    (fermiProj (weaklyCoupledBundle3DHam L t_perp) 0) hP (bundleSlab3D L)).1
  have hpars := weaklyCoupled_fermiProj_slab_parseval L hL t_perp
  have hsum_ch : ((2 * L + 2 : ℕ) : ℝ) ^ 2 * ((1 / (8 * Real.pi ^ 2)) * oddHarmonicSum (L / 2)) ≤
      ∑ kp : Fin (2 * L + 2) × Fin (2 * L + 2),
        ∑ x₃ ∈ ringInterval L, ∑ y₃ ∈ (ringInterval L)ᶜ, ‖channelProj L t_perp kp x₃ y₃‖ ^ 2 := by
    have hpi8 : 0 < 8 * Real.pi ^ 2 := by positivity
    calc ((2 * L + 2 : ℕ) : ℝ) ^ 2 * ((1 / (8 * Real.pi ^ 2)) * oddHarmonicSum (L / 2))
        = ∑ _kp : Fin (2 * L + 2) × Fin (2 * L + 2),
            (1 / (8 * Real.pi ^ 2)) * oddHarmonicSum (L / 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_mul, sq]
      _ ≤ ∑ kp : Fin (2 * L + 2) × Fin (2 * L + 2),
            ∑ x₃ ∈ ringInterval L, ∑ y₃ ∈ (ringInterval L)ᶜ, ‖channelProj L t_perp kp x₃ y₃‖ ^ 2 := by
          refine Finset.sum_le_sum fun kp _ => ?_
          have hk := channelProj_cut_sum_lower_bound L hL t_perp ht kp
          have hdiv := (div_le_iff₀' hpi8).mpr hk
          have hrew : oddHarmonicSum (L / 2) / (8 * Real.pi ^ 2) =
              (1 / (8 * Real.pi ^ 2)) * oddHarmonicSum (L / 2) := by ring
          linarith
  have hlog2_nn : 0 ≤ 4 * Real.log 2 := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2); linarith
  have h1 : (Real.log 2 / (2 * Real.pi ^ 2)) * ((2 * L + 2 : ℕ) : ℝ) ^ 2 *
      oddHarmonicSum (L / 2) ≤
      fermiTraceFunctional (fermiProj (weaklyCoupledBundle3DHam L t_perp) 0)
        (bundleSlab3D L) := by
    calc (Real.log 2 / (2 * Real.pi ^ 2)) * ((2 * L + 2 : ℕ) : ℝ) ^ 2 * oddHarmonicSum (L / 2)
        = (4 * Real.log 2) *
            (((2 * L + 2 : ℕ) : ℝ) ^ 2 * ((1 / (8 * Real.pi ^ 2)) * oddHarmonicSum (L / 2))) := by
          ring
      _ ≤ (4 * Real.log 2) *
            ∑ p ∈ bundleSlab3D L, ∑ q ∈ (bundleSlab3D L)ᶜ,
              ‖fermiProj (weaklyCoupledBundle3DHam L t_perp) 0 p q‖ ^ 2 := by
          rw [hpars]
          exact mul_le_mul_of_nonneg_left hsum_ch hlog2_nn
      _ ≤ fermiTraceFunctional (fermiProj (weaklyCoupledBundle3DHam L t_perp) 0)
            (bundleSlab3D L) := hbil
  have hlog_le : Real.log (L : ℝ) ≤ 2 * oddHarmonicSum (L / 2) := by
    have hL_le : (L : ℝ) ≤ ((2 * (L / 2) + 1 : ℕ) : ℝ) := by
      have : L ≤ 2 * (L / 2) + 1 := by omega
      exact_mod_cast this
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    exact (Real.log_le_log hL_pos hL_le).trans (half_log_two_mul_add_one_le_oddHarmonicSum (L / 2))
  have h2 : (Real.log 2 / (4 * Real.pi ^ 2)) * ((2 * L + 2 : ℕ) : ℝ) ^ 2 * Real.log (L : ℝ) ≤
      fermiTraceFunctional (fermiProj (weaklyCoupledBundle3DHam L t_perp) 0)
        (bundleSlab3D L) := by
    have hc_nn : 0 ≤ (Real.log 2 / (4 * Real.pi ^ 2)) * ((2 * L + 2 : ℕ) : ℝ) ^ 2 := by
      have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      positivity
    have hstep : (Real.log 2 / (4 * Real.pi ^ 2)) * ((2 * L + 2 : ℕ) : ℝ) ^ 2 * Real.log (L : ℝ) ≤
        (Real.log 2 / (4 * Real.pi ^ 2)) * ((2 * L + 2 : ℕ) : ℝ) ^ 2 *
          (2 * oddHarmonicSum (L / 2)) :=
      mul_le_mul_of_nonneg_left hlog_le hc_nn
    have heq : (Real.log 2 / (4 * Real.pi ^ 2)) * ((2 * L + 2 : ℕ) : ℝ) ^ 2 *
        (2 * oddHarmonicSum (L / 2)) =
        (Real.log 2 / (2 * Real.pi ^ 2)) * ((2 * L + 2 : ℕ) : ℝ) ^ 2 *
          oddHarmonicSum (L / 2) := by ring
    linarith
  refine ⟨h1, h2, fun ord => ?_⟩
  rw [Sᵥₙ_fermiSeaReducedState_eq_fermiTraceFunctional]
  exact ⟨h1, h2⟩

theorem weaklyCoupled_bundle_3d_slab_no_uniform_area_law_vonNeumann
    (t_perp : ℝ) (ht : |t_perp| < 1 / 4) :
    ¬ ∃ (C : ℝ) (L₀ : ℕ), ∀ (L : ℕ), L₀ ≤ L →
      Sᵥₙ (fermiSeaReducedState (bundleSite3DOrder L)
        (fermiProj (weaklyCoupledBundle3DHam L t_perp) 0)
        (fermiProj_isOrthogonalProj _ (weaklyCoupledBundle3DHam_isHermitian L t_perp) 0)
        (bundleSlab3D L)) ≤
        C * ((innerBoundary (bundleTorusAdj3D L) (bundleSlab3D L)).card : ℝ) := by
  rintro ⟨C, L₀, hC⟩
  let C' : ℝ := max C 0
  have hC_le : C ≤ C' := le_max_left C 0
  have hC'_nn : 0 ≤ C' := le_max_right C 0
  set c₀ : ℝ := Real.log 2 / (4 * Real.pi ^ 2)
  have hc₀_pos : 0 < c₀ := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    positivity
  obtain ⟨M, hM⟩ := exists_nat_gt (Real.exp (2 * C' / c₀))
  let L : ℕ := max (max L₀ 1) M
  have hL0 : L₀ ≤ L := le_trans (le_max_left L₀ 1) (le_max_left _ M)
  have hL1 : 1 ≤ L := le_trans (le_max_right L₀ 1) (le_max_left _ M)
  have hML : (M : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr (le_max_right _ M)
  have hlow := ((weaklyCoupled_bundle_3d_slab_log_lower_bound L hL1 t_perp ht).2.2
    (bundleSite3DOrder L)).2
  have hupp := hC L hL0
  have hbd : ((innerBoundary (bundleTorusAdj3D L) (bundleSlab3D L)).card : ℝ) ≤
      2 * ((2 * L + 2 : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast (bundleCube3D_and_slab_geometry L).2.2.2.2.2.2.1
  have hupp2 : C * ((innerBoundary (bundleTorusAdj3D L) (bundleSlab3D L)).card : ℝ) ≤
      2 * C' * ((2 * L + 2 : ℕ) : ℝ) ^ 2 := by
    calc C * ((innerBoundary (bundleTorusAdj3D L) (bundleSlab3D L)).card : ℝ)
        ≤ C' * ((innerBoundary (bundleTorusAdj3D L) (bundleSlab3D L)).card : ℝ) :=
          mul_le_mul_of_nonneg_right hC_le (Nat.cast_nonneg _)
      _ ≤ C' * (2 * ((2 * L + 2 : ℕ) : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hbd hC'_nn
      _ = 2 * C' * ((2 * L + 2 : ℕ) : ℝ) ^ 2 := by ring
  have hN2_pos : (0 : ℝ) < ((2 * L + 2 : ℕ) : ℝ) ^ 2 := by positivity
  have hlog_gt : 2 * C' / c₀ < Real.log (L : ℝ) := by
    rw [← Real.log_exp (2 * C' / c₀)]
    exact Real.log_lt_log (Real.exp_pos _) (lt_of_lt_of_le hM hML)
  have hstrict : 2 * C' < c₀ * Real.log (L : ℝ) := (div_lt_iff₀' hc₀_pos).mp hlog_gt
  have hmul_strict : 2 * C' * ((2 * L + 2 : ℕ) : ℝ) ^ 2 <
      c₀ * ((2 * L + 2 : ℕ) : ℝ) ^ 2 * Real.log (L : ℝ) := by
    have := mul_lt_mul_of_pos_right hstrict hN2_pos
    linarith
  linarith

end WeaklyCoupledSlabAreaLawViolation

section GappedContrastAndWitnesses

private lemma weaklyCoupledBundle3DHam_diag_zero (L : ℕ) (t_perp : ℝ) (p : BundleSite3D L) :
    weaklyCoupledBundle3DHam L t_perp p p = 0 := by
  classical
  have hna1 : ¬ ringAdj (2 * L + 2) p.1 p.1 := by
    unfold ringAdj; rw [(ringDist (2 * L + 2)).self_eq_zero]; norm_num
  have hna2 : ¬ ringAdj (2 * L + 2) p.2.1 p.2.1 := by
    unfold ringAdj; rw [(ringDist (2 * L + 2)).self_eq_zero]; norm_num
  have hna3 : ¬ ringAdj (4 * L + 2) p.2.2 p.2.2 := by
    unfold ringAdj; rw [(ringDist (4 * L + 2)).self_eq_zero]; norm_num
  simp [weaklyCoupledBundle3DHam, gaplessBundle3DHam, gaplessRingHam, hna1, hna2, hna3]

open scoped Matrix.Norms.L2Operator in
private lemma staggeredBundle3DHam_spectral_gap (L : ℕ) (m t_perp : ℝ)
    (hmt : 2 + 4 * |t_perp| < m) (i : BundleSite3D L) :
    m - (2 + 4 * |t_perp|) ≤ |(staggeredBundle3DHam_isHermitian L m t_perp).eigenvalues i| := by
  set H := staggeredBundle3DHam L m t_perp
  set hH := staggeredBundle3DHam_isHermitian L m t_perp
  set S := weaklyCoupledBundle3DHam L t_perp
  set D : Matrix (BundleSite3D L) (BundleSite3D L) ℂ :=
    Matrix.diagonal fun p =>
      ((if (p.1.val + p.2.1.val + p.2.2.val) % 2 = 0 then m else -m : ℝ) : ℂ)
  have hm_pos : 0 < m := lt_of_le_of_lt (by positivity) hmt
  have hS_row : ∀ p : BundleSite3D L, ∑ q : BundleSite3D L, ‖S p q‖ ≤ 2 + 4 * |t_perp| := fun p => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
      show S p p = 0 from weaklyCoupledBundle3DHam_diag_zero L t_perp p, norm_zero, zero_add]
    exact (weaklyCoupledBundle3DHam_local_translation_invariant_gapless t_perp).2.2.2.2.1 L p
  have hS_col : ∀ q : BundleSite3D L, ∑ p : BundleSite3D L, ‖S p q‖ ≤ 2 + 4 * |t_perp| := fun q => by
    have hsymm : ∀ p : BundleSite3D L, ‖S p q‖ = ‖S q p‖ := fun p => by
      have h := congrFun₂ (weaklyCoupledBundle3DHam_isHermitian L t_perp) p q
      change star (S q p) = S p q at h
      rw [← h, norm_star]
    simp_rw [hsymm]
    exact hS_row q
  have hS_op : ‖S‖ ≤ 2 + 4 * |t_perp| := by
    have h := Matrix.l2_opNorm_le_sqrt_mul_of_row_col_sum_le S hS_row hS_col
    rw [← sq, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 + 4 * |t_perp|)] at h
    exact h
  set u : EuclideanSpace ℂ (BundleSite3D L) := hH.eigenvectorBasis i
  have hu_norm : ‖u‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
  have hHu : Matrix.toEuclideanLin H u = (hH.eigenvalues i : ℂ) • u := by
    apply WithLp.ofLp_injective
    have hmv := hH.mulVec_eigenvectorBasis i
    ext p
    have hp := congrFun hmv p
    simpa only [ofLp_toEuclideanLin, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      Complex.real_smul, u] using hp
  have hH_norm : ‖Matrix.toEuclideanLin H u‖ = |hH.eigenvalues i| := by
    rw [hHu, norm_smul, Complex.norm_real, Real.norm_eq_abs, hu_norm, mul_one]
  have hD_norm : m * ‖u‖ ≤ ‖Matrix.toEuclideanLin D u‖ := by
    have hsq : (m * ‖u‖) ^ 2 = ‖Matrix.toEuclideanLin D u‖ ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [ofLp_toEuclideanLin, Matrix.mulVec_diagonal, norm_mul, mul_pow,
        Complex.norm_real, Real.norm_eq_abs]
      split_ifs
      · rw [abs_of_pos hm_pos]
      · rw [abs_neg, abs_of_pos hm_pos]
    exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq.le
  have hS_u : ‖Matrix.toEuclideanLin S u‖ ≤ (2 + 4 * |t_perp|) * ‖u‖ :=
    (S.l2_opNorm_mulVec u).trans (mul_le_mul_of_nonneg_right hS_op (norm_nonneg u))
  have hD_eq : Matrix.toEuclideanLin D u =
      Matrix.toEuclideanLin H u - Matrix.toEuclideanLin S u := by
    have hadd : H = S + D := rfl
    rw [hadd, map_add, LinearMap.add_apply]; abel
  have hD_le : ‖Matrix.toEuclideanLin D u‖ ≤
      ‖Matrix.toEuclideanLin H u‖ + ‖Matrix.toEuclideanLin S u‖ := by
    rw [hD_eq]; exact norm_sub_le _ _
  rw [hu_norm, mul_one] at hD_norm hS_u
  linarith

private lemma ring_step_toward {N : ℕ} (hN : 2 ≤ N) (a b : Fin N) (hab : a ≠ b) :
    ∃ a' : Fin N, ringDistNat N a a' = 1 ∧ ringDistNat N a' b + 1 = ringDistNat N a b := by
  have ha := a.isLt
  have hb := b.isLt
  have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
  let a_next : Fin N := ⟨(a.val + 1) % N, Nat.mod_lt _ (by omega)⟩
  let a_prev : Fin N := ⟨(a.val + N - 1) % N, Nat.mod_lt _ (by omega)⟩
  have hstep_next : ringDistNat N a a_next = 1 := by
    have h1 : ringAdj N a a_next := (ringAdj_iff_next_or_prev hN a a_next).mpr (Or.inl rfl)
    exact Nat.cast_eq_one.mp h1
  have hstep_prev : ringDistNat N a a_prev = 1 := by
    have hprev : (a_prev.val + 1) % N = a.val := by
      by_cases ha0 : a.val = 0
      · have hp : a_prev.val = N - 1 := by
          simp [a_prev, ha0, Nat.mod_eq_of_lt (by omega : N - 1 < N)]
        rw [hp, show N - 1 + 1 = N by omega, Nat.mod_self, ha0]
      · have hp : a_prev.val = a.val - 1 := by
          simp only [a_prev, show a.val + N - 1 = (a.val - 1) + N by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : a.val - 1 < N)]
        rw [hp, show a.val - 1 + 1 = a.val by omega, Nat.mod_eq_of_lt ha]
    have h1 : ringAdj N a a_prev := (ringAdj_iff_next_or_prev hN a a_prev).mpr (Or.inr hprev.symm)
    exact Nat.cast_eq_one.mp h1
  by_cases hlt : a.val < b.val
  · by_cases hhalf : 2 * (b.val - a.val) ≤ N
    · refine ⟨a_next, hstep_next, ?_⟩
      have hval : a_next.val = a.val + 1 := Nat.mod_eq_of_lt (by omega)
      unfold ringDistNat natDiff
      rw [hval]
      split_ifs <;> omega
    · refine ⟨a_prev, hstep_prev, ?_⟩
      by_cases ha0 : a.val = 0
      · have hval : a_prev.val = N - 1 := by
          simp [a_prev, ha0, Nat.mod_eq_of_lt (by omega : N - 1 < N)]
        unfold ringDistNat natDiff
        rw [hval]
        split_ifs <;> omega
      · have hval : a_prev.val = a.val - 1 := by
          simp only [a_prev, show a.val + N - 1 = (a.val - 1) + N by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : a.val - 1 < N)]
        unfold ringDistNat natDiff
        rw [hval]
        split_ifs <;> omega
  · have hgt : b.val < a.val := by omega
    by_cases hhalf : 2 * (a.val - b.val) ≤ N
    · refine ⟨a_prev, hstep_prev, ?_⟩
      have hval : a_prev.val = a.val - 1 := by
        simp only [a_prev, show a.val + N - 1 = (a.val - 1) + N by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : a.val - 1 < N)]
      unfold ringDistNat natDiff
      rw [hval]
      split_ifs <;> omega
    · refine ⟨a_next, hstep_next, ?_⟩
      by_cases haN : a.val + 1 = N
      · have hval : a_next.val = 0 := by simp [a_next, haN]
        unfold ringDistNat natDiff
        rw [hval]
        split_ifs <;> omega
      · have hval : a_next.val = a.val + 1 := Nat.mod_eq_of_lt (by omega)
        unfold ringDistNat natDiff
        rw [hval]
        split_ifs <;> omega

private lemma bundleTorus3D_boundary_crossing (L : ℕ) (A : Finset (BundleSite3D L))
    {x y : BundleSite3D L} (hx : x ∈ A) (hy : y ∈ Aᶜ) :
    ∃ u ∈ innerBoundary (bundleTorusAdj3D L) A,
      (bundleTorusDist3D L).dist x u + (bundleTorusDist3D L).dist u y ≤
        (bundleTorusDist3D L).dist x y := by
  classical
  let dNat : BundleSite3D L → BundleSite3D L → ℕ := fun p q =>
    ringDistNat (2 * L + 2) p.1 q.1 + ringDistNat (2 * L + 2) p.2.1 q.2.1 +
      ringDistNat (4 * L + 2) p.2.2 q.2.2
  have hcast : ∀ p q : BundleSite3D L, (dNat p q : ℝ) = (bundleTorusDist3D L).dist p q := fun p q => by
    simp [dNat, bundleTorusDist3D, ringDist]
  have hind : ∀ k : ℕ, ∀ p : BundleSite3D L, p ∈ A → dNat p y = k →
      ∃ u ∈ innerBoundary (bundleTorusAdj3D L) A,
        (bundleTorusDist3D L).dist p u + (bundleTorusDist3D L).dist u y ≤
          (bundleTorusDist3D L).dist p y := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro p hp hd
      have hne : p ≠ y := fun h => (Finset.mem_compl.mp hy) (h ▸ hp)
      have hex_step : ∃ p' : BundleSite3D L, dNat p p' = 1 ∧ dNat p' y + 1 = dNat p y := by
        by_cases h1 : p.1 ≠ y.1
        · obtain ⟨a', ha1, ha2⟩ := ring_step_toward (by omega) p.1 y.1 h1
          refine ⟨(a', p.2.1, p.2.2), ?_, ?_⟩
          · simp only [dNat, ha1, (ringDistNat_eq_zero_iff p.2.1 p.2.1).mpr rfl,
              (ringDistNat_eq_zero_iff p.2.2 p.2.2).mpr rfl, add_zero]
          · simp only [dNat]; omega
        · push Not at h1
          by_cases h2 : p.2.1 ≠ y.2.1
          · obtain ⟨b', hb1, hb2⟩ := ring_step_toward (by omega) p.2.1 y.2.1 h2
            refine ⟨(p.1, b', p.2.2), ?_, ?_⟩
            · simp only [dNat, (ringDistNat_eq_zero_iff p.1 p.1).mpr rfl, hb1,
                (ringDistNat_eq_zero_iff p.2.2 p.2.2).mpr rfl, zero_add, add_zero]
            · simp only [dNat]; omega
          · push Not at h2
            have h3 : p.2.2 ≠ y.2.2 := fun h => hne (Prod.ext h1 (Prod.ext h2 h))
            obtain ⟨c', hc1, hc2⟩ := ring_step_toward (by omega) p.2.2 y.2.2 h3
            refine ⟨(p.1, p.2.1, c'), ?_, ?_⟩
            · simp only [dNat, (ringDistNat_eq_zero_iff p.1 p.1).mpr rfl,
                (ringDistNat_eq_zero_iff p.2.1 p.2.1).mpr rfl, hc1, zero_add]
            · simp only [dNat]; omega
      obtain ⟨p', hstep, hdec⟩ := hex_step
      have hadj : bundleTorusAdj3D L p p' := by
        unfold bundleTorusAdj3D
        rw [← hcast, hstep, Nat.cast_one]
      by_cases hp' : p' ∈ A
      · have hlt : dNat p' y < k := by omega
        obtain ⟨u, hu, htri⟩ := ih (dNat p' y) hlt p' hp' rfl
        refine ⟨u, hu, ?_⟩
        have h1 : (bundleTorusDist3D L).dist p p' = 1 := hadj
        have h2 : (bundleTorusDist3D L).dist p' y + 1 = (bundleTorusDist3D L).dist p y := by
          rw [← hcast, ← hcast]; exact_mod_cast hdec
        linarith [(bundleTorusDist3D L).triangle p p' u]
      · refine ⟨p, ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨hp, p', Finset.mem_compl.mpr hp', hadj⟩
        · rw [(bundleTorusDist3D L).self_eq_zero, zero_add]
  exact hind (dNat x y) x hx rfl

private lemma ring_exp_sum_le {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : 0 < α) (u : Fin N) :
    ∑ z : Fin N, Real.exp (-α * (ringDist N).dist u z) ≤ oneDimExpSumBound α := by
  let shift : Fin N ≃ Fin N :=
    { toFun := fun z => ⟨(z.val + u.val) % N, Nat.mod_lt _ (by omega)⟩
      invFun := fun z => ⟨(z.val + (N - u.val)) % N, Nat.mod_lt _ (by omega)⟩
      left_inv := fun z => by
        apply Fin.ext
        dsimp only
        have hz := z.isLt
        have hu := u.isLt
        rw [Nat.mod_add_mod, show z.val + u.val + (N - u.val) = z.val + N by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hz]
      right_inv := fun z => by
        apply Fin.ext
        dsimp only
        have hz := z.isLt
        have hu := u.isLt
        rw [Nat.mod_add_mod, show z.val + (N - u.val) + u.val = z.val + N by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hz] }
  have hshift_eq : ∑ z : Fin N, Real.exp (-α * (ringDist N).dist u z) =
      ∑ z : Fin N, Real.exp (-α * (ringDistNat N ⟨0, by omega⟩ z : ℝ)) := by
    rw [← shift.sum_comp]
    refine Finset.sum_congr rfl fun z _ => ?_
    congr 2
    have h0 : u = ⟨((⟨0, by omega⟩ : Fin N).val + u.val) % N, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext; simp [Nat.mod_eq_of_lt u.isLt]
    unfold ringDist
    dsimp only
    conv_lhs => rw [h0]
    exact congrArg Nat.cast (ringDistNat_shift (by omega) u ⟨0, by omega⟩ z)
  rw [hshift_eq]
  set r : ℝ := Real.exp (-α)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt1
  have hgeom : ∀ n : ℕ, ∑ k ∈ Finset.range n, r * r ^ k ≤ r / (1 - r) := fun n => by
    rw [← Finset.mul_sum, geom_sum_eq hr_lt1.ne]
    have hpow : 0 ≤ r ^ n := pow_nonneg hr_pos.le n
    have hle : (r ^ n - 1) / (r - 1) ≤ 1 / (1 - r) := by
      have h1 : (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) := by
        have hne : r - 1 ≠ 0 := by linarith
        field_simp [hne, h1r_pos.ne']; ring
      rw [h1]
      exact div_le_div_of_nonneg_right (by linarith) h1r_pos.le
    calc r * ((r ^ n - 1) / (r - 1)) ≤ r * (1 / (1 - r)) :=
          mul_le_mul_of_nonneg_left hle hr_pos.le
      _ = r / (1 - r) := by ring
  have hexp_succ : ∀ k : ℕ, Real.exp (-α * ((k + 1 : ℕ) : ℝ)) = r * r ^ k := fun k => by
    rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.exp_add, mul_comm (-α) (k : ℝ),
      Real.exp_natCast_mul]
    simp only [r]; ring
  let z0 : Fin N := ⟨0, by omega⟩
  have hsplit : ∑ z : Fin N, Real.exp (-α * (ringDistNat N z0 z : ℝ)) =
      1 +
      (∑ z ∈ Finset.univ.filter (fun z : Fin N => 1 ≤ z.val ∧ 2 * z.val ≤ N),
        r * r ^ (z.val - 1)) +
      (∑ z ∈ Finset.univ.filter (fun z : Fin N => N < 2 * z.val),
        r * r ^ (N - z.val - 1)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
    have hz0 : Real.exp (-α * (ringDistNat N z0 z0 : ℝ)) = 1 := by
      rw [(ringDistNat_eq_zero_iff z0 z0).mpr rfl]; simp
    rw [hz0]
    have hpart : Finset.univ.erase z0 =
        (Finset.univ.filter fun z : Fin N => 1 ≤ z.val ∧ 2 * z.val ≤ N) ∪
        (Finset.univ.filter fun z : Fin N => N < 2 * z.val) := by
      ext z
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
        true_and, ne_eq, Fin.ext_iff, z0]
      omega
    have hdisj : Disjoint (Finset.univ.filter fun z : Fin N => 1 ≤ z.val ∧ 2 * z.val ≤ N)
        (Finset.univ.filter fun z : Fin N => N < 2 * z.val) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz1 hz2
      omega
    rw [hpart, Finset.sum_union hdisj, ← add_assoc]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun z hz => ?_
      have hz' := (Finset.mem_filter.mp hz).2
      have hd : ringDistNat N z0 z = (z.val - 1) + 1 := by
        unfold ringDistNat natDiff; simp only [z0]; split_ifs <;> omega
      rw [hd, hexp_succ]
    · refine Finset.sum_congr rfl fun z hz => ?_
      have hz' := (Finset.mem_filter.mp hz).2
      have hlt := z.isLt
      have hd : ringDistNat N z0 z = (N - z.val - 1) + 1 := by
        unfold ringDistNat natDiff; simp only [z0]; split_ifs <;> omega
      rw [hd, hexp_succ]
  have hleft : ∑ z ∈ Finset.univ.filter (fun z : Fin N => 1 ≤ z.val ∧ 2 * z.val ≤ N),
      r * r ^ (z.val - 1) ≤ r / (1 - r) := by
    have hinj : ∀ a ∈ Finset.univ.filter (fun z : Fin N => 1 ≤ z.val ∧ 2 * z.val ≤ N),
        ∀ b ∈ Finset.univ.filter (fun z : Fin N => 1 ≤ z.val ∧ 2 * z.val ≤ N),
        a.val - 1 = b.val - 1 → a = b := fun a ha b hb hab => by
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      exact Fin.ext (by omega)
    have hmaps : Finset.image (fun z : Fin N => z.val - 1)
        (Finset.univ.filter fun z : Fin N => 1 ≤ z.val ∧ 2 * z.val ≤ N) ⊆ Finset.range N := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨z, _, rfl⟩
      have := z.isLt
      rw [Finset.mem_range]; omega
    calc ∑ z ∈ Finset.univ.filter (fun z : Fin N => 1 ≤ z.val ∧ 2 * z.val ≤ N),
            r * r ^ (z.val - 1)
        = ∑ k ∈ Finset.image (fun z : Fin N => z.val - 1)
            (Finset.univ.filter fun z : Fin N => 1 ≤ z.val ∧ 2 * z.val ≤ N), r * r ^ k :=
          (Finset.sum_image (f := fun k => r * r ^ k) hinj).symm
      _ ≤ ∑ k ∈ Finset.range N, r * r ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg hmaps fun _ _ _ => by positivity
      _ ≤ r / (1 - r) := hgeom N
  have hright : ∑ z ∈ Finset.univ.filter (fun z : Fin N => N < 2 * z.val),
      r * r ^ (N - z.val - 1) ≤ r / (1 - r) := by
    have hinj : ∀ a ∈ Finset.univ.filter (fun z : Fin N => N < 2 * z.val),
        ∀ b ∈ Finset.univ.filter (fun z : Fin N => N < 2 * z.val),
        N - a.val - 1 = N - b.val - 1 → a = b := fun a _ b _ hab => by
      have ha := a.isLt; have hb := b.isLt
      exact Fin.ext (by omega)
    have hmaps : Finset.image (fun z : Fin N => N - z.val - 1)
        (Finset.univ.filter fun z : Fin N => N < 2 * z.val) ⊆ Finset.range N := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨z, _, rfl⟩
      rw [Finset.mem_range]; omega
    calc ∑ z ∈ Finset.univ.filter (fun z : Fin N => N < 2 * z.val),
            r * r ^ (N - z.val - 1)
        = ∑ k ∈ Finset.image (fun z : Fin N => N - z.val - 1)
            (Finset.univ.filter fun z : Fin N => N < 2 * z.val), r * r ^ k :=
          (Finset.sum_image (f := fun k => r * r ^ k) hinj).symm
      _ ≤ ∑ k ∈ Finset.range N, r * r ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg hmaps fun _ _ _ => by positivity
      _ ≤ r / (1 - r) := hgeom N
  rw [hsplit]
  have heq : 1 + r / (1 - r) + r / (1 - r) = oneDimExpSumBound α := by
    change 1 + r / (1 - r) + r / (1 - r) = (1 + r) / (1 - r)
    field_simp [h1r_pos.ne']
    ring
  linarith

private lemma bundleTorus3D_exp_sum_le (L : ℕ) {α : ℝ} (hα : 0 < α) (u : BundleSite3D L) :
    ∑ z : BundleSite3D L, Real.exp (-α * (bundleTorusDist3D L).dist u z) ≤
      oneDimExpSumBound α ^ 3 := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hfact : ∀ (z₁ : Fin (2 * L + 2)) (z₂ : Fin (2 * L + 2)) (z₃ : Fin (4 * L + 2)),
      Real.exp (-α * (bundleTorusDist3D L).dist u (z₁, z₂, z₃)) =
        Real.exp (-α * (ringDist (2 * L + 2)).dist u.1 z₁) *
        Real.exp (-α * (ringDist (2 * L + 2)).dist u.2.1 z₂) *
        Real.exp (-α * (ringDist (4 * L + 2)).dist u.2.2 z₃) := fun z₁ z₂ z₃ => by
    simp only [bundleTorusDist3D, mul_add, Real.exp_add]
  simp_rw [hfact, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  have h1 := ring_exp_sum_le (by omega : 1 ≤ 2 * L + 2) hα u.1
  have h2 := ring_exp_sum_le (by omega : 1 ≤ 2 * L + 2) hα u.2.1
  have h3 := ring_exp_sum_le (by omega : 1 ≤ 4 * L + 2) hα u.2.2
  have hn1 : 0 ≤ ∑ z : Fin (2 * L + 2), Real.exp (-α * (ringDist (2 * L + 2)).dist u.1 z) :=
    Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  have hn2 : 0 ≤ ∑ z : Fin (2 * L + 2), Real.exp (-α * (ringDist (2 * L + 2)).dist u.2.1 z) :=
    Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  have hn3 : 0 ≤ ∑ z : Fin (4 * L + 2), Real.exp (-α * (ringDist (4 * L + 2)).dist u.2.2 z) :=
    Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  have hb_nn : 0 ≤ oneDimExpSumBound α := (oneDimExpSumBound_pos hα).le
  have h12 : (∑ z : Fin (2 * L + 2), Real.exp (-α * (ringDist (2 * L + 2)).dist u.1 z)) *
      (∑ z : Fin (2 * L + 2), Real.exp (-α * (ringDist (2 * L + 2)).dist u.2.1 z)) ≤
      oneDimExpSumBound α * oneDimExpSumBound α :=
    mul_le_mul h1 h2 hn2 hb_nn
  calc ((∑ z : Fin (2 * L + 2), Real.exp (-α * (ringDist (2 * L + 2)).dist u.1 z)) *
        (∑ z : Fin (2 * L + 2), Real.exp (-α * (ringDist (2 * L + 2)).dist u.2.1 z))) *
        (∑ z : Fin (4 * L + 2), Real.exp (-α * (ringDist (4 * L + 2)).dist u.2.2 z))
      ≤ (oneDimExpSumBound α * oneDimExpSumBound α) * oneDimExpSumBound α :=
        mul_le_mul h12 h3 hn3 (mul_nonneg hb_nn hb_nn)
    _ = oneDimExpSumBound α ^ 3 := by ring

theorem staggeredBundle3DHam_uniform_area_law_vonNeumann
    (m t_perp : ℝ) (hmt : 2 + 4 * |t_perp| < m)
    (L : ℕ) {n : ℕ} (ord : BundleSite3D L ≃ Fin n) (A : Finset (BundleSite3D L)) :
    Sᵥₙ (fermiSeaReducedState ord (fermiProj (staggeredBundle3DHam L m t_perp) 0)
      (fermiProj_isOrthogonalProj _ (staggeredBundle3DHam_isHermitian L m t_perp) 0) A) ≤
      boxAreaLawConst 3 1 (2 + 4 * |t_perp|) (2 * (m - (2 + 4 * |t_perp|))) *
        ((innerBoundary (bundleTorusAdj3D L) A).card : ℝ) := by
  rw [Sᵥₙ_fermiSeaReducedState_eq_fermiTraceFunctional]
  set M_hop : ℝ := 2 + 4 * |t_perp|
  set g : ℝ := 2 * (m - M_hop)
  have hg : 0 < g := by linarith
  have hM : 0 < M_hop := by positivity
  have hgap : ∀ i : BundleSite3D L,
      g / 2 ≤ |(staggeredBundle3DHam_isHermitian L m t_perp).eigenvalues i - 0| := fun i => by
    rw [sub_zero]
    have h := staggeredBundle3DHam_spectral_gap L m t_perp hmt i
    linarith
  have hrange : ∀ p q : BundleSite3D L,
      (1 : ℝ) < (bundleTorusDist3D L).dist p q → staggeredBundle3DHam L m t_perp p q = 0 := by
    intro p q hgt
    have hne : p ≠ q := fun heq => by
      subst heq; rw [(bundleTorusDist3D L).self_eq_zero] at hgt; linarith
    have hhop0 :=
      (weaklyCoupledBundle3DHam_local_translation_invariant_gapless t_perp).2.2.2.1 L p q hgt
    simp [staggeredBundle3DHam, hhop0, hne]
  have hhop : ∀ p : BundleSite3D L,
      ∑ q ∈ Finset.univ.erase p, ‖staggeredBundle3DHam L m t_perp p q‖ ≤ M_hop := fun p => by
    have heq : ∑ q ∈ Finset.univ.erase p, ‖staggeredBundle3DHam L m t_perp p q‖ =
        ∑ q ∈ Finset.univ.erase p, ‖weaklyCoupledBundle3DHam L t_perp p q‖ :=
      Finset.sum_congr rfl fun q hq => by
        have hne : p ≠ q := (Finset.ne_of_mem_erase hq).symm
        simp [staggeredBundle3DHam, hne]
    rw [heq]
    exact (weaklyCoupledBundle3DHam_local_translation_invariant_gapless t_perp).2.2.2.2.1 L p
  obtain ⟨hα_pos, hdecay⟩ := combesThomas_fermiProj_decay_explicit (bundleTorusDist3D L)
    (staggeredBundle3DHam L m t_perp) (staggeredBundle3DHam_isHermitian L m t_perp)
    0 g 1 M_hop hg one_pos hM hgap hrange hhop
  have harea := fermiTraceFunctional_area_law_of_decay (bundleTorusDist3D L) (bundleTorusAdj3D L)
    (fermiProj (staggeredBundle3DHam L m t_perp) 0)
    (fermiProj_isOrthogonalProj _ (staggeredBundle3DHam_isHermitian L m t_perp) 0)
    A (3 / 2) (combesThomasDecayRate 1 M_hop g)
    (oneDimExpSumBound (combesThomasDecayRate 1 M_hop g) ^ 3)
    (by norm_num) hα_pos.le hdecay
    (fun x hx y hy => bundleTorus3D_boundary_crossing L A hx hy)
    (fun u => bundleTorus3D_exp_sum_le L hα_pos u)
  have hconst : 2 * Real.log 2 * (3 / 2) *
      (oneDimExpSumBound (combesThomasDecayRate 1 M_hop g) ^ 3) ^ 2 =
      boxAreaLawConst 3 1 M_hop g := by
    unfold boxAreaLawConst
    ring
  rwa [hconst] at harea

private lemma re_inner_ham_of_fermiProj_fix_or_zero {V : Type*} [Fintype V] [DecidableEq V]
    {H : Matrix V V ℂ} (hH : H.IsHermitian) (v : EuclideanSpace ℂ V) :
    (Matrix.toEuclideanLin (fermiProj H 0) v = v →
      (inner ℂ v (Matrix.toEuclideanLin H v)).re ≤ 0) ∧
    (Matrix.toEuclideanLin (fermiProj H 0) v = 0 →
      0 ≤ (inner ℂ v (Matrix.toEuclideanLin H v)).re) := by
  set b := hH.eigenvectorBasis
  have hv : ∑ k : V, (inner ℂ (b k) v) • b k = v := b.sum_repr' v
  have hto_b : ∀ k : V, Matrix.toEuclideanLin H (b k) = (hH.eigenvalues k : ℂ) • b k := fun k => by
    apply WithLp.ofLp_injective
    have hmv := hH.mulVec_eigenvectorBasis k
    ext j
    have hj := congrFun hmv j
    simpa only [ofLp_toEuclideanLin, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      Complex.real_smul, b] using hj
  have hadj : ∀ (M : Matrix V V ℂ) (x y : EuclideanSpace ℂ V),
      inner ℂ (Matrix.toEuclideanLin Mᴴ x) y = inner ℂ x (Matrix.toEuclideanLin M y) := fun M x y => by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, ofLp_toEuclideanLin, dotProduct,
      Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply, star_sum, star_mul',
      star_star, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hexpand : (inner ℂ v (Matrix.toEuclideanLin H v)).re =
      ∑ k : V, Complex.normSq (inner ℂ (b k) v) * hH.eigenvalues k := by
    have hHv : Matrix.toEuclideanLin H v =
        ∑ k : V, (inner ℂ (b k) v * (hH.eigenvalues k : ℂ)) • b k := by
      conv_lhs => rw [← hv]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [map_smul, hto_b k, smul_smul]
    have hin : inner ℂ v (Matrix.toEuclideanLin H v) =
        ∑ k : V, star (inner ℂ (b k) v) * (inner ℂ (b k) v * (hH.eigenvalues k : ℂ)) := by
      calc inner ℂ v (Matrix.toEuclideanLin H v)
          = inner ℂ (∑ k : V, (inner ℂ (b k) v) • b k)
              (∑ k : V, (inner ℂ (b k) v * (hH.eigenvalues k : ℂ)) • b k) := by rw [hv, hHv]
        _ = ∑ k : V, star (inner ℂ (b k) v) * (inner ℂ (b k) v * (hH.eigenvalues k : ℂ)) := by
            rw [sum_inner]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [inner_sum]
            have horth : ∀ l : V, inner ℂ ((inner ℂ (b k) v) • b k)
                ((inner ℂ (b l) v * (hH.eigenvalues l : ℂ)) • b l) =
                if k = l then star (inner ℂ (b k) v) * (inner ℂ (b k) v * (hH.eigenvalues k : ℂ))
                else 0 := fun l => by
              rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal k l]
              by_cases hkl : k = l
              · subst hkl; simp only [ite_true, mul_one]; rfl
              · simp [hkl]
            simp_rw [horth]; simp
    rw [hin, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_apply]
    ring
  have hPh : (fermiProj H 0)ᴴ = fermiProj H 0 := (fermiProj_isOrthogonalProj H hH 0).1
  constructor
  · intro hfix
    rw [hexpand]
    refine Finset.sum_nonpos fun k _ => ?_
    by_cases hk : hH.eigenvalues k ≤ 0
    · exact mul_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg _) hk
    · have hPbk : Matrix.toEuclideanLin (fermiProj H 0) (b k) = 0 := by
        have h1 : Matrix.toEuclideanLin (cfc ((Set.Iic (0 : ℝ)).indicator (1 : ℝ → ℝ)) H) (b k) =
            ((((Set.Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) (hH.eigenvalues k)) : ℝ) : ℂ) • b k :=
          hH.toEuclideanLin_cfc_apply_of_apply_eq_smul _ (hto_b k)
        have hind : (Set.Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) (hH.eigenvalues k) = 0 :=
          Set.indicator_of_notMem hk _
        rw [hind] at h1
        simpa only [fermiProj, Complex.ofReal_zero, zero_smul] using h1
      have hc0 : inner ℂ (b k) v = 0 := by
        calc inner ℂ (b k) v
            = inner ℂ (b k) (Matrix.toEuclideanLin (fermiProj H 0) v) := by rw [hfix]
          _ = inner ℂ (Matrix.toEuclideanLin (fermiProj H 0)ᴴ (b k)) v := (hadj _ _ _).symm
          _ = inner ℂ (Matrix.toEuclideanLin (fermiProj H 0) (b k)) v := by rw [hPh]
          _ = 0 := by rw [hPbk, inner_zero_left]
      rw [hc0, map_zero, zero_mul]
  · intro hzero
    rw [hexpand]
    refine Finset.sum_nonneg fun k _ => ?_
    by_cases hk : hH.eigenvalues k ≤ 0
    · have hPbk : Matrix.toEuclideanLin (fermiProj H 0) (b k) = b k := by
        have h1 : Matrix.toEuclideanLin (cfc ((Set.Iic (0 : ℝ)).indicator (1 : ℝ → ℝ)) H) (b k) =
            ((((Set.Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) (hH.eigenvalues k)) : ℝ) : ℂ) • b k :=
          hH.toEuclideanLin_cfc_apply_of_apply_eq_smul _ (hto_b k)
        have hind : (Set.Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) (hH.eigenvalues k) = 1 :=
          Set.indicator_of_mem hk _
        rw [hind] at h1
        simpa only [fermiProj, Complex.ofReal_one, one_smul] using h1
      have hc0 : inner ℂ (b k) v = 0 := by
        calc inner ℂ (b k) v
            = inner ℂ (Matrix.toEuclideanLin (fermiProj H 0) (b k)) v := by rw [hPbk]
          _ = inner ℂ (Matrix.toEuclideanLin (fermiProj H 0)ᴴ (b k)) v := by rw [hPh]
          _ = inner ℂ (b k) (Matrix.toEuclideanLin (fermiProj H 0) v) := hadj _ _ _
          _ = 0 := by rw [hzero, inner_zero_right]
      rw [hc0, map_zero, zero_mul]
    · exact mul_nonneg (Complex.normSq_nonneg _) (le_of_not_ge hk)

private lemma witness_cube1_fermiTrace :
    fermiTraceFunctional (fermiProj (gaplessBundle3DHam 1) 0) (bundleCube3D 1) = Real.log 2 := by
  classical
  have hcube1_card : (bundleCube3D 1).card = 1 := by
    have h := (bundleCube3D_and_slab_geometry 1).1
    norm_num at h; exact h
  let p0 : BundleSite3D 1 := (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩)
  have hcube1_eq : bundleCube3D 1 = {p0} := by
    ext p
    simp only [bundleCube3D, ringInterval, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, p0, Prod.ext_iff, Fin.ext_iff]
    omega
  have hP00 : fermiProj (gaplessBundle3DHam 1) 0 p0 p0 = ((1 / 2 : ℝ) : ℂ) := by
    rw [← weaklyCoupledBundle3DHam_zero 1]
    set H := weaklyCoupledBundle3DHam 1 0
    have hH := weaklyCoupledBundle3DHam_isHermitian 1 0
    set U := bDft3D 1
    set D : Matrix (BundleSite3D 1) (BundleSite3D 1) ℂ :=
      Matrix.diagonal fun k => (bDisp3D 1 0 k : ℂ)
    have hD : D.IsHermitian := by
      ext i j
      simp only [Matrix.conjTranspose_apply, D, Matrix.diagonal_apply]
      by_cases h : j = i
      · subst h; simp only [ite_true]; rw [Complex.star_def, Complex.conj_ofReal]
      · simp [h, Ne.symm h]
    have hHU := weaklyCoupledBundle3DHam_mul_bDft3D 1 (by omega) 0
    have hPU := hH.cfc_mul_eq_mul_cfc hD hHU ((Set.Iic (0 : ℝ)).indicator (1 : ℝ → ℝ))
    have hcfcD : cfc ((Set.Iic (0 : ℝ)).indicator (1 : ℝ → ℝ)) D =
        Matrix.diagonal fun k => if bDisp3D 1 0 k ≤ 0 then (1 : ℂ) else 0 := by
      rw [show D = Matrix.diagonal (fun k => (bDisp3D 1 0 k : ℂ)) from rfl,
        cfc_diagonal_ofReal_aux]
      congr 1; ext k
      simp only [Set.indicator, Set.mem_Iic, Pi.one_apply]
      split_ifs <;> simp
    have hP_eq : fermiProj H 0 =
        U * (Matrix.diagonal fun k => if bDisp3D 1 0 k ≤ 0 then (1 : ℂ) else 0) * Uᴴ := by
      calc fermiProj H 0 = fermiProj H 0 * (U * Uᴴ) := by
            rw [show U * Uᴴ = 1 from bDft3D_mul_conjTranspose 1, Matrix.mul_one]
        _ = (fermiProj H 0 * U) * Uᴴ := by rw [Matrix.mul_assoc]
        _ = U * cfc ((Set.Iic (0 : ℝ)).indicator (1 : ℝ → ℝ)) D * Uᴴ := by
            unfold fermiProj; rw [hPU]
        _ = U * (Matrix.diagonal fun k => if bDisp3D 1 0 k ≤ 0 then (1 : ℂ) else 0) * Uᴴ := by
            rw [hcfcD]
    have h1 := congrFun₂ hP_eq p0 p0
    rw [h1, Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Matrix.mul_diagonal]
    have hch_half : ∀ (k₁ k₂ : Fin (2 * 1 + 2)),
        ∑ k₃ : Fin (4 * 1 + 2),
          (bDft (4 * 1 + 2) ⟨0, by omega⟩ k₃ *
            (if bDisp3D 1 0 (k₁, k₂, k₃) ≤ 0 then (1 : ℂ) else 0)) *
            star (bDft (4 * 1 + 2) ⟨0, by omega⟩ k₃) = (1 / 2 : ℂ) := fun k₁ k₂ => by
      obtain ⟨M, hM, hiff, hlo, hhi⟩ := channel_occ_window 1 (by omega) 0 (by norm_num) (k₁, k₂)
      have hM1 : M = 1 := by omega
      subst hM1
      have hsqrt : ((Real.sqrt ((4 * 1 + 2 : ℕ) : ℝ) : ℂ)⁻¹) *
          star ((Real.sqrt ((4 * 1 + 2 : ℕ) : ℝ) : ℂ)⁻¹) = ((4 * 1 + 2 : ℕ) : ℂ)⁻¹ := by
        rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (Nat.cast_nonneg (4 * 1 + 2))]
        simp
      have hterm : ∀ k₃ : Fin (4 * 1 + 2),
          (bDft (4 * 1 + 2) ⟨0, by omega⟩ k₃ *
            (if bDisp3D 1 0 (k₁, k₂, k₃) ≤ 0 then (1 : ℂ) else 0)) *
            star (bDft (4 * 1 + 2) ⟨0, by omega⟩ k₃) =
          if k₃.val ≤ 1 ∨ 4 * 1 + 2 ≤ k₃.val + 1 then ((4 * 1 + 2 : ℕ) : ℂ)⁻¹ else 0 := fun k₃ => by
        simp only [bDft, Matrix.of_apply, Nat.cast_zero, zero_mul, bPhase_zero, mul_one]
        by_cases hc : bDisp3D 1 0 (k₁, k₂, k₃) ≤ 0
        · rw [if_pos hc, if_pos ((hiff k₃).mp hc), mul_one, hsqrt]
        · rw [if_neg hc, if_neg (fun h => hc ((hiff k₃).mpr h)), mul_zero, zero_mul]
      simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard3 : (Finset.univ.filter fun k₃ : Fin (4 * 1 + 2) =>
          k₃.val ≤ 1 ∨ 4 * 1 + 2 ≤ k₃.val + 1).card = 3 := by decide
      rw [hcard3]; norm_num
    have hterm3D : ∀ (k₁ k₂ : Fin (2 * 1 + 2)),
        ∑ k₃ : Fin (4 * 1 + 2),
          U p0 (k₁, k₂, k₃) * (if bDisp3D 1 0 (k₁, k₂, k₃) ≤ 0 then (1 : ℂ) else 0) *
            Uᴴ (k₁, k₂, k₃) p0 =
          (bDft (2 * 1 + 2) p0.1 k₁ * star (bDft (2 * 1 + 2) p0.1 k₁)) *
          (bDft (2 * 1 + 2) p0.2.1 k₂ * star (bDft (2 * 1 + 2) p0.2.1 k₂)) * (1 / 2 : ℂ) := by
      intro k₁ k₂
      rw [← hch_half k₁ k₂, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₃ _ => ?_
      simp only [U, bDft3D, Matrix.conjTranspose_apply, Matrix.of_apply, p0, star_mul']
      ring
    simp_rw [hterm3D, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    have hd1 := congrFun₂ (bDft_mul_conjTranspose (by omega : 0 < 2 * 1 + 2)) p0.1 p0.1
    have hd2 := congrFun₂ (bDft_mul_conjTranspose (by omega : 0 < 2 * 1 + 2)) p0.2.1 p0.2.1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hd1 hd2
    simp only [hd1, hd2]
    norm_num
  unfold fermiTraceFunctional
  have hdiag : principalBlock (fermiProj (gaplessBundle3DHam 1) 0) (bundleCube3D 1) =
      Matrix.diagonal fun _ : bundleCube3D 1 => ((1 / 2 : ℝ) : ℂ) := by
    ext a b
    have ha : a.val = p0 := Finset.mem_singleton.mp (hcube1_eq ▸ a.property)
    have hb : b.val = p0 := Finset.mem_singleton.mp (hcube1_eq ▸ b.property)
    have hab : a = b := Subtype.ext (ha.trans hb.symm)
    subst hab
    simp only [principalBlock, Matrix.submatrix_apply, Matrix.diagonal_apply, ite_true, ha, hP00]
  rw [hdiag, cfc_diagonal_ofReal_aux, Matrix.trace_diagonal, Complex.re_sum]
  simp only [Complex.ofReal_re, Finset.sum_const, Finset.card_univ, Fintype.card_coe, hcube1_card,
    one_nsmul, binaryLogFun_half]

private lemma fermiTraceFunctional_pos_of_cut_ne_zero {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℂ} (hP : IsOrthogonalProj P) (A : Finset V)
    {x y : V} (hx : x ∈ A) (hy : y ∈ Aᶜ) (hxy : P x y ≠ 0) :
    0 < fermiTraceFunctional P A := by
  have hlow := (fermiTraceFunctional_bilateral_bounds P hP A).1
  have hinner : ‖P x y‖ ^ 2 ≤ ∑ y' ∈ Aᶜ, ‖P x y'‖ ^ 2 :=
    Finset.single_le_sum (f := fun y' => ‖P x y'‖ ^ 2) (fun _ _ => sq_nonneg _) hy
  have houter : ∑ y' ∈ Aᶜ, ‖P x y'‖ ^ 2 ≤ ∑ x' ∈ A, ∑ y' ∈ Aᶜ, ‖P x' y'‖ ^ 2 :=
    Finset.single_le_sum (f := fun x' => ∑ y' ∈ Aᶜ, ‖P x' y'‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hx
  have hpos_term : 0 < ‖P x y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hxy)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmul_pos : 0 < 4 * Real.log 2 * ∑ x' ∈ A, ∑ y' ∈ Aᶜ, ‖P x' y'‖ ^ 2 :=
    mul_pos (mul_pos (by norm_num) hlog2) (lt_of_lt_of_le hpos_term (hinner.trans houter))
  exact lt_of_lt_of_le hmul_pos hlow

private lemma witness_slab2_fermiTrace_lo :
    18 * Real.log 2 ≤
      fermiTraceFunctional (fermiProj (weaklyCoupledBundle3DHam 2 (1 / 8)) 0)
        (bundleSlab3D 2) * Real.pi ^ 2 := by
  have h := (weaklyCoupled_bundle_3d_slab_log_lower_bound 2 (by omega) (1 / 8)
    (by norm_num)).1
  have hodd : oddHarmonicSum (2 / 2) = 1 := by simp [oddHarmonicSum]
  rw [hodd] at h
  have hval : (Real.log 2 / (2 * Real.pi ^ 2)) * ((2 * 2 + 2 : ℕ) : ℝ) ^ 2 * 1 =
      18 * Real.log 2 / Real.pi ^ 2 := by
    norm_num; ring
  rw [hval, div_le_iff₀ (sq_pos_of_pos Real.pi_pos)] at h
  exact h

private lemma witness_slab2_fermiTrace_pos :
    0 < fermiTraceFunctional (fermiProj (weaklyCoupledBundle3DHam 2 (1 / 8)) 0)
      (bundleSlab3D 2) := by
  have hlo := witness_slab2_fermiTrace_lo
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hpos : 0 < fermiTraceFunctional (fermiProj (weaklyCoupledBundle3DHam 2 (1 / 8)) 0)
      (bundleSlab3D 2) * Real.pi ^ 2 := by linarith
  exact (mul_pos_iff_of_pos_right hpi).mp hpos

private lemma witness_gapped1_fermiTrace_pos :
    0 < fermiTraceFunctional (fermiProj (staggeredBundle3DHam 1 4 0) 0) (bundleCube3D 1) := by
  let p0 : BundleSite3D 1 := (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩)
  have hcube1_eq : bundleCube3D 1 = {p0} := by
    ext p
    simp only [bundleCube3D, ringInterval, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, p0, Prod.ext_iff, Fin.ext_iff]
    omega
  set H := staggeredBundle3DHam 1 4 0
  have hH : H.IsHermitian := staggeredBundle3DHam_isHermitian 1 4 0
  set P := fermiProj H 0
  have hP : IsOrthogonalProj P := fermiProj_isOrthogonalProj H hH 0
  by_contra hnot_pos
  have hcut_zero : ∀ q : BundleSite3D 1, q ≠ p0 → P p0 q = 0 := fun q hq => by
    by_contra hne
    have hp0_mem : p0 ∈ bundleCube3D 1 := by rw [hcube1_eq]; exact Finset.mem_singleton_self p0
    have hq_mem : q ∈ (bundleCube3D 1)ᶜ := Finset.mem_compl.mpr (by rw [hcube1_eq]; simpa using hq)
    exact hnot_pos (fermiTraceFunctional_pos_of_cut_ne_zero hP (bundleCube3D 1) hp0_mem hq_mem hne)
  have hcol_zero : ∀ q : BundleSite3D 1, q ≠ p0 → P q p0 = 0 := fun q hq => by
    have hsym := congrFun₂ hP.1 q p0
    simp only [Matrix.conjTranspose_apply] at hsym
    rw [← hsym, hcut_zero q hq, star_zero]
  have hidem : P p0 p0 = 0 ∨ P p0 p0 = 1 := by
    have hp := congrFun₂ hP.2 p0 p0
    simp only [Matrix.mul_apply] at hp
    rw [Finset.sum_eq_single p0] at hp
    · have hfac : P p0 p0 * (P p0 p0 - 1) = 0 := by linear_combination hp
      rcases mul_eq_zero.mp hfac with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    · intro q _ hq; rw [hcut_zero q hq, zero_mul]
    · intro h; exact absurd (Finset.mem_univ p0) h
  let e0 : EuclideanSpace ℂ (BundleSite3D 1) := EuclideanSpace.single p0 (1 : ℂ)
  have he0_apply : ∀ q : BundleSite3D 1, e0.ofLp q = if q = p0 then (1 : ℂ) else 0 := fun q => by
    simp [e0, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply]
  have hH_eq : H = gaplessBundle3DHam 1 + Matrix.diagonal fun p : BundleSite3D 1 =>
      ((if (p.1.val + p.2.1.val + p.2.2.val) % 2 = 0 then (4 : ℝ) else -4 : ℝ) : ℂ) := by
    simp [H, staggeredBundle3DHam, weaklyCoupledBundle3DHam_zero]
  have hH00 : H p0 p0 = 4 := by
    have hna : ¬ ringAdj (4 * 1 + 2) ⟨0, by omega⟩ ⟨0, by omega⟩ := by
      unfold ringAdj; rw [(ringDist _).self_eq_zero]; norm_num
    simp only [hH_eq, Matrix.add_apply, gaplessBundle3DHam, gaplessRingHam, Matrix.of_apply,
      Matrix.diagonal_apply, p0, eq_self_iff_true, and_self, ite_true, hna, ite_false, zero_add]
    norm_num
  rcases hidem with h00 | h00
  · have hPe0 : Matrix.toEuclideanLin P e0 = 0 := by
      apply WithLp.ofLp_injective
      ext q
      rw [ofLp_toEuclideanLin, Matrix.mulVec, dotProduct, Finset.sum_eq_single p0]
      · simp only [he0_apply, ite_true, mul_one, WithLp.ofLp_zero, Pi.zero_apply]
        by_cases hq : q = p0
        · rw [hq, h00]
        · exact hcol_zero q hq
      · intro r _ hr; simp [he0_apply, hr]
      · intro h; exact absurd (Finset.mem_univ p0) h
    have hcomm : H * P = P * H :=
      (hH.cfc_mul_eq_mul_cfc hH rfl ((Set.Iic (0 : ℝ)).indicator (1 : ℝ → ℝ))).symm
    have hPHe0 : Matrix.toEuclideanLin P (Matrix.toEuclideanLin H e0) = 0 := by
      have hcomp : Matrix.toEuclideanLin P (Matrix.toEuclideanLin H e0) =
          Matrix.toEuclideanLin H (Matrix.toEuclideanLin P e0) := by
        apply WithLp.ofLp_injective
        simp only [ofLp_toEuclideanLin]
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hcomm]
      rw [hcomp, hPe0, map_zero]
    let w : EuclideanSpace ℂ (BundleSite3D 1) := Matrix.toEuclideanLin H e0 - (4 : ℂ) • e0
    have hPw : Matrix.toEuclideanLin P w = 0 := by
      simp [w, map_sub, map_smul, hPHe0, hPe0]
    have hge := (re_inner_ham_of_fermiProj_fix_or_zero hH w).2 hPw
    let p1 : BundleSite3D 1 := (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩)
    let p5 : BundleSite3D 1 := (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨5, by omega⟩)
    have hp1_ne_p5 : p1 ≠ p5 := by decide
    have hw_ofLp : ∀ q : BundleSite3D 1, w.ofLp q = if q = p1 ∨ q = p5 then (-1 : ℂ) else 0 := by
      intro q
      have hHe : (Matrix.toEuclideanLin H e0).ofLp q = H q p0 := by
        rw [ofLp_toEuclideanLin, Matrix.mulVec, dotProduct, Finset.sum_eq_single p0]
        · simp [he0_apply]
        · intro r _ hr; simp [he0_apply, hr]
        · intro h; exact absurd (Finset.mem_univ p0) h
      have hwe : w.ofLp q = H q p0 - (4 : ℂ) * e0.ofLp q := by
        change (Matrix.toEuclideanLin H e0).ofLp q - (4 : ℂ) * e0.ofLp q = _
        rw [hHe]
      rw [hwe, he0_apply]
      by_cases hq0 : q = p0
      · subst hq0
        have h1 : p0 ≠ p1 := by decide
        have h5 : p0 ≠ p5 := by decide
        simp [hH00, h1, h5]
      · rw [if_neg hq0, mul_zero, sub_zero, hH_eq, Matrix.add_apply,
          Matrix.diagonal_apply_ne _ hq0, add_zero]
        simp only [gaplessBundle3DHam, gaplessRingHam, Matrix.of_apply]
        have hiff : (q.1 = p0.1 ∧ q.2.1 = p0.2.1 ∧ ringAdj (4 * 1 + 2) q.2.2 p0.2.2) ↔
            q = p1 ∨ q = p5 := by
          rw [ringAdj_iff_next_or_prev (by omega)]
          simp only [p0, p1, p5, Prod.ext_iff, Fin.ext_iff]
          have hq3 := q.2.2.isLt
          constructor
          · rintro ⟨h1, h2, h3 | h3⟩
            · right; exact ⟨h1, h2, by omega⟩
            · left; exact ⟨h1, h2, by omega⟩
          · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
            · exact ⟨h1, h2, Or.inr (by omega)⟩
            · exact ⟨h1, h2, Or.inl (by omega)⟩
        by_cases hc : q = p1 ∨ q = p5
        · have h123 := hiff.mpr hc
          rw [if_pos ⟨h123.1, h123.2.1⟩, if_pos h123.2.2, if_pos hc]
        · rw [if_neg hc]
          by_cases h12 : q.1 = p0.1 ∧ q.2.1 = p0.2.1
          · have h3 : ¬ ringAdj (4 * 1 + 2) q.2.2 p0.2.2 :=
              fun hr => hc (hiff.mp ⟨h12.1, h12.2, hr⟩)
            rw [if_pos h12, if_neg h3]
          · rw [if_neg h12]
    have hH11 : H p1 p1 = -4 := by
      have hna : ¬ ringAdj (4 * 1 + 2) ⟨1, by omega⟩ ⟨1, by omega⟩ := by
        unfold ringAdj; rw [(ringDist _).self_eq_zero]; norm_num
      simp only [hH_eq, Matrix.add_apply, gaplessBundle3DHam, gaplessRingHam, Matrix.of_apply,
        Matrix.diagonal_apply, p1, eq_self_iff_true, and_self, ite_true, hna, ite_false, zero_add]
      norm_num
    have hH55 : H p5 p5 = -4 := by
      have hna : ¬ ringAdj (4 * 1 + 2) ⟨5, by omega⟩ ⟨5, by omega⟩ := by
        unfold ringAdj; rw [(ringDist _).self_eq_zero]; norm_num
      simp only [hH_eq, Matrix.add_apply, gaplessBundle3DHam, gaplessRingHam, Matrix.of_apply,
        Matrix.diagonal_apply, p5, eq_self_iff_true, and_self, ite_true, hna, ite_false, zero_add]
      norm_num
    have hH15 : H p1 p5 = 0 := by
      have hna : ¬ ringAdj (4 * 1 + 2) ⟨1, by omega⟩ ⟨5, by omega⟩ := by
        rw [ringAdj_iff_next_or_prev (by omega)]; decide
      simp only [hH_eq, Matrix.add_apply, gaplessBundle3DHam, gaplessRingHam, Matrix.of_apply,
        Matrix.diagonal_apply, hp1_ne_p5, ite_false, add_zero, p1, p5, eq_self_iff_true,
        and_self, ite_true, hna]
    have hH51 : H p5 p1 = 0 := by
      have hna : ¬ ringAdj (4 * 1 + 2) ⟨5, by omega⟩ ⟨1, by omega⟩ := by
        rw [ringAdj_iff_next_or_prev (by omega)]; decide
      simp only [hH_eq, Matrix.add_apply, gaplessBundle3DHam, gaplessRingHam, Matrix.of_apply,
        Matrix.diagonal_apply, hp1_ne_p5.symm, ite_false, add_zero, p5, p1, eq_self_iff_true,
        and_self, ite_true, hna]
    have hHw : ∀ q : BundleSite3D 1, (Matrix.toEuclideanLin H w).ofLp q =
        -(H q p1 + H q p5) := fun q => by
      rw [ofLp_toEuclideanLin, Matrix.mulVec, dotProduct]
      have hfilt : ∑ r : BundleSite3D 1, H q r * w.ofLp r =
          ∑ r ∈ ({p1, p5} : Finset (BundleSite3D 1)), H q r * w.ofLp r := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr => ?_
        have hnr : ¬ (r = p1 ∨ r = p5) := by simpa [Finset.mem_insert, Finset.mem_singleton] using hr
        rw [hw_ofLp, if_neg hnr, mul_zero]
      rw [hfilt, Finset.sum_pair hp1_ne_p5, hw_ofLp p1, hw_ofLp p5]
      simp only [true_or, or_true, ite_true]
      ring
    have hval : (inner ℂ w (Matrix.toEuclideanLin H w)).re = -8 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp only [Pi.star_apply]
      have hfilt : ∑ q : BundleSite3D 1, (Matrix.toEuclideanLin H w).ofLp q * star (w.ofLp q) =
          ∑ q ∈ ({p1, p5} : Finset (BundleSite3D 1)),
            (Matrix.toEuclideanLin H w).ofLp q * star (w.ofLp q) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun q _ hq => ?_
        have hnq : ¬ (q = p1 ∨ q = p5) := by simpa [Finset.mem_insert, Finset.mem_singleton] using hq
        rw [hw_ofLp, if_neg hnq, star_zero, mul_zero]
      rw [hfilt, Finset.sum_pair hp1_ne_p5, hw_ofLp p1, hw_ofLp p5, hHw p1, hHw p5,
        hH11, hH15, hH51, hH55]
      simp only [true_or, or_true, ite_true]
      norm_num
    linarith
  · have hPe0 : Matrix.toEuclideanLin P e0 = e0 := by
      apply WithLp.ofLp_injective
      ext q
      rw [ofLp_toEuclideanLin, Matrix.mulVec, dotProduct, Finset.sum_eq_single p0]
      · simp only [he0_apply, ite_true, mul_one]
        by_cases hq : q = p0
        · rw [hq, h00, if_pos rfl]
        · rw [hcol_zero q hq, if_neg hq]
      · intro r _ hr; simp [he0_apply, hr]
      · intro h; exact absurd (Finset.mem_univ p0) h
    have hle := (re_inner_ham_of_fermiProj_fix_or_zero hH e0).1 hPe0
    have hval : (inner ℂ e0 (Matrix.toEuclideanLin H e0)).re = 4 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, ofLp_toEuclideanLin, dotProduct,
        Finset.sum_eq_single p0]
      · simp only [Pi.star_apply, he0_apply, ite_true, star_one, Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single p0]
        · simp [he0_apply, hH00]
        · intro r _ hr; simp [he0_apply, hr]
        · intro h; exact absurd (Finset.mem_univ p0) h
      · intro r _ hr; simp [he0_apply, hr]
      · intro h; exact absurd (Finset.mem_univ p0) h
    linarith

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
  have hcube1_card : (bundleCube3D 1).card = 1 := by
    have h := (bundleCube3D_and_slab_geometry 1).1
    norm_num at h; exact h
  have hbd1_card : (innerBoundary (bundleTorusAdj3D 1) (bundleCube3D 1)).card = 1 := by
    have hlo : 1 ≤ (innerBoundary (bundleTorusAdj3D 1) (bundleCube3D 1)).card := by
      have h := (bundleCube3D_and_slab_geometry 1).2.1
      simpa using h
    have hhi : (innerBoundary (bundleTorusAdj3D 1) (bundleCube3D 1)).card ≤ 1 := by
      classical
      rw [← hcube1_card]
      exact Finset.card_le_card (Finset.filter_subset _ _)
    omega
  have hhop_wit : weaklyCoupledBundle3DHam 2 (1 / 8)
      (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩)
      (⟨1, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩) = (-(1 / 8 : ℝ) : ℂ) := by
    have hne01 : (⟨0, by omega⟩ : Fin (2 * 2 + 2)) ≠ ⟨1, by omega⟩ := by decide
    have hadj01 : ringAdj (2 * 2 + 2) ⟨0, by omega⟩ ⟨1, by omega⟩ :=
      (ringAdj_iff_next_or_prev (by omega) _ _).mpr (Or.inl (by decide))
    have hcond2 : ringAdj (2 * 2 + 2) ⟨0, by omega⟩ ⟨1, by omega⟩ ∧
        (⟨0, by omega⟩ : Fin (2 * 2 + 2)) = ⟨0, by omega⟩ ∧
        (⟨0, by omega⟩ : Fin (4 * 2 + 2)) = ⟨0, by omega⟩ := ⟨hadj01, rfl, rfl⟩
    simp only [weaklyCoupledBundle3DHam, gaplessBundle3DHam, Matrix.of_apply]
    rw [if_neg (fun h => hne01 h.1), if_pos hcond2, if_neg (fun h => hne01 h.1)]
    push_cast; ring
  have hslab2_bd : (innerBoundary (bundleTorusAdj3D 2) (bundleSlab3D 2)).card = 72 := by
    have h := (bundleCube3D_and_slab_geometry 2).2.2.2.2.2.2.2 (by omega)
    norm_num at h; exact h
  have hgapped_gap : ∀ (L : ℕ) (i : BundleSite3D L),
      2 ≤ |(staggeredBundle3DHam_isHermitian L 4 0).eigenvalues i| := fun L i => by
    have h := staggeredBundle3DHam_spectral_gap L 4 0 (by norm_num) i
    norm_num at h; exact h
  refine ⟨hcube1_card, hbd1_card, ?_, ?_, hhop_wit, hslab2_bd, ?_, ?_, hgapped_gap, ?_, ?_⟩
  · rw [Sᵥₙ_fermiSeaReducedState_eq_fermiTraceFunctional]
    exact witness_cube1_fermiTrace
  · rw [Sᵥₙ_fermiSeaReducedState_eq_fermiTraceFunctional, witness_cube1_fermiTrace]
    exact Real.log_pos (by norm_num)
  · rw [Sᵥₙ_fermiSeaReducedState_eq_fermiTraceFunctional, div_le_iff₀ (sq_pos_of_pos Real.pi_pos)]
    exact witness_slab2_fermiTrace_lo
  · rw [Sᵥₙ_fermiSeaReducedState_eq_fermiTraceFunctional]
    exact witness_slab2_fermiTrace_pos
  · intro L
    have h1 := staggeredBundle3DHam_uniform_area_law_vonNeumann 4 0 (by norm_num) L
      (bundleSite3DOrder L) (bundleCube3D L)
    have h2 : 2 + 4 * |(0 : ℝ)| = 2 := by norm_num
    have h4 : 2 * ((4 : ℝ) - 2) = 4 := by norm_num
    rw [h2, h4] at h1
    have hbd : ((innerBoundary (bundleTorusAdj3D L) (bundleCube3D L)).card : ℝ) ≤ 6 * (L : ℝ) ^ 2 := by
      exact_mod_cast (bundleCube3D_and_slab_geometry L).2.2.1
    have hcpos : 0 ≤ boxAreaLawConst 3 1 2 4 :=
      (boxAreaLawConst_pos 3 one_pos (by norm_num) (by norm_num)).le
    have hmul := mul_le_mul_of_nonneg_left hbd hcpos
    exact h1.trans (by simpa only [mul_assoc, mul_left_comm, mul_comm] using hmul)
  · rw [Sᵥₙ_fermiSeaReducedState_eq_fermiTraceFunctional]
    exact witness_gapped1_fermiTrace_pos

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

end PhysProof.Physics.CondensedMatter.GaplessBundle3DAreaViolation
