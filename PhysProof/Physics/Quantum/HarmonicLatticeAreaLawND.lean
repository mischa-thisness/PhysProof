import PhysProof.Physics.Quantum.HarmonicLatticeAreaLaw1D

/-! Multi-Dimensional Harmonic Lattice Area Law — Open-box ground-state correlation entropy upper bound assuming T=I, real-symmetric V in [g,M] (0<g≤M), range R>0 (Cramer et al. 2006; no Fock bridge, thermal, q-p/p-p, tori, QFT). -/

noncomputable section

open scoped BigOperators Matrix
open PhysProof.Physics.CondensedMatter.GappedFreeFermionAreaLaw
open PhysProof.Physics.Quantum.GaussianOscillatorDecay
open PhysProof.Physics.Quantum.HarmonicLatticeAreaLaw1D

namespace PhysProof.Physics.Quantum.HarmonicLatticeAreaLawND

def harmonicAreaLawConstND (d : ℕ) (g M R : ℝ) : ℝ :=
  let r := harmonicDecayFactor g M R
  let s := ((1 + r) / (1 - r)) ^ d
  Real.sqrt (M / g) * Real.sqrt (Real.sqrt (M / g)) * (s * (s - 1))

def boxOneEquiv (N : ℕ) : Box ![N] ≃ Fin N where
  toFun x := x 0
  invFun i k := Fin.cases (motive := fun k : Fin 1 => Fin (![N] k)) i (fun j => Fin.elim0 j) k
  left_inv x := by
    funext k
    fin_cases k
    rfl
  right_inv _ := rfl

open Classical in
def gappedBoxCoupling {d : ℕ} (L : Fin d → ℕ) : Matrix (Box L) (Box L) ℝ :=
  Matrix.of fun x y =>
    if x = y then 2 * (d : ℝ) + 1
    else if boxAdj L x y then -1
    else 0

def unitCubeOrigin (d : ℕ) : Box (fun _ : Fin d => 2) :=
  fun _ => ⟨0, Nat.zero_lt_two⟩

def halfBox2D (L : ℕ) : Finset (Box ![2 * L, L]) :=
  Finset.univ.filter fun x : Box ![2 * L, L] => (x 0).val < L

def nonlocalBoxPairCoupling2D (L : ℕ) :
    Matrix (Box ![2 * L, L]) (Box ![2 * L, L]) ℝ :=
  Matrix.of fun x y =>
    if x = y then 2
    else if x 1 = y 1 ∧ ((x 0).val + L = (y 0).val ∨ (y 0).val + L = (x 0).val) then -1
    else 0

open Classical in
def box2x2Laplacian (ε : ℝ) : Matrix (Box ![2, 2]) (Box ![2, 2]) ℝ :=
  Matrix.of fun x y =>
    if x = y then 2 + ε
    else if boxAdj ![2, 2] x y then -1
    else 0

private lemma cfc_submatrix_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) (M : Matrix κ κ ℝ) (f : ℝ → ℝ) :
    cfc f (M.submatrix e e) = (cfc f M).submatrix e e := by
  let φ : Matrix κ κ ℝ ≃⋆ₐ[ℝ] Matrix ι ι ℝ := Matrix.reindexStarAlgEquiv ℝ ℝ e.symm
  have hφ_apply : ∀ X : Matrix κ κ ℝ, φ X = X.submatrix e e := fun _ => rfl
  rw [← hφ_apply M, ← hφ_apply (cfc f M)]
  by_cases hM : IsSelfAdjoint M
  · have hφM : IsSelfAdjoint (φ M) := hM.map φ
    have hcont_φ : Continuous φ :=
      (φ.toLinearMap : Matrix κ κ ℝ →ₗ[ℝ] Matrix ι ι ℝ).continuous_of_finiteDimensional
    exact (StarAlgHomClass.map_cfc φ f M (M.finite_real_spectrum.continuousOn f)
      hcont_φ hM hφM).symm
  · have hφM : ¬ IsSelfAdjoint (φ M) := fun h => hM (by simpa using h.map φ.symm)
    rw [cfc_apply_of_not_predicate M hM, cfc_apply_of_not_predicate (φ M) hφM, map_zero]

private lemma gaussianGroundEntropy_submatrix_equiv {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) (V : Matrix κ κ ℝ) (A : Finset κ) :
    gaussianGroundEntropy (V.submatrix e e) (A.map e.symm.toEmbedding) =
      gaussianGroundEntropy V A := by
  let A' : Finset ι := A.map e.symm.toEmbedding
  let eA : A' ≃ A :=
    { toFun := fun x => ⟨e x.val, by
        obtain ⟨y, hy, hxy⟩ := Finset.mem_map.mp x.property
        simpa [← hxy] using hy⟩
      invFun := fun y => ⟨e.symm y.val, Finset.mem_map.mpr ⟨y.val, y.property, rfl⟩⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.val) }
  have hX : blockDiag (gaussianPosCov (V.submatrix e e)) A' =
      (blockDiag (gaussianPosCov V) A).submatrix eA eA := by
    ext x y
    simp only [blockDiag, gaussianPosCov, cfc_submatrix_equiv, Matrix.submatrix_apply,
      Matrix.smul_apply, smul_eq_mul, eA, Equiv.coe_fn_mk]
  have hP : blockDiag (gaussianMomCov (V.submatrix e e)) A' =
      (blockDiag (gaussianMomCov V) A).submatrix eA eA := by
    ext x y
    simp only [blockDiag, gaussianMomCov, cfc_submatrix_equiv, Matrix.submatrix_apply,
      Matrix.smul_apply, smul_eq_mul, eA, Equiv.coe_fn_mk]
  have hS : posCovBlockSqrt (V.submatrix e e) A' = (posCovBlockSqrt V A).submatrix eA eA := by
    unfold posCovBlockSqrt
    rw [hX, cfc_submatrix_equiv]
  have hK : symplecticSqBlock (V.submatrix e e) A' = (symplecticSqBlock V A).submatrix eA eA := by
    unfold symplecticSqBlock
    rw [hS, hP]
    simp only [Matrix.submatrix_mul_equiv]
  unfold gaussianGroundEntropy
  rw [hK, cfc_submatrix_equiv]
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact Equiv.sum_comp eA fun x : A =>
    cfc (fun μ : ℝ => bosonicModeEntropy (Real.sqrt μ)) (symplecticSqBlock V A) x x

theorem harmonicAreaLawConstND_one_eq_1D (g M R : ℝ) :
    harmonicAreaLawConstND 1 g M R = harmonicAreaLawConst1D g M R := by
  unfold harmonicAreaLawConstND harmonicAreaLawConst1D
  dsimp only
  by_cases h : 1 - harmonicDecayFactor g M R = 0
  · simp [h]
  · rw [pow_one]
    field_simp [h]
    ring

theorem harmonic_lattice_nd_area_law
    (d : ℕ) (g M R : ℝ) (hg : 0 < g) (hgM : g ≤ M) (hR : 0 < R) :
    0 ≤ harmonicAreaLawConstND d g M R ∧
    (1 ≤ d → g < M → 0 < harmonicAreaLawConstND d g M R) ∧
    (d = 0 ∨ g = M → harmonicAreaLawConstND d g M R = 0) ∧
    ∀ (L : Fin d → ℕ) (V : Matrix (Box L) (Box L) ℝ) (hV : V.IsHermitian),
      (∀ k : Box L, g ≤ hV.eigenvalues k) →
      (∀ k : Box L, hV.eigenvalues k ≤ M) →
      (∀ x y : Box L, R < (boxDist L).dist x y → V x y = 0) →
      ∀ A : Finset (Box L),
        gaussianGroundEntropy V A ≤
          harmonicAreaLawConstND d g M R * ((innerBoundary (boxAdj L) A).card : ℝ) := by
  have hM : 0 < M := lt_of_lt_of_le hg hgM
  have hq0 : 0 ≤ 1 - g / M := sub_nonneg.mpr ((div_le_one hM).mpr hgM)
  have hq1 : 1 - g / M < 1 := by
    have : 0 < g / M := div_pos hg hM
    linarith
  set r : ℝ := harmonicDecayFactor g M R
  have hr0 : 0 ≤ r := Real.rpow_nonneg hq0 (1 / R)
  have hr1 : r < 1 := Real.rpow_lt_one hq0 hq1 (one_div_pos.mpr hR)
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  set s : ℝ := ((1 + r) / (1 - r)) ^ d
  have hq_ge1 : (1 : ℝ) ≤ (1 + r) / (1 - r) := (one_le_div h1r_pos).mpr (by linarith)
  have hs_ge1 : (1 : ℝ) ≤ s := one_le_pow₀ hq_ge1
  have hconst_nn : 0 ≤ harmonicAreaLawConstND d g M R := by
    unfold harmonicAreaLawConstND
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (mul_nonneg (by linarith) (by linarith))
  have hconst_pos : 1 ≤ d → g < M → 0 < harmonicAreaLawConstND d g M R := fun hd hlt => by
    unfold harmonicAreaLawConstND
    have hq_pos : 0 < 1 - g / M := sub_pos.mpr ((div_lt_one hM).mpr hlt)
    have hr_pos : 0 < r := Real.rpow_pos_of_pos hq_pos (1 / R)
    have hq_gt1 : (1 : ℝ) < (1 + r) / (1 - r) := (one_lt_div h1r_pos).mpr (by linarith)
    have hs_gt1 : (1 : ℝ) < s := one_lt_pow₀ hq_gt1 (by omega)
    have hs1 : 0 < Real.sqrt (M / g) := Real.sqrt_pos.mpr (div_pos hM hg)
    have hs2 : 0 < Real.sqrt (Real.sqrt (M / g)) := Real.sqrt_pos.mpr hs1
    exact mul_pos (mul_pos hs1 hs2) (mul_pos (by linarith) (by linarith))
  have hconst_zero : d = 0 ∨ g = M → harmonicAreaLawConstND d g M R = 0 := by
    rintro (rfl | heq)
    · unfold harmonicAreaLawConstND
      simp
    · unfold harmonicAreaLawConstND harmonicDecayFactor
      rw [heq, div_self hM.ne', sub_self, Real.zero_rpow (one_div_pos.mpr hR).ne']
      norm_num
  refine ⟨hconst_nn, hconst_pos, hconst_zero, fun L V hV hlow hhigh hrange A => ?_⟩
  by_cases hd0 : d = 0
  · subst hd0
    obtain ⟨_, _, _, _, _, _, _, _, hzero_iff, _⟩ :=
      gaussianGroundEntropy_symplectic_and_cut_bound V hV g M hg hgM hlow hhigh A
    have hoff : blockOffDiag V A = 0 := by
      ext x y
      exfalso
      have hxy : x.val = y.val := funext fun k => Fin.elim0 k
      exact Finset.mem_compl.mp y.property (hxy ▸ x.property)
    rw [hzero_iff.mpr hoff, hconst_zero (Or.inl rfl), zero_mul]
  · rcases eq_or_lt_of_le hgM with heq | hlt
    · have hVeq : V = g • (1 : Matrix (Box L) (Box L) ℝ) := by
        have hcongr : cfc (fun t : ℝ => t) V = cfc (fun _ : ℝ => g) V := by
          refine cfc_congr fun t ht => ?_
          obtain ⟨k, rfl⟩ := hV.spectrum_real_eq_range_eigenvalues ▸ ht
          exact le_antisymm (heq ▸ hhigh k) (hlow k)
        have h1 : V = cfc (fun t : ℝ => t) V := (cfc_id' ℝ V hV.isSelfAdjoint).symm
        rw [h1, hcongr, cfc_const g V hV.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]
      have hoff : blockOffDiag V A = 0 := by
        ext x y
        have hne : x.val ≠ y.val := fun h => Finset.mem_compl.mp y.property (h ▸ x.property)
        simp [hVeq, blockOffDiag, hne]
      obtain ⟨_, _, _, _, _, _, _, _, hzero_iff, _⟩ :=
        gaussianGroundEntropy_symplectic_and_cut_bound V hV g M hg hgM hlow hhigh A
      rw [hzero_iff.mpr hoff, hconst_zero (Or.inr heq), zero_mul]
    · obtain ⟨_, _, _, _, _, _, _, _, _, hcut⟩ :=
        gaussianGroundEntropy_symplectic_and_cut_bound V hV g M hg hgM hlow hhigh A
      have hdecay := (gaussian_oscillator_sqrt_invSqrt_exp_decay (boxDist L) V hV g M R
        hg hgM hR hlow hhigh hrange).2.2.2.2.2.2.2
      have hq_pos : 0 < 1 - g / M := sub_pos.mpr ((div_lt_one hM).mpr hlt)
      have hr_pos : 0 < r := Real.rpow_pos_of_pos hq_pos (1 / R)
      set α : ℝ := -Real.log r
      have hα_pos : 0 < α := neg_pos.mpr (Real.log_neg hr_pos hr1)
      have hexp_neg_α : Real.exp (-α) = r := by
        simp only [α, neg_neg, Real.exp_log hr_pos]
      have h1d_eq : oneDimExpSumBound α = (1 + r) / (1 - r) := by
        unfold oneDimExpSumBound
        rw [hexp_neg_α]
      have hrpow_eq : ∀ t : ℝ, (1 - g / M) ^ (t / R) = Real.exp (-α * t) := fun t => by
        have hdiv : t / R = (1 / R) * t := by ring
        rw [hdiv, Real.rpow_mul hq_pos.le]
        change r ^ t = Real.exp (-α * t)
        rw [Real.rpow_def_of_pos hr_pos]
        simp only [α, neg_neg]
      have hentry : ∀ x y : Box L,
          |gaussianPosCov V x y| ≤
            (Real.sqrt (1 / g) / 2) * Real.exp (-α * (boxDist L).dist x y) := fun x y => by
        simpa only [hrpow_eq] using (hdecay x y).1
      have hpair : ∀ x ∈ A, ∀ y ∈ Aᶜ,
          Real.exp (-α * (boxDist L).dist x y) ≤
            ∑ u ∈ innerBoundary (boxAdj L) A,
              Real.exp (-α * (boxDist L).dist u x) * Real.exp (-α * (boxDist L).dist u y) := by
        intro x hx y hy
        obtain ⟨u, hu, htri⟩ := box_boundary_crossing L A hx hy
        have hexp_le : Real.exp (-α * (boxDist L).dist x y) ≤
            Real.exp (-α * (boxDist L).dist u x) * Real.exp (-α * (boxDist L).dist u y) := by
          rw [← Real.exp_add, (boxDist L).symm u x]
          apply Real.exp_le_exp.mpr
          have : -α * (boxDist L).dist x u + -α * (boxDist L).dist u y =
              -α * ((boxDist L).dist x u + (boxDist L).dist u y) := by ring
          rw [this]
          nlinarith
        exact hexp_le.trans (Finset.single_le_sum
          (fun _ _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hu)
      have hsum_exp : ∑ x ∈ A, ∑ y ∈ Aᶜ, Real.exp (-α * (boxDist L).dist x y) ≤
          (s * (s - 1)) * ((innerBoundary (boxAdj L) A).card : ℝ) := by
        calc ∑ x ∈ A, ∑ y ∈ Aᶜ, Real.exp (-α * (boxDist L).dist x y)
            ≤ ∑ x ∈ A, ∑ y ∈ Aᶜ, ∑ u ∈ innerBoundary (boxAdj L) A,
                Real.exp (-α * (boxDist L).dist u x) * Real.exp (-α * (boxDist L).dist u y) :=
              Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hpair x hx y hy
          _ = ∑ u ∈ innerBoundary (boxAdj L) A,
                (∑ x ∈ A, Real.exp (-α * (boxDist L).dist u x)) *
                (∑ y ∈ Aᶜ, Real.exp (-α * (boxDist L).dist u y)) := by
              calc ∑ x ∈ A, ∑ y ∈ Aᶜ, ∑ u ∈ innerBoundary (boxAdj L) A,
                      Real.exp (-α * (boxDist L).dist u x) * Real.exp (-α * (boxDist L).dist u y)
                  = ∑ x ∈ A, ∑ u ∈ innerBoundary (boxAdj L) A, ∑ y ∈ Aᶜ,
                      Real.exp (-α * (boxDist L).dist u x) * Real.exp (-α * (boxDist L).dist u y) :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ u ∈ innerBoundary (boxAdj L) A, ∑ x ∈ A, ∑ y ∈ Aᶜ,
                      Real.exp (-α * (boxDist L).dist u x) * Real.exp (-α * (boxDist L).dist u y) :=
                    Finset.sum_comm
                _ = ∑ u ∈ innerBoundary (boxAdj L) A,
                      (∑ x ∈ A, Real.exp (-α * (boxDist L).dist u x)) *
                      (∑ y ∈ Aᶜ, Real.exp (-α * (boxDist L).dist u y)) := by
                    refine Finset.sum_congr rfl fun _ _ => ?_
                    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          _ ≤ ∑ _u ∈ innerBoundary (boxAdj L) A, s * (s - 1) := by
              refine Finset.sum_le_sum fun u hu => ?_
              have huA : u ∈ A := by
                simp only [innerBoundary, Finset.mem_filter] at hu
                exact hu.1
              have hsum_u : ∑ z : Box L, Real.exp (-α * (boxDist L).dist u z) ≤ s := by
                simpa only [s, h1d_eq] using box_exp_sum_le L hα_pos u
              have hA_le : ∑ x ∈ A, Real.exp (-α * (boxDist L).dist u x) ≤ s :=
                (Finset.sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le).trans hsum_u
              have hAc_sub : Aᶜ ⊆ Finset.univ.erase u := fun y hy =>
                Finset.mem_erase.mpr ⟨fun hEq => Finset.mem_compl.mp hy (hEq ▸ huA),
                  Finset.mem_univ y⟩
              have hAc_le : ∑ y ∈ Aᶜ, Real.exp (-α * (boxDist L).dist u y) ≤ s - 1 := by
                have hsub : ∑ y ∈ Aᶜ, Real.exp (-α * (boxDist L).dist u y) ≤
                    ∑ z ∈ Finset.univ.erase u, Real.exp (-α * (boxDist L).dist u z) :=
                  Finset.sum_le_sum_of_subset_of_nonneg hAc_sub
                    fun _ _ _ => (Real.exp_pos _).le
                have hsplit : 1 + ∑ z ∈ Finset.univ.erase u, Real.exp (-α * (boxDist L).dist u z) =
                    ∑ z : Box L, Real.exp (-α * (boxDist L).dist u z) := by
                  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), (boxDist L).self_eq_zero,
                    mul_zero, Real.exp_zero]
                linarith
              exact mul_le_mul hA_le hAc_le
                (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (by linarith)
          _ = (s * (s - 1)) * ((innerBoundary (boxAdj L) A).card : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hsum_cut : ∑ x ∈ A, ∑ y ∈ Aᶜ, |gaussianPosCov V x y| ≤
          (Real.sqrt (1 / g) / 2) *
            ((s * (s - 1)) * ((innerBoundary (boxAdj L) A).card : ℝ)) := by
        calc ∑ x ∈ A, ∑ y ∈ Aᶜ, |gaussianPosCov V x y|
            ≤ ∑ x ∈ A, ∑ y ∈ Aᶜ,
                (Real.sqrt (1 / g) / 2) * Real.exp (-α * (boxDist L).dist x y) :=
              Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hentry x y
          _ = (Real.sqrt (1 / g) / 2) *
                ∑ x ∈ A, ∑ y ∈ Aᶜ, Real.exp (-α * (boxDist L).dist x y) := by
              simp_rw [← Finset.mul_sum]
          _ ≤ (Real.sqrt (1 / g) / 2) *
                ((s * (s - 1)) * ((innerBoundary (boxAdj L) A).card : ℝ)) :=
              mul_le_mul_of_nonneg_left hsum_exp (by positivity)
      have hpref : 2 * Real.sqrt M * Real.sqrt (Real.sqrt (M / g)) * (Real.sqrt (1 / g) / 2) =
          Real.sqrt (M / g) * Real.sqrt (Real.sqrt (M / g)) := by
        have hsqrt_div : Real.sqrt M * Real.sqrt (1 / g) = Real.sqrt (M / g) := by
          rw [← Real.sqrt_mul hM.le, mul_one_div]
        calc 2 * Real.sqrt M * Real.sqrt (Real.sqrt (M / g)) * (Real.sqrt (1 / g) / 2)
            = (Real.sqrt M * Real.sqrt (1 / g)) * Real.sqrt (Real.sqrt (M / g)) := by ring
          _ = Real.sqrt (M / g) * Real.sqrt (Real.sqrt (M / g)) := by rw [hsqrt_div]
      calc gaussianGroundEntropy V A
          ≤ 2 * Real.sqrt M * Real.sqrt (Real.sqrt (M / g)) *
              ∑ x ∈ A, ∑ y ∈ Aᶜ, |gaussianPosCov V x y| := hcut
        _ ≤ 2 * Real.sqrt M * Real.sqrt (Real.sqrt (M / g)) *
              ((Real.sqrt (1 / g) / 2) *
                ((s * (s - 1)) * ((innerBoundary (boxAdj L) A).card : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum_cut (by positivity)
        _ = (2 * Real.sqrt M * Real.sqrt (Real.sqrt (M / g)) * (Real.sqrt (1 / g) / 2)) *
              (s * (s - 1)) * ((innerBoundary (boxAdj L) A).card : ℝ) := by ring
        _ = harmonicAreaLawConstND d g M R * ((innerBoundary (boxAdj L) A).card : ℝ) := by
            rw [hpref]; rfl

theorem harmonic_lattice_nd_recovers_1d :
    (∀ g M R : ℝ, harmonicAreaLawConstND 1 g M R = harmonicAreaLawConst1D g M R) ∧
    (∀ (N : ℕ) (x y : Box ![N]),
      (boxDist ![N]).dist x y = (chainDist N).dist (boxOneEquiv N x) (boxOneEquiv N y)) ∧
    (∀ (N : ℕ) (x y : Box ![N]),
      boxAdj ![N] x y ↔ chainAdj N (boxOneEquiv N x) (boxOneEquiv N y)) ∧
    (∀ (N : ℕ) (A : Finset (Fin N)),
      (innerBoundary (boxAdj ![N]) (A.map (boxOneEquiv N).symm.toEmbedding)).card =
        (innerBoundary (chainAdj N) A).card) ∧
    (∀ (N : ℕ) (V : Matrix (Fin N) (Fin N) ℝ) (A : Finset (Fin N)),
      gaussianGroundEntropy (V.submatrix (boxOneEquiv N) (boxOneEquiv N))
        (A.map (boxOneEquiv N).symm.toEmbedding) = gaussianGroundEntropy V A) ∧
    (∀ N : ℕ,
      (gappedChainCoupling N).submatrix (boxOneEquiv N) (boxOneEquiv N) =
        gappedBoxCoupling ![N]) ∧
    (∀ (g M R : ℝ), 0 < g → g ≤ M → 0 < R →
      ∀ (N : ℕ) (V : Matrix (Fin N) (Fin N) ℝ) (hV : V.IsHermitian),
        (∀ k : Fin N, g ≤ hV.eigenvalues k) →
        (∀ k : Fin N, hV.eigenvalues k ≤ M) →
        (∀ i j : Fin N, R < (chainDist N).dist i j → V i j = 0) →
        ∀ A : Finset (Fin N),
          gaussianGroundEntropy V A ≤
            harmonicAreaLawConstND 1 g M R * ((innerBoundary (chainAdj N) A).card : ℝ)) := by
  have hdist : ∀ (N : ℕ) (x y : Box ![N]),
      (boxDist ![N]).dist x y = (chainDist N).dist (boxOneEquiv N x) (boxOneEquiv N y) := by
    intro N x y
    simp only [boxDist, chainDist, Fin.sum_univ_one]
    rfl
  have hadj : ∀ (N : ℕ) (x y : Box ![N]),
      boxAdj ![N] x y ↔ chainAdj N (boxOneEquiv N x) (boxOneEquiv N y) := by
    intro N x y
    simp only [boxAdj, chainAdj, hdist]
  have hbdry : ∀ (N : ℕ) (A : Finset (Fin N)),
      (innerBoundary (boxAdj ![N]) (A.map (boxOneEquiv N).symm.toEmbedding)).card =
        (innerBoundary (chainAdj N) A).card := by
    classical
    intro N A
    set e := boxOneEquiv N
    have hset : innerBoundary (boxAdj ![N]) (A.map e.symm.toEmbedding) =
        (innerBoundary (chainAdj N) A).map e.symm.toEmbedding := by
      ext x
      simp only [innerBoundary, Finset.mem_filter, Finset.mem_map, Equiv.coe_toEmbedding,
        Finset.mem_compl]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, y, hy, hxy⟩
        refine ⟨a, ⟨ha, e y, fun hey => hy ⟨e y, hey, e.symm_apply_apply y⟩, ?_⟩, rfl⟩
        simpa [e, Equiv.apply_symm_apply] using (hadj N (e.symm a) y).mp hxy
      · rintro ⟨a, ⟨ha, b, hb, hab⟩, rfl⟩
        refine ⟨⟨a, ha, rfl⟩, e.symm b, ?_, ?_⟩
        · rintro ⟨c, hc, hcb⟩
          exact hb ((e.symm.injective hcb) ▸ hc)
        · exact (hadj N (e.symm a) (e.symm b)).mpr (by simpa [e] using hab)
    rw [hset, Finset.card_map]
  have hent : ∀ (N : ℕ) (V : Matrix (Fin N) (Fin N) ℝ) (A : Finset (Fin N)),
      gaussianGroundEntropy (V.submatrix (boxOneEquiv N) (boxOneEquiv N))
        (A.map (boxOneEquiv N).symm.toEmbedding) = gaussianGroundEntropy V A :=
    fun N V A => gaussianGroundEntropy_submatrix_equiv (boxOneEquiv N) V A
  have hcoup : ∀ N : ℕ,
      (gappedChainCoupling N).submatrix (boxOneEquiv N) (boxOneEquiv N) =
        gappedBoxCoupling ![N] := by
    classical
    intro N
    ext x y
    simp only [Matrix.submatrix_apply, gappedChainCoupling, gappedBoxCoupling, Matrix.of_apply,
      Equiv.apply_eq_iff_eq, hadj N, chainAdj]
    norm_num
  have h1d : ∀ (g M R : ℝ), 0 < g → g ≤ M → 0 < R →
      ∀ (N : ℕ) (V : Matrix (Fin N) (Fin N) ℝ) (hV : V.IsHermitian),
        (∀ k : Fin N, g ≤ hV.eigenvalues k) →
        (∀ k : Fin N, hV.eigenvalues k ≤ M) →
        (∀ i j : Fin N, R < (chainDist N).dist i j → V i j = 0) →
        ∀ A : Finset (Fin N),
          gaussianGroundEntropy V A ≤
            harmonicAreaLawConstND 1 g M R * ((innerBoundary (chainAdj N) A).card : ℝ) := by
    intro g M R hg hgM hR N V hV hlow hhigh hrange A
    rw [harmonicAreaLawConstND_one_eq_1D]
    exact ((harmonic_lattice_1d_area_law g M R hg hgM hR).2.2.2 N V hV hlow hhigh hrange).1 A
  exact ⟨harmonicAreaLawConstND_one_eq_1D, hdist, hadj, hbdry, hent, hcoup, h1d⟩

private lemma isHermitian_transpose_eq {ι : Type*}
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) : Aᵀ = A := by
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA

private lemma dotProduct_mulVec_eq_transpose {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (v : m → ℝ) (w : n → ℝ) :
    v ⬝ᵥ (M *ᵥ w) = (Mᵀ *ᵥ v) ⬝ᵥ w := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma eigenvectorBasis_dotProduct_eq_ite {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (i j : ι) :
    (hA.eigenvectorBasis i).ofLp ⬝ᵥ (hA.eigenvectorBasis j).ofLp = if i = j then 1 else 0 := by
  have h := orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal i j
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  simpa [dotProduct_comm] using h

private lemma eigenvalues_bounds_of_dotProduct_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {lo hi : ℝ}
    (hbounds : ∀ v : ι → ℝ, lo * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v) ∧ v ⬝ᵥ (A *ᵥ v) ≤ hi * (v ⬝ᵥ v))
    (k : ι) :
    lo ≤ hA.eigenvalues k ∧ hA.eigenvalues k ≤ hi := by
  set v : ι → ℝ := (hA.eigenvectorBasis k).ofLp
  have hv1 : v ⬝ᵥ v = 1 := by
    simpa using eigenvectorBasis_dotProduct_eq_ite hA k k
  have hv_eig : A *ᵥ v = hA.eigenvalues k • v := hA.mulVec_eigenvectorBasis k
  have hq : v ⬝ᵥ (A *ᵥ v) = hA.eigenvalues k := by
    rw [hv_eig, dotProduct_smul, hv1, smul_eq_mul, mul_one]
  have hb := hbounds v
  rw [hv1, hq, mul_one, mul_one] at hb
  exact hb

private lemma eigenvalues_bounds_of_row_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℝ} (hV : V.IsHermitian) {c B : ℝ}
    (hrow : ∀ i : ι, ∑ j : ι, |(V - c • (1 : Matrix ι ι ℝ)) i j| ≤ B) (k : ι) :
    c - B ≤ hV.eigenvalues k ∧ hV.eigenvalues k ≤ c + B := by
  set H : Matrix ι ι ℝ := V - c • (1 : Matrix ι ι ℝ)
  have hH_sym : ∀ i j : ι, H j i = H i j := fun i j => by
    have hVsym : V j i = V i j := congrFun₂ (isHermitian_transpose_eq hV).symm j i
    simp only [H, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hij : j = i
    · subst hij; simp
    · have hji : i ≠ j := Ne.symm hij
      simp [hij, hji, hVsym]
  refine eigenvalues_bounds_of_dotProduct_mulVec hV (fun v => ?_) k
  have habs : |v ⬝ᵥ (H *ᵥ v)| ≤ B * (v ⬝ᵥ v) := by
    have hexp : v ⬝ᵥ (H *ᵥ v) = ∑ i : ι, ∑ j : ι, H i j * (v i * v j) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hsum1 : ∑ i : ι, ∑ j : ι, |H i j| * ((v i ^ 2 + v j ^ 2) / 2) =
        ∑ i : ι, (∑ j : ι, |H i j|) * v i ^ 2 := by
      have hsplit : ∑ i : ι, ∑ j : ι, |H i j| * ((v i ^ 2 + v j ^ 2) / 2) =
          (∑ i : ι, ∑ j : ι, |H i j| * (v i ^ 2 / 2)) +
          (∑ i : ι, ∑ j : ι, |H i j| * (v j ^ 2 / 2)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hsplit, Finset.sum_comm (f := fun i j => |H i j| * (v j ^ 2 / 2))]
      have hswap : ∑ j : ι, ∑ i : ι, |H i j| * (v j ^ 2 / 2) =
          ∑ i : ι, ∑ j : ι, |H i j| * (v i ^ 2 / 2) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hH_sym]
      rw [hswap, ← two_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    calc |v ⬝ᵥ (H *ᵥ v)|
        = |∑ i : ι, ∑ j : ι, H i j * (v i * v j)| := by rw [hexp]
      _ ≤ ∑ i : ι, |∑ j : ι, H i j * (v i * v j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : ι, ∑ j : ι, |H i j * (v i * v j)| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : ι, ∑ j : ι, |H i j| * ((v i ^ 2 + v j ^ 2) / 2) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          nlinarith [sq_nonneg (|v i| - |v j|), sq_abs (v i), sq_abs (v j)]
      _ = ∑ i : ι, (∑ j : ι, |H i j|) * v i ^ 2 := hsum1
      _ ≤ ∑ i : ι, B * v i ^ 2 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg _)
      _ = B * (v ⬝ᵥ v) := by
          rw [← Finset.mul_sum]; congr 1
          simp only [dotProduct, sq]
  have hrel : v ⬝ᵥ (V *ᵥ v) = c * (v ⬝ᵥ v) + v ⬝ᵥ (H *ᵥ v) := by
    have hVeq : V = c • (1 : Matrix ι ι ℝ) + H := by simp [H]
    conv_lhs => rw [hVeq]
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
  have hbounds := abs_le.mp habs
  constructor <;> linarith

private lemma cfc_smul_one_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (f : ℝ → ℝ) :
    cfc f (c • (1 : Matrix ι ι ℝ)) = f c • (1 : Matrix ι ι ℝ) := by
  have hH : (c • (1 : Matrix ι ι ℝ)).IsHermitian := by
    ext i j
    simp [Matrix.one_apply]
  have heig : ∀ k : ι, hH.eigenvalues k = c := fun k => by
    have hb := eigenvalues_bounds_of_dotProduct_mulVec hH (lo := c) (hi := c) (fun v => by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      exact ⟨le_rfl, le_rfl⟩) k
    linarith
  have hcongr : cfc f (c • (1 : Matrix ι ι ℝ)) =
      cfc (fun _ : ℝ => f c) (c • (1 : Matrix ι ι ℝ)) := by
    refine cfc_congr fun t ht => ?_
    obtain ⟨k, rfl⟩ := hH.spectrum_real_eq_range_eigenvalues ▸ ht
    rw [heig k]
  rw [hcongr, cfc_const (f c) (c • (1 : Matrix ι ι ℝ)) hH.isSelfAdjoint,
    Algebra.algebraMap_eq_smul_one]

private lemma gaussianGroundEntropy_of_blocks_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Matrix ι ι ℝ) (A : Finset ι) {x₀ p₀ r : ℝ} (hx0 : 0 ≤ x₀) (hr : 0 ≤ r)
    (hsq : r ^ 2 = x₀ * p₀)
    (hXA : blockDiag (gaussianPosCov V) A = x₀ • (1 : Matrix A A ℝ))
    (hPA : blockDiag (gaussianMomCov V) A = p₀ • (1 : Matrix A A ℝ)) :
    gaussianGroundEntropy V A = (A.card : ℝ) * bosonicModeEntropy r := by
  have hSA : posCovBlockSqrt V A = Real.sqrt x₀ • (1 : Matrix A A ℝ) := by
    unfold posCovBlockSqrt
    rw [hXA, cfc_smul_one_real]
  have hKA : symplecticSqBlock V A = (x₀ * p₀) • (1 : Matrix A A ℝ) := by
    unfold symplecticSqBlock
    rw [hSA, hPA]
    simp only [Matrix.mul_smul, Matrix.mul_one, smul_smul]
    congr 1
    calc Real.sqrt x₀ * (p₀ * Real.sqrt x₀) = (Real.sqrt x₀ * Real.sqrt x₀) * p₀ := by ring
      _ = x₀ * p₀ := by rw [Real.mul_self_sqrt hx0]
  unfold gaussianGroundEntropy
  rw [hKA, cfc_smul_one_real, ← hsq, Real.sqrt_sq hr, Matrix.trace_smul, Matrix.trace_one,
    smul_eq_mul, Fintype.card_coe, mul_comm]

private lemma log_le_bosonicModeEntropy {ν : ℝ} (hν : (1 / 2 : ℝ) ≤ ν) :
    Real.log (ν + 1 / 2) ≤ bosonicModeEntropy ν := by
  set t : ℝ := ν - 1 / 2 with ht_def
  have ht : 0 ≤ t := by linarith
  have hplus : ν + 1 / 2 = t + 1 := by linarith
  have hminus : ν - 1 / 2 = t := rfl
  unfold bosonicModeEntropy
  rw [hplus, hminus]
  rcases eq_or_lt_of_le ht with ht0 | htp
  · rw [← ht0]; simp
  · have hmono : Real.log t ≤ Real.log (t + 1) := Real.log_le_log htp (by linarith)
    have : 0 ≤ t * (Real.log (t + 1) - Real.log t) := mul_nonneg ht (sub_nonneg.mpr hmono)
    linarith

private lemma cfc_and_eigenvalues_of_orthog_diag
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V U : Matrix ι ι ℝ} {d : ι → ℝ}
    (hV : V.IsHermitian) (hUU : U * Uᵀ = 1)
    (hdiag : V * U = U * Matrix.diagonal d) :
    (∀ f : ℝ → ℝ, cfc f V = U * Matrix.diagonal (f ∘ d) * Uᵀ) ∧
    (∀ (lo hi : ℝ), (∀ m : ι, lo ≤ d m ∧ d m ≤ hi) →
      ∀ k : ι, lo ≤ hV.eigenvalues k ∧ hV.eigenvalues k ≤ hi) := by
  have hD_herm : (Matrix.diagonal d).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply, star_trivial]
    by_cases hij : j = i
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hcfc_D : ∀ f : ℝ → ℝ, cfc f (Matrix.diagonal d) = Matrix.diagonal (f ∘ d) := by
    intro f
    ext i m
    set e : EuclideanSpace ℝ ι := EuclideanSpace.single m (1 : ℝ)
    have heig : Matrix.toEuclideanLin (Matrix.diagonal d) e = d m • e := by
      apply WithLp.ofLp_injective 2
      ext j
      change (Matrix.diagonal d *ᵥ e.ofLp) j = d m * e.ofLp j
      simp only [Matrix.mulVec_diagonal, e, EuclideanSpace.single, PiLp.single_apply]
      by_cases hjm : j = m <;> simp [hjm]
    have hact := hD_herm.toEuclideanLin_cfc_apply_of_apply_eq_smul f heig
    have hcoord := congrFun (congrArg WithLp.ofLp hact) i
    change (cfc f (Matrix.diagonal d) *ᵥ e.ofLp) i = f (d m) * e.ofLp i at hcoord
    have hlhs : (cfc f (Matrix.diagonal d) *ᵥ e.ofLp) i = cfc f (Matrix.diagonal d) i m := by
      simp only [Matrix.mulVec, dotProduct, e, EuclideanSpace.single, PiLp.single_apply]
      rw [Finset.sum_eq_single m]
      · simp
      · intro k _ hkm; simp [hkm]
      · intro hm; exact absurd (Finset.mem_univ m) hm
    rw [hlhs] at hcoord
    simp only [e, EuclideanSpace.single, PiLp.single_apply, Matrix.diagonal_apply,
      Function.comp_apply] at hcoord ⊢
    by_cases him : i = m
    · simp only [him, ite_true, mul_one] at hcoord ⊢; exact hcoord
    · simp only [him, ite_false, mul_zero] at hcoord ⊢; exact hcoord
  have hcfc : ∀ f : ℝ → ℝ, cfc f V = U * Matrix.diagonal (f ∘ d) * Uᵀ := fun f => by
    have hint := hV.cfc_mul_eq_mul_cfc hD_herm hdiag f
    rw [hcfc_D f] at hint
    calc cfc f V
        = cfc f V * 1 := (Matrix.mul_one _).symm
      _ = cfc f V * (U * Uᵀ) := by rw [hUU]
      _ = (cfc f V * U) * Uᵀ := (Matrix.mul_assoc _ _ _).symm
      _ = U * Matrix.diagonal (f ∘ d) * Uᵀ := by rw [hint]
  have hV_eq : V = U * Matrix.diagonal d * Uᵀ := by
    calc V = V * 1 := (Matrix.mul_one _).symm
      _ = V * (U * Uᵀ) := by rw [hUU]
      _ = (V * U) * Uᵀ := (Matrix.mul_assoc _ _ _).symm
      _ = U * Matrix.diagonal d * Uᵀ := by rw [hdiag]
  refine ⟨hcfc, fun lo hi hbounds k => ?_⟩
  refine eigenvalues_bounds_of_dotProduct_mulVec hV (fun v => ?_) k
  set w : ι → ℝ := Uᵀ *ᵥ v
  have hnorm : w ⬝ᵥ w = v ⬝ᵥ v := by
    have h1 : v ⬝ᵥ ((U * Uᵀ) *ᵥ v) = w ⬝ᵥ w := by
      rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_eq_transpose]
    rw [← h1, hUU, Matrix.one_mulVec]
  have hquad : v ⬝ᵥ (V *ᵥ v) = ∑ m : ι, d m * (w m) ^ 2 := by
    rw [hV_eq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      dotProduct_mulVec_eq_transpose]
    simp only [w, dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun m _ => by ring
  have hsum_w : ∑ m : ι, (w m) ^ 2 = v ⬝ᵥ v := by
    rw [← hnorm]
    exact Finset.sum_congr rfl fun m _ => sq (w m)
  rw [hquad, ← hsum_w, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (hbounds m).1 (sq_nonneg _),
    Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (hbounds m).2 (sq_nonneg _)⟩

private lemma cfc_of_roots_one_three {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Matrix ι ι ℝ} (hV : V.IsHermitian)
    (hpoly : (V - (1 : ℝ) • (1 : Matrix ι ι ℝ)) * (V - (3 : ℝ) • (1 : Matrix ι ι ℝ)) = 0)
    (f : ℝ → ℝ) :
    cfc f V = ((f 3 - f 1) / 2) • V + ((3 * f 1 - f 3) / 2) • (1 : Matrix ι ι ℝ) := by
  have hspec : ∀ t ∈ spectrum ℝ V, t = 1 ∨ t = 3 := by
    intro t ht
    obtain ⟨k, rfl⟩ := hV.spectrum_real_eq_range_eigenvalues ▸ ht
    set v : ι → ℝ := (hV.eigenvectorBasis k).ofLp
    have hv1 : v ⬝ᵥ v = 1 := by simpa using eigenvectorBasis_dotProduct_eq_ite hV k k
    have hv_eig : V *ᵥ v = hV.eigenvalues k • v := hV.mulVec_eigenvectorBasis k
    have hstep : ∀ s : ℝ, (V - s • (1 : Matrix ι ι ℝ)) *ᵥ v = (hV.eigenvalues k - s) • v :=
      fun s => by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv_eig, ← sub_smul]
    have hzero : ((V - (1 : ℝ) • 1) * (V - (3 : ℝ) • 1)) *ᵥ v = 0 := by
      rw [hpoly, Matrix.zero_mulVec]
    have hact : ((V - (1 : ℝ) • 1) * (V - (3 : ℝ) • 1)) *ᵥ v =
        ((hV.eigenvalues k - 1) * (hV.eigenvalues k - 3)) • v := by
      rw [← Matrix.mulVec_mulVec, hstep 3, Matrix.mulVec_smul, hstep 1, smul_smul, mul_comm]
    rw [hact] at hzero
    have hdot : v ⬝ᵥ (((hV.eigenvalues k - 1) * (hV.eigenvalues k - 3)) • v) = 0 := by
      rw [hzero, dotProduct_zero]
    rw [dotProduct_smul, hv1, smul_eq_mul, mul_one] at hdot
    rcases mul_eq_zero.mp hdot with h1 | h3
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (sub_eq_zero.mp h3)
  have hcongr : cfc f V =
      cfc (fun t : ℝ => ((f 3 - f 1) / 2) * t + (3 * f 1 - f 3) / 2) V := by
    refine cfc_congr fun t ht => ?_
    rcases hspec t ht with rfl | rfl <;> ring
  rw [hcongr, cfc_add V (fun t => ((f 3 - f 1) / 2) * t) (fun _ => (3 * f 1 - f 3) / 2)
    (V.finite_real_spectrum.continuousOn _) (V.finite_real_spectrum.continuousOn _),
    cfc_const_mul ((f 3 - f 1) / 2) (fun t : ℝ => t) V (V.finite_real_spectrum.continuousOn _),
    cfc_id' ℝ V hV.isSelfAdjoint,
    cfc_const ((3 * f 1 - f 3) / 2) V hV.isSelfAdjoint,
    Algebra.algebraMap_eq_smul_one]

private lemma cast_sum_natDiff_eq_boxDist {d : ℕ} (L : Fin d → ℕ) (x y : Box L) :
    ((∑ k : Fin d, natDiff (x k).val (y k).val : ℕ) : ℝ) = (boxDist L).dist x y := by
  unfold boxDist natDiff
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with h
  · rw [Nat.cast_sub h, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  · have hlt : (y k).val ≤ (x k).val := le_of_not_ge h
    rw [Nat.cast_sub hlt, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hlt))]

open Classical in
private lemma card_boxAdj_le_two_mul {d : ℕ} (L : Fin d → ℕ) (x : Box L) :
    (Finset.univ.filter fun y : Box L => boxAdj L x y).card ≤ 2 * d := by
  by_cases hd : d = 0
  · subst hd
    have hempty : (Finset.univ.filter fun y : Box L => boxAdj L x y) = ∅ := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      unfold boxAdj boxDist
      norm_num
    rw [hempty, Finset.card_empty]
  · have hstep : ∀ y : Box L, boxAdj L x y →
        ∃ k : Fin d, natDiff (x k).val (y k).val = 1 ∧ ∀ j : Fin d, j ≠ k → y j = x j := by
      intro y hadj
      have hsum1 : ∑ k : Fin d, natDiff (x k).val (y k).val = 1 := by
        have hcast : ((∑ k : Fin d, natDiff (x k).val (y k).val : ℕ) : ℝ) = (1 : ℕ) := by
          rw [cast_sum_natDiff_eq_boxDist, Nat.cast_one]
          exact hadj
        exact Nat.cast_injective hcast
      have hex : ∃ k : Fin d, natDiff (x k).val (y k).val ≠ 0 := by
        by_contra hall
        push Not at hall
        have h0 : ∑ k : Fin d, natDiff (x k).val (y k).val = 0 :=
          Finset.sum_eq_zero fun k _ => hall k
        omega
      obtain ⟨k, hk⟩ := hex
      have hsplit : natDiff (x k).val (y k).val +
          ∑ j ∈ Finset.univ.erase k, natDiff (x j).val (y j).val = 1 := by
        rw [Finset.add_sum_erase Finset.univ (fun j : Fin d => natDiff (x j).val (y j).val)
          (Finset.mem_univ k)]
        exact hsum1
      have hk1 : natDiff (x k).val (y k).val = 1 := by omega
      have hrest0 : ∑ j ∈ Finset.univ.erase k, natDiff (x j).val (y j).val = 0 := by omega
      refine ⟨k, hk1, fun j hjk => ?_⟩
      have hj0 : natDiff (x j).val (y j).val = 0 :=
        Finset.sum_eq_zero_iff.mp hrest0 j (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩)
      unfold natDiff at hj0
      exact Fin.ext (by split_ifs at hj0 <;> omega)
    let f : Box L → Fin d × Bool := fun y =>
      if h : ∃ k : Fin d, natDiff (x k).val (y k).val = 1 ∧ ∀ j : Fin d, j ≠ k → y j = x j then
        (h.choose, decide ((x h.choose).val < (y h.choose).val))
      else (⟨0, Nat.pos_of_ne_zero hd⟩, false)
    have hinj : Set.InjOn f ↑(Finset.univ.filter fun y : Box L => boxAdj L x y) := by
      intro y hy z hz hfz
      have hy_ex := hstep y (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
      have hz_ex := hstep z (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2
      simp only [f, hy_ex, hz_ex, ↓reduceDIte, Prod.mk.injEq] at hfz
      obtain ⟨hk_eq, hdir⟩ := hfz
      set ky := hy_ex.choose
      set kz := hz_ex.choose
      have hy_spec := hy_ex.choose_spec
      have hz_spec := hz_ex.choose_spec
      funext j
      by_cases hj : j = ky
      · subst hj
        have h1 : natDiff (x ky).val (y ky).val = 1 := hy_spec.1
        have h2 : natDiff (x ky).val (z ky).val = 1 := hk_eq.symm ▸ hz_spec.1
        have hd_iff : (x ky).val < (y ky).val ↔ (x ky).val < (z ky).val := by
          have hdir' : decide ((x ky).val < (y ky).val) = decide ((x ky).val < (z ky).val) := by
            change decide ((x ky).val < (y ky).val) = decide ((x kz).val < (z kz).val) at hdir
            rwa [← hk_eq] at hdir
          simpa using congrArg (· = true) hdir'
        unfold natDiff at h1 h2
        exact Fin.ext (by split_ifs at h1 h2 <;> omega)
      · have hjz : j ≠ kz := hk_eq ▸ hj
        rw [hy_spec.2 j hj, hz_spec.2 j hjz]
    calc (Finset.univ.filter fun y : Box L => boxAdj L x y).card
        ≤ (Finset.univ : Finset (Fin d × Bool)).card :=
          Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
      _ = 2 * d := by
          rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]

open Classical in
private lemma box2x2_spec_and_entropy (M : Matrix (Box ![2, 2]) (Box ![2, 2]) ℝ)
    (a s₁ s₂ s₃ r : ℝ)
    (hM_entry : ∀ x y : Box ![2, 2],
      M x y = if x = y then a else if boxAdj ![2, 2] x y then -1 else 0)
    (hs1_pos : 0 < s₁) (hs2_pos : 0 < s₂) (hs3_pos : 0 < s₃)
    (hs1 : s₁ ^ 2 = a - 2) (hs2 : s₂ ^ 2 = a) (hs3 : s₃ ^ 2 = a + 2)
    (hr : 0 ≤ r)
    (hr_sq : 64 * (s₁ * s₂ * s₃) * r ^ 2 =
      (s₂ * s₃ + 2 * s₁ * s₃ + s₁ * s₂) * (s₁ + 2 * s₂ + s₃)) :
    (∃ hM : M.IsHermitian,
      (∀ k : Box ![2, 2], a - 2 ≤ hM.eigenvalues k ∧ hM.eigenvalues k ≤ a + 2) ∧
      (∀ x y : Box ![2, 2], (1 : ℝ) < (boxDist ![2, 2]).dist x y → M x y = 0)) ∧
    (innerBoundary (boxAdj ![2, 2]) ({origin2x2} : Finset (Box ![2, 2]))).card = 1 ∧
    gaussianGroundEntropy M {origin2x2} = bosonicModeEntropy r := by
  let e2x2 : Box ![2, 2] ≃ Fin 4 :=
    { toFun := fun x => ⟨2 * (x 0).val + (x 1).val, by
        have h0 : (x 0).val < 2 := (x 0).isLt
        have h1 : (x 1).val < 2 := (x 1).isLt
        omega⟩
      invFun := fun i k =>
        Fin.cases (motive := fun k : Fin 2 => Fin (![2, 2] k))
          ⟨i.val / 2, show i.val / 2 < ![2, 2] 0 from by change i.val / 2 < 2; omega⟩
          (fun j => Fin.cases (motive := fun j : Fin 1 => Fin (![2, 2] j.succ))
            ⟨i.val % 2, show i.val % 2 < ![2, 2] 1 from by change i.val % 2 < 2; omega⟩
            (fun l => Fin.elim0 l) j) k
      left_inv := fun x => by
        funext k
        have h0 : (x 0).val < 2 := (x 0).isLt
        have h1 : (x 1).val < 2 := (x 1).isLt
        fin_cases k
        · exact Fin.ext (show (2 * (x 0).val + (x 1).val) / 2 = (x 0).val by omega)
        · exact Fin.ext (show (2 * (x 0).val + (x 1).val) % 2 = (x 1).val by omega)
      right_inv := fun i => Fin.ext (show 2 * (i.val / 2) + i.val % 2 = i.val by omega) }
  let M4 : Matrix (Fin 4) (Fin 4) ℝ :=
    !![a, -1, -1, 0;
      -1,  a,  0, -1;
      -1,  0,  a, -1;
       0, -1, -1,  a]
  have he2x2_val : ∀ i : Fin 4,
      (e2x2.symm i 0).val = i.val / 2 ∧ (e2x2.symm i 1).val = i.val % 2 := fun _ => ⟨rfl, rfl⟩
  have hM_sub : M.submatrix e2x2.symm e2x2.symm = M4 := by
    ext i j
    simp only [Matrix.submatrix_apply, hM_entry, boxAdj, boxDist,
      Fin.sum_univ_two, (he2x2_val i).1, (he2x2_val i).2, (he2x2_val j).1, (he2x2_val j).2]
    by_cases hij : i = j
    · subst hij
      fin_cases i <;> simp [M4]
    · rw [ite_eq_right_iff.mpr (fun h => absurd (e2x2.symm.injective h) hij)]
      fin_cases i <;> fin_cases j <;> simp [M4] at hij ⊢
  have hM_eq : M = M4.submatrix e2x2 e2x2 := by
    ext x y
    have h := congrFun₂ hM_sub (e2x2 x) (e2x2 y)
    simpa only [Matrix.submatrix_apply, Equiv.symm_apply_apply] using h
  have hM4_herm : M4.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M4]
  have hM_herm : M.IsHermitian := by
    rw [hM_eq]
    ext x y
    simpa only [Matrix.conjTranspose_apply, Matrix.submatrix_apply, star_trivial] using
      congrFun₂ hM4_herm (e2x2 x) (e2x2 y)
  let U : Matrix (Fin 4) (Fin 4) ℝ :=
    !![1 / 2,  1 / 2,  1 / 2,  1 / 2;
       1 / 2,  1 / 2, -1 / 2, -1 / 2;
       1 / 2, -1 / 2,  1 / 2, -1 / 2;
       1 / 2, -1 / 2, -1 / 2,  1 / 2]
  have hUU : U * Uᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hdiag : M4 * U = U * Matrix.diagonal ![a - 2, a, a, a + 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M4, U, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  obtain ⟨hcfc4, _⟩ := cfc_and_eigenvalues_of_orthog_diag hM4_herm hUU hdiag
  have heigM : ∀ k : Box ![2, 2],
      a - 2 ≤ hM_herm.eigenvalues k ∧ hM_herm.eigenvalues k ≤ a + 2 := by
    intro k
    refine eigenvalues_bounds_of_dotProduct_mulVec hM_herm (fun v => ?_) k
    let w : Fin 4 → ℝ := v ∘ e2x2.symm
    have hnorm : w ⬝ᵥ w = v ⬝ᵥ v := by
      simp only [dotProduct, w, Function.comp_apply]
      exact Equiv.sum_comp e2x2.symm (fun x => v x * v x)
    have hquad : v ⬝ᵥ (M *ᵥ v) = w ⬝ᵥ (M4 *ᵥ w) := by
      rw [hM_eq]
      simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, w, Function.comp_apply]
      rw [← Equiv.sum_comp e2x2.symm
        (fun x : Box ![2, 2] => v x * ∑ y : Box ![2, 2], M4 (e2x2 x) (e2x2 y) * v y)]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      rw [← Equiv.sum_comp e2x2.symm
        (fun y : Box ![2, 2] => M4 (e2x2 (e2x2.symm i)) (e2x2 y) * v y)]
      exact Finset.sum_congr rfl fun j _ => by simp
    have hbounds4 : ∀ u : Fin 4 → ℝ,
        (a - 2) * (u ⬝ᵥ u) ≤ u ⬝ᵥ (M4 *ᵥ u) ∧ u ⬝ᵥ (M4 *ᵥ u) ≤ (a + 2) * (u ⬝ᵥ u) := by
      intro u
      have hspec : M4 = U * Matrix.diagonal ![a - 2, a, a, a + 2] * Uᵀ := by
        calc M4 = M4 * 1 := (Matrix.mul_one _).symm
          _ = M4 * (U * Uᵀ) := by rw [hUU]
          _ = (M4 * U) * Uᵀ := (Matrix.mul_assoc _ _ _).symm
          _ = U * Matrix.diagonal ![a - 2, a, a, a + 2] * Uᵀ := by rw [hdiag]
      set z : Fin 4 → ℝ := Uᵀ *ᵥ u
      have hz_norm : ∑ m : Fin 4, z m ^ 2 = u ⬝ᵥ u := by
        have h1 : u ⬝ᵥ ((U * Uᵀ) *ᵥ u) = z ⬝ᵥ z := by
          rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_eq_transpose]
        rw [hUU, Matrix.one_mulVec] at h1
        rw [h1]
        exact Finset.sum_congr rfl fun m _ => sq (z m)
      have hz_quad : u ⬝ᵥ (M4 *ᵥ u) = ∑ m : Fin 4, (![a - 2, a, a, a + 2] m) * z m ^ 2 := by
        rw [hspec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          dotProduct_mulVec_eq_transpose]
        simp only [z, dotProduct, Matrix.mulVec_diagonal]
        exact Finset.sum_congr rfl fun m _ => by ring
      rw [hz_quad, ← hz_norm, Finset.mul_sum, Finset.mul_sum]
      constructor
      · refine Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        fin_cases m <;> (dsimp; linarith)
      · refine Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        fin_cases m <;> (dsimp; linarith)
    rw [hquad, ← hnorm]
    exact hbounds4 w
  have hrange : ∀ x y : Box ![2, 2], (1 : ℝ) < (boxDist ![2, 2]).dist x y → M x y = 0 := by
    intro x y hgt
    have hne : x ≠ y := by
      intro h; subst h; rw [(boxDist ![2, 2]).self_eq_zero] at hgt; linarith
    have hnadj : ¬ boxAdj ![2, 2] x y := fun h => by unfold boxAdj at h; linarith
    simp [hM_entry, hne, hnadj]
  have he0 : e2x2.symm 0 = origin2x2 := by
    funext k
    fin_cases k
    · exact Fin.ext (he2x2_val 0).1
    · exact Fin.ext (he2x2_val 0).2
  have hbdry :
      innerBoundary (boxAdj ![2, 2]) ({origin2x2} : Finset (Box ![2, 2])) = {origin2x2} := by
    ext u
    simp only [innerBoundary, Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun h => h.1, fun hu => ?_⟩
    subst hu
    refine ⟨rfl, e2x2.symm 1, ?_, ?_⟩
    · simp only [Finset.mem_compl, Finset.mem_singleton]
      intro h
      have h10 : (1 : Fin 4) = 0 := e2x2.symm.injective (h.trans he0.symm)
      exact absurd h10 (by decide)
    · simp only [boxAdj, boxDist, Fin.sum_univ_two, origin2x2, (he2x2_val 1).1, (he2x2_val 1).2]
      norm_num
  have hbdry_card :
      (innerBoundary (boxAdj ![2, 2]) ({origin2x2} : Finset (Box ![2, 2]))).card = 1 := by
    rw [hbdry, Finset.card_singleton]
  have hmap0 : ({0} : Finset (Fin 4)).map e2x2.symm.toEmbedding = {origin2x2} := by
    ext x
    simp [he0]
  have hent_eq : gaussianGroundEntropy M {origin2x2} = gaussianGroundEntropy M4 {0} := by
    rw [hM_eq, ← hmap0]
    exact gaussianGroundEntropy_submatrix_equiv e2x2 M4 {0}
  have hcfc00 : ∀ f : ℝ → ℝ, cfc f M4 0 0 = (f (a - 2) + 2 * f a + f (a + 2)) / 4 := fun f => by
    rw [hcfc4 f, Matrix.mul_apply, Fin.sum_univ_four]
    simp [U, Matrix.mul_diagonal, Matrix.transpose_apply, Function.comp_apply]
    ring
  have hsqrt1 : Real.sqrt (a - 2) = s₁ := by rw [← hs1, Real.sqrt_sq hs1_pos.le]
  have hsqrt2 : Real.sqrt a = s₂ := by rw [← hs2, Real.sqrt_sq hs2_pos.le]
  have hsqrt3 : Real.sqrt (a + 2) = s₃ := by rw [← hs3, Real.sqrt_sq hs3_pos.le]
  set x₀ : ℝ := (1 / 8 : ℝ) * (s₁⁻¹ + 2 * s₂⁻¹ + s₃⁻¹)
  set p₀ : ℝ := (1 / 8 : ℝ) * (s₁ + 2 * s₂ + s₃)
  have hx₀_nn : 0 ≤ x₀ := by positivity
  have hXA : blockDiag (gaussianPosCov M4) ({0} : Finset (Fin 4)) = x₀ • 1 := by
    ext i j
    have hi : i.val = 0 := Finset.mem_singleton.mp i.property
    have hj : j.val = 0 := Finset.mem_singleton.mp j.property
    have hij : i = j := Subtype.ext (hi.trans hj.symm)
    subst hij
    simp only [blockDiag, Matrix.submatrix_apply, hi, gaussianPosCov, Matrix.smul_apply,
      smul_eq_mul, hcfc00, hsqrt1, hsqrt2, hsqrt3, Matrix.one_apply_eq, mul_one, x₀]
    ring
  have hPA : blockDiag (gaussianMomCov M4) ({0} : Finset (Fin 4)) = p₀ • 1 := by
    ext i j
    have hi : i.val = 0 := Finset.mem_singleton.mp i.property
    have hj : j.val = 0 := Finset.mem_singleton.mp j.property
    have hij : i = j := Subtype.ext (hi.trans hj.symm)
    subst hij
    simp only [blockDiag, Matrix.submatrix_apply, hi, gaussianMomCov, Matrix.smul_apply,
      smul_eq_mul, hcfc00, hsqrt1, hsqrt2, hsqrt3, Matrix.one_apply_eq, mul_one, p₀]
    ring
  have hr_sq' : r ^ 2 = x₀ * p₀ := by
    have hprod_pos : 0 < 64 * (s₁ * s₂ * s₃) := by positivity
    have hxp : 64 * (s₁ * s₂ * s₃) * (x₀ * p₀) =
        (s₂ * s₃ + 2 * s₁ * s₃ + s₁ * s₂) * (s₁ + 2 * s₂ + s₃) := by
      simp only [x₀, p₀]
      field_simp [hs1_pos.ne', hs2_pos.ne', hs3_pos.ne']
      ring
    exact mul_left_cancel₀ hprod_pos.ne' (hr_sq.trans hxp.symm)
  have hent4 : gaussianGroundEntropy M4 {0} = bosonicModeEntropy r := by
    rw [gaussianGroundEntropy_of_blocks_smul_one M4 ({0} : Finset (Fin 4)) hx₀_nn hr hr_sq' hXA hPA,
      Finset.card_singleton, Nat.cast_one, one_mul]
  exact ⟨⟨hM_herm, heigM, hrange⟩, hbdry_card, hent_eq.trans hent4⟩

theorem harmonic_lattice_nd_area_law_witnesses_and_controls :
    (∀ d : ℕ, 1 ≤ d →
      (∀ L : Fin d → ℕ,
        (∃ hV : (gappedBoxCoupling L).IsHermitian,
          (∀ k : Box L, (1 : ℝ) ≤ hV.eigenvalues k ∧ hV.eigenvalues k ≤ 4 * (d : ℝ) + 1) ∧
          (∀ x y : Box L, (1 : ℝ) < (boxDist L).dist x y → gappedBoxCoupling L x y = 0)) ∧
        (∀ A : Finset (Box L),
          (innerBoundary (boxAdj L) A).Nonempty →
          0 < gaussianGroundEntropy (gappedBoxCoupling L) A ∧
          gaussianGroundEntropy (gappedBoxCoupling L) A ≤
            harmonicAreaLawConstND d 1 (4 * (d : ℝ) + 1) 1 *
              ((innerBoundary (boxAdj L) A).card : ℝ))) ∧
      (innerBoundary (boxAdj (fun _ : Fin d => 2))
        ({unitCubeOrigin d} : Finset (Box (fun _ : Fin d => 2)))).card = 1 ∧
      0 < gaussianGroundEntropy (gappedBoxCoupling (fun _ : Fin d => 2)) {unitCubeOrigin d} ∧
      gaussianGroundEntropy (gappedBoxCoupling (fun _ : Fin d => 2)) {unitCubeOrigin d} ≤
        harmonicAreaLawConstND d 1 (4 * (d : ℝ) + 1) 1) ∧
    ((∃ hV : (gappedBoxCoupling ![2, 2]).IsHermitian,
        (∀ k : Box ![2, 2], (1 : ℝ) ≤ hV.eigenvalues k ∧ hV.eigenvalues k ≤ 9) ∧
        (∀ x y : Box ![2, 2], (1 : ℝ) < (boxDist ![2, 2]).dist x y →
          gappedBoxCoupling ![2, 2] x y = 0)) ∧
      (innerBoundary (boxAdj ![2, 2]) ({origin2x2} : Finset (Box ![2, 2]))).card = 1 ∧
      (1 / 200 : ℝ) < gaussianGroundEntropy (gappedBoxCoupling ![2, 2]) {origin2x2} ∧
      gaussianGroundEntropy (gappedBoxCoupling ![2, 2]) {origin2x2} ≤
        harmonicAreaLawConstND 2 1 9 1) ∧
    (∀ (d : ℕ) (L : Fin d → ℕ) (ω : ℝ), 0 < ω →
      (∃ hV : ((ω ^ 2 : ℝ) • (1 : Matrix (Box L) (Box L) ℝ)).IsHermitian,
        (∀ k : Box L, ω ^ 2 ≤ hV.eigenvalues k ∧ hV.eigenvalues k ≤ ω ^ 2) ∧
        (∀ x y : Box L, (1 : ℝ) < (boxDist L).dist x y →
          ((ω ^ 2 : ℝ) • (1 : Matrix (Box L) (Box L) ℝ)) x y = 0)) ∧
      (∀ A : Finset (Box L),
        gaussianGroundEntropy ((ω ^ 2 : ℝ) • (1 : Matrix (Box L) (Box L) ℝ)) A = 0) ∧
      harmonicAreaLawConstND d (ω ^ 2) (ω ^ 2) 1 = 0) ∧
    (∀ L : ℕ,
      (∃ hV : (nonlocalBoxPairCoupling2D L).IsHermitian,
        ∀ k : Box ![2 * L, L], (1 : ℝ) ≤ hV.eigenvalues k ∧ hV.eigenvalues k ≤ 3) ∧
      (innerBoundary (boxAdj ![2 * L, L]) (halfBox2D L)).card = L ∧
      (L : ℝ) ^ 2 / 100 ≤
        gaussianGroundEntropy (nonlocalBoxPairCoupling2D L) (halfBox2D L)) ∧
    (¬ ∃ C : ℝ, ∀ (L : Fin 2 → ℕ) (V : Matrix (Box L) (Box L) ℝ) (hV : V.IsHermitian),
      (∀ k : Box L, (1 : ℝ) ≤ hV.eigenvalues k) →
      (∀ k : Box L, hV.eigenvalues k ≤ 3) →
      ∀ A : Finset (Box L),
        gaussianGroundEntropy V A ≤ C * ((innerBoundary (boxAdj L) A).card : ℝ)) ∧
    (∀ B : ℝ, ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      (∃ hV : (box2x2Laplacian ε).IsHermitian,
        (∀ k : Box ![2, 2], ε ≤ hV.eigenvalues k ∧ hV.eigenvalues k ≤ 5) ∧
        (∀ x y : Box ![2, 2], (1 : ℝ) < (boxDist ![2, 2]).dist x y →
          box2x2Laplacian ε x y = 0)) ∧
      (innerBoundary (boxAdj ![2, 2]) ({origin2x2} : Finset (Box ![2, 2]))).card = 1 ∧
      B < gaussianGroundEntropy (box2x2Laplacian ε) {origin2x2}) ∧
    (¬ ∃ C : ℝ, ∀ (V : Matrix (Box ![2, 2]) (Box ![2, 2]) ℝ) (hV : V.IsHermitian),
      (∀ k : Box ![2, 2], (0 : ℝ) < hV.eigenvalues k) →
      (∀ k : Box ![2, 2], hV.eigenvalues k ≤ 5) →
      (∀ x y : Box ![2, 2], (1 : ℝ) < (boxDist ![2, 2]).dist x y → V x y = 0) →
      ∀ A : Finset (Box ![2, 2]),
        gaussianGroundEntropy V A ≤ C * ((innerBoundary (boxAdj ![2, 2]) A).card : ℝ)) := by
  have h1 : ∀ d : ℕ, 1 ≤ d →
      (∀ L : Fin d → ℕ,
        (∃ hV : (gappedBoxCoupling L).IsHermitian,
          (∀ k : Box L, (1 : ℝ) ≤ hV.eigenvalues k ∧ hV.eigenvalues k ≤ 4 * (d : ℝ) + 1) ∧
          (∀ x y : Box L, (1 : ℝ) < (boxDist L).dist x y → gappedBoxCoupling L x y = 0)) ∧
        (∀ A : Finset (Box L),
          (innerBoundary (boxAdj L) A).Nonempty →
          0 < gaussianGroundEntropy (gappedBoxCoupling L) A ∧
          gaussianGroundEntropy (gappedBoxCoupling L) A ≤
            harmonicAreaLawConstND d 1 (4 * (d : ℝ) + 1) 1 *
              ((innerBoundary (boxAdj L) A).card : ℝ))) ∧
      (innerBoundary (boxAdj (fun _ : Fin d => 2))
        ({unitCubeOrigin d} : Finset (Box (fun _ : Fin d => 2)))).card = 1 ∧
      0 < gaussianGroundEntropy (gappedBoxCoupling (fun _ : Fin d => 2)) {unitCubeOrigin d} ∧
      gaussianGroundEntropy (gappedBoxCoupling (fun _ : Fin d => 2)) {unitCubeOrigin d} ≤
        harmonicAreaLawConstND d 1 (4 * (d : ℝ) + 1) 1 := by
    intro d hd
    have hL_all : ∀ L : Fin d → ℕ,
        (∃ hV : (gappedBoxCoupling L).IsHermitian,
          (∀ k : Box L, (1 : ℝ) ≤ hV.eigenvalues k ∧ hV.eigenvalues k ≤ 4 * (d : ℝ) + 1) ∧
          (∀ x y : Box L, (1 : ℝ) < (boxDist L).dist x y → gappedBoxCoupling L x y = 0)) ∧
        (∀ A : Finset (Box L),
          (innerBoundary (boxAdj L) A).Nonempty →
          0 < gaussianGroundEntropy (gappedBoxCoupling L) A ∧
          gaussianGroundEntropy (gappedBoxCoupling L) A ≤
            harmonicAreaLawConstND d 1 (4 * (d : ℝ) + 1) 1 *
              ((innerBoundary (boxAdj L) A).card : ℝ)) := by
      classical
      intro L
      have hV : (gappedBoxCoupling L).IsHermitian := by
        ext x y
        simp only [Matrix.conjTranspose_apply, gappedBoxCoupling, Matrix.of_apply, star_trivial]
        have hsymm : boxAdj L y x ↔ boxAdj L x y := by
          unfold boxAdj; rw [(boxDist L).symm]
        by_cases hxy : y = x
        · subst hxy; simp
        · simp [hxy, Ne.symm hxy, hsymm]
      have hrow : ∀ x : Box L,
          ∑ y : Box L, |(gappedBoxCoupling L - (2 * (d : ℝ) + 1) •
            (1 : Matrix (Box L) (Box L) ℝ)) x y| ≤ 2 * (d : ℝ) := by
        intro x
        let S : Finset (Box L) := Finset.univ.filter fun y : Box L => boxAdj L x y
        have hterm : ∀ y : Box L,
            |(gappedBoxCoupling L - (2 * (d : ℝ) + 1) •
              (1 : Matrix (Box L) (Box L) ℝ)) x y| = if y ∈ S then 1 else 0 := fun y => by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Matrix.sub_apply,
            Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, gappedBoxCoupling, Matrix.of_apply]
          by_cases hxy : x = y
          · subst hxy
            have hnadj : ¬ boxAdj L x x := by
              unfold boxAdj; rw [(boxDist L).self_eq_zero]; norm_num
            simp [hnadj]
          · simp only [hxy, ↓reduceIte, mul_zero, sub_zero]
            by_cases hadj : boxAdj L x y <;> simp [hadj]
        simp_rw [hterm]
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast card_boxAdj_le_two_mul L x
      have heig : ∀ k : Box L, (1 : ℝ) ≤ hV.eigenvalues k ∧ hV.eigenvalues k ≤ 4 * (d : ℝ) + 1 := by
        intro k
        have hb := eigenvalues_bounds_of_row_sum hV hrow k
        constructor <;> linarith
      have hrange : ∀ x y : Box L, (1 : ℝ) < (boxDist L).dist x y →
          gappedBoxCoupling L x y = 0 := by
        intro x y hgt
        have hne : x ≠ y := by
          intro h; subst h; rw [(boxDist L).self_eq_zero] at hgt; linarith
        have hnadj : ¬ boxAdj L x y := fun h => by unfold boxAdj at h; linarith
        simp [gappedBoxCoupling, hne, hnadj]
      have hM_ge : (1 : ℝ) ≤ 4 * (d : ℝ) + 1 := by
        have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
        linarith
      refine ⟨⟨hV, heig, hrange⟩, fun A hneA => ?_⟩
      have hub := (harmonic_lattice_nd_area_law d 1 (4 * (d : ℝ) + 1) 1
        zero_lt_one hM_ge zero_lt_one).2.2.2 L (gappedBoxCoupling L) hV
        (fun k => (heig k).1) (fun k => (heig k).2) hrange A
      obtain ⟨_, _, _, _, _, _, _, hent_nn, hzero_iff, _⟩ :=
        gaussianGroundEntropy_symplectic_and_cut_bound (gappedBoxCoupling L) hV 1
          (4 * (d : ℝ) + 1) zero_lt_one hM_ge (fun k => (heig k).1) (fun k => (heig k).2) A
      have hoff_ne : blockOffDiag (gappedBoxCoupling L) A ≠ 0 := by
        intro h0
        obtain ⟨u, hu⟩ := hneA
        simp only [innerBoundary, Finset.mem_filter] at hu
        obtain ⟨huA, v, hvC, hadj⟩ := hu
        have hne : u ≠ v := fun h => Finset.mem_compl.mp hvC (h ▸ huA)
        have huv : gappedBoxCoupling L u v = 0 := by
          simpa [blockOffDiag] using congrFun₂ h0 ⟨u, huA⟩ ⟨v, hvC⟩
        simp [gappedBoxCoupling, hne, hadj] at huv
      exact ⟨lt_of_le_of_ne hent_nn (fun h => hoff_ne (hzero_iff.mp h.symm)), hub⟩
    have hcube_bdry : innerBoundary (boxAdj (fun _ : Fin d => 2))
        ({unitCubeOrigin d} : Finset (Box (fun _ : Fin d => 2))) = {unitCubeOrigin d} := by
      classical
      ext u
      simp only [innerBoundary, Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun h => h.1, fun hu => ?_⟩
      subst hu
      let k₀ : Fin d := ⟨0, by omega⟩
      let v : Box (fun _ : Fin d => 2) := Function.update (unitCubeOrigin d) k₀ ⟨1, Nat.one_lt_two⟩
      have hv_ne : v ≠ unitCubeOrigin d := by
        intro h
        have hk := congrArg (fun f : Box (fun _ : Fin d => 2) => (f k₀).val) h
        simp [v, unitCubeOrigin] at hk
      have hadj : boxAdj (fun _ : Fin d => 2) (unitCubeOrigin d) v := by
        unfold boxAdj boxDist
        have hterm : ∀ k : Fin d,
            |((unitCubeOrigin d k).val : ℝ) - ((v k).val : ℝ)| = if k = k₀ then 1 else 0 :=
          fun k => by
            by_cases hk : k = k₀
            · subst hk; simp [v, unitCubeOrigin]
            · simp [v, hk]
        simp_rw [hterm]
        simp
      exact ⟨rfl, v, Finset.mem_compl.mpr (by simpa using hv_ne), hadj⟩
    have hcube_card : (innerBoundary (boxAdj (fun _ : Fin d => 2))
        ({unitCubeOrigin d} : Finset (Box (fun _ : Fin d => 2)))).card = 1 := by
      rw [hcube_bdry, Finset.card_singleton]
    have hcube_ne : (innerBoundary (boxAdj (fun _ : Fin d => 2))
        ({unitCubeOrigin d} : Finset (Box (fun _ : Fin d => 2)))).Nonempty := by
      rw [hcube_bdry]
      exact Finset.singleton_nonempty _
    obtain ⟨hcube_pos, hcube_ub⟩ := (hL_all (fun _ : Fin d => 2)).2 {unitCubeOrigin d} hcube_ne
    rw [hcube_card, Nat.cast_one, mul_one] at hcube_ub
    exact ⟨hL_all, hcube_card, hcube_pos, hcube_ub⟩
  have h2 : (∃ hV : (gappedBoxCoupling ![2, 2]).IsHermitian,
        (∀ k : Box ![2, 2], (1 : ℝ) ≤ hV.eigenvalues k ∧ hV.eigenvalues k ≤ 9) ∧
        (∀ x y : Box ![2, 2], (1 : ℝ) < (boxDist ![2, 2]).dist x y →
          gappedBoxCoupling ![2, 2] x y = 0)) ∧
      (innerBoundary (boxAdj ![2, 2]) ({origin2x2} : Finset (Box ![2, 2]))).card = 1 ∧
      (1 / 200 : ℝ) < gaussianGroundEntropy (gappedBoxCoupling ![2, 2]) {origin2x2} ∧
      gaussianGroundEntropy (gappedBoxCoupling ![2, 2]) {origin2x2} ≤
        harmonicAreaLawConstND 2 1 9 1 := by
    classical
    have hM_entry : ∀ x y : Box ![2, 2],
        gappedBoxCoupling ![2, 2] x y =
          if x = y then (5 : ℝ) else if boxAdj ![2, 2] x y then -1 else 0 := by
      intro x y
      by_cases hxy : x = y <;> by_cases hadj : boxAdj ![2, 2] x y <;>
        simp [gappedBoxCoupling, hxy, hadj] <;> norm_num
    set s₁ : ℝ := Real.sqrt 3
    set s₂ : ℝ := Real.sqrt 5
    set s₃ : ℝ := Real.sqrt 7
    have hs1_pos : 0 < s₁ := Real.sqrt_pos.mpr (by norm_num)
    have hs2_pos : 0 < s₂ := Real.sqrt_pos.mpr (by norm_num)
    have hs3_pos : 0 < s₃ := Real.sqrt_pos.mpr (by norm_num)
    have hs1_sq : s₁ ^ 2 = (5 : ℝ) - 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    have hs2_sq : s₂ ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hs3_sq : s₃ ^ 2 = (5 : ℝ) + 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    set μ : ℝ := ((s₂ * s₃ + 2 * s₁ * s₃ + s₁ * s₂) * (s₁ + 2 * s₂ + s₃)) / (64 * (s₁ * s₂ * s₃))
    have hμ_nn : 0 ≤ μ := by positivity
    set r : ℝ := Real.sqrt μ
    have hr_sq : 64 * (s₁ * s₂ * s₃) * r ^ 2 =
        (s₂ * s₃ + 2 * s₁ * s₃ + s₁ * s₂) * (s₁ + 2 * s₂ + s₃) := by
      rw [Real.sq_sqrt hμ_nn]
      have hden : 64 * (s₁ * s₂ * s₃) ≠ 0 := by positivity
      simp only [μ]
      field_simp [hden]
    obtain ⟨⟨hV, heig, hrange⟩, hbdry_card, hent_eq⟩ :=
      box2x2_spec_and_entropy (gappedBoxCoupling ![2, 2]) 5 s₁ s₂ s₃ r hM_entry
        hs1_pos hs2_pos hs3_pos hs1_sq hs2_sq hs3_sq (Real.sqrt_nonneg μ) hr_sq
    have heig9 : ∀ k : Box ![2, 2], (1 : ℝ) ≤ hV.eigenvalues k ∧ hV.eigenvalues k ≤ 9 := fun k => by
      have hk := heig k
      constructor <;> linarith
    have hub : gaussianGroundEntropy (gappedBoxCoupling ![2, 2]) {origin2x2} ≤
        harmonicAreaLawConstND 2 1 9 1 := by
      have hlaw := (harmonic_lattice_nd_area_law 2 1 9 1 (by norm_num) (by norm_num)
        (by norm_num)).2.2.2 ![2, 2] (gappedBoxCoupling ![2, 2]) hV
        (fun k => (heig9 k).1) (fun k => (heig9 k).2) hrange {origin2x2}
      rwa [hbdry_card, Nat.cast_one, mul_one] at hlaw
    have hμ_id : 64 * μ = 6 + 16 / (s₁ * s₂) + 10 / (s₁ * s₃) + 24 / (s₂ * s₃) := by
      have hden : s₁ * s₂ * s₃ ≠ 0 := by positivity
      have h1 : s₁ ^ 2 = 3 := by linarith
      have h3 : s₃ ^ 2 = 7 := by linarith
      simp only [μ]
      field_simp [hs1_pos.ne', hs2_pos.ne', hs3_pos.ne', hden]
      linear_combination (2 * s₃ + s₂) * h1 + (2 * s₃ + 2 * s₁) * hs2_sq + (s₂ + 2 * s₁) * h3
    have hs12 : s₁ * s₂ < 31 / 8 := by
      have h1 : s₁ ^ 2 = 3 := by linarith
      have hsq : (s₁ * s₂) ^ 2 = 15 := by rw [mul_pow, h1, hs2_sq]; norm_num
      nlinarith [mul_pos hs1_pos hs2_pos]
    have hs13 : s₁ * s₃ < 23 / 5 := by
      have h1 : s₁ ^ 2 = 3 := by linarith
      have h3 : s₃ ^ 2 = 7 := by linarith
      have hsq : (s₁ * s₃) ^ 2 = 21 := by rw [mul_pow, h1, h3]; norm_num
      nlinarith [mul_pos hs1_pos hs3_pos]
    have hs23 : s₂ * s₃ < 592 / 100 := by
      have h3 : s₃ ^ 2 = 7 := by linarith
      have hsq : (s₂ * s₃) ^ 2 = 35 := by rw [mul_pow, hs2_sq, h3]; norm_num
      nlinarith [mul_pos hs2_pos hs3_pos]
    have hinv12 : 16 / (31 / 8 : ℝ) < 16 / (s₁ * s₂) :=
      div_lt_div_of_pos_left (by norm_num) (mul_pos hs1_pos hs2_pos) hs12
    have hinv13 : 10 / (23 / 5 : ℝ) < 10 / (s₁ * s₃) :=
      div_lt_div_of_pos_left (by norm_num) (mul_pos hs1_pos hs3_pos) hs13
    have hinv23 : 24 / (592 / 100 : ℝ) < 24 / (s₂ * s₃) :=
      div_lt_div_of_pos_left (by norm_num) (mul_pos hs2_pos hs3_pos) hs23
    have hμ_gt : (5055 / 10000 : ℝ) ^ 2 < μ := by
      have hnum : 64 * (5055 / 10000 : ℝ) ^ 2 <
          6 + 16 / (31 / 8 : ℝ) + 10 / (23 / 5 : ℝ) + 24 / (592 / 100 : ℝ) := by norm_num
      linarith
    have hr_gt : (5055 / 10000 : ℝ) < r := by
      rw [Real.lt_sqrt (by norm_num)]
      exact hμ_gt
    have hr_ge : (1 / 2 : ℝ) ≤ r := by linarith
    have hlog_le := log_le_bosonicModeEntropy hr_ge
    have h1' : (10055 / 10000 : ℝ) < r + 1 / 2 := by linarith
    have hinv_lt : (r + 1 / 2)⁻¹ < (10055 / 10000 : ℝ)⁻¹ :=
      inv_strictAnti₀ (by norm_num) h1'
    have hlog_lb := Real.one_sub_inv_le_log_of_pos (by linarith : (0 : ℝ) < r + 1 / 2)
    have hnum_lb : (1 / 200 : ℝ) < 1 - (10055 / 10000 : ℝ)⁻¹ := by norm_num
    have hlb : (1 / 200 : ℝ) < gaussianGroundEntropy (gappedBoxCoupling ![2, 2]) {origin2x2} := by
      rw [hent_eq]
      linarith
    exact ⟨⟨hV, heig9, hrange⟩, hbdry_card, hlb, hub⟩
  have h3 : ∀ (d : ℕ) (L : Fin d → ℕ) (ω : ℝ), 0 < ω →
      (∃ hV : ((ω ^ 2 : ℝ) • (1 : Matrix (Box L) (Box L) ℝ)).IsHermitian,
        (∀ k : Box L, ω ^ 2 ≤ hV.eigenvalues k ∧ hV.eigenvalues k ≤ ω ^ 2) ∧
        (∀ x y : Box L, (1 : ℝ) < (boxDist L).dist x y →
          ((ω ^ 2 : ℝ) • (1 : Matrix (Box L) (Box L) ℝ)) x y = 0)) ∧
      (∀ A : Finset (Box L),
        gaussianGroundEntropy ((ω ^ 2 : ℝ) • (1 : Matrix (Box L) (Box L) ℝ)) A = 0) ∧
      harmonicAreaLawConstND d (ω ^ 2) (ω ^ 2) 1 = 0 := by
    intro d L ω hω
    set V : Matrix (Box L) (Box L) ℝ := (ω ^ 2 : ℝ) • (1 : Matrix (Box L) (Box L) ℝ)
    have hV : V.IsHermitian := by
      ext x y
      simp [V, Matrix.one_apply]
    have heig : ∀ k : Box L, ω ^ 2 ≤ hV.eigenvalues k ∧ hV.eigenvalues k ≤ ω ^ 2 := fun k =>
      eigenvalues_bounds_of_dotProduct_mulVec hV (fun v => by
        rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
        exact ⟨le_rfl, le_rfl⟩) k
    have hrange : ∀ x y : Box L, (1 : ℝ) < (boxDist L).dist x y → V x y = 0 := by
      intro x y hgt
      have hne : x ≠ y := by
        intro h; subst h; rw [(boxDist L).self_eq_zero] at hgt; linarith
      simp [V, hne]
    refine ⟨⟨hV, heig, hrange⟩, fun A => ?_, ?_⟩
    · obtain ⟨_, _, _, _, _, _, _, _, hzero_iff, _⟩ :=
        gaussianGroundEntropy_symplectic_and_cut_bound V hV (ω ^ 2) (ω ^ 2)
          (sq_pos_of_pos hω) le_rfl (fun k => (heig k).1) (fun k => (heig k).2) A
      refine hzero_iff.mpr ?_
      ext x y
      have hne : x.val ≠ y.val := fun h => Finset.mem_compl.mp y.property (h ▸ x.property)
      simp [V, blockOffDiag, hne]
    · exact (harmonic_lattice_nd_area_law d (ω ^ 2) (ω ^ 2) 1 (sq_pos_of_pos hω) le_rfl
        zero_lt_one).2.2.1 (Or.inr rfl)
  have h4 : ∀ L : ℕ,
      (∃ hV : (nonlocalBoxPairCoupling2D L).IsHermitian,
        ∀ k : Box ![2 * L, L], (1 : ℝ) ≤ hV.eigenvalues k ∧ hV.eigenvalues k ≤ 3) ∧
      (innerBoundary (boxAdj ![2 * L, L]) (halfBox2D L)).card = L ∧
      (L : ℝ) ^ 2 / 100 ≤
        gaussianGroundEntropy (nonlocalBoxPairCoupling2D L) (halfBox2D L) := by
    intro L
    set V := nonlocalBoxPairCoupling2D L
    have hV : V.IsHermitian := by
      ext x y
      simp only [V, Matrix.conjTranspose_apply, nonlocalBoxPairCoupling2D, Matrix.of_apply,
        star_trivial]
      by_cases hxy : y = x
      · subst hxy; simp
      · simp only [hxy, Ne.symm hxy, ↓reduceIte, eq_comm (a := y 1), or_comm]
    let partner : Box ![2 * L, L] → Box ![2 * L, L] := fun x =>
      Function.update x 0 (if h : (x 0).val < L then
        ⟨(x 0).val + L, show (x 0).val + L < ![2 * L, L] 0 from by
          have hx : (x 0).val < 2 * L := (x 0).isLt; change (x 0).val + L < 2 * L; omega⟩
      else
        ⟨(x 0).val - L, show (x 0).val - L < ![2 * L, L] 0 from by
          have hx : (x 0).val < 2 * L := (x 0).isLt; change (x 0).val - L < 2 * L; omega⟩)
    have hpartner_0 : ∀ x : Box ![2 * L, L],
        (partner x 0).val = if (x 0).val < L then (x 0).val + L else (x 0).val - L := fun x => by
      simp only [partner, Function.update_self]
      split_ifs <;> rfl
    have hpartner_1 : ∀ x : Box ![2 * L, L], partner x 1 = x 1 := fun x => by
      simp only [partner, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    have hpartner_ne : ∀ x : Box ![2 * L, L], partner x ≠ x := fun x h => by
      have hx : (x 0).val < 2 * L := (x 0).isLt
      have hv := congrArg (fun f : Box ![2 * L, L] => (f 0).val) h
      rw [hpartner_0] at hv
      split_ifs at hv <;> omega
    have hpartner_inv : ∀ x : Box ![2 * L, L], partner (partner x) = x := fun x => by
      have hx : (x 0).val < 2 * L := (x 0).isLt
      funext k
      fin_cases k
      · apply Fin.ext
        change (partner (partner x) 0).val = (x 0).val
        rw [hpartner_0, hpartner_0]
        split_ifs <;> omega
      · exact (hpartner_1 (partner x)).trans (hpartner_1 x)
    have hpartner_iff : ∀ x y : Box ![2 * L, L],
        (x 1 = y 1 ∧ ((x 0).val + L = (y 0).val ∨ (y 0).val + L = (x 0).val)) ↔
          y = partner x := fun x y => by
      have hx : (x 0).val < 2 * L := (x 0).isLt
      have hy : (y 0).val < 2 * L := (y 0).isLt
      constructor
      · rintro ⟨h1, h0⟩
        funext k
        fin_cases k
        · apply Fin.ext
          change (y 0).val = (partner x 0).val
          rw [hpartner_0]
          split_ifs <;> omega
        · change y 1 = partner x 1
          rw [hpartner_1, h1]
      · intro heq
        subst heq
        refine ⟨(hpartner_1 x).symm, ?_⟩
        rw [hpartner_0]
        split_ifs <;> omega
    have hH_entry : ∀ x y : Box ![2 * L, L],
        (V - (2 : ℝ) • (1 : Matrix (Box ![2 * L, L]) (Box ![2 * L, L]) ℝ)) x y =
          if y = partner x then -1 else 0 := fun x y => by
      simp only [V, nonlocalBoxPairCoupling2D, Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, hpartner_iff]
      by_cases hxy : x = y
      · subst hxy
        have hne : x ≠ partner x := (hpartner_ne x).symm
        simp [hne]
      · simp only [hxy, ↓reduceIte, mul_zero, sub_zero]
    have hrow : ∀ x : Box ![2 * L, L],
        ∑ y : Box ![2 * L, L],
          |(V - (2 : ℝ) • (1 : Matrix (Box ![2 * L, L]) (Box ![2 * L, L]) ℝ)) x y| ≤ 1 := fun x => by
      simp_rw [hH_entry x]
      have hterm : ∀ y : Box ![2 * L, L], |(if y = partner x then (-1 : ℝ) else 0)| =
          if y = partner x then 1 else 0 := fun y => by split_ifs <;> norm_num
      simp_rw [hterm]
      simp
    have heig : ∀ k : Box ![2 * L, L], (1 : ℝ) ≤ hV.eigenvalues k ∧ hV.eigenvalues k ≤ 3 := fun k => by
      have hb := eigenvalues_bounds_of_row_sum hV hrow k
      constructor <;> linarith
    have hbdry_card : (innerBoundary (boxAdj ![2 * L, L]) (halfBox2D L)).card = L := by
      classical
      by_cases hL0 : L = 0
      · subst hL0
        have hempty : innerBoundary (boxAdj ![2 * 0, 0]) (halfBox2D 0) = ∅ := by
          ext u
          have hu := (u 0).isLt
          simp at hu
        rw [hempty, Finset.card_empty]
      · have hmem : ∀ u : Box ![2 * L, L],
            u ∈ innerBoundary (boxAdj ![2 * L, L]) (halfBox2D L) ↔ (u 0).val = L - 1 := by
          intro u
          simp only [innerBoundary, Finset.mem_filter, halfBox2D, Finset.mem_univ, true_and,
            Finset.mem_compl]
          constructor
          · rintro ⟨hu_lt, v, hv_ge, hadj⟩
            have hsum1 : ∑ k : Fin 2, natDiff (u k).val (v k).val = 1 := by
              have hcast : ((∑ k : Fin 2, natDiff (u k).val (v k).val : ℕ) : ℝ) = (1 : ℕ) := by
                rw [cast_sum_natDiff_eq_boxDist, Nat.cast_one]
                exact hadj
              exact Nat.cast_injective hcast
            rw [Fin.sum_univ_two] at hsum1
            unfold natDiff at hsum1
            split_ifs at hsum1 <;> omega
          · intro hu_eq
            let v : Box ![2 * L, L] := Function.update u 0
              ⟨L, show L < ![2 * L, L] 0 from by change L < 2 * L; omega⟩
            have hv0 : (v 0).val = L := by simp only [v, Function.update_self]
            have hv1 : (v 1).val = (u 1).val := by
              simp only [v, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
            refine ⟨by omega, v, by rw [hv0]; omega, ?_⟩
            unfold boxAdj boxDist
            dsimp only
            rw [Fin.sum_univ_two, hv0, hv1, hu_eq]
            have hcast : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega), Nat.cast_one]
            have hdiff : ((L : ℝ) - 1) - (L : ℝ) = -1 := by ring
            rw [sub_self, abs_zero, add_zero, hcast, hdiff]
            norm_num
        have hbij : (innerBoundary (boxAdj ![2 * L, L]) (halfBox2D L)).card =
            (Finset.univ : Finset (Fin L)).card := by
          refine Finset.card_bij
            (fun (u : Box ![2 * L, L]) (_ : u ∈ innerBoundary (boxAdj ![2 * L, L]) (halfBox2D L)) =>
              (⟨(u 1).val, (u 1).isLt⟩ : Fin L))
            (fun _ _ => Finset.mem_univ _)
            (fun a ha b hb hab => ?_)
            (fun j _ => ?_)
          · have ha0 : (a 0).val = L - 1 := (hmem a).mp ha
            have hb0 : (b 0).val = L - 1 := (hmem b).mp hb
            have h1 : (a 1).val = (b 1).val := congrArg Fin.val hab
            funext k
            fin_cases k
            · exact Fin.ext (ha0.trans hb0.symm)
            · exact Fin.ext h1
          · let u : Box ![2 * L, L] := fun k =>
              Fin.cases (motive := fun k : Fin 2 => Fin (![2 * L, L] k))
                ⟨L - 1, show L - 1 < ![2 * L, L] 0 from by change L - 1 < 2 * L; omega⟩
                (fun i => Fin.cases (motive := fun i : Fin 1 => Fin (![2 * L, L] i.succ))
                  ⟨j.val, j.isLt⟩ (fun l => Fin.elim0 l) i) k
            refine ⟨u, (hmem u).mpr rfl, Fin.ext rfl⟩
        rw [hbij, Finset.card_univ, Fintype.card_fin]
    have hpoly : (V - (1 : ℝ) • (1 : Matrix (Box ![2 * L, L]) (Box ![2 * L, L]) ℝ)) *
        (V - (3 : ℝ) • (1 : Matrix (Box ![2 * L, L]) (Box ![2 * L, L]) ℝ)) = 0 := by
      set H : Matrix (Box ![2 * L, L]) (Box ![2 * L, L]) ℝ := V - (2 : ℝ) • 1
      have hH_entry' : ∀ x y : Box ![2 * L, L], H x y = if y = partner x then -1 else 0 := hH_entry
      have hHsq : H * H = 1 := by
        ext x y
        rw [Matrix.mul_apply]
        simp_rw [hH_entry']
        rw [Finset.sum_eq_single (partner x)]
        · simp only [↓reduceIte, Matrix.one_apply]
          by_cases hxy : x = y
          · subst hxy; simp [hpartner_inv x]
          · have hne : y ≠ partner (partner x) := by rw [hpartner_inv]; exact Ne.symm hxy
            simp [hxy, hne]
        · intro z _ hz; simp [hz]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h1' : V - (1 : ℝ) • (1 : Matrix (Box ![2 * L, L]) (Box ![2 * L, L]) ℝ) = H + 1 := by
        ext x y
        simp only [H, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul]
        split_ifs <;> ring
      have h3' : V - (3 : ℝ) • (1 : Matrix (Box ![2 * L, L]) (Box ![2 * L, L]) ℝ) = H - 1 := by
        ext x y
        simp only [H, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        split_ifs <;> ring
      rw [h1', h3', Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, hHsq, Matrix.mul_one]
      abel
    have hblockV : blockDiag V (halfBox2D L) = (2 : ℝ) • 1 := by
      ext x y
      have hx : (x.val 0).val < L := (Finset.mem_filter.mp x.property).2
      have hy : (y.val 0).val < L := (Finset.mem_filter.mp y.property).2
      simp only [blockDiag, Matrix.submatrix_apply, V, nonlocalBoxPairCoupling2D, Matrix.of_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hxy : x = y
      · subst hxy; simp
      · have hne : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
        have hnv : ¬ (x.val 1 = y.val 1 ∧
            ((x.val 0).val + L = (y.val 0).val ∨ (y.val 0).val + L = (x.val 0).val)) := by omega
        rw [ite_eq_right_iff.mpr (fun h => absurd h hne),
          ite_eq_right_iff.mpr (fun h => absurd h hnv),
          ite_eq_right_iff.mpr (fun h => absurd h hxy), mul_zero]
    have hblock_cfc : ∀ f : ℝ → ℝ,
        blockDiag (cfc f V) (halfBox2D L) = ((f 1 + f 3) / 2) • 1 := fun f => by
      rw [cfc_of_roots_one_three hV hpoly f]
      ext x y
      have hVxy := congrFun₂ hblockV x y
      simp only [blockDiag, Matrix.submatrix_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.one_apply] at hVxy ⊢
      by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte, mul_one] at hVxy ⊢
        rw [hVxy]; ring
      · have hne : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
        simp only [hxy, hne, ↓reduceIte, mul_zero] at hVxy ⊢
        rw [hVxy]; ring
    set x₀ : ℝ := (1 + (Real.sqrt 3)⁻¹) / 4
    set p₀ : ℝ := (1 + Real.sqrt 3) / 4
    have hx₀_nn : 0 ≤ x₀ := by positivity
    have hXA : blockDiag (gaussianPosCov V) (halfBox2D L) = x₀ • 1 := by
      have hbc := hblock_cfc (fun t => (Real.sqrt t)⁻¹)
      ext x y
      have hxy := congrFun₂ hbc x y
      simp only [gaussianPosCov, blockDiag, Matrix.submatrix_apply, Matrix.smul_apply,
        smul_eq_mul, x₀] at hxy ⊢
      rw [hxy]; norm_num; ring
    have hPA : blockDiag (gaussianMomCov V) (halfBox2D L) = p₀ • 1 := by
      have hbc := hblock_cfc Real.sqrt
      ext x y
      have hxy := congrFun₂ hbc x y
      simp only [gaussianMomCov, blockDiag, Matrix.submatrix_apply, Matrix.smul_apply,
        smul_eq_mul, p₀] at hxy ⊢
      rw [hxy]; norm_num; ring
    have hcard : (halfBox2D L).card = L * L := by
      have hbij : (halfBox2D L).card = (Finset.univ : Finset (Fin L × Fin L)).card := by
        refine Finset.card_bij
          (fun (x : Box ![2 * L, L]) (hx : x ∈ halfBox2D L) =>
            ((⟨(x 0).val, (Finset.mem_filter.mp hx).2⟩ : Fin L),
              (⟨(x 1).val, by have := (x 1).isLt; simpa using this⟩ : Fin L)))
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ hab => ?_)
          (fun p _ => ?_)
        · simp only [Prod.mk.injEq, Fin.ext_iff] at hab
          funext k
          fin_cases k
          · exact Fin.ext hab.1
          · exact Fin.ext hab.2
        · let x : Box ![2 * L, L] := fun k =>
            Fin.cases (motive := fun k : Fin 2 => Fin (![2 * L, L] k))
              ⟨p.1.val, show p.1.val < ![2 * L, L] 0 from by
                have := p.1.isLt; change p.1.val < 2 * L; omega⟩
              (fun i => Fin.cases (motive := fun i : Fin 1 => Fin (![2 * L, L] i.succ))
                ⟨p.2.val, p.2.isLt⟩ (fun l => Fin.elim0 l) i) k
          refine ⟨x, ?_, Prod.ext (Fin.ext rfl) (Fin.ext rfl)⟩
          simp only [halfBox2D, Finset.mem_filter, Finset.mem_univ, true_and, x]
          exact p.1.isLt
      rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    have hent : gaussianGroundEntropy V (halfBox2D L) =
        (L : ℝ) ^ 2 * bosonicModeEntropy (Real.sqrt (x₀ * p₀)) := by
      have hxp_nn : 0 ≤ x₀ * p₀ := by positivity
      rw [gaussianGroundEntropy_of_blocks_smul_one V (halfBox2D L) hx₀_nn
        (Real.sqrt_nonneg _) (Real.sq_sqrt hxp_nn) hXA hPA, hcard]
      push_cast
      ring
    have hμ : x₀ * p₀ = 1 / 8 + Real.sqrt 3 / 12 := by
      simp only [x₀, p₀]
      have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hs3_sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      field_simp [hs3]
      nlinarith [hs3_sq]
    have hsqrt3 : (173 / 100 : ℝ) < Real.sqrt 3 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hμ_gt : (518 / 1000 : ℝ) ^ 2 < x₀ * p₀ := by rw [hμ]; linarith
    have hν_gt : (518 / 1000 : ℝ) < Real.sqrt (x₀ * p₀) := by
      rw [Real.lt_sqrt (by norm_num)]; exact hμ_gt
    have hν_ge : (1 / 2 : ℝ) ≤ Real.sqrt (x₀ * p₀) := by linarith
    have hlog_le := log_le_bosonicModeEntropy hν_ge
    have h1' : (1018 / 1000 : ℝ) < Real.sqrt (x₀ * p₀) + 1 / 2 := by linarith
    have hinv_lt : (Real.sqrt (x₀ * p₀) + 1 / 2)⁻¹ < (1018 / 1000 : ℝ)⁻¹ :=
      inv_strictAnti₀ (by norm_num) h1'
    have hlog_lb := Real.one_sub_inv_le_log_of_pos
      (by linarith : (0 : ℝ) < Real.sqrt (x₀ * p₀) + 1 / 2)
    have hbm_ge : (1 / 100 : ℝ) ≤ bosonicModeEntropy (Real.sqrt (x₀ * p₀)) := by
      have hnum : (1 / 100 : ℝ) < 1 - (1018 / 1000 : ℝ)⁻¹ := by norm_num
      linarith
    have hlb : (L : ℝ) ^ 2 / 100 ≤ gaussianGroundEntropy V (halfBox2D L) := by
      rw [hent]
      have hLsq : (0 : ℝ) ≤ (L : ℝ) ^ 2 := sq_nonneg (L : ℝ)
      calc (L : ℝ) ^ 2 / 100 = (L : ℝ) ^ 2 * (1 / 100) := by ring
        _ ≤ (L : ℝ) ^ 2 * bosonicModeEntropy (Real.sqrt (x₀ * p₀)) :=
            mul_le_mul_of_nonneg_left hbm_ge hLsq
    exact ⟨⟨hV, heig⟩, hbdry_card, hlb⟩
  have h5 : ¬ ∃ C : ℝ, ∀ (L : Fin 2 → ℕ) (V : Matrix (Box L) (Box L) ℝ) (hV : V.IsHermitian),
      (∀ k : Box L, (1 : ℝ) ≤ hV.eigenvalues k) →
      (∀ k : Box L, hV.eigenvalues k ≤ 3) →
      ∀ A : Finset (Box L),
        gaussianGroundEntropy V A ≤ C * ((innerBoundary (boxAdj L) A).card : ℝ) := by
    rintro ⟨C, hC⟩
    let L : ℕ := max 1 (Nat.ceil (100 * max C 0) + 1)
    have hL1 : 1 ≤ L := le_max_left _ _
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
    obtain ⟨⟨hV, heig⟩, hbdry, hlb⟩ := h4 L
    have hub := hC ![2 * L, L] (nonlocalBoxPairCoupling2D L) hV
      (fun k => (heig k).1) (fun k => (heig k).2) (halfBox2D L)
    rw [hbdry] at hub
    have hLgt : 100 * max C 0 < (L : ℝ) := by
      have h1' : (Nat.ceil (100 * max C 0) + 1 : ℕ) ≤ L := le_max_right _ _
      have h2' : 100 * max C 0 ≤ (Nat.ceil (100 * max C 0) : ℝ) := Nat.le_ceil _
      have h3' : ((Nat.ceil (100 * max C 0) + 1 : ℕ) : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr h1'
      push_cast at h3'
      linarith
    have hC_le : C ≤ max C 0 := le_max_left C 0
    nlinarith
  have h6 : ∀ B : ℝ, ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      (∃ hV : (box2x2Laplacian ε).IsHermitian,
        (∀ k : Box ![2, 2], ε ≤ hV.eigenvalues k ∧ hV.eigenvalues k ≤ 5) ∧
        (∀ x y : Box ![2, 2], (1 : ℝ) < (boxDist ![2, 2]).dist x y →
          box2x2Laplacian ε x y = 0)) ∧
      (innerBoundary (boxAdj ![2, 2]) ({origin2x2} : Finset (Box ![2, 2]))).card = 1 ∧
      B < gaussianGroundEntropy (box2x2Laplacian ε) {origin2x2} := by
    classical
    intro B
    set T : ℝ := Real.exp (max B 0)
    have hT_ge1 : (1 : ℝ) ≤ T := Real.one_le_exp (le_max_right B 0)
    have hT_pos : 0 < T := by linarith
    set ε : ℝ := (1 / (20 * T ^ 2)) ^ 2
    have hε_pos : 0 < ε := by positivity
    have hε_le1 : ε ≤ 1 := by
      have hden : (1 : ℝ) ≤ 20 * T ^ 2 := by nlinarith
      have hinv : 1 / (20 * T ^ 2) ≤ 1 := (div_le_one (by positivity)).mpr hden
      have hinv_nn : 0 ≤ 1 / (20 * T ^ 2) := by positivity
      nlinarith
    set s₁ : ℝ := Real.sqrt ε
    set s₂ : ℝ := Real.sqrt (2 + ε)
    set s₃ : ℝ := Real.sqrt (4 + ε)
    have hs1_pos : 0 < s₁ := Real.sqrt_pos.mpr hε_pos
    have hs2_pos : 0 < s₂ := Real.sqrt_pos.mpr (by linarith)
    have hs3_pos : 0 < s₃ := Real.sqrt_pos.mpr (by linarith)
    have hs1_sq : s₁ ^ 2 = (2 + ε) - 2 := by rw [Real.sq_sqrt hε_pos.le]; ring
    have hs2_sq : s₂ ^ 2 = 2 + ε := Real.sq_sqrt (by linarith)
    have hs3_sq : s₃ ^ 2 = (2 + ε) + 2 := by rw [Real.sq_sqrt (by linarith)]; ring
    set μ : ℝ := ((s₂ * s₃ + 2 * s₁ * s₃ + s₁ * s₂) * (s₁ + 2 * s₂ + s₃)) / (64 * (s₁ * s₂ * s₃))
    have hμ_nn : 0 ≤ μ := by positivity
    set r : ℝ := Real.sqrt μ
    have hr_sq : 64 * (s₁ * s₂ * s₃) * r ^ 2 =
        (s₂ * s₃ + 2 * s₁ * s₃ + s₁ * s₂) * (s₁ + 2 * s₂ + s₃) := by
      rw [Real.sq_sqrt hμ_nn]
      have hden : 64 * (s₁ * s₂ * s₃) ≠ 0 := by positivity
      simp only [μ]
      field_simp [hden]
    have hM_entry : ∀ x y : Box ![2, 2],
        box2x2Laplacian ε x y =
          if x = y then 2 + ε else if boxAdj ![2, 2] x y then -1 else 0 := by
      intro x y
      by_cases hxy : x = y <;> by_cases hadj : boxAdj ![2, 2] x y <;>
        simp [box2x2Laplacian, hxy, hadj]
    obtain ⟨⟨hV, heig, hrange⟩, hbdry_card, hent_eq⟩ :=
      box2x2_spec_and_entropy (box2x2Laplacian ε) (2 + ε) s₁ s₂ s₃ r hM_entry
        hs1_pos hs2_pos hs3_pos hs1_sq hs2_sq hs3_sq (Real.sqrt_nonneg μ) hr_sq
    have heig5 : ∀ k : Box ![2, 2], ε ≤ hV.eigenvalues k ∧ hV.eigenvalues k ≤ 5 := fun k => by
      have hk := heig k
      constructor <;> linarith
    have hs1_val : s₁ = 1 / (20 * T ^ 2) :=
      Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / (20 * T ^ 2))
    have hs2_ge1 : (1 : ℝ) ≤ s₂ := by
      calc (1 : ℝ) = Real.sqrt 1 := by norm_num
        _ ≤ Real.sqrt (2 + ε) := Real.sqrt_le_sqrt (by linarith)
    have hs3_ge2 : (2 : ℝ) ≤ s₃ := by
      calc (2 : ℝ) = Real.sqrt 4 := by norm_num
        _ ≤ Real.sqrt (4 + ε) := Real.sqrt_le_sqrt (by linarith)
    have hnum_ge : 4 * (s₂ * s₃) ≤ (s₂ * s₃ + 2 * s₁ * s₃ + s₁ * s₂) * (s₁ + 2 * s₂ + s₃) := by
      have hfac1 : s₂ * s₃ ≤ s₂ * s₃ + 2 * s₁ * s₃ + s₁ * s₂ := by nlinarith [hs1_pos, hs2_pos, hs3_pos]
      have hfac2 : (4 : ℝ) ≤ s₁ + 2 * s₂ + s₃ := by linarith
      nlinarith [mul_pos hs2_pos hs3_pos]
    have hμ_gt : T ^ 2 < μ := by
      have hden_pos : 0 < 64 * (s₁ * s₂ * s₃) := by positivity
      have hle : (4 * (s₂ * s₃)) / (64 * (s₁ * s₂ * s₃)) ≤ μ :=
        div_le_div_of_nonneg_right hnum_ge hden_pos.le
      have hval : (4 * (s₂ * s₃)) / (64 * (s₁ * s₂ * s₃)) = (5 / 4 : ℝ) * T ^ 2 := by
        rw [hs1_val]
        have hT2 : 20 * T ^ 2 ≠ 0 := by positivity
        field_simp [hs2_pos.ne', hs3_pos.ne', hT2]
        ring
      nlinarith [sq_pos_of_pos hT_pos]
    have hr_gt : T < r := by
      rw [Real.lt_sqrt hT_pos.le]
      exact hμ_gt
    have hr_ge : (1 / 2 : ℝ) ≤ r := by linarith
    have hlog_le := log_le_bosonicModeEntropy hr_ge
    have hB_lt : B < gaussianGroundEntropy (box2x2Laplacian ε) {origin2x2} := by
      rw [hent_eq]
      have hexp_lt : Real.exp B < r + 1 / 2 := by
        have h1' : Real.exp B ≤ T := Real.exp_le_exp.mpr (le_max_left B 0)
        linarith
      have hlog_lt : B < Real.log (r + 1 / 2) := by
        rw [← Real.log_exp B]
        exact Real.log_lt_log (Real.exp_pos B) hexp_lt
      linarith
    exact ⟨ε, hε_pos, hε_le1, ⟨hV, heig5, hrange⟩, hbdry_card, hB_lt⟩
  have h7 : ¬ ∃ C : ℝ, ∀ (V : Matrix (Box ![2, 2]) (Box ![2, 2]) ℝ) (hV : V.IsHermitian),
      (∀ k : Box ![2, 2], (0 : ℝ) < hV.eigenvalues k) →
      (∀ k : Box ![2, 2], hV.eigenvalues k ≤ 5) →
      (∀ x y : Box ![2, 2], (1 : ℝ) < (boxDist ![2, 2]).dist x y → V x y = 0) →
      ∀ A : Finset (Box ![2, 2]),
        gaussianGroundEntropy V A ≤ C * ((innerBoundary (boxAdj ![2, 2]) A).card : ℝ) := by
    rintro ⟨C, hC⟩
    obtain ⟨ε, hε_pos, _, ⟨hV, heig, hrange⟩, hbdry_card, hgt⟩ := h6 C
    have hub := hC (box2x2Laplacian ε) hV
      (fun k => lt_of_lt_of_le hε_pos (heig k).1) (fun k => (heig k).2) hrange {origin2x2}
    rw [hbdry_card, Nat.cast_one, mul_one] at hub
    linarith
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

assert_pure_kernel harmonicAreaLawConstND
assert_pure_kernel boxOneEquiv
assert_pure_kernel gappedBoxCoupling
assert_pure_kernel unitCubeOrigin
assert_pure_kernel halfBox2D
assert_pure_kernel nonlocalBoxPairCoupling2D
assert_pure_kernel box2x2Laplacian
assert_no_sorry harmonicAreaLawConstND_one_eq_1D
assert_pure_kernel harmonicAreaLawConstND_one_eq_1D
assert_statement_coupled harmonicAreaLawConstND_one_eq_1D
  [harmonicAreaLawConstND, harmonicAreaLawConst1D]
assert_no_sorry harmonic_lattice_nd_area_law
assert_pure_kernel harmonic_lattice_nd_area_law
assert_statement_coupled harmonic_lattice_nd_area_law
  [harmonicAreaLawConstND, Box, boxDist, gaussianGroundEntropy, innerBoundary, boxAdj]
assert_no_sorry harmonic_lattice_nd_recovers_1d
assert_pure_kernel harmonic_lattice_nd_recovers_1d
assert_statement_coupled harmonic_lattice_nd_recovers_1d
  [harmonicAreaLawConstND, harmonicAreaLawConst1D, Box, boxDist, chainDist, boxOneEquiv,
    boxAdj, chainAdj, innerBoundary, gaussianGroundEntropy, gappedChainCoupling, gappedBoxCoupling]
assert_no_sorry harmonic_lattice_nd_area_law_witnesses_and_controls
assert_pure_kernel harmonic_lattice_nd_area_law_witnesses_and_controls
assert_statement_coupled harmonic_lattice_nd_area_law_witnesses_and_controls
  [gappedBoxCoupling, Box, boxDist, innerBoundary, boxAdj, gaussianGroundEntropy,
    harmonicAreaLawConstND, unitCubeOrigin, origin2x2, nonlocalBoxPairCoupling2D,
    halfBox2D, box2x2Laplacian]

end PhysProof.Physics.Quantum.HarmonicLatticeAreaLawND
