import PhysProof.Foundations.QuantumDarwinism.DensityOperator
import PhysProof.Foundations.QuantumDarwinism.ClassicalBroadcast
import PhysProof.Foundations.InformationTheory.ShannonEntropy
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Diagonal Entropy (Shannon Bridge) — The Shannon–von Neumann bridge — the diagonal density operator diag(p₁,…,pₙ) built from a finite probability distribution. -/

namespace PhysProof

namespace QuantumDarwinism

open InformationTheory
open scoped BigOperators

variable {n : ℕ}

noncomputable def diagonalOp (p : FinDist (Fin n)) :
    EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) where
  toFun x := WithLp.toLp 2 fun i => (p.prob i : ℂ) * x i
  map_add' x y := by
    ext i
    simp [mul_add]
  map_smul' c x := by
    ext i
    simp
    ring

@[simp] lemma diagonalOp_apply (p : FinDist (Fin n))
    (x : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    diagonalOp p x i = (p.prob i : ℂ) * x i := rfl

lemma toMatrix_diagonalOp (p : FinDist (Fin n)) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℂ).toBasis (diagonalOp p)
      = Matrix.diagonal fun i => ((p.prob i : ℝ) : ℂ) := by
  ext i j
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    diagonalOp_apply, EuclideanSpace.basisFun_apply,
    PiLp.single_apply, Matrix.diagonal_apply]
  split <;> simp

lemma charpoly_diagonalOp (p : FinDist (Fin n)) :
    (diagonalOp p).charpoly
      = ∏ i, (Polynomial.X - Polynomial.C ((p.prob i : ℝ) : ℂ)) := by
  rw [← LinearMap.charpoly_toMatrix (diagonalOp p)
      (EuclideanSpace.basisFun (Fin n) ℂ).toBasis,
    toMatrix_diagonalOp, Matrix.charpoly_diagonal]

noncomputable def diagonalDensityOperator (p : FinDist (Fin n)) :
    DensityOperator (EuclideanSpace ℂ (Fin n)) where
  op := diagonalOp p
  hermitian := fun φ ψ => by
    simp only [PiLp.inner_apply, RCLike.inner_apply, diagonalOp_apply,
      map_mul, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  pos := fun ψ => by
    simp only [PiLp.inner_apply, RCLike.inner_apply, diagonalOp_apply]
    rw [Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    have h : (p.prob i : ℂ) * ψ i * (starRingEnd ℂ) (ψ i)
        = ((p.prob i * Complex.normSq (ψ i) : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self]
      ring
    rw [h, Complex.ofReal_re]
    exact mul_nonneg (p.nonneg i) (Complex.normSq_nonneg _)
  trace_one := by
    rw [LinearMap.trace_eq_matrix_trace ℂ
        (EuclideanSpace.basisFun (Fin n) ℂ).toBasis (diagonalOp p),
      toMatrix_diagonalOp, Matrix.trace_diagonal, ← Complex.ofReal_sum,
      p.sum_one, Complex.ofReal_one]

@[simp] lemma diagonalDensityOperator_op (p : FinDist (Fin n)) :
    (diagonalDensityOperator p).op = diagonalOp p := rfl

private lemma sum_negMulLog_congr {m k : ℕ} (f : Fin m → ℝ) (g : Fin k → ℝ)
    (h : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val) :
    ∑ i, Real.negMulLog (f i) = ∑ i, Real.negMulLog (g i) := by
  rw [Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum,
    show (fun i => Real.negMulLog (f i)) = Real.negMulLog ∘ f from rfl,
    show (fun i => Real.negMulLog (g i)) = Real.negMulLog ∘ g from rfl,
    ← Multiset.map_map, ← Multiset.map_map, h]

theorem vonNeumannEntropy_diagonal (p : FinDist (Fin n)) :
    vonNeumannEntropy (diagonalDensityOperator p) = H p := by
  have hrootsD : (diagonalDensityOperator p).op.charpoly.roots
      = Multiset.map (fun i => ((p.prob i : ℝ) : ℂ)) Finset.univ.val := by
    rw [diagonalDensityOperator_op, charpoly_diagonalOp,
      Polynomial.roots_prod _ _ (by
        simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero])]
    simp
  have hrootsE := (diagonalDensityOperator p).isSymmetric
    |>.roots_charpoly_eq_eigenvalues rfl
  have hC : Multiset.map
        (RCLike.ofReal ∘ (diagonalDensityOperator p).isSymmetric.eigenvalues rfl)
        Finset.univ.val
      = Multiset.map (fun i => ((p.prob i : ℝ) : ℂ)) Finset.univ.val := by
    rw [← hrootsE, hrootsD]
  have hR : Multiset.map ((diagonalDensityOperator p).isSymmetric.eigenvalues rfl)
        Finset.univ.val
      = Multiset.map p.prob Finset.univ.val := by
    have h2 := congrArg (Multiset.map (RCLike.re (K := ℂ))) hC
    simpa [Multiset.map_map, Function.comp_def] using h2
  unfold vonNeumannEntropy H
  exact sum_negMulLog_congr _ _ hR

noncomputable def casBroadcastSetupH (N : ℕ) (p : FinDist (Fin 2)) :
    QDarwinismSetup N where
  H_S := EuclideanSpace ℂ (Fin 2)
  H_E := fun _ => EuclideanSpace ℂ (Fin 2)
  ρ_S := diagonalDensityOperator p
  system_entropy := H p
  hsystem_entropy := (vonNeumannEntropy_diagonal p).symm
  S_fragment := fun F => if F = ∅ then 0 else H p
  S_system_fragment := fun _ => H p
  S_fragment_nonneg := fun F => by
    split
    · exact le_rfl
    · exact H_nonneg p
  S_system_fragment_nonneg := fun _ => H_nonneg p
  subadditivity := fun F => by
    have h0 := H_nonneg p
    split <;> linarith

theorem casBroadcastH_plateau (N : ℕ) (p : FinDist (Fin 2))
    (F : Finset (Fin N)) (hFe : F ≠ ∅) :
    fragmentMutualInfo (casBroadcastSetupH N p) F =
      (casBroadcastSetupH N p).system_entropy := by
  change H p + (if F = ∅ then (0 : ℝ) else H p) - H p = H p
  rw [if_neg hFe]
  ring

theorem casBroadcastH_arakiLieb (N : ℕ) (p : FinDist (Fin 2)) (F : Finset (Fin N)) :
    (casBroadcastSetupH N p).system_entropy - (casBroadcastSetupH N p).S_fragment F ≤
      (casBroadcastSetupH N p).S_system_fragment F := by
  change H p - (if F = ∅ then (0 : ℝ) else H p) ≤ H p
  have := H_nonneg p
  split <;> linarith

theorem casBroadcastH_cap (N : ℕ) (p : FinDist (Fin 2)) (F : Finset (Fin N)) :
    (casBroadcastSetupH N p).S_fragment F ≤ (F.card : ℝ) * H p := by
  change (if F = ∅ then (0 : ℝ) else H p) ≤ (F.card : ℝ) * H p
  have hH := H_nonneg p
  by_cases hFe : F = ∅
  · subst hFe; rw [if_pos rfl]; simp
  · have hcard : (1 : ℝ) ≤ (F.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hFe)
    rw [if_neg hFe]; nlinarith

theorem casBroadcastH_ne (N : ℕ) (hN : 1 ≤ N) (p : FinDist (Fin 2)) (δ : ℝ) (hδ0 : 0 ≤ δ) :
    ∃ F : Finset (Fin N),
      fragmentMutualInfo (casBroadcastSetupH N p) F ≥
        (1 - δ) * (casBroadcastSetupH N p).system_entropy := by
  refine ⟨{(⟨0, hN⟩ : Fin N)}, ?_⟩
  rw [casBroadcastH_plateau N p _ (Finset.singleton_ne_empty _)]
  have := H_nonneg p
  change H p ≥ (1 - δ) * H p
  nlinarith

theorem casBroadcastH_minSufficientFraction (N : ℕ) (hN : 1 ≤ N) (p : FinDist (Fin 2))
    (hH : 0 < H p) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    minSufficientFraction (casBroadcastSetupH N p) δ = 1 / N := by
  have hN0 : 0 < N := hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
  have hI_empty : fragmentMutualInfo (casBroadcastSetupH N p) ∅ = 0 := by
    change H p + (if (∅ : Finset (Fin N)) = ∅ then (0 : ℝ) else H p) - H p = 0
    rw [if_pos rfl]; ring
  have hmem : fragmentMutualInfo (casBroadcastSetupH N p) {(⟨0, hN0⟩ : Fin N)} ≥
      (1 - δ) * (casBroadcastSetupH N p).system_entropy := by
    rw [casBroadcastH_plateau N p _ (Finset.singleton_ne_empty _)]
    change H p ≥ (1 - δ) * H p
    nlinarith
  unfold minSufficientFraction
  apply le_antisymm
  · apply csInf_le
    · refine ⟨0, ?_⟩
      rintro y ⟨F, hF, rfl⟩
      positivity
    · refine ⟨{(⟨0, hN0⟩ : Fin N)}, hmem, ?_⟩
      rw [Finset.card_singleton]
      norm_num
  · apply le_csInf
    · exact ⟨_, {(⟨0, hN0⟩ : Fin N)}, hmem, rfl⟩
    · rintro y ⟨F, hF, rfl⟩
      have hFe : F ≠ ∅ := by
        intro hFempty
        subst hFempty
        rw [hI_empty] at hF
        have hF' : (0 : ℝ) ≥ (1 - δ) * H p := hF
        have hpos := mul_pos (by linarith : (0:ℝ) < 1 - δ) hH
        linarith
      have hcard : (1 : ℝ) ≤ (F.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hFe)
      rw [div_le_div_iff₀ hN_pos hN_pos]
      exact mul_le_mul_of_nonneg_right hcard hN_pos.le

theorem casBroadcastH_redundancy (N : ℕ) (hN : 1 ≤ N) (p : FinDist (Fin 2))
    (hH : 0 < H p) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    redundancy (casBroadcastSetupH N p) δ = N := by
  unfold redundancy
  rw [casBroadcastH_minSufficientFraction N hN p hH δ hδ0 hδ1, one_div_one_div]

noncomputable def uniformTwo : FinDist (Fin 2) where
  prob := fun _ => 1 / 2
  nonneg := fun _ => by norm_num
  sum_one := by rw [Fin.sum_univ_two]; norm_num

@[simp] lemma uniformTwo_prob (i : Fin 2) : uniformTwo.prob i = 1 / 2 := rfl

theorem H_uniformTwo : H uniformTwo = Real.log 2 := by
  unfold H
  rw [Fin.sum_univ_two]
  simp only [uniformTwo_prob, Real.negMulLog, one_div, Real.log_inv]
  ring

theorem mixedQubit_eq_diagonal :
    mixedQubit = diagonalDensityOperator uniformTwo := by
  apply DensityOperator.op_injective
  refine LinearMap.ext fun x => ?_
  ext i
  change ((2⁻¹ : ℝ) : ℂ) * x i = ((1 / 2 : ℝ) : ℂ) * x i
  norm_num

theorem vonNeumannEntropy_mixedQubit :
    vonNeumannEntropy mixedQubit = Real.log 2 := by
  rw [mixedQubit_eq_diagonal, vonNeumannEntropy_diagonal, H_uniformTwo]

theorem broadcastQubitSetup_system_entropy :
    broadcastQubitSetup.system_entropy = Real.log 2 := by
  change vonNeumannEntropy mixedQubit = Real.log 2
  exact vonNeumannEntropy_mixedQubit

example : 0 < vonNeumannEntropy mixedQubit := by
  rw [vonNeumannEntropy_mixedQubit]; exact Real.log_pos (by norm_num)

example : uniformTwo = uniformDist (Fin 2) := by
  ext i; simp [uniformDist]

example : H uniformTwo = Real.log (Fintype.card (Fin 2)) := by
  rw [H_uniformTwo]; norm_num

example :
    vonNeumannEntropy (diagonalDensityOperator (uniformDist (Fin 2)))
      = Real.log 2 := by
  rw [vonNeumannEntropy_diagonal, H_uniform_eq_log_card]
  norm_num

example :
    vonNeumannEntropy (diagonalDensityOperator (dirac (0 : Fin 3))) = 0 := by
  rw [vonNeumannEntropy_diagonal, H_dirac]

example :
    (casBroadcastSetupH 3 (uniformDist (Fin 2))).system_entropy
      = Real.log 2 := by
  change H (uniformDist (Fin 2)) = Real.log 2
  rw [H_uniform_eq_log_card]
  norm_num

example (p : FinDist (Fin 2)) :
    diagonalOp p (EuclideanSpace.basisFun (Fin 2) ℂ 0) 0
      = (p.prob 0 : ℂ) := by
  simp

end QuantumDarwinism

end PhysProof

namespace PhysProof
assert_no_sorry QuantumDarwinism.toMatrix_diagonalOp
assert_no_sorry QuantumDarwinism.charpoly_diagonalOp
assert_no_sorry QuantumDarwinism.vonNeumannEntropy_diagonal
assert_no_sorry QuantumDarwinism.casBroadcastH_plateau
assert_no_sorry QuantumDarwinism.casBroadcastH_arakiLieb
assert_no_sorry QuantumDarwinism.casBroadcastH_cap
assert_no_sorry QuantumDarwinism.casBroadcastH_ne
assert_no_sorry QuantumDarwinism.casBroadcastH_minSufficientFraction
assert_no_sorry QuantumDarwinism.casBroadcastH_redundancy
assert_no_sorry QuantumDarwinism.H_uniformTwo
assert_no_sorry QuantumDarwinism.mixedQubit_eq_diagonal
assert_no_sorry QuantumDarwinism.vonNeumannEntropy_mixedQubit
assert_no_sorry QuantumDarwinism.broadcastQubitSetup_system_entropy
end PhysProof

namespace PhysProof.QuantumDarwinism
assert_pure_kernel vonNeumannEntropy_diagonal
assert_pure_kernel casBroadcastH_plateau
assert_pure_kernel casBroadcastH_arakiLieb
assert_pure_kernel casBroadcastH_cap
assert_pure_kernel casBroadcastH_ne
assert_pure_kernel casBroadcastH_minSufficientFraction
assert_pure_kernel casBroadcastH_redundancy
assert_pure_kernel H_uniformTwo
assert_pure_kernel mixedQubit_eq_diagonal
assert_pure_kernel vonNeumannEntropy_mixedQubit
assert_pure_kernel broadcastQubitSetup_system_entropy
end PhysProof.QuantumDarwinism
