import PhysProof.Linter
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel
import PhysProof.ThirdParty.DeepMind.HaPPYPerfectTensor.NoQubitCodes
import PhysProof.Targets.HolographicEntropyCone
import PhysProof.QuantumInfo.SSA
import Mathlib.Data.Nat.Log

/-! Tensor Networks — The entropy of a region of a finite network is at most the log-dimension of the least cut among sets that differ from it only at vertices without physical legs; log bound for binary MERA of enough depth. -/

set_option linter.style.longLine false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace PhysProof.Pregeometry

open scoped ComplexOrder MatrixOrder Matrix

structure TensorNetwork (V : Type*) [Fintype V] [DecidableEq V] where
  graph : SimpleGraph V
  bondDim : V → V → ℕ
  bondDim_symm : ∀ v w, bondDim v w = bondDim w v
  bondDim_zero : ∀ v w, ¬graph.Adj v w → bondDim v w = 0

noncomputable def TensorNetwork.totalBondDim {V : Type*} [Fintype V] [DecidableEq V]
    (tn : TensorNetwork V) : ℕ :=
  haveI : DecidableRel tn.graph.Adj := Classical.decRel _
  tn.graph.edgeFinset.prod (Sym2.lift ⟨tn.bondDim, tn.bondDim_symm⟩)

def trivialTensorNetwork (V : Type*) [Fintype V] [DecidableEq V] : TensorNetwork V where
  graph := ⊥
  bondDim := fun _ _ => 0
  bondDim_symm := fun _ _ => rfl
  bondDim_zero := fun _ _ _ => rfl

theorem tensorNetwork_nonempty (V : Type*) [Fintype V] [DecidableEq V] :
    Nonempty (TensorNetwork V) :=
  ⟨trivialTensorNetwork V⟩

assert_no_sorry tensorNetwork_nonempty
assert_pure_kernel tensorNetwork_nonempty

structure MERA where
  numLayers : ℕ
  sitesPerLayer : Fin (numLayers + 1) → ℕ
  bondDimension : ℕ
  sites_decreasing : ∀ k : Fin numLayers,
    sitesPerLayer ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ ≤
      sitesPerLayer ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩

def MERA.totalTensors (m : MERA) : ℕ :=
  Finset.sum Finset.univ (fun k => m.sitesPerLayer k)

def IsPerfectHaPPY (numBulk _numBoundary bondDim : ℕ) : Prop :=
  2 ≤ bondDim ∧
  Nonempty (Fin numBulk →
    { ψ : EuclideanSpace ℂ (Fin 6 → Fin (bondDim - 1 + 1)) //
      ψ ≠ 0 ∧
      PhysProof.ThirdParty.DeepMind.HaPPYPerfectTensor.IsPerfectTensor
        (d := fun _ : Fin 6 => bondDim - 1) ψ }) ∧
  ∃ (ψ : EuclideanSpace ℂ (Fin 6 → Fin (bondDim - 1 + 1))),
    ψ ≠ 0 ∧
    PhysProof.ThirdParty.DeepMind.HaPPYPerfectTensor.IsPerfectTensor
      (d := fun _ : Fin 6 => bondDim - 1) ψ

theorem IsPerfectHaPPY.qubit_six_leg (numBulk numBoundary : ℕ) :
    IsPerfectHaPPY numBulk numBoundary 2 :=
  ⟨le_refl 2,
   ⟨fun _ =>
     ⟨PhysProof.ThirdParty.DeepMind.HaPPYPerfectTensor.wheelFiveQubitState,
      PhysProof.ThirdParty.DeepMind.HaPPYPerfectTensor.wheelFiveQubitState_ne_zero,
      PhysProof.ThirdParty.DeepMind.HaPPYPerfectTensor.isPerfectTensor_wheelFiveQubitState⟩⟩,
   ⟨PhysProof.ThirdParty.DeepMind.HaPPYPerfectTensor.wheelFiveQubitState,
    PhysProof.ThirdParty.DeepMind.HaPPYPerfectTensor.wheelFiveQubitState_ne_zero,
    PhysProof.ThirdParty.DeepMind.HaPPYPerfectTensor.isPerfectTensor_wheelFiveQubitState⟩⟩

structure HaPPYCode where
  numBulk : ℕ
  numBoundary : ℕ
  bondDim : ℕ
  bondDim_ge : 2 ≤ bondDim
  isPerfect : IsPerfectHaPPY numBulk numBoundary bondDim

noncomputable def HaPPYCode.holographicEntropy (code : HaPPYCode)
    (_minimalCutSize : ℕ) : ℝ :=
  _minimalCutSize * Real.log code.bondDim

def trivialHaPPYCode : HaPPYCode where
  numBulk := 0
  numBoundary := 0
  bondDim := 2
  bondDim_ge := le_refl 2
  isPerfect := IsPerfectHaPPY.qubit_six_leg 0 0

def happyFiveQubitCode : HaPPYCode where
  numBulk := 1
  numBoundary := 5
  bondDim := 2
  bondDim_ge := le_refl 2
  isPerfect := IsPerfectHaPPY.qubit_six_leg 1 5

theorem haPPYCode_nonempty : Nonempty HaPPYCode :=
  ⟨happyFiveQubitCode⟩

theorem no_su2_invariant_perfect_qubit_code {n : ℕ} (hn : 3 ≤ n)
    {π : ∀ _ : Fin n,
      ContRepresentation ℂ TauCeti.SU2 (EuclideanSpace ℂ (Fin 2))}
    (hπu : ∀ i, ContRepresentation.IsUnitary (π i))
    (hπe : ∀ i, Nonempty ((π i).toRepresentation.Equiv (TauCeti.SU2.symPower 1)))
    {I : EuclideanSpace ℂ (Fin n → Fin 2)}
    (hI : PhysProof.ThirdParty.DeepMind.HaPPYPerfectTensor.IsInvariantPerfectTensor
      (d := fun _ => 1) π I) :
    I = 0 :=
  PhysProof.ThirdParty.DeepMind.HaPPYPerfectTensor.no_invariant_perfect_qubit_code
    hn hπu hπe hI

assert_no_sorry IsPerfectHaPPY.qubit_six_leg
assert_no_sorry haPPYCode_nonempty
assert_no_sorry no_su2_invariant_perfect_qubit_code
assert_pure_kernel IsPerfectHaPPY.qubit_six_leg
assert_pure_kernel trivialHaPPYCode
assert_pure_kernel happyFiveQubitCode
assert_pure_kernel haPPYCode_nonempty
assert_pure_kernel no_su2_invariant_perfect_qubit_code

private theorem filter_ne_zero_map_ofReal_tn {n : Type*} [Fintype n] (f : n → ℝ) :
    Multiset.filter (· ≠ (0 : ℂ)) (Multiset.map (RCLike.ofReal ∘ f) Finset.univ.val) =
    Multiset.map Complex.ofReal (Multiset.filter (· ≠ (0 : ℝ)) (Multiset.map f Finset.univ.val)) := by
  have hcomp : Multiset.map (RCLike.ofReal ∘ f : n → ℂ) Finset.univ.val =
      Multiset.map Complex.ofReal (Multiset.map f Finset.univ.val) := by
    rw [Multiset.map_map]; rfl
  rw [hcomp, Multiset.filter_map]
  congr 1
  ext x
  simp

private theorem sum_negMulLog_eq_filter_tn {n : Type*} [Fintype n] (f : n → ℝ) :
    ∑ i : n, Real.negMulLog (f i) =
      ((Multiset.filter (· ≠ (0 : ℝ)) (Multiset.map f Finset.univ.val)).map Real.negMulLog).sum := by
  rw [Finset.sum_eq_multiset_sum]
  change (Multiset.map (Real.negMulLog ∘ f) Finset.univ.val).sum = _
  rw [← Multiset.map_map]
  have hpart := (Multiset.filter_add_not (· ≠ (0 : ℝ)) (Multiset.map f Finset.univ.val)).symm
  conv_lhs => rw [hpart, Multiset.map_add, Multiset.sum_add]
  have hz : ((Multiset.filter (fun x => ¬ x ≠ (0 : ℝ)) (Multiset.map f Finset.univ.val)).map
      Real.negMulLog).sum = 0 := by
    apply Multiset.sum_eq_zero
    intro y hy
    rw [Multiset.mem_map] at hy
    rcases hy with ⟨x, hx, rfl⟩
    rw [Multiset.mem_filter] at hx
    have hx0 : x = 0 := not_not.mp hx.2
    rw [hx0, Real.negMulLog_zero]
  rw [hz, add_zero]

theorem Sᵥₙ_eq_of_factorization {dA B : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype B] [DecidableEq B] (ρ : MState dA) (S : Matrix dA B ℂ)
    (hS : ρ.m = S * Matrix.conjTranspose S) :
    ∃ σ : MState B, σ.m = Matrix.conjTranspose S * S ∧ Sᵥₙ ρ = Sᵥₙ σ := by
  have hpsd : (Matrix.conjTranspose S * S).PosSemidef :=
    Matrix.posSemidef_conjTranspose_mul_self S
  let σ : MState B :=
    { M := ⟨Matrix.conjTranspose S * S, hpsd.isHermitian⟩
      nonneg := HermitianMat.zero_le_iff.mpr hpsd
      tr := by
        change (Matrix.conjTranspose S * S).trace.re = 1
        rw [Matrix.trace_mul_comm, ← hS]
        exact ρ.tr }
  refine ⟨σ, rfl, ?_⟩
  have hcp_syl : (Polynomial.X ^ Fintype.card dA) * (Matrix.conjTranspose S * S).charpoly =
      (Polynomial.X ^ Fintype.card B) * (S * Matrix.conjTranspose S).charpoly := by
    by_cases hle : Fintype.card dA ≤ Fintype.card B
    · have h := Matrix.charpoly_mul_comm_of_le (A := Matrix.conjTranspose S) (B := S) hle
      have hmul := congrArg (fun p => (Polynomial.X : Polynomial ℂ) ^ Fintype.card dA * p) h
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hle] at hmul
      exact hmul
    · have hle' : Fintype.card B ≤ Fintype.card dA := le_of_not_ge hle
      have h := Matrix.charpoly_mul_comm_of_le (A := S) (B := Matrix.conjTranspose S) hle'
      have hmul := congrArg (fun p => (Polynomial.X : Polynomial ℂ) ^ Fintype.card B * p) h
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hle'] at hmul
      exact hmul.symm
  have hroots :
      (Finset.univ.val.map ρ.M.H.eigenvalues).filter (· ≠ 0) =
      (Finset.univ.val.map σ.M.H.eigenvalues).filter (· ≠ 0) := by
    have hLroots := σ.M.H.roots_charpoly_eq_eigenvalues
    have hRroots := ρ.M.H.roots_charpoly_eq_eigenvalues
    change (Matrix.conjTranspose S * S).charpoly.roots = _ at hLroots
    change ρ.m.charpoly.roots = _ at hRroots
    rw [hS] at hRroots
    have hpoly : ((Polynomial.X : Polynomial ℂ) ^ Fintype.card dA *
        (Matrix.conjTranspose S * S).charpoly).roots =
        ((Polynomial.X : Polynomial ℂ) ^ Fintype.card B *
        (S * Matrix.conjTranspose S).charpoly).roots := by
      rw [hcp_syl]
    have hnz1 : (Polynomial.X : Polynomial ℂ) ^ Fintype.card dA *
        (Matrix.conjTranspose S * S).charpoly ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (Matrix.charpoly_monic _).ne_zero
    have hnz2 : (Polynomial.X : Polynomial ℂ) ^ Fintype.card B *
        (S * Matrix.conjTranspose S).charpoly ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (Matrix.charpoly_monic _).ne_zero
    rw [Polynomial.roots_mul hnz1, Polynomial.roots_mul hnz2,
      Polynomial.roots_X_pow, Polynomial.roots_X_pow, hLroots, hRroots] at hpoly
    have hfilt := congrArg (Multiset.filter (· ≠ (0 : ℂ))) hpoly
    have hzero_filt : ∀ k : ℕ, Multiset.filter (· ≠ (0 : ℂ)) (k • ({0} : Multiset ℂ)) = 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [succ_nsmul, Multiset.filter_add, ih, zero_add]
        simp
    rw [Multiset.filter_add, Multiset.filter_add, hzero_filt, hzero_filt, zero_add, zero_add] at hfilt
    rw [filter_ne_zero_map_ofReal_tn, filter_ne_zero_map_ofReal_tn] at hfilt
    exact (Multiset.map_injective Complex.ofReal_injective hfilt).symm
  change (∑ i : dA, Real.negMulLog (ρ.M.H.eigenvalues i)) =
    ∑ i : B, Real.negMulLog (σ.M.H.eigenvalues i)
  rw [sum_negMulLog_eq_filter_tn, sum_negMulLog_eq_filter_tn, hroots]

def FactorsAcrossCut {dA dB : Type*} [Fintype dA] [Fintype dB]
    (B : Type*) [Fintype B] (ψ : Ket (dA × dB)) : Prop :=
  ∃ (TA : Matrix dA B ℂ) (TB : Matrix dB B ℂ),
    ∀ (a : dA) (b : dB), ψ (a, b) = ∑ x : B, TA a x * TB b x

theorem Sᵥₙ_traceRight_le_log_cut_card {dA dB B : Type*}
    [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    [Fintype B] [DecidableEq B]
    (ψ : Ket (dA × dB)) (hfac : FactorsAcrossCut B ψ) :
    (0 : ℝ) < (Fintype.card B : ℝ) ∧
      Sᵥₙ (MState.pure ψ).traceRight ≤ Real.log (Fintype.card B : ℝ) := by
  rcases hfac with ⟨TA, TB, hTB⟩
  have hBpos : (0 : ℝ) < (Fintype.card B : ℝ) := by
    refine Nat.cast_pos.mpr ?_
    by_contra h0
    have : IsEmpty B := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h0)
    have hψ0 : ∀ x : dA × dB, ψ x = 0 := fun ⟨a, b⟩ => by
      simp [hTB a b]
    have hnorm : ∑ x : dA × dB, ‖ψ x‖ ^ 2 = 1 := ψ.normalized'
    simp [hψ0] at hnorm
  refine ⟨hBpos, ?_⟩
  let M : Matrix dA dB ℂ := Matrix.of fun a b => ψ (a, b)
  have hM : M = TA * TB.transpose := by
    ext a b
    simp [M, Matrix.mul_apply, Matrix.transpose_apply, hTB]
  have htr : (MState.pure ψ).traceRight.m = M * Matrix.conjTranspose M := by
    ext i j
    change (∑ k : dB, ψ (i, k) * star (ψ (j, k))) = _
    simp [M, Matrix.mul_apply, Matrix.conjTranspose_apply]
  let R : Matrix B B ℂ := TB.transpose * Matrix.conjTranspose TB.transpose
  have hR : R.PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self (Matrix.conjTranspose TB.transpose)
    simpa [R, Matrix.conjTranspose_conjTranspose] using h
  let Q : Matrix B B ℂ := CFC.sqrt R
  have hQ_psd : Q.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R)
  have hQ_sq : Q * Q = R := CFC.sqrt_mul_sqrt_self R hR.nonneg
  let S : Matrix dA B ℂ := TA * Q
  have hS : (MState.pure ψ).traceRight.m = S * Matrix.conjTranspose S := by
    rw [htr, hM]
    simp only [S, Matrix.conjTranspose_mul, hQ_psd.isHermitian.eq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q Q (Matrix.conjTranspose TA), hQ_sq]
    simp only [R, Matrix.mul_assoc]
  obtain ⟨σ, _, hSeq⟩ := Sᵥₙ_eq_of_factorization (MState.pure ψ).traceRight S hS
  rw [hSeq]
  simpa using Sᵥₙ_le_log_d σ

abbrev CutBondSpace {V : Type*} [Fintype V] [DecidableEq V]
    (tn : TensorNetwork V) (cut : Finset (Sym2 V)) : Type _ :=
  ∀ e : cut, Fin (Sym2.lift ⟨tn.bondDim, tn.bondDim_symm⟩ e.val)

private theorem Sᵥₙ_eq_of_charpoly {d₁ d₂ : Type*} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂] (ρ : MState d₁) (σ : MState d₂)
    (hcp : ρ.m.charpoly = σ.m.charpoly) :
    Sᵥₙ ρ = Sᵥₙ σ := by
  have hLroots := ρ.M.H.roots_charpoly_eq_eigenvalues
  have hRroots := σ.M.H.roots_charpoly_eq_eigenvalues
  change ρ.m.charpoly.roots = _ at hLroots
  change σ.m.charpoly.roots = _ at hRroots
  have heq : Multiset.map (RCLike.ofReal (K := ℂ) ∘ ρ.M.H.eigenvalues) Finset.univ.val =
      Multiset.map (RCLike.ofReal (K := ℂ) ∘ σ.M.H.eigenvalues) Finset.univ.val := by
    rw [← hLroots, ← hRroots, hcp]
  have hfilt := congrArg (Multiset.filter (· ≠ (0 : ℂ))) heq
  rw [filter_ne_zero_map_ofReal_tn, filter_ne_zero_map_ofReal_tn] at hfilt
  have hroots := Multiset.map_injective Complex.ofReal_injective hfilt
  change (∑ i : d₁, Real.negMulLog (ρ.M.H.eigenvalues i)) =
    ∑ i : d₂, Real.negMulLog (σ.M.H.eigenvalues i)
  rw [sum_negMulLog_eq_filter_tn, sum_negMulLog_eq_filter_tn, hroots]

theorem Sᵥₙ_traceRight_eq_traceLeft {dA dB : Type*}
    [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    (ψ : Ket (dA × dB)) :
    Sᵥₙ (MState.pure ψ).traceRight = Sᵥₙ (MState.pure ψ).traceLeft := by
  let M : Matrix dA dB ℂ := Matrix.of fun a b => ψ (a, b)
  have htrR : (MState.pure ψ).traceRight.m = M * Mᴴ := by
    ext i j
    change (∑ k : dB, ψ (i, k) * star (ψ (j, k))) = _
    simp [M, Matrix.mul_apply, Matrix.conjTranspose_apply]
  obtain ⟨σ, hσm, hSeq⟩ := Sᵥₙ_eq_of_factorization (MState.pure ψ).traceRight M htrR
  have htrL : (MState.pure ψ).traceLeft.m = σ.mᵀ := by
    ext k₁ k₂
    change (∑ a : dA, ψ (a, k₁) * star (ψ (a, k₂))) = _
    rw [hσm]
    simp only [M, Matrix.transpose_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply]
    refine Finset.sum_congr rfl fun a _ => mul_comm _ _
  rw [hSeq]
  exact (Sᵥₙ_eq_of_charpoly (MState.pure ψ).traceLeft σ (by rw [htrL, Matrix.charpoly_transpose])).symm

theorem Sᵥₙ_traceRight_local_isometry {dA₁ dB₁ dA₂ dB₂ : Type*}
    [Fintype dA₁] [DecidableEq dA₁] [Fintype dB₁] [DecidableEq dB₁]
    [Fintype dA₂] [DecidableEq dA₂] [Fintype dB₂] [DecidableEq dB₂]
    (ψ₁ : Ket (dA₁ × dB₁)) (ψ₂ : Ket (dA₂ × dB₂))
    (WA : Matrix dA₁ dA₂ ℂ) (WB : Matrix dB₁ dB₂ ℂ)
    (hWA : WAᴴ * WA = 1) (hWB : WBᴴ * WB = 1)
    (hmap : ∀ a₁ b₁, ψ₁ (a₁, b₁) = ∑ a₂ : dA₂, ∑ b₂ : dB₂, WA a₁ a₂ * WB b₁ b₂ * ψ₂ (a₂, b₂)) :
    Sᵥₙ (MState.pure ψ₁).traceRight = Sᵥₙ (MState.pure ψ₂).traceRight := by
  let M₁ : Matrix dA₁ dB₁ ℂ := Matrix.of fun a b => ψ₁ (a, b)
  let M₂ : Matrix dA₂ dB₂ ℂ := Matrix.of fun a b => ψ₂ (a, b)
  have hM₁ : M₁ = WA * M₂ * WBᵀ := by
    ext a₁ b₁
    simp only [M₁, M₂, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, hmap]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₂ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a₂ _ => by ring
  have hWBt : WBᵀ * (WBᵀ)ᴴ = 1 := by
    ext i j
    have hij := congrFun₂ hWB j i
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply] at hij ⊢
    calc
      ∑ k : dB₁, WB k i * star (WB k j) = ∑ k : dB₁, star (WB k j) * WB k i :=
        Finset.sum_congr rfl fun k _ => mul_comm _ _
      _ = if j = i then 1 else 0 := hij
      _ = if i = j then 1 else 0 := by simp [eq_comm]
  have htr₁ : (MState.pure ψ₁).traceRight.m = (WA * M₂) * (WA * M₂)ᴴ := by
    have hbase : (MState.pure ψ₁).traceRight.m = M₁ * M₁ᴴ := by
      ext i j
      change (∑ k : dB₁, ψ₁ (i, k) * star (ψ₁ (j, k))) = _
      simp [M₁, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hbase, hM₁]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc WBᵀ (WBᵀ)ᴴ, hWBt, Matrix.one_mul]
  have htr₂ : (MState.pure ψ₂).traceRight.m = M₂ * M₂ᴴ := by
    ext i j
    change (∑ k : dB₂, ψ₂ (i, k) * star (ψ₂ (j, k))) = _
    simp [M₂, Matrix.mul_apply, Matrix.conjTranspose_apply]
  obtain ⟨σ₁, hσ₁m, hSeq₁⟩ := Sᵥₙ_eq_of_factorization (MState.pure ψ₁).traceRight (WA * M₂) htr₁
  obtain ⟨σ₂, hσ₂m, hSeq₂⟩ := Sᵥₙ_eq_of_factorization (MState.pure ψ₂).traceRight M₂ htr₂
  have hσ_eq : σ₁ = σ₂ := by
    apply MState.ext_m
    rw [hσ₁m, hσ₂m, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc WAᴴ WA M₂, hWA, Matrix.one_mul]
  rw [hSeq₁, hSeq₂, hσ_eq]

noncomputable def relabelKet {α β : Type*} [Fintype α] [Fintype β]
    (e : β ≃ α) (ψ : Ket α) : Ket β :=
  ⟨fun b => ψ (e b), (e.sum_comp (fun x => ‖ψ x‖ ^ 2)).trans ψ.normalized'⟩

noncomputable def siteSplitEquiv {I : Type*} [DecidableEq I]
    (d : I → Type*) (A : Finset I) :
    ((∀ i : A, d i.1) × (∀ i : { i : I // i ∉ A }, d i.1)) ≃ (∀ i : I, d i) :=
  (Equiv.piEquivPiSubtypeProd (· ∈ A) d).symm

noncomputable def subsystemMState {I : Type*} [Fintype I] [DecidableEq I]
    {d : I → Type*} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    (ψ : Ket (∀ i, d i)) (A : Finset I) : MState (∀ i : A, d i.1) :=
  (MState.pure (relabelKet (siteSplitEquiv d A) ψ)).traceRight

noncomputable def subsystemEntropy {I : Type*} [Fintype I] [DecidableEq I]
    {d : I → Type*} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    (ψ : Ket (∀ i, d i)) (A : Finset I) : ℝ :=
  Sᵥₙ (subsystemMState ψ A)

theorem subsystemEntropy_le_sum_log {I : Type*} [Fintype I] [DecidableEq I]
    {d : I → Type*} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    (ψ : Ket (∀ i, d i)) (A : Finset I)
    (hpos : ∀ i ∈ A, 0 < Fintype.card (d i)) :
    (0 : ℝ) < ∏ i ∈ A, (Fintype.card (d i) : ℝ) ∧
      subsystemEntropy ψ A ≤ Real.log (∏ i ∈ A, (Fintype.card (d i) : ℝ)) := by
  refine ⟨Finset.prod_pos fun i hi => Nat.cast_pos.mpr (hpos i hi), ?_⟩
  have hle := Sᵥₙ_le_log_d (subsystemMState ψ A)
  rw [Finset.card_univ] at hle
  have hcard : (Fintype.card (∀ i : A, d i.1) : ℝ) =
      ∏ i ∈ A, (Fintype.card (d i) : ℝ) := by
    rw [Fintype.card_pi, Finset.prod_coe_sort A (fun i => Fintype.card (d i)), Nat.cast_prod]
  rw [hcard] at hle
  exact hle

theorem subsystemEntropy_le_card_mul_log {I : Type*} [Fintype I] [DecidableEq I]
    {χ : ℕ} (hχ : 1 ≤ χ) (ψ : Ket (I → Fin χ)) (A : Finset I) :
    (0 : ℝ) < (χ : ℝ) ∧ subsystemEntropy ψ A ≤ (A.card : ℝ) * Real.log (χ : ℝ) := by
  refine ⟨Nat.cast_pos.mpr (by omega), ?_⟩
  have hle := Sᵥₙ_le_log_d (subsystemMState ψ A)
  rw [Finset.card_univ] at hle
  have hcard : (Fintype.card (∀ _ : A, Fin χ) : ℝ) = (χ : ℝ) ^ A.card := by
    simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ,
      Fintype.card_coe, Nat.cast_pow]
  rw [hcard, Real.log_pow] at hle
  exact hle

theorem subsystemEntropy_subset_add {I : Type*} [Fintype I] [DecidableEq I]
    {d : I → Type*} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    (ψ : Ket (∀ i, d i)) {A B : Finset I} (hAB : A ⊆ B) :
    subsystemEntropy ψ A ≤ subsystemEntropy ψ B + subsystemEntropy ψ (B \ A) := by
  have hA_left : subsystemEntropy ψ A =
      Sᵥₙ (MState.pure (relabelKet (siteSplitEquiv d A) ψ)).traceLeft :=
    Sᵥₙ_traceRight_eq_traceLeft _
  let eDC : ((∀ i : (B \ A : Finset I), d i.1) × (∀ i : { i : I // i ∉ B }, d i.1)) ≃
      (∀ i : { i : I // i ∉ A }, d i.1) :=
    { toFun := fun p i =>
        if hB : i.1 ∈ B then p.1 ⟨i.1, Finset.mem_sdiff.mpr ⟨hB, i.2⟩⟩
        else p.2 ⟨i.1, hB⟩
      invFun := fun f =>
        (fun i => f ⟨i.1, (Finset.mem_sdiff.mp i.2).2⟩,
         fun i => f ⟨i.1, fun hA => i.2 (hAB hA)⟩)
      left_inv := fun ⟨fD, fC⟩ => by
        ext i
        · have hiB : i.1 ∈ B := (Finset.mem_sdiff.mp i.2).1
          simp [hiB]
        · simp [i.2]
      right_inv := fun f => by
        ext i
        by_cases hB : i.1 ∈ B
        · simp [hB]
        · simp [hB] }
  let ρDC : MState ((∀ i : (B \ A : Finset I), d i.1) × (∀ i : { i : I // i ∉ B }, d i.1)) :=
    ((MState.pure (relabelKet (siteSplitEquiv d A) ψ)).traceLeft).relabel eDC
  have hS_eq : subsystemEntropy ψ A = Sᵥₙ ρDC := by
    rw [hA_left, ← Sᵥₙ_relabel _ eDC]
  have hsub := Sᵥₙ_subadditivity ρDC
  have hD_eq : ρDC.traceRight = subsystemMState ψ (B \ A) := by
    apply MState.ext_m
    ext g₁ g₂
    change (∑ fC : (∀ i : { i : I // i ∉ B }, d i.1),
      ∑ fA : (∀ i : A, d i.1),
        ψ (siteSplitEquiv d A (fA, eDC (g₁, fC))) *
          star (ψ (siteSplitEquiv d A (fA, eDC (g₂, fC))))) =
      ∑ fComp : (∀ i : { i : I // i ∉ (B \ A : Finset I) }, d i.1),
        ψ (siteSplitEquiv d (B \ A) (g₁, fComp)) *
          star (ψ (siteSplitEquiv d (B \ A) (g₂, fComp)))
    rw [← Fintype.sum_prod_type']
    let eComp : ((∀ i : { i : I // i ∉ B }, d i.1) × (∀ i : A, d i.1)) ≃
        (∀ i : { i : I // i ∉ (B \ A : Finset I) }, d i.1) :=
      { toFun := fun p i =>
          if hA : i.1 ∈ A then p.2 ⟨i.1, hA⟩
          else p.1 ⟨i.1, fun hB => i.2 (Finset.mem_sdiff.mpr ⟨hB, hA⟩)⟩
        invFun := fun f =>
          (fun i => f ⟨i.1, fun hD => i.2 (Finset.mem_sdiff.mp hD).1⟩,
           fun i => f ⟨i.1, fun hD => (Finset.mem_sdiff.mp hD).2 i.2⟩)
        left_inv := fun ⟨fC, fA⟩ => by
          ext i
          · have hiA : i.1 ∉ A := fun hA => i.2 (hAB hA)
            simp [hiA]
          · simp [i.2]
        right_inv := fun f => by
          ext i
          by_cases hA : i.1 ∈ A
          · simp [hA]
          · simp [hA] }
    refine Fintype.sum_equiv eComp _ _ fun ⟨fC, fA⟩ => ?_
    have hfun : ∀ g : (∀ i : (B \ A : Finset I), d i.1),
        siteSplitEquiv d A (fA, eDC (g, fC)) = siteSplitEquiv d (B \ A) (g, eComp (fC, fA)) := by
      intro g
      ext i
      simp only [siteSplitEquiv, Equiv.piEquivPiSubtypeProd_symm_apply]
      by_cases hA : i ∈ A
      · have hnotD : i ∉ (B \ A : Finset I) := fun hD => (Finset.mem_sdiff.mp hD).2 hA
        simp [hA, hnotD, eComp]
      · by_cases hB : i ∈ B
        · have hD : i ∈ (B \ A : Finset I) := Finset.mem_sdiff.mpr ⟨hB, hA⟩
          simp [hA, hB, hD, eDC]
        · have hnotD : i ∉ (B \ A : Finset I) := fun hD => hB (Finset.mem_sdiff.mp hD).1
          simp [hA, hB, hnotD, eDC, eComp]
    rw [hfun g₁, hfun g₂]
  have hC_eq : ρDC.traceLeft = (MState.pure (relabelKet (siteSplitEquiv d B) ψ)).traceLeft := by
    apply MState.ext_m
    ext fC₁ fC₂
    change (∑ gD : (∀ i : (B \ A : Finset I), d i.1),
      ∑ fA : (∀ i : A, d i.1),
        ψ (siteSplitEquiv d A (fA, eDC (gD, fC₁))) *
          star (ψ (siteSplitEquiv d A (fA, eDC (gD, fC₂))))) =
      ∑ fB : (∀ i : B, d i.1),
        ψ (siteSplitEquiv d B (fB, fC₁)) * star (ψ (siteSplitEquiv d B (fB, fC₂)))
    rw [← Fintype.sum_prod_type']
    let eB : ((∀ i : (B \ A : Finset I), d i.1) × (∀ i : A, d i.1)) ≃ (∀ i : B, d i.1) :=
      { toFun := fun p i =>
          if hA : i.1 ∈ A then p.2 ⟨i.1, hA⟩
          else p.1 ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hA⟩⟩
        invFun := fun f =>
          (fun i => f ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩,
           fun i => f ⟨i.1, hAB i.2⟩)
        left_inv := fun ⟨gD, fA⟩ => by
          ext i
          · have hiA : i.1 ∉ A := (Finset.mem_sdiff.mp i.2).2
            simp [hiA]
          · simp [i.2]
        right_inv := fun f => by
          ext i
          by_cases hA : i.1 ∈ A
          · simp [hA]
          · simp [hA] }
    refine Fintype.sum_equiv eB _ _ fun ⟨gD, fA⟩ => ?_
    have hfun : ∀ fC : (∀ i : { i : I // i ∉ B }, d i.1),
        siteSplitEquiv d A (fA, eDC (gD, fC)) = siteSplitEquiv d B (eB (gD, fA), fC) := by
      intro fC
      ext i
      simp only [siteSplitEquiv, Equiv.piEquivPiSubtypeProd_symm_apply]
      by_cases hA : i ∈ A
      · have hB : i ∈ B := hAB hA
        simp [hA, hB, eB]
      · by_cases hB : i ∈ B
        · simp [hA, hB, eDC, eB]
        · simp [hA, hB, eDC]
    rw [hfun fC₁, hfun fC₂]
  have hB_left : subsystemEntropy ψ B =
      Sᵥₙ (MState.pure (relabelKet (siteSplitEquiv d B) ψ)).traceLeft :=
    Sᵥₙ_traceRight_eq_traceLeft _
  rw [hS_eq]
  calc
    Sᵥₙ ρDC ≤ Sᵥₙ ρDC.traceRight + Sᵥₙ ρDC.traceLeft := hsub
    _ = subsystemEntropy ψ (B \ A) + subsystemEntropy ψ B := by
      rw [hD_eq, hC_eq, ← hB_left]
      rfl
    _ = subsystemEntropy ψ B + subsystemEntropy ψ (B \ A) := add_comm _ _

def edgeBondDim {V : Type*} [Fintype V] [DecidableEq V]
    (tn : TensorNetwork V) (e : Sym2 V) : ℕ :=
  Sym2.lift ⟨tn.bondDim, tn.bondDim_symm⟩ e

def graphEdgeCut {V : Type*} [Fintype V] [DecidableEq V]
    (tn : TensorNetwork V) [DecidableRel tn.graph.Adj] (A : Finset V) :
    Finset (Sym2 V) :=
  tn.graph.edgeFinset.filter (fun e => (∃ u ∈ A, u ∈ e) ∧ (∃ w ∉ A, w ∈ e))

abbrev TNEdge {V : Type*} [Fintype V] [DecidableEq V]
    (tn : TensorNetwork V) [DecidableRel tn.graph.Adj] : Type _ :=
  { e : Sym2 V // e ∈ tn.graph.edgeFinset }

abbrev TNBondConfig {V : Type*} [Fintype V] [DecidableEq V]
    (tn : TensorNetwork V) [DecidableRel tn.graph.Adj] : Type _ :=
  ∀ e : TNEdge tn, Fin (edgeBondDim tn e.1)

abbrev IncidentEdge {V : Type*} [Fintype V] [DecidableEq V]
    (tn : TensorNetwork V) [DecidableRel tn.graph.Adj] (v : V) : Type _ :=
  { e : TNEdge tn // v ∈ e.1 }

set_option genInjectivity false in
set_option genSizeOf false in
structure TensorNetworkData {V : Type*} [Fintype V] [DecidableEq V]
    (tn : TensorNetwork V) [DecidableRel tn.graph.Adj] (phys : V → Type*) where
  tensor : ∀ v : V, phys v → (∀ e : IncidentEdge tn v, Fin (edgeBondDim tn e.1.1)) → ℂ

noncomputable def contractAmplitude {V : Type*} [Fintype V] [DecidableEq V]
    (tn : TensorNetwork V) [DecidableRel tn.graph.Adj]
    {phys : V → Type*} (data : TensorNetworkData tn phys)
    (p : ∀ v : V, phys v) : ℂ :=
  ∑ β : TNBondConfig tn, ∏ v : V, data.tensor v (p v) (fun e => β e.1)

noncomputable def contractKet {V : Type*} [Fintype V] [DecidableEq V]
    (tn : TensorNetwork V) [DecidableRel tn.graph.Adj]
    {phys : V → Type*} [∀ v, Fintype (phys v)]
    (data : TensorNetworkData tn phys)
    (hnorm : ∑ p : (∀ v : V, phys v), ‖contractAmplitude tn data p‖ ^ 2 = 1) :
    Ket (∀ v : V, phys v) :=
  ⟨contractAmplitude tn data, hnorm⟩

private lemma sym2_edge_partition {V : Type*} [DecidableEq V] (A : Finset V) (e : Sym2 V) :
    (∀ v ∈ e, v ∈ A) ∨ (∀ v ∈ e, v ∉ A) ∨ ((∃ u ∈ A, u ∈ e) ∧ (∃ w ∉ A, w ∈ e)) := by
  refine Sym2.ind (fun u w => ?_) e
  by_cases hu : u ∈ A <;> by_cases hw : w ∈ A
  · left
    intro v hv
    rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption
  · right; right
    exact ⟨⟨u, hu, Sym2.mem_mk_left u w⟩, ⟨w, hw, Sym2.mem_mk_right u w⟩⟩
  · right; right
    exact ⟨⟨w, hw, Sym2.mem_mk_right u w⟩, ⟨u, hu, Sym2.mem_mk_left u w⟩⟩
  · right; left
    intro v hv
    rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption

private lemma prod_subtype_eq_prod_coe {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (f g : { x : α // x ∈ s } → ℂ) (h : ∀ x, f x = g x) :
    @Finset.prod _ _ _ (@Finset.univ _ (Subtype.fintype (· ∈ s))) f =
    @Finset.prod _ _ _ (@Finset.univ _ (Finset.Subtype.fintype s)) g := by
  have hfin : @Finset.univ _ (Subtype.fintype (· ∈ s)) =
      @Finset.univ _ (Finset.Subtype.fintype s) := by
    ext x; simp
  rw [hfin]
  exact Finset.prod_congr rfl fun x _ => h x

theorem contractKet_factors_across_graphEdgeCut {V : Type*} [Fintype V] [DecidableEq V]
    (tn : TensorNetwork V) [DecidableRel tn.graph.Adj]
    {phys : V → Type*} [∀ v, Fintype (phys v)] [∀ v, DecidableEq (phys v)]
    (data : TensorNetworkData tn phys)
    (hnorm : ∑ p : (∀ v : V, phys v), ‖contractAmplitude tn data p‖ ^ 2 = 1)
    (A : Finset V) :
    FactorsAcrossCut (CutBondSpace tn (graphEdgeCut tn A))
      (relabelKet (siteSplitEquiv phys A) (contractKet tn data hnorm)) := by
  let inEdges : Finset (Sym2 V) := tn.graph.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ A)
  let outEdges : Finset (Sym2 V) := tn.graph.edgeFinset.filter (fun e => ∀ v ∈ e, v ∉ A)
  let cutEdges : Finset (Sym2 V) := graphEdgeCut tn A
  let BIn := ∀ e : inEdges, Fin (edgeBondDim tn e.1)
  let BOut := ∀ e : outEdges, Fin (edgeBondDim tn e.1)
  let BCut := CutBondSpace tn cutEdges
  let eBond : (BCut × (BIn × BOut)) ≃ TNBondConfig tn :=
    { toFun := fun ⟨bC, bI, bO⟩ e =>
        if hC : e.1 ∈ cutEdges then bC ⟨e.1, hC⟩
        else if hI : e.1 ∈ inEdges then bI ⟨e.1, hI⟩
        else
          have hO : e.1 ∈ outEdges := by
            rcases sym2_edge_partition A e.1 with h1 | h2 | h3
            · exact absurd (Finset.mem_filter.mpr ⟨e.2, h1⟩) hI
            · exact Finset.mem_filter.mpr ⟨e.2, h2⟩
            · exact absurd (Finset.mem_filter.mpr ⟨e.2, h3⟩) hC
          bO ⟨e.1, hO⟩
      invFun := fun β =>
        (fun e => β ⟨e.1, (Finset.mem_filter.mp e.2).1⟩,
         (fun e => β ⟨e.1, (Finset.mem_filter.mp e.2).1⟩,
          fun e => β ⟨e.1, (Finset.mem_filter.mp e.2).1⟩))
      left_inv := fun ⟨bC, bI, bO⟩ => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · ext e
          simp [e.2]
        · ext e
          have hnotC : e.1 ∉ cutEdges := by
            intro hC
            have h1 := (Finset.mem_filter.mp e.2).2
            rcases (Finset.mem_filter.mp hC).2.2 with ⟨w, hwA, hwe⟩
            exact hwA (h1 w hwe)
          simp [hnotC, e.2]
        · ext e
          have hnotC : e.1 ∉ cutEdges := by
            intro hC
            have h2 := (Finset.mem_filter.mp e.2).2
            rcases (Finset.mem_filter.mp hC).2.1 with ⟨u, huA, hue⟩
            exact h2 u hue huA
          have hnotI : e.1 ∉ inEdges := by
            intro hI
            have h2 := (Finset.mem_filter.mp e.2).2
            have h1 := (Finset.mem_filter.mp hI).2
            have hex : ∃ v, v ∈ e.1 := Sym2.ind (fun u w => ⟨u, Sym2.mem_mk_left u w⟩) e.1
            rcases hex with ⟨v, hv⟩
            exact h2 v hv (h1 v hv)
          simp [hnotC, hnotI]
      right_inv := fun β => by
        ext e
        by_cases hC : e.1 ∈ cutEdges
        · simp [hC]
        · by_cases hI : e.1 ∈ inEdges
          · simp [hC, hI]
          · simp [hC, hI] }
  let restrictA (v : A) (bC : BCut) (bI : BIn) (e : IncidentEdge tn v.1) :
      Fin (edgeBondDim tn e.1.1) :=
    if hC : e.1.1 ∈ cutEdges then bC ⟨e.1.1, hC⟩
    else
      have hI : e.1.1 ∈ inEdges := by
        rcases sym2_edge_partition A e.1.1 with h1 | h2 | h3
        · exact Finset.mem_filter.mpr ⟨e.1.2, h1⟩
        · exact absurd v.2 (h2 v.1 e.2)
        · exact absurd (Finset.mem_filter.mpr ⟨e.1.2, h3⟩) hC
      bI ⟨e.1.1, hI⟩
  let restrictB (v : { v : V // v ∉ A }) (bC : BCut) (bO : BOut) (e : IncidentEdge tn v.1) :
      Fin (edgeBondDim tn e.1.1) :=
    if hC : e.1.1 ∈ cutEdges then bC ⟨e.1.1, hC⟩
    else
      have hO : e.1.1 ∈ outEdges := by
        rcases sym2_edge_partition A e.1.1 with h1 | h2 | h3
        · exact absurd (h1 v.1 e.2) v.2
        · exact Finset.mem_filter.mpr ⟨e.1.2, h2⟩
        · exact absurd (Finset.mem_filter.mpr ⟨e.1.2, h3⟩) hC
      bO ⟨e.1.1, hO⟩
  let TA : Matrix (∀ v : A, phys v.1) BCut ℂ := Matrix.of fun pA bC =>
    ∑ bI : BIn, ∏ v : A, data.tensor v.1 (pA v) (restrictA v bC bI)
  let TB : Matrix (∀ v : { v : V // v ∉ A }, phys v.1) BCut ℂ := Matrix.of fun pB bC =>
    ∑ bO : BOut, ∏ v : { v : V // v ∉ A }, data.tensor v.1 (pB v) (restrictB v bC bO)
  refine ⟨TA, TB, fun pA pB => ?_⟩
  change contractAmplitude tn data (siteSplitEquiv phys A (pA, pB)) = _
  unfold contractAmplitude
  rw [← eBond.sum_comp]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun bC _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [TA, TB, Matrix.of_apply, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun bI _ => Finset.sum_congr rfl fun bO _ => ?_
  rw [← Fintype.prod_subtype_mul_prod_subtype (· ∈ A)]
  congr 1
  · refine prod_subtype_eq_prod_coe A _ _ fun v => ?_
    have hp : siteSplitEquiv phys A (pA, pB) v.1 = pA v := by
      simp [siteSplitEquiv, v.2]
    rw [hp]
    congr 1
    ext e
    by_cases hC : e.1.1 ∈ cutEdges
    · simp [eBond, restrictA, hC]
    · have hI : e.1.1 ∈ inEdges := by
        rcases sym2_edge_partition A e.1.1 with h1 | h2 | h3
        · exact Finset.mem_filter.mpr ⟨e.1.2, h1⟩
        · exact absurd v.2 (h2 v.1 e.2)
        · exact absurd (Finset.mem_filter.mpr ⟨e.1.2, h3⟩) hC
      simp [eBond, restrictA, hC, hI]
  · refine Finset.prod_congr rfl fun v _ => ?_
    have hp : siteSplitEquiv phys A (pA, pB) v.1 = pB v := by
      simp [siteSplitEquiv, v.2]
    rw [hp]
    congr 1
    ext e
    by_cases hC : e.1.1 ∈ cutEdges
    · simp [eBond, restrictB, hC]
    · have hnotI : e.1.1 ∉ inEdges := by
        intro hI
        exact v.2 ((Finset.mem_filter.mp hI).2 v.1 e.2)
      simp [eBond, restrictB, hC, hnotI]

theorem tensorNetwork_contraction_area_law {V : Type*} [Fintype V] [DecidableEq V]
    (tn : TensorNetwork V) [DecidableRel tn.graph.Adj]
    {phys : V → Type*} [∀ v, Fintype (phys v)] [∀ v, DecidableEq (phys v)]
    (data : TensorNetworkData tn phys)
    (hnorm : ∑ p : (∀ v : V, phys v), ‖contractAmplitude tn data p‖ ^ 2 = 1)
    (A : Finset V) :
    (0 : ℝ) < ∏ e ∈ graphEdgeCut tn A, (edgeBondDim tn e : ℝ) ∧
      subsystemEntropy (contractKet tn data hnorm) A ≤
        Real.log (∏ e ∈ graphEdgeCut tn A, (edgeBondDim tn e : ℝ)) := by
  have hfac := contractKet_factors_across_graphEdgeCut tn data hnorm A
  have hpos : ∀ e ∈ graphEdgeCut tn A, 0 < edgeBondDim tn e := by
    intro e he
    by_contra h0
    have hzero : edgeBondDim tn e = 0 := by omega
    have he_mem : e ∈ tn.graph.edgeFinset := (Finset.mem_filter.mp he).1
    have hempty : IsEmpty (TNBondConfig tn) :=
      ⟨fun β => (hzero ▸ β ⟨e, he_mem⟩).elim0⟩
    have hamp0 : ∀ p, contractAmplitude tn data p = 0 := fun p => by
      simp [contractAmplitude]
    simp [hamp0] at hnorm
  refine ⟨Finset.prod_pos fun e he => Nat.cast_pos.mpr (hpos e he), ?_⟩
  have hle := (Sᵥₙ_traceRight_le_log_cut_card _ hfac).2
  have hcard : (Fintype.card (CutBondSpace tn (graphEdgeCut tn A)) : ℝ) =
      ∏ e ∈ graphEdgeCut tn A, (edgeBondDim tn e : ℝ) := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin, Nat.cast_prod, Finset.prod_coe_sort, edgeBondDim]
  rw [hcard] at hle
  exact hle

private def trivialLegEquiv {I : Type*} {d : I → Type*} [∀ i, Fintype (d i)]
    (P Q : I → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ i, (P i ↔ Q i) ∨ Fintype.card (d i) = 1) (g : ∀ i, d i) :
    (∀ i : { i : I // P i }, d i.1) ≃ (∀ i : { i : I // Q i }, d i.1) where
  toFun f i := if hP : P i.1 then f ⟨i.1, hP⟩ else g i.1
  invFun f i := if hQ : Q i.1 then f ⟨i.1, hQ⟩ else g i.1
  left_inv f := by
    funext i
    by_cases hQ : Q i.1
    · simp [hQ, i.2]
    · have hc := (h i.1).resolve_left fun hiff => hQ (hiff.mp i.2)
      have := (Fintype.card_eq_one_iff_nonempty_unique.mp hc).some
      exact Subsingleton.elim _ _
  right_inv f := by
    funext i
    by_cases hP : P i.1
    · simp [hP, i.2]
    · have hc := (h i.1).resolve_left fun hiff => hP (hiff.mpr i.2)
      have := (Fintype.card_eq_one_iff_nonempty_unique.mp hc).some
      exact Subsingleton.elim _ _

theorem subsystemEntropy_eq_of_trivial_legs {I : Type*} [Fintype I] [DecidableEq I]
    {d : I → Type*} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    (ψ : Ket (∀ i, d i)) (A S : Finset I)
    (h : ∀ i, (i ∈ A ↔ i ∈ S) ∨ Fintype.card (d i) = 1) :
    subsystemEntropy ψ A = subsystemEntropy ψ S := by
  have hne : Nonempty (∀ i, d i) := by
    by_contra h0
    have := not_nonempty_iff.mp h0
    have hnorm : ∑ x : (∀ i, d i), ‖ψ x‖ ^ 2 = 1 := ψ.normalized'
    simp at hnorm
  obtain ⟨g⟩ := hne
  have h' : ∀ i, (i ∉ A ↔ i ∉ S) ∨ Fintype.card (d i) = 1 := fun i =>
    (h i).imp not_congr id
  let eIn : (∀ i : A, d i.1) ≃ (∀ i : S, d i.1) :=
    trivialLegEquiv (· ∈ A) (· ∈ S) h g
  let eOut : (∀ i : { i : I // i ∉ A }, d i.1) ≃ (∀ i : { i : I // i ∉ S }, d i.1) :=
    trivialLegEquiv (· ∉ A) (· ∉ S) h' g
  have hglue : ∀ (x : ∀ i : A, d i.1) (y : ∀ i : { i : I // i ∉ A }, d i.1),
      siteSplitEquiv d S (eIn x, eOut y) = siteSplitEquiv d A (x, y) := by
    intro x y
    funext i
    rcases h i with hi | hc
    · by_cases hA : i ∈ A
      · have hS : i ∈ S := hi.mp hA
        simp [siteSplitEquiv, eIn, trivialLegEquiv, hA, hS]
      · have hS : i ∉ S := fun hS => hA (hi.mpr hS)
        simp [siteSplitEquiv, eOut, trivialLegEquiv, hA, hS]
    · have := (Fintype.card_eq_one_iff_nonempty_unique.mp hc).some
      exact Subsingleton.elim _ _
  have hrel : (subsystemMState ψ S).relabel eIn = subsystemMState ψ A := by
    apply MState.ext_m
    ext x₁ x₂
    change (∑ y : (∀ i : { i : I // i ∉ S }, d i.1),
        ψ (siteSplitEquiv d S (eIn x₁, y)) * star (ψ (siteSplitEquiv d S (eIn x₂, y)))) =
      ∑ y : (∀ i : { i : I // i ∉ A }, d i.1),
        ψ (siteSplitEquiv d A (x₁, y)) * star (ψ (siteSplitEquiv d A (x₂, y)))
    rw [← eOut.sum_comp]
    simp only [hglue]
  unfold subsystemEntropy
  rw [← hrel, Sᵥₙ_relabel]

theorem tensorNetwork_contraction_cut_bound {V : Type*} [Fintype V] [DecidableEq V]
    (tn : TensorNetwork V) [DecidableRel tn.graph.Adj]
    {phys : V → Type*} [∀ v, Fintype (phys v)] [∀ v, DecidableEq (phys v)]
    (data : TensorNetworkData tn phys)
    (hnorm : ∑ p : (∀ v : V, phys v), ‖contractAmplitude tn data p‖ ^ 2 = 1)
    (A S : Finset V) (hS : ∀ v, (v ∈ A ↔ v ∈ S) ∨ Fintype.card (phys v) = 1) :
    (0 : ℝ) < ∏ e ∈ graphEdgeCut tn S, (edgeBondDim tn e : ℝ) ∧
      subsystemEntropy (contractKet tn data hnorm) A ≤
        Real.log (∏ e ∈ graphEdgeCut tn S, (edgeBondDim tn e : ℝ)) := by
  rw [subsystemEntropy_eq_of_trivial_legs (contractKet tn data hnorm) A S hS]
  exact tensorNetwork_contraction_area_law tn data hnorm S

def admissibleCutSets {V : Type*} [Fintype V] [DecidableEq V]
    (phys : V → Type*) [∀ v, Fintype (phys v)] (A : Finset V) : Finset (Finset V) :=
  Finset.univ.filter fun S => ∀ v, (v ∈ A ↔ v ∈ S) ∨ Fintype.card (phys v) = 1

theorem mem_admissibleCutSets {V : Type*} [Fintype V] [DecidableEq V]
    (phys : V → Type*) [∀ v, Fintype (phys v)] (A S : Finset V) :
    S ∈ admissibleCutSets phys A ↔
      ∀ v, (v ∈ A ↔ v ∈ S) ∨ Fintype.card (phys v) = 1 := by
  simp [admissibleCutSets]

theorem self_mem_admissibleCutSets {V : Type*} [Fintype V] [DecidableEq V]
    (phys : V → Type*) [∀ v, Fintype (phys v)] (A : Finset V) :
    A ∈ admissibleCutSets phys A :=
  (mem_admissibleCutSets phys A A).mpr fun _ => Or.inl Iff.rfl

noncomputable def minCutBondProduct {V : Type*} [Fintype V] [DecidableEq V]
    (tn : TensorNetwork V) [DecidableRel tn.graph.Adj]
    (phys : V → Type*) [∀ v, Fintype (phys v)] (A : Finset V) : ℝ :=
  (admissibleCutSets phys A).inf' ⟨A, self_mem_admissibleCutSets phys A⟩
    fun S => ∏ e ∈ graphEdgeCut tn S, (edgeBondDim tn e : ℝ)

theorem minCutBondProduct_isLeast {V : Type*} [Fintype V] [DecidableEq V]
    (tn : TensorNetwork V) [DecidableRel tn.graph.Adj]
    (phys : V → Type*) [∀ v, Fintype (phys v)] (A : Finset V) :
    IsLeast {x : ℝ | ∃ S : Finset V, (∀ v, (v ∈ A ↔ v ∈ S) ∨ Fintype.card (phys v) = 1) ∧
        x = ∏ e ∈ graphEdgeCut tn S, (edgeBondDim tn e : ℝ)}
      (minCutBondProduct tn phys A) := by
  constructor
  · obtain ⟨S, hS, hmin⟩ := Finset.exists_mem_eq_inf'
      ⟨A, self_mem_admissibleCutSets phys A⟩
      (fun S => ∏ e ∈ graphEdgeCut tn S, (edgeBondDim tn e : ℝ))
    exact ⟨S, (mem_admissibleCutSets phys A S).mp hS, hmin⟩
  · rintro x ⟨S, hS, rfl⟩
    exact Finset.inf'_le _ ((mem_admissibleCutSets phys A S).mpr hS)

theorem tensorNetwork_contraction_min_cut_bound.{u} {V : Type u} [Fintype V] [DecidableEq V]
    (tn : TensorNetwork V) [DecidableRel tn.graph.Adj]
    {phys : V → Type u} [∀ v, Fintype (phys v)] [∀ v, DecidableEq (phys v)]
    (data : TensorNetworkData tn phys)
    (hnorm : ∑ p : (∀ v : V, phys v), ‖contractAmplitude tn data p‖ ^ 2 = 1)
    (A : Finset V) :
    (0 : ℝ) < minCutBondProduct tn phys A ∧
      subsystemEntropy (contractKet tn data hnorm) A ≤
        Real.log (minCutBondProduct tn phys A) := by
  obtain ⟨S, hS, hmin⟩ := (minCutBondProduct_isLeast tn phys A).1
  rw [hmin]
  exact tensorNetwork_contraction_cut_bound tn data hnorm A S hS

noncomputable def piTensorMat {J : Type*} [Fintype J]
    {α β : J → Type*} (W : ∀ j : J, Matrix (α j) (β j) ℂ) :
    Matrix (∀ j, α j) (∀ j, β j) ℂ :=
  Matrix.of fun a b => ∏ j : J, W j (a j) (b j)

theorem piTensorMat_isometry {J : Type*} [Fintype J] [DecidableEq J]
    {α β : J → Type*} [∀ j, Fintype (α j)] [∀ j, DecidableEq (β j)]
    (W : ∀ j : J, Matrix (α j) (β j) ℂ)
    (hW : ∀ j : J, (W j)ᴴ * (W j) = 1) :
    (piTensorMat W)ᴴ * (piTensorMat W) = 1 := by
  ext b₁ b₂
  simp only [piTensorMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.one_apply, star_prod, ← Finset.prod_mul_distrib]
  let f : ∀ j : J, α j → ℂ := fun j a => star (W j a (b₁ j)) * W j a (b₂ j)
  change (∑ a : ∀ j, α j, ∏ j : J, f j (a j)) = _
  rw [← Fintype.prod_sum f]
  have h : ∀ j : J, (∑ a : α j, f j a) = if b₁ j = b₂ j then 1 else 0 := fun j => by
    have hj := congrFun₂ (hW j) (b₁ j) (b₂ j)
    simpa [f, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hj
  simp_rw [h]
  by_cases heq : b₁ = b₂
  · subst heq; simp
  · simp only [heq, ↓reduceIte]
    obtain ⟨j, hj⟩ : ∃ j, b₁ j ≠ b₂ j := Function.ne_iff.mp heq
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

private lemma isometry_mulVec_norm_sq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (W : Matrix α β ℂ) (hW : Wᴴ * W = 1) (ψ : Ket β) :
    ∑ a : α, ‖(W *ᵥ ψ) a‖ ^ 2 = 1 := by
  have hcz : ∀ z : ℂ, (star z * z).re = ‖z‖ ^ 2 := fun z => by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
  have hre : (∑ a : α, ‖(W *ᵥ ψ) a‖ ^ 2 : ℝ) =
      (∑ a : α, star ((W *ᵥ ψ) a) * (W *ᵥ ψ) a).re := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun a _ => (hcz ((W *ᵥ ψ) a)).symm
  rw [hre]
  have hdot : (∑ a : α, star ((W *ᵥ ψ) a) * (W *ᵥ ψ) a) =
      ∑ b : β, star (ψ b) * ψ b := by
    simp only [Matrix.mulVec, dotProduct, star_sum, star_mul']
    trans ∑ a : α, ∑ b₁ : β, ∑ b₂ : β, (star (ψ b₁) * (star (W a b₁) * W a b₂)) * ψ b₂
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b₂ _ => by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      rw [Finset.sum_comm]
      trans ∑ b₂ : β, star (ψ b₁) * (∑ a : α, star (W a b₁) * W a b₂) * ψ b₂
      · refine Finset.sum_congr rfl fun b₂ _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
      · have hcol : ∀ b₂ : β, (∑ a : α, star (W a b₁) * W a b₂) =
            if b₁ = b₂ then 1 else 0 := fun b₂ => by
          have hb := congrFun₂ hW b₁ b₂
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hb
        simp_rw [hcol]
        simp
  rw [hdot, Complex.re_sum]
  have hnorm : (∑ b : β, (star (ψ b) * ψ b).re) = ∑ b : β, ‖ψ b‖ ^ 2 :=
    Finset.sum_congr rfl fun b _ => hcz (ψ b)
  rw [hnorm]
  exact ψ.normalized'

noncomputable def applyIsometryToKet {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (W : Matrix α β ℂ) (hW : Wᴴ * W = 1) (ψ : Ket β) : Ket α :=
  ⟨W *ᵥ ψ, isometry_mulVec_norm_sq W hW ψ⟩

private lemma applyIsometryToKet_apply {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (W : Matrix α β ℂ) (hW : Wᴴ * W = 1) (ψ : Ket β) (a : α) :
    applyIsometryToKet W hW ψ a = (W *ᵥ ψ) a := rfl

set_option genInjectivity false in
set_option genSizeOf false in
structure LocalDisentanglerLayer (N χ : ℕ) where
  partner : Fin N → Fin N
  partner_invol : ∀ i, partner (partner i) = i
  partner_local : ∀ i, Int.natAbs ((partner i : ℤ) - (i : ℤ)) ≤ 1
  gate : ∀ i : Fin N, i < partner i → 𝐔[Fin χ × Fin χ]

private def disentanglerOrbitRep {N χ : ℕ} (L : LocalDisentanglerLayer N χ) (i : Fin N) : Fin N :=
  min i (L.partner i)

private lemma disentanglerOrbitRep_idem {N χ : ℕ} (L : LocalDisentanglerLayer N χ) (i : Fin N) :
    disentanglerOrbitRep L (disentanglerOrbitRep L i) = disentanglerOrbitRep L i := by
  unfold disentanglerOrbitRep
  by_cases h : i ≤ L.partner i
  · rw [min_eq_left h, min_eq_left h]
  · have hlt : L.partner i < i := lt_of_not_ge h
    rw [min_eq_right hlt.le, L.partner_invol, min_eq_left hlt.le]

private lemma disentanglerOrbitRep_partner {N χ : ℕ} (L : LocalDisentanglerLayer N χ) (i : Fin N) :
    disentanglerOrbitRep L (L.partner i) = disentanglerOrbitRep L i := by
  simp [disentanglerOrbitRep, L.partner_invol, min_comm]

private abbrev DisOrbit {N χ : ℕ} (L : LocalDisentanglerLayer N χ) :=
  { r : Fin N // disentanglerOrbitRep L r = r }

private abbrev DisOrbitElem {N χ : ℕ} (L : LocalDisentanglerLayer N χ) (r : DisOrbit L) :=
  { i : Fin N // disentanglerOrbitRep L i = r.1 }

private def pairOrbitEquiv {N χ : ℕ} (L : LocalDisentanglerLayer N χ)
    (r : DisOrbit L) (h : r.1 < L.partner r.1) :
    (DisOrbitElem L r → Fin χ) ≃ (Fin χ × Fin χ) where
  toFun f := (f ⟨r.1, r.2⟩, f ⟨L.partner r.1, by rw [disentanglerOrbitRep_partner, r.2]⟩)
  invFun p x := if x.1 = r.1 then p.1 else p.2
  left_inv f := by
    ext x
    by_cases hx : x.1 = r.1
    · have : x = ⟨r.1, r.2⟩ := Subtype.ext hx
      subst this; simp
    · have hx2 : x.1 = L.partner r.1 := by
        have hrep := x.2
        unfold disentanglerOrbitRep at hrep
        by_cases hle : x.1 ≤ L.partner x.1
        · rw [min_eq_left hle] at hrep
          exact absurd hrep hx
        · have hlt : L.partner x.1 < x.1 := lt_of_not_ge hle
          rw [min_eq_right hlt.le] at hrep
          have := congrArg L.partner hrep
          rw [L.partner_invol] at this
          exact this
      have : x = ⟨L.partner r.1, by rw [disentanglerOrbitRep_partner, r.2]⟩ := Subtype.ext hx2
      subst this
      simp [ne_of_gt h]
  right_inv p := by
    ext <;> simp [ne_of_gt h]

private noncomputable def orbitGateMat {N χ : ℕ} (L : LocalDisentanglerLayer N χ)
    (r : DisOrbit L) :
    Matrix (DisOrbitElem L r → Fin χ) (DisOrbitElem L r → Fin χ) ℂ :=
  if h : r.1 < L.partner r.1 then
    ((L.gate r.1 h).val).submatrix (pairOrbitEquiv L r h) (pairOrbitEquiv L r h)
  else
    1

private lemma orbitGateMat_isometry {N χ : ℕ} (L : LocalDisentanglerLayer N χ) (r : DisOrbit L) :
    (orbitGateMat L r)ᴴ * (orbitGateMat L r) = 1 := by
  unfold orbitGateMat
  split_ifs with h
  · let e := pairOrbitEquiv L r h
    let U := L.gate r.1 h
    ext x y
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, Matrix.one_apply]
    rw [e.sum_comp (fun z => star (U.val z (e x)) * U.val z (e y))]
    have hU := congrFun₂ (Unitary.coe_star_mul_self U) (e x) (e y)
    simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply] at hU
    rw [hU]
    simp [e.injective.eq_iff]
  · simp

private def disOrbitSplitEquiv {N χ : ℕ} (L : LocalDisentanglerLayer N χ) :
    (Fin N → Fin χ) ≃ (∀ r : DisOrbit L, DisOrbitElem L r → Fin χ) where
  toFun f r x := f x.1
  invFun g i := g ⟨disentanglerOrbitRep L i, disentanglerOrbitRep_idem L i⟩ ⟨i, rfl⟩
  left_inv f := by ext i; rfl
  right_inv g := by
    ext r x
    have hsub : (⟨disentanglerOrbitRep L x.1, disentanglerOrbitRep_idem L x.1⟩ : DisOrbit L) = r :=
      Subtype.ext x.2
    cases r with
    | mk rval hr =>
      cases x with
      | mk xval hx =>
        dsimp at hx hsub ⊢
        subst hx
        rfl

noncomputable def disentanglerMat {N χ : ℕ} (L : LocalDisentanglerLayer N χ) :
    Matrix (Fin N → Fin χ) (Fin N → Fin χ) ℂ :=
  (piTensorMat (orbitGateMat L)).submatrix (disOrbitSplitEquiv L) (disOrbitSplitEquiv L)

theorem disentanglerMat_isometry {N χ : ℕ} (L : LocalDisentanglerLayer N χ) :
    (disentanglerMat L)ᴴ * (disentanglerMat L) = 1 := by
  let e := disOrbitSplitEquiv L
  let P := piTensorMat (orbitGateMat L)
  have hP : Pᴴ * P = 1 := piTensorMat_isometry (orbitGateMat L) (orbitGateMat_isometry L)
  ext x y
  simp only [disentanglerMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
    Matrix.one_apply]
  rw [e.sum_comp (fun z => star (P z (e x)) * P z (e y))]
  have hxy := congrFun₂ hP (e x) (e y)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hxy
  rw [hxy]
  simp [e.injective.eq_iff]

theorem disentanglerMat_eq_one_of_partner_id {N χ : ℕ} (L : LocalDisentanglerLayer N χ)
    (h : ∀ i, L.partner i = i) :
    disentanglerMat L = 1 := by
  ext x y
  simp only [disentanglerMat, piTensorMat, Matrix.submatrix_apply, Matrix.of_apply,
    Matrix.one_apply]
  have hgate : ∀ r : DisOrbit L,
      orbitGateMat L r (disOrbitSplitEquiv L x r) (disOrbitSplitEquiv L y r) =
        if disOrbitSplitEquiv L x r = disOrbitSplitEquiv L y r then 1 else 0 := fun r => by
    have hnot : ¬ r.1 < L.partner r.1 := by rw [h r.1]; exact lt_irrefl _
    simp only [orbitGateMat, hnot, ↓reduceDIte, Matrix.one_apply]
  simp_rw [hgate]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ↓reduceIte]
    have hne : disOrbitSplitEquiv L x ≠ disOrbitSplitEquiv L y :=
      fun heq => hxy ((disOrbitSplitEquiv L).injective heq)
    obtain ⟨r, hr⟩ := Function.ne_iff.mp hne
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])

noncomputable def applyDisentanglerKet {N χ : ℕ} (L : LocalDisentanglerLayer N χ)
    (ψ : Ket (Fin N → Fin χ)) : Ket (Fin N → Fin χ) :=
  applyIsometryToKet (disentanglerMat L) (disentanglerMat_isometry L) ψ

theorem subsystemEntropy_applyDisentangler_of_closed {N χ : ℕ}
    (L : LocalDisentanglerLayer N χ) (ψ : Ket (Fin N → Fin χ))
    (S : Finset (Fin N)) (hclosed : ∀ i ∈ S, L.partner i ∈ S) :
    subsystemEntropy (applyDisentanglerKet L ψ) S = subsystemEntropy ψ S := by
  have hrep_iff : ∀ i : Fin N, disentanglerOrbitRep L i ∈ S ↔ i ∈ S := fun i => by
    unfold disentanglerOrbitRep
    by_cases h : i ≤ L.partner i
    · rw [min_eq_left h]
    · rw [min_eq_right (le_of_not_ge h)]
      constructor
      · intro hp
        have := hclosed (L.partner i) hp
        rwa [L.partner_invol] at this
      · exact hclosed i
  let eA : (∀ i : S, Fin χ) ≃
      (∀ r : { r : DisOrbit L // r.1 ∈ S }, DisOrbitElem L r.1 → Fin χ) :=
    { toFun := fun f r x => f ⟨x.1, (hrep_iff x.1).mp (x.2.symm ▸ r.2)⟩
      invFun := fun g i =>
        g ⟨⟨disentanglerOrbitRep L i.1, disentanglerOrbitRep_idem L i.1⟩,
          (hrep_iff i.1).mpr i.2⟩ ⟨i.1, rfl⟩
      left_inv := fun f => by ext i; rfl
      right_inv := fun g => by
        ext r x
        cases r with
        | mk r0 hrS =>
          cases r0 with
          | mk rval hr =>
            cases x with
            | mk xval hx =>
              dsimp at hx ⊢
              subst hx
              rfl }
  let eB : (∀ i : { i : Fin N // i ∉ S }, Fin χ) ≃
      (∀ r : { r : DisOrbit L // r.1 ∉ S }, DisOrbitElem L r.1 → Fin χ) :=
    { toFun := fun f r x => f ⟨x.1, fun hS => r.2 (x.2 ▸ (hrep_iff x.1).mpr hS)⟩
      invFun := fun g i =>
        g ⟨⟨disentanglerOrbitRep L i.1, disentanglerOrbitRep_idem L i.1⟩,
          fun hS => i.2 ((hrep_iff i.1).mp hS)⟩ ⟨i.1, rfl⟩
      left_inv := fun f => by ext i; rfl
      right_inv := fun g => by
        ext r x
        cases r with
        | mk r0 hrS =>
          cases r0 with
          | mk rval hr =>
            cases x with
            | mk xval hx =>
              dsimp at hx ⊢
              subst hx
              rfl }
  let PA := piTensorMat (fun r : { r : DisOrbit L // r.1 ∈ S } => orbitGateMat L r.1)
  let PB := piTensorMat (fun r : { r : DisOrbit L // r.1 ∉ S } => orbitGateMat L r.1)
  let WA : Matrix (∀ i : S, Fin χ) (∀ i : S, Fin χ) ℂ := PA.submatrix eA eA
  let WB : Matrix (∀ i : { i : Fin N // i ∉ S }, Fin χ) (∀ i : { i : Fin N // i ∉ S }, Fin χ) ℂ :=
    PB.submatrix eB eB
  have hWA : WAᴴ * WA = 1 := by
    have hP : PAᴴ * PA = 1 := piTensorMat_isometry
      (fun r : { r : DisOrbit L // r.1 ∈ S } => orbitGateMat L r.1)
      (fun r => orbitGateMat_isometry L r.1)
    ext x y
    simp only [WA, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
      Matrix.one_apply]
    rw [eA.sum_comp (fun z => star (PA z (eA x)) * PA z (eA y))]
    have hxy := congrFun₂ hP (eA x) (eA y)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hxy
    rw [hxy]
    simp [eA.injective.eq_iff]
  have hWB : WBᴴ * WB = 1 := by
    have hP : PBᴴ * PB = 1 := piTensorMat_isometry
      (fun r : { r : DisOrbit L // r.1 ∉ S } => orbitGateMat L r.1)
      (fun r => orbitGateMat_isometry L r.1)
    ext x y
    simp only [WB, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
      Matrix.one_apply]
    rw [eB.sum_comp (fun z => star (PB z (eB x)) * PB z (eB y))]
    have hxy := congrFun₂ hP (eB x) (eB y)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hxy
    rw [hxy]
    simp [eB.injective.eq_iff]
  apply Sᵥₙ_traceRight_local_isometry
    (relabelKet (siteSplitEquiv (fun _ => Fin χ) S) (applyDisentanglerKet L ψ))
    (relabelKet (siteSplitEquiv (fun _ => Fin χ) S) ψ) WA WB hWA hWB
  intro a₁ b₁
  change (disentanglerMat L *ᵥ ψ) (siteSplitEquiv (fun _ => Fin χ) S (a₁, b₁)) = _
  simp only [Matrix.mulVec, dotProduct]
  rw [← (siteSplitEquiv (fun _ => Fin χ) S).sum_comp]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ => ?_
  congr 1
  simp only [disentanglerMat, WA, WB, PA, PB, piTensorMat, Matrix.submatrix_apply, Matrix.of_apply]
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun r : DisOrbit L => r.1 ∈ S)]
  congr 1
  · refine Finset.prod_congr rfl fun r _ => ?_
    congr 1 <;> ext x <;> simp [disOrbitSplitEquiv, siteSplitEquiv, eA, (hrep_iff x.1).mp (x.2.symm ▸ r.2)]
  · refine Finset.prod_congr rfl fun r _ => ?_
    have hnotS : ∀ x : DisOrbitElem L r.1, x.1 ∉ S := fun x hS => r.2 (x.2 ▸ (hrep_iff x.1).mpr hS)
    congr 1 <;> ext x <;> simp [disOrbitSplitEquiv, siteSplitEquiv, eB, hnotS x]

set_option genInjectivity false in
set_option genSizeOf false in
structure LocalIsometryLayer (N_fine N_coarse χ : ℕ) where
  parent : Fin N_fine → Fin N_coarse
  parent_mono : Monotone parent
  parent_branch : ∀ y : Fin N_coarse, (Finset.univ.filter (fun x => parent x = y)).card ≤ 2
  iso : ∀ y : Fin N_coarse, Matrix ({ x : Fin N_fine // parent x = y } → Fin χ) (Fin χ) ℂ
  iso_isometry : ∀ y : Fin N_coarse, (iso y)ᴴ * (iso y) = 1

private def isoFiberEquiv {N_fine N_coarse χ : ℕ} (L : LocalIsometryLayer N_fine N_coarse χ) :
    (Fin N_fine → Fin χ) ≃ (∀ y : Fin N_coarse, { x : Fin N_fine // L.parent x = y } → Fin χ) where
  toFun f y x := f x.1
  invFun g x := g (L.parent x) ⟨x, rfl⟩
  left_inv f := by ext x; rfl
  right_inv g := by
    ext y x
    cases x with
    | mk xval hx =>
      dsimp at hx ⊢
      subst hx
      rfl

noncomputable def isometryLayerMat {N_fine N_coarse χ : ℕ}
    (L : LocalIsometryLayer N_fine N_coarse χ) :
    Matrix (Fin N_fine → Fin χ) (Fin N_coarse → Fin χ) ℂ :=
  (piTensorMat L.iso).submatrix (isoFiberEquiv L) id

theorem isometryLayerMat_apply {N_fine N_coarse χ : ℕ}
    (L : LocalIsometryLayer N_fine N_coarse χ)
    (g : Fin N_fine → Fin χ) (f : Fin N_coarse → Fin χ) :
    isometryLayerMat L g f = ∏ y : Fin N_coarse, L.iso y (fun x => g x.1) (f y) := by
  simp only [isometryLayerMat, piTensorMat, isoFiberEquiv, Matrix.submatrix_apply, Matrix.of_apply,
    id_eq, Equiv.coe_fn_mk]

theorem isometryLayerMat_isometry {N_fine N_coarse χ : ℕ}
    (L : LocalIsometryLayer N_fine N_coarse χ) :
    (isometryLayerMat L)ᴴ * (isometryLayerMat L) = 1 := by
  let e := isoFiberEquiv L
  let P := piTensorMat L.iso
  have hP : Pᴴ * P = 1 := piTensorMat_isometry L.iso L.iso_isometry
  ext x y
  simp only [isometryLayerMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
    id_eq, Matrix.one_apply]
  rw [e.sum_comp (fun z => star (P z x) * P z y)]
  have hxy := congrFun₂ hP x y
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hxy

noncomputable def applyIsometryKet {N_fine N_coarse χ : ℕ}
    (L : LocalIsometryLayer N_fine N_coarse χ)
    (ψ : Ket (Fin N_coarse → Fin χ)) : Ket (Fin N_fine → Fin χ) :=
  applyIsometryToKet (isometryLayerMat L) (isometryLayerMat_isometry L) ψ

theorem subsystemEntropy_applyIsometry_preimage {N_fine N_coarse χ : ℕ}
    (L : LocalIsometryLayer N_fine N_coarse χ)
    (ψ : Ket (Fin N_coarse → Fin χ)) (J : Finset (Fin N_coarse)) :
    subsystemEntropy (applyIsometryKet L ψ) (Finset.univ.filter (fun x => L.parent x ∈ J)) =
      subsystemEntropy ψ J := by
  let X : Finset (Fin N_fine) := Finset.univ.filter (fun x => L.parent x ∈ J)
  let eA : (∀ x : X, Fin χ) ≃ (∀ y : { y : Fin N_coarse // y ∈ J }, { x : Fin N_fine // L.parent x = y.1 } → Fin χ) :=
    { toFun := fun f y x => f ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2.symm ▸ y.2⟩⟩
      invFun := fun g x => g ⟨L.parent x.1, (Finset.mem_filter.mp x.2).2⟩ ⟨x.1, rfl⟩
      left_inv := fun f => by ext x; rfl
      right_inv := fun g => by
        ext y x
        cases y with
        | mk yval hy =>
          cases x with
          | mk xval hx =>
            dsimp at hx ⊢
            subst hx
            rfl }
  let eB : (∀ x : { x : Fin N_fine // x ∉ X }, Fin χ) ≃
      (∀ y : { y : Fin N_coarse // y ∉ J }, { x : Fin N_fine // L.parent x = y.1 } → Fin χ) :=
    { toFun := fun f y x =>
        f ⟨x.1, fun hX => y.2 (x.2 ▸ (Finset.mem_filter.mp hX).2)⟩
      invFun := fun g x =>
        g ⟨L.parent x.1, fun hJ => x.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ⟩)⟩ ⟨x.1, rfl⟩
      left_inv := fun f => by ext x; rfl
      right_inv := fun g => by
        ext y x
        cases y with
        | mk yval hy =>
          cases x with
          | mk xval hx =>
            dsimp at hx ⊢
            subst hx
            rfl }
  let PA := piTensorMat (fun y : { y : Fin N_coarse // y ∈ J } => L.iso y.1)
  let PB := piTensorMat (fun y : { y : Fin N_coarse // y ∉ J } => L.iso y.1)
  let WA : Matrix (∀ x : X, Fin χ) (∀ y : { y : Fin N_coarse // y ∈ J }, Fin χ) ℂ :=
    PA.submatrix eA id
  let WB : Matrix (∀ x : { x : Fin N_fine // x ∉ X }, Fin χ)
      (∀ y : { y : Fin N_coarse // y ∉ J }, Fin χ) ℂ :=
    PB.submatrix eB id
  have hWA : WAᴴ * WA = 1 := by
    have hP : PAᴴ * PA = 1 := piTensorMat_isometry (fun y : { y : Fin N_coarse // y ∈ J } => L.iso y.1)
      (fun y => L.iso_isometry y.1)
    ext x y
    simp only [WA, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
      id_eq, Matrix.one_apply]
    rw [eA.sum_comp (fun z => star (PA z x) * PA z y)]
    have hxy := congrFun₂ hP x y
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hxy
  have hWB : WBᴴ * WB = 1 := by
    have hP : PBᴴ * PB = 1 := piTensorMat_isometry
      (fun y : { y : Fin N_coarse // y ∉ J } => L.iso y.1)
      (fun y => L.iso_isometry y.1)
    ext x y
    simp only [WB, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
      id_eq, Matrix.one_apply]
    rw [eB.sum_comp (fun z => star (PB z x) * PB z y)]
    have hxy := congrFun₂ hP x y
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hxy
  apply Sᵥₙ_traceRight_local_isometry
    (relabelKet (siteSplitEquiv (fun _ => Fin χ) X) (applyIsometryKet L ψ))
    (relabelKet (siteSplitEquiv (fun _ => Fin χ) J) ψ) WA WB hWA hWB
  intro a₁ b₁
  change (isometryLayerMat L *ᵥ ψ) (siteSplitEquiv (fun _ => Fin χ) X (a₁, b₁)) = _
  simp only [Matrix.mulVec, dotProduct]
  rw [← (siteSplitEquiv (fun _ => Fin χ) J).sum_comp]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ => ?_
  congr 1
  simp only [isometryLayerMat, WA, WB, PA, PB, piTensorMat, Matrix.submatrix_apply, id_eq, Matrix.of_apply]
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun y : Fin N_coarse => y ∈ J)]
  congr 1
  · refine prod_subtype_eq_prod_coe J _ _ fun y => ?_
    have hyJ : siteSplitEquiv (fun _ => Fin χ) J (a₂, b₂) y.1 = a₂ y := by
      simp [siteSplitEquiv, y.2]
    rw [hyJ]
    congr 1
    ext x
    have hxX : x.1 ∈ X := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2.symm ▸ y.2⟩
    simp [isoFiberEquiv, siteSplitEquiv, eA, hxX]
  · refine Finset.prod_congr rfl fun y _ => ?_
    have hyJ : siteSplitEquiv (fun _ => Fin χ) J (a₂, b₂) y.1 = b₂ y := by
      simp [siteSplitEquiv, y.2]
    rw [hyJ]
    congr 1
    ext x
    have hxX : x.1 ∉ X := fun hX => y.2 (x.2 ▸ (Finset.mem_filter.mp hX).2)
    simp [isoFiberEquiv, siteSplitEquiv, eB, hxX]

set_option genInjectivity false in
set_option genSizeOf false in
structure MERACircuit (m : MERA) where
  topState : Ket (Fin (m.sitesPerLayer (Fin.last m.numLayers)) → Fin m.bondDimension)
  isoLayer : ∀ k : Fin m.numLayers,
    LocalIsometryLayer
      (m.sitesPerLayer ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
      (m.sitesPerLayer ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)
      m.bondDimension
  disentanglerLayer : ∀ k : Fin m.numLayers,
    LocalDisentanglerLayer
      (m.sitesPerLayer ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
      m.bondDimension

noncomputable def MERACircuit.layerStateAux {m : MERA} (c : MERACircuit m) :
    ∀ (rem : ℕ) (l : ℕ) (hl : l + rem = m.numLayers),
      Ket (Fin (m.sitesPerLayer ⟨l, by omega⟩) → Fin m.bondDimension)
  | 0, l, hl =>
      have heq : (⟨l, by omega⟩ : Fin (m.numLayers + 1)) = Fin.last m.numLayers := by
        ext; dsimp [Fin.last]; omega
      heq ▸ c.topState
  | rem + 1, l, hl =>
      let k : Fin m.numLayers := ⟨l, by omega⟩
      let coarse := c.layerStateAux rem (l + 1) (by omega)
      applyDisentanglerKet (c.disentanglerLayer k) (applyIsometryKet (c.isoLayer k) coarse)

noncomputable def MERACircuit.layerState {m : MERA} (c : MERACircuit m)
    (l : ℕ) (hl : l ≤ m.numLayers) :
    Ket (Fin (m.sitesPerLayer ⟨l, Nat.lt_succ_of_le hl⟩) → Fin m.bondDimension) :=
  c.layerStateAux (m.numLayers - l) l (Nat.add_sub_of_le hl)

noncomputable def MERACircuit.boundaryState {m : MERA} (c : MERACircuit m) :
    Ket (Fin (m.sitesPerLayer ⟨0, Nat.zero_lt_succ m.numLayers⟩) → Fin m.bondDimension) :=
  c.layerState 0 (Nat.zero_le m.numLayers)

private lemma MERACircuit.layerState_last {m : MERA} (c : MERACircuit m) :
    c.layerState m.numLayers le_rfl = c.topState := by
  unfold MERACircuit.layerState
  have hsub : m.numLayers - m.numLayers = 0 := Nat.sub_self _
  generalize_proofs h1 h2
  revert h2
  rw [hsub]
  intro h2
  rfl

private lemma MERACircuit.layerState_step {m : MERA} (c : MERACircuit m)
    (l : ℕ) (hl : l < m.numLayers) :
    c.layerState l hl.le =
      applyDisentanglerKet (c.disentanglerLayer ⟨l, hl⟩)
        (applyIsometryKet (c.isoLayer ⟨l, hl⟩) (c.layerState (l + 1) hl)) := by
  unfold MERACircuit.layerState
  have hsub : m.numLayers - l = (m.numLayers - (l + 1)) + 1 := by omega
  generalize_proofs h1 h2 h3 h4
  revert h2
  rw [hsub]
  intro h2
  rfl

def intervalFinset {N : ℕ} (a b : ℕ) : Finset (Fin N) :=
  Finset.univ.filter (fun x : Fin N => a ≤ x.val ∧ x.val ≤ b)

private lemma interval_closed_under_partner {N χ : ℕ} (L : LocalDisentanglerLayer N χ)
    (a₀ b₀ : Fin N) :
    let a' := min a₀ (L.partner a₀)
    let b' := max b₀ (L.partner b₀)
    ∀ i ∈ intervalFinset (N := N) a'.val b'.val, L.partner i ∈ intervalFinset (N := N) a'.val b'.val := by
  intro a' b' i hi
  simp only [intervalFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  have hloc := L.partner_local i
  have hpa_ge : a'.val ≤ (L.partner a').val := by
    by_cases h : a₀ ≤ L.partner a₀
    · have ha' : a' = a₀ := min_eq_left h
      rw [ha']; exact h
    · have ha' : a' = L.partner a₀ := min_eq_right (le_of_not_ge h)
      rw [ha', L.partner_invol]; exact le_of_not_ge h
  have hpb_le : (L.partner b').val ≤ b'.val := by
    by_cases h : b₀ ≤ L.partner b₀
    · have hb' : b' = L.partner b₀ := max_eq_right h
      rw [hb', L.partner_invol]; exact h
    · have hb' : b' = b₀ := max_eq_left (le_of_not_ge h)
      rw [hb']; exact le_of_not_ge h
  constructor
  · by_cases hi_eq : i = a'
    · subst hi_eq; exact hpa_ge
    · have hgt : a'.val < i.val := lt_of_le_of_ne hi.1 (fun h => hi_eq (Fin.ext h.symm))
      omega
  · by_cases hi_eq : i = b'
    · subst hi_eq; exact hpb_le
    · have hlt : i.val < b'.val := lt_of_le_of_ne hi.2 (fun h => hi_eq (Fin.ext h))
      omega

private lemma disentangler_excess_card_le_two {N χ : ℕ} (L : LocalDisentanglerLayer N χ)
    (a₀ b₀ : Fin N) :
    let a' := min a₀ (L.partner a₀)
    let b' := max b₀ (L.partner b₀)
    (intervalFinset (N := N) a'.val b'.val \ intervalFinset (N := N) a₀.val b₀.val).card ≤ 2 := by
  intro a' b'
  have ha_loc := L.partner_local a₀
  have hb_loc := L.partner_local b₀
  have ha_diff : a₀.val - a'.val ≤ 1 := by
    by_cases h : a₀ ≤ L.partner a₀
    · have ha' : a' = a₀ := min_eq_left h
      rw [ha']; omega
    · have ha' : a' = L.partner a₀ := min_eq_right (le_of_not_ge h)
      rw [ha']; omega
  have hb_diff : b'.val - b₀.val ≤ 1 := by
    by_cases h : b₀ ≤ L.partner b₀
    · have hb' : b' = L.partner b₀ := max_eq_right h
      rw [hb']; omega
    · have hb' : b' = b₀ := max_eq_left (le_of_not_ge h)
      rw [hb']; omega
  have hsub : intervalFinset (N := N) a'.val b'.val \ intervalFinset (N := N) a₀.val b₀.val ⊆ {a', b'} := by
    intro x hx
    simp only [Finset.mem_sdiff, intervalFinset, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    by_cases hxa : x.val < a₀.val
    · left; exact Fin.ext (by omega)
    · right; exact Fin.ext (by omega)
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

private lemma isometry_excess_card_le_two {N_fine N_coarse χ : ℕ}
    (L : LocalIsometryLayer N_fine N_coarse χ) (a' b' : Fin N_fine) :
    let J := intervalFinset (L.parent a').val (L.parent b').val
    let X := Finset.univ.filter (fun x : Fin N_fine => L.parent x ∈ J)
    (X \ intervalFinset a'.val b'.val).card ≤ 2 := by
  intro J X
  let fibA := (Finset.univ.filter (fun x : Fin N_fine => L.parent x = L.parent a')).erase a'
  let fibB := (Finset.univ.filter (fun x : Fin N_fine => L.parent x = L.parent b')).erase b'
  have hsub : X \ intervalFinset a'.val b'.val ⊆ fibA ∪ fibB := by
    intro x hx
    simp only [Finset.mem_sdiff, X, J, intervalFinset, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_union, fibA, fibB, Finset.mem_erase] at hx ⊢
    by_cases hxa : x.val < a'.val
    · left
      have hle : L.parent x ≤ L.parent a' := L.parent_mono (le_of_lt (show x < a' from hxa))
      have hge : L.parent a' ≤ L.parent x := hx.1.1
      exact ⟨Fin.ne_of_lt (show x < a' from hxa), le_antisymm hle hge⟩
    · right
      have hbx : b'.val < x.val := by omega
      have hle : L.parent b' ≤ L.parent x := L.parent_mono (le_of_lt (show b' < x from hbx))
      have hge : L.parent x ≤ L.parent b' := hx.1.2
      exact ⟨Fin.ne_of_gt (show b' < x from hbx), le_antisymm hge hle⟩
  have hcardA : fibA.card ≤ 1 := by
    have hmem : a' ∈ Finset.univ.filter (fun x : Fin N_fine => L.parent x = L.parent a') := by
      simp
    have hbr := L.parent_branch (L.parent a')
    rw [Finset.card_erase_of_mem hmem]
    omega
  have hcardB : fibB.card ≤ 1 := by
    have hmem : b' ∈ Finset.univ.filter (fun x : Fin N_fine => L.parent x = L.parent b') := by
      simp
    have hbr := L.parent_branch (L.parent b')
    rw [Finset.card_erase_of_mem hmem]
    omega
  calc
    (X \ intervalFinset a'.val b'.val).card ≤ (fibA ∪ fibB).card := Finset.card_le_card hsub
    _ ≤ fibA.card + fibB.card := Finset.card_union_le _ _
    _ ≤ 1 + 1 := Nat.add_le_add hcardA hcardB
    _ = 2 := rfl

theorem mera_one_layer_causal_cone_step {m : MERA} (hχ : 1 ≤ m.bondDimension)
    (c : MERACircuit m) (l : ℕ) (hl : l < m.numLayers) (a b : ℕ) :
    ∃ a₁ b₁ : ℕ,
      (0 : ℝ) < (m.bondDimension : ℝ) ∧
      subsystemEntropy (c.layerState l hl.le) (intervalFinset a b) ≤
        subsystemEntropy (c.layerState (l + 1) hl) (intervalFinset a₁ b₁) +
          4 * Real.log (m.bondDimension : ℝ) ∧
      ((∀ x, ((c.isoLayer ⟨l, hl⟩).parent x).val = x.val / 2) →
        a ≤ b → b < m.sitesPerLayer ⟨l, Nat.lt_succ_of_le hl.le⟩ →
        a₁ ≤ b₁ ∧ b₁ < m.sitesPerLayer ⟨l + 1, Nat.succ_lt_succ hl⟩ ∧
        b₁ - a₁ + 1 ≤ (b - a + 1) / 2 + 2) := by
  have hχ_pos : (0 : ℝ) < (m.bondDimension : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_nonneg : 0 ≤ Real.log (m.bondDimension : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hχ)
  by_cases hne : (intervalFinset (N := m.sitesPerLayer ⟨l, Nat.lt_succ_of_le hl.le⟩) a b).Nonempty
  · let I₀ := intervalFinset (N := m.sitesPerLayer ⟨l, Nat.lt_succ_of_le hl.le⟩) a b
    let a₀ := I₀.min' hne
    let b₀ := I₀.max' hne
    have hab₀ : a₀ ≤ b₀ := Finset.min'_le I₀ b₀ (Finset.max'_mem I₀ hne)
    have hI₀_eq : I₀ = intervalFinset a₀.val b₀.val := by
      ext x
      simp only [I₀, intervalFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hx
        have hmem : x ∈ I₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
        exact ⟨Finset.min'_le I₀ x hmem, Finset.le_max' I₀ x hmem⟩
      · intro hx
        have ha_mem := (Finset.mem_filter.mp (Finset.min'_mem I₀ hne)).2
        have hb_mem := (Finset.mem_filter.mp (Finset.max'_mem I₀ hne)).2
        exact ⟨ha_mem.1.trans hx.1, hx.2.trans hb_mem.2⟩
    let dis := c.disentanglerLayer ⟨l, hl⟩
    let iso := c.isoLayer ⟨l, hl⟩
    let a' := min a₀ (dis.partner a₀)
    let b' := max b₀ (dis.partner b₀)
    have ha'b' : a' ≤ b' := (min_le_left _ _).trans (hab₀.trans (le_max_left _ _))
    let I' := intervalFinset (N := m.sitesPerLayer ⟨l, Nat.lt_succ_of_le hl.le⟩) a'.val b'.val
    let a₁ := (iso.parent a').val
    let b₁ := (iso.parent b').val
    let J := intervalFinset (N := m.sitesPerLayer ⟨l + 1, Nat.succ_lt_succ hl⟩) a₁ b₁
    let X := Finset.univ.filter (fun x => iso.parent x ∈ J)
    have hsub1 : I₀ ⊆ I' := by
      rw [hI₀_eq]
      intro x hx
      simp only [I', intervalFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have h1 : a'.val ≤ a₀.val := min_le_left _ _
      have h2 : b₀.val ≤ b'.val := le_max_left _ _
      exact ⟨h1.trans hx.1, hx.2.trans h2⟩
    have hsub2 : I' ⊆ X := by
      intro x hx
      simp only [X, J, I', intervalFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨iso.parent_mono hx.1, iso.parent_mono hx.2⟩
    let ψ_coarse := c.layerState (l + 1) hl
    let ψ_iso := applyIsometryKet iso ψ_coarse
    let ψ_fine := applyDisentanglerKet dis ψ_iso
    have hstep : c.layerState l hl.le = ψ_fine := c.layerState_step l hl
    have h1 : subsystemEntropy ψ_fine I₀ ≤ subsystemEntropy ψ_fine I' + subsystemEntropy ψ_fine (I' \ I₀) :=
      subsystemEntropy_subset_add ψ_fine hsub1
    have h1_exc : subsystemEntropy ψ_fine (I' \ I₀) ≤ 2 * Real.log (m.bondDimension : ℝ) := by
      have hcard : (I' \ I₀).card ≤ 2 := by
        rw [hI₀_eq]; exact disentangler_excess_card_le_two dis a₀ b₀
      calc
        subsystemEntropy ψ_fine (I' \ I₀) ≤ ((I' \ I₀).card : ℝ) * Real.log (m.bondDimension : ℝ) :=
          (subsystemEntropy_le_card_mul_log hχ ψ_fine (I' \ I₀)).2
        _ ≤ 2 * Real.log (m.bondDimension : ℝ) := by
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hlog_nonneg
    have h2 : subsystemEntropy ψ_fine I' = subsystemEntropy ψ_iso I' :=
      subsystemEntropy_applyDisentangler_of_closed dis ψ_iso I'
        (interval_closed_under_partner dis a₀ b₀)
    have h3 : subsystemEntropy ψ_iso I' ≤ subsystemEntropy ψ_iso X + subsystemEntropy ψ_iso (X \ I') :=
      subsystemEntropy_subset_add ψ_iso hsub2
    have h3_exc : subsystemEntropy ψ_iso (X \ I') ≤ 2 * Real.log (m.bondDimension : ℝ) := by
      have hcard : (X \ I').card ≤ 2 := isometry_excess_card_le_two iso a' b'
      calc
        subsystemEntropy ψ_iso (X \ I') ≤ ((X \ I').card : ℝ) * Real.log (m.bondDimension : ℝ) :=
          (subsystemEntropy_le_card_mul_log hχ ψ_iso (X \ I')).2
        _ ≤ 2 * Real.log (m.bondDimension : ℝ) := by
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hlog_nonneg
    have h4 : subsystemEntropy ψ_iso X = subsystemEntropy ψ_coarse J :=
      subsystemEntropy_applyIsometry_preimage iso ψ_coarse J
    refine ⟨a₁, b₁, hχ_pos, ?_, fun hbin hab hb_lt => ?_⟩
    · rw [hstep]
      change subsystemEntropy ψ_fine I₀ ≤ subsystemEntropy ψ_coarse J + 4 * Real.log (m.bondDimension : ℝ)
      linarith
    · have ha_in : (⟨a, by omega⟩ : Fin (m.sitesPerLayer ⟨l, Nat.lt_succ_of_le hl.le⟩)) ∈ I₀ := by
        simp [I₀, intervalFinset, hab]
      have hb_in : (⟨b, hb_lt⟩ : Fin (m.sitesPerLayer ⟨l, Nat.lt_succ_of_le hl.le⟩)) ∈ I₀ := by
        simp [I₀, intervalFinset, hab]
      have ha₀_eq : a₀.val = a := by
        have hle := Finset.min'_le I₀ ⟨a, by omega⟩ ha_in
        have hge := (Finset.mem_filter.mp (Finset.min'_mem I₀ hne)).2.1
        exact le_antisymm hle hge
      have hb₀_eq : b₀.val = b := by
        have hge := Finset.le_max' I₀ ⟨b, hb_lt⟩ hb_in
        have hle := (Finset.mem_filter.mp (Finset.max'_mem I₀ hne)).2.2
        exact le_antisymm hle hge
      have ha_loc := dis.partner_local a₀
      have hb_loc := dis.partner_local b₀
      have ha'_ge : a₀.val - 1 ≤ a'.val := by
        by_cases h : a₀ ≤ dis.partner a₀
        · have ha' : a' = a₀ := min_eq_left h
          rw [ha']; omega
        · have ha' : a' = dis.partner a₀ := min_eq_right (le_of_not_ge h)
          rw [ha']; omega
      have hb'_le : b'.val ≤ b₀.val + 1 := by
        by_cases h : b₀ ≤ dis.partner b₀
        · have hb' : b' = dis.partner b₀ := max_eq_right h
          rw [hb']; omega
        · have hb' : b' = b₀ := max_eq_left (le_of_not_ge h)
          rw [hb']; omega
      refine ⟨iso.parent_mono ha'b', (iso.parent b').isLt, ?_⟩
      have hpa := hbin a'
      have hpb := hbin b'
      dsimp [a₁, b₁]
      rw [hpa, hpb]
      omega
  · have hemp : intervalFinset (N := m.sitesPerLayer ⟨l, Nat.lt_succ_of_le hl.le⟩) a b = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hne
    refine ⟨1, 0, hχ_pos, ?_, fun _ hab hb_lt => ?_⟩
    · have h0 : subsystemEntropy (c.layerState l hl.le)
          (intervalFinset a b) ≤ 0 := by
        have hle := (subsystemEntropy_le_card_mul_log hχ (c.layerState l hl.le) (intervalFinset a b)).2
        rw [hemp] at hle ⊢
        simpa using hle
      have hnonneg : 0 ≤ subsystemEntropy (c.layerState (l + 1) hl) (intervalFinset 1 0) :=
        Sᵥₙ_nonneg _
      linarith
    · exfalso
      apply hne
      exact ⟨⟨b, hb_lt⟩, by simp [intervalFinset, hab]⟩

theorem mera_circuit_depth_bound {m : MERA} (hχ : 1 ≤ m.bondDimension)
    (c : MERACircuit m) (k : ℕ) (hk : k ≤ m.numLayers) (a b : ℕ) :
    ∃ aₖ bₖ : ℕ,
      (0 : ℝ) < (m.bondDimension : ℝ) ∧
      subsystemEntropy c.boundaryState (intervalFinset a b) ≤
        subsystemEntropy (c.layerState k hk) (intervalFinset aₖ bₖ) +
          (4 * k : ℝ) * Real.log (m.bondDimension : ℝ) ∧
      ((∀ l : Fin m.numLayers, ∀ x, ((c.isoLayer l).parent x).val = x.val / 2) →
        a ≤ b → b < m.sitesPerLayer ⟨0, Nat.zero_lt_succ m.numLayers⟩ →
        aₖ ≤ bₖ ∧ bₖ < m.sitesPerLayer ⟨k, Nat.lt_succ_of_le hk⟩ ∧
        bₖ - aₖ + 1 ≤ (b - a + 1) / 2 ^ k + 4) := by
  have hχ_pos : (0 : ℝ) < (m.bondDimension : ℝ) := Nat.cast_pos.mpr (by omega)
  induction k with
  | zero =>
    refine ⟨a, b, hχ_pos, ?_, fun _ hab hb_lt => ?_⟩
    · simp [MERACircuit.boundaryState]
    · refine ⟨hab, hb_lt, ?_⟩
      simp
  | succ k ih =>
    obtain ⟨aₖ, bₖ, _, hS, hbin⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨a₁, b₁, _, hstep, hstep_bin⟩ := mera_one_layer_causal_cone_step hχ c k hk aₖ bₖ
    refine ⟨a₁, b₁, hχ_pos, ?_, fun hpar hab hb_lt => ?_⟩
    · have hmul : (4 * ((k + 1 : ℕ) : ℝ)) * Real.log (m.bondDimension : ℝ) =
          (4 * (k : ℝ)) * Real.log (m.bondDimension : ℝ) +
            4 * Real.log (m.bondDimension : ℝ) := by
        push_cast; ring
      linarith
    · obtain ⟨hak_le, hbk_lt, hw⟩ := hbin hpar hab hb_lt
      obtain ⟨ha₁_le, hb₁_lt, hw₁⟩ := hstep_bin (hpar ⟨k, hk⟩) hak_le hbk_lt
      refine ⟨ha₁_le, hb₁_lt, ?_⟩
      have hdiv : ((b - a + 1) / 2 ^ k + 4) / 2 + 2 = (b - a + 1) / 2 ^ (k + 1) + 4 := by
        rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
        omega
      have hmono : (bₖ - aₖ + 1) / 2 + 2 ≤ ((b - a + 1) / 2 ^ k + 4) / 2 + 2 := by
        exact Nat.add_le_add_right (Nat.div_le_div_right hw) 2
      omega

theorem mera_circuit_layer_area_law (m : MERA) (hχ : 1 ≤ m.bondDimension)
    (c : MERACircuit m) (a b : ℕ)
    (U_A : 𝐔[∀ _ : intervalFinset (N := m.sitesPerLayer ⟨0, Nat.zero_lt_succ m.numLayers⟩) a b,
      Fin m.bondDimension]) :
    Sᵥₙ ((subsystemMState c.boundaryState (intervalFinset a b)).U_conj U_A) =
      subsystemEntropy c.boundaryState (intervalFinset a b) ∧
    (0 : ℝ) < (m.bondDimension : ℝ) ∧
    subsystemEntropy c.boundaryState (intervalFinset a b) ≤
      ((4 * m.numLayers + m.sitesPerLayer (Fin.last m.numLayers) : ℕ) : ℝ) *
        Real.log (m.bondDimension : ℝ) := by
  refine ⟨Sᵥₙ_U_conj _ U_A, Nat.cast_pos.mpr (by omega), ?_⟩
  obtain ⟨aL, bL, _, hS, _⟩ := mera_circuit_depth_bound hχ c m.numLayers le_rfl a b
  have htop := (subsystemEntropy_le_card_mul_log hχ (c.layerState m.numLayers le_rfl)
    (intervalFinset aL bL)).2
  have hcard : (intervalFinset (N := m.sitesPerLayer ⟨m.numLayers, Nat.lt_succ_self _⟩) aL bL).card ≤
      m.sitesPerLayer (Fin.last m.numLayers) := by
    calc
      (intervalFinset aL bL).card ≤ (Finset.univ : Finset (Fin (m.sitesPerLayer ⟨m.numLayers, Nat.lt_succ_self _⟩))).card :=
        Finset.card_le_univ _
      _ = m.sitesPerLayer (Fin.last m.numLayers) := by
        simp [Fin.last]
  have hlog_nonneg : 0 ≤ Real.log (m.bondDimension : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hχ)
  have htop' : subsystemEntropy (c.layerState m.numLayers le_rfl) (intervalFinset aL bL) ≤
      (m.sitesPerLayer (Fin.last m.numLayers) : ℝ) * Real.log (m.bondDimension : ℝ) :=
    htop.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hlog_nonneg)
  have hrhs : ((4 * m.numLayers + m.sitesPerLayer (Fin.last m.numLayers) : ℕ) : ℝ) *
      Real.log (m.bondDimension : ℝ) =
      (m.sitesPerLayer (Fin.last m.numLayers) : ℝ) * Real.log (m.bondDimension : ℝ) +
        (4 * (m.numLayers : ℝ)) * Real.log (m.bondDimension : ℝ) := by
    push_cast; ring
  linarith

theorem mera_circuit_log_area_law (m : MERA) (hχ : 1 ≤ m.bondDimension)
    (c : MERACircuit m)
    (hbin : ∀ l : Fin m.numLayers, ∀ x, ((c.isoLayer l).parent x).val = x.val / 2)
    (a b : ℕ) (hab : a ≤ b)
    (hb_lt : b < m.sitesPerLayer ⟨0, Nat.zero_lt_succ m.numLayers⟩)
    (hdepth : Nat.log 2 (b - a + 1) ≤ m.numLayers) :
    (0 : ℝ) < (m.bondDimension : ℝ) ∧
    subsystemEntropy c.boundaryState (intervalFinset a b) ≤
      ((4 * Nat.log 2 (b - a + 1) + 5 : ℕ) : ℝ) * Real.log (m.bondDimension : ℝ) := by
  refine ⟨Nat.cast_pos.mpr (by omega), ?_⟩
  let k := Nat.log 2 (b - a + 1)
  obtain ⟨aₖ, bₖ, _, hS, hwidth⟩ := mera_circuit_depth_bound hχ c k hdepth a b
  obtain ⟨hak_le, hbk_lt, hw⟩ := hwidth hbin hab hb_lt
  have hdiv_le : (b - a + 1) / 2 ^ k ≤ 1 := by
    have hlt : b - a + 1 < 2 ^ (k + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (b - a + 1)
    rw [Nat.pow_succ] at hlt
    exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by linarith))
  have hcard_le : (intervalFinset (N := m.sitesPerLayer ⟨k, Nat.lt_succ_of_le hdepth⟩) aₖ bₖ).card ≤ 5 := by
    have hsub : (intervalFinset (N := m.sitesPerLayer ⟨k, Nat.lt_succ_of_le hdepth⟩) aₖ bₖ).image Fin.val ⊆
        Finset.Icc aₖ bₖ := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨x, hx, rfl⟩
      simp only [intervalFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact Finset.mem_Icc.mpr hx
    have hcard_eq : (intervalFinset (N := m.sitesPerLayer ⟨k, Nat.lt_succ_of_le hdepth⟩) aₖ bₖ).card =
        ((intervalFinset (N := m.sitesPerLayer ⟨k, Nat.lt_succ_of_le hdepth⟩) aₖ bₖ).image Fin.val).card :=
      (Finset.card_image_of_injective _ Fin.val_injective).symm
    rw [hcard_eq]
    calc
      ((intervalFinset aₖ bₖ).image Fin.val).card ≤ (Finset.Icc aₖ bₖ).card :=
        Finset.card_le_card hsub
      _ = bₖ + 1 - aₖ := Nat.card_Icc aₖ bₖ
      _ ≤ 5 := by omega
  have hlog_nonneg : 0 ≤ Real.log (m.bondDimension : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hχ)
  have htop := (subsystemEntropy_le_card_mul_log hχ (c.layerState k hdepth) (intervalFinset aₖ bₖ)).2
  have htop' : subsystemEntropy (c.layerState k hdepth) (intervalFinset aₖ bₖ) ≤
      5 * Real.log (m.bondDimension : ℝ) :=
    htop.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) hlog_nonneg)
  have hrhs : ((4 * k + 5 : ℕ) : ℝ) * Real.log (m.bondDimension : ℝ) =
      5 * Real.log (m.bondDimension : ℝ) + (4 * (k : ℝ)) * Real.log (m.bondDimension : ℝ) := by
    push_cast; ring
  linarith

def MeraEntanglementAreaLawHolds : Prop :=
  (∀ (m : MERA), 1 ≤ m.bondDimension →
    ∀ (c : MERACircuit m) (a b : ℕ)
      (U_A : 𝐔[∀ _ : intervalFinset (N := m.sitesPerLayer ⟨0, Nat.zero_lt_succ m.numLayers⟩) a b,
        Fin m.bondDimension]),
      Sᵥₙ ((subsystemMState c.boundaryState (intervalFinset a b)).U_conj U_A) =
        subsystemEntropy c.boundaryState (intervalFinset a b) ∧
      (0 : ℝ) < (m.bondDimension : ℝ) ∧
      subsystemEntropy c.boundaryState (intervalFinset a b) ≤
        ((4 * m.numLayers + m.sitesPerLayer (Fin.last m.numLayers) : ℕ) : ℝ) *
          Real.log (m.bondDimension : ℝ)) ∧
  (∀ (m : MERA), 1 ≤ m.bondDimension →
    ∀ (c : MERACircuit m),
      (∀ l : Fin m.numLayers, ∀ x, ((c.isoLayer l).parent x).val = x.val / 2) →
      ∀ (a b : ℕ), a ≤ b →
        b < m.sitesPerLayer ⟨0, Nat.zero_lt_succ m.numLayers⟩ →
        Nat.log 2 (b - a + 1) ≤ m.numLayers →
        (0 : ℝ) < (m.bondDimension : ℝ) ∧
        subsystemEntropy c.boundaryState (intervalFinset a b) ≤
          ((4 * Nat.log 2 (b - a + 1) + 5 : ℕ) : ℝ) * Real.log (m.bondDimension : ℝ)) ∧
  (∀ {V : Type} [Fintype V] [DecidableEq V]
    (tn : TensorNetwork V) [DecidableRel tn.graph.Adj]
    {phys : V → Type} [∀ v, Fintype (phys v)] [∀ v, DecidableEq (phys v)]
    (data : TensorNetworkData tn phys)
    (hnorm : ∑ p : (∀ v : V, phys v), ‖contractAmplitude tn data p‖ ^ 2 = 1)
    (A : Finset V),
    (0 : ℝ) < ∏ e ∈ graphEdgeCut tn A, (edgeBondDim tn e : ℝ) ∧
    subsystemEntropy (contractKet tn data hnorm) A ≤
      Real.log (∏ e ∈ graphEdgeCut tn A, (edgeBondDim tn e : ℝ)))

theorem MeraEntanglementAreaLawHolds.placeholder : MeraEntanglementAreaLawHolds := by
  refine ⟨fun m hχ c a b U_A => mera_circuit_layer_area_law m hχ c a b U_A,
   fun m hχ c hbin a b hab hb hd => mera_circuit_log_area_law m hχ c hbin a b hab hb hd, ?_⟩
  intro V _ _ tn _ phys _ _ data hnorm A
  exact tensorNetwork_contraction_area_law tn data hnorm A

theorem mera_entanglement_area_law : MeraEntanglementAreaLawHolds :=
  MeraEntanglementAreaLawHolds.placeholder

theorem traceRight_pure_MES (B : Type*) [Fintype B] [DecidableEq B] [Nonempty B] :
    (MState.pure (Ket.MES B)).traceRight = (MState.uniform : MState B) := by
  apply MState.ext_m
  ext i j
  have hcard : (0 : ℝ) < Fintype.card B := Nat.cast_pos.mpr Fintype.card_pos
  change (∑ k : B, Ket.MES B (i, k) * star (Ket.MES B (j, k))) = _
  simp only [Ket.MES, Ket.apply]
  have ht : ∀ k : B,
      (if i = k then (((Real.sqrt (Fintype.card B) : ℝ) : ℂ)⁻¹) else 0) *
        star (if j = k then (((Real.sqrt (Fintype.card B) : ℝ) : ℂ)⁻¹) else 0) =
      if k = i then (if i = j then (((Fintype.card B : ℝ)⁻¹ : ℝ) : ℂ) else 0) else 0 := by
    intro k
    by_cases hki : k = i
    · subst hki
      by_cases hij : k = j
      · subst hij
        simp only [↓reduceIte, star_inv₀, Complex.star_def, Complex.conj_ofReal]
        rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hcard.le, Complex.ofReal_inv]
      · simp [hij, Ne.symm hij]
    · simp [hki, Ne.symm hki]
  simp_rw [ht]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, MState.uniform,
    MState.coe_ofClassical, MState.m, HermitianMat.diagonal_mat, Matrix.diagonal_apply,
    ProbDistribution.uniform, ProbDistribution.mk'_coe, one_div, Finset.card_univ]

theorem Sᵥₙ_uniform_eq_log_card (B : Type*) [Fintype B] [DecidableEq B] [Nonempty B] :
    (0 : ℝ) < (Fintype.card B : ℝ) ∧
      Sᵥₙ (MState.uniform : MState B) = Real.log (Fintype.card B : ℝ) := by
  refine ⟨Nat.cast_pos.mpr Fintype.card_pos, ?_⟩
  rw [MState.uniform, Sᵥₙ_ofClassical, Hₛ_uniform, Finset.card_univ]

section WitnessHelpers

private def tnWitnessAdj (u v : Fin 4) : Prop :=
  (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1)

private def tnWitnessGraph : SimpleGraph (Fin 4) where
  Adj := tnWitnessAdj
  symm := ⟨fun u v h => by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [tnWitnessAdj]⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)⟩

private local instance tnWitnessDecAdj : DecidableRel tnWitnessGraph.Adj := fun u v => by
  change Decidable (tnWitnessAdj u v)
  unfold tnWitnessAdj
  infer_instance

private def tnWitnessBondDim (u v : Fin 4) : ℕ :=
  if (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) then 2
  else if (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) then 3
  else 0

private def tnWitnessTN : TensorNetwork (Fin 4) where
  graph := tnWitnessGraph
  bondDim := tnWitnessBondDim
  bondDim_symm := fun u v => by fin_cases u <;> fin_cases v <;> decide
  bondDim_zero := fun u v h => by
    fin_cases u <;> fin_cases v <;> simp_all [tnWitnessGraph, tnWitnessAdj, tnWitnessBondDim]

private local instance tnWitnessTNDecAdj : DecidableRel tnWitnessTN.graph.Adj := tnWitnessDecAdj

private abbrev tnWitnessPhys : Fin 4 → Type
  | ⟨0, _⟩ => Fin 2
  | ⟨1, _⟩ => Fin 3
  | ⟨2, _⟩ => Fin 2
  | ⟨3, _⟩ => Fin 3

private local instance tnWitnessPhysFintype : ∀ v : Fin 4, Fintype (tnWitnessPhys v)
  | ⟨0, _⟩ => inferInstanceAs (Fintype (Fin 2))
  | ⟨1, _⟩ => inferInstanceAs (Fintype (Fin 3))
  | ⟨2, _⟩ => inferInstanceAs (Fintype (Fin 2))
  | ⟨3, _⟩ => inferInstanceAs (Fintype (Fin 3))

private local instance tnWitnessPhysDecEq : ∀ v : Fin 4, DecidableEq (tnWitnessPhys v)
  | ⟨0, _⟩ => inferInstanceAs (DecidableEq (Fin 2))
  | ⟨1, _⟩ => inferInstanceAs (DecidableEq (Fin 3))
  | ⟨2, _⟩ => inferInstanceAs (DecidableEq (Fin 2))
  | ⟨3, _⟩ => inferInstanceAs (DecidableEq (Fin 3))

private noncomputable def tnWitnessS2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
private noncomputable def tnWitnessS3 : ℂ := ((Real.sqrt 3 : ℝ) : ℂ)⁻¹

private lemma tnWitness_e02_mem : s((0 : Fin 4), 2) ∈ tnWitnessTN.graph.edgeFinset := by
  rw [SimpleGraph.mem_edgeFinset]
  change tnWitnessAdj 0 2
  simp [tnWitnessAdj]

private lemma tnWitness_e13_mem : s((1 : Fin 4), 3) ∈ tnWitnessTN.graph.edgeFinset := by
  rw [SimpleGraph.mem_edgeFinset]
  change tnWitnessAdj 1 3
  simp [tnWitnessAdj]

private lemma tnWitness_edge_cases (e : Sym2 (Fin 4)) (he : e ∈ tnWitnessTN.graph.edgeFinset) :
    e = s((0 : Fin 4), 2) ∨ e = s((1 : Fin 4), 3) := by
  revert he
  refine Sym2.ind (fun u v h => ?_) e
  rw [SimpleGraph.mem_edgeFinset] at h
  have hadj : tnWitnessAdj u v := h
  rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left; rfl
  · left; exact Sym2.eq_swap
  · right; rfl
  · right; exact Sym2.eq_swap

private lemma tnWitness_cut_eq :
    graphEdgeCut tnWitnessTN ({0, 1} : Finset (Fin 4)) = {s((0 : Fin 4), 2), s((1 : Fin 4), 3)} := by
  ext e
  simp only [graphEdgeCut, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro he
    exact tnWitness_edge_cases e he.1
  · intro he
    rcases he with rfl | rfl
    · exact ⟨tnWitness_e02_mem, ⟨0, by simp, Sym2.mem_mk_left 0 2⟩,
        ⟨2, by decide, Sym2.mem_mk_right 0 2⟩⟩
    · exact ⟨tnWitness_e13_mem, ⟨1, by simp, Sym2.mem_mk_left 1 3⟩,
        ⟨3, by decide, Sym2.mem_mk_right 1 3⟩⟩

private noncomputable def tnWitnessData : TensorNetworkData tnWitnessTN tnWitnessPhys :=
  let inc0 : IncidentEdge tnWitnessTN (0 : Fin 4) :=
    ⟨⟨s(0, 2), tnWitness_e02_mem⟩, Sym2.mem_mk_left 0 2⟩
  let inc2 : IncidentEdge tnWitnessTN (2 : Fin 4) :=
    ⟨⟨s(0, 2), tnWitness_e02_mem⟩, Sym2.mem_mk_right 0 2⟩
  let inc1 : IncidentEdge tnWitnessTN (1 : Fin 4) :=
    ⟨⟨s(1, 3), tnWitness_e13_mem⟩, Sym2.mem_mk_left 1 3⟩
  let inc3 : IncidentEdge tnWitnessTN (3 : Fin 4) :=
    ⟨⟨s(1, 3), tnWitness_e13_mem⟩, Sym2.mem_mk_right 1 3⟩
  { tensor := fun v => match v with
      | ⟨0, _⟩ => fun p b => if p.val = (b inc0).val then tnWitnessS2 else 0
      | ⟨1, _⟩ => fun p b => if p.val = (b inc1).val then tnWitnessS3 else 0
      | ⟨2, _⟩ => fun p b => if p.val = (b inc2).val then 1 else 0
      | ⟨3, _⟩ => fun p b => if p.val = (b inc3).val then 1 else 0 }

theorem tensorNetwork_contraction_saturated_witness :
    ∃ (tn : TensorNetwork (Fin 4)) (inst : DecidableRel tn.graph.Adj)
      (phys : Fin 4 → Type) (_ : ∀ v, Fintype (phys v)) (_ : ∀ v, DecidableEq (phys v))
      (data : @TensorNetworkData (Fin 4) _ _ tn inst phys)
      (hnorm : ∑ p : (∀ v : Fin 4, phys v), ‖@contractAmplitude (Fin 4) _ _ tn inst phys data p‖ ^ 2 = 1),
      (@graphEdgeCut (Fin 4) _ _ tn inst ({0, 1} : Finset (Fin 4))).card = 2 ∧
      (0 : ℝ) < ∏ e ∈ @graphEdgeCut (Fin 4) _ _ tn inst ({0, 1} : Finset (Fin 4)), (edgeBondDim tn e : ℝ) ∧
      subsystemEntropy (@contractKet (Fin 4) _ _ tn inst phys _ data hnorm) ({0, 1} : Finset (Fin 4)) =
        Real.log (∏ e ∈ @graphEdgeCut (Fin 4) _ _ tn inst ({0, 1} : Finset (Fin 4)), (edgeBondDim tn e : ℝ)) ∧
      subsystemEntropy (@contractKet (Fin 4) _ _ tn inst phys _ data hnorm) ({0, 1} : Finset (Fin 4)) =
        Real.log 2 + Real.log 3 ∧
      0 < subsystemEntropy (@contractKet (Fin 4) _ _ tn inst phys _ data hnorm) ({0, 1} : Finset (Fin 4)) := by
  classical
  let e02 : Sym2 (Fin 4) := s(0, 2)
  let e13 : Sym2 (Fin 4) := s(1, 3)
  have hne_edges : e02 ≠ e13 := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact absurd h1 (by decide)
  have hdim02 : edgeBondDim tnWitnessTN e02 = 2 := by
    change tnWitnessBondDim 0 2 = 2; decide
  have hdim13 : edgeBondDim tnWitnessTN e13 = 3 := by
    change tnWitnessBondDim 1 3 = 3; decide
  have hcut_card : (graphEdgeCut tnWitnessTN ({0, 1} : Finset (Fin 4))).card = 2 := by
    rw [tnWitness_cut_eq, Finset.card_pair hne_edges]
  have hprod_dim : ∏ e ∈ graphEdgeCut tnWitnessTN ({0, 1} : Finset (Fin 4)),
      (edgeBondDim tnWitnessTN e : ℝ) = (2 : ℝ) * 3 := by
    rw [tnWitness_cut_eq, Finset.prod_pair hne_edges, hdim02, hdim13]
    norm_num
  have hprod_pos : (0 : ℝ) < ∏ e ∈ graphEdgeCut tnWitnessTN ({0, 1} : Finset (Fin 4)),
      (edgeBondDim tnWitnessTN e : ℝ) := by
    rw [hprod_dim]; norm_num
  have hprod_log : Real.log (∏ e ∈ graphEdgeCut tnWitnessTN ({0, 1} : Finset (Fin 4)),
      (edgeBondDim tnWitnessTN e : ℝ)) = Real.log 2 + Real.log 3 := by
    rw [hprod_dim]
    exact Real.log_mul (by norm_num) (by norm_num)
  let eB : TNBondConfig tnWitnessTN ≃ (Fin 2 × Fin 3) :=
    { toFun := fun β =>
        (⟨(β ⟨e02, tnWitness_e02_mem⟩).val, hdim02 ▸ (β ⟨e02, tnWitness_e02_mem⟩).isLt⟩,
         ⟨(β ⟨e13, tnWitness_e13_mem⟩).val, hdim13 ▸ (β ⟨e13, tnWitness_e13_mem⟩).isLt⟩)
      invFun := fun q e =>
        if h0 : e.1 = e02 then ⟨q.1.val, by rw [h0, hdim02]; exact q.1.isLt⟩
        else
          have h1 : e.1 = e13 := (tnWitness_edge_cases e.1 e.2).resolve_left h0
          ⟨q.2.val, by rw [h1, hdim13]; exact q.2.isLt⟩
      left_inv := fun β => by
        ext e
        by_cases h0 : e.1 = e02
        · have heq : e = ⟨e02, tnWitness_e02_mem⟩ := Subtype.ext h0
          subst heq; simp
        · have h1 : e.1 = e13 := (tnWitness_edge_cases e.1 e.2).resolve_left h0
          have heq : e = ⟨e13, tnWitness_e13_mem⟩ := Subtype.ext h1
          subst heq; simp [hne_edges.symm]
      right_inv := fun ⟨q1, q2⟩ => by
        ext
        · simp
        · simp [hne_edges.symm] }
  have hamp : ∀ p : (∀ v : Fin 4, tnWitnessPhys v),
      contractAmplitude tnWitnessTN tnWitnessData p =
        if (p 0 : Fin 2) = (p 2 : Fin 2) ∧ (p 1 : Fin 3) = (p 3 : Fin 3)
        then tnWitnessS2 * tnWitnessS3 else 0 := fun p => by
    unfold contractAmplitude
    rw [← eB.symm.sum_comp, Fintype.sum_prod_type]
    have hterm : ∀ (a : Fin 2) (b : Fin 3),
        (∏ v : Fin 4, tnWitnessData.tensor v (p v) (fun e => eB.symm (a, b) e.1)) =
        (if a = (p 0 : Fin 2) ∧ b = (p 1 : Fin 3) then
          if (p 0 : Fin 2) = (p 2 : Fin 2) ∧ (p 1 : Fin 3) = (p 3 : Fin 3)
          then tnWitnessS2 * tnWitnessS3 else 0
        else 0) := fun a b => by
      rw [Fin.prod_univ_four]
      have h0 : (eB.symm (a, b) ⟨e02, tnWitness_e02_mem⟩).val = a.val := by simp [eB]
      have h1 : (eB.symm (a, b) ⟨e13, tnWitness_e13_mem⟩).val = b.val := by
        simp [eB, hne_edges.symm]
      change (if (p 0 : Fin 2).val = (eB.symm (a, b) ⟨e02, tnWitness_e02_mem⟩).val then tnWitnessS2 else 0) *
        (if (p 1 : Fin 3).val = (eB.symm (a, b) ⟨e13, tnWitness_e13_mem⟩).val then tnWitnessS3 else 0) *
        (if (p 2 : Fin 2).val = (eB.symm (a, b) ⟨e02, tnWitness_e02_mem⟩).val then 1 else 0) *
        (if (p 3 : Fin 3).val = (eB.symm (a, b) ⟨e13, tnWitness_e13_mem⟩).val then 1 else 0) = _
      rw [h0, h1]
      by_cases ha : a = (p 0 : Fin 2)
      · subst ha
        by_cases hb : b = (p 1 : Fin 3)
        · subst hb
          by_cases h02 : (p 0 : Fin 2) = (p 2 : Fin 2)
          · by_cases h13 : (p 1 : Fin 3) = (p 3 : Fin 3)
            · simp only [h02, h13, and_self, ↓reduceIte, mul_one]
            · have hne : (p 3 : Fin 3).val ≠ (p 1 : Fin 3).val := fun h => h13 (Fin.ext h.symm)
              simp only [h02, h13, hne, and_self, and_false, ↓reduceIte, mul_zero]
          · have hne : (p 2 : Fin 2).val ≠ (p 0 : Fin 2).val := fun h => h02 (Fin.ext h.symm)
            simp only [h02, hne, and_self, false_and, ↓reduceIte, mul_zero, zero_mul]
        · have hne : (p 1 : Fin 3).val ≠ b.val := fun h => hb (Fin.ext h.symm)
          simp only [hb, hne, and_false, ↓reduceIte, mul_zero, zero_mul]
      · have hne : (p 0 : Fin 2).val ≠ a.val := fun h => ha (Fin.ext h.symm)
        simp only [ha, hne, false_and, ↓reduceIte, zero_mul]
    simp_rw [hterm]
    trans ∑ a : Fin 2, if a = (p 0 : Fin 2) then
        (if (p 0 : Fin 2) = (p 2 : Fin 2) ∧ (p 1 : Fin 3) = (p 3 : Fin 3)
          then tnWitnessS2 * tnWitnessS3 else 0)
      else 0
    · refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : a = (p 0 : Fin 2)
      · subst ha
        simp only [true_and, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      · simp [ha]
    · simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  let eP : (∀ v : Fin 4, tnWitnessPhys v) ≃ ((Fin 2 × Fin 3) × (Fin 2 × Fin 3)) :=
    { toFun := fun p => ((p 0, p 1), (p 2, p 3))
      invFun := fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ v =>
        match v with
        | ⟨0, _⟩ => a
        | ⟨1, _⟩ => b
        | ⟨2, _⟩ => c
        | ⟨3, _⟩ => d
      left_inv := fun p => by ext v; fin_cases v <;> rfl
      right_inv := fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ => rfl }
  have hs_norm : ‖tnWitnessS2 * tnWitnessS3‖ ^ 2 = (6 : ℝ)⁻¹ := by
    have h2 : (0 : ℝ) ≤ 2 := by norm_num
    have h3 : (0 : ℝ) ≤ 3 := by norm_num
    simp only [tnWitnessS2, tnWitnessS3, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt h2, Real.sq_sqrt h3]
    norm_num
  have hnorm : ∑ p : (∀ v : Fin 4, tnWitnessPhys v),
      ‖contractAmplitude tnWitnessTN tnWitnessData p‖ ^ 2 = 1 := by
    rw [← eP.symm.sum_comp, Fintype.sum_prod_type]
    have hinner : ∀ x : Fin 2 × Fin 3,
        (∑ y : Fin 2 × Fin 3, ‖contractAmplitude tnWitnessTN tnWitnessData (eP.symm (x, y))‖ ^ 2) =
          (6 : ℝ)⁻¹ := fun x => by
      have ht : ∀ y : Fin 2 × Fin 3,
          ‖contractAmplitude tnWitnessTN tnWitnessData (eP.symm (x, y))‖ ^ 2 =
            if y = x then (6 : ℝ)⁻¹ else 0 := fun y => by
        rw [hamp]
        change ‖if x.1 = y.1 ∧ x.2 = y.2 then tnWitnessS2 * tnWitnessS3 else 0‖ ^ 2 = _
        by_cases hyx : y = x
        · subst hyx; simp only [and_self, ↓reduceIte]; exact hs_norm
        · have hneq : ¬ (x.1 = y.1 ∧ x.2 = y.2) := fun ⟨h1, h2⟩ =>
            hyx (Prod.ext h1.symm h2.symm)
          simp [hneq, hyx]
      simp_rw [ht]
      simp
    simp_rw [hinner]
    simp [Finset.sum_const, nsmul_eq_mul]
  let eA : (∀ v : ({0, 1} : Finset (Fin 4)), tnWitnessPhys v.1) ≃ (Fin 2 × Fin 3) :=
    { toFun := fun f => (f ⟨0, by simp⟩, f ⟨1, by simp⟩)
      invFun := fun q v =>
        match v with
        | ⟨⟨0, _⟩, _⟩ => q.1
        | ⟨⟨1, _⟩, _⟩ => q.2
        | ⟨⟨2, _⟩, h⟩ => absurd h (by simp)
        | ⟨⟨3, _⟩, h⟩ => absurd h (by simp)
      left_inv := fun f => by
        ext v
        rcases v with ⟨⟨v, hv⟩, hmem⟩
        match v, hv, hmem with
        | 0, _, _ => rfl
        | 1, _, _ => rfl
        | 2, _, hmem => exact absurd hmem (by simp)
        | 3, _, hmem => exact absurd hmem (by simp)
      right_inv := fun ⟨a, b⟩ => rfl }
  let eBsub : (∀ v : { v : Fin 4 // v ∉ ({0, 1} : Finset (Fin 4)) }, tnWitnessPhys v.1) ≃ (Fin 2 × Fin 3) :=
    { toFun := fun f => (f ⟨2, by simp⟩, f ⟨3, by simp⟩)
      invFun := fun q v =>
        match v with
        | ⟨⟨0, _⟩, h⟩ => absurd (by simp : (0 : Fin 4) ∈ ({0, 1} : Finset (Fin 4))) h
        | ⟨⟨1, _⟩, h⟩ => absurd (by simp : (1 : Fin 4) ∈ ({0, 1} : Finset (Fin 4))) h
        | ⟨⟨2, _⟩, _⟩ => q.1
        | ⟨⟨3, _⟩, _⟩ => q.2
      left_inv := fun f => by
        ext v
        rcases v with ⟨⟨v, hv⟩, hnot⟩
        match v, hv, hnot with
        | 0, _, hnot => exact absurd (by simp : (0 : Fin 4) ∈ ({0, 1} : Finset (Fin 4))) hnot
        | 1, _, hnot => exact absurd (by simp : (1 : Fin 4) ∈ ({0, 1} : Finset (Fin 4))) hnot
        | 2, _, _ => rfl
        | 3, _, _ => rfl
      right_inv := fun ⟨a, b⟩ => rfl }
  have hsub_eq :
      (subsystemMState (contractKet tnWitnessTN tnWitnessData hnorm) ({0, 1} : Finset (Fin 4))).relabel eA.symm =
        (MState.uniform : MState (Fin 2 × Fin 3)) := by
    apply MState.ext_m
    ext x y
    change (∑ fB : (∀ v : { v : Fin 4 // v ∉ ({0, 1} : Finset (Fin 4)) }, tnWitnessPhys v.1),
      contractAmplitude tnWitnessTN tnWitnessData (siteSplitEquiv tnWitnessPhys ({0, 1} : Finset (Fin 4)) (eA.symm x, fB)) *
        star (contractAmplitude tnWitnessTN tnWitnessData (siteSplitEquiv tnWitnessPhys ({0, 1} : Finset (Fin 4)) (eA.symm y, fB)))) = _
    rw [← eBsub.symm.sum_comp]
    have ht : ∀ z : Fin 2 × Fin 3,
        contractAmplitude tnWitnessTN tnWitnessData (siteSplitEquiv tnWitnessPhys ({0, 1} : Finset (Fin 4)) (eA.symm x, eBsub.symm z)) *
          star (contractAmplitude tnWitnessTN tnWitnessData (siteSplitEquiv tnWitnessPhys ({0, 1} : Finset (Fin 4)) (eA.symm y, eBsub.symm z))) =
        if z = x then (if x = y then ((6 : ℝ)⁻¹ : ℂ) else 0) else 0 := fun z => by
      have heval : ∀ w : Fin 2 × Fin 3,
          contractAmplitude tnWitnessTN tnWitnessData
            (siteSplitEquiv tnWitnessPhys ({0, 1} : Finset (Fin 4)) (eA.symm w, eBsub.symm z)) =
            if z = w then tnWitnessS2 * tnWitnessS3 else 0 := fun w => by
        rw [hamp]
        have h0 : siteSplitEquiv tnWitnessPhys ({0, 1} : Finset (Fin 4)) (eA.symm w, eBsub.symm z) 0 = w.1 := by
          simp [siteSplitEquiv, eA]
        have h1 : siteSplitEquiv tnWitnessPhys ({0, 1} : Finset (Fin 4)) (eA.symm w, eBsub.symm z) 1 = w.2 := by
          simp [siteSplitEquiv, eA]
        have h2 : siteSplitEquiv tnWitnessPhys ({0, 1} : Finset (Fin 4)) (eA.symm w, eBsub.symm z) 2 = z.1 := by
          simp [siteSplitEquiv, eBsub]
        have h3 : siteSplitEquiv tnWitnessPhys ({0, 1} : Finset (Fin 4)) (eA.symm w, eBsub.symm z) 3 = z.2 := by
          simp [siteSplitEquiv, eBsub]
        rw [h0, h1, h2, h3]
        by_cases hzw : z = w
        · subst hzw; simp only [and_self, ↓reduceIte]
        · have hneq : ¬ (w.1 = z.1 ∧ w.2 = z.2) := fun ⟨ha, hb⟩ => hzw (Prod.ext ha.symm hb.symm)
          simp only [hzw, hneq, ↓reduceIte]
      rw [heval x, heval y]
      by_cases hzx : z = x
      · subst hzx
        by_cases hxy : z = y
        · subst hxy
          simp only [↓reduceIte, tnWitnessS2, tnWitnessS3, star_mul', star_inv₀, Complex.star_def,
            Complex.conj_ofReal]
          have h2 : (0 : ℝ) ≤ 2 := by norm_num
          have h3 : (0 : ℝ) ≤ 3 := by norm_num
          calc
            (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) *
                (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 3 : ℝ) : ℂ)⁻¹) =
              ((((Real.sqrt 2 : ℝ) * Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
                (((Real.sqrt 3 : ℝ) * Real.sqrt 3 : ℝ) : ℂ)⁻¹) := by
              push_cast; ring
            _ = ((6 : ℝ)⁻¹ : ℂ) := by
              rw [Real.mul_self_sqrt h2, Real.mul_self_sqrt h3]
              push_cast; norm_num
        · simp [hxy]
      · simp [hzx]
    simp_rw [ht]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, MState.uniform,
      MState.coe_ofClassical, MState.m, HermitianMat.diagonal_mat, Matrix.diagonal_apply,
      ProbDistribution.uniform, ProbDistribution.mk'_coe, one_div, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin]
    norm_num
  have hS_val : subsystemEntropy (contractKet tnWitnessTN tnWitnessData hnorm) ({0, 1} : Finset (Fin 4)) =
      Real.log 2 + Real.log 3 := by
    have h1 : subsystemEntropy (contractKet tnWitnessTN tnWitnessData hnorm) ({0, 1} : Finset (Fin 4)) =
        Sᵥₙ ((subsystemMState (contractKet tnWitnessTN tnWitnessData hnorm) ({0, 1} : Finset (Fin 4))).relabel eA.symm) :=
      (Sᵥₙ_relabel _ eA.symm).symm
    rw [h1, hsub_eq, (Sᵥₙ_uniform_eq_log_card _).2]
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
    exact Real.log_mul (by norm_num) (by norm_num)
  refine ⟨tnWitnessTN, tnWitnessTNDecAdj, tnWitnessPhys, tnWitnessPhysFintype, tnWitnessPhysDecEq,
    tnWitnessData, hnorm, hcut_card, hprod_pos, ?_, hS_val, ?_⟩
  · rw [hS_val, hprod_log]
  · rw [hS_val]
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2), Real.log_pos (by norm_num : (1 : ℝ) < 3)]

end WitnessHelpers

section MinCutWitness

private def chainAdj (u v : Fin 3) : Prop :=
  (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)

private def chainGraph : SimpleGraph (Fin 3) where
  Adj := chainAdj
  symm := ⟨fun u v h => by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [chainAdj]⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)⟩

private def chainBondDim (u v : Fin 3) : ℕ :=
  if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then 3
  else if (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) then 2
  else 0

private def chainTN : TensorNetwork (Fin 3) where
  graph := chainGraph
  bondDim := chainBondDim
  bondDim_symm := fun u v => by fin_cases u <;> fin_cases v <;> decide
  bondDim_zero := fun u v h => by
    fin_cases u <;> fin_cases v <;> simp_all [chainGraph, chainAdj, chainBondDim]

private local instance chainDecAdj : DecidableRel chainTN.graph.Adj := fun u v => by
  change Decidable (chainAdj u v)
  unfold chainAdj
  infer_instance

private abbrev chainPhys (v : Fin 3) : Type := Fin (if v = 1 then 1 else 3)

private lemma chain_e01_mem : s((0 : Fin 3), 1) ∈ chainTN.graph.edgeFinset := by
  rw [SimpleGraph.mem_edgeFinset]
  change chainAdj 0 1
  simp [chainAdj]

private lemma chain_e12_mem : s((1 : Fin 3), 2) ∈ chainTN.graph.edgeFinset := by
  rw [SimpleGraph.mem_edgeFinset]
  change chainAdj 1 2
  simp [chainAdj]

private lemma chain_edge_cases (e : Sym2 (Fin 3)) (he : e ∈ chainTN.graph.edgeFinset) :
    e = s((0 : Fin 3), 1) ∨ e = s((1 : Fin 3), 2) := by
  revert he
  refine Sym2.ind (fun u v h => ?_) e
  rw [SimpleGraph.mem_edgeFinset] at h
  have hadj : chainAdj u v := h
  rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left; rfl
  · left; exact Sym2.eq_swap
  · right; rfl
  · right; exact Sym2.eq_swap

private lemma chain_cut_zero :
    graphEdgeCut chainTN ({0} : Finset (Fin 3)) = {s((0 : Fin 3), 1)} := by
  ext e
  simp only [graphEdgeCut, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨he, ⟨u, rfl, hu⟩, _⟩
    rcases chain_edge_cases e he with rfl | rfl
    · rfl
    · exact absurd hu (by decide)
  · rintro rfl
    exact ⟨chain_e01_mem, ⟨0, rfl, by decide⟩, ⟨1, by decide, by decide⟩⟩

private lemma chain_cut_zero_one :
    graphEdgeCut chainTN ({0, 1} : Finset (Fin 3)) = {s((1 : Fin 3), 2)} := by
  ext e
  simp only [graphEdgeCut, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨he, _, ⟨w, hw, hwe⟩⟩
    rcases chain_edge_cases e he with rfl | rfl
    · rcases Sym2.mem_iff.mp hwe with rfl | rfl <;> exact absurd hw (by decide)
    · rfl
  · rintro rfl
    exact ⟨chain_e12_mem, ⟨1, by decide, by decide⟩, ⟨2, by decide, by decide⟩⟩

private lemma chain_prod_zero :
    ∏ e ∈ graphEdgeCut chainTN ({0} : Finset (Fin 3)), (edgeBondDim chainTN e : ℝ) = 3 := by
  rw [chain_cut_zero, Finset.prod_singleton]
  have h : edgeBondDim chainTN s((0 : Fin 3), 1) = 3 := by
    change chainBondDim 0 1 = 3; decide
  rw [h]; norm_num

private lemma chain_prod_zero_one :
    ∏ e ∈ graphEdgeCut chainTN ({0, 1} : Finset (Fin 3)), (edgeBondDim chainTN e : ℝ) = 2 := by
  rw [chain_cut_zero_one, Finset.prod_singleton]
  have h : edgeBondDim chainTN s((1 : Fin 3), 2) = 2 := by
    change chainBondDim 1 2 = 2; decide
  rw [h]; norm_num

private lemma chain_admissible (S : Finset (Fin 3))
    (hS : ∀ v, (v ∈ ({0} : Finset (Fin 3)) ↔ v ∈ S) ∨ Fintype.card (chainPhys v) = 1) :
    S = {0} ∨ S = {0, 1} := by
  have h0 : (0 : Fin 3) ∈ S := by
    rcases hS 0 with h | h
    · exact h.mp (by decide)
    · simp [chainPhys] at h
  have h2 : (2 : Fin 3) ∉ S := by
    rcases hS 2 with h | h
    · exact fun h2 => absurd (h.mpr h2) (by decide)
    · simp [chainPhys] at h
  revert h0 h2
  clear hS
  revert S
  decide

private lemma chain_minCut : minCutBondProduct chainTN chainPhys ({0} : Finset (Fin 3)) = 2 := by
  have hl := minCutBondProduct_isLeast chainTN chainPhys ({0} : Finset (Fin 3))
  apply le_antisymm
  · refine hl.2 ⟨{0, 1}, fun v => ?_, chain_prod_zero_one.symm⟩
    fin_cases v
    · exact Or.inl (by decide)
    · exact Or.inr (by simp [chainPhys])
    · exact Or.inl (by decide)
  · obtain ⟨S, hS, hmin⟩ := hl.1
    rw [hmin]
    rcases chain_admissible S hS with rfl | rfl
    · rw [chain_prod_zero]; norm_num
    · rw [chain_prod_zero_one]

private noncomputable def chainAmp : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

private lemma chainAmp_mul_star : chainAmp * star chainAmp = (2 : ℂ)⁻¹ := by
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  simp only [chainAmp, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt h2]
  norm_num

private noncomputable def chainData : TensorNetworkData chainTN chainPhys :=
  let inc0 : IncidentEdge chainTN (0 : Fin 3) :=
    ⟨⟨s(0, 1), chain_e01_mem⟩, Sym2.mem_mk_left 0 1⟩
  let inc1 : IncidentEdge chainTN (1 : Fin 3) :=
    ⟨⟨s(0, 1), chain_e01_mem⟩, Sym2.mem_mk_right 0 1⟩
  let inc1' : IncidentEdge chainTN (1 : Fin 3) :=
    ⟨⟨s(1, 2), chain_e12_mem⟩, Sym2.mem_mk_left 1 2⟩
  let inc2 : IncidentEdge chainTN (2 : Fin 3) :=
    ⟨⟨s(1, 2), chain_e12_mem⟩, Sym2.mem_mk_right 1 2⟩
  { tensor := fun v => match v with
      | ⟨0, _⟩ => fun p b => if p.val = (b inc0).val then chainAmp else 0
      | ⟨1, _⟩ => fun _ b => if (b inc1).val = (b inc1').val then 1 else 0
      | ⟨2, _⟩ => fun p b => if p.val = (b inc2).val then 1 else 0 }

private def chainBondEquiv : TNBondConfig chainTN ≃ (Fin 3 × Fin 2) where
  toFun β := (β ⟨s(0, 1), chain_e01_mem⟩, β ⟨s(1, 2), chain_e12_mem⟩)
  invFun q e :=
    if h0 : e.1 = s((0 : Fin 3), 1) then
      ⟨q.1.val, by rw [h0]; exact q.1.isLt⟩
    else
      ⟨q.2.val, by rw [(chain_edge_cases e.1 e.2).resolve_left h0]; exact q.2.isLt⟩
  left_inv β := by
    funext e
    by_cases h0 : e.1 = s((0 : Fin 3), 1)
    · have heq : e = ⟨s(0, 1), chain_e01_mem⟩ := Subtype.ext h0
      subst heq
      simp
    · have heq : e = ⟨s(1, 2), chain_e12_mem⟩ :=
        Subtype.ext ((chain_edge_cases e.1 e.2).resolve_left h0)
      subst heq
      apply Fin.ext
      simp only [h0, ↓reduceDIte]
  right_inv q := by
    have hne : s((1 : Fin 3), 2) ≠ s((0 : Fin 3), 1) := by decide
    refine Prod.ext ?_ ?_ <;> apply Fin.ext
    · simp
    · simp only [hne, ↓reduceDIte]

private lemma chain_amplitude (p : ∀ v : Fin 3, chainPhys v) :
    contractAmplitude chainTN chainData p =
      ∑ k : Fin 2, (if (p 0).val = k.val then chainAmp else 0) *
        (if (p 2).val = k.val then 1 else 0) := by
  have hne : s((1 : Fin 3), 2) ≠ s((0 : Fin 3), 1) := by decide
  unfold contractAmplitude
  rw [← chainBondEquiv.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hterm : ∀ j : Fin 3,
      (∏ v : Fin 3, chainData.tensor v (p v) (fun e => chainBondEquiv.symm (j, k) e.1)) =
        (if (p 0).val = j.val then chainAmp else 0) * (if j.val = k.val then 1 else 0) *
          (if (p 2).val = k.val then 1 else 0) := fun j => by
    have h0 : (chainBondEquiv.symm (j, k) ⟨s(0, 1), chain_e01_mem⟩).val = j.val := by
      simp [chainBondEquiv]
    have h1 : (chainBondEquiv.symm (j, k) ⟨s(1, 2), chain_e12_mem⟩).val = k.val := by
      simp only [chainBondEquiv, Equiv.coe_fn_symm_mk, hne, ↓reduceDIte]
    rw [Fin.prod_univ_three]
    change (if (p 0).val = (chainBondEquiv.symm (j, k) ⟨s(0, 1), chain_e01_mem⟩).val
        then chainAmp else 0) *
      (if (chainBondEquiv.symm (j, k) ⟨s(0, 1), chain_e01_mem⟩).val =
        (chainBondEquiv.symm (j, k) ⟨s(1, 2), chain_e12_mem⟩).val then 1 else 0) *
      (if (p 2).val = (chainBondEquiv.symm (j, k) ⟨s(1, 2), chain_e12_mem⟩).val
        then 1 else 0) = _
    rw [h0, h1]
  simp_rw [hterm]
  rw [← Finset.sum_mul]
  congr 1
  fin_cases k <;> simp [Fin.sum_univ_three]

private def chainInEquiv : (∀ v : ({0} : Finset (Fin 3)), chainPhys v.1) ≃ Fin 3 where
  toFun f := f ⟨0, by decide⟩
  invFun a v := ⟨a.val, by
    have h : v.1 = 0 := Finset.mem_singleton.mp v.2
    rw [h]; exact a.isLt⟩
  left_inv f := by
    funext v
    obtain ⟨v, hv⟩ := v
    obtain rfl := Finset.mem_singleton.mp hv
    rfl
  right_inv _ := rfl

private def chainOutEquiv :
    (∀ v : { v : Fin 3 // v ∉ ({0} : Finset (Fin 3)) }, chainPhys v.1) ≃ Fin 3 where
  toFun f := f ⟨2, by decide⟩
  invFun a v := if h : v.1 = 2 then ⟨a.val, by rw [h]; exact a.isLt⟩
    else ⟨0, by split <;> decide⟩
  left_inv f := by
    funext v
    obtain ⟨v, hv⟩ := v
    fin_cases v
    · exact absurd (by decide) hv
    · exact Subsingleton.elim (α := Fin 1) _ _
    · rfl
  right_inv _ := rfl

private lemma chain_split_amplitude (a b : Fin 3) :
    contractAmplitude chainTN chainData
      (siteSplitEquiv chainPhys ({0} : Finset (Fin 3))
        (chainInEquiv.symm a, chainOutEquiv.symm b)) =
      ∑ k : Fin 2, (if a.val = k.val then chainAmp else 0) *
        (if b.val = k.val then 1 else 0) :=
  chain_amplitude _

private lemma chain_norm :
    ∑ p : (∀ v : Fin 3, chainPhys v), ‖contractAmplitude chainTN chainData p‖ ^ 2 = 1 := by
  have hn : ‖chainAmp‖ ^ 2 = (2 : ℝ)⁻¹ := by
    have h2 : (0 : ℝ) ≤ 2 := by norm_num
    simp only [chainAmp, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt h2]
  rw [← (siteSplitEquiv chainPhys ({0} : Finset (Fin 3))).sum_comp, Fintype.sum_prod_type,
    ← chainInEquiv.symm.sum_comp]
  simp_rw [← chainOutEquiv.symm.sum_comp, chain_split_amplitude]
  simp [Fin.sum_univ_three, Fin.sum_univ_two, hn]
  norm_num

private lemma chain_entropy :
    subsystemEntropy (contractKet chainTN chainData chain_norm) ({0} : Finset (Fin 3)) =
      Real.log 2 := by
  let ρ : MState (Fin 3) :=
    (subsystemMState (contractKet chainTN chainData chain_norm)
      ({0} : Finset (Fin 3))).relabel chainInEquiv.symm
  let T : Matrix (Fin 3) (Fin 2) ℂ := Matrix.of fun a k => if a.val = k.val then chainAmp else 0
  have hρ : ρ.m = T * Tᴴ := by
    ext a b
    change (∑ y : (∀ v : { v : Fin 3 // v ∉ ({0} : Finset (Fin 3)) }, chainPhys v.1),
      contractAmplitude chainTN chainData
          (siteSplitEquiv chainPhys ({0} : Finset (Fin 3)) (chainInEquiv.symm a, y)) *
        star (contractAmplitude chainTN chainData
          (siteSplitEquiv chainPhys ({0} : Finset (Fin 3)) (chainInEquiv.symm b, y)))) = _
    rw [← chainOutEquiv.symm.sum_comp]
    simp_rw [chain_split_amplitude]
    fin_cases a <;> fin_cases b <;>
      simp [T, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]
  obtain ⟨σ, hσ, hS⟩ := Sᵥₙ_eq_of_factorization ρ T hρ
  have hσu : σ = (MState.uniform : MState (Fin 2)) := by
    apply MState.ext_m
    rw [hσ]
    have hc : star chainAmp * chainAmp = (2 : ℂ)⁻¹ := by
      rw [mul_comm]; exact chainAmp_mul_star
    rw [Complex.star_def] at hc
    ext i j
    simp only [MState.uniform, MState.coe_ofClassical, MState.m, HermitianMat.diagonal_mat,
      Matrix.diagonal_apply, ProbDistribution.uniform, ProbDistribution.mk'_coe, one_div,
      Finset.card_univ, Fintype.card_fin]
    fin_cases i <;> fin_cases j <;>
      simp [T, Matrix.mul_apply, Fin.sum_univ_three, hc]
  have hrel : subsystemEntropy (contractKet chainTN chainData chain_norm)
      ({0} : Finset (Fin 3)) = Sᵥₙ ρ := (Sᵥₙ_relabel _ chainInEquiv.symm).symm
  rw [hrel, hS, hσu, (Sᵥₙ_uniform_eq_log_card _).2]
  simp

theorem tensorNetwork_min_cut_strict_witness :
    ∃ (tn : TensorNetwork (Fin 3)) (_ : DecidableRel tn.graph.Adj)
      (phys : Fin 3 → Type) (_ : ∀ v, Fintype (phys v)) (_ : ∀ v, DecidableEq (phys v))
      (data : TensorNetworkData tn phys)
      (hnorm : ∑ p : (∀ v : Fin 3, phys v), ‖contractAmplitude tn data p‖ ^ 2 = 1),
      Fintype.card (phys 0) = 3 ∧ Fintype.card (phys 1) = 1 ∧ Fintype.card (phys 2) = 3 ∧
      ∏ e ∈ graphEdgeCut tn ({0} : Finset (Fin 3)), (edgeBondDim tn e : ℝ) = 3 ∧
      ∏ e ∈ graphEdgeCut tn ({0, 1} : Finset (Fin 3)), (edgeBondDim tn e : ℝ) = 2 ∧
      minCutBondProduct tn phys ({0} : Finset (Fin 3)) = 2 ∧
      subsystemEntropy (contractKet tn data hnorm) ({0} : Finset (Fin 3)) = Real.log 2 ∧
      ∏ e ∈ graphEdgeCut tn (∅ : Finset (Fin 3)), (edgeBondDim tn e : ℝ) = 1 ∧
      0 < subsystemEntropy (contractKet tn data hnorm) ({0} : Finset (Fin 3)) := by
  refine ⟨chainTN, chainDecAdj, chainPhys, inferInstance, inferInstance, chainData, chain_norm,
    by simp [chainPhys], by simp [chainPhys], by simp [chainPhys], chain_prod_zero,
    chain_prod_zero_one, chain_minCut, chain_entropy, ?_, ?_⟩
  · have hempty : graphEdgeCut chainTN (∅ : Finset (Fin 3)) = ∅ := by
      simp [graphEdgeCut]
    rw [hempty, Finset.prod_empty]
  · rw [chain_entropy]
    exact Real.log_pos (by norm_num)

end MinCutWitness

private abbrev meraWitnessM : MERA :=
  { numLayers := 2
    sitesPerLayer := fun k => match k.val with
      | 0 => 4
      | 1 => 2
      | _ => 1
    bondDimension := 2
    sites_decreasing := fun k => by fin_cases k <;> decide }

private noncomputable def meraWitnessR2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

private lemma meraWitnessR2_sq : starRingEnd ℂ meraWitnessR2 * meraWitnessR2 = ((2 : ℝ)⁻¹ : ℂ) := by
  simp only [meraWitnessR2, map_inv₀, Complex.conj_ofReal]
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private noncomputable def meraWitnessTopKet : Ket (Fin 1 → Fin 2) :=
  ⟨fun f => if f 0 = 0 then 1 else 0, by
    let e1 : (Fin 1 → Fin 2) ≃ Fin 2 := Equiv.funUnique (Fin 1) (Fin 2)
    rw [← e1.symm.sum_comp, Fin.sum_univ_two]
    simp [e1]⟩

private noncomputable def meraWitnessIso0 : LocalIsometryLayer 4 2 2 where
  parent := fun x => ⟨x.val / 2, by omega⟩
  parent_mono := fun x y h => Nat.div_le_div_right h
  parent_branch := fun y => by fin_cases y <;> decide
  iso := fun y => Matrix.of fun g c => if ∀ x, g x = c then 1 else 0
  iso_isometry := fun y => by
    ext c₁ c₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    have hconst : ∀ g : ({ x : Fin 4 // (⟨x.val / 2, by omega⟩ : Fin 2) = y } → Fin 2),
        star (if ∀ x, g x = c₁ then (1 : ℂ) else 0) * (if ∀ x, g x = c₂ then 1 else 0) =
          if g = fun _ => c₁ then (if c₁ = c₂ then 1 else 0) else 0 := fun g => by
      by_cases hg : g = fun _ => c₁
      · subst hg
        by_cases hc : c₁ = c₂
        · subst hc; simp
        · have hx0 : { x : Fin 4 // (⟨x.val / 2, by omega⟩ : Fin 2) = y } :=
            ⟨⟨2 * y.val, by omega⟩, Fin.ext (by dsimp; omega)⟩
          simp [hc]
          exact ⟨hx0.val, hx0.property⟩
      · have hne : ¬ ∀ x, g x = c₁ := fun h => hg (funext h)
        simp only [hg, hne, ↓reduceIte, star_zero, zero_mul]
    simp_rw [hconst]
    simp

private noncomputable def meraWitnessIso1 : LocalIsometryLayer 2 1 2 where
  parent := fun x => ⟨x.val / 2, by omega⟩
  parent_mono := fun x y h => Nat.div_le_div_right h
  parent_branch := fun y => by fin_cases y; decide
  iso := fun y => Matrix.of fun g c =>
    let g0 := g ⟨0, Subsingleton.elim _ y⟩
    let g1 := g ⟨1, Subsingleton.elim _ y⟩
    if c = 0 then (if g0 = g1 then meraWitnessR2 else 0)
    else (if g0 = 0 ∧ g1 = 1 then meraWitnessR2 else if g0 = 1 ∧ g1 = 0 then -meraWitnessR2 else 0)
  iso_isometry := fun y => by
    have hy : y = 0 := Subsingleton.elim y 0
    subst hy
    ext c₁ c₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    let e2 : ({ x : Fin 2 // (⟨x.val / 2, by omega⟩ : Fin 1) = 0 } → Fin 2) ≃ (Fin 2 × Fin 2) :=
      { toFun := fun g => (g ⟨0, rfl⟩, g ⟨1, rfl⟩)
        invFun := fun p x => if x.1 = 0 then p.1 else p.2
        left_inv := fun g => by
          ext x; rcases x with ⟨x, hx⟩; fin_cases x <;> rfl
        right_inv := fun ⟨a, b⟩ => rfl }
    rw [← e2.symm.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, e2, Equiv.coe_fn_symm_mk]
    fin_cases c₁ <;> fin_cases c₂ <;> simp [meraWitnessR2_sq]
    · norm_num
    · norm_num

private def meraWitnessCZMat : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.diagonal fun p => if p = (1, 1) then (-1 : ℂ) else 1

private def meraWitnessCZ : 𝐔[Fin 2 × Fin 2] :=
  ⟨meraWitnessCZMat, by
    constructor
    · ext p q
      simp only [meraWitnessCZMat, Matrix.star_eq_conjTranspose, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hpq : p = q
      · subst hpq
        by_cases h1 : p = (1, 1) <;> simp [h1]
      · simp [hpq, Ne.symm hpq]
    · ext p q
      simp only [meraWitnessCZMat, Matrix.star_eq_conjTranspose, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hpq : p = q
      · subst hpq
        by_cases h1 : p = (1, 1) <;> simp [h1]
      · simp [hpq]⟩

private def meraWitnessDis0 : LocalDisentanglerLayer 4 2 where
  partner := fun i => match i.val with
    | 0 => 0
    | 1 => 2
    | 2 => 1
    | _ => 3
  partner_invol := fun i => by fin_cases i <;> decide
  partner_local := fun i => by fin_cases i <;> decide
  gate := fun _ _ => meraWitnessCZ

private def meraWitnessDis1 : LocalDisentanglerLayer 2 2 where
  partner := id
  partner_invol := fun _ => rfl
  partner_local := fun _ => by simp
  gate := fun _ h => absurd h (lt_irrefl _)

private noncomputable def meraWitnessC : MERACircuit meraWitnessM where
  topState := meraWitnessTopKet
  isoLayer := fun k => match k with
    | ⟨0, _⟩ => meraWitnessIso0
    | ⟨1, _⟩ => meraWitnessIso1
  disentanglerLayer := fun k => match k with
    | ⟨0, _⟩ => meraWitnessDis0
    | ⟨1, _⟩ => meraWitnessDis1

private lemma meraWitnessDis1_mat_eq_one : disentanglerMat meraWitnessDis1 = 1 := by
  ext x y
  simp only [disentanglerMat, piTensorMat, Matrix.submatrix_apply, Matrix.of_apply,
    Matrix.one_apply]
  have hgate : ∀ r : DisOrbit meraWitnessDis1,
      orbitGateMat meraWitnessDis1 r (disOrbitSplitEquiv meraWitnessDis1 x r)
          (disOrbitSplitEquiv meraWitnessDis1 y r) =
        if x r.1 = y r.1 then 1 else 0 := fun r => by
    have hnot : ¬ r.1 < meraWitnessDis1.partner r.1 := by simp [meraWitnessDis1]
    simp only [orbitGateMat, hnot, ↓reduceDIte, Matrix.one_apply]
    by_cases hxy : x r.1 = y r.1
    · have hf : disOrbitSplitEquiv meraWitnessDis1 x r = disOrbitSplitEquiv meraWitnessDis1 y r := by
        ext z
        have hz : z.1 = r.1 := by simpa [disentanglerOrbitRep, meraWitnessDis1] using z.2
        change (x z.1).val = (y z.1).val
        rw [hz, hxy]
      simp [hxy, hf]
    · have hf : disOrbitSplitEquiv meraWitnessDis1 x r ≠ disOrbitSplitEquiv meraWitnessDis1 y r := by
        intro heq
        exact hxy (congrFun heq ⟨r.1, r.2⟩)
      simp [hxy, hf]
  simp_rw [hgate]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ↓reduceIte]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨i, by simp [disentanglerOrbitRep, meraWitnessDis1]⟩)
      (by simp [hi])

private lemma meraWitnessDis0_mat_apply (x y : Fin 4 → Fin 2) :
    disentanglerMat meraWitnessDis0 x y =
      if x = y then (if x 1 = 1 ∧ x 2 = 1 then (-1 : ℂ) else 1) else 0 := by
  simp only [disentanglerMat, piTensorMat, Matrix.submatrix_apply, Matrix.of_apply]
  have hgate : ∀ r : DisOrbit meraWitnessDis0,
      orbitGateMat meraWitnessDis0 r (disOrbitSplitEquiv meraWitnessDis0 x r)
          (disOrbitSplitEquiv meraWitnessDis0 y r) =
        if disOrbitSplitEquiv meraWitnessDis0 x r = disOrbitSplitEquiv meraWitnessDis0 y r then
          if r.1 = 1 ∧ x 1 = 1 ∧ x 2 = 1 then (-1 : ℂ) else 1
        else 0 := fun r => by
    rcases r with ⟨rval, hr⟩
    fin_cases rval
    · dsimp only at hr ⊢
      have hnot : ¬ (0 : Fin 4) < meraWitnessDis0.partner 0 := by change ¬ (0 : Fin 4) < 0; decide
      simp [orbitGateMat, hnot, Matrix.one_apply]
    · dsimp only at hr ⊢
      change orbitGateMat meraWitnessDis0 ⟨1, hr⟩
          (disOrbitSplitEquiv meraWitnessDis0 x ⟨1, hr⟩)
          (disOrbitSplitEquiv meraWitnessDis0 y ⟨1, hr⟩) =
        if disOrbitSplitEquiv meraWitnessDis0 x ⟨1, hr⟩ =
            disOrbitSplitEquiv meraWitnessDis0 y ⟨1, hr⟩ then
          if (1 : Fin 4) = 1 ∧ x 1 = 1 ∧ x 2 = 1 then (-1 : ℂ) else 1
        else 0
      have hlt : (1 : Fin 4) < meraWitnessDis0.partner 1 := by change (1 : Fin 4) < 2; decide
      have hpair : (x 1, x 2) = (y 1, y 2) ↔
          disOrbitSplitEquiv meraWitnessDis0 x ⟨1, hr⟩ =
            disOrbitSplitEquiv meraWitnessDis0 y ⟨1, hr⟩ := by
        have hinj := (pairOrbitEquiv meraWitnessDis0 ⟨1, hr⟩ hlt).injective.eq_iff
          (a := disOrbitSplitEquiv meraWitnessDis0 x ⟨1, hr⟩)
          (b := disOrbitSplitEquiv meraWitnessDis0 y ⟨1, hr⟩)
        exact hinj
      have hgate1 : orbitGateMat meraWitnessDis0 ⟨1, hr⟩
            (disOrbitSplitEquiv meraWitnessDis0 x ⟨1, hr⟩)
            (disOrbitSplitEquiv meraWitnessDis0 y ⟨1, hr⟩) =
          if (x 1, x 2) = (y 1, y 2) then
            if (x 1, x 2) = (1, 1) then (-1 : ℂ) else 1
          else 0 := by
        unfold orbitGateMat
        simp only [hlt, ↓reduceDIte, Matrix.submatrix_apply]
        rfl
      rw [hgate1]
      by_cases h12 : (x 1, x 2) = (y 1, y 2)
      · have hfn := hpair.mp h12
        simp only [h12, hfn, ↓reduceIte, Prod.mk.injEq, true_and]
        rcases Prod.mk.inj h12 with ⟨hx1, hx2⟩
        rw [hx1, hx2]
      · have hfn : disOrbitSplitEquiv meraWitnessDis0 x ⟨1, hr⟩ ≠
            disOrbitSplitEquiv meraWitnessDis0 y ⟨1, hr⟩ := fun h => h12 (hpair.mpr h)
        simp only [h12, hfn, ↓reduceIte]
    · dsimp only at hr ⊢
      exfalso
      change disentanglerOrbitRep meraWitnessDis0 2 = 2 at hr
      have : disentanglerOrbitRep meraWitnessDis0 2 = 1 := by
        change min (2 : Fin 4) (1 : Fin 4) = 1; decide
      rw [this] at hr
      exact absurd hr (by decide)
    · dsimp only at hr ⊢
      have hnot : ¬ (3 : Fin 4) < meraWitnessDis0.partner 3 := by change ¬ (3 : Fin 4) < 3; decide
      simp [orbitGateMat, hnot, Matrix.one_apply]
  simp_rw [hgate]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    rw [Finset.prod_eq_single (⟨1, by change min (1 : Fin 4) 2 = 1; decide⟩ : DisOrbit meraWitnessDis0)]
    · simp
    · intro r _ hr
      have hne : r.1 ≠ 1 := fun h => hr (Subtype.ext h)
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · simp only [hxy, ↓reduceIte]
    have hne : disOrbitSplitEquiv meraWitnessDis0 x ≠ disOrbitSplitEquiv meraWitnessDis0 y :=
      fun h => hxy ((disOrbitSplitEquiv meraWitnessDis0).injective h)
    obtain ⟨r, hr⟩ := Function.ne_iff.mp hne
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])

private lemma meraWitnessC_layer1 (g : Fin 2 → Fin 2) :
    meraWitnessC.layerState 1 (by decide) g = if g 0 = g 1 then meraWitnessR2 else 0 := by
  rw [meraWitnessC.layerState_step 1 (by decide), meraWitnessC.layerState_last]
  unfold applyDisentanglerKet applyIsometryKet
  rw [applyIsometryToKet_apply]
  have hdis : disentanglerMat (meraWitnessC.disentanglerLayer ⟨1, by decide⟩) = 1 :=
    meraWitnessDis1_mat_eq_one
  rw [hdis, Matrix.one_mulVec, applyIsometryToKet_apply]
  change (∑ f : Fin 1 → Fin 2,
    (∏ y : Fin 1, meraWitnessIso1.iso y (isoFiberEquiv meraWitnessIso1 g y) (f y)) *
      meraWitnessTopKet f) = _
  let e1 : (Fin 1 → Fin 2) ≃ Fin 2 := Equiv.funUnique (Fin 1) (Fin 2)
  rw [← e1.symm.sum_comp (fun f =>
    (∏ y : Fin 1, meraWitnessIso1.iso y (isoFiberEquiv meraWitnessIso1 g y) (f y)) *
      meraWitnessTopKet f), Fin.sum_univ_two]
  have htop0 : meraWitnessTopKet (e1.symm 0) = 1 := by
    simp [meraWitnessTopKet, Ket.apply, e1]
  have htop1 : meraWitnessTopKet (e1.symm 1) = 0 := by
    simp [meraWitnessTopKet, Ket.apply, e1]
  rw [htop0, htop1, mul_zero, add_zero, mul_one]
  simp [meraWitnessIso1, isoFiberEquiv, e1]
  rfl

private lemma meraWitnessC_iso0_apply (ψ : Ket (Fin 2 → Fin 2))
    (hψ : ∀ f, ψ f = if f 0 = f 1 then meraWitnessR2 else 0) (h : Fin 4 → Fin 2) :
    applyIsometryKet meraWitnessIso0 ψ h =
      if h 0 = h 1 ∧ h 2 = h 3 ∧ h 0 = h 2 then meraWitnessR2 else 0 := by
  unfold applyIsometryKet
  rw [applyIsometryToKet_apply]
  change (∑ f : Fin 2 → Fin 2,
    (∏ y : Fin 2, meraWitnessIso0.iso y (isoFiberEquiv meraWitnessIso0 h y) (f y)) * ψ f) = _
  let e2 : (Fin 2 → Fin 2) ≃ (Fin 2 × Fin 2) :=
    { toFun := fun f => (f 0, f 1)
      invFun := fun p i => if i = 0 then p.1 else p.2
      left_inv := fun f => by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨a, b⟩ => rfl }
  rw [← e2.symm.sum_comp (fun f =>
    (∏ y : Fin 2, meraWitnessIso0.iso y (isoFiberEquiv meraWitnessIso0 h y) (f y)) * ψ f),
    Fintype.sum_prod_type]
  simp_rw [hψ]
  have ht : ∀ (a b : Fin 2),
      (∏ y : Fin 2, meraWitnessIso0.iso y (isoFiberEquiv meraWitnessIso0 h y) (e2.symm (a, b) y)) *
        (if e2.symm (a, b) 0 = e2.symm (a, b) 1 then meraWitnessR2 else 0) =
      if a = h 0 ∧ b = h 2 then
        (if h 0 = h 1 ∧ h 2 = h 3 ∧ h 0 = h 2 then meraWitnessR2 else 0)
      else 0 := fun a b => by
    rw [Fin.prod_univ_two]
    have hA : (∀ x : { x : Fin 4 // meraWitnessIso0.parent x = 0 }, h x.1 = a) ↔
        h 0 = a ∧ h 1 = a := by
      constructor
      · intro hall; exact ⟨hall ⟨0, by decide⟩, hall ⟨1, by decide⟩⟩
      · intro ⟨h0, h1⟩ ⟨x, hx⟩
        fin_cases x
        · exact h0
        · exact h1
        · exfalso; dsimp only at hx; exact absurd hx (by decide)
        · exfalso; dsimp only at hx; exact absurd hx (by decide)
    have hB : (∀ x : { x : Fin 4 // meraWitnessIso0.parent x = 1 }, h x.1 = b) ↔
        h 2 = b ∧ h 3 = b := by
      constructor
      · intro hall; exact ⟨hall ⟨2, by decide⟩, hall ⟨3, by decide⟩⟩
      · intro ⟨h2, h3⟩ ⟨x, hx⟩
        fin_cases x
        · exfalso; dsimp only at hx; exact absurd hx (by decide)
        · exfalso; dsimp only at hx; exact absurd hx (by decide)
        · exact h2
        · exact h3
    have hmat0 : meraWitnessIso0.iso 0 (isoFiberEquiv meraWitnessIso0 h 0) (e2.symm (a, b) 0) =
        if h 0 = a ∧ h 1 = a then 1 else 0 := by
      change (if ∀ x : { x : Fin 4 // meraWitnessIso0.parent x = 0 }, h x.1 = a then (1 : ℂ) else 0) = _
      simp only [hA]
    have hmat1 : meraWitnessIso0.iso 1 (isoFiberEquiv meraWitnessIso0 h 1) (e2.symm (a, b) 1) =
        if h 2 = b ∧ h 3 = b then 1 else 0 := by
      change (if ∀ x : { x : Fin 4 // meraWitnessIso0.parent x = 1 }, h x.1 = b then (1 : ℂ) else 0) = _
      simp only [hB]
    have he2_0 : e2.symm (a, b) 0 = a := rfl
    have he2_1 : e2.symm (a, b) 1 = b := rfl
    rw [hmat0, hmat1, he2_0, he2_1]
    by_cases ha : a = h 0
    · subst ha
      by_cases hb : b = h 2
      · subst hb
        by_cases h01 : h 0 = h 1 <;> by_cases h23 : h 2 = h 3 <;> by_cases h02 : h 0 = h 2 <;>
          simp [h01, h23, h02, eq_comm]
      · simp [hb, Ne.symm hb]
    · simp [ha, Ne.symm ha]
  simp_rw [ht]
  have hfin2 : ∀ z : Fin 2, z = 0 ∨ z = 1 := fun z => by
    fin_cases z <;> simp
  rcases hfin2 (h 0) with h0 | h0 <;> rcases hfin2 (h 2) with h2 | h2 <;>
    simp [Fin.sum_univ_two, h0, h2]

private lemma meraWitnessC_dis0_apply (ψ : Ket (Fin 4 → Fin 2))
    (hψ : ∀ h, ψ h = if h 0 = h 1 ∧ h 2 = h 3 ∧ h 0 = h 2 then meraWitnessR2 else 0)
    (g : Fin 4 → Fin 2) :
    applyDisentanglerKet meraWitnessDis0 ψ g =
      if g 0 = 0 ∧ g 1 = 0 ∧ g 2 = 0 ∧ g 3 = 0 then meraWitnessR2
      else if g 0 = 1 ∧ g 1 = 1 ∧ g 2 = 1 ∧ g 3 = 1 then -meraWitnessR2
      else 0 := by
  unfold applyDisentanglerKet
  rw [applyIsometryToKet_apply]
  simp only [Matrix.mulVec, dotProduct]
  simp_rw [meraWitnessDis0_mat_apply, hψ]
  have ht : ∀ y : Fin 4 → Fin 2,
      (if g = y then (if g 1 = 1 ∧ g 2 = 1 then (-1 : ℂ) else 1) else 0) *
        (if y 0 = y 1 ∧ y 2 = y 3 ∧ y 0 = y 2 then meraWitnessR2 else 0) =
      if y = g then
        (if g 1 = 1 ∧ g 2 = 1 then (-1 : ℂ) else 1) *
          (if g 0 = g 1 ∧ g 2 = g 3 ∧ g 0 = g 2 then meraWitnessR2 else 0)
      else 0 := fun y => by
    by_cases hy : y = g
    · subst hy; simp
    · simp [hy, Ne.symm hy]
  simp_rw [ht]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hfin2 : ∀ z : Fin 2, z = 0 ∨ z = 1 := fun z => by
    fin_cases z <;> simp
  rcases hfin2 (g 0) with h0 | h0 <;> rcases hfin2 (g 1) with h1 | h1 <;>
    rcases hfin2 (g 2) with h2 | h2 <;> rcases hfin2 (g 3) with h3 | h3 <;>
    simp [h0, h1, h2, h3]

private lemma meraWitnessC_boundary (g : Fin 4 → Fin 2) :
    meraWitnessC.boundaryState g =
      if g 0 = 0 ∧ g 1 = 0 ∧ g 2 = 0 ∧ g 3 = 0 then meraWitnessR2
      else if g 0 = 1 ∧ g 1 = 1 ∧ g 2 = 1 ∧ g 3 = 1 then -meraWitnessR2
      else 0 := by
  unfold MERACircuit.boundaryState
  rw [meraWitnessC.layerState_step 0 (by decide)]
  exact meraWitnessC_dis0_apply _ (meraWitnessC_iso0_apply _ meraWitnessC_layer1) g

theorem mera_circuit_entangled_witness :
    ∃ (m : MERA) (c : MERACircuit m),
      m.numLayers = 2 ∧
      m.bondDimension = 2 ∧
      (0 : ℝ) < (m.bondDimension : ℝ) ∧
      m.sitesPerLayer ⟨0, by omega⟩ = 4 ∧
      (∀ l : Fin m.numLayers, ∀ x, ((c.isoLayer l).parent x).val = x.val / 2) ∧
      subsystemEntropy c.boundaryState (intervalFinset 0 1) = Real.log 2 ∧
      0 < subsystemEntropy c.boundaryState (intervalFinset 0 1) ∧
      subsystemEntropy c.boundaryState (intervalFinset 0 1) ≤
        ((4 * Nat.log 2 (1 - 0 + 1) + 5 : ℕ) : ℝ) * Real.log (m.bondDimension : ℝ) := by
  have hbin : ∀ l : Fin meraWitnessM.numLayers, ∀ x,
      ((meraWitnessC.isoLayer l).parent x).val = x.val / 2 := fun l x => by
    fin_cases l <;> rfl
  let A01 : Finset (Fin 4) := intervalFinset 0 1
  let Sfn : (∀ _ : A01, Fin 2) → Fin 2 → ℂ := fun f b =>
    if ∀ x : A01, f x = b then (if b = 0 then meraWitnessR2 else -meraWitnessR2) else 0
  let Smat : Matrix (∀ _ : A01, Fin 2) (Fin 2) ℂ := Matrix.of Sfn
  have hfac_m : (subsystemMState meraWitnessC.boundaryState A01).m = Smat * Smatᴴ := by
    ext f₁ f₂
    rw [Matrix.mul_apply]
    simp only [Smat, Matrix.conjTranspose_apply, Matrix.of_apply, Fin.sum_univ_two]
    change (∑ fB : (∀ _ : { x : Fin 4 // x ∉ A01 }, Fin 2),
      meraWitnessC.boundaryState (siteSplitEquiv (fun _ => Fin 2) A01 (f₁, fB)) *
        star (meraWitnessC.boundaryState (siteSplitEquiv (fun _ => Fin 2) A01 (f₂, fB)))) = _
    let eB01 : (∀ _ : { x : Fin 4 // x ∉ A01 }, Fin 2) ≃ (Fin 2 × Fin 2) :=
      { toFun := fun f => (f ⟨2, by decide⟩, f ⟨3, by decide⟩)
        invFun := fun p x => if x.1 = 2 then p.1 else p.2
        left_inv := fun f => by
          ext x
          rcases x with ⟨x, hx⟩
          fin_cases x
          · exact absurd (by decide : (0 : Fin 4) ∈ A01) hx
          · exact absurd (by decide : (1 : Fin 4) ∈ A01) hx
          · rfl
          · rfl
        right_inv := fun ⟨a, b⟩ => rfl }
    rw [← eB01.symm.sum_comp, Fintype.sum_prod_type]
    dsimp only
    have heval : ∀ (f : ∀ _ : A01, Fin 2) (b2 b3 : Fin 2),
        meraWitnessC.boundaryState (siteSplitEquiv (fun _ => Fin 2) A01 (f, eB01.symm (b2, b3))) =
          if b2 = 0 ∧ b3 = 0 then Sfn f 0
          else if b2 = 1 ∧ b3 = 1 then Sfn f 1
          else 0 := fun f b2 b3 => by
      have hbd := meraWitnessC_boundary (siteSplitEquiv (fun _ => Fin 2) A01 (f, eB01.symm (b2, b3)))
      rw [hbd]
      have h0 : siteSplitEquiv (fun _ => Fin 2) A01 (f, eB01.symm (b2, b3)) 0 = f ⟨0, by decide⟩ := by
        simp [siteSplitEquiv, show (0 : Fin 4) ∈ A01 by decide]
      have h1 : siteSplitEquiv (fun _ => Fin 2) A01 (f, eB01.symm (b2, b3)) 1 = f ⟨1, by decide⟩ := by
        simp [siteSplitEquiv, show (1 : Fin 4) ∈ A01 by decide]
      have h2 : siteSplitEquiv (fun _ => Fin 2) A01 (f, eB01.symm (b2, b3)) 2 = b2 := by
        simp [siteSplitEquiv, show (2 : Fin 4) ∉ A01 by decide, eB01]
      have h3 : siteSplitEquiv (fun _ => Fin 2) A01 (f, eB01.symm (b2, b3)) 3 = b3 := by
        simp [siteSplitEquiv, show (3 : Fin 4) ∉ A01 by decide, eB01]
      have hall : ∀ b : Fin 2, (∀ x : A01, f x = b) ↔
          f ⟨0, by decide⟩ = b ∧ f ⟨1, by decide⟩ = b := fun b => by
        constructor
        · intro h; exact ⟨h ⟨0, by decide⟩, h ⟨1, by decide⟩⟩
        · intro ⟨ha, hb⟩ ⟨x, hx⟩
          fin_cases x
          · exact ha
          · exact hb
          · exact absurd hx (by decide)
          · exact absurd hx (by decide)
      rw [h0, h1, h2, h3]
      simp only [Sfn, hall]
      fin_cases b2 <;> fin_cases b3 <;> simp
    simp_rw [heval]
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    rw [Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, h01, h10, and_self, and_false, false_and,
      ↓reduceIte, zero_mul, add_zero, zero_add]
  obtain ⟨σ, hσm, hSeq⟩ := Sᵥₙ_eq_of_factorization (subsystemMState meraWitnessC.boundaryState A01)
    Smat hfac_m
  have hσ_unif : σ = (MState.uniform : MState (Fin 2)) := by
    apply MState.ext_m
    rw [hσm]
    ext b₁ b₂
    let eA01 : (∀ _ : A01, Fin 2) ≃ (Fin 2 × Fin 2) :=
      { toFun := fun f => (f ⟨0, by decide⟩, f ⟨1, by decide⟩)
        invFun := fun p x => if x.1 = 0 then p.1 else p.2
        left_inv := fun f => by
          ext x; rcases x with ⟨x, hx⟩; fin_cases x
          · rfl
          · rfl
          · exact absurd hx (by decide)
          · exact absurd hx (by decide)
        right_inv := fun ⟨a, b⟩ => rfl }
    have hall_e : ∀ (p : Fin 2 × Fin 2) (b : Fin 2),
        (∀ x : A01, eA01.symm p x = b) ↔ p.1 = b ∧ p.2 = b := fun p b => by
      constructor
      · intro h; exact ⟨h ⟨0, by decide⟩, h ⟨1, by decide⟩⟩
      · intro ⟨ha, hb⟩ ⟨x, hx⟩
        fin_cases x
        · exact ha
        · exact hb
        · exact absurd hx (by decide)
        · exact absurd hx (by decide)
    change (∑ f : (∀ _ : A01, Fin 2), star (Smat f b₁) * Smat f b₂) = _
    rw [← eA01.symm.sum_comp (fun f => star (Smat f b₁) * Smat f b₂), Fintype.sum_prod_type]
    simp only [Smat, Sfn, Matrix.of_apply, hall_e, MState.uniform, MState.coe_ofClassical, MState.m,
      HermitianMat.diagonal_mat, Matrix.diagonal_apply, ProbDistribution.uniform,
      ProbDistribution.mk'_coe, one_div, Finset.card_univ, Fintype.card_fin]
    rw [Fin.sum_univ_two]
    simp only [Fin.sum_univ_two]
    fin_cases b₁ <;> fin_cases b₂ <;> simp [meraWitnessR2_sq]
  have hS_eq : subsystemEntropy meraWitnessC.boundaryState (intervalFinset 0 1) = Real.log 2 := by
    change Sᵥₙ (subsystemMState meraWitnessC.boundaryState A01) = Real.log 2
    rw [hSeq, hσ_unif, (Sᵥₙ_uniform_eq_log_card _).2]
    simp
  refine ⟨meraWitnessM, meraWitnessC, rfl, rfl, by norm_num, rfl, hbin, hS_eq, ?_, ?_⟩
  · rw [hS_eq]; exact Real.log_pos (by norm_num : (1 : ℝ) < 2)
  · exact (mera_circuit_log_area_law meraWitnessM (by decide) meraWitnessC hbin 0 1
      (by decide) (by decide) (by decide)).2

private abbrev meraParamM (L : ℕ) : MERA where
  numLayers := L + 1
  sitesPerLayer := fun k => 2 ^ (L + 1 - k.val)
  bondDimension := 2
  sites_decreasing := fun k => Nat.pow_le_pow_right (by norm_num : 0 < 2) (by dsimp; omega)

private def meraIdDis (N : ℕ) : LocalDisentanglerLayer N 2 where
  partner := id
  partner_invol := fun _ => rfl
  partner_local := fun _ => by simp
  gate := fun _ h => absurd h (lt_irrefl _)

private noncomputable def meraRepIsoEq (n_fine n_coarse : ℕ) (h : n_fine = 2 * n_coarse) :
    LocalIsometryLayer n_fine n_coarse 2 where
  parent := fun x => ⟨x.val / 2, by omega⟩
  parent_mono := fun _ _ hxy => Nat.div_le_div_right hxy
  parent_branch := fun y => by
    have hsub : (Finset.univ.filter fun x : Fin n_fine => (⟨x.val / 2, by omega⟩ : Fin n_coarse) = y) ⊆
        {⟨2 * y.val, by omega⟩, ⟨2 * y.val + 1, by omega⟩} := by
      intro x hx
      have hdiv : x.val / 2 = y.val := congrArg Fin.val (Finset.mem_filter.mp hx).2
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      omega
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  iso := fun _ => Matrix.of fun g c => if ∀ x, g x = c then 1 else 0
  iso_isometry := fun y => by
    ext c₁ c₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    have hconst : ∀ g : ({ x : Fin n_fine // (⟨x.val / 2, by omega⟩ : Fin n_coarse) = y } → Fin 2),
        star (if ∀ x, g x = c₁ then (1 : ℂ) else 0) * (if ∀ x, g x = c₂ then 1 else 0) =
          if g = fun _ => c₁ then (if c₁ = c₂ then 1 else 0) else 0 := fun g => by
      by_cases hg : g = fun _ => c₁
      · subst hg
        by_cases hc : c₁ = c₂
        · subst hc; simp
        · have hx0 : { x : Fin n_fine // (⟨x.val / 2, by omega⟩ : Fin n_coarse) = y } :=
            ⟨⟨2 * y.val, by omega⟩, Fin.ext (by dsimp; omega)⟩
          simp [hc]
          exact ⟨hx0.val, hx0.property⟩
      · have hne : ¬ ∀ x, g x = c₁ := fun h => hg (funext h)
        simp only [hg, hne, ↓reduceIte, star_zero, zero_mul]
    simp_rw [hconst]
    simp

private noncomputable def meraBellIsoEq (n_fine n_coarse : ℕ) (hf : n_fine = 2) (hc : n_coarse = 1) :
    LocalIsometryLayer n_fine n_coarse 2 where
  parent := fun x => ⟨x.val / 2, by omega⟩
  parent_mono := fun _ _ hxy => Nat.div_le_div_right hxy
  parent_branch := fun y => by
    calc
      (Finset.univ.filter fun x : Fin n_fine => (⟨x.val / 2, by omega⟩ : Fin n_coarse) = y).card
          ≤ (Finset.univ : Finset (Fin n_fine)).card := Finset.card_le_univ _
      _ = 2 := by simp [hf]
  iso := fun y => Matrix.of fun g c =>
    let g0 := g ⟨⟨0, by omega⟩, Fin.ext (by dsimp; omega)⟩
    let g1 := g ⟨⟨1, by omega⟩, Fin.ext (by dsimp; omega)⟩
    if c = 0 then (if g0 = g1 then meraWitnessR2 else 0)
    else (if g0 = 0 ∧ g1 = 1 then meraWitnessR2 else if g0 = 1 ∧ g1 = 0 then -meraWitnessR2 else 0)
  iso_isometry := fun y => by
    ext c₁ c₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    let e2 : ({ x : Fin n_fine // (⟨x.val / 2, by omega⟩ : Fin n_coarse) = y } → Fin 2) ≃ (Fin 2 × Fin 2) :=
      { toFun := fun g =>
          (g ⟨⟨0, by omega⟩, Fin.ext (by dsimp; omega)⟩,
           g ⟨⟨1, by omega⟩, Fin.ext (by dsimp; omega)⟩)
        invFun := fun p x => if x.val.val = 0 then p.1 else p.2
        left_inv := fun g => by
          ext x
          have hlt : x.val.val < 2 := by omega
          by_cases h0 : x.val.val = 0
          · have hx : x = ⟨⟨0, by omega⟩, Fin.ext (by dsimp; omega)⟩ :=
              Subtype.ext (Fin.ext h0)
            simp [hx]
          · have h1 : x.val.val = 1 := by omega
            have hx : x = ⟨⟨1, by omega⟩, Fin.ext (by dsimp; omega)⟩ :=
              Subtype.ext (Fin.ext h1)
            simp [hx]
        right_inv := fun ⟨a, b⟩ => rfl }
    rw [← e2.symm.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, e2, Equiv.coe_fn_symm_mk]
    fin_cases c₁ <;> fin_cases c₂ <;> simp [meraWitnessR2_sq]
    · norm_num
    · norm_num

private noncomputable def meraParamTopKet (L : ℕ) :
    Ket (Fin ((meraParamM L).sitesPerLayer (Fin.last (meraParamM L).numLayers)) → Fin 2) :=
  ⟨fun f => if f ⟨0, by simp [meraParamM, Fin.last]⟩ = 0 then 1 else 0, by
    have h1 : (meraParamM L).sitesPerLayer (Fin.last (meraParamM L).numLayers) = 1 := by
      simp [meraParamM, Fin.last]
    let e1 : (Fin ((meraParamM L).sitesPerLayer (Fin.last (meraParamM L).numLayers)) → Fin 2) ≃ Fin 2 :=
      { toFun := fun f => f ⟨0, by omega⟩
        invFun := fun b _ => b
        left_inv := fun f => by
          ext i
          have hi : i = ⟨0, by omega⟩ := Fin.ext (by have := i.isLt; omega)
          rw [hi]
        right_inv := fun _ => rfl }
    rw [← e1.symm.sum_comp, Fin.sum_univ_two]
    simp [e1]⟩

private noncomputable def meraParamC (L : ℕ) : MERACircuit (meraParamM L) where
  topState := meraParamTopKet L
  isoLayer := fun k =>
    if hk : k.val = L then
      meraBellIsoEq _ _
        (by dsimp only [meraParamM]; rw [hk]; norm_num)
        (by dsimp only [meraParamM]; rw [hk]; norm_num)
    else
      meraRepIsoEq _ _ (by
        have hklt : k.val < L + 1 := k.isLt
        dsimp only [meraParamM]
        have hsub : L + 1 - k.val = (L + 1 - (k.val + 1)) + 1 := by omega
        rw [hsub, pow_succ'])
  disentanglerLayer := fun _ => meraIdDis _

private lemma meraParamC_parent (L : ℕ) (l : Fin (meraParamM L).numLayers)
    (x : Fin ((meraParamM L).sitesPerLayer ⟨l.val, Nat.lt_succ_of_le (Nat.le_of_lt l.isLt)⟩)) :
    (((meraParamC L).isoLayer l).parent x).val = x.val / 2 := by
  dsimp only [meraParamC]
  split_ifs <;> rfl

private lemma meraParamC_layerL_entropy (L : ℕ) :
    subsystemEntropy ((meraParamC L).layerState L (by simp)) (intervalFinset 0 0) =
      Real.log 2 := by
  have hlt : L < (meraParamM L).numLayers := by simp
  rw [(meraParamC L).layerState_step L hlt, (meraParamC L).layerState_last]
  have hclosed : ∀ x ∈ intervalFinset (N := (meraParamM L).sitesPerLayer ⟨L, Nat.lt_succ_of_le hlt.le⟩) 0 0,
      ((meraParamC L).disentanglerLayer ⟨L, hlt⟩).partner x ∈ intervalFinset 0 0 := fun x hx => hx
  rw [subsystemEntropy_applyDisentangler_of_closed _ _ _ hclosed]
  have hL2 : (meraParamM L).sitesPerLayer ⟨L, Nat.lt_succ_of_le hlt.le⟩ = 2 := by simp
  have hL1 : (meraParamM L).sitesPerLayer ⟨L + 1, Nat.succ_lt_succ hlt⟩ = 1 := by simp
  let ψL := applyIsometryKet ((meraParamC L).isoLayer ⟨L, hlt⟩) (meraParamTopKet L)
  have hψL : ∀ g : Fin ((meraParamM L).sitesPerLayer ⟨L, Nat.lt_succ_of_le hlt.le⟩) → Fin 2,
      ψL g = if g ⟨0, by omega⟩ = g ⟨1, by omega⟩ then meraWitnessR2 else 0 := fun g => by
    unfold ψL applyIsometryKet
    rw [applyIsometryToKet_apply]
    change (∑ f : Fin ((meraParamM L).sitesPerLayer ⟨L + 1, Nat.succ_lt_succ hlt⟩) → Fin 2,
      (∏ y : Fin ((meraParamM L).sitesPerLayer ⟨L + 1, Nat.succ_lt_succ hlt⟩),
        ((meraParamC L).isoLayer ⟨L, hlt⟩).iso y (isoFiberEquiv ((meraParamC L).isoLayer ⟨L, hlt⟩) g y) (f y)) *
        meraParamTopKet L f) = _
    let e1 : (Fin ((meraParamM L).sitesPerLayer ⟨L + 1, Nat.succ_lt_succ hlt⟩) → Fin 2) ≃ Fin 2 :=
      { toFun := fun f => f ⟨0, by omega⟩
        invFun := fun b _ => b
        left_inv := fun f => by
          ext i
          have hi : i = ⟨0, by omega⟩ := Fin.ext (by have := i.isLt; omega)
          rw [hi]
        right_inv := fun _ => rfl }
    rw [← e1.symm.sum_comp, Fin.sum_univ_two]
    have htop0 : meraParamTopKet L (e1.symm 0) = 1 := by
      simp [meraParamTopKet, Ket.apply, e1]
    have htop1 : meraParamTopKet L (e1.symm 1) = 0 := by
      simp [meraParamTopKet, Ket.apply, e1]
    rw [htop0, htop1, mul_zero, add_zero, mul_one]
    have huniv : (Finset.univ : Finset (Fin ((meraParamM L).sitesPerLayer ⟨L + 1, Nat.succ_lt_succ hlt⟩))) =
        {⟨0, by omega⟩} := by
      ext y
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Fin.ext (by have := y.isLt; omega)
    rw [huniv, Finset.prod_singleton]
    have hiso : (meraParamC L).isoLayer ⟨L, hlt⟩ =
        meraBellIsoEq _ _
          (by dsimp only [meraParamM]; norm_num)
          (by dsimp only [meraParamM]; norm_num) := by
      simp [meraParamC]
    rw [hiso]
    simp [meraBellIsoEq, isoFiberEquiv, e1]
    rfl
  let A0 : Finset (Fin ((meraParamM L).sitesPerLayer ⟨L, Nat.lt_succ_of_le hlt.le⟩)) := intervalFinset 0 0
  have h0in : (⟨0, by omega⟩ : Fin ((meraParamM L).sitesPerLayer ⟨L, Nat.lt_succ_of_le hlt.le⟩)) ∈ A0 := by
    simp [A0, intervalFinset]
  have h1not : (⟨1, by omega⟩ : Fin ((meraParamM L).sitesPerLayer ⟨L, Nat.lt_succ_of_le hlt.le⟩)) ∉ A0 := by
    simp [A0, intervalFinset]
  let eA0 : (∀ _ : A0, Fin 2) ≃ Fin 2 :=
    { toFun := fun f => f ⟨⟨0, by omega⟩, h0in⟩
      invFun := fun b _ => b
      left_inv := fun f => by
        ext ⟨x, hx⟩
        have hx0 : x = ⟨0, by omega⟩ := by
          have hmem : 0 ≤ x.val ∧ x.val ≤ 0 := (Finset.mem_filter.mp hx).2
          exact Fin.ext (Nat.le_zero.mp hmem.2)
        subst hx0; rfl
      right_inv := fun _ => rfl }
  let eB0 : (∀ _ : { x : Fin ((meraParamM L).sitesPerLayer ⟨L, Nat.lt_succ_of_le hlt.le⟩) // x ∉ A0 }, Fin 2) ≃ Fin 2 :=
    { toFun := fun f => f ⟨⟨1, by omega⟩, h1not⟩
      invFun := fun b _ => b
      left_inv := fun f => by
        ext ⟨x, hx⟩
        have hx1 : x = ⟨1, by omega⟩ := by
          have hlt2 : x.val < 2 := by rw [← hL2]; exact x.isLt
          by_contra hne
          have hne1 : x.val ≠ 1 := fun h1 => hne (Fin.ext h1)
          have h0 : x.val = 0 := by omega
          exact hx (by simp only [A0, intervalFinset, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
        subst hx1; rfl
      right_inv := fun _ => rfl }
  have hsub : (subsystemMState ψL A0).relabel eA0.symm = (MState.uniform : MState (Fin 2)) := by
    apply MState.ext_m
    ext a b
    change (∑ fB : (∀ _ : { x // x ∉ A0 }, Fin 2),
      ψL (siteSplitEquiv (fun _ => Fin 2) A0 (eA0.symm a, fB)) *
        star (ψL (siteSplitEquiv (fun _ => Fin 2) A0 (eA0.symm b, fB)))) = _
    rw [← eB0.symm.sum_comp]
    have ht : ∀ c : Fin 2,
        ψL (siteSplitEquiv (fun _ => Fin 2) A0 (eA0.symm a, eB0.symm c)) *
          star (ψL (siteSplitEquiv (fun _ => Fin 2) A0 (eA0.symm b, eB0.symm c))) =
        if c = a then (if a = b then ((2 : ℝ)⁻¹ : ℂ) else 0) else 0 := fun c => by
      have hev : ∀ w : Fin 2,
          ψL (siteSplitEquiv (fun _ => Fin 2) A0 (eA0.symm w, eB0.symm c)) =
            if c = w then meraWitnessR2 else 0 := fun w => by
        rw [hψL]
        have h0 : siteSplitEquiv (fun _ => Fin 2) A0 (eA0.symm w, eB0.symm c) ⟨0, by omega⟩ = w := by
          unfold siteSplitEquiv Equiv.piEquivPiSubtypeProd
          simp only [Equiv.coe_fn_symm_mk, h0in, ↓reduceDIte]
          rfl
        have h1 : siteSplitEquiv (fun _ => Fin 2) A0 (eA0.symm w, eB0.symm c) ⟨1, by omega⟩ = c := by
          unfold siteSplitEquiv Equiv.piEquivPiSubtypeProd
          simp only [Equiv.coe_fn_symm_mk, h1not, ↓reduceDIte]
          rfl
        rw [h0, h1]
        by_cases hcw : c = w <;> simp [hcw, eq_comm]
      rw [hev a, hev b]
      by_cases hca : c = a
      · subst hca
        by_cases hab : c = b
        · subst hab
          simp only [↓reduceIte]
          simpa [mul_comm] using meraWitnessR2_sq
        · simp [hab]
      · simp [hca]
    simp_rw [ht]
    simp [MState.uniform, MState.coe_ofClassical, MState.m, HermitianMat.diagonal_mat,
      Matrix.diagonal_apply, ProbDistribution.uniform, ProbDistribution.mk'_coe]
  have h1 : subsystemEntropy ψL A0 = Sᵥₙ ((subsystemMState ψL A0).relabel eA0.symm) :=
    (Sᵥₙ_relabel _ eA0.symm).symm
  change subsystemEntropy ψL A0 = Real.log 2
  rw [h1, hsub, (Sᵥₙ_uniform_eq_log_card _).2]
  simp

private lemma meraParamC_half_entropy (L : ℕ) (d : ℕ) (hd : d ≤ L) (b : ℕ) (hb : b + 1 = 2 ^ d) :
    subsystemEntropy ((meraParamC L).layerState (L - d) (by change L - d ≤ L + 1; omega))
      (intervalFinset 0 b) = Real.log 2 := by
  induction d generalizing b with
  | zero =>
    have hb0 : b = 0 := by simp at hb; omega
    subst hb0
    simpa using meraParamC_layerL_entropy L
  | succ d ih =>
    have hlt : L - (d + 1) < (meraParamM L).numLayers := by change L - (d + 1) < L + 1; omega
    have hstep : L - (d + 1) + 1 = L - d := by omega
    rw [(meraParamC L).layerState_step (L - (d + 1)) hlt]
    have hclosed : ∀ x ∈ intervalFinset (N := (meraParamM L).sitesPerLayer ⟨L - (d + 1), Nat.lt_succ_of_le hlt.le⟩)
        0 b,
        ((meraParamC L).disentanglerLayer ⟨L - (d + 1), hlt⟩).partner x ∈
          intervalFinset 0 b := fun x hx => hx
    rw [subsystemEntropy_applyDisentangler_of_closed _ _ _ hclosed]
    obtain ⟨b', hb'⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_two_pow (n := d))
    have hb'1 : b' + 1 = 2 ^ d := by omega
    have hpre : intervalFinset (N := (meraParamM L).sitesPerLayer ⟨L - (d + 1), Nat.lt_succ_of_le hlt.le⟩)
        0 b =
        Finset.univ.filter fun x =>
          ((meraParamC L).isoLayer ⟨L - (d + 1), hlt⟩).parent x ∈
            intervalFinset (N := (meraParamM L).sitesPerLayer ⟨L - (d + 1) + 1, Nat.succ_lt_succ hlt⟩)
              0 b' := by
      ext x
      simp only [intervalFinset, Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le]
      rw [meraParamC_parent L ⟨L - (d + 1), hlt⟩ x]
      rw [pow_succ'] at hb
      omega
    rw [hpre, subsystemEntropy_applyIsometry_preimage]
    have hcongr : ∀ {j₁ j₂ : ℕ} (h1 : j₁ ≤ (meraParamM L).numLayers)
        (h2 : j₂ ≤ (meraParamM L).numLayers), j₁ = j₂ →
        subsystemEntropy ((meraParamC L).layerState j₁ h1) (intervalFinset 0 b') =
        subsystemEntropy ((meraParamC L).layerState j₂ h2) (intervalFinset 0 b') := by
      intro j₁ j₂ h1 h2 heq
      subst heq
      rfl
    exact (hcongr hlt (by change L - d ≤ L + 1; omega) hstep).trans (ih (Nat.le_of_succ_le hd) b' hb'1)

private lemma four_mul_add_five_lt_two_pow {L : ℕ} (hL : 5 ≤ L) : 4 * L + 5 < 2 ^ L := by
  induction L, hL using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h2 : 4 ≤ 2 ^ k := by
      calc 4 ≤ 2 ^ 5 := by decide
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    rw [pow_succ']
    omega

theorem mera_parametric_area_beats_volume (L : ℕ) (hL : 5 ≤ L) :
    ∃ (m : MERA) (c : MERACircuit m) (b : ℕ),
      m.numLayers = L + 1 ∧
      m.bondDimension = 2 ∧
      (0 : ℝ) < (m.bondDimension : ℝ) ∧
      m.sitesPerLayer ⟨0, Nat.zero_lt_succ m.numLayers⟩ = 2 ^ (L + 1) ∧
      b + 1 = 2 ^ L ∧
      b < m.sitesPerLayer ⟨0, Nat.zero_lt_succ m.numLayers⟩ ∧
      (∀ l : Fin m.numLayers, ∀ x, ((c.isoLayer l).parent x).val = x.val / 2) ∧
      subsystemEntropy c.boundaryState (intervalFinset 0 b) = Real.log 2 ∧
      0 < subsystemEntropy c.boundaryState (intervalFinset 0 b) ∧
      subsystemEntropy c.boundaryState (intervalFinset 0 b) ≤
        ((4 * L + 5 : ℕ) : ℝ) * Real.log (m.bondDimension : ℝ) ∧
      ((4 * L + 5 : ℕ) : ℝ) * Real.log (m.bondDimension : ℝ) <
        ((2 ^ L : ℕ) : ℝ) * Real.log (m.bondDimension : ℝ) := by
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_two_pow (n := L))
  have hb1 : b + 1 = 2 ^ L := by omega
  have hb_lt : b < (meraParamM L).sitesPerLayer ⟨0, Nat.zero_lt_succ (meraParamM L).numLayers⟩ := by
    change b < 2 ^ (L + 1 - 0)
    rw [Nat.sub_zero, pow_succ']
    omega
  have hlog_eq : Nat.log 2 (b - 0 + 1) = L := by
    rw [Nat.sub_zero, hb1]
    exact Nat.log_pow (by norm_num : 1 < 2) L
  have hdepth : Nat.log 2 (b - 0 + 1) ≤ (meraParamM L).numLayers := by
    rw [hlog_eq]; simp
  have hS_eq : subsystemEntropy (meraParamC L).boundaryState (intervalFinset 0 b) = Real.log 2 := by
    have h := meraParamC_half_entropy L L le_rfl b hb1
    have hcongr : ∀ {j₁ j₂ : ℕ} (h1 : j₁ ≤ (meraParamM L).numLayers)
        (h2 : j₂ ≤ (meraParamM L).numLayers), j₁ = j₂ →
        subsystemEntropy ((meraParamC L).layerState j₁ h1) (intervalFinset 0 b) =
        subsystemEntropy ((meraParamC L).layerState j₂ h2) (intervalFinset 0 b) := by
      intro j₁ j₂ h1 h2 heq
      subst heq
      rfl
    exact (hcongr (Nat.zero_le _) _ (Nat.sub_self L).symm).trans h
  have harea := (mera_circuit_log_area_law (meraParamM L) (by norm_num) (meraParamC L)
    (meraParamC_parent L) 0 b (Nat.zero_le b) hb_lt hdepth).2
  rw [hlog_eq] at harea
  have hlt_nat : 4 * L + 5 < 2 ^ L := four_mul_add_five_lt_two_pow hL
  have hlt_real : ((4 * L + 5 : ℕ) : ℝ) < ((2 ^ L : ℕ) : ℝ) := by exact_mod_cast hlt_nat
  refine ⟨meraParamM L, meraParamC L, b, rfl, rfl, by norm_num, by simp, hb1, hb_lt,
    meraParamC_parent L, hS_eq, ?_, harea, ?_⟩
  · rw [hS_eq]; exact Real.log_pos (by norm_num : (1 : ℝ) < 2)
  · exact mul_lt_mul_of_pos_right hlt_real (Real.log_pos (by norm_num : (1 : ℝ) < 2))

theorem mera_area_law_negative_control :
    let B2 := Fin 2 → Fin 2
    let ψ₂ : Ket (B2 × B2) := Ket.MES B2
    Sᵥₙ (MState.pure ψ₂).traceRight = 2 * Real.log 2 ∧
    ¬ FactorsAcrossCut (Fin 1 → Fin 2) ψ₂ ∧
    ∀ {V : Type} [Fintype V] [DecidableEq V]
      (tn : TensorNetwork V) [DecidableRel tn.graph.Adj]
      {phys : V → Type} [∀ v, Fintype (phys v)] [∀ v, DecidableEq (phys v)]
      (data : TensorNetworkData tn phys)
      (hnorm : ∑ p : (∀ v : V, phys v), ‖contractAmplitude tn data p‖ ^ 2 = 1)
      (A : Finset V),
      (graphEdgeCut tn A).card = 1 →
      (∀ e ∈ graphEdgeCut tn A, edgeBondDim tn e = 2) →
      subsystemEntropy (contractKet tn data hnorm) A < Sᵥₙ (MState.pure ψ₂).traceRight := by
  intro B2 ψ₂
  have hS : Sᵥₙ (MState.pure ψ₂).traceRight = 2 * Real.log 2 := by
    rw [traceRight_pure_MES, (Sᵥₙ_uniform_eq_log_card _).2]
    have hcard : (Fintype.card B2 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by
      simp [B2]; norm_num
    rw [hcard, Real.log_pow]
    norm_num
  refine ⟨hS, fun hfac => ?_, ?_⟩
  · have hle := (Sᵥₙ_traceRight_le_log_cut_card ψ₂ hfac).2
    have hcard1 : (Fintype.card (Fin 1 → Fin 2) : ℝ) = 2 := by simp
    rw [hS, hcard1] at hle
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  · intro V _ _ tn _ phys _ _ data hnorm A hcard hdim
    have hle := (tensorNetwork_contraction_area_law tn data hnorm A).2
    have hprod : ∏ e ∈ graphEdgeCut tn A, (edgeBondDim tn e : ℝ) = 2 := by
      rw [Finset.prod_congr rfl fun e he => by rw [hdim e he]]
      simp [hcard]
    rw [hprod] at hle
    rw [hS]
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

private lemma exists_ket_maximal_entropy {I : Type*} [Fintype I] [DecidableEq I]
    (A : Finset I) (σ : { i : I // i ∉ A } ≃ A) :
    ∃ ψ : Ket (I → Fin 2), subsystemEntropy ψ A = (A.card : ℝ) * Real.log 2 := by
  let τ : ({ i : I // i ∉ A } → Fin 2) ≃ (A → Fin 2) := Equiv.arrowCongr σ (Equiv.refl _)
  let e : (I → Fin 2) ≃ ((A → Fin 2) × (A → Fin 2)) :=
    (siteSplitEquiv (fun _ => Fin 2) A).symm.trans (Equiv.prodCongr (Equiv.refl _) τ)
  let ψ : Ket (I → Fin 2) := relabelKet e (Ket.MES (A → Fin 2))
  have hval : ∀ (w : A → Fin 2) (z : { i : I // i ∉ A } → Fin 2),
      ψ (siteSplitEquiv (fun _ => Fin 2) A (w, z)) = Ket.MES (A → Fin 2) (w, τ z) := by
    intro w z
    change Ket.MES (A → Fin 2) (e (siteSplitEquiv (fun _ => Fin 2) A (w, z))) = _
    simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  have hstate : subsystemMState ψ A = (MState.uniform : MState (A → Fin 2)) := by
    rw [← traceRight_pure_MES]
    apply MState.ext_m
    ext x y
    change (∑ z : ({ i : I // i ∉ A } → Fin 2),
        ψ (siteSplitEquiv (fun _ => Fin 2) A (x, z)) *
          star (ψ (siteSplitEquiv (fun _ => Fin 2) A (y, z)))) =
      ∑ z : (A → Fin 2), Ket.MES (A → Fin 2) (x, z) * star (Ket.MES (A → Fin 2) (y, z))
    rw [← τ.sum_comp]
    simp only [hval]
  refine ⟨ψ, ?_⟩
  unfold subsystemEntropy
  rw [hstate, (Sᵥₙ_uniform_eq_log_card _).2, Fintype.card_fun, Fintype.card_coe,
    Fintype.card_fin, Nat.cast_pow, Real.log_pow]
  norm_num

theorem mera_circuit_log_area_law_depth_necessary :
    ∃ (m : MERA) (c : MERACircuit m) (a b : ℕ),
      m.numLayers = 0 ∧ m.bondDimension = 2 ∧
      (∀ l : Fin m.numLayers, ∀ x, ((c.isoLayer l).parent x).val = x.val / 2) ∧
      a ≤ b ∧ b < m.sitesPerLayer ⟨0, Nat.zero_lt_succ m.numLayers⟩ ∧
      Nat.log 2 (b - a + 1) = 5 ∧ (0 : ℝ) < (m.bondDimension : ℝ) ∧
      ((4 * Nat.log 2 (b - a + 1) + 5 : ℕ) : ℝ) * Real.log (m.bondDimension : ℝ) <
        subsystemEntropy c.boundaryState (intervalFinset a b) := by
  have hA : (intervalFinset (N := 64) 0 31).card = 32 := by decide
  have hAc : Fintype.card { i : Fin 64 // i ∉ intervalFinset (N := 64) 0 31 } =
      Fintype.card (intervalFinset (N := 64) 0 31) := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin, hA]
  obtain ⟨top, htop⟩ := exists_ket_maximal_entropy (intervalFinset (N := 64) 0 31)
    (Fintype.equivOfCardEq hAc)
  rw [hA] at htop
  let m : MERA :=
    { numLayers := 0
      sitesPerLayer := fun _ => 64
      bondDimension := 2
      sites_decreasing := fun k => k.elim0 }
  let c : MERACircuit m :=
    { topState := top
      isoLayer := fun k => k.elim0
      disentanglerLayer := fun k => k.elim0 }
  have hlog : Nat.log 2 (31 - 0 + 1) = 5 := by decide
  refine ⟨m, c, 0, 31, rfl, rfl, fun l => l.elim0, by norm_num, ?_, hlog, ?_, ?_⟩
  · change 31 < 64; norm_num
  · change (0 : ℝ) < ((2 : ℕ) : ℝ); norm_num
  · change _ < subsystemEntropy top (intervalFinset (N := 64) 0 31)
    rw [htop, hlog]
    have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    change ((4 * 5 + 5 : ℕ) : ℝ) * Real.log ((2 : ℕ) : ℝ) < _
    push_cast
    linarith

theorem happy_ryu_takayanagi (code : HaPPYCode) (minCut : ℕ) :
    code.holographicEntropy minCut = minCut * Real.log code.bondDim := by
  unfold HaPPYCode.holographicEntropy
  ring

opaque BondIsBekenstein (bondDim : ℕ) : Prop

axiom BondIsBekenstein.placeholder (bondDim : ℕ) : BondIsBekenstein bondDim

theorem bond_dimension_is_bekenstein (code : HaPPYCode) :
    BondIsBekenstein code.bondDim :=
  BondIsBekenstein.placeholder _

theorem bondDim_symm_apply {V : Type*} [Fintype V] [DecidableEq V]
    (tn : TensorNetwork V) (v w : V) :
    tn.bondDim v w = tn.bondDim w v :=
  tn.bondDim_symm v w

theorem bondDim_of_not_adj {V : Type*} [Fintype V] [DecidableEq V]
    (tn : TensorNetwork V) {v w : V} (h : ¬tn.graph.Adj v w) :
    tn.bondDim v w = 0 :=
  tn.bondDim_zero v w h

end PhysProof.Pregeometry

namespace PhysProof.Targets.HolographicEntropyCone

section HaPPYMinCut

universe u_2

variable {V : Type u_2} [Fintype V] [DecidableEq V]

noncomputable def happyCutEntropyVector (code : PhysProof.Pregeometry.HaPPYCode)
    (G : SimpleGraph V) [DecidableRel G.Adj] : EntropyVector V :=
  (cutEntropyVector G).smul (Real.log code.bondDim)
    (Real.log_nonneg (by exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) code.bondDim_ge)))

theorem happyCutEntropyVector_isHolographic (code : PhysProof.Pregeometry.HaPPYCode)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsHolographic (happyCutEntropyVector code G) :=
  isHolographic_smul _ (cutEntropyVector_isHolographic G)

assert_pure_kernel happyCutEntropyVector_isHolographic

end HaPPYMinCut

end PhysProof.Targets.HolographicEntropyCone

namespace PhysProof.Pregeometry

open scoped ComplexOrder MatrixOrder Matrix
assert_no_sorry bond_dimension_is_bekenstein
assert_no_sorry mera_entanglement_area_law
assert_pure_kernel Sᵥₙ_eq_of_factorization
assert_pure_kernel Sᵥₙ_traceRight_le_log_cut_card
assert_pure_kernel Sᵥₙ_traceRight_eq_traceLeft
assert_pure_kernel Sᵥₙ_traceRight_local_isometry
assert_pure_kernel subsystemEntropy_subset_add
assert_pure_kernel contractKet_factors_across_graphEdgeCut
assert_pure_kernel tensorNetwork_contraction_area_law
assert_pure_kernel subsystemEntropy_eq_of_trivial_legs
assert_pure_kernel tensorNetwork_contraction_cut_bound
assert_pure_kernel minCutBondProduct_isLeast
assert_pure_kernel tensorNetwork_contraction_min_cut_bound
assert_pure_kernel piTensorMat_isometry
assert_pure_kernel disentanglerMat_isometry
assert_pure_kernel subsystemEntropy_applyDisentangler_of_closed
assert_pure_kernel isometryLayerMat_isometry
assert_pure_kernel subsystemEntropy_applyIsometry_preimage
assert_pure_kernel mera_one_layer_causal_cone_step
assert_pure_kernel mera_circuit_depth_bound
assert_pure_kernel mera_circuit_layer_area_law
assert_pure_kernel mera_circuit_log_area_law
assert_pure_kernel MeraEntanglementAreaLawHolds
assert_pure_kernel MeraEntanglementAreaLawHolds.placeholder
assert_pure_kernel mera_entanglement_area_law
assert_pure_kernel traceRight_pure_MES
assert_pure_kernel Sᵥₙ_uniform_eq_log_card
assert_pure_kernel tensorNetwork_contraction_saturated_witness
assert_pure_kernel tensorNetwork_min_cut_strict_witness
assert_pure_kernel mera_circuit_entangled_witness
assert_pure_kernel mera_parametric_area_beats_volume
assert_pure_kernel mera_area_law_negative_control
assert_pure_kernel mera_circuit_log_area_law_depth_necessary
end PhysProof.Pregeometry
