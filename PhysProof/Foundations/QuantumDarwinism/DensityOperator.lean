import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic
import PhysProof.Physics.Quantum.HilbertSpaceQM
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel
import PhysProof.QuantumInfo.MState
import PhysProof.QuantumInfo.VonNeumann
import PhysProof.QuantumInfo.SSA

/-! Density Operators — Density matrices, partial trace, von Neumann entropy, and strong subadditivity. -/

set_option linter.style.longLine false

namespace PhysProof

namespace QuantumDarwinism

structure DensityOperator (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] where
  op : H →ₗ[ℂ] H
  hermitian : ∀ (φ ψ : H),
    @inner ℂ H _ φ (op ψ) = @inner ℂ H _ (op φ) ψ
  pos : ∀ (ψ : H), 0 ≤ (@inner ℂ H _ ψ (op ψ)).re
  trace_one : LinearMap.trace ℂ H op = 1

theorem DensityOperator.op_injective {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {ρ σ : DensityOperator H} (h : ρ.op = σ.op) : ρ = σ := by
  obtain ⟨op₁, h₁, p₁, t₁⟩ := ρ
  obtain ⟨op₂, h₂, p₂, t₂⟩ := σ
  obtain rfl : op₁ = op₂ := h
  rfl

def DensityOperator.IsPure {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (ρ : DensityOperator H) : Prop :=
  ρ.op.comp ρ.op = ρ.op

noncomputable def pureStateDensity {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H]
    (ψ : H) (_hψ : ‖ψ‖ = 1) : DensityOperator H where
  op := {
    toFun := fun φ => (@inner ℂ H _ ψ φ) • ψ
    map_add' := by
      intro x y; simp [inner_add_right, add_smul]
    map_smul' := by
      intro c x; simp [inner_smul_right, smul_smul]
  }
  hermitian := by
    intro φ χ
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [inner_smul_right, inner_smul_left, inner_conj_symm, mul_comm]
  pos := by
    intro φ
    simp only [LinearMap.coe_mk, AddHom.coe_mk, inner_smul_right]
    rw [← inner_conj_symm (𝕜 := ℂ) ψ φ, mul_comm]
    show 0 ≤ RCLike.re (@inner ℂ H _ φ ψ * (starRingEnd ℂ) (@inner ℂ H _ φ ψ))
    rw [RCLike.re_eq_norm_of_mul_conj]
    exact norm_nonneg _
  trace_one := by
    set b := stdOrthonormalBasis ℂ H
    rw [LinearMap.trace_eq_sum_inner _ b]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, inner_smul_right]
    rw [OrthonormalBasis.sum_inner_mul_inner b ψ ψ,
        inner_self_eq_norm_sq_to_K, _hψ]
    simp

theorem pureStateDensity_isPure {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H]
    (ψ : H) (hψ : ‖ψ‖ = 1) :
    (pureStateDensity ψ hψ).IsPure := by
  unfold DensityOperator.IsPure pureStateDensity
  simp only
  ext φ
  simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
    inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hψ]
  simp

theorem DensityOperator.isSymmetric {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (ρ : DensityOperator H) :
    ρ.op.IsSymmetric :=
  fun x y => (ρ.hermitian x y).symm

theorem DensityOperator.isPositive {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (ρ : DensityOperator H) :
    ρ.op.IsPositive :=
  ⟨ρ.isSymmetric, fun x => by rw [ρ.isSymmetric x x]; exact ρ.pos x⟩

noncomputable def vonNeumannEntropy
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (ρ : DensityOperator H) : ℝ :=
  let n := Module.finrank ℂ H
  let hn : Module.finrank ℂ H = n := rfl
  let eigs := ρ.isSymmetric.eigenvalues hn
  ∑ i : Fin n, Real.negMulLog (eigs i)

theorem vonNeumannEntropy_nonneg
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (ρ : DensityOperator H) :
    0 ≤ vonNeumannEntropy ρ := by
  unfold vonNeumannEntropy
  apply Finset.sum_nonneg
  intro i _
  apply Real.negMulLog_nonneg
  ·
    exact ρ.isPositive.nonneg_eigenvalues rfl i
  ·
    have hnn : ∀ j, (0 : ℝ) ≤ ρ.isSymmetric.eigenvalues rfl j :=
      fun j => ρ.isPositive.nonneg_eigenvalues rfl j
    have htrace : ∑ j, ρ.isSymmetric.eigenvalues rfl j = 1 := by
      have h := ρ.isSymmetric.re_trace_eq_sum_eigenvalues (n := Module.finrank ℂ H) rfl
      rw [ρ.trace_one] at h
      simpa using h.symm
    have hle : ρ.isSymmetric.eigenvalues rfl i ≤
        ∑ j, ρ.isSymmetric.eigenvalues rfl j :=
      Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
    linarith

theorem vonNeumannEntropy_zero_iff_pure
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (ρ : DensityOperator H) :
    vonNeumannEntropy ρ = 0 ↔ ρ.IsPure := by
  set n := Module.finrank ℂ H
  set hn : Module.finrank ℂ H = n := rfl
  set eigs := ρ.isSymmetric.eigenvalues hn
  set b := ρ.isSymmetric.eigenvectorBasis hn
  have hnn : ∀ i, (0 : ℝ) ≤ eigs i := fun i => ρ.isPositive.nonneg_eigenvalues rfl i
  have hle : ∀ i, eigs i ≤ 1 := by
    intro i
    have htrace : ∑ j, eigs j = 1 := by
      have h := ρ.isSymmetric.re_trace_eq_sum_eigenvalues (n := n) rfl
      rw [ρ.trace_one] at h; simpa using h.symm
    calc eigs i ≤ ∑ j, eigs j :=
          Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
      _ = 1 := htrace
  have htrace : ∑ j, eigs j = 1 := by
    have h := ρ.isSymmetric.re_trace_eq_sum_eigenvalues (n := n) rfl
    rw [ρ.trace_one] at h; simpa using h.symm
  have negMulLog_zero_iff : ∀ i, Real.negMulLog (eigs i) = 0 ↔ eigs i = 0 ∨ eigs i = 1 := by
    intro i
    constructor
    · intro h
      unfold Real.negMulLog at h
      simp only [neg_mul, neg_eq_zero] at h
      rcases mul_eq_zero.mp h with heq | hlog
      · left; exact heq
      · rw [Real.log_eq_zero] at hlog
        rcases hlog with h0 | h1 | hm1
        · left; exact h0
        · right; exact h1
        · linarith [hnn i]
    · rintro (h | h) <;> simp [h]
  have sq_eq_of_zero_or_one : ∀ i, (eigs i = 0 ∨ eigs i = 1) → eigs i ^ 2 = eigs i := by
    intro i h; rcases h with h | h <;> simp [h]
  have zero_or_one_of_sq_eq : ∀ i, eigs i ^ 2 = eigs i → (eigs i = 0 ∨ eigs i = 1) := by
    intro i h
    have : eigs i * (eigs i - 1) = 0 := by nlinarith [h]
    rcases mul_eq_zero.mp this with h0 | h1
    · left; exact h0
    · right; linarith
  constructor
  ·
    intro hS
    unfold vonNeumannEntropy at hS
    have hall : ∀ i, Real.negMulLog (eigs i) = 0 := by
      have hnn' : ∀ i ∈ Finset.univ, 0 ≤ Real.negMulLog (eigs i) :=
        fun i _ => Real.negMulLog_nonneg (hnn i) (hle i)
      exact fun i => (Finset.sum_eq_zero_iff_of_nonneg hnn').mp hS i (Finset.mem_univ i)
    have h01 : ∀ i, eigs i = 0 ∨ eigs i = 1 := fun i => (negMulLog_zero_iff i).mp (hall i)
    unfold DensityOperator.IsPure
    apply b.toBasis.ext
    intro i
    simp only [LinearMap.comp_apply]
    have happ : ρ.op (b i) = (eigs i : ℂ) • b i :=
      ρ.isSymmetric.apply_eigenvectorBasis hn i
    rw [show b.toBasis i = b i from rfl]
    rw [happ, map_smul, happ, smul_smul]
    congr 1
    have hsq : eigs i ^ 2 = eigs i := sq_eq_of_zero_or_one i (h01 i)
    have : (eigs i : ℝ) * eigs i = eigs i := by nlinarith [hsq]
    exact_mod_cast this
  ·
    intro hpure
    unfold vonNeumannEntropy
    apply Finset.sum_eq_zero
    intro i _
    apply (negMulLog_zero_iff i).mpr
    apply zero_or_one_of_sq_eq
    have happ : ρ.op (b i) = (eigs i : ℂ) • b i :=
      ρ.isSymmetric.apply_eigenvectorBasis hn i
    have hcomp : (ρ.op.comp ρ.op) (b i) = ρ.op (b i) := by
      unfold DensityOperator.IsPure at hpure; rw [hpure]
    simp only [LinearMap.comp_apply] at hcomp
    rw [happ, map_smul, happ, smul_smul] at hcomp
    have hbi : (b : Fin n → H) i ≠ 0 :=
      (ρ.isSymmetric.hasEigenvector_eigenvectorBasis hn i).2
    have hceq : (eigs i : ℂ) * (eigs i : ℂ) = (eigs i : ℂ) := by
      by_contra h
      have hsub : ((eigs i : ℂ) * (eigs i : ℂ) - (eigs i : ℂ)) • b i = 0 := by
        rw [sub_smul, hcomp, sub_self]
      rw [smul_eq_zero] at hsub
      exact hsub.elim (fun hc => h (sub_eq_zero.mp hc)) hbi
    have hre : eigs i * eigs i = eigs i := by
      have : (↑(eigs i * eigs i) : ℂ) = ↑(eigs i) := by
        push_cast; exact hceq
      exact_mod_cast this
    nlinarith [hre]

open scoped TensorProduct

variable {H_A H_B : Type*}
  [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [FiniteDimensional ℂ H_A]
  [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [FiniteDimensional ℂ H_B]

noncomputable def partialTraceRight
    (T : (H_A ⊗[ℂ] H_B) →ₗ[ℂ] (H_A ⊗[ℂ] H_B)) : H_A →ₗ[ℂ] H_A :=
  let bA := stdOrthonormalBasis ℂ H_A
  let bB := stdOrthonormalBasis ℂ H_B
  ∑ j : Fin (Module.finrank ℂ H_B), {
    toFun := fun ψ => ∑ a : Fin (Module.finrank ℂ H_A),
      @inner ℂ (H_A ⊗[ℂ] H_B) _
        (bA a ⊗ₜ[ℂ] bB j)
        (T (ψ ⊗ₜ[ℂ] bB j)) • bA a
    map_add' := by
      intro x y
      simp only [TensorProduct.add_tmul, map_add, inner_add_right, add_smul]
      rw [← Finset.sum_add_distrib]
    map_smul' := by
      intro c x
      simp only [RingHom.id_apply]
      have hrew : ∀ a, @inner ℂ (H_A ⊗[ℂ] H_B) _
          (bA a ⊗ₜ[ℂ] bB j)
          (T ((c • x) ⊗ₜ[ℂ] bB j)) • bA a =
        c • (@inner ℂ (H_A ⊗[ℂ] H_B) _
          (bA a ⊗ₜ[ℂ] bB j)
          (T (x ⊗ₜ[ℂ] bB j)) • bA a) := by
        intro a
        have h1 : (c • x) ⊗ₜ[ℂ] bB j = c • (x ⊗ₜ[ℂ] bB j) :=
          TensorProduct.smul_tmul' c x (bB j)
        rw [h1, map_smul]
        have h2 := inner_smul_right (𝕜 := ℂ) (bA a ⊗ₜ[ℂ] bB j) (T (x ⊗ₜ[ℂ] bB j)) c
        rw [h2, smul_smul]
      simp_rw [hrew, ← Finset.smul_sum]
  }

theorem inner_partialTraceRight
    (T : (H_A ⊗[ℂ] H_B) →ₗ[ℂ] (H_A ⊗[ℂ] H_B)) (ψ : H_A) :
    @inner ℂ H_A _ ψ (partialTraceRight T ψ) =
    ∑ j : Fin (Module.finrank ℂ H_B),
      @inner ℂ (H_A ⊗[ℂ] H_B) _ (ψ ⊗ₜ[ℂ] stdOrthonormalBasis ℂ H_B j)
        (T (ψ ⊗ₜ[ℂ] stdOrthonormalBasis ℂ H_B j)) := by
  set bA := stdOrthonormalBasis ℂ H_A
  set bB := stdOrthonormalBasis ℂ H_B
  unfold partialTraceRight
  simp only [LinearMap.sum_apply, LinearMap.coe_mk, AddHom.coe_mk, inner_sum, inner_smul_right]
  congr 1
  ext j
  have key : ∀ (a : Fin (Module.finrank ℂ H_A)),
      @inner ℂ (H_A ⊗[ℂ] H_B) _ (bA a ⊗ₜ[ℂ] bB j)
        (T (ψ ⊗ₜ[ℂ] bB j)) * @inner ℂ H_A _ ψ (bA a) =
      @inner ℂ (H_A ⊗[ℂ] H_B) _
        (@inner ℂ H_A _ (bA a) ψ • (bA a ⊗ₜ[ℂ] bB j))
        (T (ψ ⊗ₜ[ℂ] bB j)) := by
    intro a
    have h := inner_smul_left (𝕜 := ℂ) (bA a ⊗ₜ[ℂ] bB j) (T (ψ ⊗ₜ[ℂ] bB j))
        (@inner ℂ H_A _ (bA a) ψ)
    rw [h, mul_comm]
    congr 1
    exact (inner_conj_symm (𝕜 := ℂ) ψ (bA a)).symm
  rw [show (∑ a : Fin (Module.finrank ℂ H_A),
      @inner ℂ (H_A ⊗[ℂ] H_B) _ (bA a ⊗ₜ[ℂ] bB j)
        (T (ψ ⊗ₜ[ℂ] bB j)) * @inner ℂ H_A _ ψ (bA a)) =
    ∑ a : Fin (Module.finrank ℂ H_A),
      @inner ℂ (H_A ⊗[ℂ] H_B) _
        (@inner ℂ H_A _ (bA a) ψ • (bA a ⊗ₜ[ℂ] bB j))
        (T (ψ ⊗ₜ[ℂ] bB j)) from Finset.sum_congr rfl (fun a _ => key a)]
  have hsi := sum_inner (𝕜 := ℂ) (E := H_A ⊗[ℂ] H_B) Finset.univ
      (fun a => @inner ℂ H_A _ (bA a) ψ • (bA a ⊗ₜ[ℂ] bB j)) (T (ψ ⊗ₜ[ℂ] bB j))
  rw [← hsi]
  simp_rw [TensorProduct.smul_tmul']
  rw [← TensorProduct.sum_tmul, bA.sum_repr']

theorem inner_partialTraceRight_general
    (T : (H_A ⊗[ℂ] H_B) →ₗ[ℂ] (H_A ⊗[ℂ] H_B)) (φ ψ : H_A) :
    @inner ℂ H_A _ φ (partialTraceRight T ψ) =
    ∑ j : Fin (Module.finrank ℂ H_B),
      @inner ℂ (H_A ⊗[ℂ] H_B) _ (φ ⊗ₜ[ℂ] stdOrthonormalBasis ℂ H_B j)
        (T (ψ ⊗ₜ[ℂ] stdOrthonormalBasis ℂ H_B j)) := by
  set bA := stdOrthonormalBasis ℂ H_A
  set bB := stdOrthonormalBasis ℂ H_B
  unfold partialTraceRight
  simp only [LinearMap.sum_apply, LinearMap.coe_mk, AddHom.coe_mk,
    inner_sum, inner_smul_right]
  congr 1; ext j
  have key : ∀ (a : Fin (Module.finrank ℂ H_A)),
      @inner ℂ (H_A ⊗[ℂ] H_B) _ (bA a ⊗ₜ[ℂ] bB j)
        (T (ψ ⊗ₜ[ℂ] bB j)) * @inner ℂ H_A _ φ (bA a) =
      @inner ℂ (H_A ⊗[ℂ] H_B) _
        (@inner ℂ H_A _ (bA a) φ • (bA a ⊗ₜ[ℂ] bB j))
        (T (ψ ⊗ₜ[ℂ] bB j)) := by
    intro a
    have h := inner_smul_left (𝕜 := ℂ) (bA a ⊗ₜ[ℂ] bB j) (T (ψ ⊗ₜ[ℂ] bB j))
        (@inner ℂ H_A _ (bA a) φ)
    rw [h, mul_comm]
    congr 1
    exact (inner_conj_symm (𝕜 := ℂ) φ (bA a)).symm
  rw [show (∑ a : Fin (Module.finrank ℂ H_A),
      @inner ℂ (H_A ⊗[ℂ] H_B) _ (bA a ⊗ₜ[ℂ] bB j)
        (T (ψ ⊗ₜ[ℂ] bB j)) * @inner ℂ H_A _ φ (bA a)) =
    ∑ a : Fin (Module.finrank ℂ H_A),
      @inner ℂ (H_A ⊗[ℂ] H_B) _
        (@inner ℂ H_A _ (bA a) φ • (bA a ⊗ₜ[ℂ] bB j))
        (T (ψ ⊗ₜ[ℂ] bB j)) from Finset.sum_congr rfl (fun a _ => key a)]
  have hsi := sum_inner (𝕜 := ℂ) (E := H_A ⊗[ℂ] H_B) Finset.univ
      (fun a => @inner ℂ H_A _ (bA a) φ • (bA a ⊗ₜ[ℂ] bB j)) (T (ψ ⊗ₜ[ℂ] bB j))
  rw [← hsi]
  simp_rw [TensorProduct.smul_tmul']
  rw [← TensorProduct.sum_tmul, bA.sum_repr']

noncomputable def DensityOperator.traceRight
    (ρ : DensityOperator (H_A ⊗[ℂ] H_B)) : DensityOperator H_A where
  op := partialTraceRight ρ.op
  hermitian := by
    intro φ ψ
    trans (∑ j, @inner ℂ (H_A ⊗[ℂ] H_B) _
        (ρ.op (φ ⊗ₜ[ℂ] stdOrthonormalBasis ℂ H_B j))
        (ψ ⊗ₜ[ℂ] stdOrthonormalBasis ℂ H_B j))
    · rw [inner_partialTraceRight_general]
      congr 1; ext j; exact ρ.hermitian _ _
    · symm
      calc @inner ℂ H_A _ (partialTraceRight ρ.op φ) ψ
          = starRingEnd ℂ (@inner ℂ H_A _ ψ (partialTraceRight ρ.op φ)) :=
            (inner_conj_symm (𝕜 := ℂ) (partialTraceRight ρ.op φ) ψ).symm
        _ = starRingEnd ℂ (∑ j, @inner ℂ (H_A ⊗[ℂ] H_B) _
              (ψ ⊗ₜ[ℂ] stdOrthonormalBasis ℂ H_B j)
              (ρ.op (φ ⊗ₜ[ℂ] stdOrthonormalBasis ℂ H_B j))) := by
            congr 1; exact inner_partialTraceRight_general ρ.op ψ φ
        _ = ∑ j, starRingEnd ℂ (@inner ℂ (H_A ⊗[ℂ] H_B) _
              (ψ ⊗ₜ[ℂ] stdOrthonormalBasis ℂ H_B j)
              (ρ.op (φ ⊗ₜ[ℂ] stdOrthonormalBasis ℂ H_B j))) :=
            map_sum (starRingEnd ℂ) _ _
        _ = ∑ j, @inner ℂ (H_A ⊗[ℂ] H_B) _
              (ρ.op (φ ⊗ₜ[ℂ] stdOrthonormalBasis ℂ H_B j))
              (ψ ⊗ₜ[ℂ] stdOrthonormalBasis ℂ H_B j) := by
            congr 1; ext j
            exact inner_conj_symm (𝕜 := ℂ) (E := H_A ⊗[ℂ] H_B) _ _
  pos := by
    intro ψ
    show 0 ≤ (@inner ℂ H_A _ ψ (partialTraceRight ρ.op ψ)).re
    rw [inner_partialTraceRight]
    have : (∑ j : Fin (Module.finrank ℂ H_B),
        @inner ℂ (H_A ⊗[ℂ] H_B) _ (ψ ⊗ₜ[ℂ] stdOrthonormalBasis ℂ H_B j)
          (ρ.op (ψ ⊗ₜ[ℂ] stdOrthonormalBasis ℂ H_B j))).re =
      ∑ j : Fin (Module.finrank ℂ H_B),
        (@inner ℂ (H_A ⊗[ℂ] H_B) _ (ψ ⊗ₜ[ℂ] stdOrthonormalBasis ℂ H_B j)
          (ρ.op (ψ ⊗ₜ[ℂ] stdOrthonormalBasis ℂ H_B j))).re := by
      rw [Complex.re_sum]
    rw [this]
    apply Finset.sum_nonneg
    intro j _
    exact ρ.pos (ψ ⊗ₜ[ℂ] stdOrthonormalBasis ℂ H_B j)
  trace_one := by
    rw [LinearMap.trace_eq_sum_inner (partialTraceRight ρ.op)
        (stdOrthonormalBasis ℂ H_A)]
    simp_rw [inner_partialTraceRight]
    rw [← Fintype.sum_prod_type']
    simp_rw [← OrthonormalBasis.tensorProduct_apply]
    rw [← LinearMap.trace_eq_sum_inner]
    exact ρ.trace_one

noncomputable def partialTraceLeft
    (T : (H_A ⊗[ℂ] H_B) →ₗ[ℂ] (H_A ⊗[ℂ] H_B)) : H_B →ₗ[ℂ] H_B :=
  let bA := stdOrthonormalBasis ℂ H_A
  let bB := stdOrthonormalBasis ℂ H_B
  ∑ a : Fin (Module.finrank ℂ H_A), {
    toFun := fun χ => ∑ j : Fin (Module.finrank ℂ H_B),
      @inner ℂ (H_A ⊗[ℂ] H_B) _
        (bA a ⊗ₜ[ℂ] bB j)
        (T (bA a ⊗ₜ[ℂ] χ)) • bB j
    map_add' := by
      intro x y
      simp only [TensorProduct.tmul_add, map_add, inner_add_right, add_smul]
      rw [← Finset.sum_add_distrib]
    map_smul' := by
      intro c x
      simp only [RingHom.id_apply]
      have hrew : ∀ j, @inner ℂ (H_A ⊗[ℂ] H_B) _
          (bA a ⊗ₜ[ℂ] bB j)
          (T (bA a ⊗ₜ[ℂ] (c • x))) • bB j =
        c • (@inner ℂ (H_A ⊗[ℂ] H_B) _
          (bA a ⊗ₜ[ℂ] bB j)
          (T (bA a ⊗ₜ[ℂ] x)) • bB j) := by
        intro j
        have h1 : bA a ⊗ₜ[ℂ] (c • x) = c • (bA a ⊗ₜ[ℂ] x) :=
          TensorProduct.tmul_smul c (bA a) x
        rw [h1, map_smul]
        have h2 := inner_smul_right (𝕜 := ℂ) (bA a ⊗ₜ[ℂ] bB j) (T (bA a ⊗ₜ[ℂ] x)) c
        rw [h2, smul_smul]
      simp_rw [hrew, ← Finset.smul_sum]
  }

theorem inner_partialTraceLeft
    (T : (H_A ⊗[ℂ] H_B) →ₗ[ℂ] (H_A ⊗[ℂ] H_B)) (χ : H_B) :
    @inner ℂ H_B _ χ (partialTraceLeft T χ) =
    ∑ a : Fin (Module.finrank ℂ H_A),
      @inner ℂ (H_A ⊗[ℂ] H_B) _ (stdOrthonormalBasis ℂ H_A a ⊗ₜ[ℂ] χ)
        (T (stdOrthonormalBasis ℂ H_A a ⊗ₜ[ℂ] χ)) := by
  set bA := stdOrthonormalBasis ℂ H_A
  set bB := stdOrthonormalBasis ℂ H_B
  unfold partialTraceLeft
  simp only [LinearMap.sum_apply, LinearMap.coe_mk, AddHom.coe_mk,
    inner_sum, inner_smul_right]
  congr 1; ext a
  have key : ∀ (j : Fin (Module.finrank ℂ H_B)),
      @inner ℂ (H_A ⊗[ℂ] H_B) _ (bA a ⊗ₜ[ℂ] bB j)
        (T (bA a ⊗ₜ[ℂ] χ)) * @inner ℂ H_B _ χ (bB j) =
      @inner ℂ (H_A ⊗[ℂ] H_B) _
        (@inner ℂ H_B _ (bB j) χ • (bA a ⊗ₜ[ℂ] bB j))
        (T (bA a ⊗ₜ[ℂ] χ)) := by
    intro j
    have h := inner_smul_left (𝕜 := ℂ) (bA a ⊗ₜ[ℂ] bB j) (T (bA a ⊗ₜ[ℂ] χ))
        (@inner ℂ H_B _ (bB j) χ)
    rw [h, mul_comm]
    congr 1
    exact (inner_conj_symm (𝕜 := ℂ) χ (bB j)).symm
  rw [show (∑ j : Fin (Module.finrank ℂ H_B),
      @inner ℂ (H_A ⊗[ℂ] H_B) _ (bA a ⊗ₜ[ℂ] bB j)
        (T (bA a ⊗ₜ[ℂ] χ)) * @inner ℂ H_B _ χ (bB j)) =
    ∑ j : Fin (Module.finrank ℂ H_B),
      @inner ℂ (H_A ⊗[ℂ] H_B) _
        (@inner ℂ H_B _ (bB j) χ • (bA a ⊗ₜ[ℂ] bB j))
        (T (bA a ⊗ₜ[ℂ] χ)) from Finset.sum_congr rfl (fun j _ => key j)]
  have hsi := sum_inner (𝕜 := ℂ) (E := H_A ⊗[ℂ] H_B) Finset.univ
      (fun j => @inner ℂ H_B _ (bB j) χ • (bA a ⊗ₜ[ℂ] bB j)) (T (bA a ⊗ₜ[ℂ] χ))
  rw [← hsi]
  simp_rw [← TensorProduct.tmul_smul]
  rw [← TensorProduct.tmul_sum, bB.sum_repr']

theorem inner_partialTraceLeft_general
    (T : (H_A ⊗[ℂ] H_B) →ₗ[ℂ] (H_A ⊗[ℂ] H_B)) (χ ψ : H_B) :
    @inner ℂ H_B _ χ (partialTraceLeft T ψ) =
    ∑ a : Fin (Module.finrank ℂ H_A),
      @inner ℂ (H_A ⊗[ℂ] H_B) _ (stdOrthonormalBasis ℂ H_A a ⊗ₜ[ℂ] χ)
        (T (stdOrthonormalBasis ℂ H_A a ⊗ₜ[ℂ] ψ)) := by
  set bA := stdOrthonormalBasis ℂ H_A
  set bB := stdOrthonormalBasis ℂ H_B
  unfold partialTraceLeft
  simp only [LinearMap.sum_apply, LinearMap.coe_mk, AddHom.coe_mk,
    inner_sum, inner_smul_right]
  congr 1; ext a
  have key : ∀ (j : Fin (Module.finrank ℂ H_B)),
      @inner ℂ (H_A ⊗[ℂ] H_B) _ (bA a ⊗ₜ[ℂ] bB j)
        (T (bA a ⊗ₜ[ℂ] ψ)) * @inner ℂ H_B _ χ (bB j) =
      @inner ℂ (H_A ⊗[ℂ] H_B) _
        (@inner ℂ H_B _ (bB j) χ • (bA a ⊗ₜ[ℂ] bB j))
        (T (bA a ⊗ₜ[ℂ] ψ)) := by
    intro j
    have h := inner_smul_left (𝕜 := ℂ) (bA a ⊗ₜ[ℂ] bB j) (T (bA a ⊗ₜ[ℂ] ψ))
        (@inner ℂ H_B _ (bB j) χ)
    rw [h, mul_comm]
    congr 1
    exact (inner_conj_symm (𝕜 := ℂ) χ (bB j)).symm
  rw [show (∑ j : Fin (Module.finrank ℂ H_B),
      @inner ℂ (H_A ⊗[ℂ] H_B) _ (bA a ⊗ₜ[ℂ] bB j)
        (T (bA a ⊗ₜ[ℂ] ψ)) * @inner ℂ H_B _ χ (bB j)) =
    ∑ j : Fin (Module.finrank ℂ H_B),
      @inner ℂ (H_A ⊗[ℂ] H_B) _
        (@inner ℂ H_B _ (bB j) χ • (bA a ⊗ₜ[ℂ] bB j))
        (T (bA a ⊗ₜ[ℂ] ψ)) from Finset.sum_congr rfl (fun j _ => key j)]
  have hsi := sum_inner (𝕜 := ℂ) (E := H_A ⊗[ℂ] H_B) Finset.univ
      (fun j => @inner ℂ H_B _ (bB j) χ • (bA a ⊗ₜ[ℂ] bB j)) (T (bA a ⊗ₜ[ℂ] ψ))
  rw [← hsi]
  simp_rw [← TensorProduct.tmul_smul]
  rw [← TensorProduct.tmul_sum, bB.sum_repr']

noncomputable def DensityOperator.traceLeft
    (ρ : DensityOperator (H_A ⊗[ℂ] H_B)) : DensityOperator H_B where
  op := partialTraceLeft ρ.op
  hermitian := by
    intro χ ψ
    trans (∑ a, @inner ℂ (H_A ⊗[ℂ] H_B) _
        (ρ.op (stdOrthonormalBasis ℂ H_A a ⊗ₜ[ℂ] χ))
        (stdOrthonormalBasis ℂ H_A a ⊗ₜ[ℂ] ψ))
    · rw [inner_partialTraceLeft_general]
      congr 1; ext a; exact ρ.hermitian _ _
    · symm
      calc @inner ℂ H_B _ (partialTraceLeft ρ.op χ) ψ
          = starRingEnd ℂ (@inner ℂ H_B _ ψ (partialTraceLeft ρ.op χ)) :=
            (inner_conj_symm (𝕜 := ℂ) (partialTraceLeft ρ.op χ) ψ).symm
        _ = starRingEnd ℂ (∑ a, @inner ℂ (H_A ⊗[ℂ] H_B) _
              (stdOrthonormalBasis ℂ H_A a ⊗ₜ[ℂ] ψ)
              (ρ.op (stdOrthonormalBasis ℂ H_A a ⊗ₜ[ℂ] χ))) := by
            congr 1; exact inner_partialTraceLeft_general ρ.op ψ χ
        _ = ∑ a, starRingEnd ℂ (@inner ℂ (H_A ⊗[ℂ] H_B) _
              (stdOrthonormalBasis ℂ H_A a ⊗ₜ[ℂ] ψ)
              (ρ.op (stdOrthonormalBasis ℂ H_A a ⊗ₜ[ℂ] χ))) :=
            map_sum (starRingEnd ℂ) _ _
        _ = ∑ a, @inner ℂ (H_A ⊗[ℂ] H_B) _
              (ρ.op (stdOrthonormalBasis ℂ H_A a ⊗ₜ[ℂ] χ))
              (stdOrthonormalBasis ℂ H_A a ⊗ₜ[ℂ] ψ) := by
            congr 1; ext a
            exact inner_conj_symm (𝕜 := ℂ) (E := H_A ⊗[ℂ] H_B) _ _
  pos := by
    intro χ
    show 0 ≤ (@inner ℂ H_B _ χ (partialTraceLeft ρ.op χ)).re
    rw [inner_partialTraceLeft]
    rw [Complex.re_sum]
    apply Finset.sum_nonneg
    intro a _
    exact ρ.pos (stdOrthonormalBasis ℂ H_A a ⊗ₜ[ℂ] χ)
  trace_one := by
    rw [LinearMap.trace_eq_sum_inner (partialTraceLeft ρ.op)
        (stdOrthonormalBasis ℂ H_B)]
    simp_rw [inner_partialTraceLeft]
    rw [Finset.sum_comm]
    rw [← Fintype.sum_prod_type']
    simp_rw [← OrthonormalBasis.tensorProduct_apply]
    rw [← LinearMap.trace_eq_sum_inner]
    exact ρ.trace_one

def quantumMutualInfo (S_A S_B S_AB : ℝ) : ℝ :=
  S_A + S_B - S_AB

theorem quantumMutualInfo_nonneg
    (S_A S_B S_AB : ℝ)
    (h_subadditive : S_AB ≤ S_A + S_B) :
    0 ≤ quantumMutualInfo S_A S_B S_AB := by
  unfold quantumMutualInfo; linarith

theorem vonNeumannEntropy_le_log_finrank
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (ρ : DensityOperator H)
    (hdim : 0 < Module.finrank ℂ H) :
    vonNeumannEntropy ρ ≤ Real.log (Module.finrank ℂ H) := by
  set n := Module.finrank ℂ H
  set hn : Module.finrank ℂ H = n := rfl
  set eigs := ρ.isSymmetric.eigenvalues hn
  have hnn : ∀ i, (0 : ℝ) ≤ eigs i := fun i => ρ.isPositive.nonneg_eigenvalues rfl i
  have htrace : ∑ i, eigs i = 1 := by
    have h := ρ.isSymmetric.re_trace_eq_sum_eigenvalues (n := n) rfl
    rw [ρ.trace_one] at h; simpa using h.symm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hdim
  have hJ := Real.concaveOn_negMulLog.le_map_sum
    (t := Finset.univ)
    (w := fun _ : Fin n => (1 : ℝ) / n)
    (p := eigs)
    (fun _ _ => div_nonneg zero_le_one (Nat.cast_nonneg' n))
    (by simp; exact div_self (ne_of_gt hn_pos))
    (fun i _ => Set.mem_Ici.mpr (hnn i))
  have hRHS : ∑ i : Fin n, (1 / (n : ℝ)) • eigs i = 1 / n := by
    simp only [smul_eq_mul, ← Finset.mul_sum, htrace, mul_one]
  rw [hRHS] at hJ
  have hLHS : ∑ i : Fin n, (1 / (n : ℝ)) • Real.negMulLog (eigs i) =
      (1 / ↑n) * vonNeumannEntropy ρ := by
    show _ = (1 / ↑n) * ∑ i : Fin n, Real.negMulLog (eigs i)
    simp only [smul_eq_mul, ← Finset.mul_sum]
  rw [hLHS] at hJ
  have h1 : vonNeumannEntropy ρ ≤ ↑n * Real.negMulLog (1 / ↑n) := by
    have := mul_le_mul_of_nonneg_left hJ (le_of_lt hn_pos)
    rwa [← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hn_pos), one_mul] at this
  suffices hsuff : ↑n * Real.negMulLog (1 / ↑n) = Real.log ↑n by linarith
  unfold Real.negMulLog
  rw [Real.log_div one_ne_zero (ne_of_gt hn_pos), Real.log_one, zero_sub]
  field_simp

variable {H_C : Type*}
  [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] [FiniteDimensional ℂ H_C]

structure TripartiteEntropy (H_A H_B H_C : Type*)
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [FiniteDimensional ℂ H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [FiniteDimensional ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] [FiniteDimensional ℂ H_C]
    where
  ρ_ABC : DensityOperator ((H_A ⊗[ℂ] H_B) ⊗[ℂ] H_C)
  ρ_AB : DensityOperator (H_A ⊗[ℂ] H_B)
  ρ_BC : DensityOperator (H_B ⊗[ℂ] H_C)
  ρ_B : DensityOperator H_B
  ρ_AB_eq : ρ_AB = ρ_ABC.traceRight
  ρ_B_from_AB_eq : ρ_B = ρ_AB.traceLeft
  ρ_BC_eq : ∀ (b b' : H_B) (c c' : H_C),
    @inner ℂ (H_B ⊗[ℂ] H_C) _ (b ⊗ₜ[ℂ] c) (ρ_BC.op (b' ⊗ₜ[ℂ] c')) =
    ∑ a : Fin (Module.finrank ℂ H_A),
      @inner ℂ ((H_A ⊗[ℂ] H_B) ⊗[ℂ] H_C) _
        ((stdOrthonormalBasis ℂ H_A a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] c)
        (ρ_ABC.op ((stdOrthonormalBasis ℂ H_A a ⊗ₜ[ℂ] b') ⊗ₜ[ℂ] c'))

theorem inner_pureStateDensity_op {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (ψ : H) (hψ : ‖ψ‖ = 1) (φ χ : H) :
    @inner ℂ H _ φ ((pureStateDensity ψ hψ).op χ) =
      @inner ℂ H _ ψ χ * @inner ℂ H _ φ ψ := by
  simp [pureStateDensity, inner_smul_right]

noncomputable def trivialTripartiteEntropy
    (a : H_A) (b : H_B) (c : H_C) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    TripartiteEntropy H_A H_B H_C where
  ρ_ABC := pureStateDensity ((a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] c) (by simp [ha, hb, hc])
  ρ_AB := (pureStateDensity ((a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] c) (by simp [ha, hb, hc])).traceRight
  ρ_BC := pureStateDensity (b ⊗ₜ[ℂ] c) (by simp [hb, hc])
  ρ_B := (pureStateDensity ((a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] c) (by simp [ha, hb, hc])).traceRight.traceLeft
  ρ_AB_eq := rfl
  ρ_B_from_AB_eq := rfl
  ρ_BC_eq := by
    intro b' b'' c' c''
    simp only [inner_pureStateDensity_op, TensorProduct.inner_tmul]
    have hsum : ∑ i : Fin (Module.finrank ℂ H_A),
        @inner ℂ H_A _ a (stdOrthonormalBasis ℂ H_A i) *
          @inner ℂ H_A _ (stdOrthonormalBasis ℂ H_A i) a = 1 := by
      rw [(stdOrthonormalBasis ℂ H_A).sum_inner_mul_inner a a,
        inner_self_eq_norm_sq_to_K, ha]
      simp
    calc _ = (∑ i : Fin (Module.finrank ℂ H_A),
          @inner ℂ H_A _ a (stdOrthonormalBasis ℂ H_A i) *
            @inner ℂ H_A _ (stdOrthonormalBasis ℂ H_A i) a) *
          (@inner ℂ H_B _ b b'' * @inner ℂ H_C _ c c'' *
            (@inner ℂ H_B _ b' b * @inner ℂ H_C _ c' c)) := by
          rw [hsum]; ring
      _ = _ := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl (fun i _ => by ring)

theorem tripartiteEntropy_nonempty
    [Nontrivial H_A] [Nontrivial H_B] [Nontrivial H_C] :
    Nonempty (TripartiteEntropy H_A H_B H_C) :=
  ⟨trivialTripartiteEntropy
    (stdOrthonormalBasis ℂ H_A ⟨0, Module.finrank_pos⟩)
    (stdOrthonormalBasis ℂ H_B ⟨0, Module.finrank_pos⟩)
    (stdOrthonormalBasis ℂ H_C ⟨0, Module.finrank_pos⟩)
    ((stdOrthonormalBasis ℂ H_A).orthonormal.1 _)
    ((stdOrthonormalBasis ℂ H_B).orthonormal.1 _)
    ((stdOrthonormalBasis ℂ H_C).orthonormal.1 _)⟩

assert_no_sorry tripartiteEntropy_nonempty
assert_pure_kernel tripartiteEntropy_nonempty
assert_pure_kernel trivialTripartiteEntropy

def conditionalEntropy (S_AB S_B : ℝ) : ℝ := S_AB - S_B

theorem strongSubadditivity_iff_conditionalEntropy_mono
    (t : TripartiteEntropy H_A H_B H_C) :
    vonNeumannEntropy t.ρ_ABC + vonNeumannEntropy t.ρ_B ≤
      vonNeumannEntropy t.ρ_AB + vonNeumannEntropy t.ρ_BC ↔
    conditionalEntropy (vonNeumannEntropy t.ρ_ABC) (vonNeumannEntropy t.ρ_BC) ≤
      conditionalEntropy (vonNeumannEntropy t.ρ_AB) (vonNeumannEntropy t.ρ_B) := by
  unfold conditionalEntropy
  constructor <;> intro h <;> linarith

theorem subadditivity_from_strongSubadditivity
    (t : TripartiteEntropy H_A H_B H_C)
    (hSSA : vonNeumannEntropy t.ρ_ABC + vonNeumannEntropy t.ρ_B ≤
      vonNeumannEntropy t.ρ_AB + vonNeumannEntropy t.ρ_BC) :
    vonNeumannEntropy t.ρ_ABC ≤
      vonNeumannEntropy t.ρ_AB + vonNeumannEntropy t.ρ_BC -
        vonNeumannEntropy t.ρ_B := by
  linarith

theorem strongSubadditivity_MState
    {d₁ d₂ d₃ : Type*} [Fintype d₁] [Fintype d₂] [Fintype d₃]
    [DecidableEq d₁] [DecidableEq d₂] [DecidableEq d₃]
    (ρ : MState (d₁ × d₂ × d₃)) :
    Sᵥₙ ρ + Sᵥₙ ρ.traceLeft.traceRight ≤
      Sᵥₙ ρ.assoc'.traceRight + Sᵥₙ ρ.traceLeft :=
  Sᵥₙ_strong_subadditivity ρ

section SSABridge

open scoped ComplexOrder

theorem toMatrix_onb_apply {ι H : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : OrthonormalBasis ι ℂ H) (f : H →ₗ[ℂ] H) (i j : ι) :
    LinearMap.toMatrix b.toBasis b.toBasis f i j = @inner ℂ H _ (b i) (f (b j)) := by
  simp [LinearMap.toMatrix_apply, b.repr_apply_apply]

noncomputable def toMState {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ H) (ρ : DensityOperator H) : MState ι where
  M := ⟨LinearMap.toMatrix b.toBasis b.toBasis ρ.op,
    ((LinearMap.posSemidef_toMatrix_iff b).mpr ρ.isPositive).isHermitian⟩
  nonneg :=
    HermitianMat.zero_le_iff.mpr ((LinearMap.posSemidef_toMatrix_iff b).mpr ρ.isPositive)
  tr := by
    change (Matrix.trace (LinearMap.toMatrix b.toBasis b.toBasis ρ.op)).re = 1
    have h : Matrix.trace (LinearMap.toMatrix b.toBasis b.toBasis ρ.op) =
        LinearMap.trace ℂ _ ρ.op :=
      (LinearMap.trace_eq_matrix_trace ℂ b.toBasis ρ.op).symm
    rw [h, ρ.trace_one]
    simp

theorem toMState_m_apply {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ H) (ρ : DensityOperator H) (i j : ι) :
    (toMState b ρ).m i j = @inner ℂ H _ (b i) (ρ.op (b j)) :=
  toMatrix_onb_apply b ρ.op i j

theorem vonNeumannEntropy_eq_roots {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (ρ : DensityOperator H) :
    vonNeumannEntropy ρ =
      (ρ.op.charpoly.roots.map (fun z : ℂ => Real.negMulLog (RCLike.re z))).sum := by
  change ∑ i, Real.negMulLog (ρ.isSymmetric.eigenvalues rfl i) = _
  rw [ρ.isSymmetric.roots_charpoly_eq_eigenvalues rfl, Multiset.map_map,
    Finset.sum_eq_multiset_sum]
  congr 1

theorem Sᵥₙ_eq_roots {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : MState ι) :
    Sᵥₙ ρ =
      (ρ.M.mat.charpoly.roots.map (fun z : ℂ => Real.negMulLog (RCLike.re z))).sum := by
  have h1 : Sᵥₙ ρ = ∑ x, Real.negMulLog (ρ.M.H.eigenvalues x) := rfl
  rw [h1, ρ.M.H.roots_charpoly_eq_eigenvalues, Multiset.map_map,
    Finset.sum_eq_multiset_sum]
  congr 1

theorem vonNeumannEntropy_eq_Sᵥₙ {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ H) (ρ : DensityOperator H) :
    vonNeumannEntropy ρ = Sᵥₙ (toMState b ρ) := by
  rw [vonNeumannEntropy_eq_roots, Sᵥₙ_eq_roots]
  change _ = ((LinearMap.toMatrix b.toBasis b.toBasis ρ.op).charpoly.roots.map _).sum
  rw [LinearMap.charpoly_toMatrix]

theorem toMState_traceRight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (bA : OrthonormalBasis ι ℂ H_A) (σ : DensityOperator (H_A ⊗[ℂ] H_B)) :
    (toMState (bA.tensorProduct (stdOrthonormalBasis ℂ H_B)) σ).traceRight =
      toMState bA σ.traceRight := by
  apply MState.ext_m
  ext i j
  rw [toMState_m_apply]
  change ∑ k, (toMState (bA.tensorProduct (stdOrthonormalBasis ℂ H_B)) σ).m (i, k) (j, k) = _
  simp_rw [toMState_m_apply, OrthonormalBasis.tensorProduct_apply]
  change _ = @inner ℂ H_A _ (bA i) (partialTraceRight σ.op (bA j))
  rw [inner_partialTraceRight_general]

theorem toMState_traceLeft {ι : Type*} [Fintype ι] [DecidableEq ι]
    (bB : OrthonormalBasis ι ℂ H_B) (σ : DensityOperator (H_A ⊗[ℂ] H_B)) :
    (toMState ((stdOrthonormalBasis ℂ H_A).tensorProduct bB) σ).traceLeft =
      toMState bB σ.traceLeft := by
  apply MState.ext_m
  ext i j
  rw [toMState_m_apply]
  change ∑ k, (toMState ((stdOrthonormalBasis ℂ H_A).tensorProduct bB) σ).m (k, i) (k, j) = _
  simp_rw [toMState_m_apply, OrthonormalBasis.tensorProduct_apply]
  change _ = @inner ℂ H_B _ (bB i) (partialTraceLeft σ.op (bB j))
  rw [inner_partialTraceLeft_general]

theorem toMState_BC (t : TripartiteEntropy H_A H_B H_C) :
    (toMState (((stdOrthonormalBasis ℂ H_A).tensorProduct
        (stdOrthonormalBasis ℂ H_B)).tensorProduct (stdOrthonormalBasis ℂ H_C))
        t.ρ_ABC).assoc.traceLeft =
      toMState ((stdOrthonormalBasis ℂ H_B).tensorProduct (stdOrthonormalBasis ℂ H_C))
        t.ρ_BC := by
  apply MState.ext_m
  ext ⟨b, c⟩ ⟨b', c'⟩
  rw [toMState_m_apply, OrthonormalBasis.tensorProduct_apply,
    OrthonormalBasis.tensorProduct_apply, t.ρ_BC_eq]
  change ∑ a, (toMState (((stdOrthonormalBasis ℂ H_A).tensorProduct
      (stdOrthonormalBasis ℂ H_B)).tensorProduct (stdOrthonormalBasis ℂ H_C)) t.ρ_ABC).m
      ((Equiv.prodAssoc _ _ _).symm (a, (b, c)))
      ((Equiv.prodAssoc _ _ _).symm (a, (b', c'))) = _
  simp_rw [toMState_m_apply]
  simp [OrthonormalBasis.tensorProduct_apply]

end SSABridge

theorem strongSubadditivity_axiom
    {H_A H_B H_C : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [FiniteDimensional ℂ H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [FiniteDimensional ℂ H_B]
    [NormedAddCommGroup H_C] [InnerProductSpace ℂ H_C] [FiniteDimensional ℂ H_C]
    (t : TripartiteEntropy H_A H_B H_C) :
    vonNeumannEntropy t.ρ_ABC + vonNeumannEntropy t.ρ_B ≤
      vonNeumannEntropy t.ρ_AB + vonNeumannEntropy t.ρ_BC := by
  set bA := stdOrthonormalBasis ℂ H_A
  set bB := stdOrthonormalBasis ℂ H_B
  set bC := stdOrthonormalBasis ℂ H_C
  set X := toMState ((bA.tensorProduct bB).tensorProduct bC) t.ρ_ABC with hX
  have h := Sᵥₙ_strong_subadditivity X.assoc
  rw [Sᵥₙ_of_assoc_eq, MState.traceLeft_right_assoc, MState.assoc'_assoc] at h
  have hAB : X.traceRight = toMState (bA.tensorProduct bB) t.ρ_AB := by
    rw [t.ρ_AB_eq, hX]
    exact toMState_traceRight (bA.tensorProduct bB) t.ρ_ABC
  have hB : X.traceRight.traceLeft = toMState bB t.ρ_B := by
    rw [hAB, t.ρ_B_from_AB_eq]
    exact toMState_traceLeft bB t.ρ_AB
  have hBC : X.assoc.traceLeft = toMState (bB.tensorProduct bC) t.ρ_BC := toMState_BC t
  rw [hB, hAB, hBC] at h
  rw [vonNeumannEntropy_eq_Sᵥₙ ((bA.tensorProduct bB).tensorProduct bC) t.ρ_ABC,
    vonNeumannEntropy_eq_Sᵥₙ bB t.ρ_B,
    vonNeumannEntropy_eq_Sᵥₙ (bA.tensorProduct bB) t.ρ_AB,
    vonNeumannEntropy_eq_Sᵥₙ (bB.tensorProduct bC) t.ρ_BC]
  exact h

theorem strongSubadditivity
    (t : TripartiteEntropy H_A H_B H_C) :
    vonNeumannEntropy t.ρ_ABC + vonNeumannEntropy t.ρ_B ≤
      vonNeumannEntropy t.ρ_AB + vonNeumannEntropy t.ρ_BC :=
  strongSubadditivity_axiom t

theorem vonNeumannEntropy_subadditivity (ρ : DensityOperator (H_A ⊗[ℂ] H_B)) :
    vonNeumannEntropy ρ ≤ vonNeumannEntropy ρ.traceRight + vonNeumannEntropy ρ.traceLeft := by
  have h := Sᵥₙ_subadditivity
    (toMState ((stdOrthonormalBasis ℂ H_A).tensorProduct (stdOrthonormalBasis ℂ H_B)) ρ)
  rw [toMState_traceRight, toMState_traceLeft, ← vonNeumannEntropy_eq_Sᵥₙ,
    ← vonNeumannEntropy_eq_Sᵥₙ, ← vonNeumannEntropy_eq_Sᵥₙ] at h
  exact h

theorem vonNeumannEntropy_triangle_ineq_one_way (ρ : DensityOperator (H_A ⊗[ℂ] H_B)) :
    vonNeumannEntropy ρ.traceRight ≤ vonNeumannEntropy ρ.traceLeft + vonNeumannEntropy ρ := by
  have h := Sᵥₙ_triangle_ineq_one_way
    (toMState ((stdOrthonormalBasis ℂ H_A).tensorProduct (stdOrthonormalBasis ℂ H_B)) ρ)
  rw [toMState_traceRight, toMState_traceLeft, ← vonNeumannEntropy_eq_Sᵥₙ,
    ← vonNeumannEntropy_eq_Sᵥₙ, ← vonNeumannEntropy_eq_Sᵥₙ] at h
  exact h

end QuantumDarwinism

end PhysProof

namespace PhysProof
assert_no_sorry QuantumDarwinism.pureStateDensity_isPure
assert_no_sorry QuantumDarwinism.vonNeumannEntropy_nonneg
assert_no_sorry QuantumDarwinism.vonNeumannEntropy_zero_iff_pure
assert_no_sorry QuantumDarwinism.vonNeumannEntropy_le_log_finrank
assert_no_sorry QuantumDarwinism.strongSubadditivity_iff_conditionalEntropy_mono
assert_no_sorry QuantumDarwinism.subadditivity_from_strongSubadditivity
assert_no_sorry QuantumDarwinism.strongSubadditivity
assert_no_sorry QuantumDarwinism.strongSubadditivity_axiom
assert_pure_kernel QuantumDarwinism.strongSubadditivity_axiom
assert_pure_kernel QuantumDarwinism.strongSubadditivity
assert_pure_kernel QuantumDarwinism.vonNeumannEntropy_eq_Sᵥₙ
assert_pure_kernel QuantumDarwinism.toMState_traceRight
assert_pure_kernel QuantumDarwinism.toMState_traceLeft
assert_pure_kernel QuantumDarwinism.toMState_BC
assert_no_sorry QuantumDarwinism.vonNeumannEntropy_subadditivity
assert_pure_kernel QuantumDarwinism.vonNeumannEntropy_subadditivity
assert_no_sorry QuantumDarwinism.vonNeumannEntropy_triangle_ineq_one_way
assert_pure_kernel QuantumDarwinism.vonNeumannEntropy_triangle_ineq_one_way
end PhysProof
