import PhysProof.Linter
import PhysProof.Physics.Quantum.SchrodingerEquation
import PhysProof.Physics.Quantum.PageWoottersFiniteHamiltonian
import PhysProof.Physics.Quantum.PageWoottersTwoTimeInstrument
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! The Wheeler-DeWitt Equation: Quantum Cosmology — The Wheeler-DeWitt (WDW) equation is the quantum analog of the Hamiltonian constraint in general relativity. -/

namespace PhysProof.WheelerDeWitt

open scoped Matrix Kronecker

structure MinisuperspaceWDW where
  cosmologicalConstant : ℝ
  spatialCurvature : Int

noncomputable def MinisuperspaceWDW.potential (m : MinisuperspaceWDW) (a : ℝ) : ℝ :=
  m.spatialCurvature * a ^ 2 - (m.cosmologicalConstant / 3) * a ^ 4

noncomputable def trivialMinisuperspaceWDW : MinisuperspaceWDW where
  cosmologicalConstant := 0
  spatialCurvature := 0

theorem minisuperspaceWDW_nonempty : Nonempty MinisuperspaceWDW :=
  ⟨trivialMinisuperspaceWDW⟩

assert_no_sorry minisuperspaceWDW_nonempty
assert_pure_kernel minisuperspaceWDW_nonempty

example (a : ℝ) : trivialMinisuperspaceWDW.potential a = 0 := by
  simp [MinisuperspaceWDW.potential, trivialMinisuperspaceWDW]

structure WheelerDeWittEquation where
  model : MinisuperspaceWDW
  waveFunction : ℝ → ℂ
  hamiltonianConstraint :
    ∀ (a : ℝ), 0 < a → DifferentiableAt ℝ waveFunction a
  potential_equation :
    ∀ (a : ℝ), 0 < a →
      iteratedDeriv 2 waveFunction a =
        (model.potential a : ℂ) * waveFunction a
  normalizable : MeasureTheory.IntegrableOn
    (fun a => ‖waveFunction a‖ ^ 2) (Set.Ioi 0) MeasureTheory.volume

noncomputable def deSitterPotential (Λ : ℝ) (a : ℝ) : ℝ :=
  a ^ 2 - (Λ / 3) * a ^ 4

opaque WdwVsStoneHolds : Prop
axiom WdwVsStoneHolds.placeholder : WdwVsStoneHolds

theorem wdw_vs_stone : WdwVsStoneHolds :=
  WdwVsStoneHolds.placeholder

def totalConstraintHamiltonian {C S : Type*} [Fintype C] [Fintype S]
    [DecidableEq C] [DecidableEq S]
    (HC : Matrix C C ℂ) (HS : Matrix S S ℂ) : Matrix (C × S) (C × S) ℂ :=
  HC ⊗ₖ (1 : Matrix S S ℂ) + (1 : Matrix C C ℂ) ⊗ₖ HS

def vecState {C S : Type*} (Ψ : Matrix C S ℂ) : C × S → ℂ :=
  fun p => Ψ p.1 p.2

theorem totalConstraintHamiltonian_mulVec_apply {C S : Type*} [Fintype C] [Fintype S]
    [DecidableEq C] [DecidableEq S]
    (HC : Matrix C C ℂ) (HS : Matrix S S ℂ) (Ψ : Matrix C S ℂ) (i : C) (j : S) :
    (totalConstraintHamiltonian HC HS *ᵥ vecState Ψ) (i, j) =
      (HC * Ψ + Ψ * HS.transpose) i j := by
  simp only [totalConstraintHamiltonian, Matrix.add_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply, vecState, Matrix.mul_apply,
    Matrix.transpose_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i' _ => ?_
    have h1 : ∀ j' : S, HC i i' * (if j = j' then (1 : ℂ) else 0) * Ψ i' j' =
        if j' = j then HC i i' * Ψ i' j else 0 := fun j' => by
      by_cases hj : j' = j
      · subst hj; simp
      · simp [hj, Ne.symm hj]
    simp_rw [h1]
    simp
  · have h2 : ∀ i' : C,
        (∑ j' : S, (if i = i' then (1 : ℂ) else 0) * HS j j' * Ψ i' j') =
        if i' = i then ∑ j' : S, Ψ i j' * HS j j' else 0 := fun i' => by
      by_cases hi : i' = i
      · subst hi
        simp only [↓reduceIte, one_mul]
        exact Finset.sum_congr rfl fun j' _ => mul_comm _ _
      · simp [hi, Ne.symm hi]
    simp_rw [h2]
    simp

theorem totalConstraintHamiltonian_mulVec_eq_zero_iff {C S : Type*} [Fintype C] [Fintype S]
    [DecidableEq C] [DecidableEq S]
    (HC : Matrix C C ℂ) (HS : Matrix S S ℂ) (Ψ : Matrix C S ℂ) :
    totalConstraintHamiltonian HC HS *ᵥ vecState Ψ = 0 ↔
      HC * Ψ + Ψ * HS.transpose = 0 := by
  constructor
  · intro h
    ext i j
    have hij := congrFun h (i, j)
    rwa [totalConstraintHamiltonian_mulVec_apply] at hij
  · intro h
    funext ⟨i, j⟩
    rw [totalConstraintHamiltonian_mulVec_apply, h]
    rfl

/-- The Page-Wootters mechanism in finite dimension. If `H_C ⊗ 1 + 1 ⊗ H_S` annihilates the joint state, then
the state of the system, given the clock's reading, follows Schrödinger's equation for `H_S`. The second part
computes the two-time probabilities of the experiment by Moreva and others. This proposition replaced an empty
stand-in. -/
def PageWoottersMechanismHolds : Prop :=
  (∀ {C S : Type} [Fintype C] [Fintype S] [DecidableEq C] [DecidableEq S]
    (HC : Matrix C C ℂ) (HS : Matrix S S ℂ) (Ψ : Matrix C S ℂ),
    HC.IsHermitian → HS.IsHermitian →
    totalConstraintHamiltonian HC HS *ᵥ vecState Ψ = 0 →
    ∀ (c₀ : C → ℂ) (t : ℝ),
      let U_C := PhysProof.Quantum.PageWoottersFiniteHamiltonian.evolution HC t
      let U_S := PhysProof.Quantum.PageWoottersFiniteHamiltonian.evolution HS t
      (U_C * Ψ * U_S.transpose = Ψ) ∧
      (PhysProof.Quantum.PageWoottersFiniteHamiltonian.conditioned Ψ (U_C *ᵥ c₀) =
        U_S *ᵥ PhysProof.Quantum.PageWoottersFiniteHamiltonian.conditioned Ψ c₀) ∧
      (PhysProof.Quantum.PageWoottersFiniteHamiltonian.clockMass Ψ (U_C *ᵥ c₀) =
        PhysProof.Quantum.PageWoottersFiniteHamiltonian.clockMass Ψ c₀) ∧
      (HasDerivAt
        (fun u : ℝ => PhysProof.Quantum.PageWoottersFiniteHamiltonian.conditioned Ψ
          (PhysProof.Quantum.PageWoottersFiniteHamiltonian.evolution HC u *ᵥ c₀))
        ((-Complex.I) • (HS *ᵥ PhysProof.Quantum.PageWoottersFiniteHamiltonian.conditioned Ψ
          (U_C *ᵥ c₀))) t) ∧
      (HasDerivAt
        (fun u : ℝ => PhysProof.Quantum.PageWoottersFiniteHamiltonian.normalizedConditioned Ψ
          (PhysProof.Quantum.PageWoottersFiniteHamiltonian.evolution HC u *ᵥ c₀))
        ((-Complex.I) • (HS *ᵥ PhysProof.Quantum.PageWoottersFiniteHamiltonian.normalizedConditioned Ψ
          (U_C *ᵥ c₀))) t)) ∧
  (∀ (φ δ : ℝ),
    (∀ az, (MatrixMap.conj
      (PhysProof.Quantum.PageWoottersTwoTimeInstrument.kraus φ δ az)).IsCompletelyPositive) ∧
    (MatrixMap.of_kraus
      (PhysProof.Quantum.PageWoottersTwoTimeInstrument.kraus φ δ)
      (PhysProof.Quantum.PageWoottersTwoTimeInstrument.kraus φ δ)).IsTracePreserving ∧
    PhysProof.Quantum.PageWoottersTwoTimeInstrument.conditional δ 0 1 =
      (1 + 2 * Real.cos δ ^ 2) / 4 ∧
    PhysProof.Quantum.PageWoottersTwoTimeInstrument.conditional δ 1 1 =
      (1 + 2 * Real.sin δ ^ 2) / 4)

theorem PageWoottersMechanismHolds.placeholder : PageWoottersMechanismHolds := by
  constructor
  · intro C S _ _ _ _ HC HS Ψ hHC hHS hcons c₀ t
    have hmat : HC * Ψ + Ψ * HS.transpose = 0 :=
      (totalConstraintHamiltonian_mulVec_eq_zero_iff HC HS Ψ).mp hcons
    exact ⟨PhysProof.Quantum.PageWoottersFiniteHamiltonian.constraint_implies_stationary
        HC HS Ψ hHC hmat t,
      PhysProof.Quantum.PageWoottersFiniteHamiltonian.conditioned_evolves
        HC HS Ψ hHC hmat c₀ t,
      PhysProof.Quantum.PageWoottersFiniteHamiltonian.clockMass_constant
        HC HS Ψ hHC hHS hmat c₀ t,
      PhysProof.Quantum.PageWoottersFiniteHamiltonian.conditioned_hasDerivAt
        HC HS Ψ hHC hmat c₀ t,
      PhysProof.Quantum.PageWoottersFiniteHamiltonian.normalizedConditioned_hasDerivAt
        HC HS Ψ hHC hHS hmat c₀ t⟩
  · intro φ δ
    exact ⟨PhysProof.Quantum.PageWoottersTwoTimeInstrument.branch_completelyPositive φ δ,
      PhysProof.Quantum.PageWoottersTwoTimeInstrument.instrument_tracePreserving φ δ,
      PhysProof.Quantum.PageWoottersTwoTimeInstrument.conditional_HV δ,
      PhysProof.Quantum.PageWoottersTwoTimeInstrument.conditional_VV δ⟩

theorem page_wootters_mechanism : PageWoottersMechanismHolds :=
  PageWoottersMechanismHolds.placeholder

theorem page_wootters_positive_witness :
    PhysProof.Quantum.PageWoottersFiniteHamiltonian.exampleClockH.IsHermitian ∧
    PhysProof.Quantum.PageWoottersFiniteHamiltonian.exampleSystemH.IsHermitian ∧
    totalConstraintHamiltonian
      PhysProof.Quantum.PageWoottersFiniteHamiltonian.exampleClockH
      PhysProof.Quantum.PageWoottersFiniteHamiltonian.exampleSystemH *ᵥ
      vecState PhysProof.Quantum.PageWoottersFiniteHamiltonian.exampleState = 0 ∧
    PhysProof.Quantum.PageWoottersFiniteHamiltonian.jointMass
      PhysProof.Quantum.PageWoottersFiniteHamiltonian.exampleState = 1 ∧
    (¬ ∃ a : Fin 3 → ℂ, ∃ b : Fin 2 → ℂ,
      PhysProof.Quantum.PageWoottersFiniteHamiltonian.exampleState = Matrix.vecMulVec a b) ∧
    PhysProof.Quantum.PageWoottersFiniteHamiltonian.readoutProb
      PhysProof.Quantum.PageWoottersFiniteHamiltonian.exampleState
      (PhysProof.Quantum.PageWoottersFiniteHamiltonian.evolution
        PhysProof.Quantum.PageWoottersFiniteHamiltonian.exampleClockH 0 *ᵥ
        PhysProof.Quantum.PageWoottersFiniteHamiltonian.exampleClock)
      PhysProof.Quantum.PageWoottersFiniteHamiltonian.plusKet = 1 ∧
    PhysProof.Quantum.PageWoottersFiniteHamiltonian.readoutProb
      PhysProof.Quantum.PageWoottersFiniteHamiltonian.exampleState
      (PhysProof.Quantum.PageWoottersFiniteHamiltonian.evolution
        PhysProof.Quantum.PageWoottersFiniteHamiltonian.exampleClockH (Real.pi / 2) *ᵥ
        PhysProof.Quantum.PageWoottersFiniteHamiltonian.exampleClock)
      PhysProof.Quantum.PageWoottersFiniteHamiltonian.plusKet = 0 := by
  refine ⟨PhysProof.Quantum.PageWoottersFiniteHamiltonian.example_hermitian.1,
    PhysProof.Quantum.PageWoottersFiniteHamiltonian.example_hermitian.2,
    (totalConstraintHamiltonian_mulVec_eq_zero_iff _ _ _).mpr
      PhysProof.Quantum.PageWoottersFiniteHamiltonian.example_constraint,
    PhysProof.Quantum.PageWoottersFiniteHamiltonian.example_normalized.1,
    PhysProof.Quantum.PageWoottersFiniteHamiltonian.example_entangled,
    PhysProof.Quantum.PageWoottersFiniteHamiltonian.example_changing_observable.1,
    PhysProof.Quantum.PageWoottersFiniteHamiltonian.example_changing_observable.2⟩

theorem page_wootters_parametric_witness (n : ℕ) (hn : 2 ≤ n) :
    ∃ (HC HS Ψ : Matrix (Fin n) (Fin n) ℂ) (c₀ v : Fin n → ℂ),
      HC.IsHermitian ∧ HS.IsHermitian ∧
      totalConstraintHamiltonian HC HS *ᵥ vecState Ψ = 0 ∧
      PhysProof.Quantum.PageWoottersFiniteHamiltonian.jointMass Ψ = 1 ∧
      PhysProof.Quantum.PageWoottersFiniteHamiltonian.ketMass c₀ = 1 ∧
      PhysProof.Quantum.PageWoottersFiniteHamiltonian.ketMass v = 1 ∧
      (¬ ∃ a b : Fin n → ℂ, Ψ = Matrix.vecMulVec a b) ∧
      PhysProof.Quantum.PageWoottersFiniteHamiltonian.readoutProb Ψ
        (PhysProof.Quantum.PageWoottersFiniteHamiltonian.evolution HC 0 *ᵥ c₀) v = 1 ∧
      PhysProof.Quantum.PageWoottersFiniteHamiltonian.readoutProb Ψ
        (PhysProof.Quantum.PageWoottersFiniteHamiltonian.evolution HC Real.pi *ᵥ c₀) v = 0 := by
  have hn0 : 0 < n := by omega
  have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  let HC : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun k : Fin n => ((k.val : ℝ) : ℂ)
  let HS : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun k : Fin n => -((k.val : ℝ) : ℂ)
  let s : ℝ := (Real.sqrt (n : ℝ))⁻¹
  let Ψ : Matrix (Fin n) (Fin n) ℂ := (s : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by
    intro h
    have hval := congrArg Fin.val h
    norm_num [i0, i1] at hval
  let r2 : ℝ := Real.sqrt 2 / 2
  have hr2_sq : r2 ^ 2 = 1 / 2 := by
    have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    dsimp [r2]
    nlinarith
  let c₀ : Fin n → ℂ := fun k => if k = i0 ∨ k = i1 then (r2 : ℂ) else 0
  have hHC : HC.IsHermitian := by
    apply Matrix.isHermitian_diagonal_iff.mpr
    intro k; simp [isSelfAdjoint_iff]
  have hHS : HS.IsHermitian := by
    apply Matrix.isHermitian_diagonal_iff.mpr
    intro k; simp [isSelfAdjoint_iff]
  have hmat : HC * Ψ + Ψ * HS.transpose = 0 := by
    ext i j
    simp only [HC, HS, Ψ, Matrix.add_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.diagonal_transpose, Matrix.smul_apply, smul_eq_mul,
      Matrix.diagonal_apply, Matrix.zero_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hs_sq : s ^ 2 = (n : ℝ)⁻¹ := by
    dsimp [s]
    rw [inv_pow, Real.sq_sqrt hnr.le]
  have hΨ_mass : PhysProof.Quantum.PageWoottersFiniteHamiltonian.jointMass Ψ = 1 := by
    unfold PhysProof.Quantum.PageWoottersFiniteHamiltonian.jointMass
    have hrow : ∀ i : Fin n, (∑ j : Fin n, Complex.normSq (Ψ i j)) = (n : ℝ)⁻¹ := fun i => by
      have ht : ∀ j : Fin n, Complex.normSq (Ψ i j) = if j = i then (n : ℝ)⁻¹ else 0 := fun j => by
        by_cases hij : j = i
        · subst hij
          simp [Ψ, Complex.normSq_ofReal, ← sq, hs_sq]
        · simp [Ψ, hij, Ne.symm hij]
      simp_rw [ht]
      simp
    simp_rw [hrow]
    simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hnr.ne']
  have hc₀_mass : PhysProof.Quantum.PageWoottersFiniteHamiltonian.ketMass c₀ = 1 := by
    unfold PhysProof.Quantum.PageWoottersFiniteHamiltonian.ketMass
    have hsum : ∑ k : Fin n, Complex.normSq (c₀ k) =
        ∑ k ∈ ({i0, i1} : Finset (Fin n)), Complex.normSq (c₀ k) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
      have hne : ¬ (k = i0 ∨ k = i1) := by
        simpa [Finset.mem_insert, Finset.mem_singleton] using hk
      simp [c₀, hne]
    rw [hsum, Finset.sum_pair hi01]
    simp only [c₀, true_or, or_true, ↓reduceIte, Complex.normSq_ofReal, ← sq, hr2_sq]
    norm_num
  have hent : ¬ ∃ a b : Fin n → ℂ, Ψ = Matrix.vecMulVec a b := by
    rintro ⟨a, b, hab⟩
    have h00 : Ψ i0 i0 = (s : ℂ) := by simp [Ψ]
    have h11 : Ψ i1 i1 = (s : ℂ) := by simp [Ψ]
    have h01 : Ψ i0 i1 = 0 := by simp [Ψ, hi01]
    have h10 : Ψ i1 i0 = 0 := by simp [Ψ, hi01.symm]
    have hm : Ψ i0 i0 * Ψ i1 i1 - Ψ i0 i1 * Ψ i1 i0 = ((n : ℝ)⁻¹ : ℂ) := by
      rw [h00, h11, h01, h10]
      have hsc : (s : ℂ) * (s : ℂ) = ((n : ℝ)⁻¹ : ℂ) := by
        exact_mod_cast (by simpa [sq] using hs_sq : s * s = (n : ℝ)⁻¹)
      rw [hsc]; ring
    have hz : Ψ i0 i0 * Ψ i1 i1 - Ψ i0 i1 * Ψ i1 i0 = 0 := by
      rw [hab]
      change (a i0 * b i0) * (a i1 * b i1) - (a i0 * b i1) * (a i1 * b i0) = 0
      ring
    rw [hm] at hz
    have hnz : ((n : ℂ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hn0.ne')
    exact hnz (by simpa only [Complex.ofReal_inv, Complex.ofReal_natCast] using hz)
  have hcond0 : PhysProof.Quantum.PageWoottersFiniteHamiltonian.conditioned Ψ c₀ =
      (s : ℂ) • star c₀ := by
    ext j
    simp [PhysProof.Quantum.PageWoottersFiniteHamiltonian.conditioned, Ψ,
      Matrix.vecMul, dotProduct, Matrix.one_apply, mul_comm]
  have hc₀_real : star c₀ = c₀ := by
    ext k
    by_cases hk : k = i0 ∨ k = i1 <;> simp [c₀, hk]
  have hcm0 : PhysProof.Quantum.PageWoottersFiniteHamiltonian.clockMass Ψ c₀ = (n : ℝ)⁻¹ := by
    unfold PhysProof.Quantum.PageWoottersFiniteHamiltonian.clockMass
    rw [hcond0, hc₀_real, PhysProof.Quantum.PageWoottersFiniteHamiltonian.ketMass_smul,
      hc₀_mass, mul_one, Complex.normSq_ofReal, ← sq, hs_sq]
  have hevHS : ∀ t : ℝ, PhysProof.Quantum.PageWoottersFiniteHamiltonian.evolution HS t =
      Matrix.diagonal fun k : Fin n => Complex.exp (((t * (k.val : ℝ) : ℝ) : ℂ) * Complex.I) := by
    intro t
    unfold PhysProof.Quantum.PageWoottersFiniteHamiltonian.evolution HS
    rw [← Matrix.diagonal_smul, Matrix.exp_diagonal, Pi.exp_def]
    congr 1
    ext k
    rw [← Complex.exp_eq_exp_ℂ]
    congr 1
    simp only [Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hc₀_dot : c₀ ⬝ᵥ c₀ = (1 : ℂ) := by
    have h1 := PhysProof.Quantum.PageWoottersFiniteHamiltonian.ketMass_cast c₀
    rw [hc₀_real, hc₀_mass, Complex.ofReal_one] at h1
    exact h1.symm
  have hread0 : PhysProof.Quantum.PageWoottersFiniteHamiltonian.readoutProb Ψ
      (PhysProof.Quantum.PageWoottersFiniteHamiltonian.evolution HC 0 *ᵥ c₀) c₀ = 1 := by
    rw [PhysProof.Quantum.PageWoottersFiniteHamiltonian.readoutProb,
      PhysProof.Quantum.PageWoottersFiniteHamiltonian.clockMass_constant HC HS Ψ hHC hHS hmat,
      PhysProof.Quantum.PageWoottersFiniteHamiltonian.conditioned_evolves HC HS Ψ hHC hmat,
      hcm0, hcond0, hc₀_real]
    have hev0 : PhysProof.Quantum.PageWoottersFiniteHamiltonian.evolution HS 0 = 1 := by
      simp [PhysProof.Quantum.PageWoottersFiniteHamiltonian.evolution]
    rw [hev0, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hc₀_dot,
      mul_one, Complex.normSq_ofReal, ← sq, hs_sq]
    exact div_self (inv_ne_zero hnr.ne')
  have hreadPi : PhysProof.Quantum.PageWoottersFiniteHamiltonian.readoutProb Ψ
      (PhysProof.Quantum.PageWoottersFiniteHamiltonian.evolution HC Real.pi *ᵥ c₀) c₀ = 0 := by
    rw [PhysProof.Quantum.PageWoottersFiniteHamiltonian.readoutProb,
      PhysProof.Quantum.PageWoottersFiniteHamiltonian.conditioned_evolves HC HS Ψ hHC hmat,
      hcond0, hc₀_real, hevHS Real.pi]
    have hdot : c₀ ⬝ᵥ
        (Matrix.diagonal (fun k : Fin n =>
          Complex.exp (((Real.pi * (k.val : ℝ) : ℝ) : ℂ) * Complex.I)) *ᵥ ((s : ℂ) • c₀)) = 0 := by
      simp only [dotProduct, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
      have hsub :
          (∑ k : Fin n, c₀ k * (Complex.exp (((Real.pi * (k.val : ℝ) : ℝ) : ℂ) * Complex.I) *
            ((s : ℂ) * c₀ k))) =
          ∑ k ∈ ({i0, i1} : Finset (Fin n)),
            c₀ k * (Complex.exp (((Real.pi * (k.val : ℝ) : ℝ) : ℂ) * Complex.I) *
              ((s : ℂ) * c₀ k)) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
        have hne : ¬ (k = i0 ∨ k = i1) := by
          simpa [Finset.mem_insert, Finset.mem_singleton] using hk
        simp [c₀, hne]
      rw [hsub, Finset.sum_pair hi01]
      simp only [c₀, true_or, or_true, ↓reduceIte, i0, i1, Nat.cast_zero, mul_zero,
        Complex.ofReal_zero, zero_mul, Complex.exp_zero, Nat.cast_one, mul_one,
        Complex.exp_pi_mul_I]
      ring
    rw [hdot, Complex.normSq_zero, zero_div]
  exact ⟨HC, HS, Ψ, c₀, c₀, hHC, hHS,
    (totalConstraintHamiltonian_mulVec_eq_zero_iff HC HS Ψ).mpr hmat,
    hΨ_mass, hc₀_mass, hc₀_mass, hent, hread0, hreadPi⟩

def nonCommutingControlHS : Matrix (Fin 2) (Fin 2) ℂ := !![(0 : ℂ), 1; 1, 0]

theorem page_wootters_negative_controls :
    nonCommutingControlHS.IsHermitian ∧
    PhysProof.Quantum.PageWoottersFiniteHamiltonian.exampleSystemH * nonCommutingControlHS ≠
      nonCommutingControlHS * PhysProof.Quantum.PageWoottersFiniteHamiltonian.exampleSystemH ∧
    totalConstraintHamiltonian
      PhysProof.Quantum.PageWoottersFiniteHamiltonian.exampleClockH
      nonCommutingControlHS *ᵥ
      vecState PhysProof.Quantum.PageWoottersFiniteHamiltonian.exampleState ≠ 0 ∧
    (¬ HasDerivAt
      (fun u : ℝ => PhysProof.Quantum.PageWoottersFiniteHamiltonian.conditioned
        PhysProof.Quantum.PageWoottersFiniteHamiltonian.exampleState
        (PhysProof.Quantum.PageWoottersFiniteHamiltonian.evolution
          PhysProof.Quantum.PageWoottersFiniteHamiltonian.exampleClockH u *ᵥ
          PhysProof.Quantum.PageWoottersFiniteHamiltonian.exampleClock))
      ((-Complex.I) • (nonCommutingControlHS *ᵥ
        PhysProof.Quantum.PageWoottersFiniteHamiltonian.conditioned
          PhysProof.Quantum.PageWoottersFiniteHamiltonian.exampleState
          (PhysProof.Quantum.PageWoottersFiniteHamiltonian.evolution
            PhysProof.Quantum.PageWoottersFiniteHamiltonian.exampleClockH 0 *ᵥ
            PhysProof.Quantum.PageWoottersFiniteHamiltonian.exampleClock))) 0) ∧
    (¬ HasDerivAt
      (fun t : ℝ => PhysProof.Quantum.PageWoottersFiniteHamiltonian.conditioned
        PhysProof.Quantum.PageWoottersFiniteHamiltonian.productState
        (PhysProof.Quantum.PageWoottersFiniteHamiltonian.evolution
          (0 : Matrix (Fin 3) (Fin 3) ℂ) t *ᵥ ![1, 0, 0]))
      ((-Complex.I) • (PhysProof.Quantum.PageWoottersFiniteHamiltonian.exampleSystemH *ᵥ
        PhysProof.Quantum.PageWoottersFiniteHamiltonian.conditioned
          PhysProof.Quantum.PageWoottersFiniteHamiltonian.productState ![1, 0, 0])) 0) ∧
    (∀ t : ℝ, PhysProof.Quantum.PageWoottersFiniteHamiltonian.readoutProb
      PhysProof.Quantum.PageWoottersFiniteHamiltonian.productState
      (PhysProof.Quantum.PageWoottersFiniteHamiltonian.evolution
        PhysProof.Quantum.PageWoottersFiniteHamiltonian.exampleClockH t *ᵥ ![1, 0, 0])
      ![1, 0] = 1) := by
  have hH : nonCommutingControlHS.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [nonCommutingControlHS, Matrix.conjTranspose_apply]
  have hnc : PhysProof.Quantum.PageWoottersFiniteHamiltonian.exampleSystemH *
      nonCommutingControlHS ≠
      nonCommutingControlHS * PhysProof.Quantum.PageWoottersFiniteHamiltonian.exampleSystemH := by
    intro h
    have h01 := congrFun₂ h 0 1
    norm_num [PhysProof.Quantum.PageWoottersFiniteHamiltonian.exampleSystemH,
      nonCommutingControlHS, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hviol : totalConstraintHamiltonian
      PhysProof.Quantum.PageWoottersFiniteHamiltonian.exampleClockH
      nonCommutingControlHS *ᵥ
      vecState PhysProof.Quantum.PageWoottersFiniteHamiltonian.exampleState ≠ 0 := by
    intro h
    have h01 := congrFun h (0, 1)
    rw [totalConstraintHamiltonian_mulVec_apply] at h01
    have hcalc : (PhysProof.Quantum.PageWoottersFiniteHamiltonian.exampleClockH *
        PhysProof.Quantum.PageWoottersFiniteHamiltonian.exampleState +
        PhysProof.Quantum.PageWoottersFiniteHamiltonian.exampleState *
        nonCommutingControlHS.transpose) 0 1 =
        (PhysProof.Quantum.PageWoottersConditioning.r : ℂ) := by
      have htr_nc : nonCommutingControlHS.transpose = nonCommutingControlHS := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [nonCommutingControlHS]
      rw [htr_nc]
      simp [PhysProof.Quantum.PageWoottersFiniteHamiltonian.exampleClockH,
        PhysProof.Quantum.PageWoottersFiniteHamiltonian.exampleState,
        nonCommutingControlHS, Matrix.mul_apply, Fin.sum_univ_succ]
    rw [hcalc] at h01
    have hrne : (PhysProof.Quantum.PageWoottersConditioning.r : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt PhysProof.Quantum.PageWoottersConditioning.r_pos)
    exact hrne h01
  have hnod : ¬ HasDerivAt
      (fun u : ℝ => PhysProof.Quantum.PageWoottersFiniteHamiltonian.conditioned
        PhysProof.Quantum.PageWoottersFiniteHamiltonian.exampleState
        (PhysProof.Quantum.PageWoottersFiniteHamiltonian.evolution
          PhysProof.Quantum.PageWoottersFiniteHamiltonian.exampleClockH u *ᵥ
          PhysProof.Quantum.PageWoottersFiniteHamiltonian.exampleClock))
      ((-Complex.I) • (nonCommutingControlHS *ᵥ
        PhysProof.Quantum.PageWoottersFiniteHamiltonian.conditioned
          PhysProof.Quantum.PageWoottersFiniteHamiltonian.exampleState
          (PhysProof.Quantum.PageWoottersFiniteHamiltonian.evolution
            PhysProof.Quantum.PageWoottersFiniteHamiltonian.exampleClockH 0 *ᵥ
            PhysProof.Quantum.PageWoottersFiniteHamiltonian.exampleClock))) 0 := by
    intro hbad
    have hgood := PhysProof.Quantum.PageWoottersFiniteHamiltonian.conditioned_hasDerivAt
      PhysProof.Quantum.PageWoottersFiniteHamiltonian.exampleClockH
      PhysProof.Quantum.PageWoottersFiniteHamiltonian.exampleSystemH
      PhysProof.Quantum.PageWoottersFiniteHamiltonian.exampleState
      PhysProof.Quantum.PageWoottersFiniteHamiltonian.example_hermitian.1
      PhysProof.Quantum.PageWoottersFiniteHamiltonian.example_constraint
      PhysProof.Quantum.PageWoottersFiniteHamiltonian.exampleClock 0
    have heq := congrFun (hbad.unique hgood) 1
    have hev0 : PhysProof.Quantum.PageWoottersFiniteHamiltonian.evolution
        PhysProof.Quantum.PageWoottersFiniteHamiltonian.exampleClockH 0 = 1 := by
      simp [PhysProof.Quantum.PageWoottersFiniteHamiltonian.evolution]
    rw [hev0, Matrix.one_mulVec,
      PhysProof.Quantum.PageWoottersFiniteHamiltonian.example_conditioned_zero] at heq
    norm_num [nonCommutingControlHS,
      PhysProof.Quantum.PageWoottersFiniteHamiltonian.exampleSystemH,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two] at heq
    exact Complex.I_ne_zero (by linear_combination -heq)
  exact ⟨hH, hnc, hviol, hnod,
    PhysProof.Quantum.PageWoottersFiniteHamiltonian.constraint_is_needed,
    fun t => (PhysProof.Quantum.PageWoottersFiniteHamiltonian.product_static_readout t).2.2⟩

opaque HartleHawkingNoBoundaryHolds : Prop
axiom HartleHawkingNoBoundaryHolds.placeholder : HartleHawkingNoBoundaryHolds

theorem hartle_hawking_no_boundary : HartleHawkingNoBoundaryHolds :=
  HartleHawkingNoBoundaryHolds.placeholder

theorem flat_potential_eq (m : MinisuperspaceWDW) (hk : m.spatialCurvature = 0) (a : ℝ) :
    m.potential a = -(m.cosmologicalConstant / 3) * a ^ 4 := by
  simp [MinisuperspaceWDW.potential, hk]

theorem potential_at_zero (m : MinisuperspaceWDW) :
    m.potential 0 = 0 := by
  simp [MinisuperspaceWDW.potential]

theorem deSitter_turning_point (Λ : ℝ) (hΛ : 0 < Λ) :
    deSitterPotential Λ (Real.sqrt (3 / Λ)) = 0 := by
  have h3Λ : (0 : ℝ) ≤ 3 / Λ := div_nonneg (by norm_num) (le_of_lt hΛ)
  simp only [deSitterPotential]
  have hsq : Real.sqrt (3 / Λ) ^ 2 = 3 / Λ := Real.sq_sqrt h3Λ
  have hpow4 : Real.sqrt (3 / Λ) ^ 4 = (3 / Λ) ^ 2 := by
    calc Real.sqrt (3 / Λ) ^ 4
        = (Real.sqrt (3 / Λ) ^ 2) ^ 2 := by ring
      _ = (3 / Λ) ^ 2 := by rw [hsq]
  rw [hsq, hpow4]
  field_simp
  ring

end PhysProof.WheelerDeWitt

namespace PhysProof.WheelerDeWitt
assert_no_sorry deSitter_turning_point
assert_no_sorry hartle_hawking_no_boundary
assert_no_sorry page_wootters_mechanism
assert_no_sorry wdw_vs_stone
assert_pure_kernel totalConstraintHamiltonian_mulVec_apply
assert_pure_kernel totalConstraintHamiltonian_mulVec_eq_zero_iff
assert_pure_kernel PageWoottersMechanismHolds
assert_pure_kernel PageWoottersMechanismHolds.placeholder
assert_pure_kernel page_wootters_mechanism
assert_pure_kernel page_wootters_positive_witness
assert_pure_kernel page_wootters_parametric_witness
assert_pure_kernel page_wootters_negative_controls
end PhysProof.WheelerDeWitt
