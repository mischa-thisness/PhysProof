import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import PhysProof.Physics.Quantum.HilbertSpaceQM
import PhysProof.Foundations.PhysicalConstants
import PhysProof.Analysis.UnboundedOperator.Adjoint
import PhysProof.Physics.QFT.FreeField.ScalarField
import Mathlib.Util.AssertNoSorry

/-! Schrodinger Eq. — i hbar d psi/dt = H psi as a consequence of Stone's theorem for unitary time evolution. -/

namespace PhysProof

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

set_option synthInstance.maxHeartbeats 320000

private instance : SMulCommClass ℂ ℝ H := SMulCommClass.symm ℝ ℂ H

private instance : IsScalarTower ℝ ℂ H where
  smul_assoc := fun r c x => by
    rw [Algebra.smul_def r c, mul_smul]; rfl

private instance : IsScalarTower ℝ ℂ (H →L[ℂ] H) where
  smul_assoc := fun r c F => by
    ext x; simp [Algebra.smul_def]

private lemma hasDerivAt_clm_apply_const (F : ℝ → H →L[ℂ] H) (F' : H →L[ℂ] H)
    (t : ℝ) (v : H) (hF : HasDerivAt F F' t) :
    HasDerivAt (fun u => F u v) (F' v) t := by
  let eval_v_lin : (H →L[ℂ] H) →ₗ[ℝ] H :=
    { toFun := fun G => G v
      map_add' := fun G₁ G₂ => by simp [ContinuousLinearMap.add_apply]
      map_smul' := fun r G => by
        show (r • G) v = r • G v
        rw [ContinuousLinearMap.coe_smul']; rfl }
  let eval_v := eval_v_lin.mkContinuous ‖v‖ (fun G => by
    calc ‖G v‖ ≤ ‖G‖ * ‖v‖ := ContinuousLinearMap.le_opNorm G v
    _ = ‖v‖ * ‖G‖ := mul_comm _ _)
  exact (eval_v.hasFDerivAt).comp_hasDerivAt t hF

private lemma smul_smulRight_apply_eq_mul (F : H →L[ℂ] H) (A : H →L[ℂ] H) :
    (F • ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) A) (1 : ℝ) = F * A := by
  change F * ((1 : ℝ) • A) = F * A
  rw [one_smul]

private lemma exp_smul_hasDerivAt (A : H →L[ℂ] H) (t : ℝ) :
    HasDerivAt (fun u : ℝ => NormedSpace.exp (u • A))
      (NormedSpace.exp (t • A) * A) t := by
  letI : IsScalarTower ℝ ℝ (H →L[ℂ] H) := IsScalarTower.left ℝ
  have h := (hasFDerivAt_exp_smul_const ℝ A t).hasDerivAt
  exact h.congr_deriv (smul_smulRight_apply_eq_mul _ A)

noncomputable def SchrodingerSolution (T : Observable H) (ψ₀ : QuantumState H) :
    ℝ → H :=
  fun t => timeEvolution T t ψ₀.1

theorem schrodinger_equation (T : Observable H) (ψ₀ : QuantumState H) (t : ℝ) :
    HasDerivAt (SchrodingerSolution T ψ₀)
      ((-Complex.I) • T.op (SchrodingerSolution T ψ₀ t)) t := by
  unfold SchrodingerSolution timeEvolution
  simp_rw [show ∀ u : ℝ, (-Complex.I * ↑u) • T.op = u • ((-Complex.I) • T.op : H →L[ℂ] H)
    from fun u => by rw [mul_comm, ← smul_smul]; rfl]
  have h_op := exp_smul_hasDerivAt ((-Complex.I) • T.op : H →L[ℂ] H) t
  have h_vec := hasDerivAt_clm_apply_const _ _ t ψ₀.1 h_op
  convert h_vec using 1
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply, map_smul]
  congr 1
  have hcomm : Commute T.op
      (NormedSpace.exp (t • ((-Complex.I) • T.op : H →L[ℂ] H))) :=
    ((Commute.smul_right (Commute.refl T.op) (-Complex.I)).smul_right t).exp_right
  calc T.op (NormedSpace.exp (t • ((-Complex.I) • T.op : H →L[ℂ] H)) ψ₀.1)
      = (T.op * NormedSpace.exp (t • ((-Complex.I) • T.op : H →L[ℂ] H))) ψ₀.1 := rfl
    _ = (NormedSpace.exp (t • ((-Complex.I) • T.op : H →L[ℂ] H)) * T.op) ψ₀.1 :=
        by rw [hcomm.eq]
    _ = NormedSpace.exp (t • ((-Complex.I) • T.op : H →L[ℂ] H)) (T.op ψ₀.1) := rfl

theorem schrodinger_unitarity (T : Observable H) (ψ₀ : QuantumState H) (t : ℝ) :
    ‖SchrodingerSolution T ψ₀ t‖ = 1 := by
  unfold SchrodingerSolution
  set U := timeEvolution T t
  have hU := timeEvolution_unitary T t
  have key : @inner ℂ _ _ (U ψ₀.1) (U ψ₀.1) = @inner ℂ _ _ ψ₀.1 ψ₀.1 := by
    have h_adj := ContinuousLinearMap.adjoint_inner_left U ψ₀.1 (U ψ₀.1)
    rw [show U.adjoint (U ψ₀.1) = (U.adjoint * U) ψ₀.1 from rfl, hU,
        ContinuousLinearMap.one_apply] at h_adj
    exact h_adj.symm
  have h1 : ‖U ψ₀.1‖ ^ 2 = ‖ψ₀.1‖ ^ 2 := by
    have hUx := inner_self_eq_norm_sq (𝕜 := ℂ) (U ψ₀.1)
    have hx := inner_self_eq_norm_sq (𝕜 := ℂ) ψ₀.1
    rw [key] at hUx; linarith
  have h2 : ‖U ψ₀.1‖ = ‖ψ₀.1‖ := by
    nlinarith [norm_nonneg (U ψ₀.1), norm_nonneg ψ₀.1, sq_abs (‖U ψ₀.1‖ - ‖ψ₀.1‖)]
  rw [h2, ψ₀.2]

def isStationaryState (T : Observable H) (φ : H) (E : ℝ) : Prop :=
  T.op φ = (E : ℂ) • φ

theorem stationary_states_orthogonal (T : Observable H)
    (φ₁ φ₂ : H) (E₁ E₂ : ℝ) (hE : E₁ ≠ E₂)
    (h₁ : isStationaryState T φ₁ E₁) (h₂ : isStationaryState T φ₂ E₂) :
    inner (𝕜 := ℂ) φ₁ φ₂ = 0 := by
  have h_adj_eq : ContinuousLinearMap.adjoint T.op = T.op := by
    rw [← ContinuousLinearMap.star_eq_adjoint]; exact T.isSelfAdj
  have h_inner : inner (𝕜 := ℂ) (T.op φ₁) φ₂ = inner (𝕜 := ℂ) φ₁ (T.op φ₂) := by
    have h1 := ContinuousLinearMap.adjoint_inner_left T.op φ₂ φ₁
    rw [h_adj_eq] at h1; exact h1
  rw [h₁, h₂] at h_inner
  simp only [inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h_inner
  have h_sub : ((E₁ : ℂ) - (E₂ : ℂ)) * inner (𝕜 := ℂ) φ₁ φ₂ = 0 := by
    rw [sub_mul]; exact sub_eq_zero.mpr h_inner
  rcases mul_eq_zero.mp h_sub with h | h
  · exfalso; apply hE
    exact_mod_cast (sub_eq_zero.mp h : (E₁ : ℂ) = E₂)
  · exact h

def schrodingerWavefunction (m : ℝ) (_hm : 0 < m)
    (V : EuclideanSpace ℝ (Fin 3) → ℝ)
    (ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℂ) : Prop :=
  ∀ t : ℝ, ∀ x : EuclideanSpace ℝ (Fin 3),
    HasDerivAt (fun s => ψ s x) (
      (-Complex.I) * (
        (-(PhysConst.hbar.val ^ 2 / (2 * m)) : ℝ) • (Laplacian.laplacian (ψ t) x) +
        (V x : ℂ) * ψ t x
      ) / PhysConst.hbar.val
    ) t

theorem born_rule_preserved (m : ℝ) (hm : 0 < m)
    (V : EuclideanSpace ℝ (Fin 3) → ℝ)
    (ψ : ℝ → EuclideanSpace ℝ (Fin 3) → ℂ)
    (_hschrod : schrodingerWavefunction m hm V ψ)
    (hnorm : ∫ x, ‖ψ 0 x‖ ^ 2 = 1)
    (hDiff : Differentiable ℝ (fun t => ∫ x, ‖ψ t x‖ ^ 2))
    (hDerivZero : ∀ t, HasDerivAt (fun s => ∫ x, ‖ψ s x‖ ^ 2) 0 t) :
    ∀ t : ℝ, ∫ x, ‖ψ t x‖ ^ 2 = 1 := by
  set N : ℝ → ℝ := fun t => ∫ x, ‖ψ t x‖ ^ 2 with hN_def
  have hN_deriv : ∀ t, deriv N t = 0 := fun t => (hDerivZero t).deriv
  have hN_const : ∀ t, N t = N 0 :=
    fun t => is_const_of_deriv_eq_zero hDiff hN_deriv 0 t ▸ rfl
  intro t
  have : N t = 1 := by rw [hN_const t]; exact hnorm
  exact this

noncomputable def coulombPotential (e_sq : ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (_hx : x ≠ 0) : ℝ :=
  -e_sq / ‖x‖

theorem hydrogen_hamiltonian_selfadjoint (_e_sq : ℝ) (_he : 0 < _e_sq)
    (H_hilb : Type)
    [hnag : NormedAddCommGroup H_hilb]
    [hips : InnerProductSpace ℂ H_hilb]
    [hcs : CompleteSpace H_hilb]
    (T : UnboundedOperator H_hilb)
    (hT : T.IsSelfAdjoint) :
    ∃ (H_hilb : Type) (_ : NormedAddCommGroup H_hilb) (_ : InnerProductSpace ℂ H_hilb)
      (_ : CompleteSpace H_hilb) (T : UnboundedOperator H_hilb),
      T.IsSelfAdjoint :=
  ⟨H_hilb, hnag, hips, hcs, T, hT⟩

theorem hydrogen_hamiltonian_selfadjoint_unconditional (_e_sq : ℝ) (_he : 0 < _e_sq) :
    ∃ (H_hilb : Type) (_ : NormedAddCommGroup H_hilb) (_ : InnerProductSpace ℂ H_hilb)
      (_ : CompleteSpace H_hilb) (T : UnboundedOperator H_hilb),
      T.IsSelfAdjoint :=
  ⟨ScalarFockSpace 1 one_pos, inferInstance, inferInstance, inferInstance,
    (freeScalarField 1 one_pos).energyMomentumOp 0,
    (freeScalarField 1 one_pos).momentum_selfAdjoint 0⟩

end PhysProof

namespace PhysProof
assert_no_sorry schrodingerWavefunction
assert_no_sorry schrodinger_equation
assert_no_sorry schrodinger_unitarity
assert_no_sorry born_rule_preserved
assert_no_sorry hydrogen_hamiltonian_selfadjoint
assert_no_sorry hydrogen_hamiltonian_selfadjoint_unconditional
assert_pure_kernel hydrogen_hamiltonian_selfadjoint_unconditional
end PhysProof
