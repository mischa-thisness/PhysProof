import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Lieb-Robinson Light Cone — Unitary Heisenberg evolution and factorial/exponential bounds. -/

set_option linter.style.longLine false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

noncomputable section

open scoped BigOperators ComplexOrder

namespace PhysProof.QuantumInfo.LiebRobinson

section CommutatorOps

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def commOp (A B : H →L[ℂ] H) : H →L[ℂ] H :=
  A * B - B * A

theorem commOp_norm_le (A B : H →L[ℂ] H) :
    ‖commOp A B‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  unfold commOp
  have h1 : ‖A * B - B * A‖ ≤ ‖A * B‖ + ‖B * A‖ := norm_sub_le _ _
  have h2 : ‖A * B‖ ≤ ‖A‖ * ‖B‖ := ContinuousLinearMap.opNorm_comp_le A B
  have h3 : ‖B * A‖ ≤ ‖B‖ * ‖A‖ := ContinuousLinearMap.opNorm_comp_le B A
  linarith

theorem commOp_add_left (A₁ A₂ B : H →L[ℂ] H) :
    commOp (A₁ + A₂) B = commOp A₁ B + commOp A₂ B := by
  unfold commOp
  simp only [add_mul, mul_add]
  abel

theorem commOp_sum_left {ι : Type*} (s : Finset ι) (f : ι → (H →L[ℂ] H)) (B : H →L[ℂ] H) :
    commOp (∑ i ∈ s, f i) B = ∑ i ∈ s, commOp (f i) B := by
  unfold commOp
  simp only [Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

theorem commOp_neg_left (A B : H →L[ℂ] H) :
    commOp (-A) B = -commOp A B := by
  unfold commOp
  simp only [neg_mul, mul_neg]
  abel

theorem commOp_smul_right (c : ℂ) (A B : H →L[ℂ] H) :
    commOp A (c • B) = c • commOp A B := by
  unfold commOp
  simp only [mul_smul_comm, smul_mul_assoc, smul_sub]

end CommutatorOps

section UnitaryEvolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private noncomputable instance : NormedAlgebra ℚ (H →L[ℂ] H) :=
  NormedAlgebra.restrictScalars ℚ ℂ (H →L[ℂ] H)

private noncomputable instance : NormedAlgebra ℝ (H →L[ℂ] H) :=
  NormedAlgebra.restrictScalars ℝ ℂ (H →L[ℂ] H)

private instance : IsScalarTower ℝ ℂ (H →L[ℂ] H) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

def unitaryExp (K : H →L[ℂ] H) (t : ℝ) : H →L[ℂ] H :=
  NormedSpace.exp ((Complex.I * (t : ℂ)) • K)

theorem unitaryExp_zero (K : H →L[ℂ] H) : unitaryExp K 0 = 1 := by
  simp [unitaryExp, NormedSpace.exp_zero]

theorem unitaryExp_mul_neg (K : H →L[ℂ] H) (t : ℝ) :
    unitaryExp K t * unitaryExp K (-t) = 1 := by
  unfold unitaryExp
  have hc : Commute ((Complex.I * (t : ℂ)) • K) ((Complex.I * ((-t : ℝ) : ℂ)) • K) :=
    ((Commute.refl K).smul_left _).smul_right _
  rw [← NormedSpace.exp_add_of_commute hc, ← add_smul]
  have h0 : Complex.I * (t : ℂ) + Complex.I * ((-t : ℝ) : ℂ) = 0 := by
    push_cast; ring
  rw [h0, zero_smul, NormedSpace.exp_zero]

theorem unitaryExp_neg_mul (K : H →L[ℂ] H) (t : ℝ) :
    unitaryExp K (-t) * unitaryExp K t = 1 := by
  simpa [neg_neg] using unitaryExp_mul_neg K (-t)

theorem unitaryExp_neg_ham (K : H →L[ℂ] H) (t : ℝ) :
    unitaryExp (-K) t = unitaryExp K (-t) := by
  unfold unitaryExp
  congr 1
  simp only [smul_neg, Complex.ofReal_neg, mul_neg, neg_smul]

theorem unitaryExp_mem_unitary {K : H →L[ℂ] H} (hK : IsSelfAdjoint K) (t : ℝ) :
    unitaryExp K t ∈ unitary (H →L[ℂ] H) := by
  unfold unitaryExp
  apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
  rw [skewAdjoint.mem_iff, star_smul, hK.star_eq]
  simp [Complex.conj_ofReal, Complex.conj_I]

theorem norm_unitary_le_one {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H)) :
    ‖U‖ ≤ 1 := by
  rw [Unitary.mem_iff] at hU
  have hadj : U.adjoint * U = 1 := by
    simpa [ContinuousLinearMap.star_eq_adjoint] using hU.1
  apply ContinuousLinearMap.opNorm_le_bound U zero_le_one
  intro x
  have hinner : inner (𝕜 := ℂ) (U x) (U x) = inner (𝕜 := ℂ) x x := by
    rw [← ContinuousLinearMap.adjoint_inner_left U]
    change inner (𝕜 := ℂ) ((U.adjoint * U) x) x = inner (𝕜 := ℂ) x x
    rw [hadj]
    rfl
  have hsq : ‖U x‖ ^ 2 = ‖x‖ ^ 2 := by
    have h1 := congrArg RCLike.re hinner
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    simpa [← Complex.ofReal_pow] using h1
  have hnorm : ‖U x‖ = ‖x‖ := by
    nlinarith [norm_nonneg (U x), norm_nonneg x]
  rw [hnorm, one_mul]

def heisenbergEvo (K : H →L[ℂ] H) (t : ℝ) (A : H →L[ℂ] H) : H →L[ℂ] H :=
  unitaryExp K t * A * unitaryExp K (-t)

theorem heisenbergEvo_zero (K A : H →L[ℂ] H) :
    heisenbergEvo K 0 A = A := by
  simp [heisenbergEvo, unitaryExp_zero]

theorem heisenbergEvo_neg_ham (K : H →L[ℂ] H) (t : ℝ) (A : H →L[ℂ] H) :
    heisenbergEvo (-K) t A = heisenbergEvo K (-t) A := by
  unfold heisenbergEvo
  rw [unitaryExp_neg_ham, unitaryExp_neg_ham, neg_neg]

theorem norm_heisenbergEvo {K : H →L[ℂ] H} (hK : IsSelfAdjoint K) (t : ℝ) (A : H →L[ℂ] H) :
    ‖heisenbergEvo K t A‖ = ‖A‖ := by
  have hU1 : ‖unitaryExp K t‖ ≤ 1 := norm_unitary_le_one (unitaryExp_mem_unitary hK t)
  have hU2 : ‖unitaryExp K (-t)‖ ≤ 1 := norm_unitary_le_one (unitaryExp_mem_unitary hK (-t))
  apply le_antisymm
  · unfold heisenbergEvo
    calc ‖unitaryExp K t * A * unitaryExp K (-t)‖
      _ ≤ ‖unitaryExp K t * A‖ * ‖unitaryExp K (-t)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖unitaryExp K t‖ * ‖A‖) * ‖unitaryExp K (-t)‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ (1 * ‖A‖) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hU1 (norm_nonneg A)) hU2 (norm_nonneg _)
            (by positivity)
      _ = ‖A‖ := by ring
  · have hinv : A = unitaryExp K (-t) * heisenbergEvo K t A * unitaryExp K t := by
      unfold heisenbergEvo
      rw [← mul_assoc, ← mul_assoc, unitaryExp_neg_mul, one_mul, mul_assoc,
        unitaryExp_neg_mul, mul_one]
    conv_lhs => rw [hinv]
    calc ‖unitaryExp K (-t) * heisenbergEvo K t A * unitaryExp K t‖
      _ ≤ ‖unitaryExp K (-t) * heisenbergEvo K t A‖ * ‖unitaryExp K t‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖unitaryExp K (-t)‖ * ‖heisenbergEvo K t A‖) * ‖unitaryExp K t‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ (1 * ‖heisenbergEvo K t A‖) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hU2 (norm_nonneg _)) hU1 (norm_nonneg _)
            (by positivity)
      _ = ‖heisenbergEvo K t A‖ := by ring

theorem commOp_heisenbergEvo_eq (K : H →L[ℂ] H) (t : ℝ) (A B : H →L[ℂ] H) :
    commOp (heisenbergEvo K t A) B = heisenbergEvo K t (commOp A (heisenbergEvo K (-t) B)) := by
  unfold commOp heisenbergEvo
  simp only [neg_neg, mul_sub, sub_mul, mul_assoc]
  rw [unitaryExp_mul_neg, mul_one]
  have h1 : B * (unitaryExp K t * (A * unitaryExp K (-t))) =
      unitaryExp K t * (unitaryExp K (-t) * (B * (unitaryExp K t * (A * unitaryExp K (-t))))) := by
    rw [← mul_assoc (unitaryExp K t) (unitaryExp K (-t)), unitaryExp_mul_neg, one_mul]
  conv_lhs => rw [h1]

theorem norm_commOp_heisenbergEvo_eq {K : H →L[ℂ] H} (hK : IsSelfAdjoint K) (t : ℝ)
    (A B : H →L[ℂ] H) :
    ‖commOp (heisenbergEvo K t A) B‖ = ‖commOp A (heisenbergEvo K (-t) B)‖ := by
  rw [commOp_heisenbergEvo_eq, norm_heisenbergEvo hK]

theorem commute_unitaryExp_of_commOp_zero {K A : H →L[ℂ] H} (hzero : commOp K A = 0) (t : ℝ) :
    Commute (unitaryExp K t) A := by
  unfold unitaryExp
  have hc : Commute K A := by
    unfold commOp at hzero
    rwa [sub_eq_zero] at hzero
  exact (hc.smul_left _).exp_left

theorem commute_unitaryExp_self (K : H →L[ℂ] H) (t : ℝ) :
    Commute (unitaryExp K t) K := by
  unfold unitaryExp
  exact ((Commute.refl K).smul_left _).exp_left

theorem hasDerivAt_unitaryExp (K : H →L[ℂ] H) (t : ℝ) :
    HasDerivAt (fun s : ℝ => unitaryExp K s) (unitaryExp K t * (Complex.I • K)) t := by
  have hsmul : ∀ s : ℝ, (Complex.I * (s : ℂ)) • K = s • (Complex.I • K) := fun s => by
    rw [← smul_assoc, Complex.real_smul, mul_comm]
  have hfun : (fun s : ℝ => unitaryExp K s) = fun s : ℝ => NormedSpace.exp (s • (Complex.I • K)) := by
    funext s
    rw [unitaryExp, hsmul s]
  rw [hfun]
  have hval : NormedSpace.exp (t • (Complex.I • K)) = unitaryExp K t := by
    rw [unitaryExp, hsmul t]
  rw [← hval]
  exact hasDerivAt_exp_smul_const (Complex.I • K) t

theorem hasDerivAt_unitaryExp_neg (K : H →L[ℂ] H) (t : ℝ) :
    HasDerivAt (fun s : ℝ => unitaryExp K (-s)) (-(unitaryExp K (-t) * (Complex.I • K))) t := by
  have hfun : (fun s : ℝ => unitaryExp K (-s)) = fun s : ℝ => unitaryExp (-K) s := by
    funext s
    exact (unitaryExp_neg_ham K s).symm
  have hd : unitaryExp (-K) t * (Complex.I • (-K)) = -(unitaryExp K (-t) * (Complex.I • K)) := by
    rw [unitaryExp_neg_ham, smul_neg, mul_neg]
  rw [hfun, ← hd]
  exact hasDerivAt_unitaryExp (-K) t

theorem hasDerivAt_heisenbergEvo (K X : H →L[ℂ] H) (t : ℝ) :
    HasDerivAt (fun s : ℝ => heisenbergEvo K s X)
      (Complex.I • commOp K (heisenbergEvo K t X)) t := by
  have h1 : HasDerivAt (fun s : ℝ => unitaryExp K s * X)
      ((unitaryExp K t * (Complex.I • K)) * X) t := by
    simpa using (hasDerivAt_unitaryExp K t).mul_const X
  have h2 := h1.mul (hasDerivAt_unitaryExp_neg K t)
  have hcomm : unitaryExp K t * (Complex.I • K) = Complex.I • (K * unitaryExp K t) := by
    rw [mul_smul_comm, (commute_unitaryExp_self K t).eq]
  have hcomm_neg : unitaryExp K (-t) * (Complex.I • K) = Complex.I • (unitaryExp K (-t) * K) := by
    rw [mul_smul_comm]
  have hderiv :
      unitaryExp K t * (Complex.I • K) * X * unitaryExp K (-t) +
        unitaryExp K t * X * -(unitaryExp K (-t) * (Complex.I • K)) =
      Complex.I • commOp K (heisenbergEvo K t X) := by
    rw [hcomm, hcomm_neg, mul_neg, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← smul_neg,
      ← smul_add]
    congr 1
    unfold commOp heisenbergEvo
    simp only [mul_assoc]
    abel
  rw [← hderiv]
  exact h2

theorem hasDerivAt_heisenbergEvo_neg (K B : H →L[ℂ] H) (t : ℝ) :
    HasDerivAt (fun s : ℝ => heisenbergEvo K (-s) B)
      ((-Complex.I) • commOp K (heisenbergEvo K (-t) B)) t := by
  have hfun : (fun s : ℝ => heisenbergEvo K (-s) B) = fun s : ℝ => heisenbergEvo (-K) s B := by
    funext s
    exact (heisenbergEvo_neg_ham K s B).symm
  have hd : Complex.I • commOp (-K) (heisenbergEvo (-K) t B) =
      (-Complex.I) • commOp K (heisenbergEvo K (-t) B) := by
    rw [heisenbergEvo_neg_ham, commOp_neg_left, smul_neg, neg_smul]
  rw [hfun, ← hd]
  exact hasDerivAt_heisenbergEvo (-K) B t

theorem hasDerivAt_interactionComm (K₀ V A B : H →L[ℂ] H)
    (hComm : commOp K₀ A = 0) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ => heisenbergEvo K₀ s (commOp A (heisenbergEvo (K₀ + V) (-s) B)))
      ((-Complex.I) • commOp A (heisenbergEvo K₀ t (commOp V (heisenbergEvo (K₀ + V) (-t) B)))) t := by
  let G : ℝ → (H →L[ℂ] H) := fun s => heisenbergEvo K₀ s (heisenbergEvo (K₀ + V) (-s) B)
  have hF_eq : (fun s : ℝ => heisenbergEvo K₀ s (commOp A (heisenbergEvo (K₀ + V) (-s) B))) =
      fun s => commOp A (G s) := by
    funext s
    have hc1 := (commute_unitaryExp_of_commOp_zero hComm s).eq
    have hc2 := (commute_unitaryExp_of_commOp_zero hComm (-s)).eq
    unfold G commOp heisenbergEvo
    simp only [mul_sub, sub_mul, mul_assoc]
    have hL : unitaryExp K₀ s * (A * (unitaryExp (K₀ + V) (-s) * (B * (unitaryExp (K₀ + V) (- -s) * unitaryExp K₀ (-s))))) =
        A * (unitaryExp K₀ s * (unitaryExp (K₀ + V) (-s) * (B * (unitaryExp (K₀ + V) (- -s) * unitaryExp K₀ (-s))))) := by
      rw [← mul_assoc (unitaryExp K₀ s) A, hc1, mul_assoc A (unitaryExp K₀ s)]
    have hR : unitaryExp K₀ s * (unitaryExp (K₀ + V) (-s) * (B * (unitaryExp (K₀ + V) (- -s) * (A * unitaryExp K₀ (-s))))) =
        unitaryExp K₀ s * (unitaryExp (K₀ + V) (-s) * (B * (unitaryExp (K₀ + V) (- -s) * (unitaryExp K₀ (-s) * A)))) := by
      rw [← hc2]
    rw [hL, hR]
  have hG : HasDerivAt G
      ((-Complex.I) • heisenbergEvo K₀ t (commOp V (heisenbergEvo (K₀ + V) (-t) B))) t := by
    have h1 := (hasDerivAt_unitaryExp K₀ t).mul (hasDerivAt_heisenbergEvo_neg (K₀ + V) B t)
    have h2 := h1.mul (hasDerivAt_unitaryExp_neg K₀ t)
    have hderiv :
        (unitaryExp K₀ t * (Complex.I • K₀) * heisenbergEvo (K₀ + V) (-t) B +
          unitaryExp K₀ t * ((-Complex.I) • commOp (K₀ + V) (heisenbergEvo (K₀ + V) (-t) B))) *
            unitaryExp K₀ (-t) +
          unitaryExp K₀ t * heisenbergEvo (K₀ + V) (-t) B *
            -(unitaryExp K₀ (-t) * (Complex.I • K₀)) =
        (-Complex.I) • heisenbergEvo K₀ t (commOp V (heisenbergEvo (K₀ + V) (-t) B)) := by
      set Y := heisenbergEvo (K₀ + V) (-t) B
      have hcK : unitaryExp K₀ (-t) * (Complex.I • K₀) = Complex.I • (K₀ * unitaryExp K₀ (-t)) := by
        rw [mul_smul_comm, (commute_unitaryExp_self K₀ (-t)).eq]
      have ht1 : unitaryExp K₀ t * (Complex.I • K₀) * Y * unitaryExp K₀ (-t) =
          Complex.I • (unitaryExp K₀ t * K₀ * Y * unitaryExp K₀ (-t)) := by
        simp only [mul_smul_comm, smul_mul_assoc]
      have ht2 : unitaryExp K₀ t * ((-Complex.I) • commOp (K₀ + V) Y) * unitaryExp K₀ (-t) =
          -(Complex.I • (unitaryExp K₀ t * commOp (K₀ + V) Y * unitaryExp K₀ (-t))) := by
        rw [neg_smul, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc]
      have ht3 : unitaryExp K₀ t * Y * -(unitaryExp K₀ (-t) * (Complex.I • K₀)) =
          -(Complex.I • (unitaryExp K₀ t * Y * K₀ * unitaryExp K₀ (-t))) := by
        rw [hcK, mul_neg, mul_smul_comm]
        simp only [mul_assoc]
      rw [add_mul, ht1, ht2, ht3, neg_smul, ← smul_neg, ← smul_neg, ← smul_add, ← smul_add,
        ← smul_neg]
      congr 1
      unfold commOp heisenbergEvo
      simp only [add_mul, mul_add, mul_sub, sub_mul, mul_assoc]
      abel
    rw [← hderiv]
    exact h2
  rw [hF_eq]
  have hA1 : HasDerivAt (fun s => A * G s) (A * ((-Complex.I) • heisenbergEvo K₀ t (commOp V (heisenbergEvo (K₀ + V) (-t) B)))) t := by
    simpa using hG.const_mul A
  have hA2 : HasDerivAt (fun s => G s * A) (((-Complex.I) • heisenbergEvo K₀ t (commOp V (heisenbergEvo (K₀ + V) (-t) B))) * A) t := by
    simpa using hG.mul_const A
  have hsub := hA1.sub hA2
  have hrew :
      A * ((-Complex.I) • heisenbergEvo K₀ t (commOp V (heisenbergEvo (K₀ + V) (-t) B))) -
        ((-Complex.I) • heisenbergEvo K₀ t (commOp V (heisenbergEvo (K₀ + V) (-t) B))) * A =
      (-Complex.I) • commOp A (heisenbergEvo K₀ t (commOp V (heisenbergEvo (K₀ + V) (-t) B))) := by
    unfold commOp
    rw [mul_smul_comm, smul_mul_assoc, smul_sub]
  rw [← hrew]
  exact hsub

end UnitaryEvolution

section LocalInteractions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {V ι : Type*} [DecidableEq V] [Fintype ι]

structure LocalHamiltonian (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (V ι : Type*) [DecidableEq V] [Fintype ι] where
  supp : ι → Finset V
  term : ι → (H →L[ℂ] H)
  term_sa : ∀ i, IsSelfAdjoint (term i)
  disjoint_comm : ∀ i j, Disjoint (supp i) (supp j) → commOp (term i) (term j) = 0

def LocalHamiltonian.totalH (LH : LocalHamiltonian H V ι) : H →L[ℂ] H :=
  ∑ i : ι, LH.term i

theorem LocalHamiltonian.totalH_sa (LH : LocalHamiltonian H V ι) :
    IsSelfAdjoint LH.totalH := by
  unfold totalH IsSelfAdjoint
  rw [star_sum]
  exact Finset.sum_congr rfl fun i _ => (LH.term_sa i).star_eq

def LocalHamiltonian.IsSupportedOn (LH : LocalHamiltonian H V ι) (A : H →L[ℂ] H)
    (S : Finset V) : Prop :=
  ∀ i : ι, Disjoint (LH.supp i) S → commOp (LH.term i) A = 0

theorem LocalHamiltonian.term_isSupportedOn (LH : LocalHamiltonian H V ι) (j : ι) :
    LH.IsSupportedOn (LH.term j) (LH.supp j) :=
  fun i hdisj => LH.disjoint_comm i j hdisj

def HopSeparated (LH : LocalHamiltonian H V ι) (Y : Finset V) : ℕ → Finset V → Prop
  | 0, _ => True
  | n + 1, S =>
    Disjoint S Y ∧
    ∀ i : ι, ¬ Disjoint (LH.supp i) S → HopSeparated LH Y n (LH.supp i)

def LocalHamiltonian.BoundaryBounded (LH : LocalHamiltonian H V ι) (J : ℝ) (X : Finset V) : Prop :=
  (∑ i ∈ Finset.univ.filter (fun i => ¬ Disjoint (LH.supp i) X), ‖LH.term i‖) ≤ J ∧
  ∀ j : ι, (∑ i ∈ Finset.univ.filter (fun i => ¬ Disjoint (LH.supp i) (LH.supp j)), ‖LH.term i‖) ≤ J

theorem liebRobinson_factorial_nonneg (LH : LocalHamiltonian H V ι)
    (Y : Finset V) (B : H →L[ℂ] H) (J : ℝ) (hJ : 0 ≤ J)
    (hTermB : ∀ i : ι, Disjoint (LH.supp i) Y → commOp (LH.term i) B = 0)
    (hBoundTerms : ∀ j : ι,
      (∑ i ∈ Finset.univ.filter (fun i => ¬ Disjoint (LH.supp i) (LH.supp j)), ‖LH.term i‖) ≤ J) :
    ∀ (n : ℕ) (X : Finset V) (A : H →L[ℂ] H),
      LH.IsSupportedOn A X →
      (Disjoint X Y → commOp A B = 0) →
      (∑ i ∈ Finset.univ.filter (fun i => ¬ Disjoint (LH.supp i) X), ‖LH.term i‖) ≤ J →
      HopSeparated LH Y n X →
      ∀ (t : ℝ), 0 ≤ t →
        ‖commOp (heisenbergEvo LH.totalH t A) B‖ ≤
          2 * ‖A‖ * ‖B‖ * (2 * J * t) ^ n / (n.factorial : ℝ)
  | 0, X, A, _, _, _, _, t, _ => by
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
    calc ‖commOp (heisenbergEvo LH.totalH t A) B‖
      _ ≤ 2 * ‖heisenbergEvo LH.totalH t A‖ * ‖B‖ := commOp_norm_le _ _
      _ = 2 * ‖A‖ * ‖B‖ := by rw [norm_heisenbergEvo LH.totalH_sa]
  | n + 1, X, A, hSuppA, hAB, hBoundX, hSep, t, ht => by
    classical
    rcases hSep with ⟨hDisjXY, hNext⟩
    let sOut : Finset ι := Finset.univ.filter (fun i => Disjoint (LH.supp i) X)
    let sIn : Finset ι := Finset.univ.filter (fun i => ¬ Disjoint (LH.supp i) X)
    let K₀ : H →L[ℂ] H := ∑ i ∈ sOut, LH.term i
    let Vop : H →L[ℂ] H := ∑ i ∈ sIn, LH.term i
    have hK₀_sa : IsSelfAdjoint K₀ := by
      unfold IsSelfAdjoint
      dsimp only [K₀]
      rw [star_sum]
      exact Finset.sum_congr rfl fun i _ => (LH.term_sa i).star_eq
    have hH_split : K₀ + Vop = LH.totalH := by
      dsimp only [K₀, Vop, sOut, sIn, LocalHamiltonian.totalH]
      exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => Disjoint (LH.supp i) X) LH.term
    have hCommK₀ : commOp K₀ A = 0 := by
      dsimp only [K₀]
      rw [commOp_sum_left]
      exact Finset.sum_eq_zero fun i hi => hSuppA i (Finset.mem_filter.mp hi).2
    let F : ℝ → (H →L[ℂ] H) :=
      fun s => heisenbergEvo K₀ s (commOp A (heisenbergEvo LH.totalH (-s) B))
    let F' : ℝ → (H →L[ℂ] H) :=
      fun s => (-Complex.I) • commOp A (heisenbergEvo K₀ s (commOp Vop (heisenbergEvo LH.totalH (-s) B)))
    have hDeriv : ∀ s : ℝ, HasDerivAt F (F' s) s := by
      intro s
      have hd := hasDerivAt_interactionComm K₀ Vop A B hCommK₀ s
      simpa only [F, F', hH_split] using hd
    have hContF' : Continuous F' := by
      have hExpK₀ : Continuous (fun s : ℝ => unitaryExp K₀ s) :=
        continuous_iff_continuousAt.mpr fun s => (hasDerivAt_unitaryExp K₀ s).continuousAt
      have hExpK₀Neg : Continuous (fun s : ℝ => unitaryExp K₀ (-s)) :=
        continuous_iff_continuousAt.mpr fun s => (hasDerivAt_unitaryExp_neg K₀ s).continuousAt
      have hHeisH : Continuous (fun s : ℝ => heisenbergEvo LH.totalH (-s) B) :=
        continuous_iff_continuousAt.mpr fun s => (hasDerivAt_heisenbergEvo_neg LH.totalH B s).continuousAt
      have hCommV : Continuous (fun s : ℝ => commOp Vop (heisenbergEvo LH.totalH (-s) B)) :=
        (continuous_const.mul hHeisH).sub (hHeisH.mul continuous_const)
      have hHeisK₀ : Continuous (fun s : ℝ => heisenbergEvo K₀ s (commOp Vop (heisenbergEvo LH.totalH (-s) B))) :=
        (hExpK₀.mul hCommV).mul hExpK₀Neg
      have hCommA : Continuous (fun s : ℝ => commOp A (heisenbergEvo K₀ s (commOp Vop (heisenbergEvo LH.totalH (-s) B)))) :=
        (continuous_const.mul hHeisK₀).sub (hHeisK₀.mul continuous_const)
      exact Continuous.const_smul hCommA (-Complex.I : ℂ)
    have hFTC : ∫ s in (0 : ℝ)..t, F' s = F t - F 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hDeriv s) (hContF'.intervalIntegrable 0 t)
    have hF0 : F 0 = 0 := by
      dsimp only [F]
      rw [heisenbergEvo_zero, neg_zero, heisenbergEvo_zero, hAB hDisjXY]
    have hNormFt : ‖F t‖ = ‖commOp (heisenbergEvo LH.totalH t A) B‖ := by
      dsimp only [F]
      rw [norm_heisenbergEvo hK₀_sa, norm_commOp_heisenbergEvo_eq LH.totalH_sa]
    let C : ℝ := 2 * ‖A‖ * ‖B‖ * (2 * J) ^ (n + 1) / (n.factorial : ℝ)
    have hBoundF' : ∀ s ∈ Set.Ioc (0 : ℝ) t, ‖F' s‖ ≤ C * s ^ n := by
      intro s hs
      have hs0 : 0 ≤ s := le_of_lt hs.1
      have h1 : ‖F' s‖ ≤ 2 * ‖A‖ * ‖commOp Vop (heisenbergEvo LH.totalH (-s) B)‖ := by
        dsimp only [F']
        rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
        calc ‖commOp A (heisenbergEvo K₀ s (commOp Vop (heisenbergEvo LH.totalH (-s) B)))‖
          _ ≤ 2 * ‖A‖ * ‖heisenbergEvo K₀ s (commOp Vop (heisenbergEvo LH.totalH (-s) B))‖ :=
              commOp_norm_le _ _
          _ = 2 * ‖A‖ * ‖commOp Vop (heisenbergEvo LH.totalH (-s) B)‖ := by
              rw [norm_heisenbergEvo hK₀_sa]
      have h2 : ‖commOp Vop (heisenbergEvo LH.totalH (-s) B)‖ ≤
          ∑ i ∈ sIn, ‖commOp (heisenbergEvo LH.totalH s (LH.term i)) B‖ := by
        dsimp only [Vop]
        rw [commOp_sum_left]
        calc ‖∑ i ∈ sIn, commOp (LH.term i) (heisenbergEvo LH.totalH (-s) B)‖
          _ ≤ ∑ i ∈ sIn, ‖commOp (LH.term i) (heisenbergEvo LH.totalH (-s) B)‖ := norm_sum_le _ _
          _ = ∑ i ∈ sIn, ‖commOp (heisenbergEvo LH.totalH s (LH.term i)) B‖ :=
              Finset.sum_congr rfl fun i _ =>
                (norm_commOp_heisenbergEvo_eq LH.totalH_sa s (LH.term i) B).symm
      have h3 :
          ∑ i ∈ sIn, ‖commOp (heisenbergEvo LH.totalH s (LH.term i)) B‖ ≤
            ∑ i ∈ sIn, (2 * ‖LH.term i‖ * ‖B‖ * (2 * J * s) ^ n / (n.factorial : ℝ)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hnot : ¬ Disjoint (LH.supp i) X := (Finset.mem_filter.mp hi).2
        exact liebRobinson_factorial_nonneg LH Y B J hJ hTermB hBoundTerms
          n (LH.supp i) (LH.term i) (LH.term_isSupportedOn i) (hTermB i)
          (hBoundTerms i) (hNext i hnot) s hs0
      have h4 :
          (∑ i ∈ sIn, (2 * ‖LH.term i‖ * ‖B‖ * (2 * J * s) ^ n / (n.factorial : ℝ))) =
            (∑ i ∈ sIn, ‖LH.term i‖) * (2 * ‖B‖ * (2 * J * s) ^ n / (n.factorial : ℝ)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      have h5 :
          (∑ i ∈ sIn, ‖LH.term i‖) * (2 * ‖B‖ * (2 * J * s) ^ n / (n.factorial : ℝ)) ≤
            J * (2 * ‖B‖ * (2 * J * s) ^ n / (n.factorial : ℝ)) := by
        refine mul_le_mul_of_nonneg_right hBoundX ?_
        positivity
      have h6 : 2 * ‖A‖ * (J * (2 * ‖B‖ * (2 * J * s) ^ n / (n.factorial : ℝ))) = C * s ^ n := by
        dsimp only [C]
        rw [mul_pow, pow_succ]
        ring
      have hA2 : 0 ≤ 2 * ‖A‖ := by positivity
      calc ‖F' s‖
        _ ≤ 2 * ‖A‖ * ‖commOp Vop (heisenbergEvo LH.totalH (-s) B)‖ := h1
        _ ≤ 2 * ‖A‖ * ∑ i ∈ sIn, ‖commOp (heisenbergEvo LH.totalH s (LH.term i)) B‖ :=
            mul_le_mul_of_nonneg_left h2 hA2
        _ ≤ 2 * ‖A‖ * ∑ i ∈ sIn, (2 * ‖LH.term i‖ * ‖B‖ * (2 * J * s) ^ n / (n.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left h3 hA2
        _ = 2 * ‖A‖ * ((∑ i ∈ sIn, ‖LH.term i‖) * (2 * ‖B‖ * (2 * J * s) ^ n / (n.factorial : ℝ))) := by
            rw [h4]
        _ ≤ 2 * ‖A‖ * (J * (2 * ‖B‖ * (2 * J * s) ^ n / (n.factorial : ℝ))) :=
            mul_le_mul_of_nonneg_left h5 hA2
        _ = C * s ^ n := h6
    have hIntLe : ‖∫ s in (0 : ℝ)..t, F' s‖ ≤ ∫ s in (0 : ℝ)..t, C * s ^ n :=
      intervalIntegral.norm_integral_le_of_norm_le ht
        (Filter.Eventually.of_forall hBoundF')
        ((continuous_const.mul (continuous_pow n)).intervalIntegrable 0 t)
    have hEvalInt : (∫ s in (0 : ℝ)..t, C * s ^ n) =
        2 * ‖A‖ * ‖B‖ * (2 * J * t) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
      rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]
      dsimp only [C]
      rw [Nat.factorial_succ, Nat.cast_mul, mul_pow]
      have hne1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hne2 : (n.factorial : ℝ) ≠ 0 := by positivity
      field_simp [hne1, hne2]
      push_cast
      rw [mul_pow, mul_pow]
      ring
    rw [hFTC, hF0, sub_zero, hNormFt] at hIntLe
    linarith

def LocalHamiltonian.neg (LH : LocalHamiltonian H V ι) : LocalHamiltonian H V ι where
  supp := LH.supp
  term := fun i => -LH.term i
  term_sa := fun i => (LH.term_sa i).neg
  disjoint_comm := fun i j h => by
    rw [commOp_neg_left]
    unfold commOp
    have h0 := LH.disjoint_comm i j h
    unfold commOp at h0
    simp only [mul_neg, neg_mul]
    have h1 : LH.term i * LH.term j = LH.term j * LH.term i := sub_eq_zero.mp h0
    rw [h1]
    abel

theorem liebRobinson_factorial (LH : LocalHamiltonian H V ι)
    (X Y : Finset V) (A B : H →L[ℂ] H) (J : ℝ) (hJ : 0 ≤ J)
    (hSuppA : LH.IsSupportedOn A X)
    (hAB : Disjoint X Y → commOp A B = 0)
    (hTermB : ∀ i : ι, Disjoint (LH.supp i) Y → commOp (LH.term i) B = 0)
    (hBound : LH.BoundaryBounded J X)
    {n : ℕ} (hSep : HopSeparated LH Y n X) (t : ℝ) :
    ‖commOp (heisenbergEvo LH.totalH t A) B‖ ≤
      2 * ‖A‖ * ‖B‖ * (2 * J * |t|) ^ n / (n.factorial : ℝ) := by
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht]
    exact liebRobinson_factorial_nonneg LH Y B J hJ hTermB hBound.2 n X A hSuppA hAB hBound.1 hSep t ht
  · have htn : 0 ≤ -t := by linarith
    rw [abs_of_neg (lt_of_not_ge ht)]
    have hnegH : LH.neg.totalH = -LH.totalH := by
      unfold LocalHamiltonian.totalH LocalHamiltonian.neg
      simp [Finset.sum_neg_distrib]
    have heq : heisenbergEvo LH.totalH t A = heisenbergEvo LH.neg.totalH (-t) A := by
      rw [hnegH, heisenbergEvo_neg_ham, neg_neg]
    rw [heq]
    have hSuppNeg : LH.neg.IsSupportedOn A X := fun i hi => by
      change commOp (-LH.term i) A = 0
      rw [commOp_neg_left, hSuppA i hi, neg_zero]
    have hTermBNeg : ∀ i : ι, Disjoint (LH.neg.supp i) Y → commOp (LH.neg.term i) B = 0 := fun i hi => by
      change commOp (-LH.term i) B = 0
      rw [commOp_neg_left, hTermB i hi, neg_zero]
    have hBoundXNeg :
        (∑ i ∈ Finset.univ.filter (fun i => ¬ Disjoint (LH.neg.supp i) X), ‖LH.neg.term i‖) ≤ J := by
      have hsum :
          (∑ i ∈ Finset.univ.filter (fun i => ¬ Disjoint (LH.neg.supp i) X), ‖LH.neg.term i‖) =
          (∑ i ∈ Finset.univ.filter (fun i => ¬ Disjoint (LH.supp i) X), ‖LH.term i‖) := by
        refine Finset.sum_congr ?_ fun i _ => norm_neg _
        ext i
        exact ⟨fun hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩,
          fun hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩⟩
      rw [hsum]
      exact hBound.1
    have hBoundTermsNeg : ∀ j : ι,
        (∑ i ∈ Finset.univ.filter (fun i => ¬ Disjoint (LH.neg.supp i) (LH.neg.supp j)),
          ‖LH.neg.term i‖) ≤ J := fun j => by
      have hsum :
          (∑ i ∈ Finset.univ.filter (fun i => ¬ Disjoint (LH.neg.supp i) (LH.neg.supp j)),
            ‖LH.neg.term i‖) =
          (∑ i ∈ Finset.univ.filter (fun i => ¬ Disjoint (LH.supp i) (LH.supp j)),
            ‖LH.term i‖) := by
        refine Finset.sum_congr ?_ fun i _ => norm_neg _
        ext i
        exact ⟨fun hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩,
          fun hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩⟩
      rw [hsum]
      exact hBound.2 j
    have hSepNeg : HopSeparated LH.neg Y n X := by
      clear hSuppA hAB hTermB hBound hSuppNeg hTermBNeg hBoundXNeg hBoundTermsNeg heq hnegH
      induction n generalizing X with
      | zero => trivial
      | succ k ih =>
        exact ⟨hSep.1, fun i hi => ih (LH.supp i) (hSep.2 i hi)⟩
    exact liebRobinson_factorial_nonneg LH.neg Y B J hJ hTermBNeg hBoundTermsNeg
      n X A hSuppNeg hAB hBoundXNeg hSepNeg (-t) htn

theorem liebRobinson_exp_lightcone (LH : LocalHamiltonian H V ι)
    (X Y : Finset V) (A B : H →L[ℂ] H) (J μ : ℝ) (hJ : 0 ≤ J) (hμ : 0 < μ)
    (hSuppA : LH.IsSupportedOn A X)
    (hAB : Disjoint X Y → commOp A B = 0)
    (hTermB : ∀ i : ι, Disjoint (LH.supp i) Y → commOp (LH.term i) B = 0)
    (hBound : LH.BoundaryBounded J X)
    {n : ℕ} (hSep : HopSeparated LH Y n X) (t : ℝ) :
    ‖commOp (heisenbergEvo LH.totalH t A) B‖ ≤
      2 * ‖A‖ * ‖B‖ * Real.exp (μ * ((2 * J * Real.exp μ / μ) * |t| - (n : ℝ))) := by
  have hfac := liebRobinson_factorial LH X Y A B J hJ hSuppA hAB hTermB hBound hSep t
  let x : ℝ := Real.exp μ * (2 * J * |t|)
  have hx0 : 0 ≤ x := by positivity
  have hpow_le : x ^ n / (n.factorial : ℝ) ≤ Real.exp x :=
    Real.pow_div_factorial_le_exp x hx0 n
  have hscale :
      (2 * J * |t|) ^ n / (n.factorial : ℝ) ≤
        Real.exp (μ * ((2 * J * Real.exp μ / μ) * |t| - (n : ℝ))) := by
    have hmul := mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos (-(μ * (n : ℝ)))).le
    have hlhs : Real.exp (-(μ * (n : ℝ))) * (x ^ n / (n.factorial : ℝ)) =
        (2 * J * |t|) ^ n / (n.factorial : ℝ) := by
      dsimp only [x]
      rw [mul_pow, ← Real.exp_nat_mul]
      have hcan : Real.exp (-(μ * (n : ℝ))) * Real.exp ((n : ℝ) * μ) = 1 := by
        rw [← Real.exp_add]
        have h0 : -(μ * (n : ℝ)) + (n : ℝ) * μ = 0 := by ring
        rw [h0, Real.exp_zero]
      calc Real.exp (-(μ * (n : ℝ))) * (Real.exp ((n : ℝ) * μ) * (2 * J * |t|) ^ n / (n.factorial : ℝ))
        _ = (Real.exp (-(μ * (n : ℝ))) * Real.exp ((n : ℝ) * μ)) *
              ((2 * J * |t|) ^ n / (n.factorial : ℝ)) := by ring
        _ = (2 * J * |t|) ^ n / (n.factorial : ℝ) := by rw [hcan, one_mul]
    have hrhs : Real.exp (-(μ * (n : ℝ))) * Real.exp x =
        Real.exp (μ * ((2 * J * Real.exp μ / μ) * |t| - (n : ℝ))) := by
      rw [← Real.exp_add]
      congr 1
      dsimp only [x]
      have hμne : μ ≠ 0 := hμ.ne'
      field_simp [hμne]
      ring
    rw [hlhs, hrhs] at hmul
    exact hmul
  have hAB0 : 0 ≤ 2 * ‖A‖ * ‖B‖ := by positivity
  calc ‖commOp (heisenbergEvo LH.totalH t A) B‖
    _ ≤ 2 * ‖A‖ * ‖B‖ * (2 * J * |t|) ^ n / (n.factorial : ℝ) := hfac
    _ = (2 * ‖A‖ * ‖B‖) * ((2 * J * |t|) ^ n / (n.factorial : ℝ)) := by ring
    _ ≤ (2 * ‖A‖ * ‖B‖) * Real.exp (μ * ((2 * J * Real.exp μ / μ) * |t| - (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hscale hAB0

private theorem chain1D_bond_hopSeparated {L : ℕ} (LH : LocalHamiltonian H ℕ (Fin L))
    (hChain : ∀ i : Fin L, LH.supp i = {i.val, i.val + 1}) :
    ∀ (k a y : ℕ), a + 1 + k ≤ y → HopSeparated LH {y} k {a, a + 1}
  | 0, _, _, _ => trivial
  | k + 1, a, y, hay => by
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_singleton_right]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      omega
    · intro r hr
      rw [hChain r] at hr ⊢
      rw [Finset.not_disjoint_iff] at hr
      rcases hr with ⟨v, hv1, hv2⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
      exact chain1D_bond_hopSeparated LH hChain k r.val y (by omega)

theorem chain1D_hopSeparated {L : ℕ} (LH : LocalHamiltonian H ℕ (Fin L))
    (hChain : ∀ i : Fin L, LH.supp i = {i.val, i.val + 1}) :
    ∀ (n x y : ℕ), x + n ≤ y → HopSeparated LH {y} n {x}
  | 0, _, _, _ => trivial
  | n + 1, x, y, hxy => by
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_singleton]
      omega
    · intro i hi
      rw [hChain i] at hi ⊢
      have hxmem : x = i.val ∨ x = i.val + 1 := by
        rw [Finset.disjoint_singleton_right] at hi
        push Not at hi
        simpa [Finset.mem_insert, Finset.mem_singleton] using hi
      exact chain1D_bond_hopSeparated LH hChain n i.val y (by omega)

theorem ratLiebRobinsonEnvelope_sound (LH : LocalHamiltonian H V ι)
    (X Y : Finset V) (A B : H →L[ℂ] H)
    (aMax bMax Jq tq boundQ : ℚ) (n : ℕ)
    (hJ : 0 ≤ Jq) (hA : ‖A‖ ≤ (aMax : ℝ)) (hB : ‖B‖ ≤ (bMax : ℝ))
    (hSuppA : LH.IsSupportedOn A X)
    (hAB : Disjoint X Y → commOp A B = 0)
    (hTermB : ∀ i : ι, Disjoint (LH.supp i) Y → commOp (LH.term i) B = 0)
    (hBound : LH.BoundaryBounded (Jq : ℝ) X)
    (hSep : HopSeparated LH Y n X)
    (hCert : (2 * aMax * bMax) * (2 * Jq * |tq|) ^ n ≤ boundQ * (n.factorial : ℚ)) :
    ‖commOp (heisenbergEvo LH.totalH (tq : ℝ) A) B‖ ≤ (boundQ : ℝ) := by
  have hfac := liebRobinson_factorial LH X Y A B (Jq : ℝ) (Rat.cast_nonneg.mpr hJ)
    hSuppA hAB hTermB hBound hSep (tq : ℝ)
  have ha0 : 0 ≤ (aMax : ℝ) := (norm_nonneg A).trans hA
  have hb0 : 0 ≤ (bMax : ℝ) := (norm_nonneg B).trans hB
  have hpow0 : 0 ≤ (2 * (Jq : ℝ) * |(tq : ℝ)|) ^ n := by
    have hJqR : 0 ≤ (Jq : ℝ) := Rat.cast_nonneg.mpr hJ
    positivity
  have hfacPos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have hcertR :
      (2 * (aMax : ℝ) * (bMax : ℝ)) * (2 * (Jq : ℝ) * |(tq : ℝ)|) ^ n ≤
        (boundQ : ℝ) * (n.factorial : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hCert
    simpa [Rat.cast_abs] using h
  have hdiv :
      (2 * (aMax : ℝ) * (bMax : ℝ)) * (2 * (Jq : ℝ) * |(tq : ℝ)|) ^ n / (n.factorial : ℝ) ≤
        (boundQ : ℝ) := (div_le_iff₀ hfacPos).mpr hcertR
  have hmono :
      2 * ‖A‖ * ‖B‖ * (2 * (Jq : ℝ) * |(tq : ℝ)|) ^ n / (n.factorial : ℝ) ≤
      (2 * (aMax : ℝ) * (bMax : ℝ)) * (2 * (Jq : ℝ) * |(tq : ℝ)|) ^ n / (n.factorial : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ hfacPos.le
    refine mul_le_mul_of_nonneg_right ?_ hpow0
    have h2A : 2 * ‖A‖ ≤ 2 * (aMax : ℝ) := by linarith
    exact mul_le_mul h2A hB (norm_nonneg B) (by positivity)
  exact hfac.trans (hmono.trans hdiv)

end LocalInteractions

section NegativeControl

def qubitXOp : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 ![v.ofLp 1, v.ofLp 0]
      map_add' := fun u v => by ext i; fin_cases i <;> simp
      map_smul' := fun c v => by ext i; fin_cases i <;> simp }

def qubitZOp : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 ![v.ofLp 0, -v.ofLp 1]
      map_add' := fun u v => by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c v => by ext i; fin_cases i <;> simp }

theorem negControl_overlapping_support_commutator_ge_two :
    2 ≤ ‖commOp qubitXOp qubitZOp‖ := by
  let e0 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he0_norm : ‖e0‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e0, Fin.sum_univ_two]
  have hval : commOp qubitXOp qubitZOp e0 = WithLp.toLp 2 ![0, 2] := by
    ext i
    fin_cases i
    · simp [commOp, qubitXOp, qubitZOp, e0]
    · simp [commOp, qubitXOp, qubitZOp, e0]; ring
  have hval_norm : ‖commOp qubitXOp qubitZOp e0‖ = 2 := by
    rw [hval, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add, Complex.norm_ofNat]
    norm_num
  have hle := ContinuousLinearMap.le_opNorm (commOp qubitXOp qubitZOp) e0
  rw [hval_norm, he0_norm, mul_one] at hle
  exact hle

theorem negControl_overlapping_support_refutes_zero_time_lightcone
    (LH : LocalHamiltonian (EuclideanSpace ℂ (Fin 2)) (Fin 1) (Fin 1))
    {n : ℕ} (hn : 1 ≤ n) :
    ¬ (‖commOp (heisenbergEvo LH.totalH 0 qubitXOp) qubitZOp‖ ≤
      2 * ‖qubitXOp‖ * ‖qubitZOp‖ * (2 * (0 : ℝ) * |0|) ^ n / (n.factorial : ℝ)) := by
  rw [heisenbergEvo_zero]
  have hzero : (2 * (0 : ℝ) * |0|) ^ n = 0 := by
    rw [mul_zero, zero_mul, zero_pow (by omega)]
  rw [hzero, mul_zero, zero_div]
  have hge := negControl_overlapping_support_commutator_ge_two
  linarith

end NegativeControl

end PhysProof.QuantumInfo.LiebRobinson
