import PhysProof.Foundations.ItFromBit.GleasonTheorem
import PhysProof.Foundations.ItFromBit.InfiniteBuschTheorem
import PhysProof.Mathlib.LpSeparable

/-! Infinite-Dimensional Gleason Theorem — Assumed: separable infinite-dim complex H, chance set by the projection alone, countable additivity on orthogonal projections. -/

noncomputable section

open Filter Topology TopologicalSpace
open scoped InnerProductSpace ENNReal

namespace PhysProof.ItFromBit

universe u

section OrthogonalProjections

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure OpProjector (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  val : H →L[ℂ] H
  selfAdjoint : IsSelfAdjoint val
  idemp : val * val = val

namespace OpProjector

theorem ext {P₁ P₂ : OpProjector H} (h : P₁.val = P₂.val) : P₁ = P₂ := by
  cases P₁
  cases P₂
  congr

def zero : OpProjector H where
  val := 0
  selfAdjoint := by simp [IsSelfAdjoint]
  idemp := zero_mul 0

def one : OpProjector H where
  val := 1
  selfAdjoint := by simp [IsSelfAdjoint]
  idemp := one_mul 1

theorem adjoint_eq (P : OpProjector H) : P.val.adjoint = P.val := by
  rw [← ContinuousLinearMap.star_eq_adjoint]
  exact P.selfAdjoint.star_eq

theorem mul_comm_zero {P₁ P₂ : OpProjector H} (h : P₁.val * P₂.val = 0) :
    P₂.val * P₁.val = 0 := by
  have hadj := congrArg ContinuousLinearMap.adjoint h
  change (P₁.val ∘L P₂.val).adjoint = (0 : H →L[ℂ] H).adjoint at hadj
  rw [ContinuousLinearMap.adjoint_comp, map_zero, P₁.adjoint_eq, P₂.adjoint_eq] at hadj
  exact hadj

def add (P₁ P₂ : OpProjector H) (h : P₁.val * P₂.val = 0) : OpProjector H where
  val := P₁.val + P₂.val
  selfAdjoint := P₁.selfAdjoint.add P₂.selfAdjoint
  idemp := by
    have h21 : P₂.val * P₁.val = 0 := mul_comm_zero h
    rw [add_mul, mul_add, mul_add, P₁.idemp, P₂.idemp, h, h21, add_zero, zero_add]

def compl (P : OpProjector H) : OpProjector H where
  val := 1 - P.val
  selfAdjoint := (op_isSelfAdjoint_of_nonneg zero_le_one).sub P.selfAdjoint
  idemp := by
    rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, P.idemp]
    abel

theorem mul_compl (P : OpProjector H) : P.val * P.compl.val = 0 := by
  change P.val * (1 - P.val) = 0
  rw [mul_sub, mul_one, P.idemp, sub_self]

theorem add_compl (P : OpProjector H) :
    add P P.compl (mul_compl P) = one := by
  apply ext
  change P.val + (1 - P.val) = 1
  abel

theorem nonneg (P : OpProjector H) : 0 ≤ P.val := by
  have hsq : P.val.adjoint * P.val = P.val := by
    rw [P.adjoint_eq, P.idemp]
  rw [← hsq]
  exact op_adjoint_mul_self_nonneg P.val

theorem le_one (P : OpProjector H) : P.val ≤ 1 :=
  sub_nonneg.mp P.compl.nonneg

def toOpEffect (P : OpProjector H) : OpEffect H :=
  ⟨P.val, P.nonneg, P.le_one⟩

def rankOne {u : H} (hu : ‖u‖ = 1) : OpProjector H where
  val := rankOneOp u u
  selfAdjoint := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
    exact rankOneOp_adjoint u u
  idemp := by
    ext x
    change rankOneOp u u (rankOneOp u u x) = rankOneOp u u x
    rw [rankOneOp_apply, rankOneOp_apply, inner_smul_right, inner_self_eq_norm_sq_to_K, hu]
    simp

theorem rankOne_toOpEffect {u : H} (hu : ‖u‖ = 1) :
    (rankOne hu).toOpEffect = rankOneProj hu :=
  Subtype.ext rfl

theorem rankOne_mul_eq_zero {u v : H} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫_ℂ = 0) :
    (rankOne hu).val * (rankOne hv).val = 0 := by
  ext x
  change rankOneOp u u (rankOneOp v v x) = 0
  rw [rankOneOp_apply, rankOneOp_apply, inner_smul_right, huv, mul_zero, zero_smul]

end OpProjector

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure OpProjectionMeasure (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  toFun : OpProjector H → ℝ
  nonneg : ∀ P : OpProjector H, 0 ≤ toFun P
  map_one : toFun OpProjector.one = 1
  map_add : ∀ (P₁ P₂ : OpProjector H) (h : P₁.val * P₂.val = 0),
    toFun (OpProjector.add P₁ P₂ h) = toFun P₁ + toFun P₂

namespace OpProjectionMeasure

theorem ext {μ₁ μ₂ : OpProjectionMeasure H}
    (h : ∀ P : OpProjector H, μ₁.toFun P = μ₂.toFun P) :
    μ₁ = μ₂ := by
  cases μ₁
  cases μ₂
  congr
  funext P
  exact h P

end OpProjectionMeasure

theorem opProjectionMeasure_map_zero (μ : OpProjectionMeasure H) :
    μ.toFun OpProjector.zero = 0 := by
  have hmul : (OpProjector.zero (H := H)).val * (OpProjector.zero (H := H)).val = 0 :=
    zero_mul 0
  have hadd := μ.map_add OpProjector.zero OpProjector.zero hmul
  have heq : OpProjector.add (OpProjector.zero (H := H)) OpProjector.zero hmul =
      OpProjector.zero := OpProjector.ext (zero_add (0 : H →L[ℂ] H))
  rw [heq] at hadd
  linarith

theorem opProjectionMeasure_le_one (μ : OpProjectionMeasure H) (P : OpProjector H) :
    μ.toFun P ≤ 1 := by
  have hadd := μ.map_add P P.compl (OpProjector.mul_compl P)
  rw [OpProjector.add_compl, μ.map_one] at hadd
  linarith [μ.nonneg P.compl]

def IsCountablyAdditiveProj (μ : OpProjectionMeasure H) : Prop :=
  ∀ (P : ℕ → OpProjector H) (S : OpProjector H),
    (∀ m n : ℕ, m ≠ n → (P m).val * (P n).val = 0) →
    (∀ x : H, HasSum (fun n => (P n).val x) (S.val x)) →
    HasSum (fun n => μ.toFun (P n)) (μ.toFun S)

def OpEffectMeasure.toOpProjectionMeasure (ν : OpEffectMeasure H) : OpProjectionMeasure H where
  toFun P := ν.toFun P.toOpEffect
  nonneg P := ν.nonneg P.toOpEffect
  map_one := ν.map_one
  map_add P₁ P₂ h := by
    have hle : P₁.toOpEffect.val + P₂.toOpEffect.val ≤ 1 := (OpProjector.add P₁ P₂ h).le_one
    have hadd := ν.map_add P₁.toOpEffect P₂.toOpEffect hle
    have heq : OpEffect.add P₁.toOpEffect P₂.toOpEffect hle =
        (OpProjector.add P₁ P₂ h).toOpEffect := Subtype.ext rfl
    rw [← heq]
    exact hadd

theorem isCountablyAdditiveProj_of_effect (ν : OpEffectMeasure H)
    (hν : IsCountablyAdditive ν) :
    IsCountablyAdditiveProj ν.toOpProjectionMeasure := by
  intro P S _ hsum
  exact hν (fun n => (P n).toOpEffect) S.toOpEffect hsum

end OrthogonalProjections

section MainTheorems

theorem gleason_finite_rank_operator {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (v : Fin 3 → H) (hv : Orthonormal ℂ v)
    (μ : OpProjectionMeasure H) :
    ∃! ρ : H →L[ℂ] H,
      0 ≤ ρ ∧ ρ ≤ 1 ∧
      ∀ (u : H) (hu : ‖u‖ = 1),
        μ.toFun (OpProjector.rankOne hu) = (⟪u, ρ u⟫_ℂ).re := by
  sorry

theorem gleason_density_unique {H0 : Type}
    [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0]
    (μ : OpProjectionMeasure H0) (e : HilbertBasis ℕ ℂ H0)
    {ρ₁ ρ₂ : H0 →L[ℂ] H0} (h₁ : IsSelfAdjoint ρ₁) (h₂ : IsSelfAdjoint ρ₂)
    (hrep₁ : ∀ P : OpProjector H0,
      HasSum (fun n => (⟪e n, (ρ₁ ∘L P.val) (e n)⟫_ℂ).re) (μ.toFun P))
    (hrep₂ : ∀ P : OpProjector H0,
      HasSum (fun n => (⟪e n, (ρ₂ ∘L P.val) (e n)⟫_ℂ).re) (μ.toFun P)) :
    ρ₁ = ρ₂ := by
  sorry

theorem infinite_gleason_born_rule {H0 : Type}
    [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0]
    (μ : OpProjectionMeasure H0) (e : HilbertBasis ℕ ℂ H0)
    (hσ : IsCountablyAdditiveProj μ) :
    ∃! ρ : H0 →L[ℂ] H0,
      0 ≤ ρ ∧ PhysProof.Analysis.IsTraceClass ρ ∧
      HasSum (fun n => (⟪e n, ρ (e n)⟫_ℂ).re) 1 ∧
      ∀ P : OpProjector H0,
        HasSum (fun n => (⟪e n, (ρ ∘L P.val) (e n)⟫_ℂ).re) (μ.toFun P) := by
  sorry

theorem infinite_gleason_spectral_and_any_basis {H0 : Type}
    [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0]
    (μ : OpProjectionMeasure H0) (e : HilbertBasis ℕ ℂ H0)
    (hσ : IsCountablyAdditiveProj μ) :
    ∃ (ρ : H0 →L[ℂ] H0) (κ : Type) (u : HilbertBasis κ ℂ H0) (lam : κ → ℝ),
      0 ≤ ρ ∧ PhysProof.Analysis.IsTraceClass ρ ∧
      (∀ (κ' : Type) (b : HilbertBasis κ' ℂ H0),
        HasSum (fun k => ⟪b k, ρ (b k)⟫_ℂ) (1 : ℂ) ∧
        ∀ P : OpProjector H0,
          HasSum (fun k => ⟪b k, (ρ ∘L P.val) (b k)⟫_ℂ) (μ.toFun P : ℂ)) ∧
      (∀ k, 0 ≤ lam k) ∧ HasSum lam 1 ∧
      (∀ k, ρ (u k) = (lam k : ℂ) • u k) ∧
      (∀ P : OpProjector H0,
        HasSum (fun k => lam k * (⟪u k, P.val (u k)⟫_ℂ).re) (μ.toFun P)) := by
  sorry

theorem gleason_sigma_additive_iff_traceClass_density {H0 : Type}
    [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0]
    (μ : OpProjectionMeasure H0) (e : HilbertBasis ℕ ℂ H0) :
    IsCountablyAdditiveProj μ ↔
      ∃ ρ : H0 →L[ℂ] H0,
        0 ≤ ρ ∧ PhysProof.Analysis.IsTraceClass ρ ∧
        HasSum (fun n => (⟪e n, ρ (e n)⟫_ℂ).re) 1 ∧
        ∀ P : OpProjector H0,
          HasSum (fun n => (⟪e n, (ρ ∘L P.val) (e n)⟫_ℂ).re) (μ.toFun P) := by
  sorry

theorem separable_infinite_gleason_born_rule {H0 : Type}
    [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0]
    [SeparableSpace H0] (hinf : ¬ Module.Finite ℂ H0)
    (μ : OpProjectionMeasure H0) (hσ : IsCountablyAdditiveProj μ) :
    ∃! ρ : H0 →L[ℂ] H0,
      0 ≤ ρ ∧ PhysProof.Analysis.IsTraceClass ρ ∧
      (∀ (κ : Type) (b : HilbertBasis κ ℂ H0),
        HasSum (fun k => ⟪b k, ρ (b k)⟫_ℂ) (1 : ℂ) ∧
        ∀ P : OpProjector H0,
          HasSum (fun k => ⟪b k, (ρ ∘L P.val) (b k)⟫_ℂ) (μ.toFun P : ℂ)) := by
  sorry

theorem gleason_extends_to_unique_busch_measure {H0 : Type}
    [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0]
    (μ : OpProjectionMeasure H0) (e : HilbertBasis ℕ ℂ H0)
    (hσ : IsCountablyAdditiveProj μ) :
    ∃! ν : OpEffectMeasure H0,
      IsCountablyAdditive ν ∧
      ∀ P : OpProjector H0, ν.toFun P.toOpEffect = μ.toFun P := by
  sorry

end MainTheorems

section WitnessAndContrasts

def geometricProjMeasure : OpProjectionMeasure Ell2C :=
  geometricEffectMeasure.toOpProjectionMeasure

private theorem ell2Even_memLp (x : Ell2C) :
    Memℓp (fun n : ℕ => if n % 2 = 0 then x n else 0) 2 := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff h2]
  have hx := (memℓp_gen_iff h2).mp (lp.memℓp x)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hx ⊢
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) hx
  split_ifs
  · exact le_rfl
  · simp

private def ell2EvenOp : Ell2C →L[ℂ] Ell2C :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun n => if n % 2 = 0 then x n else 0, ell2Even_memLp x⟩
      map_add' := fun x y => by
        apply lp.ext
        funext n
        change (if n % 2 = 0 then x n + y n else 0) =
          (if n % 2 = 0 then x n else 0) + (if n % 2 = 0 then y n else 0)
        split_ifs <;> simp
      map_smul' := fun c x => by
        apply lp.ext
        funext n
        change (if n % 2 = 0 then c * x n else 0) = c * (if n % 2 = 0 then x n else 0)
        split_ifs <;> simp }
    1 (fun x => by
      rw [one_mul]
      have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      let y : Ell2C := ⟨fun n => if n % 2 = 0 then x n else 0, ell2Even_memLp x⟩
      change ‖y‖ ≤ ‖x‖
      have hy_sq : ‖y‖ ^ 2 = ∑' n : ℕ, ‖y n‖ ^ 2 := by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using lp.norm_rpow_eq_tsum h2 y
      have hx_sq : ‖x‖ ^ 2 = ∑' n : ℕ, ‖x n‖ ^ 2 := by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using lp.norm_rpow_eq_tsum h2 x
      have hy_sum : Summable (fun n : ℕ => ‖y n‖ ^ 2) := by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
          (memℓp_gen_iff h2).mp (lp.memℓp y)
      have hx_sum : Summable (fun n : ℕ => ‖x n‖ ^ 2) := by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
          (memℓp_gen_iff h2).mp (lp.memℓp x)
      have hle_sq : ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [hy_sq, hx_sq]
        refine hy_sum.tsum_le_tsum (fun n => ?_) hx_sum
        change ‖(if n % 2 = 0 then x n else 0)‖ ^ 2 ≤ ‖x n‖ ^ 2
        split_ifs
        · exact le_rfl
        · simp
      nlinarith [norm_nonneg y, norm_nonneg x])

def ell2EvenProj : OpProjector Ell2C where
  val := ell2EvenOp
  selfAdjoint := by
    rw [op_selfAdjoint_iff_isSymmetric]
    intro x y
    have h1 := ell2Basis.hasSum_inner_mul_inner (ell2EvenOp x) y
    have h2 := ell2Basis.hasSum_inner_mul_inner x (ell2EvenOp y)
    have heq : (fun n => ⟪ell2EvenOp x, ell2Basis n⟫_ℂ * ⟪ell2Basis n, y⟫_ℂ) =
        (fun n => ⟪x, ell2Basis n⟫_ℂ * ⟪ell2Basis n, ell2EvenOp y⟫_ℂ) := by
      funext n
      rw [← inner_conj_symm (ell2EvenOp x) (ell2Basis n),
        ← inner_conj_symm x (ell2Basis n),
        ell2Basis_repr_apply, ell2Basis_repr_apply, ell2Basis_repr_apply,
        ell2Basis_repr_apply]
      change starRingEnd ℂ (if n % 2 = 0 then x n else 0) * y n =
        starRingEnd ℂ (x n) * (if n % 2 = 0 then y n else 0)
      split_ifs <;> simp
    rw [heq] at h1
    exact h1.unique h2
  idemp := by
    ext x n
    change (if n % 2 = 0 then (if n % 2 = 0 then x n else 0) else 0) =
      (if n % 2 = 0 then x n else 0)
    split_ifs <;> rfl

def ell2Plus01 : Ell2C :=
  ((Real.sqrt 2)⁻¹ : ℂ) • (ell2Basis 0 + ell2Basis 1)

theorem norm_ell2Plus01 : ‖ell2Plus01‖ = 1 := by
  have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsum_sq : ‖ell2Basis 0 + ell2Basis 1‖ ^ 2 = 2 := by
    have h1 : ⟪ell2Basis 0 + ell2Basis 1, ell2Basis 0 + ell2Basis 1⟫_ℂ = 2 := by
      rw [inner_add_left, inner_add_right, inner_add_right,
        ell2Basis.orthonormal.2 (by decide : (0 : ℕ) ≠ 1),
        ell2Basis.orthonormal.2 (by decide : (1 : ℕ) ≠ 0)]
      have h00 : ⟪ell2Basis 0, ell2Basis 0⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, ell2Basis.orthonormal.1 0]; norm_num
      have h11 : ⟪ell2Basis 1, ell2Basis 1⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, ell2Basis.orthonormal.1 1]; norm_num
      rw [h00, h11]
      norm_num
    have hre := congrArg Complex.re h1
    rw [inner_self_eq_norm_sq_to_K] at hre
    simpa [sq] using hre
  have hsum_norm : ‖ell2Basis 0 + ell2Basis 1‖ = Real.sqrt 2 := by
    have hsq : ‖ell2Basis 0 + ell2Basis 1‖ ^ 2 = (Real.sqrt 2) ^ 2 := by
      rw [hsum_sq, Real.sq_sqrt (by norm_num)]
    nlinarith [norm_nonneg (ell2Basis 0 + ell2Basis 1), h2]
  dsimp [ell2Plus01]
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg h2.le, hsum_norm,
    inv_mul_cancel₀ h2.ne']

theorem ell2C_separable_and_infinite :
    SeparableSpace Ell2C ∧ ¬ Module.Finite ℂ Ell2C := by
  refine ⟨PhysProof.lp.separableSpace_of_countable (E := fun _ : ℕ => ℂ) (p := 2) (by norm_num), ?_⟩
  intro hfin
  have hcard : Cardinal.mk ℕ ≤ Module.rank ℂ Ell2C :=
    LinearIndependent.cardinal_le_rank ell2Basis.orthonormal.linearIndependent
  rw [Cardinal.mk_nat] at hcard
  exact not_lt_of_ge hcard (Module.rank_lt_aleph0 ℂ Ell2C)

theorem infinite_gleason_normal_witness :
    SeparableSpace Ell2C ∧
    ¬ Module.Finite ℂ Ell2C ∧
    Orthonormal ℂ (fun i : Fin 3 => ell2Basis i.val) ∧
    IsCountablyAdditiveProj geometricProjMeasure ∧
    0 ≤ geometricDensityOp ∧
    PhysProof.Analysis.IsTraceClass geometricDensityOp ∧
    HasSum (fun n => (⟪ell2Basis n, geometricDensityOp (ell2Basis n)⟫_ℂ).re) 1 ∧
    (∀ P : OpProjector Ell2C,
      HasSum (fun n => (⟪ell2Basis n, (geometricDensityOp ∘L P.val) (ell2Basis n)⟫_ℂ).re)
        (geometricProjMeasure.toFun P)) ∧
    (∀ n : ℕ, geometricProjMeasure.toFun (OpProjector.rankOne (ell2Basis.orthonormal.1 n)) =
      (2 : ℝ)⁻¹ ^ (n + 1)) ∧
    geometricProjMeasure.toFun (OpProjector.rankOne norm_ell2Plus01) = 3 / 8 ∧
    geometricProjMeasure.toFun ell2EvenProj = 2 / 3 := by
  obtain ⟨hsep, hinf⟩ := ell2C_separable_and_infinite
  obtain ⟨hσeff, heq, htc, hval, -⟩ := infinite_busch_normal_witness
  have horth3 : Orthonormal ℂ (fun i : Fin 3 => ell2Basis i.val) :=
    ell2Basis.orthonormal.comp Fin.val Fin.val_injective
  have hσ : IsCountablyAdditiveProj geometricProjMeasure :=
    isCountablyAdditiveProj_of_effect geometricEffectMeasure hσeff
  have hnorm :
      HasSum (fun n => geometricEffectMeasure.toFun (rankOneProj (ell2Basis.orthonormal.1 n))) 1 :=
    basis_rankOneProj_hasSum_one_of_countablyAdditive geometricEffectMeasure ell2Basis hσeff
  have hrep : ∀ P : OpProjector Ell2C,
      HasSum (fun n => (⟪ell2Basis n, (geometricDensityOp ∘L P.val) (ell2Basis n)⟫_ℂ).re)
        (geometricProjMeasure.toFun P) := by
    intro P
    rw [← heq]
    exact buschDensityOp_effect_trace_any_basis geometricEffectMeasure ell2Basis ell2Basis hnorm
      P.toOpEffect
  have htr1 : HasSum (fun n => (⟪ell2Basis n, geometricDensityOp (ell2Basis n)⟫_ℂ).re) 1 := by
    have h1 := hrep OpProjector.one
    rwa [geometricProjMeasure.map_one] at h1
  have hplus : geometricProjMeasure.toFun (OpProjector.rankOne norm_ell2Plus01) = 3 / 8 := by
    have hterm : ∀ n : ℕ,
        geomWeight n *
          (⟪ell2Basis n, (OpProjector.rankOne norm_ell2Plus01).val (ell2Basis n)⟫_ℂ).re =
          if n = 0 then (1 / 4 : ℝ) else if n = 1 then (1 / 8 : ℝ) else 0 := by
      intro n
      have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have h2sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hinner : ⟪ell2Plus01, ell2Basis n⟫_ℂ =
          ((Real.sqrt 2)⁻¹ : ℂ) * (if n = 0 then 1 else if n = 1 then 1 else 0) := by
        dsimp [ell2Plus01]
        rw [inner_smul_left, inner_add_left, Complex.conj_inv, Complex.conj_ofReal]
        by_cases h0 : n = 0
        · subst h0
          have h00 : ⟪ell2Basis 0, ell2Basis 0⟫_ℂ = 1 := by
            rw [inner_self_eq_norm_sq_to_K, ell2Basis.orthonormal.1 0]; norm_num
          rw [h00, ell2Basis.orthonormal.2 (by decide : (1 : ℕ) ≠ 0), add_zero]
          simp
        · by_cases h1 : n = 1
          · subst h1
            have h11 : ⟪ell2Basis 1, ell2Basis 1⟫_ℂ = 1 := by
              rw [inner_self_eq_norm_sq_to_K, ell2Basis.orthonormal.1 1]; norm_num
            rw [ell2Basis.orthonormal.2 (by decide : (0 : ℕ) ≠ 1), h11, zero_add]
            simp
          · rw [ell2Basis.orthonormal.2 (Ne.symm h0), ell2Basis.orthonormal.2 (Ne.symm h1),
              add_zero]
            simp [h0, h1]
      change geomWeight n * (⟪ell2Basis n, rankOneOp ell2Plus01 ell2Plus01 (ell2Basis n)⟫_ℂ).re = _
      rw [rankOneOp_apply, inner_smul_right, ← inner_conj_symm ell2Plus01 (ell2Basis n),
        Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, norm_inner_symm, hinner,
        norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg h2.le]
      by_cases h0 : n = 0
      · subst h0
        simp only [↓reduceIte, norm_one, mul_one, inv_pow, h2sq, geomWeight]
        norm_num
      · by_cases h1 : n = 1
        · subst h1
          simp only [h0, ↓reduceIte, norm_one, mul_one, inv_pow, h2sq, geomWeight]
          norm_num
        · simp [h0, h1]
    change ∑' n : ℕ, geomWeight n *
      (⟪ell2Basis n, (OpProjector.rankOne norm_ell2Plus01).val (ell2Basis n)⟫_ℂ).re = 3 / 8
    rw [tsum_congr hterm]
    rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
    · norm_num
    · intro b hb
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
      simp [hb.1, hb.2]
  have heven : geometricProjMeasure.toFun ell2EvenProj = 2 / 3 := by
    have hterm : ∀ n : ℕ,
        geomWeight n * (⟪ell2Basis n, ell2EvenProj.val (ell2Basis n)⟫_ℂ).re =
          if n % 2 = 0 then geomWeight n else 0 := by
      intro n
      have hcoord : ell2EvenOp (ell2Basis n) = if n % 2 = 0 then ell2Basis n else 0 := by
        apply lp.ext
        funext k
        change (if k % 2 = 0 then (ell2Basis n) k else 0) =
          (if n % 2 = 0 then ell2Basis n else 0) k
        have hkn_eq : (ell2Basis n) k = ⟪ell2Basis k, ell2Basis n⟫_ℂ :=
          (ell2Basis_repr_apply (ell2Basis n) k).symm
        by_cases hkn : k = n
        · subst hkn
          split_ifs <;> rfl
        · rw [hkn_eq, ell2Basis.orthonormal.2 hkn]
          split_ifs
          · rw [hkn_eq, ell2Basis.orthonormal.2 hkn]
          · rfl
          · rw [hkn_eq, ell2Basis.orthonormal.2 hkn]
          · rfl
      change geomWeight n * (⟪ell2Basis n, ell2EvenOp (ell2Basis n)⟫_ℂ).re = _
      rw [hcoord]
      split_ifs
      · have hnn : ⟪ell2Basis n, ell2Basis n⟫_ℂ = 1 := by
          rw [inner_self_eq_norm_sq_to_K, ell2Basis.orthonormal.1 n]; norm_num
        rw [hnn, Complex.one_re, mul_one]
      · simp
    change ∑' n : ℕ, geomWeight n * (⟪ell2Basis n, ell2EvenProj.val (ell2Basis n)⟫_ℂ).re = 2 / 3
    rw [tsum_congr hterm]
    have hsum_even : HasSum (fun k : ℕ => geomWeight (2 * k)) (2 / 3 : ℝ) := by
      have hg := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹)
        (by norm_num : (4 : ℝ)⁻¹ < 1)
      have hmul := hg.mul_left ((2 : ℝ)⁻¹)
      have hval2 : (2 : ℝ)⁻¹ * (1 - (4 : ℝ)⁻¹)⁻¹ = 2 / 3 := by norm_num
      rw [hval2] at hmul
      refine hmul.congr_fun fun k => ?_
      unfold geomWeight
      rw [pow_succ', pow_mul]
      norm_num
    have hbij : HasSum (fun n : ℕ => if n % 2 = 0 then geomWeight n else 0) (2 / 3 : ℝ) := by
      refine (Function.Injective.hasSum_iff
        (f := fun n : ℕ => if n % 2 = 0 then geomWeight n else 0)
        (g := fun k : ℕ => 2 * k)
        (fun a b hab => by dsimp at hab; omega) ?_).mp ?_
      · intro n hn
        have hne : n % 2 ≠ 0 := fun hmod => hn ⟨n / 2, by dsimp; omega⟩
        simp [hne]
      · refine hsum_even.congr_fun fun k => ?_
        have hmod : (2 * k) % 2 = 0 := by omega
        simp [hmod]
    exact hbij.tsum_eq
  refine ⟨hsep, hinf, horth3, hσ, geometricDensityOp_nonneg, htc, htr1, hrep, ?_, hplus, heven⟩
  intro n
  exact hval n

def singularProjMeasure : OpProjectionMeasure Ell2C :=
  singularEffectMeasure.toOpProjectionMeasure

theorem singular_gleason_counterexample :
    (∀ (u : Ell2C) (hu : ‖u‖ = 1),
      singularProjMeasure.toFun (OpProjector.rankOne hu) = 0) ∧
    singularProjMeasure.toFun OpProjector.one = 1 ∧
    ¬ IsCountablyAdditiveProj singularProjMeasure ∧
    (¬ ∃ ρ : Ell2C →L[ℂ] Ell2C,
      0 ≤ ρ ∧
      ∀ P : OpProjector Ell2C,
        HasSum (fun n => (⟪ell2Basis n, (ρ ∘L P.val) (ell2Basis n)⟫_ℂ).re)
          (singularProjMeasure.toFun P)) ∧
    (¬ ∃ (κ : Type) (u : HilbertBasis κ ℂ Ell2C) (lam : κ → ℝ),
      (∀ k, 0 ≤ lam k) ∧ HasSum lam 1 ∧
      ∀ P : OpProjector Ell2C,
        HasSum (fun k => lam k * (⟪u k, P.val (u k)⟫_ℂ).re)
          (singularProjMeasure.toFun P)) := by
  sorry

private def opProjToMatrix2 (P : OpProjector (EuclideanSpace ℂ (Fin 2))) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => ⟪EuclideanSpace.basisFun (Fin 2) ℂ i,
    P.val (EuclideanSpace.basisFun (Fin 2) ℂ j)⟫_ℂ

private theorem opProjToMatrix2_isHermitian (P : OpProjector (EuclideanSpace ℂ (Fin 2))) :
    (opProjToMatrix2 P).IsHermitian := by
  ext i j
  have hsym : ∀ x y : EuclideanSpace ℂ (Fin 2), ⟪P.val x, y⟫_ℂ = ⟪x, P.val y⟫_ℂ :=
    (op_selfAdjoint_iff_isSymmetric P.val).mp P.selfAdjoint
  change starRingEnd ℂ ⟪EuclideanSpace.basisFun (Fin 2) ℂ j,
    P.val (EuclideanSpace.basisFun (Fin 2) ℂ i)⟫_ℂ =
    ⟪EuclideanSpace.basisFun (Fin 2) ℂ i, P.val (EuclideanSpace.basisFun (Fin 2) ℂ j)⟫_ℂ
  rw [inner_conj_symm, hsym]

private theorem inner_basisFun2_mul_sum (x y : EuclideanSpace ℂ (Fin 2)) :
    ∑ k : Fin 2, ⟪x, EuclideanSpace.basisFun (Fin 2) ℂ k⟫_ℂ *
      ⟪EuclideanSpace.basisFun (Fin 2) ℂ k, y⟫_ℂ = ⟪x, y⟫_ℂ := by
  simpa using (EuclideanSpace.basisFun (Fin 2) ℂ).sum_inner_mul_inner x y

private theorem opProjToMatrix2_mul (P₁ P₂ : OpProjector (EuclideanSpace ℂ (Fin 2))) :
    opProjToMatrix2 P₁ * opProjToMatrix2 P₂ =
      fun i j => ⟪EuclideanSpace.basisFun (Fin 2) ℂ i,
        (P₁.val * P₂.val) (EuclideanSpace.basisFun (Fin 2) ℂ j)⟫_ℂ := by
  have hsym₁ : ∀ x y : EuclideanSpace ℂ (Fin 2), ⟪P₁.val x, y⟫_ℂ = ⟪x, P₁.val y⟫_ℂ :=
    (op_selfAdjoint_iff_isSymmetric P₁.val).mp P₁.selfAdjoint
  ext i j
  simp only [Matrix.mul_apply, opProjToMatrix2]
  have hterm : ∀ k : Fin 2,
      ⟪EuclideanSpace.basisFun (Fin 2) ℂ i, P₁.val (EuclideanSpace.basisFun (Fin 2) ℂ k)⟫_ℂ *
        ⟪EuclideanSpace.basisFun (Fin 2) ℂ k, P₂.val (EuclideanSpace.basisFun (Fin 2) ℂ j)⟫_ℂ =
      ⟪P₁.val (EuclideanSpace.basisFun (Fin 2) ℂ i), EuclideanSpace.basisFun (Fin 2) ℂ k⟫_ℂ *
        ⟪EuclideanSpace.basisFun (Fin 2) ℂ k, P₂.val (EuclideanSpace.basisFun (Fin 2) ℂ j)⟫_ℂ := by
    intro k
    rw [hsym₁]
  rw [Finset.sum_congr rfl (fun k _ => hterm k), inner_basisFun2_mul_sum, hsym₁]
  rfl

private def opProjToFin2 (P : OpProjector (EuclideanSpace ℂ (Fin 2))) : Projector (Fin 2) where
  val := ⟨opProjToMatrix2 P, opProjToMatrix2_isHermitian P⟩
  idemp := by
    apply HermitianMat.ext
    change opProjToMatrix2 P ^ 2 = opProjToMatrix2 P
    rw [sq, opProjToMatrix2_mul, P.idemp]
    rfl

def cubicOpProjMeasureDimTwo : OpProjectionMeasure (EuclideanSpace ℂ (Fin 2)) where
  toFun P := cubicProjMeasureDimTwo.toFun (opProjToFin2 P)
  nonneg P := cubicProjMeasureDimTwo.nonneg (opProjToFin2 P)
  map_one := by
    have hone : opProjToFin2 OpProjector.one = Projector.one := by
      apply Projector.ext
      apply HermitianMat.ext
      ext i j
      change ⟪EuclideanSpace.basisFun (Fin 2) ℂ i, EuclideanSpace.basisFun (Fin 2) ℂ j⟫_ℂ =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) i j
      rw [orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal i j,
        Matrix.one_apply]
    rw [hone]
    exact cubicProjMeasureDimTwo.map_one
  map_add P₁ P₂ h := by
    have hmul : (opProjToFin2 P₁).val.mat * (opProjToFin2 P₂).val.mat = 0 := by
      change opProjToMatrix2 P₁ * opProjToMatrix2 P₂ = 0
      rw [opProjToMatrix2_mul, h]
      ext i j
      simp
    have hadd : opProjToFin2 (OpProjector.add P₁ P₂ h) =
        Projector.add (opProjToFin2 P₁) (opProjToFin2 P₂) hmul := by
      apply Projector.ext
      apply HermitianMat.ext
      ext i j
      change ⟪EuclideanSpace.basisFun (Fin 2) ℂ i,
          P₁.val (EuclideanSpace.basisFun (Fin 2) ℂ j) +
            P₂.val (EuclideanSpace.basisFun (Fin 2) ℂ j)⟫_ℂ =
        ⟪EuclideanSpace.basisFun (Fin 2) ℂ i, P₁.val (EuclideanSpace.basisFun (Fin 2) ℂ j)⟫_ℂ +
          ⟪EuclideanSpace.basisFun (Fin 2) ℂ i, P₂.val (EuclideanSpace.basisFun (Fin 2) ℂ j)⟫_ℂ
      exact inner_add_right _ _ _
    rw [hadd]
    exact cubicProjMeasureDimTwo.map_add (opProjToFin2 P₁) (opProjToFin2 P₂) hmul

theorem gleason_opProjector_fails_dim_two :
    SeparableSpace (EuclideanSpace ℂ (Fin 2)) ∧
    IsCountablyAdditiveProj cubicOpProjMeasureDimTwo ∧
    (¬ ∃ ρ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      IsSelfAdjoint ρ ∧
      ∀ P : OpProjector (EuclideanSpace ℂ (Fin 2)),
        (∑ i : Fin 2, (⟪EuclideanSpace.basisFun (Fin 2) ℂ i,
          (ρ ∘L P.val) (EuclideanSpace.basisFun (Fin 2) ℂ i)⟫_ℂ).re) =
          cubicOpProjMeasureDimTwo.toFun P) := by
  sorry

end WitnessAndContrasts

assert_pure_kernel OpProjector
assert_pure_kernel OpProjectionMeasure
assert_pure_kernel IsCountablyAdditiveProj
assert_pure_kernel opProjectionMeasure_map_zero
assert_pure_kernel opProjectionMeasure_le_one
assert_pure_kernel isCountablyAdditiveProj_of_effect
assert_pure_kernel ell2EvenProj
assert_pure_kernel norm_ell2Plus01
assert_pure_kernel ell2C_separable_and_infinite
assert_pure_kernel infinite_gleason_normal_witness
assert_pure_kernel cubicOpProjMeasureDimTwo

assert_statement_coupled opProjectionMeasure_map_zero [OpProjectionMeasure, OpProjector.zero]
assert_statement_coupled opProjectionMeasure_le_one [OpProjectionMeasure, OpProjector]
assert_statement_coupled isCountablyAdditiveProj_of_effect
  [OpEffectMeasure, IsCountablyAdditive, IsCountablyAdditiveProj]
assert_statement_coupled infinite_gleason_normal_witness
  [Ell2C, ell2Basis, geometricProjMeasure, geometricDensityOp, OpProjector,
    IsCountablyAdditiveProj, PhysProof.Analysis.IsTraceClass, ell2EvenProj, ell2Plus01]

end PhysProof.ItFromBit
