import Mathlib.Tactic
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.SimpleRing.Principal
import PhysProof.Physics.GUT.StandardModelGroup
import PhysProof.Algebra.LieGroup.CompactSimple
import PhysProof.Algebra.LieGroup.SpecialUnitaryExteriorSquareSurjective
import PhysProof.Algebra.LieGroup.SpecialUnitaryQuaternionSpinLift
import PhysProof.Algebra.LieGroup.EuclideanSpinBlockInclusion
import PhysProof.Linter
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! The Pati-Salam model SU(4)×SU(2)×SU(2) — lepton number as fourth color, SM ↪ PS ↪ Spin(10). -/

noncomputable section

namespace PhysProof

abbrev SU4 : Type := Matrix.specialUnitaryGroup (Fin 4) ℂ

abbrev SU2R : Type := Matrix.specialUnitaryGroup (Fin 2) ℂ

def PatiSalamGroup : Type :=
  SU4 × Matrix.specialUnitaryGroup (Fin 2) ℂ × SU2R

instance : Group PatiSalamGroup := by
  unfold PatiSalamGroup
  infer_instance

theorem patiSalam_dim : (4 ^ 2 - 1) + (2 ^ 2 - 1) + (2 ^ 2 - 1) = 21 := by norm_num

private lemma circle_star_mul_self (α : Circle) (n : ℤ) :
    starRingEnd ℂ ((α : ℂ) ^ n) * (α : ℂ) ^ n = 1 := by
  have hn : ‖(α : ℂ) ^ n‖ = 1 := by
    rw [norm_zpow]; simp [Circle.norm_coe α]
  rw [← Complex.inv_eq_conj hn, inv_mul_cancel₀ (zpow_ne_zero _ (Circle.coe_ne_zero α))]

private lemma scaled_unitary_ct_mul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : M ∈ Matrix.unitaryGroup (Fin n) ℂ) (α : Circle) (k : ℤ) :
    ((α : ℂ) ^ k • M).conjTranspose * ((α : ℂ) ^ k • M) = 1 := by
  rw [Matrix.conjTranspose_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [show star ((α : ℂ) ^ k) = starRingEnd ℂ ((α : ℂ) ^ k) from rfl]
  rw [circle_star_mul_self, one_smul]
  exact Matrix.mem_unitaryGroup_iff'.mp hM

private def inclSM_PS_SU4 (h : Matrix.specialUnitaryGroup (Fin 3) ℂ) (α : Circle) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  (Matrix.reindex finSumFinEquiv finSumFinEquiv)
    (Matrix.fromBlocks
      ((α : ℂ) ^ (-(1 : ℤ)) • (h : Matrix (Fin 3) (Fin 3) ℂ))
      0
      0
      ((α : ℂ) ^ (3 : ℤ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)))

private def inclSM_PS_SU2R (α : Circle) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal (![(α : ℂ) ^ (3 : ℤ), (α : ℂ) ^ (-(3 : ℤ))])

private theorem inclSM_PS_SU4_mem (h : Matrix.specialUnitaryGroup (Fin 3) ℂ) (α : Circle) :
    inclSM_PS_SU4 h α ∈ Matrix.specialUnitaryGroup (Fin 4) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  set B := Matrix.fromBlocks
    ((α : ℂ) ^ (-(1 : ℤ)) • (h : Matrix (Fin 3) (Fin 3) ℂ)) 0 0
    ((α : ℂ) ^ (3 : ℤ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
  have hBu : B.conjTranspose * B = 1 := by
    simp only [B, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [scaled_unitary_ct_mul _ (Matrix.specialUnitaryGroup_le_unitaryGroup h.prop) α _,
        scaled_unitary_ct_mul _ (Matrix.mem_unitaryGroup_iff'.mpr (by simp)) α _]
    exact Matrix.fromBlocks_one
  constructor
  · rw [Matrix.mem_unitaryGroup_iff']
    show star (Matrix.reindex finSumFinEquiv finSumFinEquiv B) *
         Matrix.reindex finSumFinEquiv finSumFinEquiv B = 1
    change (Matrix.reindex finSumFinEquiv finSumFinEquiv B).conjTranspose *
      Matrix.reindex finSumFinEquiv finSumFinEquiv B = 1
    rw [Matrix.conjTranspose_reindex]
    simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
    rw [hBu]
    exact Matrix.submatrix_one_equiv _
  ·
    show (Matrix.reindex finSumFinEquiv finSumFinEquiv B).det = 1
    rw [Matrix.det_reindex_self]
    simp only [B, Matrix.det_fromBlocks_zero₁₂]
    simp only [Matrix.det_smul, Fintype.card_fin]
    have hd : (↑h : Matrix (Fin 3) (Fin 3) ℂ).det = 1 := h.prop.2
    rw [hd, Matrix.det_one, mul_one, mul_one]
    have h1 : ((α : ℂ) ^ (-(1 : ℤ))) ^ (3 : ℕ) = (α : ℂ) ^ (-(3 : ℤ)) := by
      rw [← zpow_natCast, ← zpow_mul]; norm_num
    have h2 : ((α : ℂ) ^ (3 : ℤ)) ^ (1 : ℕ) = (α : ℂ) ^ (3 : ℤ) := by
      rw [pow_one]
    rw [h1, h2, zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ (Circle.coe_ne_zero α))]

private theorem inclSM_PS_SU2R_mem (α : Circle) :
    inclSM_PS_SU2R α ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  constructor
  ·
    rw [Matrix.mem_unitaryGroup_iff']
    simp only [inclSM_PS_SU2R, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
               Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split
    · subst_eqs; fin_cases i <;> simp only [Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons]
      ·
        exact circle_star_mul_self α 3
      ·
        exact circle_star_mul_self α (-3)
    · rfl
  ·
    simp only [inclSM_PS_SU2R, Matrix.det_diagonal, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ (Circle.coe_ne_zero α))]

def inclSM_PS : StandardModelGroup →* PatiSalamGroup where
  toFun := fun ⟨h, g, α⟩ =>
    (⟨inclSM_PS_SU4 h α, inclSM_PS_SU4_mem h α⟩, g,
     ⟨inclSM_PS_SU2R α, inclSM_PS_SU2R_mem α⟩)
  map_one' := by
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    ·
      apply Subtype.ext
      change inclSM_PS_SU4 1 1 = ↑(1 : Matrix.specialUnitaryGroup (Fin 4) ℂ)
      simp only [inclSM_PS_SU4, Submonoid.coe_one, Circle.coe_one, one_zpow, one_smul]
      rw [Matrix.fromBlocks_one]
      exact Matrix.submatrix_one_equiv finSumFinEquiv.symm
    ·
      apply Subtype.ext
      change inclSM_PS_SU2R 1 = ↑(1 : Matrix.specialUnitaryGroup (Fin 2) ℂ)
      simp only [inclSM_PS_SU2R, Circle.coe_one, one_zpow, Submonoid.coe_one]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
  map_mul' := by
    intro ⟨h₁, g₁, α₁⟩ ⟨h₂, g₂, α₂⟩
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    ·
      apply Subtype.ext
      change inclSM_PS_SU4 (h₁ * h₂) (α₁ * α₂) =
           inclSM_PS_SU4 h₁ α₁ * inclSM_PS_SU4 h₂ α₂
      simp only [inclSM_PS_SU4, Submonoid.coe_mul, Matrix.reindex_apply]
      rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
        Circle.coe_mul, mul_zpow, Submonoid.coe_mul,
        smul_mul_smul_comm, one_mul]
    ·
      apply Subtype.ext
      change inclSM_PS_SU2R (α₁ * α₂) =
           inclSM_PS_SU2R α₁ * inclSM_PS_SU2R α₂
      simp only [inclSM_PS_SU2R, Circle.coe_mul, mul_zpow]
      ext i j
      simp only [Matrix.diagonal_mul_diagonal', Matrix.diagonal_apply]
      split
      · subst_eqs; fin_cases i <;> simp [mul_comm]
      · rfl

private theorem inclSM_PS_ker_extract (h : Matrix.specialUnitaryGroup (Fin 3) ℂ)
    (g : Matrix.specialUnitaryGroup (Fin 2) ℂ) (α : Circle)
    (hmem : (⟨h, g, α⟩ : StandardModelGroup) ∈ inclSM_PS.ker) :
    (α : ℂ) ^ (3 : ℤ) = 1 ∧
    (h : Matrix (Fin 3) (Fin 3) ℂ) = (α : ℂ) ^ (1 : ℤ) • 1 ∧
    g = 1 := by
  have hmem' : inclSM_PS (⟨h, g, α⟩ : StandardModelGroup) = 1 :=
    MonoidHom.mem_ker.mp hmem
  have hSU4 : inclSM_PS_SU4 h α = (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    have := congr_arg (fun x => (x : PatiSalamGroup).1.val) hmem'
    exact this
  have hSU2L : g = 1 := by
    have := congr_arg (fun x => (x : PatiSalamGroup).2.1) hmem'
    exact this
  set A := (α : ℂ) ^ (-(1 : ℤ)) • (h : Matrix (Fin 3) (Fin 3) ℂ) with hA_def
  set D := (α : ℂ) ^ (3 : ℤ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) with hD_def
  have hblocks : Matrix.fromBlocks A 0 0 D =
      (Matrix.fromBlocks 1 0 0 1 : Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) ℂ) := by
    have hinj : Function.Injective
        (Matrix.reindex finSumFinEquiv finSumFinEquiv :
          Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) ℂ →
          Matrix (Fin 4) (Fin 4) ℂ) :=
      (Matrix.reindex finSumFinEquiv finSumFinEquiv).injective
    apply hinj
    show (Matrix.reindex finSumFinEquiv finSumFinEquiv) (Matrix.fromBlocks A 0 0 D) =
      (Matrix.reindex finSumFinEquiv finSumFinEquiv) (Matrix.fromBlocks 1 0 0 1)
    rw [show (Matrix.reindex finSumFinEquiv finSumFinEquiv)
        (Matrix.fromBlocks A 0 0 D) = inclSM_PS_SU4 h α from rfl]
    rw [hSU4]; rw [Matrix.fromBlocks_one]; exact (Matrix.submatrix_one_equiv _).symm
  have hblock1 : A = (1 : Matrix (Fin 3) (Fin 3) ℂ) :=
    ((Matrix.fromBlocks_inj (n := Fin 3) (l := Fin 3) (o := Fin 1) (m := Fin 1)).mp hblocks).1
  have hblock2 : D = (1 : Matrix (Fin 1) (Fin 1) ℂ) :=
    ((Matrix.fromBlocks_inj (n := Fin 3) (l := Fin 3) (o := Fin 1) (m := Fin 1)).mp hblocks).2.2.2
  rw [hA_def] at hblock1; rw [hD_def] at hblock2
  have hα3 : (α : ℂ) ^ (3 : ℤ) = 1 := by
    have := congr_fun (congr_fun hblock2 (0 : Fin 1)) (0 : Fin 1)
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at this
    exact this
  have hh : (h : Matrix (Fin 3) (Fin 3) ℂ) = (α : ℂ) ^ (1 : ℤ) • 1 := by
    have := congr_arg (HSMul.hSMul ((α : ℂ) ^ (1 : ℤ))) hblock1
    rw [smul_smul] at this
    have cancel : (↑α : ℂ) ^ (1 : ℤ) * (↑α : ℂ) ^ (-(1 : ℤ)) = 1 := by
      rw [zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ (Circle.coe_ne_zero α))]
    rw [cancel, one_smul] at this
    exact this
  exact ⟨hα3, hh, hSU2L⟩

private def smPS_kernelGenerator : StandardModelGroup := by
  refine (⟨?_, ?_⟩, 1, Circle.exp (2 * Real.pi / 3))
  ·
    exact Complex.exp (2 * Real.pi * Complex.I / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)
  ·
    rw [Matrix.mem_specialUnitaryGroup_iff]
    constructor
    · rw [Matrix.mem_unitaryGroup_iff']
      simp only [star_smul, star_one]
      rw [smul_mul_smul_comm, mul_one]
      suffices h : star (Complex.exp (2 * ↑Real.pi * Complex.I / 3)) *
             Complex.exp (2 * ↑Real.pi * Complex.I / 3) = 1 by
        rw [h, one_smul]
      have : 2 * (Real.pi : ℂ) * Complex.I / 3 = ↑(2 * Real.pi / 3) * Complex.I := by
        push_cast; ring
      rw [this, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      rw [show (starRingEnd ℂ) (↑(2 * Real.pi / 3) * Complex.I) +
          ↑(2 * Real.pi / 3) * Complex.I = 0 by
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; ring]
      exact Complex.exp_zero
    · simp only [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
      rw [← Complex.exp_nat_mul]
      push_cast
      rw [show (3 : ℂ) * (2 * ↑Real.pi * Complex.I / 3) = 2 * ↑Real.pi * Complex.I by ring]
      rw [show (2 : ℂ) * ↑Real.pi * Complex.I = ↑(2 * Real.pi) * Complex.I by push_cast; ring]
      rw [Complex.exp_mul_I]
      simp [Complex.cos_two_pi, Complex.sin_two_pi]

private theorem inclSM_PS_kernelGen_eq_one : inclSM_PS smPS_kernelGenerator = 1 := by
  have hg : smPS_kernelGenerator.2.1 = 1 := rfl
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  ·
    apply Subtype.ext
    show inclSM_PS_SU4 smPS_kernelGenerator.1 smPS_kernelGenerator.2.2 =
      ↑(1 : Matrix.specialUnitaryGroup (Fin 4) ℂ)
    unfold inclSM_PS_SU4
    suffices h : Matrix.fromBlocks
        ((↑(smPS_kernelGenerator.2.2) : ℂ) ^ (-(1 : ℤ)) •
          (smPS_kernelGenerator.1 : Matrix (Fin 3) (Fin 3) ℂ))
        0 0
        ((↑(smPS_kernelGenerator.2.2) : ℂ) ^ (3 : ℤ) •
          (1 : Matrix (Fin 1) (Fin 1) ℂ)) =
        (1 : Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) ℂ) by
      simp only [Matrix.reindex_apply, Submonoid.coe_one]
      rw [h, Matrix.submatrix_one_equiv]
    rw [← Matrix.fromBlocks_one]
    congr 1
    ·
      show (↑(Circle.exp (2 * Real.pi / 3)) : ℂ) ^ (-(1 : ℤ)) •
        (Complex.exp (2 * ↑Real.pi * Complex.I / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) = 1
      rw [smul_smul]
      rw [Circle.coe_exp, ← Complex.exp_int_mul]
      rw [show (-1 : ℤ) * ((↑(2 * Real.pi / 3) : ℂ) * Complex.I) =
        -(2 * ↑Real.pi / 3) * Complex.I by push_cast; ring]
      rw [show (2 : ℂ) * ↑Real.pi * Complex.I / 3 =
        (2 * ↑Real.pi / 3) * Complex.I by push_cast; ring]
      rw [← Complex.exp_add,
        show -(2 * (↑Real.pi : ℂ) / 3) * Complex.I + (2 * ↑Real.pi / 3) * Complex.I =
          0 from by ring]
      rw [Complex.exp_zero, one_smul]
    ·
      show (↑(Circle.exp (2 * Real.pi / 3)) : ℂ) ^ (3 : ℤ) •
        (1 : Matrix (Fin 1) (Fin 1) ℂ) = 1
      rw [Circle.coe_exp, ← Complex.exp_int_mul]
      rw [show (3 : ℤ) * ((↑(2 * Real.pi / 3) : ℂ) * Complex.I) =
        (2 * ↑Real.pi) * Complex.I by push_cast; ring]
      rw [Complex.exp_mul_I]
      simp [Complex.cos_two_pi, Complex.sin_two_pi, one_smul]
  ·
    exact hg
  ·
    apply Subtype.ext
    show inclSM_PS_SU2R smPS_kernelGenerator.2.2 =
      ↑(1 : Matrix.specialUnitaryGroup (Fin 2) ℂ)
    simp only [inclSM_PS_SU2R, Submonoid.coe_one]
    have hgen22 : smPS_kernelGenerator.2.2 = Circle.exp (2 * Real.pi / 3) := rfl
    have hω3 : (↑(smPS_kernelGenerator.2.2) : ℂ) ^ (3 : ℤ) = 1 := by
      rw [hgen22, Circle.coe_exp, ← Complex.exp_int_mul]
      rw [show (3 : ℤ) * ((↑(2 * Real.pi / 3) : ℂ) * Complex.I) =
        (2 * ↑Real.pi) * Complex.I by push_cast; ring]
      rw [Complex.exp_mul_I]
      simp [Complex.cos_two_pi, Complex.sin_two_pi]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, zpow_neg, hω3]

private def smPSKernel : Subgroup StandardModelGroup :=
  Subgroup.zpowers smPS_kernelGenerator

private theorem smPSKernel_le_ker : smPSKernel ≤ inclSM_PS.ker := by
  rw [smPSKernel, Subgroup.zpowers_le, MonoidHom.mem_ker]
  exact inclSM_PS_kernelGen_eq_one

private theorem smPS_kernelGenerator_pow_two_ne : smPS_kernelGenerator ^ 2 ≠ 1 := by
  intro h
  have h1 : smPS_kernelGenerator.1 ^ 2 = 1 := congr_arg (fun x => x.1) h
  have h2 : (smPS_kernelGenerator.1 : Matrix (Fin 3) (Fin 3) ℂ) ^ 2 = 1 := by
    have := congr_arg Subtype.val h1
    simpa [SubmonoidClass.coe_pow, OneMemClass.coe_one] using this
  rw [show (smPS_kernelGenerator.1 : Matrix (Fin 3) (Fin 3) ℂ) =
      Complex.exp (2 * ↑Real.pi * Complex.I / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ) from by
    simp [smPS_kernelGenerator], smul_pow, one_pow] at h2
  have hω : Complex.exp (2 * ↑Real.pi * Complex.I / 3) ^ 2 = 1 := by
    have := congr_fun (congr_fun h2 (0 : Fin 3)) (0 : Fin 3); simpa using this
  rw [← Complex.exp_nat_mul] at hω; push_cast at hω
  rw [Complex.exp_eq_one_iff] at hω; obtain ⟨n, hn⟩ := hω
  have h2piI_ne : (2 : ℂ) * ↑Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have heq : (n : ℂ) = 2 / 3 := by
    have : (2 : ℂ) * (2 * ↑Real.pi * Complex.I / 3) = 2 / 3 * (2 * ↑Real.pi * Complex.I) := by
      ring
    rw [this] at hn; exact mul_right_cancel₀ h2piI_ne hn.symm
  have hr : (n : ℝ) = 2 / 3 := by
    have : (n : ℂ) = (((2 : ℝ) / 3 : ℝ) : ℂ) := by push_cast at heq ⊢; exact heq
    exact_mod_cast this
  have h3n : (3 : ℤ) * n = 2 := by exact_mod_cast show (3 : ℝ) * n = 2 by linarith
  omega

private theorem smPS_kernelGenerator_pow_three : smPS_kernelGenerator ^ 3 = 1 := by
  show (smPS_kernelGenerator.1 ^ 3, smPS_kernelGenerator.2 ^ 3) = (1, 1)
  congr 1
  ·
    apply Subtype.ext; simp only [SubmonoidClass.coe_pow, OneMemClass.coe_one]
    rw [show (smPS_kernelGenerator.1 : Matrix (Fin 3) (Fin 3) ℂ) =
        Complex.exp (2 * ↑Real.pi * Complex.I / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ) from by
      simp [smPS_kernelGenerator], smul_pow, one_pow]
    suffices h : Complex.exp (2 * ↑Real.pi * Complex.I / 3) ^ 3 = 1 by rw [h, one_smul]
    rw [← Complex.exp_nat_mul]; push_cast
    rw [show (3 : ℂ) * (2 * ↑Real.pi * Complex.I / 3) = 2 * ↑Real.pi * Complex.I by ring]
    rw [show (2 : ℂ) * ↑Real.pi * Complex.I = ↑(2 * Real.pi) * Complex.I by push_cast; ring]
    rw [Complex.exp_mul_I]
    simp [Complex.cos_two_pi, Complex.sin_two_pi]
  ·
    show (smPS_kernelGenerator.2.1 ^ 3, smPS_kernelGenerator.2.2 ^ 3) = (1, 1)
    congr 1
    ·
      simp [smPS_kernelGenerator]
    ·
      show Circle.exp (2 * Real.pi / 3) ^ 3 = 1
      have : (Circle.exp (2 * Real.pi / 3) ^ 3 : ℂ) = 1 := by
        simp only [Circle.coe_exp]
        rw [← Complex.exp_nat_mul]
        rw [show (3 : ℕ) * (↑(2 * Real.pi / 3) * Complex.I) =
          (1 : ℤ) * (2 * ↑Real.pi * Complex.I) from by push_cast; ring]
        exact Complex.exp_int_mul_two_pi_mul_I 1
      exact Subtype.ext this

private theorem smPS_kernelGenerator_orderOf : orderOf smPS_kernelGenerator = 3 := by
  apply orderOf_eq_of_pow_and_pow_div_prime smPS_kernelGenerator_pow_three
  intro p hp hd
  have hp2 : 2 ≤ p := hp.two_le
  have hp3 : p ≤ 3 := Nat.le_of_dvd (by norm_num) hd
  interval_cases p
  · omega
  · simp only [Nat.reduceDiv]; intro h
    rw [pow_one] at h
    have : smPS_kernelGenerator ^ 2 = 1 := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, pow_succ, pow_one, h, one_mul]
    exact smPS_kernelGenerator_pow_two_ne this

private theorem smPSKernel_order : Nat.card smPSKernel = 3 := by
  change Nat.card ↥(Subgroup.zpowers smPS_kernelGenerator) = 3
  rw [@Nat.card_zpowers StandardModelGroup _ smPS_kernelGenerator]
  exact smPS_kernelGenerator_orderOf

private theorem inclSM_PS_ker_eq_smPSKernel : inclSM_PS.ker = smPSKernel := by
  set f : inclSM_PS.ker → rootsOfUnity 3 ℂ := fun ⟨⟨h, g, α⟩, hmem⟩ =>
    ⟨Units.mk0 (α : ℂ) (Circle.coe_ne_zero α),
     by
       rw [mem_rootsOfUnity]
       apply Units.ext
       change (α : ℂ) ^ (3 : ℕ) = 1
       exact (zpow_natCast (α : ℂ) (3 : ℕ)).symm.trans (inclSM_PS_ker_extract h g α hmem).1⟩ with hf_def
  have hf_inj : Function.Injective f := by
    intro ⟨⟨h₁, g₁, α₁⟩, hm1⟩ ⟨⟨h₂, g₂, α₂⟩, hm2⟩ heq
    have hαℂ : (α₁ : ℂ) = (α₂ : ℂ) := by
      have : (f ⟨⟨h₁, g₁, α₁⟩, hm1⟩ : ℂˣ) = (f ⟨⟨h₂, g₂, α₂⟩, hm2⟩ : ℂˣ) :=
        congr_arg Subtype.val heq
      exact congr_arg Units.val this
    have hα : α₁ = α₂ := Subtype.ext hαℂ
    have hk1 := inclSM_PS_ker_extract h₁ g₁ α₁ hm1
    have hk2 := inclSM_PS_ker_extract h₂ g₂ α₂ hm2
    exact Subtype.ext (show (⟨h₁, g₁, α₁⟩ : StandardModelGroup) = ⟨h₂, g₂, α₂⟩ from
      Prod.ext (Subtype.ext (by rw [hk1.2.1, hk2.2.1, hα]))
               (Prod.ext (by rw [hk1.2.2, hk2.2.2]) hα))
  have hfin_ker : Finite inclSM_PS.ker := Finite.of_injective f hf_inj
  have hcard : Nat.card inclSM_PS.ker ≤ 3 := by
    have h1 : Nat.card inclSM_PS.ker ≤ Nat.card (rootsOfUnity 3 ℂ) :=
      Nat.card_le_card_of_injective f hf_inj
    have h2 : Nat.card (rootsOfUnity 3 ℂ) = 3 := by
      exact Complex.card_rootsOfUnity 3
    linarith
  exact (Subgroup.eq_of_le_of_card_ge smPSKernel_le_ker
    (smPSKernel_order ▸ hcard)).symm

noncomputable def inclSM_PS_kernel_isZ3 :
    Multiplicative (ZMod 3) ≃* (inclSM_PS.ker : Subgroup StandardModelGroup) :=
  let hker_eq : inclSM_PS.ker = smPSKernel := inclSM_PS_ker_eq_smPSKernel
  let hgen_mem : smPS_kernelGenerator ∈ inclSM_PS.ker := by
    rw [hker_eq]; exact Subgroup.mem_zpowers smPS_kernelGenerator
  let gen : (inclSM_PS.ker : Subgroup StandardModelGroup) := ⟨smPS_kernelGenerator, hgen_mem⟩
  let hgen : ∀ x : (inclSM_PS.ker : Subgroup StandardModelGroup), x ∈ Subgroup.zpowers gen := by
    intro ⟨x, hx⟩
    rw [hker_eq] at hx
    rw [smPSKernel, Subgroup.mem_zpowers_iff] at hx
    obtain ⟨k, rfl⟩ := hx
    rw [Subgroup.mem_zpowers_iff]
    exact ⟨k, Subtype.ext (by simp [gen, SubgroupClass.coe_zpow])⟩
  let hcard : Nat.card (inclSM_PS.ker : Subgroup StandardModelGroup) = 3 := by
    rw [hker_eq]; exact smPSKernel_order
  zmodMulEquivOfGenerator hgen hcard

def PatiSalamSpinIsomorphismHolds : Prop :=
  (∃ e₆ : SU4 ≃* EuclideanSpin.Spin 6, Continuous e₆ ∧ Continuous e₆.symm) ∧
  (∃ e₄ : (Matrix.specialUnitaryGroup (Fin 2) ℂ × SU2R) ≃* EuclideanSpin.Spin 4,
      Continuous e₄ ∧ Continuous e₄.symm) ∧
  (∃ φ : (SU4 × Matrix.specialUnitaryGroup (Fin 2) ℂ × SU2R) →* EuclideanSpin.Spin 10,
      Continuous φ ∧
      ∀ p : SU4 × Matrix.specialUnitaryGroup (Fin 2) ℂ × SU2R,
        φ p = 1 ↔
          p = 1 ∨
            p = (SpecialUnitaryExteriorSquareAction.negativeIdentity,
                 SpecialUnitaryQuaternionAction.negativeIdentity,
                 SpecialUnitaryQuaternionAction.negativeIdentity))

theorem PatiSalamSpinIsomorphismHolds.placeholder : PatiSalamSpinIsomorphismHolds := by
  refine ⟨⟨SpecialUnitaryExteriorSquareSurjective.exteriorSpinEquiv,
      SpecialUnitaryExteriorSquareSurjective.exteriorSpinHomeomorph.continuous,
      SpecialUnitaryExteriorSquareSurjective.exteriorSpinHomeomorph.continuous_invFun⟩,
    ⟨SpecialUnitaryQuaternionSpinLift.quaternionSpinEquiv,
      SpecialUnitaryQuaternionSpinLift.quaternionSpinHomeomorph.continuous,
      SpecialUnitaryQuaternionSpinLift.quaternionSpinHomeomorph.continuous_invFun⟩,
    ?_⟩
  let φ : (SU4 × Matrix.specialUnitaryGroup (Fin 2) ℂ × SU2R) →* EuclideanSpin.Spin 10 :=
    (EuclideanSpin.blockSpin 6 4).comp
      (SpecialUnitaryExteriorSquareSpinLift.exteriorSpinLift.prodMap
        SpecialUnitaryQuaternionSpinLift.quaternionSpinLift)
  refine ⟨φ, ?_, ?_⟩
  · exact (EuclideanSpin.continuous_blockSpin 6 4).comp
      ((SpecialUnitaryExteriorSquareSpinLift.continuous_exteriorSpinLift.comp continuous_fst).prodMk
        (SpecialUnitaryQuaternionSpinLift.continuous_quaternionSpinLift.comp continuous_snd))
  · intro p
    change EuclideanSpin.blockSpin 6 4
      (SpecialUnitaryExteriorSquareSpinLift.exteriorSpinLift p.1,
       SpecialUnitaryQuaternionSpinLift.quaternionSpinLift p.2) = 1 ↔ _
    rw [EuclideanSpin.blockSpin_eq_one_iff]
    constructor
    · rintro (⟨h4, h2⟩ | ⟨h4, h2⟩)
      · exact Or.inl (Prod.ext
          (SpecialUnitaryExteriorSquareSpinLift.exteriorSpinLift_injective
            (h4.trans SpecialUnitaryExteriorSquareSpinLift.exteriorSpinLift.map_one.symm))
          (SpecialUnitaryQuaternionSpinLift.quaternionSpinLift_injective
            (h2.trans SpecialUnitaryQuaternionSpinLift.quaternionSpinLift.map_one.symm)))
      · right
        apply Prod.ext
        · apply SpecialUnitaryExteriorSquareSpinLift.exteriorSpinLift_injective
          rw [SpecialUnitaryExteriorSquareSpinLift.exteriorSpinLift_negativeIdentity]
          exact Subtype.ext h4
        · apply SpecialUnitaryQuaternionSpinLift.quaternionSpinLift_injective
          rw [SpecialUnitaryQuaternionSpinLift.quaternionSpinLift_diagonal_negative]
          exact Subtype.ext h2
    · rintro (rfl | rfl)
      · exact Or.inl ⟨SpecialUnitaryExteriorSquareSpinLift.exteriorSpinLift.map_one,
          SpecialUnitaryQuaternionSpinLift.quaternionSpinLift.map_one⟩
      · right
        change (SpecialUnitaryExteriorSquareSpinLift.exteriorSpinLift
            SpecialUnitaryExteriorSquareAction.negativeIdentity).val = -1 ∧
          (SpecialUnitaryQuaternionSpinLift.quaternionSpinLift
            (SpecialUnitaryQuaternionAction.negativeIdentity,
             SpecialUnitaryQuaternionAction.negativeIdentity)).val = -1
        rw [SpecialUnitaryExteriorSquareSpinLift.exteriorSpinLift_negativeIdentity,
            SpecialUnitaryQuaternionSpinLift.quaternionSpinLift_diagonal_negative]
        exact ⟨rfl, rfl⟩

theorem patiSalam_spin_isomorphism : PatiSalamSpinIsomorphismHolds :=
  PatiSalamSpinIsomorphismHolds.placeholder

theorem patiSalam_spin_isomorphism_positive_controls :
    SpecialUnitaryExteriorSquareSurjective.exteriorSpinEquiv
        SpecialUnitaryExteriorSquareAction.negativeIdentity =
        EuclideanSpin.minusOne (0 : Fin 6) ∧
      SpecialUnitaryExteriorSquareSurjective.exteriorSpinEquiv
        SpecialUnitaryExteriorSquareAction.negativeIdentity ≠ 1 ∧
      SpecialUnitaryQuaternionSpinLift.quaternionSpinEquiv
        (SpecialUnitaryQuaternionAction.negativeIdentity,
         SpecialUnitaryQuaternionAction.negativeIdentity) =
        EuclideanSpin.minusOne (0 : Fin 4) ∧
      SpecialUnitaryQuaternionSpinLift.quaternionSpinEquiv
        (SpecialUnitaryQuaternionAction.negativeIdentity,
         SpecialUnitaryQuaternionAction.negativeIdentity) ≠ 1 :=
  ⟨SpecialUnitaryExteriorSquareSurjective.central_sign_controls.1,
   SpecialUnitaryExteriorSquareSurjective.central_sign_controls.2.1,
   SpecialUnitaryQuaternionSpinLift.diagonal_sign_control.2.1,
   SpecialUnitaryQuaternionSpinLift.diagonal_sign_control.2.2⟩

theorem patiSalam_spin_isomorphism_negative_controls :
    (∀ φ : (SU4 × Matrix.specialUnitaryGroup (Fin 2) ℂ × SU2R) →* EuclideanSpin.Spin 10,
      (∀ p, φ p = 1 ↔
        p = 1 ∨
          p = (SpecialUnitaryExteriorSquareAction.negativeIdentity,
               SpecialUnitaryQuaternionAction.negativeIdentity,
               SpecialUnitaryQuaternionAction.negativeIdentity)) →
      ¬ Function.Injective φ ∧
      φ (SpecialUnitaryExteriorSquareAction.negativeIdentity, 1, 1) ≠ 1 ∧
      φ (1, SpecialUnitaryQuaternionAction.negativeIdentity, 1) ≠ 1) ∧
    (∀ (v : SpecialOrthogonalReflections.Vec 6), v ≠ 0 →
      ¬ ∃ A : SpecialOrthogonalGroup 6,
        A.val = SpecialOrthogonalReflections.reflectionMatrix v) := by
  refine ⟨fun φ hφ => ?_,
    fun v hv => SpecialUnitaryExteriorSquareSurjective.single_reflection_excluded v hv⟩
  have hneg2 : SpecialUnitaryQuaternionAction.negativeIdentity ≠ 1 :=
    SpecialUnitaryQuaternionAction.negativeIdentity_ne_one
  have hneg4 : SpecialUnitaryExteriorSquareAction.negativeIdentity ≠ 1 := by
    intro h
    have h0 := congrArg (fun M : SU4 => M.val 0 0) h
    simp [SpecialUnitaryExteriorSquareAction.negativeIdentity] at h0
    norm_num at h0
  refine ⟨?_, ?_, ?_⟩
  · intro hinj
    have hker : φ (SpecialUnitaryExteriorSquareAction.negativeIdentity,
        SpecialUnitaryQuaternionAction.negativeIdentity,
        SpecialUnitaryQuaternionAction.negativeIdentity) = φ 1 := by
      rw [map_one, (hφ _).mpr (Or.inr rfl)]
    exact hneg4 (congrArg Prod.fst (hinj hker))
  · intro h1
    rcases (hφ _).mp h1 with h | h
    · exact hneg4 (congrArg Prod.fst h)
    · exact hneg2 (congrArg (fun p => p.2.1) h).symm
  · intro h1
    rcases (hφ _).mp h1 with h | h
    · exact hneg2 (congrArg (fun p => p.2.1) h)
    · exact hneg2 (congrArg (fun p => p.2.2) h).symm

theorem patiSalam_fermion_dim : 4 * 2 * 1 + 4 * 1 * 2 = 16 := by norm_num

example : 21 - 12 = 9 := by norm_num

end PhysProof

namespace PhysProof
assert_no_sorry inclSM_PS_kernel_isZ3
assert_no_sorry inclSM_PS_SU2R_mem
assert_no_sorry inclSM_PS_SU4_mem
assert_no_sorry patiSalam_spin_isomorphism
assert_pure_kernel PatiSalamSpinIsomorphismHolds
assert_pure_kernel PatiSalamSpinIsomorphismHolds.placeholder
assert_pure_kernel patiSalam_spin_isomorphism
assert_pure_kernel patiSalam_spin_isomorphism_positive_controls
assert_pure_kernel patiSalam_spin_isomorphism_negative_controls
end PhysProof
