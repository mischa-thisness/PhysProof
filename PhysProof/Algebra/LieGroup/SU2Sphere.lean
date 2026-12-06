import PhysProof.Algebra.LieGroup.MatrixLieGroup
import PhysProof.Topology.SphereCover
import PhysProof.Util.AssertPureKernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Util.AssertNoSorry

/-! SU(2) is homeomorphic to the three-sphere, hence simply connected — Formalizes `S3`, `entries_of_mem`, `toSO3`, `toSO3_pureUnitQuat_sq`. -/

namespace PhysProof
namespace SpecialUnitaryGroup

instance instContinuousMul (n : ℕ) : ContinuousMul (SpecialUnitaryGroup n) where
  continuous_mul :=
    Continuous.subtype_mk
      ((continuous_subtype_val.comp continuous_fst).matrix_mul
        (continuous_subtype_val.comp continuous_snd)) _

instance instContinuousInv (n : ℕ) : ContinuousInv (SpecialUnitaryGroup n) where
  continuous_inv :=
    Continuous.subtype_mk continuous_subtype_val.matrix_conjTranspose _

instance instIsTopologicalGroup (n : ℕ) : IsTopologicalGroup (SpecialUnitaryGroup n) := {}

end SpecialUnitaryGroup

namespace SpecialUnitaryGroup.SU2

noncomputable section
open Matrix Complex Metric

abbrev S3 : Type := SphereCover.Sphere (EuclideanSpace ℝ (Fin 4))

theorem entries_of_mem (A : SpecialUnitaryGroup 2) :
    A.val 1 1 = starRingEnd ℂ (A.val 0 0) ∧ A.val 1 0 = -(starRingEnd ℂ (A.val 0 1)) := by
  have h1 : A.val⁻¹ = A.valᴴ := Matrix.inv_eq_right_inv A.prop.1
  have h2 : A.val * adjugate A.val = 1 := by
    rw [Matrix.mul_adjugate, A.prop.2, one_smul]
  have h3 : A.val⁻¹ = adjugate A.val := Matrix.inv_eq_right_inv h2
  have h4 : A.valᴴ = adjugate A.val := h1.symm.trans h3
  rw [Matrix.adjugate_fin_two] at h4
  have e00 := congrFun (congrFun h4 0) 0
  have e01 := congrFun (congrFun h4 0) 1
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Complex.star_def] at e00 e01
  refine ⟨e00.symm, ?_⟩
  have := congrArg (starRingEnd ℂ) e01
  rw [Complex.conj_conj, map_neg] at this
  exact this

def toR4 (A : SpecialUnitaryGroup 2) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![(A.val 0 0).re, (A.val 0 0).im, (A.val 0 1).re, (A.val 0 1).im]

theorem sq_sum_row_zero (A : SpecialUnitaryGroup 2) :
    (A.val 0 0).re ^ 2 + (A.val 0 0).im ^ 2 + (A.val 0 1).re ^ 2 + (A.val 0 1).im ^ 2 = 1 := by
  have h := congrFun (congrFun A.prop.1 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Complex.ext_iff] at h
  nlinarith [h.1]

theorem norm_toR4 (A : SpecialUnitaryGroup 2) : ‖toR4 A‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four]
  simp [toR4, Real.norm_eq_abs, sq_abs]
  linarith [sq_sum_row_zero A]

theorem continuous_toR4 : Continuous toR4 := by
  have hv : Continuous (fun A : SpecialUnitaryGroup 2 => A.val) := continuous_subtype_val
  unfold toR4
  refine (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 4 => ℝ)).comp
    (continuous_pi fun i => ?_)
  fin_cases i
  · exact Complex.continuous_re.comp (hv.matrix_elem 0 0)
  · exact Complex.continuous_im.comp (hv.matrix_elem 0 0)
  · exact Complex.continuous_re.comp (hv.matrix_elem 0 1)
  · exact Complex.continuous_im.comp (hv.matrix_elem 0 1)

theorem toR4_injective : Function.Injective toR4 := by
  intro A B h
  have h' : ∀ i, toR4 A i = toR4 B i :=
    fun i => congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v i) h
  have h0 := h' 0
  have h1 := h' 1
  have h2 := h' 2
  have h3 := h' 3
  simp only [Fin.isValue, toR4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    at h0 h1 h2 h3
  have e00 : A.val 0 0 = B.val 0 0 := Complex.ext h0 h1
  have e01 : A.val 0 1 = B.val 0 1 := Complex.ext h2 h3
  obtain ⟨a11, a10⟩ := entries_of_mem A
  obtain ⟨b11, b10⟩ := entries_of_mem B
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [e00, e01, a10, a11, b10, b11]

theorem toR4_surjective_sphere (x : EuclideanSpace ℝ (Fin 4)) (hx : ‖x‖ = 1) :
    ∃ A : SpecialUnitaryGroup 2, toR4 A = x := by
  have hsum : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four] at hx
    simpa [Real.norm_eq_abs, sq_abs] using hx
  let a : ℂ := ⟨x 0, x 1⟩
  let b : ℂ := ⟨x 2, x 3⟩
  let M : Matrix (Fin 2) (Fin 2) ℂ := !![a, b; -(starRingEnd ℂ b), starRingEnd ℂ a]
  have hU : M * Mᴴ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, of_apply, cons_val',
        cons_val_fin_one, cons_val_zero, cons_val_one, conjTranspose_apply, RCLike.star_def,
        Fin.sum_univ_two, map_neg, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_neg,
        neg_mul, neg_neg, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, one_apply_ne,
        one_apply_eq, Complex.ext_iff, add_re, neg_re, mul_re, conj_re, conj_im, neg_sub,
        sub_neg_eq_add, zero_re, one_re, add_im, neg_im, mul_im, neg_add_rev, zero_im, one_im,
        M, a, b] <;>
      constructor <;> first | ring1 | linear_combination hsum
  have hdet : M.det = 1 := by
    simp only [Fin.isValue, det_fin_two_of, mul_neg, sub_neg_eq_add, Complex.ext_iff, add_re,
      mul_re, conj_re, conj_im, one_re, add_im, mul_im, one_im, M, a, b]
    constructor <;> first | ring1 | linear_combination hsum
  refine ⟨⟨M, hU, hdet⟩, ?_⟩
  ext i
  fin_cases i <;> simp [toR4, M, a, b]

def toSphere (A : SpecialUnitaryGroup 2) : S3 :=
  ⟨toR4 A, mem_sphere_zero_iff_norm.mpr (norm_toR4 A)⟩

theorem continuous_toSphere : Continuous toSphere := continuous_toR4.subtype_mk _

theorem toSphere_injective : Function.Injective toSphere := fun _ _ h =>
  toR4_injective (congrArg Subtype.val h)

theorem toSphere_surjective : Function.Surjective toSphere := fun y => by
  obtain ⟨A, hA⟩ := toR4_surjective_sphere y.val (mem_sphere_zero_iff_norm.mp y.2)
  exact ⟨A, Subtype.ext hA⟩

def equivSphere : SpecialUnitaryGroup 2 ≃ S3 :=
  Equiv.ofBijective toSphere ⟨toSphere_injective, toSphere_surjective⟩

def homeomorphSphere : SpecialUnitaryGroup 2 ≃ₜ S3 :=
  Continuous.homeoOfEquivCompactToT2 (f := equivSphere) continuous_toSphere

theorem simplyConnected : SimplyConnectedSpace (SpecialUnitaryGroup 2) :=
  haveI := SphereCover.sphere_three_simplyConnected
  homeomorphSphere.toHomotopyEquiv.simplyConnectedSpace

def quatOne : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![1, 0, 0, 0]

theorem norm_quatOne : ‖quatOne‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four]
  simp [quatOne]

def quatConj (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![x 0, -x 1, -x 2, -x 3]

theorem quatConj_quatConj (x : EuclideanSpace ℝ (Fin 4)) : quatConj (quatConj x) = x := by
  ext i
  fin_cases i <;> simp [quatConj]

theorem norm_quatConj (x : EuclideanSpace ℝ (Fin 4)) : ‖quatConj x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  simp [quatConj, Real.norm_eq_abs, sq_abs]

theorem continuous_quatConj : Continuous quatConj := by
  unfold quatConj
  refine (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 4 => ℝ)).comp
    (continuous_pi fun i => ?_)
  fin_cases i
  · exact PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 0
  · exact (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 1).neg
  · exact (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 2).neg
  · exact (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 3).neg

def quatMul (x y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2
    ![x 0 * y 0 - x 1 * y 1 - x 2 * y 2 - x 3 * y 3,
      x 0 * y 1 + x 1 * y 0 + x 2 * y 3 - x 3 * y 2,
      x 0 * y 2 - x 1 * y 3 + x 2 * y 0 + x 3 * y 1,
      x 0 * y 3 + x 1 * y 2 - x 2 * y 1 + x 3 * y 0]

theorem quatMul_assoc (x y z : EuclideanSpace ℝ (Fin 4)) :
    quatMul (quatMul x y) z = quatMul x (quatMul y z) := by
  ext i
  fin_cases i <;> simp [quatMul] <;> ring

theorem quatOne_quatMul (x : EuclideanSpace ℝ (Fin 4)) : quatMul quatOne x = x := by
  ext i
  fin_cases i <;> simp [quatMul, quatOne]

theorem quatMul_quatOne (x : EuclideanSpace ℝ (Fin 4)) : quatMul x quatOne = x := by
  ext i
  fin_cases i <;> simp [quatMul, quatOne]

theorem quatConj_quatMul_self (x : EuclideanSpace ℝ (Fin 4)) :
    quatMul (quatConj x) x =
      WithLp.toLp 2 ![x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2, 0, 0, 0] := by
  ext i
  fin_cases i <;> simp [quatMul, quatConj] <;> ring

theorem quatMul_quatConj_self (x : EuclideanSpace ℝ (Fin 4)) :
    quatMul x (quatConj x) =
      WithLp.toLp 2 ![x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2, 0, 0, 0] := by
  ext i
  fin_cases i <;> simp [quatMul, quatConj] <;> ring

theorem norm_quatMul (x y : EuclideanSpace ℝ (Fin 4)) : ‖quatMul x y‖ = ‖x‖ * ‖y‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
    ← Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  congr 1
  rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]
  simp [quatMul, Real.norm_eq_abs, sq_abs]
  ring

theorem continuous_quatMul :
    Continuous
      (fun p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) => quatMul p.1 p.2) := by
  have hx : ∀ i : Fin 4,
      Continuous (fun p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) => p.1 i) :=
    fun i => (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i).comp continuous_fst
  have hy : ∀ i : Fin 4,
      Continuous (fun p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) => p.2 i) :=
    fun i => (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i).comp continuous_snd
  unfold quatMul
  refine (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 4 => ℝ)).comp
    (continuous_pi fun i => ?_)
  fin_cases i
  · exact ((((hx 0).mul (hy 0)).sub ((hx 1).mul (hy 1))).sub
      ((hx 2).mul (hy 2))).sub ((hx 3).mul (hy 3))
  · exact ((((hx 0).mul (hy 1)).add ((hx 1).mul (hy 0))).add
      ((hx 2).mul (hy 3))).sub ((hx 3).mul (hy 2))
  · exact ((((hx 0).mul (hy 2)).sub ((hx 1).mul (hy 3))).add
      ((hx 2).mul (hy 0))).add ((hx 3).mul (hy 1))
  · exact ((((hx 0).mul (hy 3)).add ((hx 1).mul (hy 2))).sub
      ((hx 2).mul (hy 1))).add ((hx 3).mul (hy 0))

theorem toR4_one : toR4 1 = quatOne := by
  have h1 : (1 : SpecialUnitaryGroup 2).val = 1 := rfl
  ext i
  fin_cases i <;> simp [toR4, quatOne, h1]

theorem toR4_inv (A : SpecialUnitaryGroup 2) : toR4 A⁻¹ = quatConj (toR4 A) := by
  have hinv : (A⁻¹).val = A.valᴴ := rfl
  obtain ⟨_, h10⟩ := entries_of_mem A
  ext i
  fin_cases i <;> simp [toR4, quatConj, hinv, Matrix.conjTranspose_apply, h10]

theorem toR4_mul (A B : SpecialUnitaryGroup 2) :
    toR4 (A * B) = quatMul (toR4 A) (toR4 B) := by
  have hmul : (A * B).val = A.val * B.val := rfl
  obtain ⟨hb11, hb10⟩ := entries_of_mem B
  ext i
  fin_cases i <;>
    simp [toR4, quatMul, hmul, Matrix.mul_apply, Fin.sum_univ_two, hb11, hb10] <;>
    ring

instance instGroupS3 : Group S3 where
  mul x y := ⟨quatMul x.val y.val, by
    rw [mem_sphere_zero_iff_norm, norm_quatMul,
      mem_sphere_zero_iff_norm.mp x.2, mem_sphere_zero_iff_norm.mp y.2, mul_one]⟩
  one := ⟨quatOne, mem_sphere_zero_iff_norm.mpr norm_quatOne⟩
  inv x := ⟨quatConj x.val, by
    rw [mem_sphere_zero_iff_norm, norm_quatConj, mem_sphere_zero_iff_norm.mp x.2]⟩
  mul_assoc x y z := Subtype.ext (quatMul_assoc x.val y.val z.val)
  one_mul x := Subtype.ext (quatOne_quatMul x.val)
  mul_one x := Subtype.ext (quatMul_quatOne x.val)
  inv_mul_cancel x := by
    apply Subtype.ext
    change quatMul (quatConj x.val) x.val = quatOne
    have hx : x.val 0 ^ 2 + x.val 1 ^ 2 + x.val 2 ^ 2 + x.val 3 ^ 2 = 1 := by
      have hnorm := mem_sphere_zero_iff_norm.mp x.2
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four] at hnorm
      simpa [Real.norm_eq_abs, sq_abs] using hnorm
    rw [quatConj_quatMul_self, hx]
    rfl

instance instContinuousMulS3 : ContinuousMul S3 where
  continuous_mul :=
    Continuous.subtype_mk
      (continuous_quatMul.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))) _

instance instContinuousInvS3 : ContinuousInv S3 where
  continuous_inv :=
    Continuous.subtype_mk (continuous_quatConj.comp continuous_subtype_val) _

instance instIsTopologicalGroupS3 : IsTopologicalGroup S3 := {}

theorem toSphere_one : toSphere 1 = 1 :=
  Subtype.ext toR4_one

theorem toSphere_inv (A : SpecialUnitaryGroup 2) : toSphere A⁻¹ = (toSphere A)⁻¹ :=
  Subtype.ext (toR4_inv A)

theorem toSphere_mul (A B : SpecialUnitaryGroup 2) :
    toSphere (A * B) = toSphere A * toSphere B :=
  Subtype.ext (toR4_mul A B)

def mulEquivSphere : SpecialUnitaryGroup 2 ≃* S3 :=
  { equivSphere with
    map_mul' := toSphere_mul }

example : (homeomorphSphere (1 : SpecialUnitaryGroup 2)).val = WithLp.toLp 2 ![1, 0, 0, 0] :=
  toR4_one

def negOne : SpecialUnitaryGroup 2 :=
  ⟨-1, by
    constructor
    · rw [Matrix.conjTranspose_neg, Matrix.conjTranspose_one, neg_mul_neg, one_mul]
    · rw [Matrix.det_neg, Matrix.det_one, Fintype.card_fin]
      norm_num⟩

theorem toR4_negOne : toR4 negOne = WithLp.toLp 2 ![-1, 0, 0, 0] := by
  ext i
  fin_cases i <;> simp [toR4, negOne]

theorem negOne_ne_one : negOne ≠ (1 : SpecialUnitaryGroup 2) := by
  intro h
  have h' : (negOne.val 0 0) = ((1 : SpecialUnitaryGroup 2).val 0 0) := by rw [h]
  have h2 : (negOne.val 0 0) = -1 := by simp [negOne]
  have h3 : ((1 : SpecialUnitaryGroup 2).val 0 0) = 1 := by
    change ((1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0) = 1
    simp
  rw [h2, h3] at h'
  norm_num at h'

def pauliI : SpecialUnitaryGroup 2 :=
  ⟨!![Complex.I, 0; 0, -Complex.I], by
    constructor
    · ext r c
      fin_cases r <;> fin_cases c <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
    · simp [Matrix.det_fin_two_of]⟩

def pauliJ : SpecialUnitaryGroup 2 :=
  ⟨!![(0 : ℂ), 1; -1, 0], by
    constructor
    · ext r c
      fin_cases r <;> fin_cases c <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
    · simp [Matrix.det_fin_two_of]⟩

theorem toR4_pauliI : toR4 pauliI = WithLp.toLp 2 ![0, 1, 0, 0] := by
  ext i
  fin_cases i <;> simp [toR4, pauliI]

theorem toR4_pauliJ : toR4 pauliJ = WithLp.toLp 2 ![0, 0, 1, 0] := by
  ext i
  fin_cases i <;> simp [toR4, pauliJ]

theorem pauliI_mul_pauliJ_ne_pauliJ_mul_pauliI :
    pauliI * pauliJ ≠ pauliJ * pauliI := by
  intro h
  have h01 : (toR4 (pauliI * pauliJ)) 3 = (toR4 (pauliJ * pauliI)) 3 := by rw [h]
  rw [toR4_mul, toR4_mul] at h01
  simp [quatMul, toR4, pauliI, pauliJ] at h01
  norm_num at h01

abbrev S2 : Type := SphereCover.Sphere (EuclideanSpace ℝ (Fin 3))

def hopfR4 (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2,
      2 * (x 0 * x 3 + x 1 * x 2),
      2 * (x 1 * x 3 - x 0 * x 2)]

theorem quatMul_toR4_pauliI_quatConj (x : EuclideanSpace ℝ (Fin 4)) :
    quatMul (quatMul x (toR4 pauliI)) (quatConj x) =
      WithLp.toLp 2 ![0, hopfR4 x 0, hopfR4 x 1, hopfR4 x 2] := by
  ext i
  fin_cases i <;> simp [quatMul, quatConj, toR4, pauliI, hopfR4] <;> ring

theorem sq_sum_hopfR4 (x : EuclideanSpace ℝ (Fin 4)) :
    hopfR4 x 0 ^ 2 + hopfR4 x 1 ^ 2 + hopfR4 x 2 ^ 2 =
      (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) ^ 2 := by
  simp [hopfR4]
  ring

theorem norm_hopfR4 (x : EuclideanSpace ℝ (Fin 4)) : ‖hopfR4 x‖ = ‖x‖ ^ 2 := by
  have hnonneg : 0 ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by positivity
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_four]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [sq_sum_hopfR4, Real.sqrt_sq hnonneg, Real.sq_sqrt hnonneg]

theorem norm_hopfR4_of_norm_eq_one (x : EuclideanSpace ℝ (Fin 4)) (hx : ‖x‖ = 1) :
    ‖hopfR4 x‖ = 1 := by
  rw [norm_hopfR4, hx, one_pow]

theorem norm_hopfR4_toR4 (A : SpecialUnitaryGroup 2) : ‖hopfR4 (toR4 A)‖ = 1 :=
  norm_hopfR4_of_norm_eq_one (toR4 A) (norm_toR4 A)

theorem continuous_hopfR4 : Continuous hopfR4 := by
  have hx : ∀ i : Fin 4, Continuous (fun x : EuclideanSpace ℝ (Fin 4) => x i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i
  unfold hopfR4
  refine (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 3 => ℝ)).comp
    (continuous_pi fun i => ?_)
  fin_cases i
  · exact ((((hx 0).pow 2).add ((hx 1).pow 2)).sub ((hx 2).pow 2)).sub ((hx 3).pow 2)
  · exact continuous_const.mul (((hx 0).mul (hx 3)).add ((hx 1).mul (hx 2)))
  · exact continuous_const.mul (((hx 1).mul (hx 3)).sub ((hx 0).mul (hx 2)))

def hopfS3 (x : S3) : S2 :=
  ⟨hopfR4 x.val,
    mem_sphere_zero_iff_norm.mpr
      (norm_hopfR4_of_norm_eq_one x.val (mem_sphere_zero_iff_norm.mp x.2))⟩

theorem continuous_hopfS3 : Continuous hopfS3 :=
  (continuous_hopfR4.comp continuous_subtype_val).subtype_mk _

def hopfSU2 (A : SpecialUnitaryGroup 2) : S2 :=
  hopfS3 (toSphere A)

theorem continuous_hopfSU2 : Continuous hopfSU2 :=
  continuous_hopfS3.comp continuous_toSphere

theorem hopfSU2_val (A : SpecialUnitaryGroup 2) : (hopfSU2 A).val = hopfR4 (toR4 A) :=
  rfl

set_option linter.flexible false in
def u1Subgroup (θ : ℝ) : SpecialUnitaryGroup 2 :=
  ⟨!![(⟨Real.cos θ, Real.sin θ⟩ : ℂ), 0; 0, ⟨Real.cos θ, -Real.sin θ⟩], by
    have hcs := Real.cos_sq_add_sin_sq θ
    constructor
    · ext r c
      fin_cases r <;> fin_cases c <;>
        (apply Complex.ext <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] <;>
          first | ring1 | linear_combination hcs)
    · apply Complex.ext <;>
        simp [Matrix.det_fin_two_of] <;>
        first | ring1 | linear_combination hcs⟩

theorem toR4_u1Subgroup (θ : ℝ) :
    toR4 (u1Subgroup θ) = WithLp.toLp 2 ![Real.cos θ, Real.sin θ, 0, 0] := by
  ext i
  fin_cases i <;> simp [toR4, u1Subgroup]

theorem u1Subgroup_zero : u1Subgroup 0 = 1 := by
  apply toR4_injective
  ext i
  fin_cases i <;> simp [toR4_u1Subgroup, toR4_one, quatOne]

theorem u1Subgroup_pi_div_two : u1Subgroup (Real.pi / 2) = pauliI := by
  apply toR4_injective
  ext i
  fin_cases i <;> simp [toR4_u1Subgroup, toR4_pauliI]

theorem u1Subgroup_pi : u1Subgroup Real.pi = negOne := by
  apply toR4_injective
  ext i
  fin_cases i <;> simp [toR4_u1Subgroup, toR4_negOne]

theorem u1Subgroup_add (θ φ : ℝ) :
    u1Subgroup (θ + φ) = u1Subgroup θ * u1Subgroup φ := by
  apply toR4_injective
  rw [toR4_mul]
  ext i
  fin_cases i
  · simp [toR4_u1Subgroup, quatMul, Real.cos_add]
  · simp [toR4_u1Subgroup, quatMul, Real.sin_add]
    ring
  · simp [toR4_u1Subgroup, quatMul]
  · simp [toR4_u1Subgroup, quatMul]

theorem u1Subgroup_neg (θ : ℝ) : u1Subgroup (-θ) = (u1Subgroup θ)⁻¹ := by
  apply toR4_injective
  rw [toR4_inv]
  ext i
  fin_cases i <;> simp [toR4_u1Subgroup, quatConj, Real.cos_neg, Real.sin_neg]

theorem continuous_u1Subgroup : Continuous u1Subgroup := by
  have hR4 : Continuous (fun θ : ℝ => toR4 (u1Subgroup θ)) := by
    simp only [toR4_u1Subgroup]
    refine (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 4 => ℝ)).comp
      (continuous_pi fun i => ?_)
    fin_cases i
    · exact Real.continuous_cos
    · exact Real.continuous_sin
    · exact continuous_const
    · exact continuous_const
  have hS3 : Continuous (fun θ : ℝ => toSphere (u1Subgroup θ)) :=
    hR4.subtype_mk _
  have heq : u1Subgroup = fun θ : ℝ => homeomorphSphere.symm (toSphere (u1Subgroup θ)) := by
    ext θ : 1
    exact (homeomorphSphere.symm_apply_apply (u1Subgroup θ)).symm
  rw [heq]
  exact homeomorphSphere.continuous_symm.comp hS3

theorem u1Subgroup_comm_pauliI (θ : ℝ) :
    u1Subgroup θ * pauliI = pauliI * u1Subgroup θ := by
  apply toR4_injective
  rw [toR4_mul, toR4_mul]
  ext i
  fin_cases i <;> simp [toR4_u1Subgroup, toR4_pauliI, quatMul]

theorem hopfR4_quatMul_toR4_u1Subgroup (x : EuclideanSpace ℝ (Fin 4)) (θ : ℝ) :
    hopfR4 (quatMul x (toR4 (u1Subgroup θ))) = hopfR4 x := by
  have hcs := Real.cos_sq_add_sin_sq θ
  ext i
  fin_cases i
  · simp [hopfR4, quatMul, toR4_u1Subgroup]
    linear_combination (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 - x.ofLp 2 ^ 2 - x.ofLp 3 ^ 2) * hcs
  · simp [hopfR4, quatMul, toR4_u1Subgroup]
    linear_combination (x.ofLp 0 * x.ofLp 3 + x.ofLp 1 * x.ofLp 2) * hcs
  · simp [hopfR4, quatMul, toR4_u1Subgroup]
    linear_combination (x.ofLp 1 * x.ofLp 3 - x.ofLp 0 * x.ofLp 2) * hcs

theorem hopfS3_mul_toSphere_u1Subgroup (x : S3) (θ : ℝ) :
    hopfS3 (x * toSphere (u1Subgroup θ)) = hopfS3 x :=
  Subtype.ext (hopfR4_quatMul_toR4_u1Subgroup x.val θ)

theorem hopfSU2_mul_u1Subgroup (A : SpecialUnitaryGroup 2) (θ : ℝ) :
    hopfSU2 (A * u1Subgroup θ) = hopfSU2 A := by
  apply Subtype.ext
  rw [hopfSU2_val, hopfSU2_val, toR4_mul]
  exact hopfR4_quatMul_toR4_u1Subgroup (toR4 A) θ

theorem hopfSU2_one : (hopfSU2 1).val = WithLp.toLp 2 ![1, 0, 0] := by
  ext i
  fin_cases i <;> simp [hopfSU2_val, toR4_one, quatOne, hopfR4]

theorem hopfSU2_negOne : (hopfSU2 negOne).val = WithLp.toLp 2 ![1, 0, 0] := by
  ext i
  fin_cases i <;> simp [hopfSU2_val, toR4_negOne, hopfR4]

theorem hopfSU2_pauliI : (hopfSU2 pauliI).val = WithLp.toLp 2 ![1, 0, 0] := by
  ext i
  fin_cases i <;> simp [hopfSU2_val, toR4_pauliI, hopfR4]

theorem hopfSU2_pauliJ : (hopfSU2 pauliJ).val = WithLp.toLp 2 ![-1, 0, 0] := by
  ext i
  fin_cases i <;> simp [hopfSU2_val, toR4_pauliJ, hopfR4]

theorem hopfSU2_one_ne_hopfSU2_pauliJ : hopfSU2 1 ≠ hopfSU2 pauliJ := by
  intro h
  have h0 : (hopfSU2 1).val 0 = (hopfSU2 pauliJ).val 0 := by rw [h]
  rw [hopfSU2_one, hopfSU2_pauliJ] at h0
  simp at h0
  norm_num at h0

theorem hopfR4_quatMul_toR4_pauliI (x : EuclideanSpace ℝ (Fin 4)) :
    hopfR4 (quatMul x (toR4 pauliI)) = hopfR4 x := by
  ext i
  fin_cases i <;> simp [hopfR4, quatMul, toR4_pauliI] <;> ring

theorem hopfR4_toR4_pauliI_quatMul (x : EuclideanSpace ℝ (Fin 4)) :
    hopfR4 (quatMul (toR4 pauliI) x) =
      WithLp.toLp 2 ![hopfR4 x 0, -hopfR4 x 1, -hopfR4 x 2] := by
  ext i
  fin_cases i <;> simp [hopfR4, quatMul, toR4_pauliI] <;> ring

theorem hopfR4_toR4_pauliJ_quatMul (x : EuclideanSpace ℝ (Fin 4)) :
    hopfR4 (quatMul (toR4 pauliJ) x) =
      WithLp.toLp 2 ![-hopfR4 x 0, hopfR4 x 1, -hopfR4 x 2] := by
  ext i
  fin_cases i <;> simp [hopfR4, quatMul, toR4_pauliJ] <;> ring

def pythagoreanSU2 : SpecialUnitaryGroup 2 :=
  ⟨!![(3 / 5 : ℂ), (4 / 5 : ℂ); (-4 / 5 : ℂ), (3 / 5 : ℂ)], by
    constructor
    · ext r c
      fin_cases r <;> fin_cases c <;>
        (simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, map_ofNat];
          norm_num)
    · simp [Matrix.det_fin_two_of]
      norm_num⟩

theorem toR4_pythagoreanSU2 :
    toR4 pythagoreanSU2 = WithLp.toLp 2 ![3 / 5, 0, 4 / 5, 0] := by
  ext i
  fin_cases i <;> simp [toR4, pythagoreanSU2]

theorem hopfSU2_pythagoreanSU2 :
    (hopfSU2 pythagoreanSU2).val = WithLp.toLp 2 ![-7 / 25, 0, -24 / 25] := by
  ext i
  fin_cases i <;> simp [hopfSU2_val, toR4_pythagoreanSU2, hopfR4] <;> norm_num

theorem hopfSU2_pauliI_mul_pythagoreanSU2_ne_mul_pauliI :
    hopfSU2 (pauliI * pythagoreanSU2) ≠ hopfSU2 (pythagoreanSU2 * pauliI) := by
  intro h
  have h2 :
      (hopfSU2 (pauliI * pythagoreanSU2)).val 2 =
        (hopfSU2 (pythagoreanSU2 * pauliI)).val 2 := by
    rw [h]
  rw [hopfSU2_val, hopfSU2_val, toR4_mul, toR4_mul,
    hopfR4_toR4_pauliI_quatMul, hopfR4_quatMul_toR4_pauliI] at h2
  simp [toR4_pythagoreanSU2, hopfR4] at h2
  norm_num at h2

theorem exists_hopfSU2_left_u1Subgroup_ne :
    ∃ (A : SpecialUnitaryGroup 2) (θ : ℝ),
      hopfSU2 (u1Subgroup θ * A) ≠ hopfSU2 A ∧
        hopfSU2 (A * u1Subgroup θ) = hopfSU2 A := by
  refine ⟨pythagoreanSU2, Real.pi / 2, ?_, hopfSU2_mul_u1Subgroup pythagoreanSU2 (Real.pi / 2)⟩
  rw [u1Subgroup_pi_div_two]
  intro h
  apply hopfSU2_pauliI_mul_pythagoreanSU2_ne_mul_pauliI
  rw [h, ← u1Subgroup_pi_div_two, hopfSU2_mul_u1Subgroup]

theorem quatConj_quatOne : quatConj quatOne = quatOne := by
  ext i
  fin_cases i <;> simp [quatConj, quatOne]

theorem quatConj_neg (x : EuclideanSpace ℝ (Fin 4)) : quatConj (-x) = -quatConj x := by
  ext i
  fin_cases i <;> simp [quatConj]

theorem quatConj_add (x y : EuclideanSpace ℝ (Fin 4)) :
    quatConj (x + y) = quatConj x + quatConj y := by
  ext i
  fin_cases i <;> simp [quatConj] <;> ring

theorem quatConj_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    quatConj (c • x) = c • quatConj x := by
  ext i
  fin_cases i <;> simp [quatConj]

theorem quatConj_quatMul (x y : EuclideanSpace ℝ (Fin 4)) :
    quatConj (quatMul x y) = quatMul (quatConj y) (quatConj x) := by
  ext i
  fin_cases i <;> simp [quatConj, quatMul] <;> ring

theorem quatMul_neg_left (x y : EuclideanSpace ℝ (Fin 4)) :
    quatMul (-x) y = -quatMul x y := by
  ext i
  fin_cases i <;> simp [quatMul] <;> ring

theorem quatMul_neg_right (x y : EuclideanSpace ℝ (Fin 4)) :
    quatMul x (-y) = -quatMul x y := by
  ext i
  fin_cases i <;> simp [quatMul] <;> ring

theorem neg_quatMul_neg (x y : EuclideanSpace ℝ (Fin 4)) :
    quatMul (-x) (-y) = quatMul x y := by
  rw [quatMul_neg_left, quatMul_neg_right, neg_neg]

theorem smul_quatMul (c : ℝ) (x y : EuclideanSpace ℝ (Fin 4)) :
    quatMul (c • x) y = c • quatMul x y := by
  ext i
  fin_cases i <;> simp [quatMul] <;> ring

theorem quatMul_smul (c : ℝ) (x y : EuclideanSpace ℝ (Fin 4)) :
    quatMul x (c • y) = c • quatMul x y := by
  ext i
  fin_cases i <;> simp [quatMul] <;> ring

theorem norm_sq_eq_sum_sq (x : EuclideanSpace ℝ (Fin 4)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  have hnonneg : 0 ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by positivity
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_four]
  simp only [Real.norm_eq_abs, sq_abs]
  exact Real.sq_sqrt hnonneg

theorem quatConj_quatMul_self_eq_norm_sq_smul_quatOne (x : EuclideanSpace ℝ (Fin 4)) :
    quatMul (quatConj x) x = (‖x‖ ^ 2) • quatOne := by
  rw [quatConj_quatMul_self, norm_sq_eq_sum_sq]
  ext i
  fin_cases i <;> simp [quatOne]

theorem quatMul_quatConj_self_eq_norm_sq_smul_quatOne (x : EuclideanSpace ℝ (Fin 4)) :
    quatMul x (quatConj x) = (‖x‖ ^ 2) • quatOne := by
  rw [quatMul_quatConj_self, norm_sq_eq_sum_sq]
  ext i
  fin_cases i <;> simp [quatOne]

def pureImagQuat (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![0, v 0, v 1, v 2]

theorem pureImagQuat_zero_coord (v : EuclideanSpace ℝ (Fin 3)) :
    pureImagQuat v 0 = 0 :=
  rfl

theorem quatConj_pureImagQuat (v : EuclideanSpace ℝ (Fin 3)) :
    quatConj (pureImagQuat v) = -pureImagQuat v := by
  ext i
  fin_cases i <;> simp [quatConj, pureImagQuat]

theorem norm_pureImagQuat (v : EuclideanSpace ℝ (Fin 3)) :
    ‖pureImagQuat v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_four, Fin.sum_univ_three]
  simp [pureImagQuat]

theorem pureImagQuat_injective : Function.Injective pureImagQuat := by
  intro u v h
  ext j
  fin_cases j
  · exact congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w 1) h
  · exact congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w 2) h
  · exact congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w 3) h

theorem pureImagQuat_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    pureImagQuat (c • v) = c • pureImagQuat v := by
  ext i
  fin_cases i <;> simp [pureImagQuat]

theorem pureImagQuat_pauliI :
    pureImagQuat (WithLp.toLp 2 ![1, 0, 0]) = toR4 pauliI := by
  ext i
  fin_cases i <;> simp [pureImagQuat, toR4_pauliI]

theorem pureImagQuat_pauliJ :
    pureImagQuat (WithLp.toLp 2 ![0, 1, 0]) = toR4 pauliJ := by
  ext i
  fin_cases i <;> simp [pureImagQuat, toR4_pauliJ]

def quatAdjointR3 (x : EuclideanSpace ℝ (Fin 4)) (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  let w := quatMul (quatMul x (pureImagQuat v)) (quatConj x)
  WithLp.toLp 2 ![w 1, w 2, w 3]

theorem quatMul_pureImagQuat_quatConj (x : EuclideanSpace ℝ (Fin 4))
    (v : EuclideanSpace ℝ (Fin 3)) :
    quatMul (quatMul x (pureImagQuat v)) (quatConj x) =
      pureImagQuat (quatAdjointR3 x v) := by
  ext i
  fin_cases i <;> simp [quatAdjointR3, pureImagQuat, quatMul, quatConj]
  ring

theorem quatAdjointR3_pauliI (x : EuclideanSpace ℝ (Fin 4)) :
    quatAdjointR3 x (WithLp.toLp 2 ![1, 0, 0]) = hopfR4 x := by
  apply pureImagQuat_injective
  rw [← quatMul_pureImagQuat_quatConj, pureImagQuat_pauliI, quatMul_toR4_pauliI_quatConj]
  ext i
  fin_cases i <;> rfl

theorem quatAdjointR3_quatOne (v : EuclideanSpace ℝ (Fin 3)) :
    quatAdjointR3 quatOne v = v := by
  apply pureImagQuat_injective
  rw [← quatMul_pureImagQuat_quatConj, quatConj_quatOne, quatOne_quatMul, quatMul_quatOne]

theorem quatAdjointR3_neg (x : EuclideanSpace ℝ (Fin 4)) (v : EuclideanSpace ℝ (Fin 3)) :
    quatAdjointR3 (-x) v = quatAdjointR3 x v := by
  apply pureImagQuat_injective
  rw [← quatMul_pureImagQuat_quatConj, ← quatMul_pureImagQuat_quatConj,
    quatConj_neg, quatMul_neg_left, neg_quatMul_neg]

theorem quatAdjointR3_smul_left (c : ℝ) (x : EuclideanSpace ℝ (Fin 4))
    (v : EuclideanSpace ℝ (Fin 3)) :
    quatAdjointR3 (c • x) v = (c ^ 2) • quatAdjointR3 x v := by
  apply pureImagQuat_injective
  rw [pureImagQuat_smul, ← quatMul_pureImagQuat_quatConj, ← quatMul_pureImagQuat_quatConj,
    quatConj_smul, smul_quatMul, smul_quatMul, quatMul_smul, smul_smul, sq]

theorem quatAdjointR3_smul_right (x : EuclideanSpace ℝ (Fin 4)) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    quatAdjointR3 x (c • v) = c • quatAdjointR3 x v := by
  apply pureImagQuat_injective
  rw [pureImagQuat_smul, ← quatMul_pureImagQuat_quatConj, ← quatMul_pureImagQuat_quatConj,
    pureImagQuat_smul, quatMul_smul, smul_quatMul]

theorem quatAdjointR3_quatMul (x y : EuclideanSpace ℝ (Fin 4))
    (v : EuclideanSpace ℝ (Fin 3)) :
    quatAdjointR3 (quatMul x y) v = quatAdjointR3 x (quatAdjointR3 y v) := by
  apply pureImagQuat_injective
  rw [← quatMul_pureImagQuat_quatConj, ← quatMul_pureImagQuat_quatConj,
    ← quatMul_pureImagQuat_quatConj, quatConj_quatMul]
  simp only [quatMul_assoc]

theorem hopfR4_quatMul (x y : EuclideanSpace ℝ (Fin 4)) :
    hopfR4 (quatMul x y) = quatAdjointR3 x (hopfR4 y) := by
  rw [← quatAdjointR3_pauliI (quatMul x y), ← quatAdjointR3_pauliI y, quatAdjointR3_quatMul]

theorem norm_quatAdjointR3 (x : EuclideanSpace ℝ (Fin 4))
    (v : EuclideanSpace ℝ (Fin 3)) :
    ‖quatAdjointR3 x v‖ = ‖x‖ ^ 2 * ‖v‖ := by
  rw [← norm_pureImagQuat (quatAdjointR3 x v), ← quatMul_pureImagQuat_quatConj,
    norm_quatMul, norm_quatMul, norm_pureImagQuat, norm_quatConj]
  ring

theorem norm_quatAdjointR3_of_norm_eq_one (x : EuclideanSpace ℝ (Fin 4)) (hx : ‖x‖ = 1)
    (v : EuclideanSpace ℝ (Fin 3)) :
    ‖quatAdjointR3 x v‖ = ‖v‖ := by
  rw [norm_quatAdjointR3, hx, one_pow, one_mul]

theorem quatAdjointR3_quatConj_self (x : EuclideanSpace ℝ (Fin 4))
    (v : EuclideanSpace ℝ (Fin 3)) :
    quatAdjointR3 (quatConj x) (quatAdjointR3 x v) = (‖x‖ ^ 4) • v := by
  rw [← quatAdjointR3_quatMul, quatConj_quatMul_self_eq_norm_sq_smul_quatOne,
    quatAdjointR3_smul_left, quatAdjointR3_quatOne, ← pow_mul]

theorem quatAdjointR3_quatConj_self_of_norm_eq_one (x : EuclideanSpace ℝ (Fin 4))
    (hx : ‖x‖ = 1) (v : EuclideanSpace ℝ (Fin 3)) :
    quatAdjointR3 (quatConj x) (quatAdjointR3 x v) = v := by
  rw [quatAdjointR3_quatConj_self, hx, one_pow, one_smul]

theorem quatAdjointR3_two_quatOne_ne_self :
    quatAdjointR3 ((2 : ℝ) • quatOne) (WithLp.toLp 2 ![1, 0, 0]) ≠
      WithLp.toLp 2 ![1, 0, 0] := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  rw [quatAdjointR3_smul_left, quatAdjointR3_quatOne] at h0
  simp at h0
  norm_num at h0

def s3AdjointS2 (q : S3) (p : S2) : S2 :=
  ⟨quatAdjointR3 q.val p.val, by
    rw [mem_sphere_zero_iff_norm,
      norm_quatAdjointR3_of_norm_eq_one q.val (mem_sphere_zero_iff_norm.mp q.2),
      mem_sphere_zero_iff_norm.mp p.2]⟩

theorem s3AdjointS2_val (q : S3) (p : S2) :
    (s3AdjointS2 q p).val = quatAdjointR3 q.val p.val :=
  rfl

theorem s3AdjointS2_one (p : S2) : s3AdjointS2 1 p = p := by
  apply Subtype.ext
  exact quatAdjointR3_quatOne p.val

theorem s3AdjointS2_mul (q₁ q₂ : S3) (p : S2) :
    s3AdjointS2 (q₁ * q₂) p = s3AdjointS2 q₁ (s3AdjointS2 q₂ p) := by
  apply Subtype.ext
  exact quatAdjointR3_quatMul q₁.val q₂.val p.val

theorem s3AdjointS2_inv_self (q : S3) (p : S2) :
    s3AdjointS2 q⁻¹ (s3AdjointS2 q p) = p := by
  rw [← s3AdjointS2_mul, inv_mul_cancel, s3AdjointS2_one]

theorem hopfS3_mul (q₁ q₂ : S3) :
    hopfS3 (q₁ * q₂) = s3AdjointS2 q₁ (hopfS3 q₂) := by
  apply Subtype.ext
  exact hopfR4_quatMul q₁.val q₂.val

def su2AdjointS2 (A : SpecialUnitaryGroup 2) (p : S2) : S2 :=
  s3AdjointS2 (toSphere A) p

theorem su2AdjointS2_val (A : SpecialUnitaryGroup 2) (p : S2) :
    (su2AdjointS2 A p).val = quatAdjointR3 (toR4 A) p.val :=
  rfl

theorem su2AdjointS2_one (p : S2) : su2AdjointS2 1 p = p := by
  unfold su2AdjointS2
  rw [toSphere_one, s3AdjointS2_one]

theorem su2AdjointS2_negOne (p : S2) : su2AdjointS2 negOne p = p := by
  apply Subtype.ext
  change quatAdjointR3 (toR4 negOne) p.val = p.val
  have hneg : toR4 negOne = -quatOne := by
    ext i
    fin_cases i <;> simp [toR4_negOne, quatOne]
  rw [hneg, quatAdjointR3_neg, quatAdjointR3_quatOne]

theorem su2AdjointS2_mul (A B : SpecialUnitaryGroup 2) (p : S2) :
    su2AdjointS2 (A * B) p = su2AdjointS2 A (su2AdjointS2 B p) := by
  unfold su2AdjointS2
  rw [toSphere_mul, s3AdjointS2_mul]

theorem su2AdjointS2_inv_self (A : SpecialUnitaryGroup 2) (p : S2) :
    su2AdjointS2 A⁻¹ (su2AdjointS2 A p) = p := by
  rw [← su2AdjointS2_mul, inv_mul_cancel, su2AdjointS2_one]

theorem su2AdjointS2_self_inv (A : SpecialUnitaryGroup 2) (p : S2) :
    su2AdjointS2 A (su2AdjointS2 A⁻¹ p) = p := by
  rw [← su2AdjointS2_mul, mul_inv_cancel, su2AdjointS2_one]

theorem hopfSU2_mul (A B : SpecialUnitaryGroup 2) :
    hopfSU2 (A * B) = su2AdjointS2 A (hopfSU2 B) := by
  unfold hopfSU2 su2AdjointS2
  rw [toSphere_mul, hopfS3_mul]

theorem hopfSU2_eq_su2AdjointS2_one (A : SpecialUnitaryGroup 2) :
    hopfSU2 A = su2AdjointS2 A (hopfSU2 1) := by
  simpa using hopfSU2_mul A 1

theorem su2AdjointS2_u1Subgroup_hopfSU2_one (θ : ℝ) :
    su2AdjointS2 (u1Subgroup θ) (hopfSU2 1) = hopfSU2 1 := by
  rw [← hopfSU2_mul, mul_one, ← one_mul (u1Subgroup θ), hopfSU2_mul_u1Subgroup]

theorem quatMul_zero_left (x : EuclideanSpace ℝ (Fin 4)) : quatMul 0 x = 0 := by
  ext i
  fin_cases i <;> simp [quatMul]

theorem quatMul_zero_right (x : EuclideanSpace ℝ (Fin 4)) : quatMul x 0 = 0 := by
  ext i
  fin_cases i <;> simp [quatMul]

theorem quatMul_add_left (x y z : EuclideanSpace ℝ (Fin 4)) :
    quatMul (x + y) z = quatMul x z + quatMul y z := by
  ext i
  fin_cases i <;> simp [quatMul] <;> ring

theorem quatMul_add_right (x y z : EuclideanSpace ℝ (Fin 4)) :
    quatMul x (y + z) = quatMul x y + quatMul x z := by
  ext i
  fin_cases i <;> simp [quatMul] <;> ring

theorem pureImagQuat_zero : pureImagQuat 0 = 0 := by
  ext i
  fin_cases i <;> simp [pureImagQuat]

theorem pureImagQuat_add (u v : EuclideanSpace ℝ (Fin 3)) :
    pureImagQuat (u + v) = pureImagQuat u + pureImagQuat v := by
  ext i
  fin_cases i <;> simp [pureImagQuat]

theorem pureImagQuat_neg (v : EuclideanSpace ℝ (Fin 3)) :
    pureImagQuat (-v) = -pureImagQuat v := by
  ext i
  fin_cases i <;> simp [pureImagQuat]

theorem pureImagQuat_sub (u v : EuclideanSpace ℝ (Fin 3)) :
    pureImagQuat (u - v) = pureImagQuat u - pureImagQuat v := by
  ext i
  fin_cases i <;> simp [pureImagQuat]

theorem quatAdjointR3_zero_right (x : EuclideanSpace ℝ (Fin 4)) :
    quatAdjointR3 x 0 = 0 := by
  simpa using quatAdjointR3_smul_right x 0 0

theorem quatAdjointR3_add_right (x : EuclideanSpace ℝ (Fin 4))
    (u v : EuclideanSpace ℝ (Fin 3)) :
    quatAdjointR3 x (u + v) = quatAdjointR3 x u + quatAdjointR3 x v := by
  apply pureImagQuat_injective
  rw [pureImagQuat_add, ← quatMul_pureImagQuat_quatConj, ← quatMul_pureImagQuat_quatConj,
    ← quatMul_pureImagQuat_quatConj, pureImagQuat_add, quatMul_add_right, quatMul_add_left]

theorem quatAdjointR3_neg_right (x : EuclideanSpace ℝ (Fin 4))
    (v : EuclideanSpace ℝ (Fin 3)) :
    quatAdjointR3 x (-v) = -quatAdjointR3 x v := by
  simpa using quatAdjointR3_smul_right x (-1 : ℝ) v

theorem quatAdjointR3_sub_right (x : EuclideanSpace ℝ (Fin 4))
    (u v : EuclideanSpace ℝ (Fin 3)) :
    quatAdjointR3 x (u - v) = quatAdjointR3 x u - quatAdjointR3 x v := by
  rw [sub_eq_add_neg, quatAdjointR3_add_right, quatAdjointR3_neg_right, ← sub_eq_add_neg]

theorem quatAdjointR3_not_additive_left :
    quatAdjointR3 (quatOne + quatOne) (WithLp.toLp 2 ![1, 0, 0]) ≠
      quatAdjointR3 quatOne (WithLp.toLp 2 ![1, 0, 0]) +
        quatAdjointR3 quatOne (WithLp.toLp 2 ![1, 0, 0]) := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have htwo : quatOne + quatOne = (2 : ℝ) • quatOne := by
    ext i
    fin_cases i <;> simp [quatOne] <;> norm_num
  rw [htwo, quatAdjointR3_smul_left, quatAdjointR3_quatOne] at h0
  simp at h0
  norm_num at h0

def quatAdjointLM (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun := quatAdjointR3 x
  map_add' := quatAdjointR3_add_right x
  map_smul' c v := by simpa using quatAdjointR3_smul_right x c v

theorem quatAdjointLM_apply (x : EuclideanSpace ℝ (Fin 4)) (v : EuclideanSpace ℝ (Fin 3)) :
    quatAdjointLM x v = quatAdjointR3 x v :=
  rfl

theorem quatAdjointLM_quatOne :
    quatAdjointLM quatOne = LinearMap.id := by
  ext v i
  simp [quatAdjointLM_apply, quatAdjointR3_quatOne]

theorem quatAdjointLM_neg (x : EuclideanSpace ℝ (Fin 4)) :
    quatAdjointLM (-x) = quatAdjointLM x := by
  ext v i
  simp [quatAdjointLM_apply, quatAdjointR3_neg]

theorem quatAdjointLM_quatMul (x y : EuclideanSpace ℝ (Fin 4)) :
    quatAdjointLM (quatMul x y) = (quatAdjointLM x).comp (quatAdjointLM y) := by
  ext v i
  simp [quatAdjointLM_apply, quatAdjointR3_quatMul]

theorem inner_quatAdjointR3 (x : EuclideanSpace ℝ (Fin 4))
    (u v : EuclideanSpace ℝ (Fin 3)) :
    @inner ℝ (EuclideanSpace ℝ (Fin 3)) _ (quatAdjointR3 x u) (quatAdjointR3 x v) =
      (‖x‖ ^ 4) * @inner ℝ (EuclideanSpace ℝ (Fin 3)) _ u v := by
  have hadd : ‖quatAdjointR3 x u + quatAdjointR3 x v‖ ^ 2 =
      (‖x‖ ^ 4) * (‖u + v‖ ^ 2) := by
    rw [← quatAdjointR3_add_right, norm_quatAdjointR3]
    ring
  have hu : ‖quatAdjointR3 x u‖ ^ 2 = (‖x‖ ^ 4) * (‖u‖ ^ 2) := by
    rw [norm_quatAdjointR3]
    ring
  have hv : ‖quatAdjointR3 x v‖ ^ 2 = (‖x‖ ^ 4) * (‖v‖ ^ 2) := by
    rw [norm_quatAdjointR3]
    ring
  rw [norm_add_sq_real, norm_add_sq_real, hu, hv] at hadd
  linarith

theorem inner_quatAdjointR3_of_norm_eq_one (x : EuclideanSpace ℝ (Fin 4)) (hx : ‖x‖ = 1)
    (u v : EuclideanSpace ℝ (Fin 3)) :
    @inner ℝ (EuclideanSpace ℝ (Fin 3)) _ (quatAdjointR3 x u) (quatAdjointR3 x v) =
      @inner ℝ (EuclideanSpace ℝ (Fin 3)) _ u v := by
  rw [inner_quatAdjointR3, hx, one_pow, one_mul]

theorem inner_quatAdjointR3_toR4 (A : SpecialUnitaryGroup 2)
    (u v : EuclideanSpace ℝ (Fin 3)) :
    @inner ℝ (EuclideanSpace ℝ (Fin 3)) _ (quatAdjointR3 (toR4 A) u) (quatAdjointR3 (toR4 A) v) =
      @inner ℝ (EuclideanSpace ℝ (Fin 3)) _ u v :=
  inner_quatAdjointR3_of_norm_eq_one (toR4 A) (norm_toR4 A) u v

def quatAdjointMatrix (x : EuclideanSpace ℝ (Fin 4)) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2,
     2 * (x 1 * x 2 - x 0 * x 3),
     2 * (x 1 * x 3 + x 0 * x 2);
     2 * (x 1 * x 2 + x 0 * x 3),
     x 0 ^ 2 - x 1 ^ 2 + x 2 ^ 2 - x 3 ^ 2,
     2 * (x 2 * x 3 - x 0 * x 1);
     2 * (x 1 * x 3 - x 0 * x 2),
     2 * (x 2 * x 3 + x 0 * x 1),
     x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2 + x 3 ^ 2]

theorem quatAdjointR3_apply_eq_mulVec (x : EuclideanSpace ℝ (Fin 4))
    (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    quatAdjointR3 x v i = (quatAdjointMatrix x).mulVec (fun j => v j) i := by
  fin_cases i <;>
    simp [quatAdjointR3, quatAdjointMatrix, pureImagQuat, quatMul, quatConj,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    ring

theorem quatAdjointMatrix_col_zero (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 3) :
    quatAdjointMatrix x i 0 = hopfR4 x i := by
  fin_cases i <;> simp [quatAdjointMatrix, hopfR4] <;> ring

theorem quatAdjointMatrix_quatOne :
    quatAdjointMatrix quatOne = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quatAdjointMatrix, quatOne]

theorem quatAdjointMatrix_neg (x : EuclideanSpace ℝ (Fin 4)) :
    quatAdjointMatrix (-x) = quatAdjointMatrix x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quatAdjointMatrix] <;> ring

theorem quatAdjointMatrix_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    quatAdjointMatrix (c • x) = (c ^ 2) • quatAdjointMatrix x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quatAdjointMatrix] <;> ring

theorem quatAdjointMatrix_quatConj (x : EuclideanSpace ℝ (Fin 4)) :
    quatAdjointMatrix (quatConj x) = (quatAdjointMatrix x).transpose := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatAdjointMatrix, quatConj, Matrix.transpose_apply] <;>
    ring

theorem quatAdjointMatrix_quatMul (x y : EuclideanSpace ℝ (Fin 4)) :
    quatAdjointMatrix (quatMul x y) = quatAdjointMatrix x * quatAdjointMatrix y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatAdjointMatrix, quatMul, Matrix.mul_apply, Fin.sum_univ_three] <;>
    ring

theorem quatAdjointMatrix_mul_transpose (x : EuclideanSpace ℝ (Fin 4)) :
    quatAdjointMatrix x * (quatAdjointMatrix x).transpose =
      (‖x‖ ^ 4) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [← quatAdjointMatrix_quatConj, ← quatAdjointMatrix_quatMul,
    quatMul_quatConj_self_eq_norm_sq_smul_quatOne, quatAdjointMatrix_smul,
    quatAdjointMatrix_quatOne, ← pow_mul]

theorem transpose_mul_quatAdjointMatrix (x : EuclideanSpace ℝ (Fin 4)) :
    (quatAdjointMatrix x).transpose * quatAdjointMatrix x =
      (‖x‖ ^ 4) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [← quatAdjointMatrix_quatConj, ← quatAdjointMatrix_quatMul,
    quatConj_quatMul_self_eq_norm_sq_smul_quatOne, quatAdjointMatrix_smul,
    quatAdjointMatrix_quatOne, ← pow_mul]

theorem quatAdjointMatrix_mul_transpose_of_norm_eq_one (x : EuclideanSpace ℝ (Fin 4))
    (hx : ‖x‖ = 1) :
    quatAdjointMatrix x * (quatAdjointMatrix x).transpose = 1 := by
  rw [quatAdjointMatrix_mul_transpose, hx, one_pow, one_smul]

theorem transpose_mul_quatAdjointMatrix_of_norm_eq_one (x : EuclideanSpace ℝ (Fin 4))
    (hx : ‖x‖ = 1) :
    (quatAdjointMatrix x).transpose * quatAdjointMatrix x = 1 := by
  rw [transpose_mul_quatAdjointMatrix, hx, one_pow, one_smul]

theorem trace_quatAdjointMatrix (x : EuclideanSpace ℝ (Fin 4)) :
    Matrix.trace (quatAdjointMatrix x) = 3 * x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2 := by
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, quatAdjointMatrix]
  ring

theorem trace_quatAdjointMatrix_eq_four_mul_sq_sub_norm_sq (x : EuclideanSpace ℝ (Fin 4)) :
    Matrix.trace (quatAdjointMatrix x) = 4 * x 0 ^ 2 - ‖x‖ ^ 2 := by
  rw [trace_quatAdjointMatrix, norm_sq_eq_sum_sq]
  ring

theorem det_quatAdjointMatrix_eq_sum_sq_cube (x : EuclideanSpace ℝ (Fin 4)) :
    (quatAdjointMatrix x).det = (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) ^ 3 := by
  rw [Matrix.det_fin_three]
  simp [quatAdjointMatrix]
  ring

theorem det_quatAdjointMatrix (x : EuclideanSpace ℝ (Fin 4)) :
    (quatAdjointMatrix x).det = ‖x‖ ^ 6 := by
  have hpow : ‖x‖ ^ 6 = (‖x‖ ^ 2) ^ 3 := by ring
  rw [hpow, norm_sq_eq_sum_sq, det_quatAdjointMatrix_eq_sum_sq_cube]

theorem det_quatAdjointMatrix_of_norm_eq_one (x : EuclideanSpace ℝ (Fin 4)) (hx : ‖x‖ = 1) :
    (quatAdjointMatrix x).det = 1 := by
  rw [det_quatAdjointMatrix, hx, one_pow]

theorem det_quatAdjointMatrix_two_quatOne :
    (quatAdjointMatrix ((2 : ℝ) • quatOne)).det = 64 := by
  rw [det_quatAdjointMatrix, norm_smul, norm_quatOne, mul_one]
  norm_num

theorem det_quatAdjointMatrix_two_quatOne_ne_one :
    (quatAdjointMatrix ((2 : ℝ) • quatOne)).det ≠ 1 := by
  rw [det_quatAdjointMatrix_two_quatOne]
  norm_num

theorem quatAdjointMatrix_eq_one_iff (x : EuclideanSpace ℝ (Fin 4)) :
    quatAdjointMatrix x = 1 ↔ x = quatOne ∨ x = -quatOne := by
  constructor
  · intro h
    have h11 : x 0 ^ 2 - x 1 ^ 2 + x 2 ^ 2 - x 3 ^ 2 = 1 := by
      simpa [quatAdjointMatrix] using congrFun (congrFun h 1) 1
    have h22 : x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2 + x 3 ^ 2 = 1 := by
      simpa [quatAdjointMatrix] using congrFun (congrFun h 2) 2
    have h01 : x 1 * x 2 - x 0 * x 3 = 0 := by
      simpa [quatAdjointMatrix] using congrFun (congrFun h 0) 1
    have h10 : x 1 * x 2 + x 0 * x 3 = 0 := by
      simpa [quatAdjointMatrix] using congrFun (congrFun h 1) 0
    have h02 : x 1 * x 3 + x 0 * x 2 = 0 := by
      simpa [quatAdjointMatrix] using congrFun (congrFun h 0) 2
    have h20 : x 1 * x 3 - x 0 * x 2 = 0 := by
      simpa [quatAdjointMatrix] using congrFun (congrFun h 2) 0
    have h12 : x 2 * x 3 - x 0 * x 1 = 0 := by
      simpa [quatAdjointMatrix] using congrFun (congrFun h 1) 2
    have h21 : x 2 * x 3 + x 0 * x 1 = 0 := by
      simpa [quatAdjointMatrix] using congrFun (congrFun h 2) 1
    have hx0_sq : x 0 ^ 2 = 1 + x 1 ^ 2 := by linarith
    have hx0_ne : x 0 ≠ 0 := by
      intro hx0
      have : (0 : ℝ) ≤ x 1 ^ 2 := sq_nonneg (x 1)
      nlinarith
    have hx01 : x 0 * x 1 = 0 := by linarith
    have hx02 : x 0 * x 2 = 0 := by linarith
    have hx03 : x 0 * x 3 = 0 := by linarith
    have hx1 : x 1 = 0 := (mul_eq_zero.mp hx01).resolve_left hx0_ne
    have hx2 : x 2 = 0 := (mul_eq_zero.mp hx02).resolve_left hx0_ne
    have hx3 : x 3 = 0 := (mul_eq_zero.mp hx03).resolve_left hx0_ne
    have hx0_one : x 0 ^ 2 = 1 := by linarith [show x 1 ^ 2 = 0 by rw [hx1]; ring]
    rcases sq_eq_one_iff.mp hx0_one with hx0 | hx0
    · left
      ext i
      fin_cases i <;> simp [quatOne, hx0, hx1, hx2, hx3]
    · right
      ext i
      fin_cases i <;> simp [quatOne, hx0, hx1, hx2, hx3]
  · rintro (rfl | rfl)
    · exact quatAdjointMatrix_quatOne
    · rw [quatAdjointMatrix_neg, quatAdjointMatrix_quatOne]

theorem quatAdjointR3_eq_id_iff (x : EuclideanSpace ℝ (Fin 4)) :
    (∀ v : EuclideanSpace ℝ (Fin 3), quatAdjointR3 x v = v) ↔ x = quatOne ∨ x = -quatOne := by
  rw [← quatAdjointMatrix_eq_one_iff]
  constructor
  · intro hv
    have h0 := hv (WithLp.toLp 2 ![1, 0, 0])
    have h1 := hv (WithLp.toLp 2 ![0, 1, 0])
    have h2 := hv (WithLp.toLp 2 ![0, 0, 1])
    ext i j
    fin_cases j
    · have hi : quatAdjointR3 x (WithLp.toLp 2 ![1, 0, 0]) i =
          (WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3)) i := by rw [h0]
      rw [quatAdjointR3_apply_eq_mulVec] at hi
      fin_cases i <;> simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hi
    · have hi : quatAdjointR3 x (WithLp.toLp 2 ![0, 1, 0]) i =
          (WithLp.toLp 2 ![0, 1, 0] : EuclideanSpace ℝ (Fin 3)) i := by rw [h1]
      rw [quatAdjointR3_apply_eq_mulVec] at hi
      fin_cases i <;> simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hi
    · have hi : quatAdjointR3 x (WithLp.toLp 2 ![0, 0, 1]) i =
          (WithLp.toLp 2 ![0, 0, 1] : EuclideanSpace ℝ (Fin 3)) i := by rw [h2]
      rw [quatAdjointR3_apply_eq_mulVec] at hi
      fin_cases i <;> simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hi
  · intro hM v
    ext i
    rw [quatAdjointR3_apply_eq_mulVec, hM, Matrix.one_mulVec]

def su2AdjointMatrix (A : SpecialUnitaryGroup 2) : Matrix (Fin 3) (Fin 3) ℝ :=
  quatAdjointMatrix (toR4 A)

theorem su2AdjointMatrix_one : su2AdjointMatrix 1 = 1 := by
  unfold su2AdjointMatrix
  rw [toR4_one, quatAdjointMatrix_quatOne]

theorem su2AdjointMatrix_negOne : su2AdjointMatrix negOne = 1 := by
  unfold su2AdjointMatrix
  have hneg : toR4 negOne = -quatOne := by
    ext i
    fin_cases i <;> simp [toR4_negOne, quatOne]
  rw [hneg, quatAdjointMatrix_neg, quatAdjointMatrix_quatOne]

theorem su2AdjointMatrix_mul (A B : SpecialUnitaryGroup 2) :
    su2AdjointMatrix (A * B) = su2AdjointMatrix A * su2AdjointMatrix B := by
  unfold su2AdjointMatrix
  rw [toR4_mul, quatAdjointMatrix_quatMul]

theorem su2AdjointMatrix_inv (A : SpecialUnitaryGroup 2) :
    su2AdjointMatrix A⁻¹ = (su2AdjointMatrix A).transpose := by
  unfold su2AdjointMatrix
  rw [toR4_inv, quatAdjointMatrix_quatConj]

theorem su2AdjointMatrix_mul_transpose (A : SpecialUnitaryGroup 2) :
    su2AdjointMatrix A * (su2AdjointMatrix A).transpose = 1 :=
  quatAdjointMatrix_mul_transpose_of_norm_eq_one (toR4 A) (norm_toR4 A)

theorem transpose_mul_su2AdjointMatrix (A : SpecialUnitaryGroup 2) :
    (su2AdjointMatrix A).transpose * su2AdjointMatrix A = 1 :=
  transpose_mul_quatAdjointMatrix_of_norm_eq_one (toR4 A) (norm_toR4 A)

theorem det_su2AdjointMatrix (A : SpecialUnitaryGroup 2) :
    (su2AdjointMatrix A).det = 1 :=
  det_quatAdjointMatrix_of_norm_eq_one (toR4 A) (norm_toR4 A)

theorem su2AdjointMatrix_eq_one_iff (A : SpecialUnitaryGroup 2) :
    su2AdjointMatrix A = 1 ↔ A = 1 ∨ A = negOne := by
  unfold su2AdjointMatrix
  rw [quatAdjointMatrix_eq_one_iff]
  have hneg : -quatOne = toR4 negOne := by
    ext i
    fin_cases i <;> simp [toR4_negOne, quatOne]
  rw [hneg, ← toR4_one, toR4_injective.eq_iff, toR4_injective.eq_iff]

theorem su2AdjointS2_eq_id_iff (A : SpecialUnitaryGroup 2) :
    (∀ p : S2, su2AdjointS2 A p = p) ↔ A = 1 ∨ A = negOne := by
  rw [← su2AdjointMatrix_eq_one_iff]
  constructor
  · intro hp
    let e0 : S2 := ⟨WithLp.toLp 2 ![1, 0, 0], by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp⟩
    let e1 : S2 := ⟨WithLp.toLp 2 ![0, 1, 0], by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp⟩
    let e2 : S2 := ⟨WithLp.toLp 2 ![0, 0, 1], by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp⟩
    have h0 : quatAdjointR3 (toR4 A) e0.val = e0.val := congrArg Subtype.val (hp e0)
    have h1 : quatAdjointR3 (toR4 A) e1.val = e1.val := congrArg Subtype.val (hp e1)
    have h2 : quatAdjointR3 (toR4 A) e2.val = e2.val := congrArg Subtype.val (hp e2)
    ext i j
    fin_cases j
    · have hi : quatAdjointR3 (toR4 A) e0.val i = e0.val i := by rw [h0]
      rw [quatAdjointR3_apply_eq_mulVec] at hi
      fin_cases i <;>
        simpa [e0, su2AdjointMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hi
    · have hi : quatAdjointR3 (toR4 A) e1.val i = e1.val i := by rw [h1]
      rw [quatAdjointR3_apply_eq_mulVec] at hi
      fin_cases i <;>
        simpa [e1, su2AdjointMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hi
    · have hi : quatAdjointR3 (toR4 A) e2.val i = e2.val i := by rw [h2]
      rw [quatAdjointR3_apply_eq_mulVec] at hi
      fin_cases i <;>
        simpa [e2, su2AdjointMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hi
  · intro hM p
    rw [su2AdjointMatrix_eq_one_iff] at hM
    rcases hM with rfl | rfl
    · exact su2AdjointS2_one p
    · exact su2AdjointS2_negOne p

theorem quatAdjointMatrix_mem_orthogonalGroup_of_norm_eq_one (x : EuclideanSpace ℝ (Fin 4))
    (hx : ‖x‖ = 1) :
    quatAdjointMatrix x ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
  ⟨transpose_mul_quatAdjointMatrix_of_norm_eq_one x hx,
    quatAdjointMatrix_mul_transpose_of_norm_eq_one x hx⟩

theorem quatAdjointMatrix_mem_specialOrthogonalGroup_of_norm_eq_one (x : EuclideanSpace ℝ (Fin 4))
    (hx : ‖x‖ = 1) :
    quatAdjointMatrix x ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨quatAdjointMatrix_mem_orthogonalGroup_of_norm_eq_one x hx,
    det_quatAdjointMatrix_of_norm_eq_one x hx⟩

theorem su2AdjointMatrix_mem_orthogonalGroup (A : SpecialUnitaryGroup 2) :
    su2AdjointMatrix A ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
  quatAdjointMatrix_mem_orthogonalGroup_of_norm_eq_one (toR4 A) (norm_toR4 A)

theorem su2AdjointMatrix_mem_specialOrthogonalGroup (A : SpecialUnitaryGroup 2) :
    su2AdjointMatrix A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  quatAdjointMatrix_mem_specialOrthogonalGroup_of_norm_eq_one (toR4 A) (norm_toR4 A)

def su2ToSO3 (A : SpecialUnitaryGroup 2) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨su2AdjointMatrix A, su2AdjointMatrix_mem_specialOrthogonalGroup A⟩

theorem su2ToSO3_val (A : SpecialUnitaryGroup 2) :
    (su2ToSO3 A : Matrix (Fin 3) (Fin 3) ℝ) = su2AdjointMatrix A := rfl

theorem su2ToSO3_one : su2ToSO3 1 = 1 :=
  Subtype.ext su2AdjointMatrix_one

theorem su2ToSO3_negOne : su2ToSO3 negOne = 1 :=
  Subtype.ext su2AdjointMatrix_negOne

theorem su2ToSO3_mul (A B : SpecialUnitaryGroup 2) :
    su2ToSO3 (A * B) = su2ToSO3 A * su2ToSO3 B :=
  Subtype.ext (su2AdjointMatrix_mul A B)

def su2ToSO3Hom : SpecialUnitaryGroup 2 →* Matrix.specialOrthogonalGroup (Fin 3) ℝ where
  toFun := su2ToSO3
  map_one' := su2ToSO3_one
  map_mul' := su2ToSO3_mul

theorem su2ToSO3Hom_apply (A : SpecialUnitaryGroup 2) :
    su2ToSO3Hom A = su2ToSO3 A := rfl

theorem su2ToSO3Hom_negOne : su2ToSO3Hom negOne = 1 :=
  su2ToSO3_negOne

theorem su2ToSO3Hom_eq_one_iff (A : SpecialUnitaryGroup 2) :
    su2ToSO3Hom A = 1 ↔ A = 1 ∨ A = negOne := by
  rw [← su2AdjointMatrix_eq_one_iff]
  exact Subtype.ext_iff

theorem mem_ker_su2ToSO3Hom_iff (A : SpecialUnitaryGroup 2) :
    A ∈ su2ToSO3Hom.ker ↔ A = 1 ∨ A = negOne := by
  rw [MonoidHom.mem_ker, su2ToSO3Hom_eq_one_iff]

theorem su2ToSO3Hom_not_injective : ¬ Function.Injective su2ToSO3Hom := by
  intro hinj
  exact negOne_ne_one (hinj (su2ToSO3Hom_negOne.trans su2ToSO3Hom.map_one.symm))

theorem norm_sq_eq_sum_sq_r3 (u : EuclideanSpace ℝ (Fin 3)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
    Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

theorem inner_eq_sum_r3 (u v : EuclideanSpace ℝ (Fin 3)) :
    @inner ℝ (EuclideanSpace ℝ (Fin 3)) _ u v =
      u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  have h := norm_add_sq_real u v
  rw [norm_sq_eq_sum_sq_r3, norm_sq_eq_sum_sq_r3, norm_sq_eq_sum_sq_r3] at h
  simp only [PiLp.add_apply] at h
  linarith

def cross3 (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

theorem cross3_zero_left (v : EuclideanSpace ℝ (Fin 3)) : cross3 0 v = 0 := by
  ext i
  fin_cases i <;> simp [cross3]

theorem cross3_zero_right (u : EuclideanSpace ℝ (Fin 3)) : cross3 u 0 = 0 := by
  ext i
  fin_cases i <;> simp [cross3]

theorem cross3_self (u : EuclideanSpace ℝ (Fin 3)) : cross3 u u = 0 := by
  ext i
  fin_cases i <;> simp [cross3] <;> ring

theorem cross3_anticomm (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u v = -cross3 v u := by
  ext i
  fin_cases i <;> simp [cross3] <;> ring

theorem cross3_add_left (u v w : EuclideanSpace ℝ (Fin 3)) :
    cross3 (u + v) w = cross3 u w + cross3 v w := by
  ext i
  fin_cases i <;> simp [cross3] <;> ring

theorem cross3_add_right (u v w : EuclideanSpace ℝ (Fin 3)) :
    cross3 u (v + w) = cross3 u v + cross3 u w := by
  ext i
  fin_cases i <;> simp [cross3] <;> ring

theorem cross3_neg_left (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 (-u) v = -cross3 u v := by
  ext i
  fin_cases i <;> simp [cross3] <;> ring

theorem cross3_neg_right (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u (-v) = -cross3 u v := by
  ext i
  fin_cases i <;> simp [cross3] <;> ring

theorem cross3_sub_left (u v w : EuclideanSpace ℝ (Fin 3)) :
    cross3 (u - v) w = cross3 u w - cross3 v w := by
  ext i
  fin_cases i <;> simp [cross3] <;> ring

theorem cross3_sub_right (u v w : EuclideanSpace ℝ (Fin 3)) :
    cross3 u (v - w) = cross3 u v - cross3 u w := by
  ext i
  fin_cases i <;> simp [cross3] <;> ring

theorem cross3_smul_left (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 (c • u) v = c • cross3 u v := by
  ext i
  fin_cases i <;> simp [cross3] <;> ring

theorem cross3_smul_right (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u (c • v) = c • cross3 u v := by
  ext i
  fin_cases i <;> simp [cross3] <;> ring

theorem inner_self_cross3_left (u v : EuclideanSpace ℝ (Fin 3)) :
    @inner ℝ (EuclideanSpace ℝ (Fin 3)) _ u (cross3 u v) = 0 := by
  rw [inner_eq_sum_r3]
  simp [cross3]
  ring

theorem inner_self_cross3_right (u v : EuclideanSpace ℝ (Fin 3)) :
    @inner ℝ (EuclideanSpace ℝ (Fin 3)) _ v (cross3 u v) = 0 := by
  rw [inner_eq_sum_r3]
  simp [cross3]
  ring

theorem inner_cross3_left (u v w : EuclideanSpace ℝ (Fin 3)) :
    @inner ℝ (EuclideanSpace ℝ (Fin 3)) _ (cross3 u v) w =
      @inner ℝ (EuclideanSpace ℝ (Fin 3)) _ u (cross3 v w) := by
  rw [inner_eq_sum_r3, inner_eq_sum_r3]
  simp [cross3]
  ring

theorem norm_cross3_sq_add_inner_sq (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖cross3 u v‖ ^ 2 + (@inner ℝ (EuclideanSpace ℝ (Fin 3)) _ u v) ^ 2 =
      ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_sq_eq_sum_sq_r3, norm_sq_eq_sum_sq_r3, norm_sq_eq_sum_sq_r3, inner_eq_sum_r3]
  simp [cross3]
  ring

theorem norm_cross3_le (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖cross3 u v‖ ≤ ‖u‖ * ‖v‖ := by
  have hsq : ‖cross3 u v‖ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    nlinarith [norm_cross3_sq_add_inner_sq u v,
      sq_nonneg (@inner ℝ (EuclideanSpace ℝ (Fin 3)) _ u v)]
  have h0 : 0 ≤ ‖u‖ * ‖v‖ := mul_nonneg (norm_nonneg u) (norm_nonneg v)
  nlinarith [sq_nonneg (‖cross3 u v‖ + ‖u‖ * ‖v‖)]

theorem cross3_cross3 (u v w : EuclideanSpace ℝ (Fin 3)) :
    cross3 u (cross3 v w) =
      (@inner ℝ (EuclideanSpace ℝ (Fin 3)) _ u w) • v -
        (@inner ℝ (EuclideanSpace ℝ (Fin 3)) _ u v) • w := by
  rw [inner_eq_sum_r3, inner_eq_sum_r3]
  ext i
  fin_cases i <;> simp [cross3] <;> ring

theorem cross3_jacobi (u v w : EuclideanSpace ℝ (Fin 3)) :
    cross3 u (cross3 v w) + cross3 v (cross3 w u) + cross3 w (cross3 u v) = 0 := by
  ext i
  fin_cases i <;> simp [cross3] <;> ring

theorem quatMul_pureImagQuat_pureImagQuat (u v : EuclideanSpace ℝ (Fin 3)) :
    quatMul (pureImagQuat u) (pureImagQuat v) =
      (-@inner ℝ (EuclideanSpace ℝ (Fin 3)) _ u v) • quatOne + pureImagQuat (cross3 u v) := by
  rw [inner_eq_sum_r3]
  ext i
  fin_cases i <;>
    simp [quatMul, pureImagQuat, quatOne, cross3] <;>
    ring

theorem commutator_pureImagQuat (u v : EuclideanSpace ℝ (Fin 3)) :
    quatMul (pureImagQuat u) (pureImagQuat v) -
        quatMul (pureImagQuat v) (pureImagQuat u) =
      (2 : ℝ) • pureImagQuat (cross3 u v) := by
  ext i
  fin_cases i <;> simp [quatMul, pureImagQuat, cross3] <;> ring

theorem commutator_pureImagQuat_eq_pureImagQuat_two_smul (u v : EuclideanSpace ℝ (Fin 3)) :
    quatMul (pureImagQuat u) (pureImagQuat v) -
        quatMul (pureImagQuat v) (pureImagQuat u) =
      pureImagQuat ((2 : ℝ) • cross3 u v) := by
  rw [commutator_pureImagQuat, pureImagQuat_smul]

theorem anticommutator_pureImagQuat (u v : EuclideanSpace ℝ (Fin 3)) :
    quatMul (pureImagQuat u) (pureImagQuat v) +
        quatMul (pureImagQuat v) (pureImagQuat u) =
      (-2 * @inner ℝ (EuclideanSpace ℝ (Fin 3)) _ u v) • quatOne := by
  rw [inner_eq_sum_r3]
  ext i
  fin_cases i <;> simp [quatMul, pureImagQuat, quatOne] <;> ring

theorem commutator_pureImagQuat_ne_pureImagQuat_cross3_basis :
    quatMul (pureImagQuat (WithLp.toLp 2 ![1, 0, 0]))
        (pureImagQuat (WithLp.toLp 2 ![0, 1, 0])) -
      quatMul (pureImagQuat (WithLp.toLp 2 ![0, 1, 0]))
        (pureImagQuat (WithLp.toLp 2 ![1, 0, 0])) ≠
      pureImagQuat (cross3 (WithLp.toLp 2 ![1, 0, 0]) (WithLp.toLp 2 ![0, 1, 0])) := by
  intro h
  have h3 := congrFun (congrArg WithLp.ofLp h) 3
  simp [quatMul, pureImagQuat, cross3] at h3

theorem exists_commutator_pureImagQuat_ne_pureImagQuat_cross3 :
    ∃ u v : EuclideanSpace ℝ (Fin 3),
      quatMul (pureImagQuat u) (pureImagQuat v) -
          quatMul (pureImagQuat v) (pureImagQuat u) ≠
        pureImagQuat (cross3 u v) :=
  ⟨WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![0, 1, 0],
    commutator_pureImagQuat_ne_pureImagQuat_cross3_basis⟩

theorem quatAdjointR3_cross3 (x : EuclideanSpace ℝ (Fin 4))
    (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 (quatAdjointR3 x u) (quatAdjointR3 x v) =
      (‖x‖ ^ 2) • quatAdjointR3 x (cross3 u v) := by
  rw [norm_sq_eq_sum_sq]
  ext i
  fin_cases i <;>
    simp [quatAdjointR3, cross3, pureImagQuat, quatMul, quatConj] <;>
    ring

theorem quatAdjointR3_cross3_of_norm_eq_one (x : EuclideanSpace ℝ (Fin 4)) (hx : ‖x‖ = 1)
    (u v : EuclideanSpace ℝ (Fin 3)) :
    quatAdjointR3 x (cross3 u v) =
      cross3 (quatAdjointR3 x u) (quatAdjointR3 x v) := by
  rw [quatAdjointR3_cross3, hx, one_pow, one_smul]

theorem quatAdjointR3_toR4_cross3 (A : SpecialUnitaryGroup 2)
    (u v : EuclideanSpace ℝ (Fin 3)) :
    quatAdjointR3 (toR4 A) (cross3 u v) =
      cross3 (quatAdjointR3 (toR4 A) u) (quatAdjointR3 (toR4 A) v) :=
  quatAdjointR3_cross3_of_norm_eq_one (toR4 A) (norm_toR4 A) u v

theorem quatAdjointR3_two_quatOne_cross3_ne :
    quatAdjointR3 ((2 : ℝ) • quatOne)
        (cross3 (WithLp.toLp 2 ![1, 0, 0]) (WithLp.toLp 2 ![0, 1, 0])) ≠
      cross3 (quatAdjointR3 ((2 : ℝ) • quatOne) (WithLp.toLp 2 ![1, 0, 0]))
        (quatAdjointR3 ((2 : ℝ) • quatOne) (WithLp.toLp 2 ![0, 1, 0])) := by
  intro h
  have h2 := congrFun (congrArg WithLp.ofLp h) 2
  simp [quatAdjointR3, cross3, pureImagQuat, quatMul, quatConj, quatOne] at h2
  norm_num at h2

def hatMatrix (u : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -u 2, u 1;
     u 2, 0, -u 0;
     -u 1, u 0, 0]

theorem hatMatrix_zero : hatMatrix 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hatMatrix]

theorem hatMatrix_add (u v : EuclideanSpace ℝ (Fin 3)) :
    hatMatrix (u + v) = hatMatrix u + hatMatrix v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hatMatrix] <;> ring

theorem hatMatrix_smul (c : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    hatMatrix (c • u) = c • hatMatrix u := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hatMatrix] <;> ring

theorem hatMatrix_neg (u : EuclideanSpace ℝ (Fin 3)) :
    hatMatrix (-u) = -hatMatrix u := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hatMatrix] <;> ring

theorem hatMatrix_injective : Function.Injective hatMatrix := by
  intro u v h
  have h0 : u 0 = v 0 := by simpa [hatMatrix] using congrFun (congrFun h 2) 1
  have h1 : u 1 = v 1 := by simpa [hatMatrix] using congrFun (congrFun h 0) 2
  have h2 : u 2 = v 2 := by simpa [hatMatrix] using congrFun (congrFun h 1) 0
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem transpose_hatMatrix (u : EuclideanSpace ℝ (Fin 3)) :
    (hatMatrix u).transpose = -hatMatrix u := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hatMatrix, Matrix.transpose_apply]

theorem trace_hatMatrix (u : EuclideanSpace ℝ (Fin 3)) :
    Matrix.trace (hatMatrix u) = 0 := by
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, hatMatrix]

theorem hatMatrix_mulVec_eq_cross3 (u v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    (hatMatrix u).mulVec (fun j => v j) i = cross3 u v i := by
  fin_cases i <;>
    simp [hatMatrix, cross3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    ring

theorem hatMatrix_cross3 (u v : EuclideanSpace ℝ (Fin 3)) :
    hatMatrix (cross3 u v) = hatMatrix u * hatMatrix v - hatMatrix v * hatMatrix u := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hatMatrix, cross3, Matrix.mul_apply, Fin.sum_univ_three] <;>
    ring

theorem quatAdjointMatrix_mul_hatMatrix_mul_transpose (x : EuclideanSpace ℝ (Fin 4))
    (u : EuclideanSpace ℝ (Fin 3)) :
    quatAdjointMatrix x * hatMatrix u * (quatAdjointMatrix x).transpose =
      (‖x‖ ^ 2) • hatMatrix (quatAdjointR3 x u) := by
  rw [norm_sq_eq_sum_sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatAdjointMatrix, hatMatrix, quatAdjointR3, pureImagQuat, quatMul, quatConj,
      Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] <;>
    ring

theorem su2AdjointMatrix_conj_hatMatrix (A : SpecialUnitaryGroup 2)
    (u : EuclideanSpace ℝ (Fin 3)) :
    su2AdjointMatrix A * hatMatrix u * (su2AdjointMatrix A).transpose =
      hatMatrix (quatAdjointR3 (toR4 A) u) := by
  unfold su2AdjointMatrix
  rw [quatAdjointMatrix_mul_hatMatrix_mul_transpose, norm_toR4, one_pow, one_smul]

def quatImagPart (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x 1, x 2, x 3]

theorem quatImagPart_zero : quatImagPart 0 = 0 := by
  ext i
  fin_cases i <;> simp [quatImagPart]

theorem quatImagPart_quatOne : quatImagPart quatOne = 0 := by
  ext i
  fin_cases i <;> simp [quatImagPart, quatOne]

theorem quatImagPart_neg (x : EuclideanSpace ℝ (Fin 4)) :
    quatImagPart (-x) = -quatImagPart x := by
  ext i
  fin_cases i <;> simp [quatImagPart]

theorem quatImagPart_add (x y : EuclideanSpace ℝ (Fin 4)) :
    quatImagPart (x + y) = quatImagPart x + quatImagPart y := by
  ext i
  fin_cases i <;> simp [quatImagPart]

theorem quatImagPart_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    quatImagPart (c • x) = c • quatImagPart x := by
  ext i
  fin_cases i <;> simp [quatImagPart]

theorem quatImagPart_quatConj (x : EuclideanSpace ℝ (Fin 4)) :
    quatImagPart (quatConj x) = -quatImagPart x := by
  ext i
  fin_cases i <;> simp [quatImagPart, quatConj]

theorem quatImagPart_pureImagQuat (v : EuclideanSpace ℝ (Fin 3)) :
    quatImagPart (pureImagQuat v) = v := by
  ext i
  fin_cases i <;> simp [quatImagPart, pureImagQuat]

theorem pureImagQuat_quatImagPart_of_zero_coord (x : EuclideanSpace ℝ (Fin 4))
    (hx : x 0 = 0) :
    pureImagQuat (quatImagPart x) = x := by
  ext i
  fin_cases i <;> simp [pureImagQuat, quatImagPart, hx]

theorem norm_sq_eq_sq_add_norm_quatImagPart_sq (x : EuclideanSpace ℝ (Fin 4)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + ‖quatImagPart x‖ ^ 2 := by
  rw [norm_sq_eq_sum_sq, norm_sq_eq_sum_sq_r3]
  simp [quatImagPart]
  ring

theorem quatAdjointR3_eq_rodrigues (x : EuclideanSpace ℝ (Fin 4))
    (v : EuclideanSpace ℝ (Fin 3)) :
    quatAdjointR3 x v =
      (x 0 ^ 2 - ‖quatImagPart x‖ ^ 2) • v +
        (2 * @inner ℝ (EuclideanSpace ℝ (Fin 3)) _ (quatImagPart x) v) • quatImagPart x +
        (2 * x 0) • cross3 (quatImagPart x) v := by
  rw [norm_sq_eq_sum_sq_r3, inner_eq_sum_r3]
  ext i
  fin_cases i <;>
    simp [quatAdjointR3, quatImagPart, pureImagQuat, quatMul, quatConj, cross3] <;>
    ring

theorem quatAdjointR3_quatImagPart (x : EuclideanSpace ℝ (Fin 4)) :
    quatAdjointR3 x (quatImagPart x) = (‖x‖ ^ 2) • quatImagPart x := by
  rw [norm_sq_eq_sum_sq]
  ext i
  fin_cases i <;>
    simp [quatAdjointR3, quatImagPart, pureImagQuat, quatMul, quatConj] <;>
    ring

theorem quatAdjointR3_quatImagPart_of_norm_eq_one (x : EuclideanSpace ℝ (Fin 4))
    (hx : ‖x‖ = 1) :
    quatAdjointR3 x (quatImagPart x) = quatImagPart x := by
  rw [quatAdjointR3_quatImagPart, hx, one_pow, one_smul]

theorem quatAdjointMatrix_eq_add_hatMatrix_add_hatMatrix_sq
    (x : EuclideanSpace ℝ (Fin 4)) :
    quatAdjointMatrix x =
      (‖x‖ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        (2 * x 0) • hatMatrix (quatImagPart x) +
        (2 : ℝ) • (hatMatrix (quatImagPart x) * hatMatrix (quatImagPart x)) := by
  rw [norm_sq_eq_sum_sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatAdjointMatrix, hatMatrix, quatImagPart] <;>
    ring

theorem quatAdjointMatrix_eq_one_add_hatMatrix_of_norm_eq_one
    (x : EuclideanSpace ℝ (Fin 4)) (hx : ‖x‖ = 1) :
    quatAdjointMatrix x =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        (2 * x 0) • hatMatrix (quatImagPart x) +
        (2 : ℝ) • (hatMatrix (quatImagPart x) * hatMatrix (quatImagPart x)) := by
  rw [quatAdjointMatrix_eq_add_hatMatrix_add_hatMatrix_sq, hx, one_pow, one_smul]

theorem quatAdjointMatrix_sub_transpose (x : EuclideanSpace ℝ (Fin 4)) :
    quatAdjointMatrix x - (quatAdjointMatrix x).transpose =
      (4 * x 0) • hatMatrix (quatImagPart x) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatAdjointMatrix, hatMatrix, quatImagPart, Matrix.transpose_apply] <;>
    ring

def quatRotX (θ : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ, 0, 0]

def quatRotY (θ : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![Real.cos θ, 0, Real.sin θ, 0]

def quatRotZ (θ : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![Real.cos θ, 0, 0, Real.sin θ]

theorem toR4_u1Subgroup_eq_quatRotX (θ : ℝ) :
    toR4 (u1Subgroup θ) = quatRotX θ :=
  toR4_u1Subgroup θ

theorem quatRotX_zero : quatRotX 0 = quatOne := by
  ext i
  fin_cases i <;> simp [quatRotX, quatOne]

theorem quatRotY_zero : quatRotY 0 = quatOne := by
  ext i
  fin_cases i <;> simp [quatRotY, quatOne]

theorem quatRotZ_zero : quatRotZ 0 = quatOne := by
  ext i
  fin_cases i <;> simp [quatRotZ, quatOne]

theorem quatRotX_pi : quatRotX Real.pi = -quatOne := by
  ext i
  fin_cases i <;> simp [quatRotX, quatOne]

theorem quatRotY_pi : quatRotY Real.pi = -quatOne := by
  ext i
  fin_cases i <;> simp [quatRotY, quatOne]

theorem quatRotZ_pi : quatRotZ Real.pi = -quatOne := by
  ext i
  fin_cases i <;> simp [quatRotZ, quatOne]

theorem quatRotX_pi_div_two : quatRotX (Real.pi / 2) = toR4 pauliI := by
  ext i
  fin_cases i <;> simp [quatRotX, toR4_pauliI]

theorem quatRotY_pi_div_two : quatRotY (Real.pi / 2) = toR4 pauliJ := by
  ext i
  fin_cases i <;> simp [quatRotY, toR4_pauliJ]

theorem quatConj_quatRotX (θ : ℝ) : quatConj (quatRotX θ) = quatRotX (-θ) := by
  ext i
  fin_cases i <;> simp [quatRotX, quatConj, Real.cos_neg, Real.sin_neg]

theorem quatConj_quatRotY (θ : ℝ) : quatConj (quatRotY θ) = quatRotY (-θ) := by
  ext i
  fin_cases i <;> simp [quatRotY, quatConj, Real.cos_neg, Real.sin_neg]

theorem quatConj_quatRotZ (θ : ℝ) : quatConj (quatRotZ θ) = quatRotZ (-θ) := by
  ext i
  fin_cases i <;> simp [quatRotZ, quatConj, Real.cos_neg, Real.sin_neg]

theorem quatMul_quatRotX (θ φ : ℝ) :
    quatMul (quatRotX θ) (quatRotX φ) = quatRotX (θ + φ) := by
  ext i
  fin_cases i
  · simp [quatRotX, quatMul, Real.cos_add]
  · simp [quatRotX, quatMul, Real.sin_add]; ring
  · simp [quatRotX, quatMul]
  · simp [quatRotX, quatMul]

theorem quatMul_quatRotY (θ φ : ℝ) :
    quatMul (quatRotY θ) (quatRotY φ) = quatRotY (θ + φ) := by
  ext i
  fin_cases i
  · simp [quatRotY, quatMul, Real.cos_add]
  · simp [quatRotY, quatMul]
  · simp [quatRotY, quatMul, Real.sin_add]; ring
  · simp [quatRotY, quatMul]

theorem quatMul_quatRotZ (θ φ : ℝ) :
    quatMul (quatRotZ θ) (quatRotZ φ) = quatRotZ (θ + φ) := by
  ext i
  fin_cases i
  · simp [quatRotZ, quatMul, Real.cos_add]
  · simp [quatRotZ, quatMul]
  · simp [quatRotZ, quatMul]
  · simp [quatRotZ, quatMul, Real.sin_add]; ring

theorem norm_quatRotX (θ : ℝ) : ‖quatRotX θ‖ = 1 := by
  rw [← toR4_u1Subgroup_eq_quatRotX]
  exact norm_toR4 (u1Subgroup θ)

theorem norm_quatRotY (θ : ℝ) : ‖quatRotY θ‖ = 1 := by
  have hsq : ‖quatRotY θ‖ ^ 2 = 1 := by
    rw [norm_sq_eq_sum_sq]
    simp [quatRotY]
  have hnonneg : 0 ≤ ‖quatRotY θ‖ := norm_nonneg _
  nlinarith

theorem norm_quatRotZ (θ : ℝ) : ‖quatRotZ θ‖ = 1 := by
  have hsq : ‖quatRotZ θ‖ ^ 2 = 1 := by
    rw [norm_sq_eq_sum_sq]
    simp [quatRotZ]
  have hnonneg : 0 ≤ ‖quatRotZ θ‖ := norm_nonneg _
  nlinarith

def rotMatrixX (α : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0;
     0, Real.cos α, -Real.sin α;
     0, Real.sin α, Real.cos α]

def rotMatrixY (α : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos α, 0, Real.sin α;
     0, 1, 0;
     -Real.sin α, 0, Real.cos α]

def rotMatrixZ (α : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos α, -Real.sin α, 0;
     Real.sin α, Real.cos α, 0;
     0, 0, 1]

theorem rotMatrixX_zero : rotMatrixX 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotMatrixX]

theorem rotMatrixY_zero : rotMatrixY 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotMatrixY]

theorem rotMatrixZ_zero : rotMatrixZ 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotMatrixZ]

theorem rotMatrixX_add (α β : ℝ) :
    rotMatrixX (α + β) = rotMatrixX α * rotMatrixX β := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotMatrixX, Matrix.mul_apply, Fin.sum_univ_three, Real.cos_add, Real.sin_add] <;>
    ring

theorem rotMatrixY_add (α β : ℝ) :
    rotMatrixY (α + β) = rotMatrixY α * rotMatrixY β := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotMatrixY, Matrix.mul_apply, Fin.sum_univ_three, Real.cos_add, Real.sin_add] <;>
    ring

theorem rotMatrixZ_add (α β : ℝ) :
    rotMatrixZ (α + β) = rotMatrixZ α * rotMatrixZ β := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotMatrixZ, Matrix.mul_apply, Fin.sum_univ_three, Real.cos_add, Real.sin_add] <;>
    ring

theorem trace_rotMatrixX (α : ℝ) :
    Matrix.trace (rotMatrixX α) = 1 + 2 * Real.cos α := by
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, rotMatrixX]
  ring

theorem trace_rotMatrixY (α : ℝ) :
    Matrix.trace (rotMatrixY α) = 1 + 2 * Real.cos α := by
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, rotMatrixY]
  ring

theorem trace_rotMatrixZ (α : ℝ) :
    Matrix.trace (rotMatrixZ α) = 1 + 2 * Real.cos α := by
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, rotMatrixZ]
  ring

theorem quatAdjointMatrix_quatRotX (θ : ℝ) :
    quatAdjointMatrix (quatRotX θ) = rotMatrixX (2 * θ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatAdjointMatrix, quatRotX, rotMatrixX, Real.cos_two_mul', Real.sin_two_mul] <;>
    ring

theorem quatAdjointMatrix_quatRotY (θ : ℝ) :
    quatAdjointMatrix (quatRotY θ) = rotMatrixY (2 * θ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatAdjointMatrix, quatRotY, rotMatrixY, Real.cos_two_mul', Real.sin_two_mul] <;>
    ring

theorem quatAdjointMatrix_quatRotZ (θ : ℝ) :
    quatAdjointMatrix (quatRotZ θ) = rotMatrixZ (2 * θ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatAdjointMatrix, quatRotZ, rotMatrixZ, Real.cos_two_mul', Real.sin_two_mul] <;>
    ring

theorem su2AdjointMatrix_u1Subgroup (θ : ℝ) :
    su2AdjointMatrix (u1Subgroup θ) = rotMatrixX (2 * θ) := by
  unfold su2AdjointMatrix
  rw [toR4_u1Subgroup_eq_quatRotX, quatAdjointMatrix_quatRotX]

theorem trace_quatAdjointMatrix_quatRotX (θ : ℝ) :
    Matrix.trace (quatAdjointMatrix (quatRotX θ)) = 1 + 2 * Real.cos (2 * θ) := by
  rw [quatAdjointMatrix_quatRotX, trace_rotMatrixX]

theorem trace_quatAdjointMatrix_quatRotY (θ : ℝ) :
    Matrix.trace (quatAdjointMatrix (quatRotY θ)) = 1 + 2 * Real.cos (2 * θ) := by
  rw [quatAdjointMatrix_quatRotY, trace_rotMatrixY]

theorem trace_quatAdjointMatrix_quatRotZ (θ : ℝ) :
    Matrix.trace (quatAdjointMatrix (quatRotZ θ)) = 1 + 2 * Real.cos (2 * θ) := by
  rw [quatAdjointMatrix_quatRotZ, trace_rotMatrixZ]

theorem trace_su2AdjointMatrix_u1Subgroup (θ : ℝ) :
    Matrix.trace (su2AdjointMatrix (u1Subgroup θ)) = 1 + 2 * Real.cos (2 * θ) := by
  rw [su2AdjointMatrix_u1Subgroup, trace_rotMatrixX]

theorem su2AdjointMatrix_u1Subgroup_pi_div_four :
    su2AdjointMatrix (u1Subgroup (Real.pi / 4)) =
      !![1, 0, 0; 0, 0, -1; 0, 1, 0] := by
  rw [su2AdjointMatrix_u1Subgroup]
  have hpi : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
  rw [hpi]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotMatrixX]

theorem su2AdjointMatrix_u1Subgroup_pi_div_two :
    su2AdjointMatrix (u1Subgroup (Real.pi / 2)) =
      !![1, 0, 0; 0, -1, 0; 0, 0, -1] := by
  rw [su2AdjointMatrix_u1Subgroup]
  have hpi : 2 * (Real.pi / 2) = Real.pi := by ring
  rw [hpi]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotMatrixX]

theorem su2AdjointMatrix_pauliI :
    su2AdjointMatrix pauliI = !![1, 0, 0; 0, -1, 0; 0, 0, -1] := by
  rw [← u1Subgroup_pi_div_two, su2AdjointMatrix_u1Subgroup_pi_div_two]

theorem su2AdjointMatrix_pauliJ :
    su2AdjointMatrix pauliJ = !![-1, 0, 0; 0, 1, 0; 0, 0, -1] := by
  unfold su2AdjointMatrix
  rw [← quatRotY_pi_div_two, quatAdjointMatrix_quatRotY]
  have hpi : 2 * (Real.pi / 2) = Real.pi := by ring
  rw [hpi]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotMatrixY]

theorem trace_su2AdjointMatrix_u1Subgroup_pi_div_two :
    Matrix.trace (su2AdjointMatrix (u1Subgroup (Real.pi / 2))) = -1 := by
  rw [trace_su2AdjointMatrix_u1Subgroup]
  have hpi : 2 * (Real.pi / 2) = Real.pi := by ring
  rw [hpi, Real.cos_pi]
  ring

theorem su2AdjointMatrix_u1Subgroup_pi_div_two_ne_rotMatrixX_pi_div_two :
    su2AdjointMatrix (u1Subgroup (Real.pi / 2)) ≠ rotMatrixX (Real.pi / 2) := by
  intro h
  have h11 := congrFun (congrFun h 1) 1
  rw [su2AdjointMatrix_u1Subgroup_pi_div_two] at h11
  simp [rotMatrixX] at h11

theorem exists_theta_su2AdjointMatrix_u1Subgroup_ne_rotMatrixX :
    ∃ θ : ℝ, su2AdjointMatrix (u1Subgroup θ) ≠ rotMatrixX θ :=
  ⟨Real.pi / 2, su2AdjointMatrix_u1Subgroup_pi_div_two_ne_rotMatrixX_pi_div_two⟩

def quatAxisAngle (n : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ * n 0, Real.sin θ * n 1, Real.sin θ * n 2]

theorem quatAxisAngle_eq_smul_quatOne_add_smul_pureImagQuat
    (n : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    quatAxisAngle n θ = Real.cos θ • quatOne + Real.sin θ • pureImagQuat n := by
  ext i
  fin_cases i <;> simp [quatAxisAngle, quatOne, pureImagQuat]

theorem quatAxisAngle_zero_coord (n : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    quatAxisAngle n θ 0 = Real.cos θ := by
  simp [quatAxisAngle]

theorem quatImagPart_quatAxisAngle (n : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    quatImagPart (quatAxisAngle n θ) = Real.sin θ • n := by
  ext i
  fin_cases i <;> simp [quatImagPart, quatAxisAngle]

theorem quatAxisAngle_zero_angle (n : EuclideanSpace ℝ (Fin 3)) :
    quatAxisAngle n 0 = quatOne := by
  ext i
  fin_cases i <;> simp [quatAxisAngle, quatOne]

theorem quatAxisAngle_zero_axis (θ : ℝ) :
    quatAxisAngle 0 θ = Real.cos θ • quatOne := by
  ext i
  fin_cases i <;> simp [quatAxisAngle, quatOne]

theorem quatAxisAngle_pi (n : EuclideanSpace ℝ (Fin 3)) :
    quatAxisAngle n Real.pi = -quatOne := by
  ext i
  fin_cases i <;> simp [quatAxisAngle, quatOne]

theorem quatAxisAngle_pi_div_two (n : EuclideanSpace ℝ (Fin 3)) :
    quatAxisAngle n (Real.pi / 2) = pureImagQuat n := by
  ext i
  fin_cases i <;> simp [quatAxisAngle, pureImagQuat]

theorem quatConj_quatAxisAngle (n : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    quatConj (quatAxisAngle n θ) = quatAxisAngle n (-θ) := by
  ext i
  fin_cases i <;> simp [quatAxisAngle, quatConj, Real.cos_neg, Real.sin_neg]

theorem quatAxisAngle_neg_angle (n : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    quatAxisAngle n (-θ) = quatConj (quatAxisAngle n θ) :=
  (quatConj_quatAxisAngle n θ).symm

theorem quatAxisAngle_neg_axis (n : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    quatAxisAngle (-n) θ = quatAxisAngle n (-θ) := by
  ext i
  fin_cases i <;> simp [quatAxisAngle, Real.cos_neg, Real.sin_neg]

theorem quatAxisAngle_neg_axis_neg_angle (n : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    quatAxisAngle (-n) (-θ) = quatAxisAngle n θ := by
  rw [quatAxisAngle_neg_axis, neg_neg]

theorem quatAxisAngle_add_pi (n : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    quatAxisAngle n (θ + Real.pi) = -quatAxisAngle n θ := by
  ext i
  fin_cases i <;> simp [quatAxisAngle, Real.cos_add_pi, Real.sin_add_pi]

theorem quatAxisAngle_add_two_pi (n : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    quatAxisAngle n (θ + 2 * Real.pi) = quatAxisAngle n θ := by
  ext i
  fin_cases i <;> simp [quatAxisAngle, Real.cos_add_two_pi, Real.sin_add_two_pi]

def e3Basis0 : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1, 0, 0]

def e3Basis1 : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, 1, 0]

def e3Basis2 : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, 0, 1]

theorem norm_e3Basis0 : ‖e3Basis0‖ = 1 := by
  have hsq : ‖e3Basis0‖ ^ 2 = 1 := by
    rw [norm_sq_eq_sum_sq_r3]
    simp [e3Basis0]
  have hnonneg : 0 ≤ ‖e3Basis0‖ := norm_nonneg _
  nlinarith

theorem norm_e3Basis1 : ‖e3Basis1‖ = 1 := by
  have hsq : ‖e3Basis1‖ ^ 2 = 1 := by
    rw [norm_sq_eq_sum_sq_r3]
    simp [e3Basis1]
  have hnonneg : 0 ≤ ‖e3Basis1‖ := norm_nonneg _
  nlinarith

theorem norm_e3Basis2 : ‖e3Basis2‖ = 1 := by
  have hsq : ‖e3Basis2‖ ^ 2 = 1 := by
    rw [norm_sq_eq_sum_sq_r3]
    simp [e3Basis2]
  have hnonneg : 0 ≤ ‖e3Basis2‖ := norm_nonneg _
  nlinarith

theorem quatAxisAngle_e3Basis0 (θ : ℝ) :
    quatAxisAngle e3Basis0 θ = quatRotX θ := by
  ext i
  fin_cases i <;> simp [quatAxisAngle, e3Basis0, quatRotX]

theorem quatAxisAngle_e3Basis1 (θ : ℝ) :
    quatAxisAngle e3Basis1 θ = quatRotY θ := by
  ext i
  fin_cases i <;> simp [quatAxisAngle, e3Basis1, quatRotY]

theorem quatAxisAngle_e3Basis2 (θ : ℝ) :
    quatAxisAngle e3Basis2 θ = quatRotZ θ := by
  ext i
  fin_cases i <;> simp [quatAxisAngle, e3Basis2, quatRotZ]

theorem norm_sq_quatAxisAngle (n : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    ‖quatAxisAngle n θ‖ ^ 2 = Real.cos θ ^ 2 + Real.sin θ ^ 2 * ‖n‖ ^ 2 := by
  rw [norm_sq_eq_sum_sq, norm_sq_eq_sum_sq_r3]
  simp [quatAxisAngle]
  ring

theorem norm_sq_quatAxisAngle_of_norm_eq_one (n : EuclideanSpace ℝ (Fin 3))
    (hn : ‖n‖ = 1) (θ : ℝ) :
    ‖quatAxisAngle n θ‖ ^ 2 = 1 := by
  rw [norm_sq_quatAxisAngle, hn, one_pow, mul_one, Real.cos_sq_add_sin_sq]

theorem norm_quatAxisAngle_of_norm_eq_one (n : EuclideanSpace ℝ (Fin 3))
    (hn : ‖n‖ = 1) (θ : ℝ) :
    ‖quatAxisAngle n θ‖ = 1 := by
  have hsq := norm_sq_quatAxisAngle_of_norm_eq_one n hn θ
  have hnonneg : 0 ≤ ‖quatAxisAngle n θ‖ := norm_nonneg _
  nlinarith

theorem quatMul_quatAxisAngle_same_axis (n : EuclideanSpace ℝ (Fin 3)) (θ φ : ℝ) :
    quatMul (quatAxisAngle n θ) (quatAxisAngle n φ) =
      (Real.cos θ * Real.cos φ - Real.sin θ * Real.sin φ * ‖n‖ ^ 2) • quatOne +
        Real.sin (θ + φ) • pureImagQuat n := by
  rw [norm_sq_eq_sum_sq_r3, Real.sin_add]
  ext i
  fin_cases i <;>
    simp [quatAxisAngle, quatMul, quatOne, pureImagQuat] <;>
    ring

theorem quatMul_quatAxisAngle_of_norm_eq_one (n : EuclideanSpace ℝ (Fin 3))
    (hn : ‖n‖ = 1) (θ φ : ℝ) :
    quatMul (quatAxisAngle n θ) (quatAxisAngle n φ) = quatAxisAngle n (θ + φ) := by
  rw [quatMul_quatAxisAngle_same_axis, hn, one_pow, mul_one, ← Real.cos_add,
    ← quatAxisAngle_eq_smul_quatOne_add_smul_pureImagQuat]

theorem quatMul_quatAxisAngle_neg_of_norm_eq_one (n : EuclideanSpace ℝ (Fin 3))
    (hn : ‖n‖ = 1) (θ : ℝ) :
    quatMul (quatAxisAngle n θ) (quatAxisAngle n (-θ)) = quatOne := by
  rw [quatMul_quatAxisAngle_of_norm_eq_one n hn, add_neg_cancel, quatAxisAngle_zero_angle]

theorem quatMul_neg_quatAxisAngle_of_norm_eq_one (n : EuclideanSpace ℝ (Fin 3))
    (hn : ‖n‖ = 1) (θ : ℝ) :
    quatMul (quatAxisAngle n (-θ)) (quatAxisAngle n θ) = quatOne := by
  rw [quatMul_quatAxisAngle_of_norm_eq_one n hn, neg_add_cancel, quatAxisAngle_zero_angle]

theorem quatAdjointR3_quatAxisAngle_self (n : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    quatAdjointR3 (quatAxisAngle n θ) n = (‖quatAxisAngle n θ‖ ^ 2) • n := by
  rw [norm_sq_eq_sum_sq]
  ext i
  fin_cases i <;>
    simp [quatAdjointR3, quatAxisAngle, pureImagQuat, quatMul, quatConj] <;>
    ring

theorem quatAdjointR3_quatAxisAngle_self_of_norm_eq_one (n : EuclideanSpace ℝ (Fin 3))
    (hn : ‖n‖ = 1) (θ : ℝ) :
    quatAdjointR3 (quatAxisAngle n θ) n = n := by
  rw [quatAdjointR3_quatAxisAngle_self, norm_sq_quatAxisAngle_of_norm_eq_one n hn θ, one_smul]

theorem quatAdjointR3_quatAxisAngle (n v : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    quatAdjointR3 (quatAxisAngle n θ) v =
      (Real.cos θ ^ 2 - Real.sin θ ^ 2 * ‖n‖ ^ 2) • v +
        (2 * Real.sin θ ^ 2 * @inner ℝ (EuclideanSpace ℝ (Fin 3)) _ n v) • n +
        Real.sin (2 * θ) • cross3 n v := by
  rw [norm_sq_eq_sum_sq_r3, inner_eq_sum_r3, Real.sin_two_mul]
  ext i
  fin_cases i <;>
    simp [quatAdjointR3, quatAxisAngle, pureImagQuat, quatMul, quatConj, cross3] <;>
    ring

theorem quatAdjointR3_quatAxisAngle_of_norm_eq_one (n v : EuclideanSpace ℝ (Fin 3))
    (hn : ‖n‖ = 1) (θ : ℝ) :
    quatAdjointR3 (quatAxisAngle n θ) v =
      Real.cos (2 * θ) • v +
        ((1 - Real.cos (2 * θ)) * @inner ℝ (EuclideanSpace ℝ (Fin 3)) _ n v) • n +
        Real.sin (2 * θ) • cross3 n v := by
  rw [quatAdjointR3_quatAxisAngle, hn, one_pow, mul_one]
  have hc1 : Real.cos θ ^ 2 - Real.sin θ ^ 2 = Real.cos (2 * θ) :=
    (Real.cos_two_mul' θ).symm
  have hc2 : 2 * Real.sin θ ^ 2 = 1 - Real.cos (2 * θ) := by
    rw [Real.cos_two_mul', Real.cos_sq']
    ring
  rw [hc1, hc2]

theorem quatAdjointMatrix_quatAxisAngle (n : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    quatAdjointMatrix (quatAxisAngle n θ) =
      (‖quatAxisAngle n θ‖ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        Real.sin (2 * θ) • hatMatrix n +
        (2 * Real.sin θ ^ 2) • (hatMatrix n * hatMatrix n) := by
  rw [norm_sq_eq_sum_sq, Real.sin_two_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatAdjointMatrix, quatAxisAngle, hatMatrix] <;>
    ring

theorem quatAdjointMatrix_quatAxisAngle_of_norm_eq_one (n : EuclideanSpace ℝ (Fin 3))
    (hn : ‖n‖ = 1) (θ : ℝ) :
    quatAdjointMatrix (quatAxisAngle n θ) =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        Real.sin (2 * θ) • hatMatrix n +
        (1 - Real.cos (2 * θ)) • (hatMatrix n * hatMatrix n) := by
  rw [quatAdjointMatrix_quatAxisAngle, norm_sq_quatAxisAngle_of_norm_eq_one n hn θ, one_smul]
  have hc2 : 2 * Real.sin θ ^ 2 = 1 - Real.cos (2 * θ) := by
    rw [Real.cos_two_mul', Real.cos_sq']
    ring
  rw [hc2]

theorem quatAdjointMatrix_quatAxisAngle_sub_transpose (n : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    quatAdjointMatrix (quatAxisAngle n θ) -
        (quatAdjointMatrix (quatAxisAngle n θ)).transpose =
      (2 * Real.sin (2 * θ)) • hatMatrix n := by
  rw [quatAdjointMatrix_sub_transpose, quatAxisAngle_zero_coord, quatImagPart_quatAxisAngle,
    hatMatrix_smul, smul_smul, Real.sin_two_mul]
  ring_nf

theorem trace_quatAdjointMatrix_quatAxisAngle (n : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    Matrix.trace (quatAdjointMatrix (quatAxisAngle n θ)) =
      3 * Real.cos θ ^ 2 - ‖n‖ ^ 2 * Real.sin θ ^ 2 := by
  rw [trace_quatAdjointMatrix_eq_four_mul_sq_sub_norm_sq, norm_sq_quatAxisAngle,
    quatAxisAngle_zero_coord]
  ring

theorem trace_quatAdjointMatrix_quatAxisAngle_of_norm_eq_one (n : EuclideanSpace ℝ (Fin 3))
    (hn : ‖n‖ = 1) (θ : ℝ) :
    Matrix.trace (quatAdjointMatrix (quatAxisAngle n θ)) = 1 + 2 * Real.cos (2 * θ) := by
  rw [trace_quatAdjointMatrix_quatAxisAngle, hn, one_pow, one_mul,
    Real.cos_two_mul', Real.sin_sq]
  ring

theorem quatAdjointMatrix_quatAxisAngle_mem_specialOrthogonalGroup_of_norm_eq_one
    (n : EuclideanSpace ℝ (Fin 3)) (hn : ‖n‖ = 1) (θ : ℝ) :
    quatAdjointMatrix (quatAxisAngle n θ) ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  quatAdjointMatrix_mem_specialOrthogonalGroup_of_norm_eq_one
    (quatAxisAngle n θ) (norm_quatAxisAngle_of_norm_eq_one n hn θ)

theorem exists_su2_su2AdjointMatrix_eq_quatAxisAngle_of_norm_eq_one
    (n : EuclideanSpace ℝ (Fin 3)) (hn : ‖n‖ = 1) (θ : ℝ) :
    ∃ U : SpecialUnitaryGroup 2,
      toR4 U = quatAxisAngle n θ ∧
        su2AdjointMatrix U = quatAdjointMatrix (quatAxisAngle n θ) := by
  obtain ⟨U, hU⟩ :=
    toR4_surjective_sphere (quatAxisAngle n θ) (norm_quatAxisAngle_of_norm_eq_one n hn θ)
  exact ⟨U, hU, by unfold su2AdjointMatrix; rw [hU]⟩

theorem rotMatrixX_neg (α : ℝ) :
    rotMatrixX (-α) = (rotMatrixX α).transpose := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotMatrixX, Matrix.transpose_apply, Real.cos_neg, Real.sin_neg]

theorem rotMatrixY_neg (α : ℝ) :
    rotMatrixY (-α) = (rotMatrixY α).transpose := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotMatrixY, Matrix.transpose_apply, Real.cos_neg, Real.sin_neg]

theorem rotMatrixZ_neg (α : ℝ) :
    rotMatrixZ (-α) = (rotMatrixZ α).transpose := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotMatrixZ, Matrix.transpose_apply, Real.cos_neg, Real.sin_neg]

theorem rotMatrixX_mul_transpose (α : ℝ) :
    rotMatrixX α * (rotMatrixX α).transpose = 1 := by
  rw [← rotMatrixX_neg, ← rotMatrixX_add, add_neg_cancel, rotMatrixX_zero]

theorem rotMatrixY_mul_transpose (α : ℝ) :
    rotMatrixY α * (rotMatrixY α).transpose = 1 := by
  rw [← rotMatrixY_neg, ← rotMatrixY_add, add_neg_cancel, rotMatrixY_zero]

theorem rotMatrixZ_mul_transpose (α : ℝ) :
    rotMatrixZ α * (rotMatrixZ α).transpose = 1 := by
  rw [← rotMatrixZ_neg, ← rotMatrixZ_add, add_neg_cancel, rotMatrixZ_zero]

theorem det_rotMatrixX (α : ℝ) : (rotMatrixX α).det = 1 := by
  have hhalf : α = 2 * (α / 2) := by ring
  rw [hhalf, ← quatAdjointMatrix_quatRotX]
  exact det_quatAdjointMatrix_of_norm_eq_one (quatRotX (α / 2)) (norm_quatRotX (α / 2))

theorem det_rotMatrixY (α : ℝ) : (rotMatrixY α).det = 1 := by
  have hhalf : α = 2 * (α / 2) := by ring
  rw [hhalf, ← quatAdjointMatrix_quatRotY]
  exact det_quatAdjointMatrix_of_norm_eq_one (quatRotY (α / 2)) (norm_quatRotY (α / 2))

theorem det_rotMatrixZ (α : ℝ) : (rotMatrixZ α).det = 1 := by
  have hhalf : α = 2 * (α / 2) := by ring
  rw [hhalf, ← quatAdjointMatrix_quatRotZ]
  exact det_quatAdjointMatrix_of_norm_eq_one (quatRotZ (α / 2)) (norm_quatRotZ (α / 2))

theorem rotMatrixX_mem_specialOrthogonalGroup (α : ℝ) :
    rotMatrixX α ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have hhalf : α = 2 * (α / 2) := by ring
  rw [hhalf, ← quatAdjointMatrix_quatRotX]
  exact quatAdjointMatrix_mem_specialOrthogonalGroup_of_norm_eq_one
    (quatRotX (α / 2)) (norm_quatRotX (α / 2))

theorem rotMatrixY_mem_specialOrthogonalGroup (α : ℝ) :
    rotMatrixY α ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have hhalf : α = 2 * (α / 2) := by ring
  rw [hhalf, ← quatAdjointMatrix_quatRotY]
  exact quatAdjointMatrix_mem_specialOrthogonalGroup_of_norm_eq_one
    (quatRotY (α / 2)) (norm_quatRotY (α / 2))

theorem rotMatrixZ_mem_specialOrthogonalGroup (α : ℝ) :
    rotMatrixZ α ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have hhalf : α = 2 * (α / 2) := by ring
  rw [hhalf, ← quatAdjointMatrix_quatRotZ]
  exact quatAdjointMatrix_mem_specialOrthogonalGroup_of_norm_eq_one
    (quatRotZ (α / 2)) (norm_quatRotZ (α / 2))

theorem exists_su2_su2AdjointMatrix_eq_rotMatrixX (α : ℝ) :
    ∃ U : SpecialUnitaryGroup 2, su2AdjointMatrix U = rotMatrixX α := by
  refine ⟨u1Subgroup (α / 2), ?_⟩
  rw [su2AdjointMatrix_u1Subgroup]
  ring_nf

theorem exists_su2_su2AdjointMatrix_eq_rotMatrixY (α : ℝ) :
    ∃ U : SpecialUnitaryGroup 2, su2AdjointMatrix U = rotMatrixY α := by
  obtain ⟨U, hU⟩ := toR4_surjective_sphere (quatRotY (α / 2)) (norm_quatRotY (α / 2))
  refine ⟨U, ?_⟩
  unfold su2AdjointMatrix
  rw [hU, quatAdjointMatrix_quatRotY]
  ring_nf

theorem exists_su2_su2AdjointMatrix_eq_rotMatrixZ (α : ℝ) :
    ∃ U : SpecialUnitaryGroup 2, su2AdjointMatrix U = rotMatrixZ α := by
  obtain ⟨U, hU⟩ := toR4_surjective_sphere (quatRotZ (α / 2)) (norm_quatRotZ (α / 2))
  refine ⟨U, ?_⟩
  unfold su2AdjointMatrix
  rw [hU, quatAdjointMatrix_quatRotZ]
  ring_nf

theorem exists_su2_su2AdjointMatrix_eq_eulerZYX (α β γ : ℝ) :
    ∃ U : SpecialUnitaryGroup 2,
      su2AdjointMatrix U = rotMatrixZ α * rotMatrixY β * rotMatrixX γ := by
  obtain ⟨Uz, hUz⟩ := exists_su2_su2AdjointMatrix_eq_rotMatrixZ α
  obtain ⟨Uy, hUy⟩ := exists_su2_su2AdjointMatrix_eq_rotMatrixY β
  obtain ⟨Ux, hUx⟩ := exists_su2_su2AdjointMatrix_eq_rotMatrixX γ
  refine ⟨Uz * Uy * Ux, ?_⟩
  rw [su2AdjointMatrix_mul, su2AdjointMatrix_mul, hUz, hUy, hUx]

theorem norm_quatAxisAngle_two_smul_e3Basis0_pi_div_two :
    ‖quatAxisAngle ((2 : ℝ) • e3Basis0) (Real.pi / 2)‖ = 2 := by
  have hsq : ‖quatAxisAngle ((2 : ℝ) • e3Basis0) (Real.pi / 2)‖ ^ 2 = 2 ^ 2 := by
    rw [norm_sq_quatAxisAngle, norm_smul, norm_e3Basis0]
    simp
  have hnonneg : 0 ≤ ‖quatAxisAngle ((2 : ℝ) • e3Basis0) (Real.pi / 2)‖ := norm_nonneg _
  nlinarith

theorem norm_quatAxisAngle_two_smul_e3Basis0_pi_div_two_ne_one :
    ‖quatAxisAngle ((2 : ℝ) • e3Basis0) (Real.pi / 2)‖ ≠ 1 := by
  rw [norm_quatAxisAngle_two_smul_e3Basis0_pi_div_two]
  norm_num

theorem trace_quatAdjointMatrix_quatAxisAngle_two_smul_e3Basis0_pi_div_two :
    Matrix.trace (quatAdjointMatrix (quatAxisAngle ((2 : ℝ) • e3Basis0) (Real.pi / 2))) =
      -4 := by
  rw [trace_quatAdjointMatrix_quatAxisAngle, norm_smul, norm_e3Basis0]
  simp
  ring

theorem trace_quatAdjointMatrix_quatAxisAngle_two_smul_e3Basis0_pi_div_two_ne :
    Matrix.trace (quatAdjointMatrix (quatAxisAngle ((2 : ℝ) • e3Basis0) (Real.pi / 2))) ≠
      1 + 2 * Real.cos (2 * (Real.pi / 2)) := by
  rw [trace_quatAdjointMatrix_quatAxisAngle_two_smul_e3Basis0_pi_div_two]
  have hpi : 2 * (Real.pi / 2) = Real.pi := by ring
  rw [hpi, Real.cos_pi]
  norm_num

theorem exists_unnormalized_axis_quatAxisAngle_norm_and_trace_ne :
    ∃ (n : EuclideanSpace ℝ (Fin 3)) (θ : ℝ),
      ‖n‖ ≠ 1 ∧
        ‖quatAxisAngle n θ‖ ≠ 1 ∧
        Matrix.trace (quatAdjointMatrix (quatAxisAngle n θ)) ≠
          1 + 2 * Real.cos (2 * θ) := by
  refine ⟨(2 : ℝ) • e3Basis0, Real.pi / 2, ?_,
    norm_quatAxisAngle_two_smul_e3Basis0_pi_div_two_ne_one,
    trace_quatAdjointMatrix_quatAxisAngle_two_smul_e3Basis0_pi_div_two_ne⟩
  rw [norm_smul, norm_e3Basis0]
  norm_num

theorem quatAdjointMatrix_quatAxisAngle_pi_div_two_sub_transpose_eq_zero
    (n : EuclideanSpace ℝ (Fin 3)) :
    quatAdjointMatrix (quatAxisAngle n (Real.pi / 2)) -
        (quatAdjointMatrix (quatAxisAngle n (Real.pi / 2))).transpose = 0 := by
  rw [quatAdjointMatrix_quatAxisAngle_sub_transpose]
  have hpi : 2 * (Real.pi / 2) = Real.pi := by ring
  rw [hpi, Real.sin_pi, mul_zero, zero_smul]

theorem quatAdjointMatrix_quatAxisAngle_neg_axis_pi_div_two
    (n : EuclideanSpace ℝ (Fin 3)) :
    quatAdjointMatrix (quatAxisAngle (-n) (Real.pi / 2)) =
      quatAdjointMatrix (quatAxisAngle n (Real.pi / 2)) := by
  have hneg : quatAxisAngle (-n) (Real.pi / 2) = -quatAxisAngle n (Real.pi / 2) := by
    ext i
    fin_cases i <;> simp [quatAxisAngle]
  rw [hneg, quatAdjointMatrix_neg]

theorem eq_smul_quatOne_add_pureImagQuat_quatImagPart (x : EuclideanSpace ℝ (Fin 4)) :
    x = x 0 • quatOne + pureImagQuat (quatImagPart x) := by
  ext i
  fin_cases i <;> simp [quatOne, pureImagQuat, quatImagPart]

theorem quatConj_eq_smul_quatOne_sub_pureImagQuat_quatImagPart
    (x : EuclideanSpace ℝ (Fin 4)) :
    quatConj x = x 0 • quatOne - pureImagQuat (quatImagPart x) := by
  ext i
  fin_cases i <;> simp [quatConj, quatOne, pureImagQuat, quatImagPart]

theorem quatImagPart_eq_zero_iff (x : EuclideanSpace ℝ (Fin 4)) :
    quatImagPart x = 0 ↔ x = x 0 • quatOne := by
  constructor
  · intro h
    conv_lhs => rw [eq_smul_quatOne_add_pureImagQuat_quatImagPart x]
    rw [h, pureImagQuat_zero, add_zero]
  · intro h
    conv_lhs => rw [h]
    rw [quatImagPart_smul, quatImagPart_quatOne, smul_zero]

theorem norm_quatImagPart_eq_zero_iff (x : EuclideanSpace ℝ (Fin 4)) :
    ‖quatImagPart x‖ = 0 ↔ x = x 0 • quatOne := by
  rw [norm_eq_zero, quatImagPart_eq_zero_iff]

theorem sq_zero_coord_le_norm_sq (x : EuclideanSpace ℝ (Fin 4)) :
    x 0 ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [norm_sq_eq_sq_add_norm_quatImagPart_sq]
  have h : 0 ≤ ‖quatImagPart x‖ ^ 2 := sq_nonneg _
  linarith

theorem abs_zero_coord_le_norm (x : EuclideanSpace ℝ (Fin 4)) :
    |x 0| ≤ ‖x‖ := by
  have hsq : |x 0| ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [sq_abs]
    exact sq_zero_coord_le_norm_sq x
  nlinarith [abs_nonneg (x 0), norm_nonneg x]

theorem abs_zero_coord_le_one_of_norm_eq_one {x : EuclideanSpace ℝ (Fin 4)}
    (hx : ‖x‖ = 1) :
    |x 0| ≤ 1 := by
  simpa [hx] using abs_zero_coord_le_norm x

theorem neg_one_le_zero_coord_of_norm_eq_one {x : EuclideanSpace ℝ (Fin 4)}
    (hx : ‖x‖ = 1) :
    -1 ≤ x 0 :=
  (abs_le.mp (abs_zero_coord_le_one_of_norm_eq_one hx)).1

theorem zero_coord_le_one_of_norm_eq_one {x : EuclideanSpace ℝ (Fin 4)}
    (hx : ‖x‖ = 1) :
    x 0 ≤ 1 :=
  (abs_le.mp (abs_zero_coord_le_one_of_norm_eq_one hx)).2

theorem norm_quatImagPart_sq_of_norm_eq_one {x : EuclideanSpace ℝ (Fin 4)}
    (hx : ‖x‖ = 1) :
    ‖quatImagPart x‖ ^ 2 = 1 - x 0 ^ 2 := by
  have h := norm_sq_eq_sq_add_norm_quatImagPart_sq x
  rw [hx, one_pow] at h
  linarith

theorem norm_quatImagPart_eq_sqrt_of_norm_eq_one {x : EuclideanSpace ℝ (Fin 4)}
    (hx : ‖x‖ = 1) :
    ‖quatImagPart x‖ = Real.sqrt (1 - x 0 ^ 2) := by
  rw [← norm_quatImagPart_sq_of_norm_eq_one hx, Real.sqrt_sq (norm_nonneg _)]

theorem quatImagPart_eq_zero_of_norm_eq_one_of_zero_coord_eq_one
    {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ = 1) (hx0 : x 0 = 1) :
    quatImagPart x = 0 := by
  rw [← norm_eq_zero]
  have h := norm_quatImagPart_sq_of_norm_eq_one hx
  rw [hx0, one_pow, sub_self] at h
  nlinarith [norm_nonneg (quatImagPart x)]

theorem eq_quatOne_of_norm_eq_one_of_zero_coord_eq_one
    {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ = 1) (hx0 : x 0 = 1) :
    x = quatOne := by
  have him := (quatImagPart_eq_zero_iff x).mp
    (quatImagPart_eq_zero_of_norm_eq_one_of_zero_coord_eq_one hx hx0)
  rw [him, hx0, one_smul]

theorem quatImagPart_eq_zero_of_norm_eq_one_of_zero_coord_eq_neg_one
    {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ = 1) (hx0 : x 0 = -1) :
    quatImagPart x = 0 := by
  rw [← norm_eq_zero]
  have h := norm_quatImagPart_sq_of_norm_eq_one hx
  rw [hx0] at h
  nlinarith [norm_nonneg (quatImagPart x)]

theorem eq_neg_quatOne_of_norm_eq_one_of_zero_coord_eq_neg_one
    {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ = 1) (hx0 : x 0 = -1) :
    x = -quatOne := by
  have him := (quatImagPart_eq_zero_iff x).mp
    (quatImagPart_eq_zero_of_norm_eq_one_of_zero_coord_eq_neg_one hx hx0)
  rw [him, hx0, neg_one_smul]

theorem eq_quatOne_or_neg_quatOne_of_norm_eq_one_of_quatImagPart_eq_zero
    {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ = 1) (him : quatImagPart x = 0) :
    x = quatOne ∨ x = -quatOne := by
  have hsq := norm_quatImagPart_sq_of_norm_eq_one hx
  rw [him, norm_zero] at hsq
  have hx0sq : x 0 ^ 2 = 1 ^ 2 := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx0sq with hx0 | hx0
  · exact Or.inl (eq_quatOne_of_norm_eq_one_of_zero_coord_eq_one hx hx0)
  · exact Or.inr (eq_neg_quatOne_of_norm_eq_one_of_zero_coord_eq_neg_one hx hx0)

noncomputable def quatPolarAngle (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  Real.arccos (x 0)

@[simp]
theorem quatPolarAngle_quatOne : quatPolarAngle quatOne = 0 := by
  simp [quatPolarAngle, quatOne]

@[simp]
theorem quatPolarAngle_neg_quatOne : quatPolarAngle (-quatOne) = Real.pi := by
  simp [quatPolarAngle, quatOne]

@[simp]
theorem quatPolarAngle_pureImagQuat (u : EuclideanSpace ℝ (Fin 3)) :
    quatPolarAngle (pureImagQuat u) = Real.pi / 2 := by
  simp [quatPolarAngle, pureImagQuat]

theorem quatPolarAngle_nonneg (x : EuclideanSpace ℝ (Fin 4)) :
    0 ≤ quatPolarAngle x :=
  Real.arccos_nonneg (x 0)

theorem quatPolarAngle_le_pi (x : EuclideanSpace ℝ (Fin 4)) :
    quatPolarAngle x ≤ Real.pi :=
  Real.arccos_le_pi (x 0)

theorem cos_quatPolarAngle_of_norm_eq_one {x : EuclideanSpace ℝ (Fin 4)}
    (hx : ‖x‖ = 1) :
    Real.cos (quatPolarAngle x) = x 0 :=
  Real.cos_arccos
    (neg_one_le_zero_coord_of_norm_eq_one hx)
    (zero_coord_le_one_of_norm_eq_one hx)

theorem sin_quatPolarAngle_of_norm_eq_one {x : EuclideanSpace ℝ (Fin 4)}
    (hx : ‖x‖ = 1) :
    Real.sin (quatPolarAngle x) = ‖quatImagPart x‖ := by
  unfold quatPolarAngle
  rw [Real.sin_arccos, norm_quatImagPart_eq_sqrt_of_norm_eq_one hx]

noncomputable def quatNormalizedImagAxis (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 3) :=
  ‖quatImagPart x‖⁻¹ • quatImagPart x

theorem quatNormalizedImagAxis_of_quatImagPart_eq_zero
    {x : EuclideanSpace ℝ (Fin 4)} (him : quatImagPart x = 0) :
    quatNormalizedImagAxis x = 0 := by
  simp [quatNormalizedImagAxis, him]

theorem norm_quatNormalizedImagAxis_of_quatImagPart_ne_zero
    {x : EuclideanSpace ℝ (Fin 4)} (him : quatImagPart x ≠ 0) :
    ‖quatNormalizedImagAxis x‖ = 1 := by
  have hnorm : ‖quatImagPart x‖ ≠ 0 := norm_ne_zero_iff.mpr him
  unfold quatNormalizedImagAxis
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hnorm]

theorem smul_quatNormalizedImagAxis (x : EuclideanSpace ℝ (Fin 4)) :
    ‖quatImagPart x‖ • quatNormalizedImagAxis x = quatImagPart x := by
  by_cases him : quatImagPart x = 0
  · simp [quatNormalizedImagAxis, him]
  · have hnorm : ‖quatImagPart x‖ ≠ 0 := norm_ne_zero_iff.mpr him
    unfold quatNormalizedImagAxis
    rw [smul_smul, mul_inv_cancel₀ hnorm, one_smul]

theorem eq_quatAxisAngle_quatNormalizedImagAxis_of_norm_eq_one
    {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ = 1) :
    x = quatAxisAngle (quatNormalizedImagAxis x) (quatPolarAngle x) := by
  rw [quatAxisAngle_eq_smul_quatOne_add_smul_pureImagQuat,
    cos_quatPolarAngle_of_norm_eq_one hx, sin_quatPolarAngle_of_norm_eq_one hx,
    ← pureImagQuat_smul, smul_quatNormalizedImagAxis]
  exact eq_smul_quatOne_add_pureImagQuat_quatImagPart x

noncomputable def quatUnitAxis (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 3) :=
  if quatImagPart x = 0 then e3Basis0 else quatNormalizedImagAxis x

theorem quatUnitAxis_of_quatImagPart_eq_zero {x : EuclideanSpace ℝ (Fin 4)}
    (him : quatImagPart x = 0) :
    quatUnitAxis x = e3Basis0 := by
  simp [quatUnitAxis, him]

theorem quatUnitAxis_of_quatImagPart_ne_zero {x : EuclideanSpace ℝ (Fin 4)}
    (him : quatImagPart x ≠ 0) :
    quatUnitAxis x = quatNormalizedImagAxis x := by
  simp [quatUnitAxis, him]

@[simp]
theorem quatUnitAxis_quatOne : quatUnitAxis quatOne = e3Basis0 := by
  simp [quatUnitAxis, quatImagPart_quatOne]

@[simp]
theorem quatUnitAxis_neg_quatOne : quatUnitAxis (-quatOne) = e3Basis0 := by
  simp [quatUnitAxis, quatImagPart_neg, quatImagPart_quatOne]

@[simp]
theorem norm_quatUnitAxis (x : EuclideanSpace ℝ (Fin 4)) :
    ‖quatUnitAxis x‖ = 1 := by
  unfold quatUnitAxis
  split_ifs with him
  · exact norm_e3Basis0
  · exact norm_quatNormalizedImagAxis_of_quatImagPart_ne_zero him

theorem smul_quatUnitAxis (x : EuclideanSpace ℝ (Fin 4)) :
    ‖quatImagPart x‖ • quatUnitAxis x = quatImagPart x := by
  unfold quatUnitAxis
  split_ifs with him
  · simp [him]
  · exact smul_quatNormalizedImagAxis x

theorem eq_quatAxisAngle_quatUnitAxis_of_norm_eq_one
    {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ = 1) :
    x = quatAxisAngle (quatUnitAxis x) (quatPolarAngle x) := by
  rw [quatAxisAngle_eq_smul_quatOne_add_smul_pureImagQuat,
    cos_quatPolarAngle_of_norm_eq_one hx, sin_quatPolarAngle_of_norm_eq_one hx,
    ← pureImagQuat_smul, smul_quatUnitAxis]
  exact eq_smul_quatOne_add_pureImagQuat_quatImagPart x

theorem exists_unit_axis_angle_of_norm_eq_one {x : EuclideanSpace ℝ (Fin 4)}
    (hx : ‖x‖ = 1) :
    ∃ (n : EuclideanSpace ℝ (Fin 3)) (θ : ℝ),
      ‖n‖ = 1 ∧ 0 ≤ θ ∧ θ ≤ Real.pi ∧ x = quatAxisAngle n θ :=
  ⟨quatUnitAxis x, quatPolarAngle x, norm_quatUnitAxis x,
    quatPolarAngle_nonneg x, quatPolarAngle_le_pi x,
    eq_quatAxisAngle_quatUnitAxis_of_norm_eq_one hx⟩

theorem toR4_eq_quatAxisAngle_quatUnitAxis (U : SpecialUnitaryGroup 2) :
    toR4 U = quatAxisAngle (quatUnitAxis (toR4 U)) (quatPolarAngle (toR4 U)) :=
  eq_quatAxisAngle_quatUnitAxis_of_norm_eq_one (norm_toR4 U)

theorem exists_unit_axis_angle_toR4 (U : SpecialUnitaryGroup 2) :
    ∃ (n : EuclideanSpace ℝ (Fin 3)) (θ : ℝ),
      ‖n‖ = 1 ∧ 0 ≤ θ ∧ θ ≤ Real.pi ∧
        toR4 U = quatAxisAngle n θ ∧
        su2AdjointMatrix U = quatAdjointMatrix (quatAxisAngle n θ) := by
  refine ⟨quatUnitAxis (toR4 U), quatPolarAngle (toR4 U),
    norm_quatUnitAxis (toR4 U), quatPolarAngle_nonneg (toR4 U),
    quatPolarAngle_le_pi (toR4 U), toR4_eq_quatAxisAngle_quatUnitAxis U, ?_⟩
  unfold su2AdjointMatrix
  rw [← toR4_eq_quatAxisAngle_quatUnitAxis U]

theorem su2AdjointMatrix_eq_euler_rodrigues_quatUnitAxis (U : SpecialUnitaryGroup 2) :
    su2AdjointMatrix U =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        Real.sin (2 * quatPolarAngle (toR4 U)) • hatMatrix (quatUnitAxis (toR4 U)) +
        (1 - Real.cos (2 * quatPolarAngle (toR4 U))) •
          (hatMatrix (quatUnitAxis (toR4 U)) * hatMatrix (quatUnitAxis (toR4 U))) := by
  unfold su2AdjointMatrix
  conv_lhs => rw [toR4_eq_quatAxisAngle_quatUnitAxis U]
  exact quatAdjointMatrix_quatAxisAngle_of_norm_eq_one (quatUnitAxis (toR4 U))
    (norm_quatUnitAxis (toR4 U)) (quatPolarAngle (toR4 U))

theorem trace_su2AdjointMatrix_eq_one_add_two_cos_quatPolarAngle
    (U : SpecialUnitaryGroup 2) :
    Matrix.trace (su2AdjointMatrix U) =
      1 + 2 * Real.cos (2 * quatPolarAngle (toR4 U)) := by
  unfold su2AdjointMatrix
  conv_lhs => rw [toR4_eq_quatAxisAngle_quatUnitAxis U]
  exact trace_quatAdjointMatrix_quatAxisAngle_of_norm_eq_one (quatUnitAxis (toR4 U))
    (norm_quatUnitAxis (toR4 U)) (quatPolarAngle (toR4 U))

theorem quatMul_pureImagQuat_self (u : EuclideanSpace ℝ (Fin 3)) :
    quatMul (pureImagQuat u) (pureImagQuat u) = -(‖u‖ ^ 2) • quatOne := by
  rw [norm_sq_eq_sum_sq_r3]
  ext i
  fin_cases i <;> simp [quatMul, pureImagQuat, quatOne] <;> ring

theorem quatMul_pureImagQuat_self_of_norm_eq_one {u : EuclideanSpace ℝ (Fin 3)}
    (hu : ‖u‖ = 1) :
    quatMul (pureImagQuat u) (pureImagQuat u) = -quatOne := by
  rw [quatMul_pureImagQuat_self, hu, one_pow, neg_one_smul]

theorem pureImagQuat_eq_quatAxisAngle_pi_div_two (u : EuclideanSpace ℝ (Fin 3)) :
    pureImagQuat u = quatAxisAngle u (Real.pi / 2) :=
  (quatAxisAngle_pi_div_two u).symm

theorem quatAdjointR3_pureImagQuat (u v : EuclideanSpace ℝ (Fin 3)) :
    quatAdjointR3 (pureImagQuat u) v =
      (2 * @inner ℝ (EuclideanSpace ℝ (Fin 3)) _ u v) • u - (‖u‖ ^ 2) • v := by
  rw [norm_sq_eq_sum_sq_r3, inner_eq_sum_r3]
  ext i
  fin_cases i <;> simp [quatAdjointR3, pureImagQuat, quatMul, quatConj] <;> ring

theorem quatAdjointR3_pureImagQuat_of_norm_eq_one {u : EuclideanSpace ℝ (Fin 3)}
    (hu : ‖u‖ = 1) (v : EuclideanSpace ℝ (Fin 3)) :
    quatAdjointR3 (pureImagQuat u) v =
      (2 * @inner ℝ (EuclideanSpace ℝ (Fin 3)) _ u v) • u - v := by
  rw [quatAdjointR3_pureImagQuat, hu, one_pow, one_smul]

theorem quatAdjointMatrix_pureImagQuat (u : EuclideanSpace ℝ (Fin 3)) :
    quatAdjointMatrix (pureImagQuat u) =
      (‖u‖ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        (2 : ℝ) • (hatMatrix u * hatMatrix u) := by
  rw [quatAdjointMatrix_eq_add_hatMatrix_add_hatMatrix_sq, norm_pureImagQuat,
    pureImagQuat_zero_coord, mul_zero, zero_smul, add_zero, quatImagPart_pureImagQuat]

theorem quatAdjointMatrix_pureImagQuat_of_norm_eq_one {u : EuclideanSpace ℝ (Fin 3)}
    (hu : ‖u‖ = 1) :
    quatAdjointMatrix (pureImagQuat u) =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) + (2 : ℝ) • (hatMatrix u * hatMatrix u) := by
  rw [quatAdjointMatrix_pureImagQuat, hu, one_pow, one_smul]

theorem transpose_quatAdjointMatrix_pureImagQuat (u : EuclideanSpace ℝ (Fin 3)) :
    (quatAdjointMatrix (pureImagQuat u)).transpose =
      quatAdjointMatrix (pureImagQuat u) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatAdjointMatrix, pureImagQuat, Matrix.transpose_apply] <;> ring

theorem quatAdjointMatrix_pureImagQuat_mul_self_of_norm_eq_one
    {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) :
    quatAdjointMatrix (pureImagQuat u) * quatAdjointMatrix (pureImagQuat u) = 1 := by
  have hnorm : ‖pureImagQuat u‖ = 1 := by rw [norm_pureImagQuat, hu]
  calc
    quatAdjointMatrix (pureImagQuat u) * quatAdjointMatrix (pureImagQuat u) =
        quatAdjointMatrix (pureImagQuat u) *
          (quatAdjointMatrix (pureImagQuat u)).transpose := by
      rw [transpose_quatAdjointMatrix_pureImagQuat]
    _ = 1 := quatAdjointMatrix_mul_transpose_of_norm_eq_one (pureImagQuat u) hnorm

theorem trace_quatAdjointMatrix_pureImagQuat (u : EuclideanSpace ℝ (Fin 3)) :
    Matrix.trace (quatAdjointMatrix (pureImagQuat u)) = -(‖u‖ ^ 2) := by
  rw [trace_quatAdjointMatrix_eq_four_mul_sq_sub_norm_sq, pureImagQuat_zero_coord,
    norm_pureImagQuat]
  ring

theorem trace_quatAdjointMatrix_pureImagQuat_of_norm_eq_one
    {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) :
    Matrix.trace (quatAdjointMatrix (pureImagQuat u)) = -1 := by
  rw [trace_quatAdjointMatrix_pureImagQuat, hu, one_pow]

@[simp]
theorem quatNormalizedImagAxis_quatOne :
    quatNormalizedImagAxis quatOne = 0 := by
  simp [quatNormalizedImagAxis, quatImagPart_quatOne]

@[simp]
theorem quatNormalizedImagAxis_neg_quatOne :
    quatNormalizedImagAxis (-quatOne) = 0 := by
  simp [quatNormalizedImagAxis, quatImagPart_neg, quatImagPart_quatOne]

@[simp]
theorem norm_quatNormalizedImagAxis_quatOne :
    ‖quatNormalizedImagAxis quatOne‖ = 0 := by
  rw [quatNormalizedImagAxis_quatOne, norm_zero]

theorem norm_quatNormalizedImagAxis_quatOne_ne_one :
    ‖quatNormalizedImagAxis quatOne‖ ≠ 1 := by
  rw [norm_quatNormalizedImagAxis_quatOne]
  norm_num

theorem norm_quatNormalizedImagAxis_neg_quatOne_ne_one :
    ‖quatNormalizedImagAxis (-quatOne)‖ ≠ 1 := by
  rw [quatNormalizedImagAxis_neg_quatOne, norm_zero]
  norm_num

theorem exists_unit_quat_norm_quatNormalizedImagAxis_ne_one :
    ∃ x : EuclideanSpace ℝ (Fin 4),
      ‖x‖ = 1 ∧ ‖quatNormalizedImagAxis x‖ ≠ 1 :=
  ⟨quatOne, norm_quatOne, norm_quatNormalizedImagAxis_quatOne_ne_one⟩

def s2Basis0 : S2 :=
  ⟨e3Basis0, mem_sphere_zero_iff_norm.mpr norm_e3Basis0⟩

def s2Basis1 : S2 :=
  ⟨e3Basis1, mem_sphere_zero_iff_norm.mpr norm_e3Basis1⟩

def s2Basis2 : S2 :=
  ⟨e3Basis2, mem_sphere_zero_iff_norm.mpr norm_e3Basis2⟩

@[simp]
theorem s2Basis0_val : s2Basis0.val = e3Basis0 := rfl

@[simp]
theorem s2Basis1_val : s2Basis1.val = e3Basis1 := rfl

@[simp]
theorem s2Basis2_val : s2Basis2.val = e3Basis2 := rfl

theorem hopfSU2_one_eq_s2Basis0 : hopfSU2 1 = s2Basis0 := by
  apply Subtype.ext
  rw [hopfSU2_one]
  rfl

def s2Neg (u : S2) : S2 :=
  ⟨-u.val, by
    rw [mem_sphere_zero_iff_norm, norm_neg, mem_sphere_zero_iff_norm.mp u.2]⟩

@[simp]
theorem s2Neg_val (u : S2) : (s2Neg u).val = -u.val := rfl

@[simp]
theorem s2Neg_s2Neg (u : S2) : s2Neg (s2Neg u) = u :=
  Subtype.ext (neg_neg u.val)

theorem s3AdjointS2_s2Neg (q : S3) (u : S2) :
    s3AdjointS2 q (s2Neg u) = s2Neg (s3AdjointS2 q u) :=
  Subtype.ext (quatAdjointR3_neg_right q.val u.val)

theorem su2AdjointS2_s2Neg (A : SpecialUnitaryGroup 2) (u : S2) :
    su2AdjointS2 A (s2Neg u) = s2Neg (su2AdjointS2 A u) :=
  Subtype.ext (quatAdjointR3_neg_right (toR4 A) u.val)

def s3AxisAngle (u : S2) (θ : ℝ) : S3 :=
  ⟨quatAxisAngle u.val θ,
    mem_sphere_zero_iff_norm.mpr
      (norm_quatAxisAngle_of_norm_eq_one u.val (mem_sphere_zero_iff_norm.mp u.2) θ)⟩

@[simp]
theorem s3AxisAngle_val (u : S2) (θ : ℝ) :
    (s3AxisAngle u θ).val = quatAxisAngle u.val θ := rfl

def su2AxisAngle (u : S2) (θ : ℝ) : SpecialUnitaryGroup 2 :=
  mulEquivSphere.symm (s3AxisAngle u θ)

@[simp]
theorem mulEquivSphere_su2AxisAngle (u : S2) (θ : ℝ) :
    mulEquivSphere (su2AxisAngle u θ) = s3AxisAngle u θ :=
  mulEquivSphere.apply_symm_apply (s3AxisAngle u θ)

@[simp]
theorem toSphere_su2AxisAngle (u : S2) (θ : ℝ) :
    toSphere (su2AxisAngle u θ) = s3AxisAngle u θ :=
  mulEquivSphere.apply_symm_apply (s3AxisAngle u θ)

@[simp]
theorem toR4_su2AxisAngle (u : S2) (θ : ℝ) :
    toR4 (su2AxisAngle u θ) = quatAxisAngle u.val θ :=
  congrArg Subtype.val (toSphere_su2AxisAngle u θ)

theorem quatMul_s3AxisAngle (u : S2) (θ₁ θ₂ : ℝ) :
    quatMul (s3AxisAngle u θ₁).val (s3AxisAngle u θ₂).val =
      (s3AxisAngle u (θ₁ + θ₂)).val :=
  quatMul_quatAxisAngle_of_norm_eq_one u.val (mem_sphere_zero_iff_norm.mp u.2) θ₁ θ₂

theorem s3AxisAngle_add (u : S2) (θ₁ θ₂ : ℝ) :
    s3AxisAngle u (θ₁ + θ₂) = s3AxisAngle u θ₁ * s3AxisAngle u θ₂ :=
  Subtype.ext (quatMul_s3AxisAngle u θ₁ θ₂).symm

@[simp]
theorem s3AxisAngle_zero (u : S2) : s3AxisAngle u 0 = 1 :=
  Subtype.ext (quatAxisAngle_zero_angle u.val)

theorem s3AxisAngle_neg (u : S2) (θ : ℝ) :
    s3AxisAngle u (-θ) = (s3AxisAngle u θ)⁻¹ :=
  Subtype.ext (quatAxisAngle_neg_angle u.val θ)

theorem s3AxisAngle_inv (u : S2) (θ : ℝ) :
    (s3AxisAngle u θ)⁻¹ = s3AxisAngle u (-θ) :=
  (s3AxisAngle_neg u θ).symm

theorem s3AxisAngle_s2Neg (u : S2) (θ : ℝ) :
    s3AxisAngle (s2Neg u) θ = s3AxisAngle u (-θ) :=
  Subtype.ext (quatAxisAngle_neg_axis u.val θ)

theorem s3AxisAngle_s2Neg_neg (u : S2) (θ : ℝ) :
    s3AxisAngle (s2Neg u) (-θ) = s3AxisAngle u θ :=
  Subtype.ext (quatAxisAngle_neg_axis_neg_angle u.val θ)

theorem s3AxisAngle_comm (u : S2) (θ₁ θ₂ : ℝ) :
    s3AxisAngle u θ₁ * s3AxisAngle u θ₂ = s3AxisAngle u θ₂ * s3AxisAngle u θ₁ := by
  rw [← s3AxisAngle_add, ← s3AxisAngle_add, add_comm]

theorem su2AxisAngle_add (u : S2) (θ₁ θ₂ : ℝ) :
    su2AxisAngle u (θ₁ + θ₂) = su2AxisAngle u θ₁ * su2AxisAngle u θ₂ := by
  unfold su2AxisAngle
  rw [s3AxisAngle_add, map_mul]

@[simp]
theorem su2AxisAngle_zero (u : S2) : su2AxisAngle u 0 = 1 := by
  unfold su2AxisAngle
  rw [s3AxisAngle_zero, map_one]

theorem su2AxisAngle_pi (u : S2) : su2AxisAngle u Real.pi = negOne := by
  apply toR4_injective
  rw [toR4_su2AxisAngle, quatAxisAngle_pi]
  ext i
  fin_cases i <;> simp [toR4_negOne, quatOne]

theorem su2AxisAngle_neg (u : S2) (θ : ℝ) :
    su2AxisAngle u (-θ) = (su2AxisAngle u θ)⁻¹ := by
  unfold su2AxisAngle
  rw [s3AxisAngle_neg, map_inv]

theorem su2AxisAngle_inv (u : S2) (θ : ℝ) :
    (su2AxisAngle u θ)⁻¹ = su2AxisAngle u (-θ) :=
  (su2AxisAngle_neg u θ).symm

theorem su2AxisAngle_s2Neg (u : S2) (θ : ℝ) :
    su2AxisAngle (s2Neg u) θ = su2AxisAngle u (-θ) := by
  unfold su2AxisAngle
  rw [s3AxisAngle_s2Neg]

theorem su2AxisAngle_s2Neg_neg (u : S2) (θ : ℝ) :
    su2AxisAngle (s2Neg u) (-θ) = su2AxisAngle u θ := by
  unfold su2AxisAngle
  rw [s3AxisAngle_s2Neg_neg]

theorem su2AxisAngle_comm (u : S2) (θ₁ θ₂ : ℝ) :
    su2AxisAngle u θ₁ * su2AxisAngle u θ₂ = su2AxisAngle u θ₂ * su2AxisAngle u θ₁ := by
  rw [← su2AxisAngle_add, ← su2AxisAngle_add, add_comm]

theorem su2AxisAngle_s2Basis0 (θ : ℝ) :
    su2AxisAngle s2Basis0 θ = u1Subgroup θ := by
  apply toR4_injective
  rw [toR4_su2AxisAngle, s2Basis0_val, quatAxisAngle_e3Basis0,
    toR4_u1Subgroup_eq_quatRotX]

theorem su2AxisAngle_s2Basis0_pi_div_two :
    su2AxisAngle s2Basis0 (Real.pi / 2) = pauliI := by
  rw [su2AxisAngle_s2Basis0, u1Subgroup_pi_div_two]

theorem su2AxisAngle_s2Basis1_pi_div_two :
    su2AxisAngle s2Basis1 (Real.pi / 2) = pauliJ := by
  apply toR4_injective
  rw [toR4_su2AxisAngle, s2Basis1_val, quatAxisAngle_e3Basis1, quatRotY_pi_div_two]

theorem quatAdjointR3_s3AxisAngle_self (u : S2) (θ : ℝ) :
    quatAdjointR3 (s3AxisAngle u θ).val u.val = u.val :=
  quatAdjointR3_quatAxisAngle_self_of_norm_eq_one u.val
    (mem_sphere_zero_iff_norm.mp u.2) θ

@[simp]
theorem s3AdjointS2_s3AxisAngle_self (u : S2) (θ : ℝ) :
    s3AdjointS2 (s3AxisAngle u θ) u = u :=
  Subtype.ext (quatAdjointR3_s3AxisAngle_self u θ)

theorem quatAdjointR3_toR4_su2AxisAngle_self (u : S2) (θ : ℝ) :
    quatAdjointR3 (toR4 (su2AxisAngle u θ)) u.val = u.val := by
  rw [toR4_su2AxisAngle]
  exact quatAdjointR3_s3AxisAngle_self u θ

@[simp]
theorem su2AdjointS2_su2AxisAngle_self (u : S2) (θ : ℝ) :
    su2AdjointS2 (su2AxisAngle u θ) u = u :=
  Subtype.ext (quatAdjointR3_toR4_su2AxisAngle_self u θ)

theorem quatAdjointMatrix_quatAxisAngle_mulVec_self_of_norm_eq_one
    (n : EuclideanSpace ℝ (Fin 3)) (hn : ‖n‖ = 1) (θ : ℝ) :
    (quatAdjointMatrix (quatAxisAngle n θ)).mulVec (fun j => n j) = fun j => n j := by
  ext i
  rw [← quatAdjointR3_apply_eq_mulVec,
    quatAdjointR3_quatAxisAngle_self_of_norm_eq_one n hn θ]

theorem quatAdjointMatrix_s3AxisAngle_mulVec_self (u : S2) (θ : ℝ) :
    (quatAdjointMatrix (s3AxisAngle u θ).val).mulVec (fun j => u.val j) =
      fun j => u.val j :=
  quatAdjointMatrix_quatAxisAngle_mulVec_self_of_norm_eq_one u.val
    (mem_sphere_zero_iff_norm.mp u.2) θ

theorem su2AdjointMatrix_su2AxisAngle_mulVec_self (u : S2) (θ : ℝ) :
    (su2AdjointMatrix (su2AxisAngle u θ)).mulVec (fun j => u.val j) =
      fun j => u.val j := by
  unfold su2AdjointMatrix
  rw [toR4_su2AxisAngle]
  exact quatAdjointMatrix_s3AxisAngle_mulVec_self u θ

theorem su2AdjointMatrix_su2AxisAngle (u : S2) (θ : ℝ) :
    su2AdjointMatrix (su2AxisAngle u θ) = quatAdjointMatrix (quatAxisAngle u.val θ) := by
  unfold su2AdjointMatrix
  rw [toR4_su2AxisAngle]

theorem su2AdjointMatrix_su2AxisAngle_eq_euler_rodrigues (u : S2) (θ : ℝ) :
    su2AdjointMatrix (su2AxisAngle u θ) =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        Real.sin (2 * θ) • hatMatrix u.val +
        (1 - Real.cos (2 * θ)) • (hatMatrix u.val * hatMatrix u.val) := by
  rw [su2AdjointMatrix_su2AxisAngle]
  exact quatAdjointMatrix_quatAxisAngle_of_norm_eq_one u.val
    (mem_sphere_zero_iff_norm.mp u.2) θ

theorem su2AdjointMatrix_su2AxisAngle_half_eq_euler_rodrigues (u : S2) (θ : ℝ) :
    su2AdjointMatrix (su2AxisAngle u (θ / 2)) =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        Real.sin θ • hatMatrix u.val +
        (1 - Real.cos θ) • (hatMatrix u.val * hatMatrix u.val) := by
  rw [su2AdjointMatrix_su2AxisAngle_eq_euler_rodrigues]
  have h : 2 * (θ / 2) = θ := by ring
  rw [h]

theorem trace_quatAdjointMatrix_s3AxisAngle (u : S2) (θ : ℝ) :
    Matrix.trace (quatAdjointMatrix (s3AxisAngle u θ).val) =
      1 + 2 * Real.cos (2 * θ) :=
  trace_quatAdjointMatrix_quatAxisAngle_of_norm_eq_one u.val
    (mem_sphere_zero_iff_norm.mp u.2) θ

theorem trace_su2AdjointMatrix_su2AxisAngle (u : S2) (θ : ℝ) :
    Matrix.trace (su2AdjointMatrix (su2AxisAngle u θ)) =
      1 + 2 * Real.cos (2 * θ) := by
  rw [su2AdjointMatrix_su2AxisAngle]
  exact trace_quatAdjointMatrix_s3AxisAngle u θ

theorem trace_quatAdjointMatrix_s3AxisAngle_half (u : S2) (θ : ℝ) :
    Matrix.trace (quatAdjointMatrix (s3AxisAngle u (θ / 2)).val) =
      1 + 2 * Real.cos θ := by
  rw [trace_quatAdjointMatrix_s3AxisAngle]
  have h : 2 * (θ / 2) = θ := by ring
  rw [h]

theorem trace_su2AdjointMatrix_su2AxisAngle_half (u : S2) (θ : ℝ) :
    Matrix.trace (su2AdjointMatrix (su2AxisAngle u (θ / 2))) =
      1 + 2 * Real.cos θ := by
  rw [trace_su2AdjointMatrix_su2AxisAngle]
  have h : 2 * (θ / 2) = θ := by ring
  rw [h]

theorem arccos_trace_quatAdjointMatrix_s3AxisAngle_half (u : S2) {θ : ℝ}
    (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi) :
    Real.arccos
        ((Matrix.trace (quatAdjointMatrix (s3AxisAngle u (θ / 2)).val) - 1) / 2) =
      θ := by
  rw [trace_quatAdjointMatrix_s3AxisAngle_half]
  have hcos : (1 + 2 * Real.cos θ - 1) / 2 = Real.cos θ := by ring
  rw [hcos, Real.arccos_cos h0 hpi]

theorem arccos_trace_su2AdjointMatrix_su2AxisAngle_half (u : S2) {θ : ℝ}
    (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi) :
    Real.arccos
        ((Matrix.trace (su2AdjointMatrix (su2AxisAngle u (θ / 2))) - 1) / 2) =
      θ := by
  rw [trace_su2AdjointMatrix_su2AxisAngle_half]
  have hcos : (1 + 2 * Real.cos θ - 1) / 2 = Real.cos θ := by ring
  rw [hcos, Real.arccos_cos h0 hpi]

theorem arccos_trace_su2AdjointMatrix_su2AxisAngle (u : S2) {θ : ℝ}
    (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi / 2) :
    Real.arccos ((Matrix.trace (su2AdjointMatrix (su2AxisAngle u θ)) - 1) / 2) =
      2 * θ := by
  rw [trace_su2AdjointMatrix_su2AxisAngle]
  have hcos : (1 + 2 * Real.cos (2 * θ) - 1) / 2 = Real.cos (2 * θ) := by ring
  rw [hcos]
  exact Real.arccos_cos (by linarith) (by linarith)

theorem quatMul_quatAxisAngle_quatConj (q : EuclideanSpace ℝ (Fin 4))
    (n : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    quatMul (quatMul q (quatAxisAngle n θ)) (quatConj q) =
      (‖q‖ ^ 2 * Real.cos θ) • quatOne +
        Real.sin θ • pureImagQuat (quatAdjointR3 q n) := by
  rw [quatAxisAngle_eq_smul_quatOne_add_smul_pureImagQuat, quatMul_add_right,
    quatMul_add_left, quatMul_smul, smul_quatMul, quatMul_quatOne,
    quatMul_quatConj_self_eq_norm_sq_smul_quatOne, quatMul_smul, smul_quatMul,
    quatMul_pureImagQuat_quatConj, smul_smul, mul_comm (Real.cos θ)]

theorem quatMul_quatAxisAngle_quatConj_of_norm_eq_one
    {q : EuclideanSpace ℝ (Fin 4)} (hq : ‖q‖ = 1)
    (n : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    quatMul (quatMul q (quatAxisAngle n θ)) (quatConj q) =
      quatAxisAngle (quatAdjointR3 q n) θ := by
  rw [quatMul_quatAxisAngle_quatConj, hq, one_pow, one_mul,
    ← quatAxisAngle_eq_smul_quatOne_add_smul_pureImagQuat]

theorem quatMul_quatMul_quatAxisAngle_quatConj_of_norm_eq_one
    {q : EuclideanSpace ℝ (Fin 4)} (hq : ‖q‖ = 1)
    (n : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    quatMul q (quatMul (quatAxisAngle n θ) (quatConj q)) =
      quatAxisAngle (quatAdjointR3 q n) θ := by
  rw [← quatMul_assoc]
  exact quatMul_quatAxisAngle_quatConj_of_norm_eq_one hq n θ

theorem quatMul_s3AxisAngle_quatConj (q : S3) (u : S2) (θ : ℝ) :
    quatMul q.val (quatMul (s3AxisAngle u θ).val (quatConj q.val)) =
      (s3AxisAngle (s3AdjointS2 q u) θ).val :=
  quatMul_quatMul_quatAxisAngle_quatConj_of_norm_eq_one
    (mem_sphere_zero_iff_norm.mp q.2) u.val θ

theorem s3AxisAngle_conj (q : S3) (u : S2) (θ : ℝ) :
    q * s3AxisAngle u θ * q⁻¹ = s3AxisAngle (s3AdjointS2 q u) θ := by
  apply Subtype.ext
  exact quatMul_quatAxisAngle_quatConj_of_norm_eq_one
    (mem_sphere_zero_iff_norm.mp q.2) u.val θ

theorem su2AxisAngle_conj (A : SpecialUnitaryGroup 2) (u : S2) (θ : ℝ) :
    A * su2AxisAngle u θ * A⁻¹ = su2AxisAngle (su2AdjointS2 A u) θ := by
  apply toSphere_injective
  rw [toSphere_mul, toSphere_mul, toSphere_inv, toSphere_su2AxisAngle,
    toSphere_su2AxisAngle]
  exact s3AxisAngle_conj (toSphere A) u θ

theorem su2AdjointMatrix_su2AxisAngle_conj (A : SpecialUnitaryGroup 2) (u : S2) (θ : ℝ) :
    su2AdjointMatrix A * su2AdjointMatrix (su2AxisAngle u θ) *
        (su2AdjointMatrix A).transpose =
      su2AdjointMatrix (su2AxisAngle (su2AdjointS2 A u) θ) := by
  rw [← su2AdjointMatrix_inv, ← su2AdjointMatrix_mul, ← su2AdjointMatrix_mul,
    su2AxisAngle_conj]

theorem u1Subgroup_conj_eq_su2AxisAngle_hopfSU2 (A : SpecialUnitaryGroup 2) (θ : ℝ) :
    A * u1Subgroup θ * A⁻¹ = su2AxisAngle (hopfSU2 A) θ := by
  rw [← su2AxisAngle_s2Basis0, su2AxisAngle_conj, ← hopfSU2_one_eq_s2Basis0,
    ← hopfSU2_eq_su2AdjointS2_one]

theorem quatAdjointR3_s3AxisAngle (u : S2) (v : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    quatAdjointR3 (s3AxisAngle u θ).val v =
      Real.cos (2 * θ) • v +
        ((1 - Real.cos (2 * θ)) * @inner ℝ (EuclideanSpace ℝ (Fin 3)) _ u.val v) • u.val +
        Real.sin (2 * θ) • cross3 u.val v :=
  quatAdjointR3_quatAxisAngle_of_norm_eq_one u.val v
    (mem_sphere_zero_iff_norm.mp u.2) θ

theorem quatAdjointR3_s3AxisAngle_half (u : S2) (v : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    quatAdjointR3 (s3AxisAngle u (θ / 2)).val v =
      Real.cos θ • v +
        ((1 - Real.cos θ) * @inner ℝ (EuclideanSpace ℝ (Fin 3)) _ u.val v) • u.val +
        Real.sin θ • cross3 u.val v := by
  rw [quatAdjointR3_s3AxisAngle]
  have h : 2 * (θ / 2) = θ := by ring
  rw [h]

theorem quatAdjointR3_toR4_su2AxisAngle_half (u : S2) (v : EuclideanSpace ℝ (Fin 3))
    (θ : ℝ) :
    quatAdjointR3 (toR4 (su2AxisAngle u (θ / 2))) v =
      Real.cos θ • v +
        ((1 - Real.cos θ) * @inner ℝ (EuclideanSpace ℝ (Fin 3)) _ u.val v) • u.val +
        Real.sin θ • cross3 u.val v := by
  rw [toR4_su2AxisAngle]
  exact quatAdjointR3_s3AxisAngle_half u v θ

theorem inner_axis_quatAdjointR3_quatAxisAngle (n v : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    @inner ℝ (EuclideanSpace ℝ (Fin 3)) _ n (quatAdjointR3 (quatAxisAngle n θ) v) =
      ‖quatAxisAngle n θ‖ ^ 2 * @inner ℝ (EuclideanSpace ℝ (Fin 3)) _ n v := by
  rw [inner_eq_sum_r3, inner_eq_sum_r3, norm_sq_eq_sum_sq]
  simp [quatAdjointR3, quatAxisAngle, pureImagQuat, quatMul, quatConj]
  ring

theorem inner_axis_quatAdjointR3_s3AxisAngle (u : S2) (v : EuclideanSpace ℝ (Fin 3))
    (θ : ℝ) :
    @inner ℝ (EuclideanSpace ℝ (Fin 3)) _ u.val
        (quatAdjointR3 (s3AxisAngle u θ).val v) =
      @inner ℝ (EuclideanSpace ℝ (Fin 3)) _ u.val v := by
  rw [s3AxisAngle_val, inner_axis_quatAdjointR3_quatAxisAngle,
    norm_sq_quatAxisAngle_of_norm_eq_one u.val (mem_sphere_zero_iff_norm.mp u.2) θ,
    one_mul]

theorem quatAdjointR3_s3AxisAngle_of_inner_eq_zero (u : S2)
    {v : EuclideanSpace ℝ (Fin 3)}
    (hperp : @inner ℝ (EuclideanSpace ℝ (Fin 3)) _ u.val v = 0) (θ : ℝ) :
    quatAdjointR3 (s3AxisAngle u θ).val v =
      Real.cos (2 * θ) • v + Real.sin (2 * θ) • cross3 u.val v := by
  rw [quatAdjointR3_s3AxisAngle, hperp, mul_zero, zero_smul, add_zero]

theorem quatAdjointR3_s3AxisAngle_half_of_inner_eq_zero (u : S2)
    {v : EuclideanSpace ℝ (Fin 3)}
    (hperp : @inner ℝ (EuclideanSpace ℝ (Fin 3)) _ u.val v = 0) (θ : ℝ) :
    quatAdjointR3 (s3AxisAngle u (θ / 2)).val v =
      Real.cos θ • v + Real.sin θ • cross3 u.val v := by
  rw [quatAdjointR3_s3AxisAngle_half, hperp, mul_zero, zero_smul, add_zero]

theorem inner_self_quatAdjointR3_quatAxisAngle (n v : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    @inner ℝ (EuclideanSpace ℝ (Fin 3)) _ v (quatAdjointR3 (quatAxisAngle n θ) v) =
      (Real.cos θ ^ 2 - Real.sin θ ^ 2 * ‖n‖ ^ 2) * ‖v‖ ^ 2 +
        2 * Real.sin θ ^ 2 * (@inner ℝ (EuclideanSpace ℝ (Fin 3)) _ n v) ^ 2 := by
  rw [norm_sq_eq_sum_sq_r3, norm_sq_eq_sum_sq_r3, inner_eq_sum_r3, inner_eq_sum_r3]
  simp [quatAdjointR3, quatAxisAngle, pureImagQuat, quatMul, quatConj]
  ring

theorem inner_self_quatAdjointR3_s3AxisAngle (u : S2) (v : EuclideanSpace ℝ (Fin 3))
    (θ : ℝ) :
    @inner ℝ (EuclideanSpace ℝ (Fin 3)) _ v (quatAdjointR3 (s3AxisAngle u θ).val v) =
      Real.cos (2 * θ) * ‖v‖ ^ 2 +
        (1 - Real.cos (2 * θ)) * (@inner ℝ (EuclideanSpace ℝ (Fin 3)) _ u.val v) ^ 2 := by
  rw [s3AxisAngle_val, inner_self_quatAdjointR3_quatAxisAngle,
    mem_sphere_zero_iff_norm.mp u.2, one_pow, mul_one]
  have hc1 : Real.cos θ ^ 2 - Real.sin θ ^ 2 = Real.cos (2 * θ) :=
    (Real.cos_two_mul' θ).symm
  have hc2 : 2 * Real.sin θ ^ 2 = 1 - Real.cos (2 * θ) := by
    rw [Real.cos_two_mul', Real.cos_sq']
    ring
  rw [hc1, hc2]

theorem inner_self_quatAdjointR3_s3AxisAngle_of_inner_eq_zero (u : S2)
    {v : EuclideanSpace ℝ (Fin 3)}
    (hperp : @inner ℝ (EuclideanSpace ℝ (Fin 3)) _ u.val v = 0) (θ : ℝ) :
    @inner ℝ (EuclideanSpace ℝ (Fin 3)) _ v (quatAdjointR3 (s3AxisAngle u θ).val v) =
      Real.cos (2 * θ) * ‖v‖ ^ 2 := by
  rw [inner_self_quatAdjointR3_s3AxisAngle, hperp]
  ring

theorem inner_self_quatAdjointR3_s3AxisAngle_half_of_inner_eq_zero (u : S2)
    {v : EuclideanSpace ℝ (Fin 3)}
    (hperp : @inner ℝ (EuclideanSpace ℝ (Fin 3)) _ u.val v = 0) (θ : ℝ) :
    @inner ℝ (EuclideanSpace ℝ (Fin 3)) _ v
        (quatAdjointR3 (s3AxisAngle u (θ / 2)).val v) =
      Real.cos θ * ‖v‖ ^ 2 := by
  rw [inner_self_quatAdjointR3_s3AxisAngle_of_inner_eq_zero u hperp]
  have h : 2 * (θ / 2) = θ := by ring
  rw [h]

theorem inner_cross3_quatAdjointR3_quatAxisAngle (n v : EuclideanSpace ℝ (Fin 3)) (θ : ℝ) :
    @inner ℝ (EuclideanSpace ℝ (Fin 3)) _ (cross3 n v)
        (quatAdjointR3 (quatAxisAngle n θ) v) =
      Real.sin (2 * θ) * ‖cross3 n v‖ ^ 2 := by
  rw [norm_sq_eq_sum_sq_r3, inner_eq_sum_r3, Real.sin_two_mul]
  simp [quatAdjointR3, quatAxisAngle, pureImagQuat, quatMul, quatConj, cross3]
  ring

theorem inner_cross3_quatAdjointR3_s3AxisAngle_half_of_inner_eq_zero (u : S2)
    {v : EuclideanSpace ℝ (Fin 3)}
    (hperp : @inner ℝ (EuclideanSpace ℝ (Fin 3)) _ u.val v = 0) (θ : ℝ) :
    @inner ℝ (EuclideanSpace ℝ (Fin 3)) _ (cross3 u.val v)
        (quatAdjointR3 (s3AxisAngle u (θ / 2)).val v) =
      Real.sin θ * ‖v‖ ^ 2 := by
  rw [s3AxisAngle_val, inner_cross3_quatAdjointR3_quatAxisAngle]
  have hlag := norm_cross3_sq_add_inner_sq u.val v
  rw [mem_sphere_zero_iff_norm.mp u.2, hperp] at hlag
  have hnorm : ‖cross3 u.val v‖ ^ 2 = ‖v‖ ^ 2 := by linarith
  have h : 2 * (θ / 2) = θ := by ring
  rw [hnorm, h]

theorem quatMul_quatAxisAngle_e3Basis0_e3Basis1_pi_div_two_ne :
    quatMul (quatAxisAngle e3Basis0 (Real.pi / 2))
        (quatAxisAngle e3Basis1 (Real.pi / 2)) ≠
      quatMul (quatAxisAngle e3Basis1 (Real.pi / 2))
        (quatAxisAngle e3Basis0 (Real.pi / 2)) := by
  intro h
  have h3 := congrFun (congrArg WithLp.ofLp h) 3
  simp [quatAxisAngle, e3Basis0, e3Basis1, quatMul] at h3
  norm_num at h3

theorem s3AxisAngle_s2Basis0_mul_s2Basis1_pi_div_two_ne :
    s3AxisAngle s2Basis0 (Real.pi / 2) * s3AxisAngle s2Basis1 (Real.pi / 2) ≠
      s3AxisAngle s2Basis1 (Real.pi / 2) * s3AxisAngle s2Basis0 (Real.pi / 2) := by
  intro h
  exact quatMul_quatAxisAngle_e3Basis0_e3Basis1_pi_div_two_ne (congrArg Subtype.val h)

theorem su2AxisAngle_s2Basis0_mul_s2Basis1_pi_div_two_ne :
    su2AxisAngle s2Basis0 (Real.pi / 2) * su2AxisAngle s2Basis1 (Real.pi / 2) ≠
      su2AxisAngle s2Basis1 (Real.pi / 2) * su2AxisAngle s2Basis0 (Real.pi / 2) := by
  rw [su2AxisAngle_s2Basis0_pi_div_two, su2AxisAngle_s2Basis1_pi_div_two]
  exact pauliI_mul_pauliJ_ne_pauliJ_mul_pauliI

theorem su2AdjointMatrix_su2AxisAngle_s2Basis0_s2Basis1_pi_div_four_ne :
    su2AdjointMatrix (su2AxisAngle s2Basis0 (Real.pi / 4)) *
        su2AdjointMatrix (su2AxisAngle s2Basis1 (Real.pi / 4)) ≠
      su2AdjointMatrix (su2AxisAngle s2Basis1 (Real.pi / 4)) *
        su2AdjointMatrix (su2AxisAngle s2Basis0 (Real.pi / 4)) := by
  rw [su2AdjointMatrix_su2AxisAngle, su2AdjointMatrix_su2AxisAngle,
    s2Basis0_val, s2Basis1_val, quatAxisAngle_e3Basis0, quatAxisAngle_e3Basis1,
    quatAdjointMatrix_quatRotX, quatAdjointMatrix_quatRotY]
  have hpi : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
  rw [hpi]
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [rotMatrixX, rotMatrixY, Matrix.mul_apply, Fin.sum_univ_three] at h01

theorem exists_s2_axes_su2AxisAngle_mul_ne :
    ∃ (u v : S2) (θ : ℝ),
      su2AxisAngle u θ * su2AxisAngle v θ ≠
        su2AxisAngle v θ * su2AxisAngle u θ :=
  ⟨s2Basis0, s2Basis1, Real.pi / 2, su2AxisAngle_s2Basis0_mul_s2Basis1_pi_div_two_ne⟩

theorem quatMul_two_quatOne_quatAxisAngle_quatConj_ne :
    quatMul (quatMul ((2 : ℝ) • quatOne) (quatAxisAngle e3Basis0 0))
        (quatConj ((2 : ℝ) • quatOne)) ≠
      quatAxisAngle (quatAdjointR3 ((2 : ℝ) • quatOne) e3Basis0) 0 := by
  intro h
  have h0 := congrFun (congrArg WithLp.ofLp h) 0
  rw [quatMul_quatAxisAngle_quatConj, quatAxisAngle_zero_angle, norm_smul, norm_quatOne] at h0
  simp [quatOne] at h0
  norm_num at h0

theorem exists_unnormalized_quat_conj_quatAxisAngle_ne :
    ∃ (q : EuclideanSpace ℝ (Fin 4)) (n : EuclideanSpace ℝ (Fin 3)) (θ : ℝ),
      ‖q‖ ≠ 1 ∧
        quatMul (quatMul q (quatAxisAngle n θ)) (quatConj q) ≠
          quatAxisAngle (quatAdjointR3 q n) θ := by
  refine ⟨(2 : ℝ) • quatOne, e3Basis0, 0, ?_, quatMul_two_quatOne_quatAxisAngle_quatConj_ne⟩
  rw [norm_smul, norm_quatOne]
  norm_num

def quatImVec (x : EuclideanSpace ℝ (Fin 4)) : Fin 3 → ℝ :=
  ![x 1, x 2, x 3]

def pureQuat (v : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![0, v 0, v 1, v 2]

theorem pureQuat_quatImVec_zero (x : EuclideanSpace ℝ (Fin 4)) :
    (pureQuat (quatImVec x)) 0 = 0 :=
  rfl

theorem quat_decomp (x : EuclideanSpace ℝ (Fin 4)) :
    x = (x 0) • quatOne + pureQuat (quatImVec x) := by
  ext i
  fin_cases i <;> simp [quatOne, pureQuat, quatImVec]

theorem quatMul_pureQuat_quatImVec_self (x : EuclideanSpace ℝ (Fin 4)) :
    quatMul x (pureQuat (quatImVec x)) = quatMul (pureQuat (quatImVec x)) x := by
  ext i
  fin_cases i <;> simp [quatMul, pureQuat, quatImVec] <;> ring

def quatConjAction (x y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  quatMul (quatMul x y) (quatConj x)

theorem quatConjAction_pureQuat_quatImVec (q : S3) :
    quatConjAction q.1 (pureQuat (quatImVec q.1)) = pureQuat (quatImVec q.1) := by
  have hnorm : ‖q.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
  dsimp [quatConjAction]
  rw [quatMul_pureQuat_quatImVec_self, quatMul_assoc,
    quatMul_quatConj_self_eq_norm_sq_smul_quatOne, hnorm, one_pow, one_smul, quatMul_quatOne]

def so3Matrix (q : S3) : Matrix (Fin 3) (Fin 3) ℝ :=
  quatAdjointMatrix q.1

theorem so3Matrix_mulVec_quatImVec (q : S3) :
    (so3Matrix q).mulVec (quatImVec q.1) = quatImVec q.1 := by
  have hsq : q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2 + q.1 3 ^ 2 = 1 := by
    have hnorm : ‖q.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hns := norm_sq_eq_sum_sq q.1
    rw [hnorm, one_pow] at hns
    exact hns.symm
  ext i
  fin_cases i
  · simp [so3Matrix, quatAdjointMatrix, quatImVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    linear_combination (q.1 1) * hsq
  · simp [so3Matrix, quatAdjointMatrix, quatImVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    linear_combination (q.1 2) * hsq
  · simp [so3Matrix, quatAdjointMatrix, quatImVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    linear_combination (q.1 3) * hsq

theorem so3Matrix_diag (q : S3) :
    so3Matrix q 0 0 = q.1 0 ^ 2 + q.1 1 ^ 2 - q.1 2 ^ 2 - q.1 3 ^ 2 ∧
      so3Matrix q 1 1 = q.1 0 ^ 2 - q.1 1 ^ 2 + q.1 2 ^ 2 - q.1 3 ^ 2 ∧
      so3Matrix q 2 2 = q.1 0 ^ 2 - q.1 1 ^ 2 - q.1 2 ^ 2 + q.1 3 ^ 2 :=
  ⟨rfl, rfl, rfl⟩

theorem trace_so3Matrix (q : S3) :
    Matrix.trace (so3Matrix q) = 4 * (q.1 0) ^ 2 - 1 := by
  have hnorm : ‖q.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
  change Matrix.trace (quatAdjointMatrix q.1) = 4 * (q.1 0) ^ 2 - 1
  rw [trace_quatAdjointMatrix_eq_four_mul_sq_sub_norm_sq, hnorm, one_pow]

theorem trace_so3Matrix_bounds (q : S3) :
    -1 ≤ Matrix.trace (so3Matrix q) ∧ Matrix.trace (so3Matrix q) ≤ 3 := by
  rw [trace_so3Matrix]
  have hnorm : ‖q.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
  have h0 : 0 ≤ (q.1 0) ^ 2 := sq_nonneg (q.1 0)
  have h1 : (q.1 0) ^ 2 ≤ 1 := by
    have hle := sq_zero_coord_le_norm_sq q.1
    rwa [hnorm, one_pow] at hle
  constructor <;> linarith

def negOneS3 : S3 :=
  ⟨-quatOne, by rw [mem_sphere_zero_iff_norm, norm_neg, norm_quatOne]⟩

theorem trace_so3Matrix_eq_three_iff (q : S3) :
    Matrix.trace (so3Matrix q) = 3 ↔ q = 1 ∨ q = negOneS3 := by
  rw [trace_so3Matrix]
  have hnorm : ‖q.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
  constructor
  · intro htr
    have hsq : (q.1 0) ^ 2 = 1 ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h0 | h0
    · left
      exact Subtype.ext (eq_quatOne_of_norm_eq_one_of_zero_coord_eq_one hnorm h0)
    · right
      exact Subtype.ext (eq_neg_quatOne_of_norm_eq_one_of_zero_coord_eq_neg_one hnorm h0)
  · rintro (rfl | rfl)
    · change 4 * (quatOne 0) ^ 2 - 1 = 3
      simp [quatOne]
      norm_num
    · change 4 * ((-quatOne) 0) ^ 2 - 1 = 3
      simp [quatOne]
      norm_num

theorem trace_so3Matrix_eq_neg_one_iff (q : S3) :
    Matrix.trace (so3Matrix q) = -1 ↔ q.1 0 = 0 := by
  rw [trace_so3Matrix]
  constructor
  · intro htr
    have hsq : (q.1 0) ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp hsq
  · intro h0
    rw [h0]
    norm_num

theorem trace_su2ToSO3Hom (A : SpecialUnitaryGroup 2) :
    Matrix.trace (su2ToSO3Hom A).1 = 4 * (A.1 0 0).re ^ 2 - 1 := by
  change Matrix.trace (so3Matrix (toSphere A)) = 4 * (A.1 0 0).re ^ 2 - 1
  rw [trace_so3Matrix]
  rfl

theorem trace_su2ToSO3Hom_eq_three_iff (A : SpecialUnitaryGroup 2) :
    Matrix.trace (su2ToSO3Hom A).1 = 3 ↔ A = 1 ∨ A = negOne := by
  change Matrix.trace (so3Matrix (toSphere A)) = 3 ↔ A = 1 ∨ A = negOne
  rw [trace_so3Matrix_eq_three_iff]
  have hneg : toSphere negOne = negOneS3 := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [toSphere, toR4_negOne, negOneS3, quatOne]
  rw [← toSphere_one, ← hneg, toSphere_injective.eq_iff, toSphere_injective.eq_iff]

theorem trace_su2ToSO3Hom_eq_neg_one_iff (A : SpecialUnitaryGroup 2) :
    Matrix.trace (su2ToSO3Hom A).1 = -1 ↔ (A.1 0 0).re = 0 := by
  change Matrix.trace (so3Matrix (toSphere A)) = -1 ↔ (toSphere A).1 0 = 0
  exact trace_so3Matrix_eq_neg_one_iff (toSphere A)

theorem pureQuat_mem_S3 (u : Fin 3 → ℝ) (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1) :
    pureQuat u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have hsq : ‖pureQuat u‖ ^ 2 = 1 := by
    rw [norm_sq_eq_sum_sq]
    simp [pureQuat]
    linarith
  nlinarith [norm_nonneg (pureQuat u)]

def pureUnitQuat (u : Fin 3 → ℝ) (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1) : S3 :=
  ⟨pureQuat u, pureQuat_mem_S3 u hu⟩

theorem trace_so3Matrix_pureUnitQuat (u : Fin 3 → ℝ)
    (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1) :
    Matrix.trace (so3Matrix (pureUnitQuat u hu)) = -1 := by
  rw [trace_so3Matrix_eq_neg_one_iff]
  rfl

theorem so3Matrix_pureUnitQuat_mulVec_self (u : Fin 3 → ℝ)
    (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1) :
    (so3Matrix (pureUnitQuat u hu)).mulVec u = u := by
  have hvec : quatImVec (pureUnitQuat u hu).1 = u := by
    ext i
    fin_cases i <;> rfl
  simpa [hvec] using so3Matrix_mulVec_quatImVec (pureUnitQuat u hu)

theorem pureUnitQuat_sq_eq_negOneS3 (u : Fin 3 → ℝ)
    (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1) :
    (pureUnitQuat u hu) ^ 2 = negOneS3 := by
  rw [sq]
  apply Subtype.ext
  change quatMul (pureQuat u) (pureQuat u) = -quatOne
  ext i
  fin_cases i
  · simp [quatMul, pureQuat, quatOne]
    linarith
  · simp [quatMul, pureQuat, quatOne]; ring
  · simp [quatMul, pureQuat, quatOne]; ring
  · simp [quatMul, pureQuat, quatOne]; ring

def toSO3 (q : S3) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨so3Matrix q,
    quatAdjointMatrix_mem_specialOrthogonalGroup_of_norm_eq_one q.1
      (mem_sphere_zero_iff_norm.mp q.2)⟩

theorem toSO3_pureUnitQuat_sq (u : Fin 3 → ℝ)
    (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1) :
    (toSO3 (pureUnitQuat u hu)) ^ 2 = 1 := by
  rw [sq]
  apply Subtype.ext
  change so3Matrix (pureUnitQuat u hu) * so3Matrix (pureUnitQuat u hu) = 1
  have hmul : so3Matrix (pureUnitQuat u hu) * so3Matrix (pureUnitQuat u hu) =
      so3Matrix ((pureUnitQuat u hu) ^ 2) := by
    rw [sq]
    exact (quatAdjointMatrix_quatMul (pureQuat u) (pureQuat u)).symm
  rw [hmul, pureUnitQuat_sq_eq_negOneS3 u hu]
  change quatAdjointMatrix (-quatOne) = 1
  rw [quatAdjointMatrix_neg, quatAdjointMatrix_quatOne]

example : Matrix.trace (su2ToSO3Hom 1).1 = 3 :=
  trace_su2ToSO3Hom_eq_three_iff 1 |>.mpr (Or.inl rfl)

example : Matrix.trace (su2ToSO3Hom pauliI).1 = -1 := by
  rw [trace_su2ToSO3Hom_eq_neg_one_iff]
  simp [pauliI]

example : ¬ DiscreteTopology (SpecialUnitaryGroup 2) := by
  intro hd
  haveI := SpecialUnitaryGroup.connected 2 (by norm_num)
  have hclopen : IsClopen ({(1 : SpecialUnitaryGroup 2)} : Set (SpecialUnitaryGroup 2)) :=
    isClopen_discrete _
  rcases isClopen_iff.mp hclopen with h | h
  · exact Set.singleton_ne_empty _ h
  · have hm : negOne ∈ ({(1 : SpecialUnitaryGroup 2)} : Set (SpecialUnitaryGroup 2)) := by
      rw [h]; exact Set.mem_univ _
    exact negOne_ne_one (Set.mem_singleton_iff.mp hm)

assert_no_sorry _root_.PhysProof.SpecialUnitaryGroup.instContinuousMul
assert_no_sorry _root_.PhysProof.SpecialUnitaryGroup.instContinuousInv
assert_no_sorry _root_.PhysProof.SpecialUnitaryGroup.instIsTopologicalGroup
assert_no_sorry entries_of_mem
assert_no_sorry toR4
assert_no_sorry sq_sum_row_zero
assert_no_sorry norm_toR4
assert_no_sorry continuous_toR4
assert_no_sorry toR4_injective
assert_no_sorry toR4_surjective_sphere
assert_no_sorry toSphere
assert_no_sorry continuous_toSphere
assert_no_sorry toSphere_injective
assert_no_sorry toSphere_surjective
assert_no_sorry equivSphere
assert_no_sorry homeomorphSphere
assert_no_sorry simplyConnected
assert_no_sorry quatOne
assert_no_sorry norm_quatOne
assert_no_sorry quatConj
assert_no_sorry quatConj_quatConj
assert_no_sorry norm_quatConj
assert_no_sorry continuous_quatConj
assert_no_sorry quatMul
assert_no_sorry quatMul_assoc
assert_no_sorry quatOne_quatMul
assert_no_sorry quatMul_quatOne
assert_no_sorry quatConj_quatMul_self
assert_no_sorry quatMul_quatConj_self
assert_no_sorry norm_quatMul
assert_no_sorry continuous_quatMul
assert_no_sorry toR4_one
assert_no_sorry toR4_inv
assert_no_sorry toR4_mul
assert_no_sorry instGroupS3
assert_no_sorry instContinuousMulS3
assert_no_sorry instContinuousInvS3
assert_no_sorry instIsTopologicalGroupS3
assert_no_sorry toSphere_one
assert_no_sorry toSphere_inv
assert_no_sorry toSphere_mul
assert_no_sorry mulEquivSphere
assert_no_sorry negOne
assert_no_sorry toR4_negOne
assert_no_sorry negOne_ne_one
assert_no_sorry pauliI
assert_no_sorry pauliJ
assert_no_sorry toR4_pauliI
assert_no_sorry toR4_pauliJ
assert_no_sorry pauliI_mul_pauliJ_ne_pauliJ_mul_pauliI
assert_no_sorry hopfR4
assert_no_sorry quatMul_toR4_pauliI_quatConj
assert_no_sorry sq_sum_hopfR4
assert_no_sorry norm_hopfR4
assert_no_sorry norm_hopfR4_of_norm_eq_one
assert_no_sorry norm_hopfR4_toR4
assert_no_sorry continuous_hopfR4
assert_no_sorry hopfS3
assert_no_sorry continuous_hopfS3
assert_no_sorry hopfSU2
assert_no_sorry continuous_hopfSU2
assert_no_sorry hopfSU2_val
assert_no_sorry u1Subgroup
assert_no_sorry toR4_u1Subgroup
assert_no_sorry u1Subgroup_zero
assert_no_sorry u1Subgroup_pi_div_two
assert_no_sorry u1Subgroup_pi
assert_no_sorry u1Subgroup_add
assert_no_sorry u1Subgroup_neg
assert_no_sorry continuous_u1Subgroup
assert_no_sorry u1Subgroup_comm_pauliI
assert_no_sorry hopfR4_quatMul_toR4_u1Subgroup
assert_no_sorry hopfS3_mul_toSphere_u1Subgroup
assert_no_sorry hopfSU2_mul_u1Subgroup
assert_no_sorry hopfSU2_one
assert_no_sorry hopfSU2_negOne
assert_no_sorry hopfSU2_pauliI
assert_no_sorry hopfSU2_pauliJ
assert_no_sorry hopfSU2_one_ne_hopfSU2_pauliJ
assert_no_sorry hopfR4_quatMul_toR4_pauliI
assert_no_sorry hopfR4_toR4_pauliI_quatMul
assert_no_sorry hopfR4_toR4_pauliJ_quatMul
assert_no_sorry pythagoreanSU2
assert_no_sorry toR4_pythagoreanSU2
assert_no_sorry hopfSU2_pythagoreanSU2
assert_no_sorry hopfSU2_pauliI_mul_pythagoreanSU2_ne_mul_pauliI
assert_no_sorry exists_hopfSU2_left_u1Subgroup_ne
assert_no_sorry quatConj_quatOne
assert_no_sorry quatConj_neg
assert_no_sorry quatConj_add
assert_no_sorry quatConj_smul
assert_no_sorry quatConj_quatMul
assert_no_sorry quatMul_neg_left
assert_no_sorry quatMul_neg_right
assert_no_sorry neg_quatMul_neg
assert_no_sorry smul_quatMul
assert_no_sorry quatMul_smul
assert_no_sorry norm_sq_eq_sum_sq
assert_no_sorry quatConj_quatMul_self_eq_norm_sq_smul_quatOne
assert_no_sorry quatMul_quatConj_self_eq_norm_sq_smul_quatOne
assert_no_sorry pureImagQuat
assert_no_sorry pureImagQuat_zero_coord
assert_no_sorry quatConj_pureImagQuat
assert_no_sorry norm_pureImagQuat
assert_no_sorry pureImagQuat_injective
assert_no_sorry pureImagQuat_smul
assert_no_sorry pureImagQuat_pauliI
assert_no_sorry pureImagQuat_pauliJ
assert_no_sorry quatAdjointR3
assert_no_sorry quatMul_pureImagQuat_quatConj
assert_no_sorry quatAdjointR3_pauliI
assert_no_sorry quatAdjointR3_quatOne
assert_no_sorry quatAdjointR3_neg
assert_no_sorry quatAdjointR3_smul_left
assert_no_sorry quatAdjointR3_smul_right
assert_no_sorry quatAdjointR3_quatMul
assert_no_sorry hopfR4_quatMul
assert_no_sorry norm_quatAdjointR3
assert_no_sorry norm_quatAdjointR3_of_norm_eq_one
assert_no_sorry quatAdjointR3_quatConj_self
assert_no_sorry quatAdjointR3_quatConj_self_of_norm_eq_one
assert_no_sorry quatAdjointR3_two_quatOne_ne_self
assert_no_sorry s3AdjointS2
assert_no_sorry s3AdjointS2_val
assert_no_sorry s3AdjointS2_one
assert_no_sorry s3AdjointS2_mul
assert_no_sorry s3AdjointS2_inv_self
assert_no_sorry hopfS3_mul
assert_no_sorry su2AdjointS2
assert_no_sorry su2AdjointS2_val
assert_no_sorry su2AdjointS2_one
assert_no_sorry su2AdjointS2_negOne
assert_no_sorry su2AdjointS2_mul
assert_no_sorry su2AdjointS2_inv_self
assert_no_sorry su2AdjointS2_self_inv
assert_no_sorry hopfSU2_mul
assert_no_sorry hopfSU2_eq_su2AdjointS2_one
assert_no_sorry su2AdjointS2_u1Subgroup_hopfSU2_one
assert_no_sorry quatMul_zero_left
assert_no_sorry quatMul_zero_right
assert_no_sorry quatMul_add_left
assert_no_sorry quatMul_add_right
assert_no_sorry pureImagQuat_zero
assert_no_sorry pureImagQuat_add
assert_no_sorry pureImagQuat_neg
assert_no_sorry pureImagQuat_sub
assert_no_sorry quatAdjointR3_zero_right
assert_no_sorry quatAdjointR3_add_right
assert_no_sorry quatAdjointR3_neg_right
assert_no_sorry quatAdjointR3_sub_right
assert_no_sorry quatAdjointR3_not_additive_left
assert_no_sorry quatAdjointLM
assert_no_sorry quatAdjointLM_apply
assert_no_sorry quatAdjointLM_quatOne
assert_no_sorry quatAdjointLM_neg
assert_no_sorry quatAdjointLM_quatMul
assert_no_sorry inner_quatAdjointR3
assert_no_sorry inner_quatAdjointR3_of_norm_eq_one
assert_no_sorry inner_quatAdjointR3_toR4
assert_no_sorry quatAdjointMatrix
assert_no_sorry quatAdjointR3_apply_eq_mulVec
assert_no_sorry quatAdjointMatrix_col_zero
assert_no_sorry quatAdjointMatrix_quatOne
assert_no_sorry quatAdjointMatrix_neg
assert_no_sorry quatAdjointMatrix_smul
assert_no_sorry quatAdjointMatrix_quatConj
assert_no_sorry quatAdjointMatrix_quatMul
assert_no_sorry quatAdjointMatrix_mul_transpose
assert_no_sorry transpose_mul_quatAdjointMatrix
assert_no_sorry quatAdjointMatrix_mul_transpose_of_norm_eq_one
assert_no_sorry transpose_mul_quatAdjointMatrix_of_norm_eq_one
assert_no_sorry trace_quatAdjointMatrix
assert_no_sorry trace_quatAdjointMatrix_eq_four_mul_sq_sub_norm_sq
assert_no_sorry det_quatAdjointMatrix_eq_sum_sq_cube
assert_no_sorry det_quatAdjointMatrix
assert_no_sorry det_quatAdjointMatrix_of_norm_eq_one
assert_no_sorry det_quatAdjointMatrix_two_quatOne
assert_no_sorry det_quatAdjointMatrix_two_quatOne_ne_one
assert_no_sorry quatAdjointMatrix_eq_one_iff
assert_no_sorry quatAdjointR3_eq_id_iff
assert_no_sorry su2AdjointMatrix
assert_no_sorry su2AdjointMatrix_one
assert_no_sorry su2AdjointMatrix_negOne
assert_no_sorry su2AdjointMatrix_mul
assert_no_sorry su2AdjointMatrix_inv
assert_no_sorry su2AdjointMatrix_mul_transpose
assert_no_sorry transpose_mul_su2AdjointMatrix
assert_no_sorry det_su2AdjointMatrix
assert_no_sorry su2AdjointMatrix_eq_one_iff
assert_no_sorry su2AdjointS2_eq_id_iff
assert_no_sorry quatAdjointMatrix_mem_orthogonalGroup_of_norm_eq_one
assert_no_sorry quatAdjointMatrix_mem_specialOrthogonalGroup_of_norm_eq_one
assert_no_sorry su2AdjointMatrix_mem_orthogonalGroup
assert_no_sorry su2AdjointMatrix_mem_specialOrthogonalGroup
assert_no_sorry su2ToSO3
assert_no_sorry su2ToSO3_val
assert_no_sorry su2ToSO3_one
assert_no_sorry su2ToSO3_negOne
assert_no_sorry su2ToSO3_mul
assert_no_sorry su2ToSO3Hom
assert_no_sorry su2ToSO3Hom_apply
assert_no_sorry su2ToSO3Hom_negOne
assert_no_sorry su2ToSO3Hom_eq_one_iff
assert_no_sorry mem_ker_su2ToSO3Hom_iff
assert_no_sorry su2ToSO3Hom_not_injective
assert_no_sorry norm_sq_eq_sum_sq_r3
assert_no_sorry inner_eq_sum_r3
assert_no_sorry cross3
assert_no_sorry cross3_zero_left
assert_no_sorry cross3_zero_right
assert_no_sorry cross3_self
assert_no_sorry cross3_anticomm
assert_no_sorry cross3_add_left
assert_no_sorry cross3_add_right
assert_no_sorry cross3_neg_left
assert_no_sorry cross3_neg_right
assert_no_sorry cross3_sub_left
assert_no_sorry cross3_sub_right
assert_no_sorry cross3_smul_left
assert_no_sorry cross3_smul_right
assert_no_sorry inner_self_cross3_left
assert_no_sorry inner_self_cross3_right
assert_no_sorry inner_cross3_left
assert_no_sorry norm_cross3_sq_add_inner_sq
assert_no_sorry norm_cross3_le
assert_no_sorry cross3_cross3
assert_no_sorry cross3_jacobi
assert_no_sorry quatMul_pureImagQuat_pureImagQuat
assert_no_sorry commutator_pureImagQuat
assert_no_sorry commutator_pureImagQuat_eq_pureImagQuat_two_smul
assert_no_sorry anticommutator_pureImagQuat
assert_no_sorry commutator_pureImagQuat_ne_pureImagQuat_cross3_basis
assert_no_sorry exists_commutator_pureImagQuat_ne_pureImagQuat_cross3
assert_no_sorry quatAdjointR3_cross3
assert_no_sorry quatAdjointR3_cross3_of_norm_eq_one
assert_no_sorry quatAdjointR3_toR4_cross3
assert_no_sorry quatAdjointR3_two_quatOne_cross3_ne
assert_no_sorry hatMatrix
assert_no_sorry hatMatrix_zero
assert_no_sorry hatMatrix_add
assert_no_sorry hatMatrix_smul
assert_no_sorry hatMatrix_neg
assert_no_sorry hatMatrix_injective
assert_no_sorry transpose_hatMatrix
assert_no_sorry trace_hatMatrix
assert_no_sorry hatMatrix_mulVec_eq_cross3
assert_no_sorry hatMatrix_cross3
assert_no_sorry quatAdjointMatrix_mul_hatMatrix_mul_transpose
assert_no_sorry su2AdjointMatrix_conj_hatMatrix
assert_no_sorry quatImagPart
assert_no_sorry quatImagPart_zero
assert_no_sorry quatImagPart_quatOne
assert_no_sorry quatImagPart_neg
assert_no_sorry quatImagPart_add
assert_no_sorry quatImagPart_smul
assert_no_sorry quatImagPart_quatConj
assert_no_sorry quatImagPart_pureImagQuat
assert_no_sorry pureImagQuat_quatImagPart_of_zero_coord
assert_no_sorry norm_sq_eq_sq_add_norm_quatImagPart_sq
assert_no_sorry quatAdjointR3_eq_rodrigues
assert_no_sorry quatAdjointR3_quatImagPart
assert_no_sorry quatAdjointR3_quatImagPart_of_norm_eq_one
assert_no_sorry quatAdjointMatrix_eq_add_hatMatrix_add_hatMatrix_sq
assert_no_sorry quatAdjointMatrix_eq_one_add_hatMatrix_of_norm_eq_one
assert_no_sorry quatAdjointMatrix_sub_transpose
assert_no_sorry quatRotX
assert_no_sorry quatRotY
assert_no_sorry quatRotZ
assert_no_sorry toR4_u1Subgroup_eq_quatRotX
assert_no_sorry quatRotX_zero
assert_no_sorry quatRotY_zero
assert_no_sorry quatRotZ_zero
assert_no_sorry quatRotX_pi
assert_no_sorry quatRotY_pi
assert_no_sorry quatRotZ_pi
assert_no_sorry quatRotX_pi_div_two
assert_no_sorry quatRotY_pi_div_two
assert_no_sorry quatConj_quatRotX
assert_no_sorry quatConj_quatRotY
assert_no_sorry quatConj_quatRotZ
assert_no_sorry quatMul_quatRotX
assert_no_sorry quatMul_quatRotY
assert_no_sorry quatMul_quatRotZ
assert_no_sorry norm_quatRotX
assert_no_sorry norm_quatRotY
assert_no_sorry norm_quatRotZ
assert_no_sorry rotMatrixX
assert_no_sorry rotMatrixY
assert_no_sorry rotMatrixZ
assert_no_sorry rotMatrixX_zero
assert_no_sorry rotMatrixY_zero
assert_no_sorry rotMatrixZ_zero
assert_no_sorry rotMatrixX_add
assert_no_sorry rotMatrixY_add
assert_no_sorry rotMatrixZ_add
assert_no_sorry trace_rotMatrixX
assert_no_sorry trace_rotMatrixY
assert_no_sorry trace_rotMatrixZ
assert_no_sorry quatAdjointMatrix_quatRotX
assert_no_sorry quatAdjointMatrix_quatRotY
assert_no_sorry quatAdjointMatrix_quatRotZ
assert_no_sorry su2AdjointMatrix_u1Subgroup
assert_no_sorry trace_quatAdjointMatrix_quatRotX
assert_no_sorry trace_quatAdjointMatrix_quatRotY
assert_no_sorry trace_quatAdjointMatrix_quatRotZ
assert_no_sorry trace_su2AdjointMatrix_u1Subgroup
assert_no_sorry su2AdjointMatrix_u1Subgroup_pi_div_four
assert_no_sorry su2AdjointMatrix_u1Subgroup_pi_div_two
assert_no_sorry su2AdjointMatrix_pauliI
assert_no_sorry su2AdjointMatrix_pauliJ
assert_no_sorry trace_su2AdjointMatrix_u1Subgroup_pi_div_two
assert_no_sorry su2AdjointMatrix_u1Subgroup_pi_div_two_ne_rotMatrixX_pi_div_two
assert_no_sorry exists_theta_su2AdjointMatrix_u1Subgroup_ne_rotMatrixX
assert_no_sorry quatAxisAngle
assert_no_sorry quatAxisAngle_eq_smul_quatOne_add_smul_pureImagQuat
assert_no_sorry quatAxisAngle_zero_coord
assert_no_sorry quatImagPart_quatAxisAngle
assert_no_sorry quatAxisAngle_zero_angle
assert_no_sorry quatAxisAngle_zero_axis
assert_no_sorry quatAxisAngle_pi
assert_no_sorry quatAxisAngle_pi_div_two
assert_no_sorry quatConj_quatAxisAngle
assert_no_sorry quatAxisAngle_neg_angle
assert_no_sorry quatAxisAngle_neg_axis
assert_no_sorry quatAxisAngle_neg_axis_neg_angle
assert_no_sorry quatAxisAngle_add_pi
assert_no_sorry quatAxisAngle_add_two_pi
assert_no_sorry e3Basis0
assert_no_sorry e3Basis1
assert_no_sorry e3Basis2
assert_no_sorry norm_e3Basis0
assert_no_sorry norm_e3Basis1
assert_no_sorry norm_e3Basis2
assert_no_sorry quatAxisAngle_e3Basis0
assert_no_sorry quatAxisAngle_e3Basis1
assert_no_sorry quatAxisAngle_e3Basis2
assert_no_sorry norm_sq_quatAxisAngle
assert_no_sorry norm_sq_quatAxisAngle_of_norm_eq_one
assert_no_sorry norm_quatAxisAngle_of_norm_eq_one
assert_no_sorry quatMul_quatAxisAngle_same_axis
assert_no_sorry quatMul_quatAxisAngle_of_norm_eq_one
assert_no_sorry quatMul_quatAxisAngle_neg_of_norm_eq_one
assert_no_sorry quatMul_neg_quatAxisAngle_of_norm_eq_one
assert_no_sorry quatAdjointR3_quatAxisAngle_self
assert_no_sorry quatAdjointR3_quatAxisAngle_self_of_norm_eq_one
assert_no_sorry quatAdjointR3_quatAxisAngle
assert_no_sorry quatAdjointR3_quatAxisAngle_of_norm_eq_one
assert_no_sorry quatAdjointMatrix_quatAxisAngle
assert_no_sorry quatAdjointMatrix_quatAxisAngle_of_norm_eq_one
assert_no_sorry quatAdjointMatrix_quatAxisAngle_sub_transpose
assert_no_sorry trace_quatAdjointMatrix_quatAxisAngle
assert_no_sorry trace_quatAdjointMatrix_quatAxisAngle_of_norm_eq_one
assert_no_sorry quatAdjointMatrix_quatAxisAngle_mem_specialOrthogonalGroup_of_norm_eq_one
assert_no_sorry exists_su2_su2AdjointMatrix_eq_quatAxisAngle_of_norm_eq_one
assert_no_sorry rotMatrixX_neg
assert_no_sorry rotMatrixY_neg
assert_no_sorry rotMatrixZ_neg
assert_no_sorry rotMatrixX_mul_transpose
assert_no_sorry rotMatrixY_mul_transpose
assert_no_sorry rotMatrixZ_mul_transpose
assert_no_sorry det_rotMatrixX
assert_no_sorry det_rotMatrixY
assert_no_sorry det_rotMatrixZ
assert_no_sorry rotMatrixX_mem_specialOrthogonalGroup
assert_no_sorry rotMatrixY_mem_specialOrthogonalGroup
assert_no_sorry rotMatrixZ_mem_specialOrthogonalGroup
assert_no_sorry exists_su2_su2AdjointMatrix_eq_rotMatrixX
assert_no_sorry exists_su2_su2AdjointMatrix_eq_rotMatrixY
assert_no_sorry exists_su2_su2AdjointMatrix_eq_rotMatrixZ
assert_no_sorry exists_su2_su2AdjointMatrix_eq_eulerZYX
assert_no_sorry norm_quatAxisAngle_two_smul_e3Basis0_pi_div_two
assert_no_sorry norm_quatAxisAngle_two_smul_e3Basis0_pi_div_two_ne_one
assert_no_sorry trace_quatAdjointMatrix_quatAxisAngle_two_smul_e3Basis0_pi_div_two
assert_no_sorry trace_quatAdjointMatrix_quatAxisAngle_two_smul_e3Basis0_pi_div_two_ne
assert_no_sorry exists_unnormalized_axis_quatAxisAngle_norm_and_trace_ne
assert_no_sorry quatAdjointMatrix_quatAxisAngle_pi_div_two_sub_transpose_eq_zero
assert_no_sorry quatAdjointMatrix_quatAxisAngle_neg_axis_pi_div_two
assert_no_sorry eq_smul_quatOne_add_pureImagQuat_quatImagPart
assert_no_sorry quatConj_eq_smul_quatOne_sub_pureImagQuat_quatImagPart
assert_no_sorry quatImagPart_eq_zero_iff
assert_no_sorry norm_quatImagPart_eq_zero_iff
assert_no_sorry sq_zero_coord_le_norm_sq
assert_no_sorry abs_zero_coord_le_norm
assert_no_sorry abs_zero_coord_le_one_of_norm_eq_one
assert_no_sorry neg_one_le_zero_coord_of_norm_eq_one
assert_no_sorry zero_coord_le_one_of_norm_eq_one
assert_no_sorry norm_quatImagPart_sq_of_norm_eq_one
assert_no_sorry norm_quatImagPart_eq_sqrt_of_norm_eq_one
assert_no_sorry quatImagPart_eq_zero_of_norm_eq_one_of_zero_coord_eq_one
assert_no_sorry eq_quatOne_of_norm_eq_one_of_zero_coord_eq_one
assert_no_sorry quatImagPart_eq_zero_of_norm_eq_one_of_zero_coord_eq_neg_one
assert_no_sorry eq_neg_quatOne_of_norm_eq_one_of_zero_coord_eq_neg_one
assert_no_sorry eq_quatOne_or_neg_quatOne_of_norm_eq_one_of_quatImagPart_eq_zero
assert_no_sorry quatPolarAngle
assert_no_sorry quatPolarAngle_quatOne
assert_no_sorry quatPolarAngle_neg_quatOne
assert_no_sorry quatPolarAngle_pureImagQuat
assert_no_sorry quatPolarAngle_nonneg
assert_no_sorry quatPolarAngle_le_pi
assert_no_sorry cos_quatPolarAngle_of_norm_eq_one
assert_no_sorry sin_quatPolarAngle_of_norm_eq_one
assert_no_sorry quatNormalizedImagAxis
assert_no_sorry quatNormalizedImagAxis_of_quatImagPart_eq_zero
assert_no_sorry norm_quatNormalizedImagAxis_of_quatImagPart_ne_zero
assert_no_sorry smul_quatNormalizedImagAxis
assert_no_sorry eq_quatAxisAngle_quatNormalizedImagAxis_of_norm_eq_one
assert_no_sorry quatUnitAxis
assert_no_sorry quatUnitAxis_of_quatImagPart_eq_zero
assert_no_sorry quatUnitAxis_of_quatImagPart_ne_zero
assert_no_sorry quatUnitAxis_quatOne
assert_no_sorry quatUnitAxis_neg_quatOne
assert_no_sorry norm_quatUnitAxis
assert_no_sorry smul_quatUnitAxis
assert_no_sorry eq_quatAxisAngle_quatUnitAxis_of_norm_eq_one
assert_no_sorry exists_unit_axis_angle_of_norm_eq_one
assert_no_sorry toR4_eq_quatAxisAngle_quatUnitAxis
assert_no_sorry exists_unit_axis_angle_toR4
assert_no_sorry su2AdjointMatrix_eq_euler_rodrigues_quatUnitAxis
assert_no_sorry trace_su2AdjointMatrix_eq_one_add_two_cos_quatPolarAngle
assert_no_sorry quatMul_pureImagQuat_self
assert_no_sorry quatMul_pureImagQuat_self_of_norm_eq_one
assert_no_sorry pureImagQuat_eq_quatAxisAngle_pi_div_two
assert_no_sorry quatAdjointR3_pureImagQuat
assert_no_sorry quatAdjointR3_pureImagQuat_of_norm_eq_one
assert_no_sorry quatAdjointMatrix_pureImagQuat
assert_no_sorry quatAdjointMatrix_pureImagQuat_of_norm_eq_one
assert_no_sorry transpose_quatAdjointMatrix_pureImagQuat
assert_no_sorry quatAdjointMatrix_pureImagQuat_mul_self_of_norm_eq_one
assert_no_sorry trace_quatAdjointMatrix_pureImagQuat
assert_no_sorry trace_quatAdjointMatrix_pureImagQuat_of_norm_eq_one
assert_no_sorry quatNormalizedImagAxis_quatOne
assert_no_sorry quatNormalizedImagAxis_neg_quatOne
assert_no_sorry norm_quatNormalizedImagAxis_quatOne
assert_no_sorry norm_quatNormalizedImagAxis_quatOne_ne_one
assert_no_sorry norm_quatNormalizedImagAxis_neg_quatOne_ne_one
assert_no_sorry exists_unit_quat_norm_quatNormalizedImagAxis_ne_one
assert_no_sorry s2Basis0
assert_no_sorry s2Basis1
assert_no_sorry s2Basis2
assert_no_sorry s2Basis0_val
assert_no_sorry s2Basis1_val
assert_no_sorry s2Basis2_val
assert_no_sorry hopfSU2_one_eq_s2Basis0
assert_no_sorry s2Neg
assert_no_sorry s2Neg_val
assert_no_sorry s2Neg_s2Neg
assert_no_sorry s3AdjointS2_s2Neg
assert_no_sorry su2AdjointS2_s2Neg
assert_no_sorry s3AxisAngle
assert_no_sorry s3AxisAngle_val
assert_no_sorry su2AxisAngle
assert_no_sorry mulEquivSphere_su2AxisAngle
assert_no_sorry toSphere_su2AxisAngle
assert_no_sorry toR4_su2AxisAngle
assert_no_sorry quatMul_s3AxisAngle
assert_no_sorry s3AxisAngle_add
assert_no_sorry s3AxisAngle_zero
assert_no_sorry s3AxisAngle_neg
assert_no_sorry s3AxisAngle_inv
assert_no_sorry s3AxisAngle_s2Neg
assert_no_sorry s3AxisAngle_s2Neg_neg
assert_no_sorry s3AxisAngle_comm
assert_no_sorry su2AxisAngle_add
assert_no_sorry su2AxisAngle_zero
assert_no_sorry su2AxisAngle_pi
assert_no_sorry su2AxisAngle_neg
assert_no_sorry su2AxisAngle_inv
assert_no_sorry su2AxisAngle_s2Neg
assert_no_sorry su2AxisAngle_s2Neg_neg
assert_no_sorry su2AxisAngle_comm
assert_no_sorry su2AxisAngle_s2Basis0
assert_no_sorry su2AxisAngle_s2Basis0_pi_div_two
assert_no_sorry su2AxisAngle_s2Basis1_pi_div_two
assert_no_sorry quatAdjointR3_s3AxisAngle_self
assert_no_sorry s3AdjointS2_s3AxisAngle_self
assert_no_sorry quatAdjointR3_toR4_su2AxisAngle_self
assert_no_sorry su2AdjointS2_su2AxisAngle_self
assert_no_sorry quatAdjointMatrix_quatAxisAngle_mulVec_self_of_norm_eq_one
assert_no_sorry quatAdjointMatrix_s3AxisAngle_mulVec_self
assert_no_sorry su2AdjointMatrix_su2AxisAngle_mulVec_self
assert_no_sorry su2AdjointMatrix_su2AxisAngle
assert_no_sorry su2AdjointMatrix_su2AxisAngle_eq_euler_rodrigues
assert_no_sorry su2AdjointMatrix_su2AxisAngle_half_eq_euler_rodrigues
assert_no_sorry trace_quatAdjointMatrix_s3AxisAngle
assert_no_sorry trace_su2AdjointMatrix_su2AxisAngle
assert_no_sorry trace_quatAdjointMatrix_s3AxisAngle_half
assert_no_sorry trace_su2AdjointMatrix_su2AxisAngle_half
assert_no_sorry arccos_trace_quatAdjointMatrix_s3AxisAngle_half
assert_no_sorry arccos_trace_su2AdjointMatrix_su2AxisAngle_half
assert_no_sorry arccos_trace_su2AdjointMatrix_su2AxisAngle
assert_no_sorry quatMul_quatAxisAngle_quatConj
assert_no_sorry quatMul_quatAxisAngle_quatConj_of_norm_eq_one
assert_no_sorry quatMul_quatMul_quatAxisAngle_quatConj_of_norm_eq_one
assert_no_sorry quatMul_s3AxisAngle_quatConj
assert_no_sorry s3AxisAngle_conj
assert_no_sorry su2AxisAngle_conj
assert_no_sorry su2AdjointMatrix_su2AxisAngle_conj
assert_no_sorry u1Subgroup_conj_eq_su2AxisAngle_hopfSU2
assert_no_sorry quatAdjointR3_s3AxisAngle
assert_no_sorry quatAdjointR3_s3AxisAngle_half
assert_no_sorry quatAdjointR3_toR4_su2AxisAngle_half
assert_no_sorry inner_axis_quatAdjointR3_quatAxisAngle
assert_no_sorry inner_axis_quatAdjointR3_s3AxisAngle
assert_no_sorry quatAdjointR3_s3AxisAngle_of_inner_eq_zero
assert_no_sorry quatAdjointR3_s3AxisAngle_half_of_inner_eq_zero
assert_no_sorry inner_self_quatAdjointR3_quatAxisAngle
assert_no_sorry inner_self_quatAdjointR3_s3AxisAngle
assert_no_sorry inner_self_quatAdjointR3_s3AxisAngle_of_inner_eq_zero
assert_no_sorry inner_self_quatAdjointR3_s3AxisAngle_half_of_inner_eq_zero
assert_no_sorry inner_cross3_quatAdjointR3_quatAxisAngle
assert_no_sorry inner_cross3_quatAdjointR3_s3AxisAngle_half_of_inner_eq_zero
assert_no_sorry quatMul_quatAxisAngle_e3Basis0_e3Basis1_pi_div_two_ne
assert_no_sorry s3AxisAngle_s2Basis0_mul_s2Basis1_pi_div_two_ne
assert_no_sorry su2AxisAngle_s2Basis0_mul_s2Basis1_pi_div_two_ne
assert_no_sorry su2AdjointMatrix_su2AxisAngle_s2Basis0_s2Basis1_pi_div_four_ne
assert_no_sorry exists_s2_axes_su2AxisAngle_mul_ne
assert_no_sorry quatMul_two_quatOne_quatAxisAngle_quatConj_ne
assert_no_sorry exists_unnormalized_quat_conj_quatAxisAngle_ne
assert_no_sorry quatImVec
assert_no_sorry pureQuat
assert_no_sorry pureQuat_quatImVec_zero
assert_no_sorry quat_decomp
assert_no_sorry quatMul_pureQuat_quatImVec_self
assert_no_sorry quatConjAction
assert_no_sorry quatConjAction_pureQuat_quatImVec
assert_no_sorry so3Matrix
assert_no_sorry so3Matrix_mulVec_quatImVec
assert_no_sorry so3Matrix_diag
assert_no_sorry trace_so3Matrix
assert_no_sorry trace_so3Matrix_bounds
assert_no_sorry negOneS3
assert_no_sorry trace_so3Matrix_eq_three_iff
assert_no_sorry trace_so3Matrix_eq_neg_one_iff
assert_no_sorry trace_su2ToSO3Hom
assert_no_sorry trace_su2ToSO3Hom_eq_three_iff
assert_no_sorry trace_su2ToSO3Hom_eq_neg_one_iff
assert_no_sorry pureQuat_mem_S3
assert_no_sorry pureUnitQuat
assert_no_sorry trace_so3Matrix_pureUnitQuat
assert_no_sorry so3Matrix_pureUnitQuat_mulVec_self
assert_no_sorry pureUnitQuat_sq_eq_negOneS3
assert_no_sorry toSO3
assert_no_sorry toSO3_pureUnitQuat_sq

assert_pure_kernel _root_.PhysProof.SpecialUnitaryGroup.instContinuousMul
assert_pure_kernel _root_.PhysProof.SpecialUnitaryGroup.instContinuousInv
assert_pure_kernel _root_.PhysProof.SpecialUnitaryGroup.instIsTopologicalGroup
assert_pure_kernel entries_of_mem
assert_pure_kernel toR4
assert_pure_kernel sq_sum_row_zero
assert_pure_kernel norm_toR4
assert_pure_kernel continuous_toR4
assert_pure_kernel toR4_injective
assert_pure_kernel toR4_surjective_sphere
assert_pure_kernel toSphere
assert_pure_kernel continuous_toSphere
assert_pure_kernel toSphere_injective
assert_pure_kernel toSphere_surjective
assert_pure_kernel equivSphere
assert_pure_kernel homeomorphSphere
assert_pure_kernel simplyConnected
assert_pure_kernel quatOne
assert_pure_kernel norm_quatOne
assert_pure_kernel quatConj
assert_pure_kernel quatConj_quatConj
assert_pure_kernel norm_quatConj
assert_pure_kernel continuous_quatConj
assert_pure_kernel quatMul
assert_pure_kernel quatMul_assoc
assert_pure_kernel quatOne_quatMul
assert_pure_kernel quatMul_quatOne
assert_pure_kernel quatConj_quatMul_self
assert_pure_kernel quatMul_quatConj_self
assert_pure_kernel norm_quatMul
assert_pure_kernel continuous_quatMul
assert_pure_kernel toR4_one
assert_pure_kernel toR4_inv
assert_pure_kernel toR4_mul
assert_pure_kernel instGroupS3
assert_pure_kernel instContinuousMulS3
assert_pure_kernel instContinuousInvS3
assert_pure_kernel instIsTopologicalGroupS3
assert_pure_kernel toSphere_one
assert_pure_kernel toSphere_inv
assert_pure_kernel toSphere_mul
assert_pure_kernel mulEquivSphere
assert_pure_kernel negOne
assert_pure_kernel toR4_negOne
assert_pure_kernel negOne_ne_one
assert_pure_kernel pauliI
assert_pure_kernel pauliJ
assert_pure_kernel toR4_pauliI
assert_pure_kernel toR4_pauliJ
assert_pure_kernel pauliI_mul_pauliJ_ne_pauliJ_mul_pauliI
assert_pure_kernel hopfR4
assert_pure_kernel quatMul_toR4_pauliI_quatConj
assert_pure_kernel sq_sum_hopfR4
assert_pure_kernel norm_hopfR4
assert_pure_kernel norm_hopfR4_of_norm_eq_one
assert_pure_kernel norm_hopfR4_toR4
assert_pure_kernel continuous_hopfR4
assert_pure_kernel hopfS3
assert_pure_kernel continuous_hopfS3
assert_pure_kernel hopfSU2
assert_pure_kernel continuous_hopfSU2
assert_pure_kernel hopfSU2_val
assert_pure_kernel u1Subgroup
assert_pure_kernel toR4_u1Subgroup
assert_pure_kernel u1Subgroup_zero
assert_pure_kernel u1Subgroup_pi_div_two
assert_pure_kernel u1Subgroup_pi
assert_pure_kernel u1Subgroup_add
assert_pure_kernel u1Subgroup_neg
assert_pure_kernel continuous_u1Subgroup
assert_pure_kernel u1Subgroup_comm_pauliI
assert_pure_kernel hopfR4_quatMul_toR4_u1Subgroup
assert_pure_kernel hopfS3_mul_toSphere_u1Subgroup
assert_pure_kernel hopfSU2_mul_u1Subgroup
assert_pure_kernel hopfSU2_one
assert_pure_kernel hopfSU2_negOne
assert_pure_kernel hopfSU2_pauliI
assert_pure_kernel hopfSU2_pauliJ
assert_pure_kernel hopfSU2_one_ne_hopfSU2_pauliJ
assert_pure_kernel hopfR4_quatMul_toR4_pauliI
assert_pure_kernel hopfR4_toR4_pauliI_quatMul
assert_pure_kernel hopfR4_toR4_pauliJ_quatMul
assert_pure_kernel pythagoreanSU2
assert_pure_kernel toR4_pythagoreanSU2
assert_pure_kernel hopfSU2_pythagoreanSU2
assert_pure_kernel hopfSU2_pauliI_mul_pythagoreanSU2_ne_mul_pauliI
assert_pure_kernel exists_hopfSU2_left_u1Subgroup_ne
assert_pure_kernel quatConj_quatOne
assert_pure_kernel quatConj_neg
assert_pure_kernel quatConj_add
assert_pure_kernel quatConj_smul
assert_pure_kernel quatConj_quatMul
assert_pure_kernel quatMul_neg_left
assert_pure_kernel quatMul_neg_right
assert_pure_kernel neg_quatMul_neg
assert_pure_kernel smul_quatMul
assert_pure_kernel quatMul_smul
assert_pure_kernel norm_sq_eq_sum_sq
assert_pure_kernel quatConj_quatMul_self_eq_norm_sq_smul_quatOne
assert_pure_kernel quatMul_quatConj_self_eq_norm_sq_smul_quatOne
assert_pure_kernel pureImagQuat
assert_pure_kernel pureImagQuat_zero_coord
assert_pure_kernel quatConj_pureImagQuat
assert_pure_kernel norm_pureImagQuat
assert_pure_kernel pureImagQuat_injective
assert_pure_kernel pureImagQuat_smul
assert_pure_kernel pureImagQuat_pauliI
assert_pure_kernel pureImagQuat_pauliJ
assert_pure_kernel quatAdjointR3
assert_pure_kernel quatMul_pureImagQuat_quatConj
assert_pure_kernel quatAdjointR3_pauliI
assert_pure_kernel quatAdjointR3_quatOne
assert_pure_kernel quatAdjointR3_neg
assert_pure_kernel quatAdjointR3_smul_left
assert_pure_kernel quatAdjointR3_smul_right
assert_pure_kernel quatAdjointR3_quatMul
assert_pure_kernel hopfR4_quatMul
assert_pure_kernel norm_quatAdjointR3
assert_pure_kernel norm_quatAdjointR3_of_norm_eq_one
assert_pure_kernel quatAdjointR3_quatConj_self
assert_pure_kernel quatAdjointR3_quatConj_self_of_norm_eq_one
assert_pure_kernel quatAdjointR3_two_quatOne_ne_self
assert_pure_kernel s3AdjointS2
assert_pure_kernel s3AdjointS2_val
assert_pure_kernel s3AdjointS2_one
assert_pure_kernel s3AdjointS2_mul
assert_pure_kernel s3AdjointS2_inv_self
assert_pure_kernel hopfS3_mul
assert_pure_kernel su2AdjointS2
assert_pure_kernel su2AdjointS2_val
assert_pure_kernel su2AdjointS2_one
assert_pure_kernel su2AdjointS2_negOne
assert_pure_kernel su2AdjointS2_mul
assert_pure_kernel su2AdjointS2_inv_self
assert_pure_kernel su2AdjointS2_self_inv
assert_pure_kernel hopfSU2_mul
assert_pure_kernel hopfSU2_eq_su2AdjointS2_one
assert_pure_kernel su2AdjointS2_u1Subgroup_hopfSU2_one
assert_pure_kernel quatMul_zero_left
assert_pure_kernel quatMul_zero_right
assert_pure_kernel quatMul_add_left
assert_pure_kernel quatMul_add_right
assert_pure_kernel pureImagQuat_zero
assert_pure_kernel pureImagQuat_add
assert_pure_kernel pureImagQuat_neg
assert_pure_kernel pureImagQuat_sub
assert_pure_kernel quatAdjointR3_zero_right
assert_pure_kernel quatAdjointR3_add_right
assert_pure_kernel quatAdjointR3_neg_right
assert_pure_kernel quatAdjointR3_sub_right
assert_pure_kernel quatAdjointR3_not_additive_left
assert_pure_kernel quatAdjointLM
assert_pure_kernel quatAdjointLM_apply
assert_pure_kernel quatAdjointLM_quatOne
assert_pure_kernel quatAdjointLM_neg
assert_pure_kernel quatAdjointLM_quatMul
assert_pure_kernel inner_quatAdjointR3
assert_pure_kernel inner_quatAdjointR3_of_norm_eq_one
assert_pure_kernel inner_quatAdjointR3_toR4
assert_pure_kernel quatAdjointMatrix
assert_pure_kernel quatAdjointR3_apply_eq_mulVec
assert_pure_kernel quatAdjointMatrix_col_zero
assert_pure_kernel quatAdjointMatrix_quatOne
assert_pure_kernel quatAdjointMatrix_neg
assert_pure_kernel quatAdjointMatrix_smul
assert_pure_kernel quatAdjointMatrix_quatConj
assert_pure_kernel quatAdjointMatrix_quatMul
assert_pure_kernel quatAdjointMatrix_mul_transpose
assert_pure_kernel transpose_mul_quatAdjointMatrix
assert_pure_kernel quatAdjointMatrix_mul_transpose_of_norm_eq_one
assert_pure_kernel transpose_mul_quatAdjointMatrix_of_norm_eq_one
assert_pure_kernel trace_quatAdjointMatrix
assert_pure_kernel trace_quatAdjointMatrix_eq_four_mul_sq_sub_norm_sq
assert_pure_kernel det_quatAdjointMatrix_eq_sum_sq_cube
assert_pure_kernel det_quatAdjointMatrix
assert_pure_kernel det_quatAdjointMatrix_of_norm_eq_one
assert_pure_kernel det_quatAdjointMatrix_two_quatOne
assert_pure_kernel det_quatAdjointMatrix_two_quatOne_ne_one
assert_pure_kernel quatAdjointMatrix_eq_one_iff
assert_pure_kernel quatAdjointR3_eq_id_iff
assert_pure_kernel su2AdjointMatrix
assert_pure_kernel su2AdjointMatrix_one
assert_pure_kernel su2AdjointMatrix_negOne
assert_pure_kernel su2AdjointMatrix_mul
assert_pure_kernel su2AdjointMatrix_inv
assert_pure_kernel su2AdjointMatrix_mul_transpose
assert_pure_kernel transpose_mul_su2AdjointMatrix
assert_pure_kernel det_su2AdjointMatrix
assert_pure_kernel su2AdjointMatrix_eq_one_iff
assert_pure_kernel su2AdjointS2_eq_id_iff
assert_pure_kernel quatAdjointMatrix_mem_orthogonalGroup_of_norm_eq_one
assert_pure_kernel quatAdjointMatrix_mem_specialOrthogonalGroup_of_norm_eq_one
assert_pure_kernel su2AdjointMatrix_mem_orthogonalGroup
assert_pure_kernel su2AdjointMatrix_mem_specialOrthogonalGroup
assert_pure_kernel su2ToSO3
assert_pure_kernel su2ToSO3_val
assert_pure_kernel su2ToSO3_one
assert_pure_kernel su2ToSO3_negOne
assert_pure_kernel su2ToSO3_mul
assert_pure_kernel su2ToSO3Hom
assert_pure_kernel su2ToSO3Hom_apply
assert_pure_kernel su2ToSO3Hom_negOne
assert_pure_kernel su2ToSO3Hom_eq_one_iff
assert_pure_kernel mem_ker_su2ToSO3Hom_iff
assert_pure_kernel su2ToSO3Hom_not_injective
assert_pure_kernel norm_sq_eq_sum_sq_r3
assert_pure_kernel inner_eq_sum_r3
assert_pure_kernel cross3
assert_pure_kernel cross3_zero_left
assert_pure_kernel cross3_zero_right
assert_pure_kernel cross3_self
assert_pure_kernel cross3_anticomm
assert_pure_kernel cross3_add_left
assert_pure_kernel cross3_add_right
assert_pure_kernel cross3_neg_left
assert_pure_kernel cross3_neg_right
assert_pure_kernel cross3_sub_left
assert_pure_kernel cross3_sub_right
assert_pure_kernel cross3_smul_left
assert_pure_kernel cross3_smul_right
assert_pure_kernel inner_self_cross3_left
assert_pure_kernel inner_self_cross3_right
assert_pure_kernel inner_cross3_left
assert_pure_kernel norm_cross3_sq_add_inner_sq
assert_pure_kernel norm_cross3_le
assert_pure_kernel cross3_cross3
assert_pure_kernel cross3_jacobi
assert_pure_kernel quatMul_pureImagQuat_pureImagQuat
assert_pure_kernel commutator_pureImagQuat
assert_pure_kernel commutator_pureImagQuat_eq_pureImagQuat_two_smul
assert_pure_kernel anticommutator_pureImagQuat
assert_pure_kernel commutator_pureImagQuat_ne_pureImagQuat_cross3_basis
assert_pure_kernel exists_commutator_pureImagQuat_ne_pureImagQuat_cross3
assert_pure_kernel quatAdjointR3_cross3
assert_pure_kernel quatAdjointR3_cross3_of_norm_eq_one
assert_pure_kernel quatAdjointR3_toR4_cross3
assert_pure_kernel quatAdjointR3_two_quatOne_cross3_ne
assert_pure_kernel hatMatrix
assert_pure_kernel hatMatrix_zero
assert_pure_kernel hatMatrix_add
assert_pure_kernel hatMatrix_smul
assert_pure_kernel hatMatrix_neg
assert_pure_kernel hatMatrix_injective
assert_pure_kernel transpose_hatMatrix
assert_pure_kernel trace_hatMatrix
assert_pure_kernel hatMatrix_mulVec_eq_cross3
assert_pure_kernel hatMatrix_cross3
assert_pure_kernel quatAdjointMatrix_mul_hatMatrix_mul_transpose
assert_pure_kernel su2AdjointMatrix_conj_hatMatrix
assert_pure_kernel quatImagPart
assert_pure_kernel quatImagPart_zero
assert_pure_kernel quatImagPart_quatOne
assert_pure_kernel quatImagPart_neg
assert_pure_kernel quatImagPart_add
assert_pure_kernel quatImagPart_smul
assert_pure_kernel quatImagPart_quatConj
assert_pure_kernel quatImagPart_pureImagQuat
assert_pure_kernel pureImagQuat_quatImagPart_of_zero_coord
assert_pure_kernel norm_sq_eq_sq_add_norm_quatImagPart_sq
assert_pure_kernel quatAdjointR3_eq_rodrigues
assert_pure_kernel quatAdjointR3_quatImagPart
assert_pure_kernel quatAdjointR3_quatImagPart_of_norm_eq_one
assert_pure_kernel quatAdjointMatrix_eq_add_hatMatrix_add_hatMatrix_sq
assert_pure_kernel quatAdjointMatrix_eq_one_add_hatMatrix_of_norm_eq_one
assert_pure_kernel quatAdjointMatrix_sub_transpose
assert_pure_kernel quatRotX
assert_pure_kernel quatRotY
assert_pure_kernel quatRotZ
assert_pure_kernel toR4_u1Subgroup_eq_quatRotX
assert_pure_kernel quatRotX_zero
assert_pure_kernel quatRotY_zero
assert_pure_kernel quatRotZ_zero
assert_pure_kernel quatRotX_pi
assert_pure_kernel quatRotY_pi
assert_pure_kernel quatRotZ_pi
assert_pure_kernel quatRotX_pi_div_two
assert_pure_kernel quatRotY_pi_div_two
assert_pure_kernel quatConj_quatRotX
assert_pure_kernel quatConj_quatRotY
assert_pure_kernel quatConj_quatRotZ
assert_pure_kernel quatMul_quatRotX
assert_pure_kernel quatMul_quatRotY
assert_pure_kernel quatMul_quatRotZ
assert_pure_kernel norm_quatRotX
assert_pure_kernel norm_quatRotY
assert_pure_kernel norm_quatRotZ
assert_pure_kernel rotMatrixX
assert_pure_kernel rotMatrixY
assert_pure_kernel rotMatrixZ
assert_pure_kernel rotMatrixX_zero
assert_pure_kernel rotMatrixY_zero
assert_pure_kernel rotMatrixZ_zero
assert_pure_kernel rotMatrixX_add
assert_pure_kernel rotMatrixY_add
assert_pure_kernel rotMatrixZ_add
assert_pure_kernel trace_rotMatrixX
assert_pure_kernel trace_rotMatrixY
assert_pure_kernel trace_rotMatrixZ
assert_pure_kernel quatAdjointMatrix_quatRotX
assert_pure_kernel quatAdjointMatrix_quatRotY
assert_pure_kernel quatAdjointMatrix_quatRotZ
assert_pure_kernel su2AdjointMatrix_u1Subgroup
assert_pure_kernel trace_quatAdjointMatrix_quatRotX
assert_pure_kernel trace_quatAdjointMatrix_quatRotY
assert_pure_kernel trace_quatAdjointMatrix_quatRotZ
assert_pure_kernel trace_su2AdjointMatrix_u1Subgroup
assert_pure_kernel su2AdjointMatrix_u1Subgroup_pi_div_four
assert_pure_kernel su2AdjointMatrix_u1Subgroup_pi_div_two
assert_pure_kernel su2AdjointMatrix_pauliI
assert_pure_kernel su2AdjointMatrix_pauliJ
assert_pure_kernel trace_su2AdjointMatrix_u1Subgroup_pi_div_two
assert_pure_kernel su2AdjointMatrix_u1Subgroup_pi_div_two_ne_rotMatrixX_pi_div_two
assert_pure_kernel exists_theta_su2AdjointMatrix_u1Subgroup_ne_rotMatrixX
assert_pure_kernel quatAxisAngle
assert_pure_kernel quatAxisAngle_eq_smul_quatOne_add_smul_pureImagQuat
assert_pure_kernel quatAxisAngle_zero_coord
assert_pure_kernel quatImagPart_quatAxisAngle
assert_pure_kernel quatAxisAngle_zero_angle
assert_pure_kernel quatAxisAngle_zero_axis
assert_pure_kernel quatAxisAngle_pi
assert_pure_kernel quatAxisAngle_pi_div_two
assert_pure_kernel quatConj_quatAxisAngle
assert_pure_kernel quatAxisAngle_neg_angle
assert_pure_kernel quatAxisAngle_neg_axis
assert_pure_kernel quatAxisAngle_neg_axis_neg_angle
assert_pure_kernel quatAxisAngle_add_pi
assert_pure_kernel quatAxisAngle_add_two_pi
assert_pure_kernel e3Basis0
assert_pure_kernel e3Basis1
assert_pure_kernel e3Basis2
assert_pure_kernel norm_e3Basis0
assert_pure_kernel norm_e3Basis1
assert_pure_kernel norm_e3Basis2
assert_pure_kernel quatAxisAngle_e3Basis0
assert_pure_kernel quatAxisAngle_e3Basis1
assert_pure_kernel quatAxisAngle_e3Basis2
assert_pure_kernel norm_sq_quatAxisAngle
assert_pure_kernel norm_sq_quatAxisAngle_of_norm_eq_one
assert_pure_kernel norm_quatAxisAngle_of_norm_eq_one
assert_pure_kernel quatMul_quatAxisAngle_same_axis
assert_pure_kernel quatMul_quatAxisAngle_of_norm_eq_one
assert_pure_kernel quatMul_quatAxisAngle_neg_of_norm_eq_one
assert_pure_kernel quatMul_neg_quatAxisAngle_of_norm_eq_one
assert_pure_kernel quatAdjointR3_quatAxisAngle_self
assert_pure_kernel quatAdjointR3_quatAxisAngle_self_of_norm_eq_one
assert_pure_kernel quatAdjointR3_quatAxisAngle
assert_pure_kernel quatAdjointR3_quatAxisAngle_of_norm_eq_one
assert_pure_kernel quatAdjointMatrix_quatAxisAngle
assert_pure_kernel quatAdjointMatrix_quatAxisAngle_of_norm_eq_one
assert_pure_kernel quatAdjointMatrix_quatAxisAngle_sub_transpose
assert_pure_kernel trace_quatAdjointMatrix_quatAxisAngle
assert_pure_kernel trace_quatAdjointMatrix_quatAxisAngle_of_norm_eq_one
assert_pure_kernel quatAdjointMatrix_quatAxisAngle_mem_specialOrthogonalGroup_of_norm_eq_one
assert_pure_kernel exists_su2_su2AdjointMatrix_eq_quatAxisAngle_of_norm_eq_one
assert_pure_kernel rotMatrixX_neg
assert_pure_kernel rotMatrixY_neg
assert_pure_kernel rotMatrixZ_neg
assert_pure_kernel rotMatrixX_mul_transpose
assert_pure_kernel rotMatrixY_mul_transpose
assert_pure_kernel rotMatrixZ_mul_transpose
assert_pure_kernel det_rotMatrixX
assert_pure_kernel det_rotMatrixY
assert_pure_kernel det_rotMatrixZ
assert_pure_kernel rotMatrixX_mem_specialOrthogonalGroup
assert_pure_kernel rotMatrixY_mem_specialOrthogonalGroup
assert_pure_kernel rotMatrixZ_mem_specialOrthogonalGroup
assert_pure_kernel exists_su2_su2AdjointMatrix_eq_rotMatrixX
assert_pure_kernel exists_su2_su2AdjointMatrix_eq_rotMatrixY
assert_pure_kernel exists_su2_su2AdjointMatrix_eq_rotMatrixZ
assert_pure_kernel exists_su2_su2AdjointMatrix_eq_eulerZYX
assert_pure_kernel norm_quatAxisAngle_two_smul_e3Basis0_pi_div_two
assert_pure_kernel norm_quatAxisAngle_two_smul_e3Basis0_pi_div_two_ne_one
assert_pure_kernel trace_quatAdjointMatrix_quatAxisAngle_two_smul_e3Basis0_pi_div_two
assert_pure_kernel trace_quatAdjointMatrix_quatAxisAngle_two_smul_e3Basis0_pi_div_two_ne
assert_pure_kernel exists_unnormalized_axis_quatAxisAngle_norm_and_trace_ne
assert_pure_kernel quatAdjointMatrix_quatAxisAngle_pi_div_two_sub_transpose_eq_zero
assert_pure_kernel quatAdjointMatrix_quatAxisAngle_neg_axis_pi_div_two
assert_pure_kernel eq_smul_quatOne_add_pureImagQuat_quatImagPart
assert_pure_kernel quatConj_eq_smul_quatOne_sub_pureImagQuat_quatImagPart
assert_pure_kernel quatImagPart_eq_zero_iff
assert_pure_kernel norm_quatImagPart_eq_zero_iff
assert_pure_kernel sq_zero_coord_le_norm_sq
assert_pure_kernel abs_zero_coord_le_norm
assert_pure_kernel abs_zero_coord_le_one_of_norm_eq_one
assert_pure_kernel neg_one_le_zero_coord_of_norm_eq_one
assert_pure_kernel zero_coord_le_one_of_norm_eq_one
assert_pure_kernel norm_quatImagPart_sq_of_norm_eq_one
assert_pure_kernel norm_quatImagPart_eq_sqrt_of_norm_eq_one
assert_pure_kernel quatImagPart_eq_zero_of_norm_eq_one_of_zero_coord_eq_one
assert_pure_kernel eq_quatOne_of_norm_eq_one_of_zero_coord_eq_one
assert_pure_kernel quatImagPart_eq_zero_of_norm_eq_one_of_zero_coord_eq_neg_one
assert_pure_kernel eq_neg_quatOne_of_norm_eq_one_of_zero_coord_eq_neg_one
assert_pure_kernel eq_quatOne_or_neg_quatOne_of_norm_eq_one_of_quatImagPart_eq_zero
assert_pure_kernel quatPolarAngle
assert_pure_kernel quatPolarAngle_quatOne
assert_pure_kernel quatPolarAngle_neg_quatOne
assert_pure_kernel quatPolarAngle_pureImagQuat
assert_pure_kernel quatPolarAngle_nonneg
assert_pure_kernel quatPolarAngle_le_pi
assert_pure_kernel cos_quatPolarAngle_of_norm_eq_one
assert_pure_kernel sin_quatPolarAngle_of_norm_eq_one
assert_pure_kernel quatNormalizedImagAxis
assert_pure_kernel quatNormalizedImagAxis_of_quatImagPart_eq_zero
assert_pure_kernel norm_quatNormalizedImagAxis_of_quatImagPart_ne_zero
assert_pure_kernel smul_quatNormalizedImagAxis
assert_pure_kernel eq_quatAxisAngle_quatNormalizedImagAxis_of_norm_eq_one
assert_pure_kernel quatUnitAxis
assert_pure_kernel quatUnitAxis_of_quatImagPart_eq_zero
assert_pure_kernel quatUnitAxis_of_quatImagPart_ne_zero
assert_pure_kernel quatUnitAxis_quatOne
assert_pure_kernel quatUnitAxis_neg_quatOne
assert_pure_kernel norm_quatUnitAxis
assert_pure_kernel smul_quatUnitAxis
assert_pure_kernel eq_quatAxisAngle_quatUnitAxis_of_norm_eq_one
assert_pure_kernel exists_unit_axis_angle_of_norm_eq_one
assert_pure_kernel toR4_eq_quatAxisAngle_quatUnitAxis
assert_pure_kernel exists_unit_axis_angle_toR4
assert_pure_kernel su2AdjointMatrix_eq_euler_rodrigues_quatUnitAxis
assert_pure_kernel trace_su2AdjointMatrix_eq_one_add_two_cos_quatPolarAngle
assert_pure_kernel quatMul_pureImagQuat_self
assert_pure_kernel quatMul_pureImagQuat_self_of_norm_eq_one
assert_pure_kernel pureImagQuat_eq_quatAxisAngle_pi_div_two
assert_pure_kernel quatAdjointR3_pureImagQuat
assert_pure_kernel quatAdjointR3_pureImagQuat_of_norm_eq_one
assert_pure_kernel quatAdjointMatrix_pureImagQuat
assert_pure_kernel quatAdjointMatrix_pureImagQuat_of_norm_eq_one
assert_pure_kernel transpose_quatAdjointMatrix_pureImagQuat
assert_pure_kernel quatAdjointMatrix_pureImagQuat_mul_self_of_norm_eq_one
assert_pure_kernel trace_quatAdjointMatrix_pureImagQuat
assert_pure_kernel trace_quatAdjointMatrix_pureImagQuat_of_norm_eq_one
assert_pure_kernel quatNormalizedImagAxis_quatOne
assert_pure_kernel quatNormalizedImagAxis_neg_quatOne
assert_pure_kernel norm_quatNormalizedImagAxis_quatOne
assert_pure_kernel norm_quatNormalizedImagAxis_quatOne_ne_one
assert_pure_kernel norm_quatNormalizedImagAxis_neg_quatOne_ne_one
assert_pure_kernel exists_unit_quat_norm_quatNormalizedImagAxis_ne_one
assert_pure_kernel s2Basis0
assert_pure_kernel s2Basis1
assert_pure_kernel s2Basis2
assert_pure_kernel s2Basis0_val
assert_pure_kernel s2Basis1_val
assert_pure_kernel s2Basis2_val
assert_pure_kernel hopfSU2_one_eq_s2Basis0
assert_pure_kernel s2Neg
assert_pure_kernel s2Neg_val
assert_pure_kernel s2Neg_s2Neg
assert_pure_kernel s3AdjointS2_s2Neg
assert_pure_kernel su2AdjointS2_s2Neg
assert_pure_kernel s3AxisAngle
assert_pure_kernel s3AxisAngle_val
assert_pure_kernel su2AxisAngle
assert_pure_kernel mulEquivSphere_su2AxisAngle
assert_pure_kernel toSphere_su2AxisAngle
assert_pure_kernel toR4_su2AxisAngle
assert_pure_kernel quatMul_s3AxisAngle
assert_pure_kernel s3AxisAngle_add
assert_pure_kernel s3AxisAngle_zero
assert_pure_kernel s3AxisAngle_neg
assert_pure_kernel s3AxisAngle_inv
assert_pure_kernel s3AxisAngle_s2Neg
assert_pure_kernel s3AxisAngle_s2Neg_neg
assert_pure_kernel s3AxisAngle_comm
assert_pure_kernel su2AxisAngle_add
assert_pure_kernel su2AxisAngle_zero
assert_pure_kernel su2AxisAngle_pi
assert_pure_kernel su2AxisAngle_neg
assert_pure_kernel su2AxisAngle_inv
assert_pure_kernel su2AxisAngle_s2Neg
assert_pure_kernel su2AxisAngle_s2Neg_neg
assert_pure_kernel su2AxisAngle_comm
assert_pure_kernel su2AxisAngle_s2Basis0
assert_pure_kernel su2AxisAngle_s2Basis0_pi_div_two
assert_pure_kernel su2AxisAngle_s2Basis1_pi_div_two
assert_pure_kernel quatAdjointR3_s3AxisAngle_self
assert_pure_kernel s3AdjointS2_s3AxisAngle_self
assert_pure_kernel quatAdjointR3_toR4_su2AxisAngle_self
assert_pure_kernel su2AdjointS2_su2AxisAngle_self
assert_pure_kernel quatAdjointMatrix_quatAxisAngle_mulVec_self_of_norm_eq_one
assert_pure_kernel quatAdjointMatrix_s3AxisAngle_mulVec_self
assert_pure_kernel su2AdjointMatrix_su2AxisAngle_mulVec_self
assert_pure_kernel su2AdjointMatrix_su2AxisAngle
assert_pure_kernel su2AdjointMatrix_su2AxisAngle_eq_euler_rodrigues
assert_pure_kernel su2AdjointMatrix_su2AxisAngle_half_eq_euler_rodrigues
assert_pure_kernel trace_quatAdjointMatrix_s3AxisAngle
assert_pure_kernel trace_su2AdjointMatrix_su2AxisAngle
assert_pure_kernel trace_quatAdjointMatrix_s3AxisAngle_half
assert_pure_kernel trace_su2AdjointMatrix_su2AxisAngle_half
assert_pure_kernel arccos_trace_quatAdjointMatrix_s3AxisAngle_half
assert_pure_kernel arccos_trace_su2AdjointMatrix_su2AxisAngle_half
assert_pure_kernel arccos_trace_su2AdjointMatrix_su2AxisAngle
assert_pure_kernel quatMul_quatAxisAngle_quatConj
assert_pure_kernel quatMul_quatAxisAngle_quatConj_of_norm_eq_one
assert_pure_kernel quatMul_quatMul_quatAxisAngle_quatConj_of_norm_eq_one
assert_pure_kernel quatMul_s3AxisAngle_quatConj
assert_pure_kernel s3AxisAngle_conj
assert_pure_kernel su2AxisAngle_conj
assert_pure_kernel su2AdjointMatrix_su2AxisAngle_conj
assert_pure_kernel u1Subgroup_conj_eq_su2AxisAngle_hopfSU2
assert_pure_kernel quatAdjointR3_s3AxisAngle
assert_pure_kernel quatAdjointR3_s3AxisAngle_half
assert_pure_kernel quatAdjointR3_toR4_su2AxisAngle_half
assert_pure_kernel inner_axis_quatAdjointR3_quatAxisAngle
assert_pure_kernel inner_axis_quatAdjointR3_s3AxisAngle
assert_pure_kernel quatAdjointR3_s3AxisAngle_of_inner_eq_zero
assert_pure_kernel quatAdjointR3_s3AxisAngle_half_of_inner_eq_zero
assert_pure_kernel inner_self_quatAdjointR3_quatAxisAngle
assert_pure_kernel inner_self_quatAdjointR3_s3AxisAngle
assert_pure_kernel inner_self_quatAdjointR3_s3AxisAngle_of_inner_eq_zero
assert_pure_kernel inner_self_quatAdjointR3_s3AxisAngle_half_of_inner_eq_zero
assert_pure_kernel inner_cross3_quatAdjointR3_quatAxisAngle
assert_pure_kernel inner_cross3_quatAdjointR3_s3AxisAngle_half_of_inner_eq_zero
assert_pure_kernel quatMul_quatAxisAngle_e3Basis0_e3Basis1_pi_div_two_ne
assert_pure_kernel s3AxisAngle_s2Basis0_mul_s2Basis1_pi_div_two_ne
assert_pure_kernel su2AxisAngle_s2Basis0_mul_s2Basis1_pi_div_two_ne
assert_pure_kernel su2AdjointMatrix_su2AxisAngle_s2Basis0_s2Basis1_pi_div_four_ne
assert_pure_kernel exists_s2_axes_su2AxisAngle_mul_ne
assert_pure_kernel quatMul_two_quatOne_quatAxisAngle_quatConj_ne
assert_pure_kernel exists_unnormalized_quat_conj_quatAxisAngle_ne
assert_pure_kernel quatImVec
assert_pure_kernel pureQuat
assert_pure_kernel pureQuat_quatImVec_zero
assert_pure_kernel quat_decomp
assert_pure_kernel quatMul_pureQuat_quatImVec_self
assert_pure_kernel quatConjAction
assert_pure_kernel quatConjAction_pureQuat_quatImVec
assert_pure_kernel so3Matrix
assert_pure_kernel so3Matrix_mulVec_quatImVec
assert_pure_kernel so3Matrix_diag
assert_pure_kernel trace_so3Matrix
assert_pure_kernel trace_so3Matrix_bounds
assert_pure_kernel negOneS3
assert_pure_kernel trace_so3Matrix_eq_three_iff
assert_pure_kernel trace_so3Matrix_eq_neg_one_iff
assert_pure_kernel trace_su2ToSO3Hom
assert_pure_kernel trace_su2ToSO3Hom_eq_three_iff
assert_pure_kernel trace_su2ToSO3Hom_eq_neg_one_iff
assert_pure_kernel pureQuat_mem_S3
assert_pure_kernel pureUnitQuat
assert_pure_kernel trace_so3Matrix_pureUnitQuat
assert_pure_kernel so3Matrix_pureUnitQuat_mulVec_self
assert_pure_kernel pureUnitQuat_sq_eq_negOneS3
assert_pure_kernel toSO3
assert_pure_kernel toSO3_pureUnitQuat_sq

end
end SpecialUnitaryGroup.SU2
end PhysProof
