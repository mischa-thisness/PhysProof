import PhysProof.Physics.QFT.Axioms.MinkowskiCausalRigidity
import PhysProof.Foundations.Metatheory.StatementCoupling

/-! Null Curvature Tensor Rigidity — Additive, degree-2 future-null, SO+(1,3)-invariant pointwise 4D algebraic curvature scalars equal c·Ric(k,k); excludes curvature derivatives, higher powers, extra fields, and nonlocal terms. -/

noncomputable section

open Matrix PhysProof.LCQFT

namespace PhysProof.NullCurvatureTensorRigidity

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure AlgCurvatureTensor4 where
  toFun : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ
  antisymm_left : ∀ a b c d, toFun a b c d = -toFun b a c d
  antisymm_right : ∀ a b c d, toFun a b c d = -toFun a b d c
  bianchi : ∀ a b c d, toFun a b c d + toFun a c d b + toFun a d b c = 0

def AlgCurvatureTensor4.zero : AlgCurvatureTensor4 where
  toFun _ _ _ _ := 0
  antisymm_left _ _ _ _ := by norm_num
  antisymm_right _ _ _ _ := by norm_num
  bianchi _ _ _ _ := by norm_num

def AlgCurvatureTensor4.add (R₁ R₂ : AlgCurvatureTensor4) : AlgCurvatureTensor4 where
  toFun a b c d := R₁.toFun a b c d + R₂.toFun a b c d
  antisymm_left a b c d := by
    rw [R₁.antisymm_left a b c d, R₂.antisymm_left a b c d]
    ring
  antisymm_right a b c d := by
    rw [R₁.antisymm_right a b c d, R₂.antisymm_right a b c d]
    ring
  bianchi a b c d := by
    have h₁ := R₁.bianchi a b c d
    have h₂ := R₂.bianchi a b c d
    linarith

def AlgCurvatureTensor4.smul (r : ℝ) (R : AlgCurvatureTensor4) : AlgCurvatureTensor4 where
  toFun a b c d := r * R.toFun a b c d
  antisymm_left a b c d := by
    rw [R.antisymm_left a b c d]
    ring
  antisymm_right a b c d := by
    rw [R.antisymm_right a b c d]
    ring
  bianchi a b c d := by
    have h := R.bianchi a b c d
    linear_combination r * h

def ricciTensor (R : AlgCurvatureTensor4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a c => ∑ b : Fin 4, ∑ d : Fin 4, minkowskiMetric b d * R.toFun b a d c

def ricciNull (R : AlgCurvatureTensor4) (k : MinkowskiSpace) : ℝ :=
  k ⬝ᵥ (ricciTensor R *ᵥ k)

def scalarCurvature (R : AlgCurvatureTensor4) : ℝ :=
  ∑ a : Fin 4, ∑ c : Fin 4, minkowskiMetric a c * ricciTensor R a c

def lorentzActRiemann (Λ : RestrictedLorentzGroup) (R : AlgCurvatureTensor4) :
    AlgCurvatureTensor4 where
  toFun a b c d :=
    ∑ i : Fin 4, ∑ j : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
      (Λ⁻¹).val i a * (Λ⁻¹).val j b * (Λ⁻¹).val p c * (Λ⁻¹).val q d * R.toFun i j p q
  antisymm_left a b c d := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [R.antisymm_left i j p q]
    ring
  antisymm_right a b c d := by
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
    rw [R.antisymm_right i j p q]
    ring
  bianchi a b c d := by
    have h2 :
        (∑ i : Fin 4, ∑ j : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
            (Λ⁻¹).val i a * (Λ⁻¹).val j c * (Λ⁻¹).val p d * (Λ⁻¹).val q b * R.toFun i j p q) =
          ∑ i : Fin 4, ∑ j : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
            (Λ⁻¹).val i a * (Λ⁻¹).val j b * (Λ⁻¹).val p c * (Λ⁻¹).val q d * R.toFun i p q j := by
      refine Finset.sum_congr rfl fun i _ => ?_
      trans (∑ p : Fin 4, ∑ j : Fin 4, ∑ q : Fin 4,
          (Λ⁻¹).val i a * (Λ⁻¹).val p c * (Λ⁻¹).val q d * (Λ⁻¹).val j b * R.toFun i p q j)
      · refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ =>
          Finset.sum_congr rfl fun q _ => by ring
    have h3 :
        (∑ i : Fin 4, ∑ j : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
            (Λ⁻¹).val i a * (Λ⁻¹).val j d * (Λ⁻¹).val p b * (Λ⁻¹).val q c * R.toFun i j p q) =
          ∑ i : Fin 4, ∑ j : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
            (Λ⁻¹).val i a * (Λ⁻¹).val j b * (Λ⁻¹).val p c * (Λ⁻¹).val q d * R.toFun i q j p := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    rw [h2, h3]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
      Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
    have hb := R.bianchi i j p q
    linear_combination
      (Λ⁻¹).val i a * (Λ⁻¹).val j b * (Λ⁻¹).val p c * (Λ⁻¹).val q d * hb

def kulkarniNomizu (A B : Matrix (Fin 4) (Fin 4) ℝ)
    (hA : Aᵀ = A) (hB : Bᵀ = B) : AlgCurvatureTensor4 where
  toFun a b c d :=
    A a c * B b d - A a d * B b c - A b c * B a d + A b d * B a c
  antisymm_left _ _ _ _ := by ring
  antisymm_right _ _ _ _ := by ring
  bianchi a b c d := by
    have hA1 : A b c = A c b := congrFun (congrFun hA c) b
    have hA2 : A b d = A d b := congrFun (congrFun hA d) b
    have hA3 : A c d = A d c := congrFun (congrFun hA d) c
    have hB1 : B b c = B c b := congrFun (congrFun hB c) b
    have hB2 : B b d = B d b := congrFun (congrFun hB d) b
    have hB3 : B c d = B d c := congrFun (congrFun hB d) c
    rw [hA1, hA2, hA3, hB1, hB2, hB3]
    ring

def stdFutureNull : MinkowskiSpace := ![1, 1, 0, 0]

def ricciWitness : AlgCurvatureTensor4 :=
  kulkarniNomizu (Matrix.diagonal ![1, 0, 0, 0]) (Matrix.diagonal ![0, 0, 1, 0])
    (Matrix.diagonal_transpose _) (Matrix.diagonal_transpose _)

def weylWitness : AlgCurvatureTensor4 :=
  kulkarniNomizu (Matrix.diagonal ![1, 1, 0, 0]) (Matrix.diagonal ![0, 0, 1, -1])
    (Matrix.diagonal_transpose _) (Matrix.diagonal_transpose _)

def frameComponentScalar (R : AlgCurvatureTensor4) (k : MinkowskiSpace) : ℝ :=
  ∑ a : Fin 4, ∑ c : Fin 4, R.toFun a 2 c 2 * k a * k c

def absRicciNull (R : AlgCurvatureTensor4) (k : MinkowskiSpace) : ℝ :=
  |ricciNull R k|

def timeSplitRicciNull (R : AlgCurvatureTensor4) (k : MinkowskiSpace) : ℝ :=
  if 0 < k 0 then ricciNull R k else 2 * ricciNull R k

private lemma algCurvatureTensor4_ext {R₁ R₂ : AlgCurvatureTensor4}
    (h : ∀ a b c d, R₁.toFun a b c d = R₂.toFun a b c d) : R₁ = R₂ := by
  cases R₁ with
  | mk f₁ a₁ b₁ c₁ =>
    cases R₂ with
    | mk f₂ a₂ b₂ c₂ =>
      have hf : f₁ = f₂ :=
        funext fun a => funext fun b => funext fun c => funext fun d => h a b c d
      subst hf
      rfl

private lemma algCurvatureTensor4_pair_symm (R : AlgCurvatureTensor4) (a b c d : Fin 4) :
    R.toFun a b c d = R.toFun c d a b := by
  have h1 := R.bianchi a b c d
  have h2 := R.bianchi b c d a
  have h3 := R.bianchi c d a b
  have h4 := R.bianchi d a b c
  have e1 : R.toFun b a c d = -R.toFun a b c d := R.antisymm_left b a c d
  have e2 : R.toFun c a b d = R.toFun a c d b := by
    rw [R.antisymm_left c a b d, R.antisymm_right a c b d]
    ring
  have e3 : R.toFun c b d a = -R.toFun b c d a := R.antisymm_left c b d a
  have e4 : R.toFun d a b c = -R.toFun a d b c := R.antisymm_left d a b c
  have e5 : R.toFun d b c a = R.toFun b d a c := by
    rw [R.antisymm_left d b c a, R.antisymm_right b d c a]
    ring
  have e6 : R.toFun d c a b = -R.toFun c d a b := R.antisymm_left d c a b
  linarith

private lemma isFutureNull_stdFutureNull : IsFutureNull stdFutureNull := by
  refine ⟨by norm_num [stdFutureNull], ?_⟩
  rw [lorentzInner_apply]
  norm_num [stdFutureNull]

private lemma lorentz_mul_minkowski_mul_transpose (Λ : RestrictedLorentzGroup) :
    Λ.val * minkowskiMetric * Λ.val.transpose = minkowskiMetric := by
  have hm := Λ.prop.1
  have hd := Λ.prop.2.1
  have hunit : IsUnit Λ.val.det := by
    rw [hd]
    exact isUnit_one
  have hsq := minkowskiMetric_sq_eq_one
  have step1 : Λ.val.transpose * minkowskiMetric = minkowskiMetric * Λ.val⁻¹ := by
    calc Λ.val.transpose * minkowskiMetric
        = Λ.val.transpose * minkowskiMetric * Λ.val * Λ.val⁻¹ := by
          rw [mul_assoc (Λ.val.transpose * minkowskiMetric), mul_nonsing_inv _ hunit, mul_one]
      _ = minkowskiMetric * Λ.val⁻¹ := by rw [hm]
  have step2 : Λ.val.transpose = minkowskiMetric * Λ.val⁻¹ * minkowskiMetric := by
    calc Λ.val.transpose
        = Λ.val.transpose * minkowskiMetric * minkowskiMetric := by
          rw [mul_assoc, hsq, mul_one]
      _ = minkowskiMetric * Λ.val⁻¹ * minkowskiMetric := by rw [step1]
  calc Λ.val * minkowskiMetric * Λ.val.transpose
      = Λ.val * minkowskiMetric * (minkowskiMetric * Λ.val⁻¹ * minkowskiMetric) := by rw [step2]
    _ = Λ.val * ((minkowskiMetric * minkowskiMetric) * (Λ.val⁻¹ * minkowskiMetric)) := by
        simp only [mul_assoc]
    _ = (Λ.val * Λ.val⁻¹) * minkowskiMetric := by rw [hsq, one_mul, ← mul_assoc]
    _ = minkowskiMetric := by rw [mul_nonsing_inv _ hunit, one_mul]

private lemma ricciTensor_lorentzActRiemann (Λ : RestrictedLorentzGroup) (R : AlgCurvatureTensor4) :
    ricciTensor (lorentzActRiemann Λ R) =
      (Λ⁻¹).val.transpose * ricciTensor R * (Λ⁻¹).val := by
  have hη : (Λ⁻¹).val * minkowskiMetric * (Λ⁻¹).val.transpose = minkowskiMetric :=
    lorentz_mul_minkowski_mul_transpose Λ⁻¹
  have hmove4 : ∀ (g : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
      (∑ x : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4, g x i j p q) =
      ∑ i : Fin 4, ∑ j : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4, ∑ x : Fin 4, g x i j p q := by
    intro g
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
  ext a c
  simp only [ricciTensor, lorentzActRiemann, Matrix.of_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  have hsum2 :
      (∑ b : Fin 4, ∑ d : Fin 4, minkowskiMetric b d *
        ∑ i : Fin 4, ∑ j : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
          (Λ⁻¹).val i b * (Λ⁻¹).val j a * (Λ⁻¹).val p d * (Λ⁻¹).val q c * R.toFun i j p q) =
      ∑ i : Fin 4, ∑ j : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
        ((Λ⁻¹).val * minkowskiMetric * (Λ⁻¹).val.transpose) i p *
          (Λ⁻¹).val j a * (Λ⁻¹).val q c * R.toFun i j p q := by
    simp_rw [Finset.mul_sum]
    have h1 :
        (∑ b : Fin 4, ∑ d : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
          minkowskiMetric b d *
            ((Λ⁻¹).val i b * (Λ⁻¹).val j a * (Λ⁻¹).val p d * (Λ⁻¹).val q c * R.toFun i j p q)) =
        ∑ i : Fin 4, ∑ j : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4,
          minkowskiMetric b d *
            ((Λ⁻¹).val i b * (Λ⁻¹).val j a * (Λ⁻¹).val p d * (Λ⁻¹).val q c * R.toFun i j p q) := by
      trans (∑ b : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4, ∑ d : Fin 4,
          minkowskiMetric b d *
            ((Λ⁻¹).val i b * (Λ⁻¹).val j a * (Λ⁻¹).val p d * (Λ⁻¹).val q c * R.toFun i j p q))
      · refine Finset.sum_congr rfl fun b _ => hmove4 _
      · exact hmove4 _
    rw [h1]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    have hm :
        ((Λ⁻¹).val * minkowskiMetric * (Λ⁻¹).val.transpose) i p =
          ∑ b : Fin 4, ∑ d : Fin 4, (Λ⁻¹).val i b * minkowskiMetric b d * (Λ⁻¹).val p d := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hm]
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => by ring
  rw [hsum2, hη]
  trans (∑ j : Fin 4, ∑ q : Fin 4,
      (Λ⁻¹).val j a * (∑ i : Fin 4, ∑ p : Fin 4, minkowskiMetric i p * R.toFun i j p q) *
        (Λ⁻¹).val q c)
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    trans (∑ i : Fin 4, ∑ q : Fin 4, ∑ p : Fin 4,
        minkowskiMetric i p * (Λ⁻¹).val j a * (Λ⁻¹).val q c * R.toFun i j p q)
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => by ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_mul]

private lemma ricciNull_smul_vec (R : AlgCurvatureTensor4) (k : MinkowskiSpace) (s : ℝ) :
    ricciNull R (s • k) = s ^ 2 * ricciNull R k := by
  unfold ricciNull
  rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

private lemma ricciNull_lorentzActRiemann (Λ : RestrictedLorentzGroup) (R : AlgCurvatureTensor4)
    (k : MinkowskiSpace) :
    ricciNull (lorentzActRiemann Λ R) (lorentzAction Λ k) = ricciNull R k := by
  unfold ricciNull lorentzAction
  rw [ricciTensor_lorentzActRiemann]
  have hinv : (Λ⁻¹).val * Λ.val = 1 :=
    congrArg Subtype.val (inv_mul_cancel Λ)
  have hvm : ∀ v : MinkowskiSpace, v ᵥ* (Λ⁻¹).val.transpose = (Λ⁻¹).val *ᵥ v := by
    intro v
    funext i
    simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
  calc (Λ.val *ᵥ k) ⬝ᵥ (((Λ⁻¹).val.transpose * ricciTensor R * (Λ⁻¹).val) *ᵥ (Λ.val *ᵥ k))
      = (Λ.val *ᵥ k) ⬝ᵥ
          ((Λ⁻¹).val.transpose *ᵥ (ricciTensor R *ᵥ ((Λ⁻¹).val *ᵥ (Λ.val *ᵥ k)))) := by
        simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    _ = ((Λ.val *ᵥ k) ᵥ* (Λ⁻¹).val.transpose) ⬝ᵥ
          (ricciTensor R *ᵥ (((Λ⁻¹).val * Λ.val) *ᵥ k)) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec]
    _ = (((Λ⁻¹).val * Λ.val) *ᵥ k) ⬝ᵥ (ricciTensor R *ᵥ (((Λ⁻¹).val * Λ.val) *ᵥ k)) := by
        rw [hvm, Matrix.mulVec_mulVec]
    _ = k ⬝ᵥ (ricciTensor R *ᵥ k) := by rw [hinv, Matrix.one_mulVec]

private lemma ricciNull_stdFutureNull (R : AlgCurvatureTensor4) :
    ricciNull R stdFutureNull =
      (∑ i : Fin 4, ∑ p : Fin 4, stdFutureNull i * stdFutureNull p * R.toFun i 2 p 2) +
      (∑ i : Fin 4, ∑ p : Fin 4, stdFutureNull i * stdFutureNull p * R.toFun i 3 p 3) := by
  have h00 : R.toFun 0 0 0 0 = 0 := by linarith [R.antisymm_left 0 0 0 0]
  have h01 : R.toFun 0 0 0 1 = 0 := by linarith [R.antisymm_left 0 0 0 1]
  have h10 : R.toFun 0 1 0 0 = 0 := by linarith [R.antisymm_right 0 1 0 0]
  have h11a : R.toFun 1 0 1 1 = 0 := by linarith [R.antisymm_right 1 0 1 1]
  have h11b : R.toFun 1 1 1 0 = 0 := by linarith [R.antisymm_left 1 1 1 0]
  have h11c : R.toFun 1 1 1 1 = 0 := by linarith [R.antisymm_left 1 1 1 1]
  have hswap01 : R.toFun 1 0 1 0 = R.toFun 0 1 0 1 := by
    rw [R.antisymm_left 1 0 1 0, R.antisymm_right 0 1 1 0]
    ring
  have h2 : ∀ a c : Fin 4, R.toFun 2 a 2 c = R.toFun a 2 c 2 := by
    intro a c
    rw [R.antisymm_left 2 a 2 c, R.antisymm_right a 2 2 c]
    ring
  have h3 : ∀ a c : Fin 4, R.toFun 3 a 3 c = R.toFun a 3 c 3 := by
    intro a c
    rw [R.antisymm_left 3 a 3 c, R.antisymm_right a 3 3 c]
    ring
  unfold ricciNull ricciTensor
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, minkowskiMetric, Matrix.diagonal_apply,
    stdFutureNull, Fin.sum_univ_four]
  simp (config := { decide := true }) only [Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons, ite_true, ite_false]
  rw [h00, h01, h10, h11a, h11b, h11c, hswap01,
    h2 0 0, h2 0 1, h2 1 0, h2 1 1, h3 0 0, h3 0 1, h3 1 0, h3 1 1]
  ring

private lemma ricciNull_ricciWitness_stdFutureNull :
    ricciNull ricciWitness stdFutureNull = 1 := by
  rw [ricciNull_stdFutureNull]
  simp only [ricciWitness, kulkarniNomizu, stdFutureNull, Matrix.diagonal_apply, Fin.sum_univ_four]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]

private lemma lorentzActRiemann_kulkarniNomizu (Λ : RestrictedLorentzGroup)
    (A B : Matrix (Fin 4) (Fin 4) ℝ) (hA : Aᵀ = A) (hB : Bᵀ = B) :
    lorentzActRiemann Λ (kulkarniNomizu A B hA hB) =
      kulkarniNomizu ((Λ⁻¹).val.transpose * A * (Λ⁻¹).val)
        ((Λ⁻¹).val.transpose * B * (Λ⁻¹).val)
        (by simp [Matrix.mul_assoc, Matrix.transpose_mul, hA])
        (by simp [Matrix.mul_assoc, Matrix.transpose_mul, hB]) := by
  have hconj : ∀ (X : Matrix (Fin 4) (Fin 4) ℝ) (u v : Fin 4),
      ((Λ⁻¹).val.transpose * X * (Λ⁻¹).val) u v =
        ∑ r : Fin 4, ∑ s : Fin 4, (Λ⁻¹).val r u * (Λ⁻¹).val s v * X r s := by
    intro X u v
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  refine algCurvatureTensor4_ext fun a b c d => ?_
  simp only [lorentzActRiemann, kulkarniNomizu]
  have hsplit : ∀ i j p q : Fin 4,
      (Λ⁻¹).val i a * (Λ⁻¹).val j b * (Λ⁻¹).val p c * (Λ⁻¹).val q d *
        (A i p * B j q - A i q * B j p - A j p * B i q + A j q * B i p) =
      ((Λ⁻¹).val i a * (Λ⁻¹).val p c * A i p) * ((Λ⁻¹).val j b * (Λ⁻¹).val q d * B j q) -
      ((Λ⁻¹).val i a * (Λ⁻¹).val q d * A i q) * ((Λ⁻¹).val j b * (Λ⁻¹).val p c * B j p) -
      ((Λ⁻¹).val j b * (Λ⁻¹).val p c * A j p) * ((Λ⁻¹).val i a * (Λ⁻¹).val q d * B i q) +
      ((Λ⁻¹).val j b * (Λ⁻¹).val q d * A j q) * ((Λ⁻¹).val i a * (Λ⁻¹).val p c * B i p) := by
    intro i j p q
    ring
  simp_rw [hsplit]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hprod : ∀ (f g : Fin 4 → Fin 4 → ℝ),
      (∑ i : Fin 4, ∑ p : Fin 4, f i p) * (∑ j : Fin 4, ∑ q : Fin 4, g j q) =
        ∑ i : Fin 4, ∑ p : Fin 4, ∑ j : Fin 4, ∑ q : Fin 4, f i p * g j q := by
    intro f g
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
  have h1 :
      (∑ i : Fin 4, ∑ j : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
        ((Λ⁻¹).val i a * (Λ⁻¹).val p c * A i p) * ((Λ⁻¹).val j b * (Λ⁻¹).val q d * B j q)) =
      ((Λ⁻¹).val.transpose * A * (Λ⁻¹).val) a c *
        ((Λ⁻¹).val.transpose * B * (Λ⁻¹).val) b d := by
    rw [hconj A a c, hconj B b d, hprod]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have h2 :
      (∑ i : Fin 4, ∑ j : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
        ((Λ⁻¹).val i a * (Λ⁻¹).val q d * A i q) * ((Λ⁻¹).val j b * (Λ⁻¹).val p c * B j p)) =
      ((Λ⁻¹).val.transpose * A * (Λ⁻¹).val) a d *
        ((Λ⁻¹).val.transpose * B * (Λ⁻¹).val) b c := by
    rw [hconj A a d, hconj B b c, hprod]
    refine Finset.sum_congr rfl fun i _ => ?_
    trans (∑ j : Fin 4, ∑ q : Fin 4, ∑ p : Fin 4,
        (Λ⁻¹).val i a * (Λ⁻¹).val q d * A i q * ((Λ⁻¹).val j b * (Λ⁻¹).val p c * B j p))
    · refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
    · exact Finset.sum_comm
  have h3 :
      (∑ i : Fin 4, ∑ j : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
        ((Λ⁻¹).val j b * (Λ⁻¹).val p c * A j p) * ((Λ⁻¹).val i a * (Λ⁻¹).val q d * B i q)) =
      ((Λ⁻¹).val.transpose * A * (Λ⁻¹).val) b c *
        ((Λ⁻¹).val.transpose * B * (Λ⁻¹).val) a d := by
    rw [hconj A b c, hconj B a d, hprod]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
  have h4 :
      (∑ i : Fin 4, ∑ j : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
        ((Λ⁻¹).val j b * (Λ⁻¹).val q d * A j q) * ((Λ⁻¹).val i a * (Λ⁻¹).val p c * B i p)) =
      ((Λ⁻¹).val.transpose * A * (Λ⁻¹).val) b d *
        ((Λ⁻¹).val.transpose * B * (Λ⁻¹).val) a c := by
    rw [hconj A b d, hconj B a c, hprod]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    trans (∑ i : Fin 4, ∑ q : Fin 4, ∑ p : Fin 4,
        (Λ⁻¹).val j b * (Λ⁻¹).val q d * A j q * ((Λ⁻¹).val i a * (Λ⁻¹).val p c * B i p))
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    · exact Finset.sum_comm
  rw [h1, h2, h3, h4]

private lemma exists_rot12 (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    ∃ Λ : RestrictedLorentzGroup,
      Λ.val = !![1, 0, 0, 0; 0, c, -s, 0; 0, s, c, 0; 0, 0, 0, 1] := by
  let M : Matrix (Fin 4) (Fin 4) ℝ :=
    !![1, 0, 0, 0; 0, c, -s, 0; 0, s, c, 0; 0, 0, 0, 1]
  have hm : M.transpose * minkowskiMetric * M = minkowskiMetric := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, minkowskiMetric, Matrix.mul_apply, Fin.sum_univ_four] <;>
      nlinarith
  have hd : M.det = 1 := by
    simp [M, Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two]
    nlinarith
  have ho : 0 < M 0 0 := by norm_num [M]
  exact ⟨⟨M, hm, hd, ho⟩, rfl⟩

private lemma exists_rot23 (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    ∃ Λ : RestrictedLorentzGroup,
      Λ.val = !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, c, -s; 0, 0, s, c] ∧
      (Λ⁻¹).val = !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, c, s; 0, 0, -s, c] := by
  have mkR : ∀ (a b : ℝ), a ^ 2 + b ^ 2 = 1 →
      ∃ Λ : RestrictedLorentzGroup,
        Λ.val = !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, a, -b; 0, 0, b, a] := by
    intro a b hab
    let M : Matrix (Fin 4) (Fin 4) ℝ :=
      !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, a, -b; 0, 0, b, a]
    have hm : M.transpose * minkowskiMetric * M = minkowskiMetric := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [M, minkowskiMetric, Matrix.mul_apply, Fin.sum_univ_four] <;>
        nlinarith
    have hd : M.det = 1 := by
      simp [M, Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two]
      nlinarith
    have ho : 0 < M 0 0 := by norm_num [M]
    exact ⟨⟨M, hm, hd, ho⟩, rfl⟩
  obtain ⟨Λ, hΛ⟩ := mkR c s hcs
  obtain ⟨Λ', hΛ'⟩ := mkR c (-s) (by linarith [sq_abs s])
  have hmul : Λ' * Λ = 1 := by
    apply Subtype.ext
    rw [RestrictedLorentzGroup.mul_val, RestrictedLorentzGroup.one_val, hΛ', hΛ]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four] <;> nlinarith
  have hinv : Λ⁻¹ = Λ' := inv_eq_of_mul_eq_one_left hmul
  refine ⟨Λ, hΛ, ?_⟩
  rw [hinv, hΛ']
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma exists_boost1 (t s : ℝ) (ht : 0 < t) (hts : t * s = 1) :
    ∃ Λ : RestrictedLorentzGroup,
      Λ.val = !![(t + s) / 2, (t - s) / 2, 0, 0;
                 (t - s) / 2, (t + s) / 2, 0, 0;
                 0, 0, 1, 0;
                 0, 0, 0, 1] ∧
      (Λ⁻¹).val = !![(t + s) / 2, (s - t) / 2, 0, 0;
                     (s - t) / 2, (t + s) / 2, 0, 0;
                     0, 0, 1, 0;
                     0, 0, 0, 1] ∧
      lorentzAction Λ stdFutureNull = t • stdFutureNull := by
  have hs : 0 < s := by nlinarith
  have mkB : ∀ (u v : ℝ), 0 < u → 0 < v → u * v = 1 →
      ∃ Λ : RestrictedLorentzGroup,
        Λ.val = !![(u + v) / 2, (u - v) / 2, 0, 0;
                   (u - v) / 2, (u + v) / 2, 0, 0;
                   0, 0, 1, 0;
                   0, 0, 0, 1] := by
    intro u v hu hv huv
    let M : Matrix (Fin 4) (Fin 4) ℝ :=
      !![(u + v) / 2, (u - v) / 2, 0, 0;
         (u - v) / 2, (u + v) / 2, 0, 0;
         0, 0, 1, 0;
         0, 0, 0, 1]
    have hm : M.transpose * minkowskiMetric * M = minkowskiMetric := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [M, minkowskiMetric, Matrix.mul_apply, Fin.sum_univ_four] <;>
        nlinarith
    have hd : M.det = 1 := by
      simp [M, Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two,
        Fin.succAbove]
      nlinarith
    have ho : 0 < M 0 0 := by
      simp only [M, Matrix.of_apply, Matrix.cons_val_zero]
      linarith
    exact ⟨⟨M, hm, hd, ho⟩, rfl⟩
  obtain ⟨Λ, hΛ⟩ := mkB t s ht hs hts
  obtain ⟨Λ', hΛ'⟩ := mkB s t hs ht (by linarith)
  have hmul : Λ' * Λ = 1 := by
    apply Subtype.ext
    rw [RestrictedLorentzGroup.mul_val, RestrictedLorentzGroup.one_val, hΛ', hΛ]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four] <;> nlinarith
  have hinv : Λ⁻¹ = Λ' := inv_eq_of_mul_eq_one_left hmul
  refine ⟨Λ, hΛ, ?_, ?_⟩
  · rw [hinv, hΛ']
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  · funext i
    unfold lorentzAction
    rw [hΛ]
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, stdFutureNull, Fin.sum_univ_four] <;> ring

private lemma exists_stdFutureNull_reduction (k : MinkowskiSpace) (hk : IsFutureNull k) :
    ∃ (Λ : RestrictedLorentzGroup), lorentzAction Λ⁻¹ k = k 0 • stdFutureNull := by
  have hk0 : 0 < k 0 := hk.1
  have hnull := hk.2
  rw [lorentzInner_apply] at hnull
  let u₁ : ℝ := k 1 / k 0
  let u₂ : ℝ := k 2 / k 0
  let u₃ : ℝ := k 3 / k 0
  have hu : u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 = 1 := by
    have hk0ne : k 0 ≠ 0 := hk0.ne'
    dsimp only [u₁, u₂, u₃]
    field_simp
    linarith
  let r : ℝ := Real.sqrt (u₂ ^ 2 + u₃ ^ 2)
  have hr_sq : r ^ 2 = u₂ ^ 2 + u₃ ^ 2 := Real.sq_sqrt (by positivity)
  have hcs1 : u₁ ^ 2 + r ^ 2 = 1 := by linarith
  obtain ⟨Λ₁, hΛ₁⟩ := exists_rot12 u₁ r hcs1
  have hrot2 : ∃ c₂ s₂ : ℝ, c₂ ^ 2 + s₂ ^ 2 = 1 ∧ c₂ * r = u₂ ∧ s₂ * r = u₃ := by
    by_cases hr0 : r = 0
    · have h23 : u₂ ^ 2 + u₃ ^ 2 = 0 := by nlinarith
      have hu2 : u₂ = 0 := by nlinarith [sq_nonneg u₂, sq_nonneg u₃]
      have hu3 : u₃ = 0 := by nlinarith [sq_nonneg u₂, sq_nonneg u₃]
      exact ⟨1, 0, by norm_num, by rw [hr0, hu2]; ring, by rw [hr0, hu3]; ring⟩
    · refine ⟨u₂ / r, u₃ / r, ?_, div_mul_cancel₀ u₂ hr0, div_mul_cancel₀ u₃ hr0⟩
      field_simp
      linarith
  obtain ⟨c₂, s₂, hcs2, hc₂r, hs₂r⟩ := hrot2
  obtain ⟨Λ₂, hΛ₂, _⟩ := exists_rot23 c₂ s₂ hcs2
  let Λ : RestrictedLorentzGroup := Λ₂ * Λ₁
  have hact : lorentzAction Λ (k 0 • stdFutureNull) = k := by
    change lorentzAction (Λ₂ * Λ₁) (k 0 • stdFutureNull) = k
    have hstep1 : lorentzAction Λ₁ stdFutureNull = ![1, u₁, r, 0] := by
      funext i
      unfold lorentzAction
      rw [hΛ₁]
      fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, stdFutureNull, Fin.sum_univ_four]
    have hstep2 : lorentzAction Λ₂ ![1, u₁, r, 0] = ![1, u₁, u₂, u₃] := by
      funext i
      unfold lorentzAction
      rw [hΛ₂]
      fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      · linarith
      · linarith
    have hΛstd : lorentzAction Λ stdFutureNull = ![1, u₁, u₂, u₃] := by
      change lorentzAction (Λ₂ * Λ₁) stdFutureNull = ![1, u₁, u₂, u₃]
      have hmul_act : lorentzAction (Λ₂ * Λ₁) stdFutureNull =
          lorentzAction Λ₂ (lorentzAction Λ₁ stdFutureNull) :=
        mul_smul Λ₂ Λ₁ stdFutureNull
      rw [hmul_act, hstep1, hstep2]
    have hsmul : lorentzAction Λ (k 0 • stdFutureNull) = k 0 • lorentzAction Λ stdFutureNull := by
      unfold lorentzAction
      exact Matrix.mulVec_smul Λ.val (k 0) stdFutureNull
    rw [hsmul, hΛstd]
    funext i
    have hk0ne : k 0 ≠ 0 := hk0.ne'
    fin_cases i <;> simp [u₁, u₂, u₃, mul_div_cancel₀ _ hk0ne]
  refine ⟨Λ, ?_⟩
  have hinv_act : lorentzAction Λ⁻¹ (lorentzAction Λ (k 0 • stdFutureNull)) =
      k 0 • stdFutureNull := by
    change Λ⁻¹ • (Λ • (k 0 • stdFutureNull)) = k 0 • stdFutureNull
    rw [← mul_smul, inv_mul_cancel, one_smul]
  rwa [hact] at hinv_act

private lemma boost1_weight2_coeff_eq_kulkarniNomizu (R : AlgCurvatureTensor4)
    (a b c d : Fin 4) :
    4 * (∑ p : Fin 4, ∑ q : Fin 4,
      ((1 / 2 : ℝ) * stdFutureNull p * stdFutureNull c *
        (if q = d ∧ (q = 2 ∨ q = 3) then (1 : ℝ) else 0) +
       (if p = c ∧ (p = 2 ∨ p = 3) then (1 : ℝ) else 0) *
        ((1 / 2 : ℝ) * stdFutureNull q * stdFutureNull d)) *
      (∑ i : Fin 4, ∑ j : Fin 4,
        ((1 / 2 : ℝ) * stdFutureNull i * stdFutureNull a *
          (if j = b ∧ (j = 2 ∨ j = 3) then (1 : ℝ) else 0) +
         (if i = a ∧ (i = 2 ∨ i = 3) then (1 : ℝ) else 0) *
          ((1 / 2 : ℝ) * stdFutureNull j * stdFutureNull b)) *
        R.toFun i j p q)) =
    (kulkarniNomizu
      (Matrix.of fun u v => stdFutureNull u * stdFutureNull v)
      (Matrix.of fun u v =>
        if (u = 2 ∨ u = 3) ∧ (v = 2 ∨ v = 3) then
          ∑ i : Fin 4, ∑ p : Fin 4, stdFutureNull i * stdFutureNull p * R.toFun i u p v
        else 0)
      (by ext u v; simp only [Matrix.transpose_apply, Matrix.of_apply]; exact mul_comm _ _)
      (by
        ext u v
        simp only [Matrix.transpose_apply, Matrix.of_apply]
        split_ifs with h1 h2 h2
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => ?_
          rw [mul_comm (stdFutureNull i), algCurvatureTensor4_pair_symm R i v p u]
        · exact (h2 ⟨h1.2, h1.1⟩).elim
        · exact (h1 ⟨h2.2, h2.1⟩).elim
        · rfl)).toFun a b c d := by
  let u : Fin 4 → ℝ := stdFutureNull
  let Pp : Fin 4 → Fin 4 → ℝ := fun i x => (1 / 2 : ℝ) * u i * u x
  let P0 : Fin 4 → Fin 4 → ℝ := fun i x => if i = x ∧ (i = 2 ∨ i = 3) then 1 else 0
  let A1 : Fin 4 → Fin 4 → ℝ := fun p q =>
    ∑ i : Fin 4, ∑ j : Fin 4, (Pp i a * P0 j b + P0 i a * Pp j b) * R.toFun i j p q
  let Q1 : Fin 4 → Fin 4 → ℝ := fun p q => Pp p c * P0 q d + P0 p c * Pp q d
  change 4 * (∑ p : Fin 4, ∑ q : Fin 4, Q1 p q * A1 p q) = _
  have hP0_sum : ∀ (x y : Fin 4) (g : Fin 4 → Fin 4 → ℝ),
      (∑ j : Fin 4, ∑ q : Fin 4, P0 j x * P0 q y * g j q) =
        if (x = 2 ∨ x = 3) ∧ (y = 2 ∨ y = 3) then g x y else 0 := by
    intro x y g
    fin_cases x <;> fin_cases y <;>
      simp [P0, Fin.sum_univ_four]
  have hexpand : (∑ p : Fin 4, ∑ q : Fin 4, Q1 p q * A1 p q) =
      (∑ i : Fin 4, ∑ j : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
        Pp i a * P0 j b * Pp p c * P0 q d * R.toFun i j p q) +
      (∑ i : Fin 4, ∑ j : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
        Pp i a * P0 j b * P0 p c * Pp q d * R.toFun i j p q) +
      (∑ i : Fin 4, ∑ j : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
        P0 i a * Pp j b * Pp p c * P0 q d * R.toFun i j p q) +
      (∑ i : Fin 4, ∑ j : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
        P0 i a * Pp j b * P0 p c * Pp q d * R.toFun i j p q) := by
    dsimp only [A1, Q1]
    simp only [Finset.mul_sum]
    trans (∑ i : Fin 4, ∑ j : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
        (Pp i a * P0 j b * Pp p c * P0 q d * R.toFun i j p q +
         Pp i a * P0 j b * P0 p c * Pp q d * R.toFun i j p q +
         P0 i a * Pp j b * Pp p c * P0 q d * R.toFun i j p q +
         P0 i a * Pp j b * P0 p c * Pp q d * R.toFun i j p q))
    · trans (∑ p : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4, ∑ q : Fin 4,
          (Pp p c * P0 q d + P0 p c * Pp q d) *
            ((Pp i a * P0 j b + P0 i a * Pp j b) * R.toFun i j p q))
      · refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ =>
          Finset.sum_congr rfl fun q _ => by ring
    · simp only [Finset.sum_add_distrib]
  have hcore : ∀ x y z w : Fin 4,
      (∑ i : Fin 4, ∑ j : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
        Pp i x * P0 j y * Pp p z * P0 q w * R.toFun i j p q) =
      ((1 / 4 : ℝ) * u x * u z) *
        (if (y = 2 ∨ y = 3) ∧ (w = 2 ∨ w = 3) then
          ∑ i : Fin 4, ∑ p : Fin 4, u i * u p * R.toFun i y p w
        else 0) := by
    intro x y z w
    rw [← hP0_sum y w (fun j q => ∑ i : Fin 4, ∑ p : Fin 4, u i * u p * R.toFun i j p q)]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    trans (∑ j : Fin 4, ∑ q : Fin 4, ∑ i : Fin 4, ∑ p : Fin 4,
        Pp i x * P0 j y * Pp p z * P0 q w * R.toFun i j p q)
    · refine Finset.sum_congr rfl fun j _ => ?_
      trans (∑ i : Fin 4, ∑ q : Fin 4, ∑ p : Fin 4,
          Pp i x * P0 j y * Pp p z * P0 q w * R.toFun i j p q)
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      · rw [Finset.sum_comm]
    · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun q _ =>
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => by
          dsimp only [Pp]
          ring
  have ht1 := hcore a b c d
  have ht2 :
      (∑ i : Fin 4, ∑ j : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
        Pp i a * P0 j b * P0 p c * Pp q d * R.toFun i j p q) =
      -(((1 / 4 : ℝ) * u a * u d) *
        (if (b = 2 ∨ b = 3) ∧ (c = 2 ∨ c = 3) then
          ∑ i : Fin 4, ∑ p : Fin 4, u i * u p * R.toFun i b p c
        else 0)) := by
    rw [← hcore a b d c]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
    rw [R.antisymm_right i j p q]
    ring
  have ht3 :
      (∑ i : Fin 4, ∑ j : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
        P0 i a * Pp j b * Pp p c * P0 q d * R.toFun i j p q) =
      -(((1 / 4 : ℝ) * u b * u c) *
        (if (a = 2 ∨ a = 3) ∧ (d = 2 ∨ d = 3) then
          ∑ i : Fin 4, ∑ p : Fin 4, u i * u p * R.toFun i a p d
        else 0)) := by
    rw [← hcore b a c d]
    simp only [← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [R.antisymm_left i j p q]
    ring
  have ht4 :
      (∑ i : Fin 4, ∑ j : Fin 4, ∑ p : Fin 4, ∑ q : Fin 4,
        P0 i a * Pp j b * P0 p c * Pp q d * R.toFun i j p q) =
      ((1 / 4 : ℝ) * u b * u d) *
        (if (a = 2 ∨ a = 3) ∧ (c = 2 ∨ c = 3) then
          ∑ i : Fin 4, ∑ p : Fin 4, u i * u p * R.toFun i a p c
        else 0) := by
    rw [← hcore b a d c]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
    rw [R.antisymm_left i j p q, R.antisymm_right j i p q]
    ring
  rw [hexpand, ht1, ht2, ht3, ht4]
  simp only [kulkarniNomizu, Matrix.of_apply]
  dsimp only [u]
  ring

private lemma boost1_antisymm_pair_expand (t s : ℝ) (hts : t * s = 1)
    (M : Matrix (Fin 4) (Fin 4) ℝ)
    (hM : M = !![(t + s) / 2, (s - t) / 2, 0, 0;
                 (s - t) / 2, (t + s) / 2, 0, 0;
                 0, 0, 1, 0;
                 0, 0, 0, 1])
    (x y : Fin 4) (g : Fin 4 → Fin 4 → ℝ) (hg : ∀ i j, g i j = -g j i) :
    (∑ i : Fin 4, ∑ j : Fin 4, M i x * M j y * g i j) =
      s * (∑ i : Fin 4, ∑ j : Fin 4,
        ((1 / 2 : ℝ) * stdFutureNull i * stdFutureNull x *
          (if j = y ∧ (j = 2 ∨ j = 3) then (1 : ℝ) else 0) +
         (if i = x ∧ (i = 2 ∨ i = 3) then (1 : ℝ) else 0) *
          ((1 / 2 : ℝ) * stdFutureNull j * stdFutureNull y)) * g i j) +
      (∑ i : Fin 4, ∑ j : Fin 4,
        ((1 / 2 : ℝ) * stdFutureNull i * stdFutureNull x *
          ((1 / 2 : ℝ) * (![1, -1, 0, 0] : Fin 4 → ℝ) j * (![1, -1, 0, 0] : Fin 4 → ℝ) y) +
         ((1 / 2 : ℝ) * (![1, -1, 0, 0] : Fin 4 → ℝ) i * (![1, -1, 0, 0] : Fin 4 → ℝ) x) *
          ((1 / 2 : ℝ) * stdFutureNull j * stdFutureNull y) +
         (if i = x ∧ (i = 2 ∨ i = 3) then (1 : ℝ) else 0) *
          (if j = y ∧ (j = 2 ∨ j = 3) then (1 : ℝ) else 0)) * g i j) +
      t * (∑ i : Fin 4, ∑ j : Fin 4,
        ((1 / 2 : ℝ) * (![1, -1, 0, 0] : Fin 4 → ℝ) i * (![1, -1, 0, 0] : Fin 4 → ℝ) x *
          (if j = y ∧ (j = 2 ∨ j = 3) then (1 : ℝ) else 0) +
         (if i = x ∧ (i = 2 ∨ i = 3) then (1 : ℝ) else 0) *
          ((1 / 2 : ℝ) * (![1, -1, 0, 0] : Fin 4 → ℝ) j * (![1, -1, 0, 0] : Fin 4 → ℝ) y)) *
        g i j) := by
  let u : Fin 4 → ℝ := stdFutureNull
  let v : Fin 4 → ℝ := ![1, -1, 0, 0]
  let Pp : Fin 4 → Fin 4 → ℝ := fun i a => (1 / 2 : ℝ) * u i * u a
  let Pm : Fin 4 → Fin 4 → ℝ := fun i a => (1 / 2 : ℝ) * v i * v a
  let P0 : Fin 4 → Fin 4 → ℝ := fun i a => if i = a ∧ (i = 2 ∨ i = 3) then 1 else 0
  have hM_decomp : ∀ i a : Fin 4, M i a = s * Pp i a + P0 i a + t * Pm i a := by
    intro i a
    rw [hM]
    fin_cases i <;> fin_cases a <;>
      simp [Pp, Pm, P0, u, v, stdFutureNull] <;> ring
  have hsymm : ∀ f : Fin 4 → ℝ, (∑ i : Fin 4, ∑ j : Fin 4, f i * f j * g i j) = 0 := by
    intro f
    have hneg : (∑ i : Fin 4, ∑ j : Fin 4, f i * f j * g i j) =
        -(∑ i : Fin 4, ∑ j : Fin 4, f i * f j * g i j) := by
      conv_lhs => rw [Finset.sum_comm]
      simp only [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [hg i j]
      ring
    linarith
  have hpp : (∑ i : Fin 4, ∑ j : Fin 4, Pp i x * Pp j y * g i j) = 0 := by
    have : (∑ i : Fin 4, ∑ j : Fin 4, Pp i x * Pp j y * g i j) =
        ((1 / 4 : ℝ) * u x * u y) * (∑ i : Fin 4, ∑ j : Fin 4, u i * u j * g i j) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        dsimp only [Pp]
        ring
    rw [this, hsymm u, mul_zero]
  have hmm : (∑ i : Fin 4, ∑ j : Fin 4, Pm i x * Pm j y * g i j) = 0 := by
    have : (∑ i : Fin 4, ∑ j : Fin 4, Pm i x * Pm j y * g i j) =
        ((1 / 4 : ℝ) * v x * v y) * (∑ i : Fin 4, ∑ j : Fin 4, v i * v j * g i j) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        dsimp only [Pm]
        ring
    rw [this, hsymm v, mul_zero]
  have hterm : ∀ i j : Fin 4,
      M i x * M j y * g i j =
        s ^ 2 * (Pp i x * Pp j y * g i j) +
        t ^ 2 * (Pm i x * Pm j y * g i j) +
        s * ((Pp i x * P0 j y + P0 i x * Pp j y) * g i j) +
        ((Pp i x * Pm j y + Pm i x * Pp j y + P0 i x * P0 j y) * g i j) +
        t * ((Pm i x * P0 j y + P0 i x * Pm j y) * g i j) := by
    intro i j
    rw [hM_decomp i x, hM_decomp j y]
    linear_combination (Pp i x * Pm j y + Pm i x * Pp j y) * g i j * hts
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hpp, hmm]
  dsimp only [Pp, Pm, P0, u, v]
  ring

private lemma lorentzActRiemann_boost1_expand (R : AlgCurvatureTensor4) (a b c d : Fin 4) :
    ∃ D₂ D₁ D₀ Dm₁ Dm₂ : ℝ,
      4 * D₂ =
        (kulkarniNomizu
          (Matrix.of fun u v => stdFutureNull u * stdFutureNull v)
          (Matrix.of fun u v =>
            if (u = 2 ∨ u = 3) ∧ (v = 2 ∨ v = 3) then
              ∑ i : Fin 4, ∑ p : Fin 4, stdFutureNull i * stdFutureNull p * R.toFun i u p v
            else 0)
          (by ext u v; simp only [Matrix.transpose_apply, Matrix.of_apply]; exact mul_comm _ _)
          (by
            ext u v
            simp only [Matrix.transpose_apply, Matrix.of_apply]
            split_ifs with h1 h2 h2
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => ?_
              rw [mul_comm (stdFutureNull i), algCurvatureTensor4_pair_symm R i v p u]
            · exact (h2 ⟨h1.2, h1.1⟩).elim
            · exact (h1 ⟨h2.2, h2.1⟩).elim
            · rfl)).toFun a b c d ∧
      ∀ (t s : ℝ) (Λ : RestrictedLorentzGroup),
        t * s = 1 →
        (Λ⁻¹).val = !![(t + s) / 2, (s - t) / 2, 0, 0;
                       (s - t) / 2, (t + s) / 2, 0, 0;
                       0, 0, 1, 0;
                       0, 0, 0, 1] →
        (lorentzActRiemann Λ R).toFun a b c d =
          s ^ 2 * D₂ + s * D₁ + D₀ + t * Dm₁ + t ^ 2 * Dm₂ := by
  let u : Fin 4 → ℝ := stdFutureNull
  let v : Fin 4 → ℝ := ![1, -1, 0, 0]
  let Pp : Fin 4 → Fin 4 → ℝ := fun i x => (1 / 2 : ℝ) * u i * u x
  let Pm : Fin 4 → Fin 4 → ℝ := fun i x => (1 / 2 : ℝ) * v i * v x
  let P0 : Fin 4 → Fin 4 → ℝ := fun i x => if i = x ∧ (i = 2 ∨ i = 3) then 1 else 0
  let A1 : Fin 4 → Fin 4 → ℝ := fun p q =>
    ∑ i : Fin 4, ∑ j : Fin 4, (Pp i a * P0 j b + P0 i a * Pp j b) * R.toFun i j p q
  let A0 : Fin 4 → Fin 4 → ℝ := fun p q =>
    ∑ i : Fin 4, ∑ j : Fin 4,
      (Pp i a * Pm j b + Pm i a * Pp j b + P0 i a * P0 j b) * R.toFun i j p q
  let Am1 : Fin 4 → Fin 4 → ℝ := fun p q =>
    ∑ i : Fin 4, ∑ j : Fin 4, (Pm i a * P0 j b + P0 i a * Pm j b) * R.toFun i j p q
  let Q1 : Fin 4 → Fin 4 → ℝ := fun p q => Pp p c * P0 q d + P0 p c * Pp q d
  let Q0 : Fin 4 → Fin 4 → ℝ := fun p q =>
    Pp p c * Pm q d + Pm p c * Pp q d + P0 p c * P0 q d
  let Qm1 : Fin 4 → Fin 4 → ℝ := fun p q => Pm p c * P0 q d + P0 p c * Pm q d
  let D₂ : ℝ := ∑ p : Fin 4, ∑ q : Fin 4, Q1 p q * A1 p q
  let D₁ : ℝ := ∑ p : Fin 4, ∑ q : Fin 4, (Q1 p q * A0 p q + Q0 p q * A1 p q)
  let D₀ : ℝ := ∑ p : Fin 4, ∑ q : Fin 4,
    (Q1 p q * Am1 p q + Q0 p q * A0 p q + Qm1 p q * A1 p q)
  let Dm₁ : ℝ := ∑ p : Fin 4, ∑ q : Fin 4, (Q0 p q * Am1 p q + Qm1 p q * A0 p q)
  let Dm₂ : ℝ := ∑ p : Fin 4, ∑ q : Fin 4, Qm1 p q * Am1 p q
  refine ⟨D₂, D₁, D₀, Dm₁, Dm₂, boost1_weight2_coeff_eq_kulkarniNomizu R a b c d, ?_⟩
  intro t s Λ hts hM
  have hleft : ∀ p q : Fin 4,
      (∑ i : Fin 4, ∑ j : Fin 4, (Λ⁻¹).val i a * (Λ⁻¹).val j b * R.toFun i j p q) =
        s * A1 p q + A0 p q + t * Am1 p q := fun p q =>
    boost1_antisymm_pair_expand t s hts (Λ⁻¹).val hM a b
      (fun i j => R.toFun i j p q) (fun i j => R.antisymm_left i j p q)
  have hA1_anti : ∀ p q, A1 p q = -A1 q p := by
    intro p q
    dsimp only [A1]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [R.antisymm_right i j p q]
    ring
  have hA0_anti : ∀ p q, A0 p q = -A0 q p := by
    intro p q
    dsimp only [A0]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [R.antisymm_right i j p q]
    ring
  have hAm1_anti : ∀ p q, Am1 p q = -Am1 q p := by
    intro p q
    dsimp only [Am1]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [R.antisymm_right i j p q]
    ring
  have hright : ∀ (g : Fin 4 → Fin 4 → ℝ), (∀ p q, g p q = -g q p) →
      (∑ p : Fin 4, ∑ q : Fin 4, (Λ⁻¹).val p c * (Λ⁻¹).val q d * g p q) =
        s * (∑ p : Fin 4, ∑ q : Fin 4, Q1 p q * g p q) +
        (∑ p : Fin 4, ∑ q : Fin 4, Q0 p q * g p q) +
        t * (∑ p : Fin 4, ∑ q : Fin 4, Qm1 p q * g p q) := fun g hg =>
    boost1_antisymm_pair_expand t s hts (Λ⁻¹).val hM c d g hg
  have hreord :
      (lorentzActRiemann Λ R).toFun a b c d =
        ∑ p : Fin 4, ∑ q : Fin 4, (Λ⁻¹).val p c * (Λ⁻¹).val q d *
          (∑ i : Fin 4, ∑ j : Fin 4, (Λ⁻¹).val i a * (Λ⁻¹).val j b * R.toFun i j p q) := by
    simp only [lorentzActRiemann, Finset.mul_sum]
    trans (∑ i : Fin 4, ∑ p : Fin 4, ∑ j : Fin 4, ∑ q : Fin 4,
        (Λ⁻¹).val i a * (Λ⁻¹).val j b * (Λ⁻¹).val p c * (Λ⁻¹).val q d * R.toFun i j p q)
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      trans (∑ i : Fin 4, ∑ q : Fin 4, ∑ j : Fin 4,
          (Λ⁻¹).val i a * (Λ⁻¹).val j b * (Λ⁻¹).val p c * (Λ⁻¹).val q d * R.toFun i j p q)
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => by ring
  rw [hreord]
  simp_rw [hleft]
  have hlin :
      (∑ p : Fin 4, ∑ q : Fin 4,
        (Λ⁻¹).val p c * (Λ⁻¹).val q d * (s * A1 p q + A0 p q + t * Am1 p q)) =
      s * (∑ p : Fin 4, ∑ q : Fin 4, (Λ⁻¹).val p c * (Λ⁻¹).val q d * A1 p q) +
      (∑ p : Fin 4, ∑ q : Fin 4, (Λ⁻¹).val p c * (Λ⁻¹).val q d * A0 p q) +
      t * (∑ p : Fin 4, ∑ q : Fin 4, (Λ⁻¹).val p c * (Λ⁻¹).val q d * Am1 p q) := by
    have hpt : ∀ p q : Fin 4,
        (Λ⁻¹).val p c * (Λ⁻¹).val q d * (s * A1 p q + A0 p q + t * Am1 p q) =
          s * ((Λ⁻¹).val p c * (Λ⁻¹).val q d * A1 p q) +
          ((Λ⁻¹).val p c * (Λ⁻¹).val q d * A0 p q) +
          t * ((Λ⁻¹).val p c * (Λ⁻¹).val q d * Am1 p q) := by
      intro p q
      ring
    simp_rw [hpt]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hlin, hright A1 hA1_anti, hright A0 hA0_anti, hright Am1 hAm1_anti]
  dsimp only [D₂, D₁, D₀, Dm₁, Dm₂]
  simp only [Finset.sum_add_distrib]
  linear_combination
    ((∑ p : Fin 4, ∑ q : Fin 4, Q1 p q * Am1 p q) +
     (∑ p : Fin 4, ∑ q : Fin 4, Qm1 p q * A1 p q)) * hts

private lemma F_zero_of_add (F : AlgCurvatureTensor4 → MinkowskiSpace → ℝ)
    (hadd : ∀ R₁ R₂ k, IsFutureNull k →
      F (AlgCurvatureTensor4.add R₁ R₂) k = F R₁ k + F R₂ k)
    (k : MinkowskiSpace) (hk : IsFutureNull k) :
    F AlgCurvatureTensor4.zero k = 0 := by
  have hz : AlgCurvatureTensor4.add AlgCurvatureTensor4.zero AlgCurvatureTensor4.zero =
      AlgCurvatureTensor4.zero :=
    algCurvatureTensor4_ext fun _ _ _ _ => by
      simp [AlgCurvatureTensor4.add, AlgCurvatureTensor4.zero]
  have h := hadd AlgCurvatureTensor4.zero AlgCurvatureTensor4.zero k hk
  rw [hz] at h
  linarith

private lemma F_nat_smul_of_add (F : AlgCurvatureTensor4 → MinkowskiSpace → ℝ)
    (hadd : ∀ R₁ R₂ k, IsFutureNull k →
      F (AlgCurvatureTensor4.add R₁ R₂) k = F R₁ k + F R₂ k)
    (k : MinkowskiSpace) (hk : IsFutureNull k) (n : ℕ) (R : AlgCurvatureTensor4) :
    F (AlgCurvatureTensor4.smul (n : ℝ) R) k = (n : ℝ) * F R k := by
  induction n with
  | zero =>
    have h0 : AlgCurvatureTensor4.smul (0 : ℝ) R = AlgCurvatureTensor4.zero :=
      algCurvatureTensor4_ext fun _ _ _ _ => by
        simp [AlgCurvatureTensor4.smul, AlgCurvatureTensor4.zero]
    rw [Nat.cast_zero, h0, zero_mul]
    exact F_zero_of_add F hadd k hk
  | succ m ih =>
    have hsucc : AlgCurvatureTensor4.smul ((m + 1 : ℕ) : ℝ) R =
        AlgCurvatureTensor4.add (AlgCurvatureTensor4.smul (m : ℝ) R) R :=
      algCurvatureTensor4_ext fun a b c d => by
        simp only [AlgCurvatureTensor4.smul, AlgCurvatureTensor4.add, Nat.cast_succ]
        ring
    rw [hsucc, hadd _ _ k hk, ih, Nat.cast_succ]
    ring

private lemma F_neg_smul_of_add (F : AlgCurvatureTensor4 → MinkowskiSpace → ℝ)
    (hadd : ∀ R₁ R₂ k, IsFutureNull k →
      F (AlgCurvatureTensor4.add R₁ R₂) k = F R₁ k + F R₂ k)
    (k : MinkowskiSpace) (hk : IsFutureNull k) (a : ℝ) (R : AlgCurvatureTensor4) :
    F (AlgCurvatureTensor4.smul (-a) R) k = -F (AlgCurvatureTensor4.smul a R) k := by
  have hz : AlgCurvatureTensor4.add
      (AlgCurvatureTensor4.smul a R) (AlgCurvatureTensor4.smul (-a) R) =
      AlgCurvatureTensor4.zero :=
    algCurvatureTensor4_ext fun _ _ _ _ => by
      simp [AlgCurvatureTensor4.add, AlgCurvatureTensor4.smul, AlgCurvatureTensor4.zero]
  have h := hadd (AlgCurvatureTensor4.smul a R) (AlgCurvatureTensor4.smul (-a) R) k hk
  rw [hz, F_zero_of_add F hadd k hk] at h
  linarith

private lemma F_eq_weight2_at_stdFutureNull
    (F : AlgCurvatureTensor4 → MinkowskiSpace → ℝ)
    (hadd : ∀ R₁ R₂ k, IsFutureNull k →
      F (AlgCurvatureTensor4.add R₁ R₂) k = F R₁ k + F R₂ k)
    (hscale : ∀ R k, IsFutureNull k → ∀ (s : ℝ), 0 < s →
      F R (s • k) = s ^ 2 * F R k)
    (hlorentz : ∀ (Λ : RestrictedLorentzGroup) R k, IsFutureNull k →
      F (lorentzActRiemann Λ R) (lorentzAction Λ k) = F R k)
    (R : AlgCurvatureTensor4) :
    4 * F R stdFutureNull =
      F (kulkarniNomizu
        (Matrix.of fun u v => stdFutureNull u * stdFutureNull v)
        (Matrix.of fun u v =>
          if (u = 2 ∨ u = 3) ∧ (v = 2 ∨ v = 3) then
            ∑ i : Fin 4, ∑ p : Fin 4, stdFutureNull i * stdFutureNull p * R.toFun i u p v
          else 0)
        (by ext u v; simp only [Matrix.transpose_apply, Matrix.of_apply]; exact mul_comm _ _)
        (by
          ext u v
          simp only [Matrix.transpose_apply, Matrix.of_apply]
          split_ifs with h1 h2 h2
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => ?_
            rw [mul_comm (stdFutureNull i), algCurvatureTensor4_pair_symm R i v p u]
          · exact (h2 ⟨h1.2, h1.1⟩).elim
          · exact (h1 ⟨h2.2, h2.1⟩).elim
          · rfl)) stdFutureNull := by
  have hk0 := isFutureNull_stdFutureNull
  obtain ⟨Λ₁, _, hΛ₁i, hΛ₁a⟩ := exists_boost1 1 1 (by norm_num) (by norm_num)
  obtain ⟨Λ₂, _, hΛ₂i, hΛ₂a⟩ := exists_boost1 2 (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨Λ₄, _, hΛ₄i, hΛ₄a⟩ := exists_boost1 4 (1 / 4) (by norm_num) (by norm_num)
  obtain ⟨Λ₈, _, hΛ₈i, hΛ₈a⟩ := exists_boost1 8 (1 / 8) (by norm_num) (by norm_num)
  obtain ⟨Λ₁₆, _, hΛ₁₆i, hΛ₁₆a⟩ := exists_boost1 16 (1 / 16) (by norm_num) (by norm_num)
  let R2 : AlgCurvatureTensor4 :=
    kulkarniNomizu
      (Matrix.of fun u v => stdFutureNull u * stdFutureNull v)
      (Matrix.of fun u v =>
        if (u = 2 ∨ u = 3) ∧ (v = 2 ∨ v = 3) then
          ∑ i : Fin 4, ∑ p : Fin 4, stdFutureNull i * stdFutureNull p * R.toFun i u p v
        else 0)
      (by ext u v; simp only [Matrix.transpose_apply, Matrix.of_apply]; exact mul_comm _ _)
      (by
        ext u v
        simp only [Matrix.transpose_apply, Matrix.of_apply]
        split_ifs with h1 h2 h2
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => ?_
          rw [mul_comm (stdFutureNull i), algCurvatureTensor4_pair_symm R i v p u]
        · exact (h2 ⟨h1.2, h1.1⟩).elim
        · exact (h1 ⟨h2.2, h2.1⟩).elim
        · rfl)
  have hrel :
      AlgCurvatureTensor4.add
        (AlgCurvatureTensor4.add
          (AlgCurvatureTensor4.smul (1024 : ℕ) (lorentzActRiemann Λ₁₆ R))
          (AlgCurvatureTensor4.smul (17920 : ℕ) (lorentzActRiemann Λ₄ R)))
        (AlgCurvatureTensor4.smul (4096 : ℕ) (lorentzActRiemann Λ₁ R)) =
      AlgCurvatureTensor4.add
        (AlgCurvatureTensor4.add
          (AlgCurvatureTensor4.smul (7680 : ℕ) (lorentzActRiemann Λ₈ R))
          (AlgCurvatureTensor4.smul (15360 : ℕ) (lorentzActRiemann Λ₂ R)))
        (AlgCurvatureTensor4.smul (315 : ℕ) R2) := by
    refine algCurvatureTensor4_ext fun a b c d => ?_
    obtain ⟨D₂, D₁, D₀, Dm₁, Dm₂, hD₂, hexp⟩ := lorentzActRiemann_boost1_expand R a b c d
    have e1 := hexp 1 1 Λ₁ (by norm_num) hΛ₁i
    have e2 := hexp 2 (1 / 2) Λ₂ (by norm_num) hΛ₂i
    have e4 := hexp 4 (1 / 4) Λ₄ (by norm_num) hΛ₄i
    have e8 := hexp 8 (1 / 8) Λ₈ (by norm_num) hΛ₈i
    have e16 := hexp 16 (1 / 16) Λ₁₆ (by norm_num) hΛ₁₆i
    simp only [AlgCurvatureTensor4.add, AlgCurvatureTensor4.smul]
    rw [e1, e2, e4, e8, e16, ← hD₂]
    norm_num
    ring
  have hFboost : ∀ (t : ℝ) (Λ : RestrictedLorentzGroup), 0 < t →
      lorentzAction Λ stdFutureNull = t • stdFutureNull →
      t ^ 2 * F (lorentzActRiemann Λ R) stdFutureNull = F R stdFutureNull := by
    intro t Λ ht ha
    have h1 := hlorentz Λ R stdFutureNull hk0
    rw [ha, hscale (lorentzActRiemann Λ R) stdFutureNull hk0 t ht] at h1
    exact h1
  have f1 : F (lorentzActRiemann Λ₁ R) stdFutureNull = F R stdFutureNull := by
    have := hFboost 1 Λ₁ (by norm_num) hΛ₁a
    linarith
  have f2 : 4 * F (lorentzActRiemann Λ₂ R) stdFutureNull = F R stdFutureNull := by
    have := hFboost 2 Λ₂ (by norm_num) hΛ₂a
    linarith
  have f4 : 16 * F (lorentzActRiemann Λ₄ R) stdFutureNull = F R stdFutureNull := by
    have := hFboost 4 Λ₄ (by norm_num) hΛ₄a
    linarith
  have f8 : 64 * F (lorentzActRiemann Λ₈ R) stdFutureNull = F R stdFutureNull := by
    have := hFboost 8 Λ₈ (by norm_num) hΛ₈a
    linarith
  have f16 : 256 * F (lorentzActRiemann Λ₁₆ R) stdFutureNull = F R stdFutureNull := by
    have := hFboost 16 Λ₁₆ (by norm_num) hΛ₁₆a
    linarith
  have hF := congrArg (fun X => F X stdFutureNull) hrel
  simp only [hadd _ _ stdFutureNull hk0, F_nat_smul_of_add F hadd stdFutureNull hk0] at hF
  norm_num at hF
  linarith

private lemma F_smul_weight2_basis
    (F : AlgCurvatureTensor4 → MinkowskiSpace → ℝ)
    (hadd : ∀ R₁ R₂ k, IsFutureNull k →
      F (AlgCurvatureTensor4.add R₁ R₂) k = F R₁ k + F R₂ k)
    (hscale : ∀ R k, IsFutureNull k → ∀ (s : ℝ), 0 < s →
      F R (s • k) = s ^ 2 * F R k)
    (hlorentz : ∀ (Λ : RestrictedLorentzGroup) R k, IsFutureNull k →
      F (lorentzActRiemann Λ R) (lorentzAction Λ k) = F R k)
    (B : Matrix (Fin 4) (Fin 4) ℝ) (hB : Bᵀ = B)
    (hBsupp : ∀ i j : Fin 4, (i = 0 ∨ i = 1 ∨ j = 0 ∨ j = 1) → B i j = 0)
    (a : ℝ) :
    F (AlgCurvatureTensor4.smul a
        (kulkarniNomizu
          (Matrix.of fun u v => stdFutureNull u * stdFutureNull v)
          B
          (by ext u v; simp only [Matrix.transpose_apply, Matrix.of_apply]; exact mul_comm _ _)
          hB)) stdFutureNull =
      a * F (kulkarniNomizu
        (Matrix.of fun u v => stdFutureNull u * stdFutureNull v)
        B
        (by ext u v; simp only [Matrix.transpose_apply, Matrix.of_apply]; exact mul_comm _ _)
        hB) stdFutureNull := by
  have hk0 := isFutureNull_stdFutureNull
  let K : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun u v => stdFutureNull u * stdFutureNull v
  have hK : Kᵀ = K := by
    ext u v
    simp only [K, Matrix.transpose_apply, Matrix.of_apply]
    exact mul_comm _ _
  let E : AlgCurvatureTensor4 := kulkarniNomizu K B hK hB
  have hpos : ∀ r : ℝ, 0 < r →
      F (AlgCurvatureTensor4.smul r E) stdFutureNull = r * F E stdFutureNull := by
    intro r hr
    let s : ℝ := Real.sqrt r
    have hs : 0 < s := Real.sqrt_pos.2 hr
    have hs2 : s ^ 2 = r := Real.sq_sqrt hr.le
    let t : ℝ := s⁻¹
    have ht : 0 < t := inv_pos.2 hs
    have hts : t * s = 1 := inv_mul_cancel₀ hs.ne'
    obtain ⟨Λ, _, hΛi, hΛa⟩ := exists_boost1 t s ht hts
    have hKM : (Λ⁻¹).val.transpose * K * (Λ⁻¹).val = r • K := by
      ext i j
      rw [hΛi]
      fin_cases i <;> fin_cases j <;>
        simp [K, stdFutureNull, Matrix.mul_apply, Fin.sum_univ_four] <;>
        nlinarith
    have hBM : (Λ⁻¹).val.transpose * B * (Λ⁻¹).val = B := by
      ext i j
      rw [hΛi]
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four,
          hBsupp 0 0 (Or.inl rfl), hBsupp 0 1 (Or.inl rfl), hBsupp 0 2 (Or.inl rfl),
          hBsupp 0 3 (Or.inl rfl), hBsupp 1 0 (Or.inr (Or.inl rfl)),
          hBsupp 1 1 (Or.inr (Or.inl rfl)), hBsupp 1 2 (Or.inr (Or.inl rfl)),
          hBsupp 1 3 (Or.inr (Or.inl rfl)), hBsupp 2 0 (Or.inr (Or.inr (Or.inl rfl))),
          hBsupp 2 1 (Or.inr (Or.inr (Or.inr rfl))), hBsupp 3 0 (Or.inr (Or.inr (Or.inl rfl))),
          hBsupp 3 1 (Or.inr (Or.inr (Or.inr rfl)))]
    have hact : lorentzActRiemann Λ E = AlgCurvatureTensor4.smul r E := by
      dsimp only [E]
      rw [lorentzActRiemann_kulkarniNomizu Λ K B hK hB]
      refine algCurvatureTensor4_ext fun x y z w => ?_
      simp only [kulkarniNomizu, AlgCurvatureTensor4.smul]
      rw [hKM, hBM]
      simp only [Matrix.smul_apply, smul_eq_mul]
      ring
    have hl := hlorentz Λ E stdFutureNull hk0
    rw [hact, hΛa, hscale (AlgCurvatureTensor4.smul r E) stdFutureNull hk0 t ht] at hl
    have htr : r * t ^ 2 = 1 := by
      calc r * t ^ 2 = s ^ 2 * t ^ 2 := by rw [hs2]
        _ = (t * s) ^ 2 := by ring
        _ = 1 := by rw [hts, one_pow]
    calc F (AlgCurvatureTensor4.smul r E) stdFutureNull
        = (r * t ^ 2) * F (AlgCurvatureTensor4.smul r E) stdFutureNull := by rw [htr, one_mul]
      _ = r * (t ^ 2 * F (AlgCurvatureTensor4.smul r E) stdFutureNull) := by ring
      _ = r * F E stdFutureNull := by rw [hl]
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have h1 := hpos (-a) (neg_pos.2 ha)
    have h2 := F_neg_smul_of_add F hadd stdFutureNull hk0 (-a) E
    rw [neg_neg] at h2
    change F (AlgCurvatureTensor4.smul a E) stdFutureNull = a * F E stdFutureNull
    linarith
  · have hz : AlgCurvatureTensor4.smul (0 : ℝ) E = AlgCurvatureTensor4.zero :=
      algCurvatureTensor4_ext fun _ _ _ _ => by
        simp [AlgCurvatureTensor4.smul, AlgCurvatureTensor4.zero]
    change F (AlgCurvatureTensor4.smul 0 E) stdFutureNull = 0 * F E stdFutureNull
    rw [hz, F_zero_of_add F hadd stdFutureNull hk0, zero_mul]
  · exact hpos a ha

theorem lorentzInvariant_null_curvature_scalar_eq_const_ricci
    (F : AlgCurvatureTensor4 → MinkowskiSpace → ℝ)
    (hadd : ∀ R₁ R₂ k, IsFutureNull k →
      F (AlgCurvatureTensor4.add R₁ R₂) k = F R₁ k + F R₂ k)
    (hscale : ∀ R k, IsFutureNull k → ∀ (s : ℝ), 0 < s →
      F R (s • k) = s ^ 2 * F R k)
    (hlorentz : ∀ (Λ : RestrictedLorentzGroup) R k, IsFutureNull k →
      F (lorentzActRiemann Λ R) (lorentzAction Λ k) = F R k) :
    ∃! c : ℝ, ∀ R k, IsFutureNull k → F R k = c * ricciNull R k := by
  have hk0 := isFutureNull_stdFutureNull
  let K : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun u v => stdFutureNull u * stdFutureNull v
  have hK : Kᵀ = K := by
    ext u v
    simp only [K, Matrix.transpose_apply, Matrix.of_apply]
    exact mul_comm _ _
  let M₂₂ : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![0, 0, 1, 0]
  let M₃₃ : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![0, 0, 0, 1]
  let M₂₃ : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun u v => if (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) then 1 else 0
  have hM₂₂ : M₂₂ᵀ = M₂₂ := Matrix.diagonal_transpose _
  have hM₃₃ : M₃₃ᵀ = M₃₃ := Matrix.diagonal_transpose _
  have hM₂₃ : M₂₃ᵀ = M₂₃ := by
    ext u v
    simp only [M₂₃, Matrix.transpose_apply, Matrix.of_apply]
    split_ifs <;> tauto
  let E₂₂ : AlgCurvatureTensor4 := kulkarniNomizu K M₂₂ hK hM₂₂
  let E₃₃ : AlgCurvatureTensor4 := kulkarniNomizu K M₃₃ hK hM₃₃
  let E₂₃ : AlgCurvatureTensor4 := kulkarniNomizu K M₂₃ hK hM₂₃
  obtain ⟨Λrot, hΛrot, hΛroti⟩ := exists_rot23 0 1 (by norm_num)
  have hrot_k0 : lorentzAction Λrot stdFutureNull = stdFutureNull := by
    funext i
    unfold lorentzAction
    rw [hΛrot]
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, stdFutureNull, Fin.sum_univ_four]
  have hrot_K : (Λrot⁻¹).val.transpose * K * (Λrot⁻¹).val = K := by
    ext i j
    rw [hΛroti]
    fin_cases i <;> fin_cases j <;>
      simp [K, stdFutureNull, Matrix.mul_apply, Fin.sum_univ_four]
  have hrot_M₂₂ : (Λrot⁻¹).val.transpose * M₂₂ * (Λrot⁻¹).val = M₃₃ := by
    ext i j
    rw [hΛroti]
    fin_cases i <;> fin_cases j <;>
      simp [M₂₂, M₃₃, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_four]
  have hrot_M₂₃ : (Λrot⁻¹).val.transpose * M₂₃ * (Λrot⁻¹).val = (-1 : ℝ) • M₂₃ := by
    ext i j
    rw [hΛroti]
    fin_cases i <;> fin_cases j <;>
      simp [M₂₃, Matrix.mul_apply, Fin.sum_univ_four]
  have hE₂₂_E₃₃ : F E₃₃ stdFutureNull = F E₂₂ stdFutureNull := by
    have hact : lorentzActRiemann Λrot E₂₂ = E₃₃ := by
      dsimp only [E₂₂, E₃₃]
      rw [lorentzActRiemann_kulkarniNomizu Λrot K M₂₂ hK hM₂₂]
      refine algCurvatureTensor4_ext fun x y z w => ?_
      simp only [kulkarniNomizu]
      rw [hrot_K, hrot_M₂₂]
    have hl := hlorentz Λrot E₂₂ stdFutureNull hk0
    rwa [hact, hrot_k0] at hl
  have hE₂₃_zero : F E₂₃ stdFutureNull = 0 := by
    have hact : lorentzActRiemann Λrot E₂₃ = AlgCurvatureTensor4.smul (-1) E₂₃ := by
      dsimp only [E₂₃]
      rw [lorentzActRiemann_kulkarniNomizu Λrot K M₂₃ hK hM₂₃]
      refine algCurvatureTensor4_ext fun x y z w => ?_
      simp only [kulkarniNomizu, AlgCurvatureTensor4.smul]
      rw [hrot_K, hrot_M₂₃]
      simp only [Matrix.smul_apply, smul_eq_mul]
      ring
    have hl := hlorentz Λrot E₂₃ stdFutureNull hk0
    rw [hact, hrot_k0] at hl
    have hneg := F_neg_smul_of_add F hadd stdFutureNull hk0 1 E₂₃
    have h1 : AlgCurvatureTensor4.smul (1 : ℝ) E₂₃ = E₂₃ :=
      algCurvatureTensor4_ext fun _ _ _ _ => by simp [AlgCurvatureTensor4.smul]
    rw [h1] at hneg
    linarith
  let c : ℝ := F E₂₂ stdFutureNull / 4
  have hstd : ∀ R : AlgCurvatureTensor4, F R stdFutureNull = c * ricciNull R stdFutureNull := by
    intro R
    let T₂₂ : ℝ := ∑ i : Fin 4, ∑ p : Fin 4, stdFutureNull i * stdFutureNull p * R.toFun i 2 p 2
    let T₃₃ : ℝ := ∑ i : Fin 4, ∑ p : Fin 4, stdFutureNull i * stdFutureNull p * R.toFun i 3 p 3
    let T₂₃ : ℝ := ∑ i : Fin 4, ∑ p : Fin 4, stdFutureNull i * stdFutureNull p * R.toFun i 2 p 3
    have hT32 :
        (∑ i : Fin 4, ∑ p : Fin 4, stdFutureNull i * stdFutureNull p * R.toFun i 3 p 2) = T₂₃ := by
      dsimp only [T₂₃]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => ?_
      rw [algCurvatureTensor4_pair_symm R i 3 p 2]
      ring
    let B : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of fun u v =>
        if (u = 2 ∨ u = 3) ∧ (v = 2 ∨ v = 3) then
          ∑ i : Fin 4, ∑ p : Fin 4, stdFutureNull i * stdFutureNull p * R.toFun i u p v
        else 0
    have hB : Bᵀ = B := by
      ext u v
      simp only [B, Matrix.transpose_apply, Matrix.of_apply]
      split_ifs with h1 h2 h2
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => ?_
        rw [mul_comm (stdFutureNull i), algCurvatureTensor4_pair_symm R i v p u]
      · exact (h2 ⟨h1.2, h1.1⟩).elim
      · exact (h1 ⟨h2.2, h2.1⟩).elim
      · rfl
    have hBdecomp : ∀ u v : Fin 4, B u v = T₂₂ * M₂₂ u v + T₃₃ * M₃₃ u v + T₂₃ * M₂₃ u v := by
      intro u v
      fin_cases u <;> fin_cases v <;>
        simp [B, M₂₂, M₃₃, M₂₃, T₂₂, T₃₃, T₂₃, hT32]
    have hR2decomp :
        kulkarniNomizu K B hK hB =
          AlgCurvatureTensor4.add
            (AlgCurvatureTensor4.add
              (AlgCurvatureTensor4.smul T₂₂ E₂₂)
              (AlgCurvatureTensor4.smul T₃₃ E₃₃))
            (AlgCurvatureTensor4.smul T₂₃ E₂₃) := by
      refine algCurvatureTensor4_ext fun x y z w => ?_
      simp only [kulkarniNomizu, AlgCurvatureTensor4.add, AlgCurvatureTensor4.smul, E₂₂, E₃₃, E₂₃]
      rw [hBdecomp y w, hBdecomp y z, hBdecomp x w, hBdecomp x z]
      ring
    have hsupp22 : ∀ i j : Fin 4, (i = 0 ∨ i = 1 ∨ j = 0 ∨ j = 1) → M₂₂ i j = 0 := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [M₂₂] at hij ⊢
    have hsupp33 : ∀ i j : Fin 4, (i = 0 ∨ i = 1 ∨ j = 0 ∨ j = 1) → M₃₃ i j = 0 := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [M₃₃] at hij ⊢
    have hsupp23 : ∀ i j : Fin 4, (i = 0 ∨ i = 1 ∨ j = 0 ∨ j = 1) → M₂₃ i j = 0 := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [M₂₃] at hij ⊢
    have h4 : 4 * F R stdFutureNull = F (kulkarniNomizu K B hK hB) stdFutureNull :=
      F_eq_weight2_at_stdFutureNull F hadd hscale hlorentz R
    rw [hR2decomp, hadd _ _ stdFutureNull hk0, hadd _ _ stdFutureNull hk0] at h4
    rw [F_smul_weight2_basis F hadd hscale hlorentz M₂₂ hM₂₂ hsupp22 T₂₂] at h4
    rw [F_smul_weight2_basis F hadd hscale hlorentz M₃₃ hM₃₃ hsupp33 T₃₃] at h4
    rw [F_smul_weight2_basis F hadd hscale hlorentz M₂₃ hM₂₃ hsupp23 T₂₃] at h4
    change 4 * F R stdFutureNull =
      T₂₂ * F E₂₂ stdFutureNull + T₃₃ * F E₃₃ stdFutureNull + T₂₃ * F E₂₃ stdFutureNull at h4
    rw [hE₂₂_E₃₃, hE₂₃_zero] at h4
    rw [ricciNull_stdFutureNull]
    dsimp only [c, T₂₂, T₃₃] at h4 ⊢
    linarith
  refine ⟨c, ?_, ?_⟩
  · intro R k hk
    obtain ⟨Λ, hΛ⟩ := exists_stdFutureNull_reduction k hk
    have h1 := hlorentz Λ⁻¹ R k hk
    rw [hΛ, hscale (lorentzActRiemann Λ⁻¹ R) stdFutureNull hk0 (k 0) hk.1] at h1
    rw [← h1, hstd (lorentzActRiemann Λ⁻¹ R)]
    have h2 := ricciNull_lorentzActRiemann Λ⁻¹ R k
    rw [hΛ, ricciNull_smul_vec] at h2
    rw [← h2]
    ring
  · intro c' hc'
    have h1 := hc' ricciWitness stdFutureNull hk0
    have h2 := hstd ricciWitness
    rw [ricciNull_ricciWitness_stdFutureNull, mul_one] at h1 h2
    linarith

private lemma ricciNull_add_tensor (R₁ R₂ : AlgCurvatureTensor4) (k : MinkowskiSpace) :
    ricciNull (AlgCurvatureTensor4.add R₁ R₂) k = ricciNull R₁ k + ricciNull R₂ k := by
  unfold ricciNull ricciTensor
  simp only [AlgCurvatureTensor4.add, dotProduct, Matrix.mulVec, Matrix.of_apply]
  simp only [mul_add, add_mul, Finset.sum_add_distrib]

private lemma ricciNull_smul_tensor (a : ℝ) (R : AlgCurvatureTensor4) (k : MinkowskiSpace) :
    ricciNull (AlgCurvatureTensor4.smul a R) k = a * ricciNull R k := by
  have hricci : ∀ i j : Fin 4,
      ricciTensor (AlgCurvatureTensor4.smul a R) i j = a * ricciTensor R i j := by
    intro i j
    unfold ricciTensor
    simp only [AlgCurvatureTensor4.smul, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => by ring
  unfold ricciNull
  simp only [dotProduct, Matrix.mulVec, hricci, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma scalarCurvature_lorentzActRiemann (Λ : RestrictedLorentzGroup)
    (R : AlgCurvatureTensor4) :
    scalarCurvature (lorentzActRiemann Λ R) = scalarCurvature R := by
  have hη : (Λ⁻¹).val * minkowskiMetric * (Λ⁻¹).val.transpose = minkowskiMetric :=
    lorentz_mul_minkowski_mul_transpose Λ⁻¹
  unfold scalarCurvature
  rw [ricciTensor_lorentzActRiemann]
  have hexp : ∀ a c : Fin 4,
      ((Λ⁻¹).val.transpose * ricciTensor R * (Λ⁻¹).val) a c =
        ∑ j : Fin 4, ∑ q : Fin 4, (Λ⁻¹).val j a * ricciTensor R j q * (Λ⁻¹).val q c := by
    intro a c
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    exact Finset.sum_comm
  simp_rw [hexp, Finset.mul_sum]
  trans (∑ j : Fin 4, ∑ q : Fin 4,
      (∑ a : Fin 4, ∑ c : Fin 4, (Λ⁻¹).val j a * minkowskiMetric a c * (Λ⁻¹).val q c) *
        ricciTensor R j q)
  · trans (∑ a : Fin 4, ∑ j : Fin 4, ∑ q : Fin 4, ∑ c : Fin 4,
        minkowskiMetric a c * ((Λ⁻¹).val j a * ricciTensor R j q * (Λ⁻¹).val q c))
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
  · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun q _ => ?_
    have hm :
        (∑ a : Fin 4, ∑ c : Fin 4, (Λ⁻¹).val j a * minkowskiMetric a c * (Λ⁻¹).val q c) =
          ((Λ⁻¹).val * minkowskiMetric * (Λ⁻¹).val.transpose) j q := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      exact Finset.sum_comm
    rw [hm, hη]

private lemma lorentzInner_lorentzAction (Λ : RestrictedLorentzGroup) (x y : MinkowskiSpace) :
    lorentzInner (lorentzAction Λ x) (lorentzAction Λ y) = lorentzInner x y := by
  unfold lorentzInner lorentzAction
  have hm := Λ.prop.1
  have hvm : ∀ v : MinkowskiSpace, v ᵥ* Λ.val = Λ.val.transpose *ᵥ v := by
    intro v
    funext i
    simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
  calc (minkowskiMetric *ᵥ (Λ.val *ᵥ x)) ⬝ᵥ (Λ.val *ᵥ y)
      = ((minkowskiMetric *ᵥ (Λ.val *ᵥ x)) ᵥ* Λ.val) ⬝ᵥ y := Matrix.dotProduct_mulVec _ _ _
    _ = (Λ.val.transpose *ᵥ (minkowskiMetric *ᵥ (Λ.val *ᵥ x))) ⬝ᵥ y := by rw [hvm]
    _ = ((Λ.val.transpose * minkowskiMetric * Λ.val) *ᵥ x) ⬝ᵥ y := by
        simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    _ = (minkowskiMetric *ᵥ x) ⬝ᵥ y := by rw [hm]

private lemma lorentzAction_zero_pos_of_pos (Λ : RestrictedLorentzGroup) (k : MinkowskiSpace)
    (h0 : 0 < k 0) (hk : lorentzInner k k = 0) :
    0 < lorentzAction Λ k 0 := by
  have hrow0 : Λ.val 0 0 ^ 2 = 1 + Λ.val 0 1 ^ 2 + Λ.val 0 2 ^ 2 + Λ.val 0 3 ^ 2 := by
    have h := congrFun (congrFun (lorentz_mul_minkowski_mul_transpose Λ) 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, minkowskiMetric, Matrix.diagonal_apply,
      Fin.sum_univ_four] at h
    simp (config := { decide := true }) only [Fin.isValue, ite_true, ite_false] at h
    nlinarith
  rw [lorentzInner_apply] at hk
  have hcs :
      (Λ.val 0 1 * k 1 + Λ.val 0 2 * k 2 + Λ.val 0 3 * k 3) ^ 2 ≤
        (Λ.val 0 1 ^ 2 + Λ.val 0 2 ^ 2 + Λ.val 0 3 ^ 2) * (k 1 ^ 2 + k 2 ^ 2 + k 3 ^ 2) := by
    nlinarith [sq_nonneg (Λ.val 0 1 * k 2 - Λ.val 0 2 * k 1),
      sq_nonneg (Λ.val 0 1 * k 3 - Λ.val 0 3 * k 1),
      sq_nonneg (Λ.val 0 2 * k 3 - Λ.val 0 3 * k 2)]
  have hact0 : lorentzAction Λ k 0 =
      Λ.val 0 0 * k 0 + (Λ.val 0 1 * k 1 + Λ.val 0 2 * k 2 + Λ.val 0 3 * k 3) := by
    simp only [lorentzAction, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    ring
  have hprod : 0 < Λ.val 0 0 * k 0 := mul_pos Λ.prop.2.2 h0
  have hsq : (Λ.val 0 1 * k 1 + Λ.val 0 2 * k 2 + Λ.val 0 3 * k 3) ^ 2 < (Λ.val 0 0 * k 0) ^ 2 := by
    nlinarith [sq_nonneg (k 0)]
  rw [hact0]
  nlinarith

private lemma lorentzAction_zero_pos_iff (Λ : RestrictedLorentzGroup) (k : MinkowskiSpace)
    (hk : lorentzInner k k = 0) :
    0 < lorentzAction Λ k 0 ↔ 0 < k 0 := by
  constructor
  · intro hpos
    have hinner : lorentzInner (lorentzAction Λ k) (lorentzAction Λ k) = 0 := by
      rw [lorentzInner_lorentzAction, hk]
    have hback := lorentzAction_zero_pos_of_pos Λ⁻¹ (lorentzAction Λ k) hpos hinner
    have hid : lorentzAction Λ⁻¹ (lorentzAction Λ k) = k := by
      change Λ⁻¹ • (Λ • k) = k
      rw [← mul_smul, inv_mul_cancel, one_smul]
    rwa [hid] at hback
  · intro hpos
    exact lorentzAction_zero_pos_of_pos Λ k hpos hk

theorem null_curvature_rigidity_witnesses_and_controls :
    IsFutureNull stdFutureNull ∧
    (∀ R₁ R₂ k, ricciNull (AlgCurvatureTensor4.add R₁ R₂) k = ricciNull R₁ k + ricciNull R₂ k) ∧
    (∀ R k (s : ℝ), ricciNull R (s • k) = s ^ 2 * ricciNull R k) ∧
    (∀ (Λ : RestrictedLorentzGroup) R k,
      ricciNull (lorentzActRiemann Λ R) (lorentzAction Λ k) = ricciNull R k) ∧
    ricciNull ricciWitness stdFutureNull = 1 ∧
    weylWitness.toFun 0 2 0 2 = 1 ∧
    weylWitness ≠ AlgCurvatureTensor4.zero ∧
    (∀ a c : Fin 4, ricciTensor weylWitness a c = 0) ∧
    (∀ k : MinkowskiSpace, ricciNull weylWitness k = 0) ∧
    (∀ R₁ R₂ k, frameComponentScalar (AlgCurvatureTensor4.add R₁ R₂) k =
      frameComponentScalar R₁ k + frameComponentScalar R₂ k) ∧
    (∀ (a : ℝ) R k, frameComponentScalar (AlgCurvatureTensor4.smul a R) k =
      a * frameComponentScalar R k) ∧
    (∀ R k (s : ℝ), frameComponentScalar R (s • k) = s ^ 2 * frameComponentScalar R k) ∧
    frameComponentScalar weylWitness stdFutureNull = 2 ∧
    (¬ ∃ c : ℝ, ∀ R k, IsFutureNull k → frameComponentScalar R k = c * ricciNull R k) ∧
    (∀ R₁ R₂, scalarCurvature (AlgCurvatureTensor4.add R₁ R₂) =
      scalarCurvature R₁ + scalarCurvature R₂) ∧
    (∀ (a : ℝ) R, scalarCurvature (AlgCurvatureTensor4.smul a R) = a * scalarCurvature R) ∧
    (∀ (Λ : RestrictedLorentzGroup) R,
      scalarCurvature (lorentzActRiemann Λ R) = scalarCurvature R) ∧
    scalarCurvature ricciWitness = -2 ∧
    (¬ ∃ c : ℝ, ∀ R k, IsFutureNull k → scalarCurvature R = c * ricciNull R k) ∧
    (∀ R k (s : ℝ), absRicciNull R (s • k) = s ^ 2 * absRicciNull R k) ∧
    (∀ (Λ : RestrictedLorentzGroup) R k,
      absRicciNull (lorentzActRiemann Λ R) (lorentzAction Λ k) = absRicciNull R k) ∧
    (¬ ∃ c : ℝ, ∀ R k, IsFutureNull k → absRicciNull R k = c * ricciNull R k) ∧
    (∀ R₁ R₂ k, timeSplitRicciNull (AlgCurvatureTensor4.add R₁ R₂) k =
      timeSplitRicciNull R₁ k + timeSplitRicciNull R₂ k) ∧
    (∀ (a : ℝ) R k, timeSplitRicciNull (AlgCurvatureTensor4.smul a R) k =
      a * timeSplitRicciNull R k) ∧
    (∀ R k (s : ℝ), 0 < s → timeSplitRicciNull R (s • k) = s ^ 2 * timeSplitRicciNull R k) ∧
    (∀ (Λ : RestrictedLorentzGroup) R k, lorentzInner k k = 0 →
      timeSplitRicciNull (lorentzActRiemann Λ R) (lorentzAction Λ k) = timeSplitRicciNull R k) ∧
    (¬ ∃ c : ℝ, ∀ R k, lorentzInner k k = 0 → timeSplitRicciNull R k = c * ricciNull R k) := by
  have hk0 := isFutureNull_stdFutureNull
  have hricci_w := ricciNull_ricciWitness_stdFutureNull
  have hweyl0202 : weylWitness.toFun 0 2 0 2 = 1 := by
    simp [weylWitness, kulkarniNomizu]
  have hweyl_ne : weylWitness ≠ AlgCurvatureTensor4.zero := by
    intro h
    have h1 := congrArg (fun R => R.toFun 0 2 0 2) h
    rw [hweyl0202] at h1
    simp [AlgCurvatureTensor4.zero] at h1
  have hweyl_ricci : ∀ a c : Fin 4, ricciTensor weylWitness a c = 0 := by
    intro a c
    unfold ricciTensor
    fin_cases a <;> fin_cases c <;>
      simp [weylWitness, kulkarniNomizu, minkowskiMetric, Matrix.diagonal_apply, Fin.sum_univ_four]
  have hweyl_null : ∀ k : MinkowskiSpace, ricciNull weylWitness k = 0 := by
    intro k
    unfold ricciNull
    simp [dotProduct, Matrix.mulVec, hweyl_ricci]
  have hframe_weyl : frameComponentScalar weylWitness stdFutureNull = 2 := by
    unfold frameComponentScalar
    simp only [weylWitness, kulkarniNomizu, stdFutureNull, Matrix.diagonal_apply, Fin.sum_univ_four]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
  have hscal_ricci : scalarCurvature ricciWitness = -2 := by
    unfold scalarCurvature ricciTensor
    simp only [ricciWitness, kulkarniNomizu, minkowskiMetric, Matrix.diagonal_apply,
      Matrix.of_apply, Fin.sum_univ_four]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
  refine ⟨hk0, ricciNull_add_tensor, ricciNull_smul_vec, ricciNull_lorentzActRiemann, hricci_w,
    hweyl0202, hweyl_ne, hweyl_ricci, hweyl_null, ?_, ?_, ?_, hframe_weyl, ?_, ?_, ?_,
    scalarCurvature_lorentzActRiemann, hscal_ricci, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R₁ R₂ k
    unfold frameComponentScalar
    simp only [AlgCurvatureTensor4.add, add_mul, Finset.sum_add_distrib]
  · intro a R k
    unfold frameComponentScalar
    simp only [AlgCurvatureTensor4.smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · intro R k s
    unfold frameComponentScalar
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · rintro ⟨c, hc⟩
    have h := hc weylWitness stdFutureNull hk0
    rw [hframe_weyl, hweyl_null, mul_zero] at h
    norm_num at h
  · intro R₁ R₂
    unfold scalarCurvature ricciTensor
    simp only [AlgCurvatureTensor4.add, Matrix.of_apply, mul_add, Finset.sum_add_distrib]
  · intro a R
    unfold scalarCurvature ricciTensor
    simp only [AlgCurvatureTensor4.smul, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => by ring
  · rintro ⟨c, hc⟩
    have h1 := hc ricciWitness stdFutureNull hk0
    have h2 := hc ricciWitness ((2 : ℝ) • stdFutureNull) (hk0.smul (by norm_num))
    rw [hscal_ricci, hricci_w] at h1
    rw [hscal_ricci, ricciNull_smul_vec, hricci_w] at h2
    linarith
  · intro R k s
    unfold absRicciNull
    rw [ricciNull_smul_vec, abs_mul, abs_of_nonneg (sq_nonneg s)]
  · intro Λ R k
    unfold absRicciNull
    rw [ricciNull_lorentzActRiemann]
  · rintro ⟨c, hc⟩
    have h1 := hc ricciWitness stdFutureNull hk0
    have h2 := hc (AlgCurvatureTensor4.smul (-1) ricciWitness) stdFutureNull hk0
    simp only [absRicciNull, hricci_w, ricciNull_smul_tensor] at h1 h2
    norm_num at h1 h2
    linarith
  · intro R₁ R₂ k
    unfold timeSplitRicciNull
    split_ifs
    · exact ricciNull_add_tensor R₁ R₂ k
    · rw [ricciNull_add_tensor]
      ring
  · intro a R k
    unfold timeSplitRicciNull
    split_ifs
    · exact ricciNull_smul_tensor a R k
    · rw [ricciNull_smul_tensor]
      ring
  · intro R k s hs
    unfold timeSplitRicciNull
    have hiff : 0 < (s • k) 0 ↔ 0 < k 0 := by
      simpa [Pi.smul_apply, smul_eq_mul] using mul_pos_iff_of_pos_left hs
    simp only [hiff]
    split_ifs
    · exact ricciNull_smul_vec R k s
    · rw [ricciNull_smul_vec]
      ring
  · intro Λ R k hk
    unfold timeSplitRicciNull
    simp only [lorentzAction_zero_pos_iff Λ k hk, ricciNull_lorentzActRiemann]
  · rintro ⟨c, hc⟩
    have h1 := hc ricciWitness stdFutureNull hk0.2
    have hneg_null : lorentzInner ((-1 : ℝ) • stdFutureNull) ((-1 : ℝ) • stdFutureNull) = 0 := by
      rw [lorentzInner_smul_left, lorentzInner_smul_right, hk0.2]
      ring
    have h2 := hc ricciWitness ((-1 : ℝ) • stdFutureNull) hneg_null
    have hpos : 0 < stdFutureNull 0 := hk0.1
    have hnotpos : ¬ 0 < ((-1 : ℝ) • stdFutureNull) 0 := by
      simp only [Pi.smul_apply, smul_eq_mul, stdFutureNull, Matrix.cons_val_zero]
      norm_num
    simp only [timeSplitRicciNull, hpos, hnotpos, ite_true, ite_false,
      ricciNull_smul_vec, hricci_w] at h1 h2
    norm_num at h1 h2
    linarith

end PhysProof.NullCurvatureTensorRigidity

assert_no_sorry
  PhysProof.NullCurvatureTensorRigidity.lorentzInvariant_null_curvature_scalar_eq_const_ricci
assert_no_sorry
  PhysProof.NullCurvatureTensorRigidity.null_curvature_rigidity_witnesses_and_controls

assert_pure_kernel
  PhysProof.NullCurvatureTensorRigidity.lorentzInvariant_null_curvature_scalar_eq_const_ricci
assert_pure_kernel
  PhysProof.NullCurvatureTensorRigidity.null_curvature_rigidity_witnesses_and_controls

assert_statement_coupled
  PhysProof.NullCurvatureTensorRigidity.lorentzInvariant_null_curvature_scalar_eq_const_ricci
  [PhysProof.NullCurvatureTensorRigidity.AlgCurvatureTensor4,
   PhysProof.NullCurvatureTensorRigidity.AlgCurvatureTensor4.add,
   PhysProof.LCQFT.IsFutureNull,
   PhysProof.RestrictedLorentzGroup,
   PhysProof.NullCurvatureTensorRigidity.lorentzActRiemann,
   PhysProof.lorentzAction,
   PhysProof.NullCurvatureTensorRigidity.ricciNull]

assert_statement_coupled
  PhysProof.NullCurvatureTensorRigidity.null_curvature_rigidity_witnesses_and_controls
  [PhysProof.LCQFT.IsFutureNull,
   PhysProof.NullCurvatureTensorRigidity.stdFutureNull,
   PhysProof.NullCurvatureTensorRigidity.ricciNull,
   PhysProof.NullCurvatureTensorRigidity.AlgCurvatureTensor4.add,
   PhysProof.NullCurvatureTensorRigidity.AlgCurvatureTensor4.smul,
   PhysProof.NullCurvatureTensorRigidity.AlgCurvatureTensor4.zero,
   PhysProof.RestrictedLorentzGroup,
   PhysProof.NullCurvatureTensorRigidity.lorentzActRiemann,
   PhysProof.lorentzAction,
   PhysProof.NullCurvatureTensorRigidity.ricciWitness,
   PhysProof.NullCurvatureTensorRigidity.weylWitness,
   PhysProof.NullCurvatureTensorRigidity.ricciTensor,
   PhysProof.NullCurvatureTensorRigidity.frameComponentScalar,
   PhysProof.NullCurvatureTensorRigidity.scalarCurvature,
   PhysProof.NullCurvatureTensorRigidity.absRicciNull,
   PhysProof.NullCurvatureTensorRigidity.timeSplitRicciNull,
   PhysProof.lorentzInner]
