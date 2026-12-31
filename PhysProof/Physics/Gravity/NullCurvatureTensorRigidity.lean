import PhysProof.Physics.QFT.Axioms.MinkowskiCausalRigidity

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

theorem lorentzInvariant_null_curvature_scalar_eq_const_ricci
    (F : AlgCurvatureTensor4 → MinkowskiSpace → ℝ)
    (hadd : ∀ R₁ R₂ k, IsFutureNull k →
      F (AlgCurvatureTensor4.add R₁ R₂) k = F R₁ k + F R₂ k)
    (hscale : ∀ R k, IsFutureNull k → ∀ (s : ℝ), 0 < s →
      F R (s • k) = s ^ 2 * F R k)
    (hlorentz : ∀ (Λ : RestrictedLorentzGroup) R k, IsFutureNull k →
      F (lorentzActRiemann Λ R) (lorentzAction Λ k) = F R k) :
    ∃! c : ℝ, ∀ R k, IsFutureNull k → F R k = c * ricciNull R k := by
  sorry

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
  sorry

end PhysProof.NullCurvatureTensorRigidity
