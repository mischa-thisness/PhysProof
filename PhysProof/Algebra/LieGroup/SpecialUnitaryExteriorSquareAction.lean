import PhysProof.Algebra.LieGroup.SpecialUnitaryLocPathConnected

/-! The six-dimensional real exterior-square action of native SU(4) — The ordered two-vector coordinates are `01,02,03,12,13,23`. -/

noncomputable section
namespace PhysProof.SpecialUnitaryExteriorSquareAction

open Matrix WithLp
open SpecialUnitaryRealification

abbrev SU4 := Matrix.specialUnitaryGroup (Fin 4) ℂ
abbrev WedgeSpace := EuclideanSpace ℂ (Fin 6)
abbrev MixedSpace := EuclideanSpace ℂ (Fin 3)

local instance (n : ℕ) : IsScalarTower ℝ ℂ (CVec n) where
  smul_assoc a b z := by ext i; exact smul_assoc a b (z i)
local instance (n : ℕ) : SMulCommClass ℂ ℝ (CVec n) where
  smul_comm a b z := by ext i; exact smul_comm a b (z i)
local instance : LinearMap.CompatibleSMul WedgeSpace WedgeSpace ℝ ℂ where
  map_smul f c x := by
    rw [← smul_one_smul ℂ c x, map_smul, smul_one_smul]

def lowerIndex : Fin 6 → Fin 4 := ![0, 0, 0, 1, 1, 2]
def upperIndex : Fin 6 → Fin 4 := ![1, 2, 3, 2, 3, 3]

def compound (A : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  fun i j => A (lowerIndex i) (lowerIndex j) * A (upperIndex i) (upperIndex j) -
    A (lowerIndex i) (upperIndex j) * A (upperIndex i) (lowerIndex j)

def wedge (u v : Fin 4 → ℂ) : Fin 6 → ℂ :=
  fun i => u (lowerIndex i) * v (upperIndex i) - u (upperIndex i) * v (lowerIndex i)

set_option maxHeartbeats 4000000 in
theorem compound_wedge (A : Matrix (Fin 4) (Fin 4) ℂ) (u v : Fin 4 → ℂ) :
    compound A *ᵥ wedge u v = wedge (A *ᵥ u) (A *ᵥ v) := by
  ext i
  fin_cases i <;>
    simp [compound, wedge, lowerIndex, upperIndex, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ] <;> ring

@[simp] theorem compound_one : compound 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [compound, lowerIndex, upperIndex, Matrix.one_apply, Fin.ext_iff]

set_option maxHeartbeats 8000000 in
theorem compound_mul (A B : Matrix (Fin 4) (Fin 4) ℂ) :
    compound (A * B) = compound A * compound B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [compound, lowerIndex, upperIndex, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem compound_conjTranspose (A : Matrix (Fin 4) (Fin 4) ℂ) :
    compound A.conjTranspose = (compound A).conjTranspose := by
  ext i j
  simp only [compound, Matrix.conjTranspose_apply, star_sub, StarMul.star_mul]
  ring

def pairingMatrix : Matrix (Fin 6) (Fin 6) ℂ :=
  !![0, 0, 0, 0, 0, 1; 0, 0, 0, 0, -1, 0; 0, 0, 0, 1, 0, 0;
     0, 0, 1, 0, 0, 0; 0, -1, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 4000 in
theorem compound_pairing (A : Matrix (Fin 4) (Fin 4) ℂ) :
    (compound A).transpose * pairingMatrix * compound A = A.det • pairingMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [compound, lowerIndex, upperIndex, pairingMatrix, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.det_succ_row_zero, Matrix.det_fin_two,
      Matrix.submatrix, Fin.succAbove] <;> ring

theorem compound_unitary (U : SU4) : compound U.val * (compound U.val).conjTranspose = 1 := by
  rw [← compound_conjTranspose, ← compound_mul]
  have hu : U.val * U.val.conjTranspose = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.specialUnitaryGroup_le_unitaryGroup U.prop)
  rw [hu, compound_one]

@[simp] theorem pairingMatrix_conjTranspose : pairingMatrix.conjTranspose = pairingMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [pairingMatrix, Matrix.conjTranspose_apply]

theorem compound_real_structure (U : SU4) :
    compound U.val * pairingMatrix = pairingMatrix * (compound U.val).map star := by
  have hp := compound_pairing U.val
  rw [(Matrix.mem_specialUnitaryGroup_iff.mp U.prop).2, one_smul] at hp
  have h : (compound U.val).transpose * pairingMatrix =
      pairingMatrix * (compound U.val).conjTranspose := by
    calc
      _ = (compound U.val).transpose * pairingMatrix *
          (compound U.val * (compound U.val).conjTranspose) := by
        rw [compound_unitary, mul_one]
      _ = ((compound U.val).transpose * pairingMatrix * compound U.val) *
          (compound U.val).conjTranspose := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hp]
  have hc := congrArg Matrix.conjTranspose h
  simpa only [Matrix.conjTranspose_mul, pairingMatrix_conjTranspose,
    Matrix.conjTranspose_conjTranspose, Matrix.transpose_conjTranspose] using hc.symm

def hodge (w : WedgeSpace) : WedgeSpace :=
  toLp 2 (pairingMatrix *ᵥ ((starRingEnd ℂ) ∘ ofLp w))

def embed : MixedSpace →ₗ[ℝ] WedgeSpace where
  toFun z := toLp 2 ![star (z 2), -star (z 1), z 0, star (z 0), z 1, z 2]
  map_add' z w := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' r z := by ext i; fin_cases i <;> simp

def extract : WedgeSpace →ₗ[ℝ] MixedSpace where
  toFun w := toLp 2 ![w 2, w 4, w 5]
  map_add' z w := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' r z := by ext i; fin_cases i <;> simp

@[simp] theorem extract_embed (z : MixedSpace) : extract (embed z) = z := by
  ext i; fin_cases i <;> simp [extract, embed]

theorem embed_injective : Function.Injective embed := by
  intro z w h
  simpa only [extract_embed] using congrArg extract h

@[simp] theorem hodge_embed (z : MixedSpace) : hodge (embed z) = embed z := by
  ext i
  fin_cases i <;> simp [hodge, embed, pairingMatrix, Matrix.mulVec, dotProduct,
    Fin.sum_univ_succ]

theorem embed_extract_of_fixed (w : WedgeSpace) (hw : hodge w = w) :
    embed (extract w) = w := by
  have h0 := congrArg (fun x : WedgeSpace => x 0) hw
  have h1 := congrArg (fun x : WedgeSpace => x 1) hw
  have h3 := congrArg (fun x : WedgeSpace => x 3) hw
  simp [hodge, pairingMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h0 h1 h3
  ext i
  fin_cases i <;> simp [embed, extract, h0, h1, h3]

theorem embed_norm_sq (z : MixedSpace) : ‖embed z‖ ^ 2 = 2 * ‖z‖ ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, embed, Fin.sum_univ_succ]
  ring

theorem hodge_compound (U : SU4) (w : WedgeSpace) :
    hodge ((compound U.val).toEuclideanLin w) =
      (compound U.val).toEuclideanLin (hodge w) := by
  change toLp 2 (pairingMatrix *ᵥ ((starRingEnd ℂ) ∘ (compound U.val *ᵥ ofLp w))) =
    toLp 2 (compound U.val *ᵥ (pairingMatrix *ᵥ ((starRingEnd ℂ) ∘ ofLp w)))
  congr 1
  have hm : (starRingEnd ℂ) ∘ (compound U.val *ᵥ ofLp w) =
      (compound U.val).map (starRingEnd ℂ) *ᵥ ((starRingEnd ℂ) ∘ ofLp w) :=
    funext (RingHom.map_mulVec (starRingEnd ℂ) _ _)
  rw [hm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  exact congrArg (fun M => M *ᵥ ((starRingEnd ℂ) ∘ ofLp w)) (compound_real_structure U).symm

def compoundIsometry (U : SU4) : WedgeSpace ≃ₗᵢ[ℂ] WedgeSpace := by
  let e : WedgeSpace ≃ₗ[ℂ] WedgeSpace :=
    { (compound U.val).toEuclideanLin with
      invFun := (compound U.val).conjTranspose.toEuclideanLin
      left_inv := by
        intro x
        change ((compound U.val).conjTranspose.toEuclideanLin ∘ₗ
          (compound U.val).toEuclideanLin) x = x
        rw [← Matrix.toLpLin_mul_same, mul_eq_one_comm.mp (compound_unitary U),
          Matrix.toLpLin_one]
        rfl
      right_inv := by
        intro x
        change ((compound U.val).toEuclideanLin ∘ₗ
          (compound U.val).conjTranspose.toEuclideanLin) x = x
        rw [← Matrix.toLpLin_mul_same, compound_unitary U, Matrix.toLpLin_one]
        rfl }
  refine e.isometryOfInner ?_
  intro x y
  change inner ℂ ((compound U.val).toEuclideanLin x)
    ((compound U.val).toEuclideanLin y) = inner ℂ x y
  rw [← LinearMap.adjoint_inner_right]
  erw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint (compound U.val)]
  change inner ℂ x (((compound U.val).conjTranspose.toEuclideanLin ∘ₗ
    (compound U.val).toEuclideanLin) y) = _
  rw [← Matrix.toLpLin_mul_same, mul_eq_one_comm.mp (compound_unitary U), Matrix.toLpLin_one]
  rfl

def compoundRealLinear (U : SU4) : WedgeSpace →ₗ[ℝ] WedgeSpace where
  toFun := (compound U.val).toEuclideanLin
  map_add' := map_add _
  map_smul' r w := by
    change (compound U.val).toEuclideanLin (r • w) = r • (compound U.val).toEuclideanLin w
    rw [← smul_one_smul ℂ r w, map_smul, smul_one_smul]

def mixedAction (U : SU4) : MixedSpace →ₗ[ℝ] MixedSpace :=
  extract.comp ((compoundRealLinear U).comp embed)

theorem embed_mixedAction (U : SU4) (z : MixedSpace) :
    embed (mixedAction U z) = (compound U.val).toEuclideanLin (embed z) := by
  apply embed_extract_of_fixed
  change hodge ((compound U.val).toEuclideanLin (embed z)) =
    (compound U.val).toEuclideanLin (embed z)
  rw [hodge_compound, hodge_embed]

@[simp] theorem mixedAction_one (z : MixedSpace) : mixedAction 1 z = z := by
  apply embed_injective
  rw [embed_mixedAction]
  change (compound 1).toEuclideanLin (embed z) = embed z
  rw [compound_one, Matrix.toLpLin_one]
  rfl

theorem mixedAction_mul (U V : SU4) (z : MixedSpace) :
    mixedAction (U * V) z = mixedAction U (mixedAction V z) := by
  apply embed_injective
  rw [embed_mixedAction, embed_mixedAction, embed_mixedAction]
  change (compound (U.val * V.val)).toEuclideanLin (embed z) = _
  rw [compound_mul, Matrix.toLpLin_mul_same]
  rfl

theorem mixedAction_norm (U : SU4) (z : MixedSpace) : ‖mixedAction U z‖ = ‖z‖ := by
  have h := congrArg (fun x : ℝ => x ^ 2) ((compoundIsometry U).norm_map (embed z))
  change ‖(compound U.val).toEuclideanLin (embed z)‖ ^ 2 = ‖embed z‖ ^ 2 at h
  rw [← embed_mixedAction, embed_norm_sq, embed_norm_sq] at h
  nlinarith [norm_nonneg (mixedAction U z), norm_nonneg z]

def mixedIsometry (U : SU4) : MixedSpace ≃ₗᵢ[ℝ] MixedSpace :=
  { mixedAction U with
    invFun := mixedAction U⁻¹
    left_inv := fun z => by
      change mixedAction U⁻¹ (mixedAction U z) = z
      rw [← mixedAction_mul, inv_mul_cancel, mixedAction_one]
    right_inv := fun z => by
      change mixedAction U (mixedAction U⁻¹ z) = z
      rw [← mixedAction_mul, mul_inv_cancel, mixedAction_one]
    norm_map' := mixedAction_norm U }

def realIsometry (U : SU4) : RVec 3 ≃ₗᵢ[ℝ] RVec 3 :=
  (((realCoordinates 3).symm.trans (mixedIsometry U)).trans (realCoordinates 3))

theorem realIsometry_apply (U : SU4) (x : RVec 3) :
    realIsometry U x = realCoordinates 3 (mixedAction U ((realCoordinates 3).symm x)) := rfl

@[simp] theorem realIsometry_one (x : RVec 3) : realIsometry 1 x = x := by
  rw [realIsometry_apply, mixedAction_one, LinearIsometryEquiv.apply_symm_apply]

theorem realIsometry_mul (U V : SU4) (x : RVec 3) :
    realIsometry (U * V) x = realIsometry U (realIsometry V x) := by
  simp only [realIsometry_apply, LinearIsometryEquiv.symm_apply_apply, mixedAction_mul]

def actionMatrix (U : SU4) : Matrix (Fin 6) (Fin 6) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 6) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 6) ℝ).toBasis (realIsometry U).toLinearMap

theorem actionMatrix_apply (U : SU4) (i j : Fin 6) :
    actionMatrix U i j = realIsometry U (EuclideanSpace.basisFun (Fin 6) ℝ j) i := by
  rw [actionMatrix, LinearMap.toMatrix_apply]
  rfl

theorem actionMatrix_mulVec (U : SU4) (x : RVec 3) :
    actionMatrix U *ᵥ ofLp x = ofLp (realIsometry U x) :=
  (realIsometry U).toLinearMap.toMatrix_mulVec_repr
    (EuclideanSpace.basisFun (Fin 6) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 6) ℝ).toBasis x

@[simp] theorem actionMatrix_one : actionMatrix 1 = 1 := by
  have h : (realIsometry 1).toLinearMap = LinearMap.id := LinearMap.ext realIsometry_one
  rw [actionMatrix, h, LinearMap.toMatrix_id]

theorem actionMatrix_mul (U V : SU4) : actionMatrix (U * V) = actionMatrix U * actionMatrix V := by
  have h : (realIsometry (U * V)).toLinearMap =
      (realIsometry U).toLinearMap.comp (realIsometry V).toLinearMap :=
    LinearMap.ext (realIsometry_mul U V)
  unfold actionMatrix
  rw [h]
  exact LinearMap.toMatrix_comp
    (EuclideanSpace.basisFun (Fin 6) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 6) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 6) ℝ).toBasis _ _

theorem actionMatrix_orthogonal (U : SU4) : actionMatrix U * (actionMatrix U).transpose = 1 :=
  (Matrix.mem_orthogonalGroup_iff (Fin 6) ℝ).mp
    ((realIsometry U).toMatrix_mem_unitaryGroup
      (EuclideanSpace.basisFun (Fin 6) ℝ) (EuclideanSpace.basisFun (Fin 6) ℝ))

set_option backward.isDefEq.respectTransparency false in
theorem continuous_compound_action :
    Continuous (fun p : SU4 × WedgeSpace => (compound p.1.val).toEuclideanLin p.2) := by
  change Continuous (fun p : SU4 × WedgeSpace =>
    toLp 2 (fun i => ∑ j, compound p.1.val i j * p.2 j))
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  apply continuous_finsetSum Finset.univ
  intro j _
  unfold compound
  have hu (a b : Fin 4) : Continuous (fun p : SU4 × WedgeSpace => p.1.val a b) :=
    (continuous_apply b).comp ((continuous_apply a).comp
      (continuous_subtype_val.comp continuous_fst))
  exact ((hu _ _ |>.mul (hu _ _)).sub (hu _ _ |>.mul (hu _ _))).mul
    ((PiLp.continuous_apply 2 (fun _ : Fin 6 => ℂ) j).comp continuous_snd)

theorem continuous_mixedAction :
    Continuous (fun p : SU4 × MixedSpace => mixedAction p.1 p.2) := by
  change Continuous (fun p : SU4 × MixedSpace =>
    extract ((compound p.1.val).toEuclideanLin (embed p.2)))
  have hp : Continuous (fun p : SU4 × MixedSpace => (p.1, embed p.2)) :=
    continuous_fst.prodMk (embed.continuous_of_finiteDimensional.comp continuous_snd)
  have hc : Continuous (fun p : SU4 × MixedSpace =>
      (compound p.1.val).toEuclideanLin (embed p.2)) :=
    continuous_compound_action.comp (f := fun p : SU4 × MixedSpace => (p.1, embed p.2)) hp
  exact extract.continuous_of_finiteDimensional.comp
    (f := fun p : SU4 × MixedSpace => (compound p.1.val).toEuclideanLin (embed p.2)) hc

theorem continuous_realIsometry :
    Continuous (fun p : SU4 × RVec 3 => realIsometry p.1 p.2) := by
  change Continuous (fun p : SU4 × RVec 3 =>
    realCoordinates 3 (mixedAction p.1 ((realCoordinates 3).symm p.2)))
  have hp : Continuous (fun p : SU4 × RVec 3 => (p.1, (realCoordinates 3).symm p.2)) :=
    continuous_fst.prodMk ((realCoordinates 3).symm.continuous.comp continuous_snd)
  have hc : Continuous (fun p : SU4 × RVec 3 =>
      mixedAction p.1 ((realCoordinates 3).symm p.2)) :=
    continuous_mixedAction.comp
      (f := fun p : SU4 × RVec 3 => (p.1, (realCoordinates 3).symm p.2)) hp
  exact (realCoordinates 3).continuous.comp
    (f := fun p : SU4 × RVec 3 => mixedAction p.1 ((realCoordinates 3).symm p.2)) hc

theorem continuous_actionMatrix : Continuous actionMatrix := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  simp only [actionMatrix_apply]
  have hc : Continuous (fun U : SU4 =>
      realIsometry U (EuclideanSpace.basisFun (Fin 6) ℝ j)) :=
    continuous_realIsometry.comp
      (f := fun U : SU4 => (U, EuclideanSpace.basisFun (Fin 6) ℝ j))
      (continuous_id.prodMk continuous_const)
  exact (PiLp.continuous_apply 2 (fun _ : Fin 6 => ℝ) i).comp hc

theorem actionMatrix_det (U : SU4) : (actionMatrix U).det = 1 := by
  letI : SimplyConnectedSpace SU4 := SpecialUnitarySimplyConnected.simplyConnected 4 (by omega)
  have hs (V : SU4) : (actionMatrix V).det = 1 ∨ (actionMatrix V).det = -1 := by
    have h := congrArg Matrix.det (actionMatrix_orthogonal V)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    exact sq_eq_one_iff.mp (by nlinarith)
  have hd : IsDiscrete ({1, -1} : Set ℝ) := ((Set.finite_singleton (-1 : ℝ)).insert 1).isDiscrete
  have h := isPreconnected_univ.constant_of_mapsTo hd
    continuous_actionMatrix.matrix_det.continuousOn (fun V _ => by simpa using hs V)
    (x := U) (y := (1 : SU4)) (Set.mem_univ _) (Set.mem_univ _)
  simpa using h

def exteriorSquareAction : SU4 →* SpecialOrthogonalGroup 6 where
  toFun U := ⟨actionMatrix U, actionMatrix_orthogonal U, actionMatrix_det U⟩
  map_one' := Subtype.ext actionMatrix_one
  map_mul' U V := Subtype.ext (actionMatrix_mul U V)

theorem continuous_exteriorSquareAction : Continuous exteriorSquareAction :=
  continuous_actionMatrix.subtype_mk _

theorem exteriorSquareAction_coordinates (U : SU4) (z : MixedSpace) :
    (exteriorSquareAction U).val *ᵥ ofLp (realCoordinates 3 z) =
      ofLp (realCoordinates 3 (mixedAction U z)) := by
  rw [show (exteriorSquareAction U).val = actionMatrix U from rfl, actionMatrix_mulVec,
    realIsometry_apply, LinearIsometryEquiv.symm_apply_apply]

theorem compound_diagonal (d : Fin 4 → ℂ) :
    compound (Matrix.diagonal d) = Matrix.diagonal (fun i => d (lowerIndex i) * d (upperIndex i)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [compound, lowerIndex, upperIndex, Matrix.diagonal_apply, Fin.ext_iff]

def negativeIdentity : SU4 := ⟨Matrix.diagonal ![-1, -1, -1, -1], by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  constructor
  · rw [Matrix.mem_unitaryGroup_iff']
    simp only [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal, Matrix.one_apply, Fin.ext_iff]
  · norm_num [Matrix.det_diagonal, Fin.prod_univ_succ]⟩

def quarterIdentity : SU4 := ⟨Matrix.diagonal ![Complex.I, Complex.I, Complex.I, Complex.I], by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  constructor
  · rw [Matrix.mem_unitaryGroup_iff']
    simp only [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal, Matrix.one_apply, Fin.ext_iff]
  · norm_num [Matrix.det_diagonal, Fin.prod_univ_succ]⟩

theorem negativeIdentity_ne_one : negativeIdentity ≠ 1 := by
  intro h
  have he := congrArg (fun U : SU4 => U.val 0 0) h
  norm_num [negativeIdentity] at he

theorem compound_negativeIdentity : compound negativeIdentity.val = 1 := by
  have hd : negativeIdentity.val = Matrix.diagonal (fun _ : Fin 4 => (-1 : ℂ)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hd, compound_diagonal]
  simp

theorem compound_quarterIdentity : compound quarterIdentity.val = -1 := by
  have hd : quarterIdentity.val = Matrix.diagonal (fun _ : Fin 4 => Complex.I) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hd, compound_diagonal]
  ext i j
  by_cases h : i = j <;> simp [Matrix.diagonal_apply, Matrix.one_apply, h]

theorem mixedAction_negativeIdentity (z : MixedSpace) : mixedAction negativeIdentity z = z := by
  change extract ((compound negativeIdentity.val).toEuclideanLin (embed z)) = z
  rw [compound_negativeIdentity, Matrix.toLpLin_one]
  exact extract_embed z

theorem mixedAction_quarterIdentity (z : MixedSpace) : mixedAction quarterIdentity z = -z := by
  change extract ((compound quarterIdentity.val).toEuclideanLin (embed z)) = -z
  rw [compound_quarterIdentity, map_neg, Matrix.toLpLin_one]
  change extract (-(embed z)) = -z
  rw [map_neg, extract_embed]

theorem central_action_controls : exteriorSquareAction negativeIdentity = 1 ∧
    (exteriorSquareAction quarterIdentity).val = -1 ∧ negativeIdentity ≠ 1 := by
  have hn : (realIsometry negativeIdentity).toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change realCoordinates 3 (mixedAction negativeIdentity ((realCoordinates 3).symm x)) = x
    rw [mixedAction_negativeIdentity, LinearIsometryEquiv.apply_symm_apply]
  have hi : (realIsometry quarterIdentity).toLinearMap = -LinearMap.id := by
    apply LinearMap.ext
    intro x
    change realCoordinates 3 (mixedAction quarterIdentity ((realCoordinates 3).symm x)) = -x
    rw [mixedAction_quarterIdentity, map_neg, LinearIsometryEquiv.apply_symm_apply]
  refine ⟨Subtype.ext ?_, ?_, negativeIdentity_ne_one⟩
  · change actionMatrix negativeIdentity = 1
    rw [actionMatrix, hn, LinearMap.toMatrix_id]
  · change actionMatrix quarterIdentity = -1
    rw [actionMatrix, hi, map_neg, LinearMap.toMatrix_id]

def diagonalElement (d : Fin 4 → Circle) (hd : ∏ i, (d i : ℂ) = 1) : SU4 :=
  ⟨Matrix.diagonal (fun i => (d i : ℂ)), by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    constructor
    · rw [Matrix.mem_unitaryGroup_iff']
      simp only [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
        Matrix.diagonal_mul_diagonal]
      have h (i : Fin 4) : (starRingEnd ℂ) (d i : ℂ) * (d i : ℂ) = 1 := by
        change (starRingEnd ℂ) (d i : ℂ) * (d i : ℂ) = 1
        rw [← Complex.inv_eq_conj (Circle.norm_coe (d i)), inv_mul_cancel₀ (Circle.coe_ne_zero _)]
      ext i j
      simp [Matrix.diagonal_apply, Matrix.one_apply, h]
    · simpa only [Matrix.det_diagonal] using hd⟩

def balancedCircle (t : ℝ) : SU4 :=
  diagonalElement ![Circle.exp t, Circle.exp t, (Circle.exp t)⁻¹, (Circle.exp t)⁻¹] (by
    simp [Fin.prod_univ_succ])

theorem continuous_balancedCircle : Continuous balancedCircle := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j <;>
    simp [balancedCircle, diagonalElement, Matrix.diagonal_apply, Fin.ext_iff] <;> try fun_prop
  all_goals exact (show Continuous (fun a : ℝ => Complex.exp (↑a * Complex.I)) from
    by fun_prop).inv₀ (fun t => Complex.exp_ne_zero _)

@[simp] theorem balancedCircle_zero : balancedCircle 0 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [balancedCircle, diagonalElement, Matrix.diagonal, Matrix.one_apply, Fin.ext_iff]

theorem balancedCircle_pi : balancedCircle Real.pi = negativeIdentity := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [balancedCircle, diagonalElement, negativeIdentity, Matrix.diagonal,
      Circle.coe_exp, Complex.exp_pi_mul_I]

theorem balancedCircle_mixed (t : ℝ) (z : MixedSpace) :
    mixedAction (balancedCircle t) z = toLp 2
      ![z 0, z 1, ((Circle.exp t : ℂ)⁻¹) ^ 2 * z 2] := by
  change extract ((compound (balancedCircle t).val).toEuclideanLin (embed z)) = _
  rw [show (balancedCircle t).val = Matrix.diagonal
    (fun i => (![Circle.exp t, Circle.exp t, (Circle.exp t)⁻¹, (Circle.exp t)⁻¹] i : ℂ)) from rfl,
    compound_diagonal]
  ext i
  fin_cases i <;>
    simp [extract, embed, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, lowerIndex, upperIndex,
      pow_two]

theorem balancedCircle_scalar (t : ℝ) : ((Circle.exp t : ℂ)⁻¹) ^ 2 =
    (Real.cos (2*t) : ℂ) - (Real.sin (2*t) : ℂ) * Complex.I := by
  calc
    _ = (Circle.exp (-t) : ℂ) * (Circle.exp (-t) : ℂ) := by
      rw [Circle.exp_neg, Circle.coe_inv, pow_two]
    _ = (Circle.exp (-t + -t) : ℂ) := by rw [Circle.exp_add, Circle.coe_mul]
    _ = (Circle.exp (-(2*t)) : ℂ) := by congr 2 <;> ring
    _ = _ := by
      rw [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, neg_mul, sub_eq_add_neg]

theorem realCoordinates_eval (z : MixedSpace) (i : Fin 3) (j : Fin 2) :
    ofLp (realCoordinates 3 z) (coordinateIndex 3 ⟨i, j⟩) = ![(z i).re, (z i).im] j :=
  realCoordinates_apply 3 z i j

theorem balancedCircle_rotation (t : ℝ) (z : MixedSpace) :
    let y := (exteriorSquareAction (balancedCircle t)).val *ᵥ ofLp (realCoordinates 3 z)
    y (coordinateIndex 3 ⟨2, 0⟩) = Real.cos (2*t) * (z 2).re + Real.sin (2*t) * (z 2).im ∧
    y (coordinateIndex 3 ⟨2, 1⟩) = -Real.sin (2*t) * (z 2).re + Real.cos (2*t) * (z 2).im := by
  dsimp only
  rw [exteriorSquareAction_coordinates, balancedCircle_mixed, balancedCircle_scalar]
  rw [realCoordinates_eval, realCoordinates_eval]
  change (((Real.cos (2*t) : ℂ) - (Real.sin (2*t) : ℂ) * Complex.I) * z 2).re = _ ∧
    (((Real.cos (2*t) : ℂ) - (Real.sin (2*t) : ℂ) * Complex.I) * z 2).im = _
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  constructor <;> ring

theorem halfTurn_control :
    mixedAction (balancedCircle (Real.pi / 2)) (toLp 2 ![0, 0, 1]) =
      (toLp 2 ![0, 0, -1] : MixedSpace) ∧
    exteriorSquareAction (balancedCircle (Real.pi / 2)) ≠ 1 := by
  have ha := balancedCircle_mixed (Real.pi / 2) (toLp 2 ![0, 0, 1])
  rw [balancedCircle_scalar, show 2 * (Real.pi / 2) = Real.pi by ring,
    Real.cos_pi, Real.sin_pi] at ha
  norm_num [Matrix.vecHead, Matrix.vecTail] at ha
  refine ⟨ha, ?_⟩
  intro h
  have hh := exteriorSquareAction_coordinates (balancedCircle (Real.pi / 2))
    (toLp 2 ![0, 0, 1])
  rw [h, ha] at hh
  have hz : (toLp 2 ![0, 0, 1] : MixedSpace) = toLp 2 ![0, 0, -1] := by
    apply (realCoordinates 3).injective
    apply (ofLp_injective 2)
    change (1 : Matrix (Fin 6) (Fin 6) ℝ) *ᵥ _ = _ at hh
    simpa only [Matrix.one_mulVec] using hh
  have := congrArg (fun z : MixedSpace => z 2) hz
  change (1 : ℂ) = -1 at this
  norm_num at this

theorem circle_power_unitary (α : Circle) (k : ℤ) :
    (starRingEnd ℂ) ((α : ℂ) ^ k) * (α : ℂ) ^ k = 1 := by
  have hn : ‖(α : ℂ) ^ k‖ = 1 := by rw [norm_zpow]; simp [Circle.norm_coe]
  rw [← Complex.inv_eq_conj hn, inv_mul_cancel₀ (zpow_ne_zero _ (Circle.coe_ne_zero α))]

theorem scaled_unitary {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : M ∈ Matrix.unitaryGroup (Fin n) ℂ) (α : Circle) (k : ℤ) :
    ((α : ℂ) ^ k • M).conjTranspose * ((α : ℂ) ^ k • M) = 1 := by
  rw [Matrix.conjTranspose_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [show star ((α : ℂ) ^ k) = (starRingEnd ℂ) ((α : ℂ) ^ k) from rfl]
  rw [circle_power_unitary, one_smul]
  exact Matrix.mem_unitaryGroup_iff'.mp hM

def colorMatrix (h : SU 3) (α : Circle) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks ((α : ℂ) • h.val) 0 0
      ((α : ℂ) ^ (-3 : ℤ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)))

theorem colorMatrix_mem (h : SU 3) (α : Circle) :
    colorMatrix h α ∈ Matrix.specialUnitaryGroup (Fin 4) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  let B := Matrix.fromBlocks ((α : ℂ) • h.val) 0 0
    ((α : ℂ) ^ (-3 : ℤ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
  have hu : B.conjTranspose * B = 1 := by
    simp only [B, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    have ht := scaled_unitary h.val (Matrix.specialUnitaryGroup_le_unitaryGroup h.prop) α 1
    simp only [zpow_one] at ht
    rw [ht, scaled_unitary 1 (Matrix.mem_unitaryGroup_iff'.mpr (by simp)) α (-3)]
    exact Matrix.fromBlocks_one
  constructor
  · rw [Matrix.mem_unitaryGroup_iff']
    change (Matrix.reindex finSumFinEquiv finSumFinEquiv B).conjTranspose *
      Matrix.reindex finSumFinEquiv finSumFinEquiv B = 1
    rw [Matrix.conjTranspose_reindex]
    simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
    rw [hu]
    exact Matrix.submatrix_one_equiv _
  · change (Matrix.reindex finSumFinEquiv finSumFinEquiv B).det = 1
    rw [Matrix.det_reindex_self]
    simp only [B, Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, Fintype.card_fin,
      (Matrix.mem_specialUnitaryGroup_iff.mp h.prop).2, Matrix.det_one, mul_one, pow_one]
    rw [_root_.zpow_neg]
    exact mul_inv_cancel₀ (pow_ne_zero _ (Circle.coe_ne_zero α))

def colorElement (h : SU 3) (α : Circle) : SU4 := ⟨colorMatrix h α, colorMatrix_mem h α⟩

theorem colorMatrix_entries (h : SU 3) (α : Circle) : colorMatrix h α =
    !![(α : ℂ) * h.val 0 0, (α : ℂ) * h.val 0 1, (α : ℂ) * h.val 0 2, 0;
       (α : ℂ) * h.val 1 0, (α : ℂ) * h.val 1 1, (α : ℂ) * h.val 1 2, 0;
       (α : ℂ) * h.val 2 0, (α : ℂ) * h.val 2 1, (α : ℂ) * h.val 2 2, 0;
       0, 0, 0, (α : ℂ) ^ (-3 : ℤ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> try rfl
  change (α : ℂ) ^ (-3 : ℤ) * 1 = (α : ℂ) ^ (-3 : ℤ)
  exact mul_one _

theorem color_mixedAction (h : SU 3) (α : Circle) (z : MixedSpace) :
    mixedAction (colorElement h α) z =
      (((α : ℂ) ^ (-2 : ℤ) • h.val).toEuclideanLin z) := by
  change extract ((compound (colorMatrix h α)).toEuclideanLin (embed z)) = _
  rw [colorMatrix_entries]
  ext i
  fin_cases i <;>
    simp [extract, embed, compound, lowerIndex, upperIndex, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail,
      _root_.zpow_neg, zpow_natCast] <;>
    field_simp <;> ring

theorem color_vector_action (h : SU 3) (α : Circle) (z : MixedSpace) :
    (exteriorSquareAction (colorElement h α)).val *ᵥ ofLp (realCoordinates 3 z) =
      ofLp (realCoordinates 3 (((α : ℂ) ^ (-2 : ℤ) • h.val).toEuclideanLin z)) := by
  rw [exteriorSquareAction_coordinates, color_mixedAction]

assert_pure_kernel compound_wedge
assert_pure_kernel compound_one
assert_pure_kernel compound_mul
assert_pure_kernel compound_pairing
assert_pure_kernel compound_unitary
assert_pure_kernel compound_real_structure
assert_pure_kernel embed_norm_sq
assert_pure_kernel embed_mixedAction
assert_pure_kernel compoundRealLinear
assert_pure_kernel continuous_mixedAction
assert_pure_kernel continuous_realIsometry
assert_pure_kernel mixedAction_norm
assert_pure_kernel mixedIsometry
assert_pure_kernel actionMatrix_det
assert_pure_kernel exteriorSquareAction
assert_pure_kernel continuous_exteriorSquareAction
assert_pure_kernel exteriorSquareAction_coordinates
assert_pure_kernel central_action_controls
assert_pure_kernel continuous_balancedCircle
assert_pure_kernel balancedCircle_zero
assert_pure_kernel balancedCircle_pi
assert_pure_kernel balancedCircle_mixed
assert_pure_kernel balancedCircle_rotation
assert_pure_kernel halfTurn_control
assert_pure_kernel colorMatrix_mem
assert_pure_kernel color_mixedAction
assert_pure_kernel color_vector_action

end PhysProof.SpecialUnitaryExteriorSquareAction
