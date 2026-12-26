import PhysProof.Physics.QFT.Axioms.SchwingerFamily
import PhysProof.Physics.QFT.Reconstruction.SpinMatrices
import OSReconstruction.PhysProofBridge.PointCoincidence

/-! Complex Schwinger Functions of a Tensor Family — Real Schwinger functions of a tensor family extend to complex test functions and keep positivity, growth, covariance and clustering. -/

noncomputable section

open PhysProof.OSSchwartz
open scoped SchwartzMap

namespace PhysProof.Bridge

variable {n j k : ℕ}

theorem coord_ext {x y : Configuration n} (h : ∀ i, point x i = point y i) : x = y := by
  rw [← assemble_point x, ← assemble_point y]
  exact congrArg assemble (funext h)

def toPoints (x : Configuration n) : NPointDomain 3 n :=
  fun i => WithLp.equiv 2 (Fin 4 → ℝ) (point x i)

def ofPoints (p : NPointDomain 3 n) : Configuration n :=
  assemble fun i => (WithLp.equiv 2 (Fin 4 → ℝ)).symm (p i)

theorem toPoints_ofPoints (p : NPointDomain 3 n) : toPoints (ofPoints p) = p := by
  funext i
  rw [toPoints, ofPoints, point_assemble]
  rfl

theorem ofPoints_toPoints (x : Configuration n) : ofPoints (toPoints x) = x :=
  assemble_point x

theorem toPoints_apply (x : Configuration n) (i : Fin n) (μ : Fin 4) :
    toPoints x i μ = WithLp.equiv 2 (Fin (4 * n) → ℝ) x ⟨4 * (i : ℕ) + (μ : ℕ), by omega⟩ :=
  point_coord x i μ

theorem toPoints_assemble (p : Fin n → Spacetime) (i : Fin n) :
    toPoints (assemble p) i = WithLp.equiv 2 (Fin 4 → ℝ) (p i) := by
  rw [toPoints, point_assemble]

theorem toPoints_zero_eq_time (x : Configuration n) (i : Fin n) :
    toPoints x i 0 = time (point x i) := rfl

theorem toPoints_injective : Function.Injective (toPoints (n := n)) :=
  Function.LeftInverse.injective ofPoints_toPoints

def toPointsLinear (n : ℕ) : Configuration n ≃ₗ[ℝ] NPointDomain 3 n where
  toFun := toPoints
  invFun := ofPoints
  left_inv := ofPoints_toPoints
  right_inv := toPoints_ofPoints
  map_add' x y := by
    funext i μ
    rw [Pi.add_apply, Pi.add_apply]
    exact (toPoints_apply (x + y) i μ).trans
      (congrArg₂ (· + ·) (toPoints_apply x i μ).symm (toPoints_apply y i μ).symm)
  map_smul' c x := by
    funext i μ
    rw [Pi.smul_apply, Pi.smul_apply]
    exact (toPoints_apply (c • x) i μ).trans
      (congrArg (c • ·) (toPoints_apply x i μ).symm)

def toPointsCLE (n : ℕ) : Configuration n ≃L[ℝ] NPointDomain 3 n :=
  (toPointsLinear n).toContinuousLinearEquiv

theorem toPointsCLE_apply (x : Configuration n) : toPointsCLE n x = toPoints x := rfl

theorem norm_toPoints_le (x : Configuration n) : ‖toPoints x‖ ≤ ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun μ => ?_
  exact PiLp.norm_apply_le x _

theorem norm_toPointsCLE_le : ‖(toPointsCLE n : Configuration n →L[ℝ] NPointDomain 3 n)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]
    exact norm_toPoints_le x

theorem abs_coord_le (x : Configuration n) (i : Fin (4 * n)) : ‖x i‖ ≤ ‖toPoints x‖ := by
  have h : x i = toPoints x ⟨(i : ℕ) / 4, by omega⟩ ⟨(i : ℕ) % 4, by omega⟩ := by
    refine Eq.trans ?_ (toPoints_apply x _ _).symm
    refine congrArg (WithLp.equiv 2 (Fin (4 * n) → ℝ) x) (Fin.ext ?_)
    change (i : ℕ) = 4 * ((i : ℕ) / 4) + (i : ℕ) % 4
    omega
  rw [h]
  exact (norm_le_pi_norm (toPoints x _) _).trans (norm_le_pi_norm (toPoints x) _)

theorem norm_le_toPoints (x : Configuration n) : ‖x‖ ≤ (4 * n + 1) * ‖toPoints x‖ := by
  have h0 : 0 ≤ ‖toPoints x‖ := norm_nonneg _
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine (sq_le_sq₀ (norm_nonneg x) (by positivity)).mp ?_
  rw [EuclideanSpace.norm_sq_eq]
  calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : Fin (4 * n), ‖toPoints x‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (abs_coord_le x i) 2
    _ = (4 * n) * ‖toPoints x‖ ^ 2 := by simp
    _ ≤ ((4 * n + 1) * ‖toPoints x‖) ^ 2 := by
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        nlinarith

theorem toPoints_timeReflect (x : Configuration n) :
    toPoints (timeReflectConfig n x) = timeReflectionN 3 (toPoints x) := by
  funext i μ
  rw [toPoints_apply, timeReflectConfig_coord]
  change _ = if μ = 0 then -toPoints x i 0 else toPoints x i μ
  rw [toPoints_apply, toPoints_apply]
  by_cases h : μ = 0
  · subst h
    have h4 : (4 * (i : ℕ) + ((0 : Fin 4) : ℕ)) % 4 = 0 := by simp
    rw [ite_eq_left h4, ite_eq_left rfl]
  · have hv : (μ : ℕ) ≠ 0 := fun h' => h (Fin.ext h')
    have h4 : ¬ (4 * (i : ℕ) + (μ : ℕ)) % 4 = 0 := by omega
    rw [ite_eq_right h4, ite_eq_right h]

theorem toPoints_firstPoints (x : Configuration (j + k)) :
    toPoints (firstPoints x) = splitFirst j k (toPoints x) :=
  funext fun i => congrArg (WithLp.equiv 2 (Fin 4 → ℝ)) (point_firstPoints x i)

theorem toPoints_lastPoints (x : Configuration (j + k)) :
    toPoints (lastPoints x) = splitLast j k (toPoints x) :=
  funext fun i => congrArg (WithLp.equiv 2 (Fin 4 → ℝ)) (point_lastPoints x i)

theorem toPoints_blockDisp (a : Spacetime) (i : Fin n) :
    toPoints (blockDisp n a) i = WithLp.equiv 2 (Fin 4 → ℝ) a := by
  funext μ
  rw [toPoints_apply, blockDisp_coord]
  refine congrArg (WithLp.equiv 2 (Fin 4 → ℝ) a) (Fin.ext ?_)
  change (4 * (i : ℕ) + (μ : ℕ)) % 4 = μ
  omega

theorem toPoints_sub_blockDisp (x : Configuration n) (a : Spacetime) :
    toPoints (x - blockDisp n a) = fun i => toPoints x i - WithLp.equiv 2 (Fin 4 → ℝ) a := by
  have h : toPoints (x - blockDisp n a) = toPoints x - toPoints (blockDisp n a) :=
    (toPointsLinear n).map_sub x (blockDisp n a)
  funext i
  rw [h, Pi.sub_apply, toPoints_blockDisp]

theorem toPoints_blockPerm (σ : Equiv.Perm (Fin n)) (x : Configuration n) :
    toPoints (blockPermConfig n σ x) = fun i => toPoints x (σ.symm i) := by
  funext i μ
  rw [toPoints_apply, blockPermConfig_coord, toPoints_apply]
  have hd : (⟨(4 * (i : ℕ) + (μ : ℕ)) / 4, by omega⟩ : Fin n) = i := Fin.ext (by
    change (4 * (i : ℕ) + (μ : ℕ)) / 4 = i
    omega)
  refine congrArg (WithLp.equiv 2 (Fin (4 * n) → ℝ) x) (Fin.ext ?_)
  change 4 * (σ.symm ⟨(4 * (i : ℕ) + (μ : ℕ)) / 4, _⟩ : ℕ) + (4 * (i : ℕ) + (μ : ℕ)) % 4 =
    4 * (σ.symm i : ℕ) + (μ : ℕ)
  rw [hd]
  omega

theorem toPoints_rotate (R : Rotation) (x : Configuration n) :
    toPoints (assemble fun i => rotate R (point x i)) =
      fun i => (R : Matrix (Fin 4) (Fin 4) ℝ).mulVec (toPoints x i) := by
  funext i
  rw [toPoints_assemble]
  rfl

theorem point_eq_iff (x : Configuration n) (i i' : Fin n) :
    point x i = point x i' ↔ toPoints x i = toPoints x i' :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).injective.eq_iff.symm

def realPart (n : ℕ) : SchwartzNPoint 3 n →L[ℝ] Test n :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (toPointsCLE n)).comp
    (SchwartzMap.postcompCLM Complex.reCLM)

def imagPart (n : ℕ) : SchwartzNPoint 3 n →L[ℝ] Test n :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (toPointsCLE n)).comp
    (SchwartzMap.postcompCLM Complex.imCLM)

theorem realPart_apply (F : SchwartzNPoint 3 n) (x : Configuration n) :
    realPart n F x = (F (toPoints x)).re := rfl

theorem imagPart_apply (F : SchwartzNPoint 3 n) (x : Configuration n) :
    imagPart n F x = (F (toPoints x)).im := rfl

theorem norm_iteratedFDeriv_part_le (L : ℂ →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) (F : SchwartzNPoint 3 n)
    (l : ℕ) (x : Configuration n) :
    ‖iteratedFDeriv ℝ l (fun y : Configuration n => L (F (toPoints y))) x‖ ≤
      ‖iteratedFDeriv ℝ l F (toPoints x)‖ := by
  have hF : ContDiff ℝ l F := F.smooth l
  have hFx : ContDiff ℝ l fun y : Configuration n => F (toPoints y) :=
    hF.comp (toPointsCLE n).contDiff
  have h1 := L.norm_iteratedFDeriv_comp_left (hFx.contDiffAt (x := x)) (n := l) le_rfl
  have h2 := (toPointsCLE n : Configuration n →L[ℝ] NPointDomain 3 n).iteratedFDeriv_comp_right
    hF x (i := l) le_rfl
  have h3 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ l F (toPoints x))
    fun _ : Fin l => (toPointsCLE n : Configuration n →L[ℝ] NPointDomain 3 n)
  rw [Finset.prod_const] at h3
  have h4 : ‖iteratedFDeriv ℝ l (fun y : Configuration n => F (toPoints y)) x‖ ≤
      ‖iteratedFDeriv ℝ l F (toPoints x)‖ :=
    ((congrArg norm h2).trans_le h3).trans
      (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) norm_toPointsCLE_le))
  calc _ ≤ ‖L‖ * ‖iteratedFDeriv ℝ l (fun y : Configuration n => F (toPoints y)) x‖ := h1
    _ ≤ 1 * ‖iteratedFDeriv ℝ l (fun y : Configuration n => F (toPoints y)) x‖ :=
        mul_le_mul_of_nonneg_right hL (norm_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact h4

theorem norm_iteratedFDeriv_realPart_le (F : SchwartzNPoint 3 n) (l : ℕ) (x : Configuration n) :
    ‖iteratedFDeriv ℝ l (realPart n F) x‖ ≤ ‖iteratedFDeriv ℝ l F (toPoints x)‖ :=
  norm_iteratedFDeriv_part_le Complex.reCLM Complex.reCLM_norm.le F l x

theorem norm_iteratedFDeriv_imagPart_le (F : SchwartzNPoint 3 n) (l : ℕ) (x : Configuration n) :
    ‖iteratedFDeriv ℝ l (imagPart n F) x‖ ≤ ‖iteratedFDeriv ℝ l F (toPoints x)‖ :=
  norm_iteratedFDeriv_part_le Complex.imCLM Complex.imCLM_norm.le F l x

theorem toPoints_mem_coincidence {x : Configuration n}
    (h : ∃ i j : Fin n, i ≠ j ∧ point x i = point x j) : toPoints x ∈ CoincidenceLocus 3 n := by
  obtain ⟨i, j, hij, h⟩ := h
  exact ⟨i, j, hij, (point_eq_iff x i j).mp h⟩

theorem vanishes_realPart {F : SchwartzNPoint 3 n} (hF : VanishesToInfiniteOrderOnCoincidence F) :
    VanishesAtCoincidence (realPart n F) := by
  intro x hx l
  refine norm_le_zero_iff.mp ((norm_iteratedFDeriv_realPart_le F l x).trans ?_)
  rw [hF l _ (toPoints_mem_coincidence hx), norm_zero]

theorem vanishes_imagPart {F : SchwartzNPoint 3 n} (hF : VanishesToInfiniteOrderOnCoincidence F) :
    VanishesAtCoincidence (imagPart n F) := by
  intro x hx l
  refine norm_le_zero_iff.mp ((norm_iteratedFDeriv_imagPart_le F l x).trans ?_)
  rw [hF l _ (toPoints_mem_coincidence hx), norm_zero]

theorem schwartzSize_le_of_deriv_le {f : Test n} {F : SchwartzNPoint 3 n}
    (h : ∀ l x, ‖iteratedFDeriv ℝ l f x‖ ≤ ‖iteratedFDeriv ℝ l F (toPoints x)‖) (s : ℕ) :
    schwartzSize (n * s) f ≤
      (4 * n + 1 : ℝ) ^ (n * s) * OSReconstruction.osArityLinearSchwartzSeminorm 3 n s F := by
  have hM : (1 : ℝ) ≤ 4 * n + 1 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hM0 : (0 : ℝ) ≤ 4 * n + 1 := zero_le_one.trans hM
  have hp : 0 ≤ OSReconstruction.osArityLinearSchwartzSeminorm 3 n s F := apply_nonneg _ _
  refine Seminorm.finset_sup_apply_le (mul_nonneg (pow_nonneg hM0 _) hp) fun m hm => ?_
  obtain ⟨hm1, hm2⟩ := Prod.mk_le_mk.mp (Finset.mem_Iic.mp hm)
  refine SchwartzMap.seminorm_le_bound ℝ m.1 m.2 f (mul_nonneg (pow_nonneg hM0 _) hp) fun x => ?_
  have h1 : ‖toPoints x‖ ^ m.1 * ‖iteratedFDeriv ℝ m.2 F (toPoints x)‖ ≤
      OSReconstruction.osArityLinearSchwartzSeminorm 3 n s F := by
    refine (SchwartzMap.le_seminorm ℝ m.1 m.2 F (toPoints x)).trans ?_
    exact Finset.le_sup (f := schwartzSeminormFamily ℝ (NPointDomain 3 n) ℂ) hm F
  calc ‖x‖ ^ m.1 * ‖iteratedFDeriv ℝ m.2 f x‖
      ≤ ((4 * n + 1) * ‖toPoints x‖) ^ m.1 * ‖iteratedFDeriv ℝ m.2 F (toPoints x)‖ :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg x) (norm_le_toPoints x) _) (h _ x)
          (norm_nonneg _) (by positivity)
    _ = (4 * n + 1) ^ m.1 *
        (‖toPoints x‖ ^ m.1 * ‖iteratedFDeriv ℝ m.2 F (toPoints x)‖) := by
        rw [mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul (pow_le_pow_right₀ hM hm1) h1 (by positivity) (pow_nonneg hM0 _)

theorem weight_pow_le (n s : ℕ) :
    (4 * n + 1 : ℝ) ^ (n * s) ≤ ((5 * Real.exp 1) ^ s) ^ n * (n.factorial : ℝ) ^ s := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have h2 : (n : ℝ) ^ n ≤ Real.exp 1 ^ n * n.factorial := by
    have h := Real.pow_div_factorial_le_exp (x := (n : ℝ)) (Nat.cast_nonneg n) n
    rw [div_le_iff₀ hf] at h
    rwa [← Real.exp_natCast_mul, mul_one]
  have h3 : (4 * n + 1 : ℝ) ^ n ≤ (5 * Real.exp 1) ^ n * n.factorial :=
    calc (4 * n + 1 : ℝ) ^ n ≤ (5 * n) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
      _ = 5 ^ n * (n : ℝ) ^ n := mul_pow _ _ _
      _ ≤ 5 ^ n * (Real.exp 1 ^ n * n.factorial) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by rw [mul_pow, mul_assoc]
  calc (4 * n + 1 : ℝ) ^ (n * s) = ((4 * n + 1 : ℝ) ^ n) ^ s := pow_mul _ _ _
    _ ≤ ((5 * Real.exp 1) ^ n * n.factorial) ^ s := pow_le_pow_left₀ (by positivity) h3 s
    _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm n s]

end PhysProof.Bridge

end

noncomputable section

open PhysProof.OSSchwartz
open scoped SchwartzMap

namespace PhysProof.Bridge

variable {n j k : ℕ}

theorem complex_eq_re_add (z : ℂ) : ((z.re : ℝ) : ℂ) + ((z.im : ℝ) : ℂ) * Complex.I = z :=
  Complex.re_add_im z

def extendFunctional (L : Functional n) (F : SchwartzNPoint 3 n) : ℂ :=
  ((L (realPart n F) : ℝ) : ℂ) + ((L (imagPart n F) : ℝ) : ℂ) * Complex.I

theorem extendFunctional_re (L : Functional n) (F : SchwartzNPoint 3 n) :
    (extendFunctional L F).re = L (realPart n F) := by
  simp [extendFunctional]

theorem extendFunctional_im (L : Functional n) (F : SchwartzNPoint 3 n) :
    (extendFunctional L F).im = L (imagPart n F) := by
  simp [extendFunctional]

theorem continuous_extendFunctional (L : Functional n) : Continuous (extendFunctional L) :=
  (Complex.continuous_ofReal.comp (L.continuous.comp (realPart n).continuous)).add
    ((Complex.continuous_ofReal.comp (L.continuous.comp (imagPart n).continuous)).mul
      continuous_const)

theorem extendFunctional_add (L : Functional n) (F G : SchwartzNPoint 3 n) :
    extendFunctional L (F + G) = extendFunctional L F + extendFunctional L G := by
  simp only [extendFunctional, map_add, Complex.ofReal_add]
  ring

theorem realPart_smul (c : ℂ) (F : SchwartzNPoint 3 n) :
    realPart n (c • F) = c.re • realPart n F - c.im • imagPart n F := by
  ext x
  exact Complex.mul_re c (F (toPoints x))

theorem imagPart_smul (c : ℂ) (F : SchwartzNPoint 3 n) :
    imagPart n (c • F) = c.re • imagPart n F + c.im • realPart n F := by
  ext x
  exact Complex.mul_im c (F (toPoints x))

theorem extendFunctional_smul (L : Functional n) (c : ℂ) (F : SchwartzNPoint 3 n) :
    extendFunctional L (c • F) = c * extendFunctional L F := by
  apply Complex.ext
  · rw [extendFunctional_re, realPart_smul, Complex.mul_re, extendFunctional_re,
      extendFunctional_im,
      map_sub, map_smul, map_smul]
    rfl
  · rw [extendFunctional_im, imagPart_smul, Complex.mul_im, extendFunctional_re,
      extendFunctional_im,
      map_add, map_smul, map_smul]
    rfl

theorem extendFunctional_functional_add (L L' : Functional n) (F : SchwartzNPoint 3 n) :
    extendFunctional (L + L') F = extendFunctional L F + extendFunctional L' F := by
  simp only [extendFunctional, add_apply, Complex.ofReal_add]
  ring

theorem extendFunctional_functional_smul (c : ℝ) (L : Functional n) (F : SchwartzNPoint 3 n) :
    extendFunctional (c • L) F = c * extendFunctional L F := by
  simp only [extendFunctional, smul_apply, smul_eq_mul, Complex.ofReal_mul]
  ring

theorem extendFunctional_conj (L : Functional n) (F : SchwartzNPoint 3 n) :
    extendFunctional L F.conj = starRingEnd ℂ (extendFunctional L F) := by
  have h1 : realPart n F.conj = realPart n F := rfl
  have h2 : imagPart n F.conj = -imagPart n F := by
    ext x
    rfl
  apply Complex.ext
  · rw [extendFunctional_re, Complex.conj_re, extendFunctional_re, h1]
  · rw [extendFunctional_im, Complex.conj_im, extendFunctional_im, h2, map_neg]

theorem norm_extendFunctional_le (L : Functional n) (F : SchwartzNPoint 3 n) :
    ‖extendFunctional L F‖ ≤ |L (realPart n F)| + |L (imagPart n F)| := by
  rw [← extendFunctional_re, ← extendFunctional_im]
  exact Complex.norm_le_abs_re_add_abs_im _

theorem extendFunctional_transfer {L L' : Functional n} (τ : Configuration n → Configuration n)
    (h : ∀ f g : Test n, VanishesAtCoincidence f → (∀ x, g x = f (τ x)) → L g = L' f)
    {F G : SchwartzNPoint 3 n} (hF : VanishesToInfiniteOrderOnCoincidence F)
    (hG : ∀ x, G (toPoints x) = F (toPoints (τ x))) :
    extendFunctional L G = extendFunctional L' F := by
  have h1 : L (realPart n G) = L' (realPart n F) :=
    h _ _ (vanishes_realPart hF) fun x => congrArg Complex.re (hG x)
  have h2 : L (imagPart n G) = L' (imagPart n F) :=
    h _ _ (vanishes_imagPart hF) fun x => congrArg Complex.im (hG x)
  rw [extendFunctional, extendFunctional, h1, h2]

def reflectedProduct (f : Test j) (g : Test k) : Test (j + k) :=
  (exists_reflectedProduct f g).choose

theorem isReflectedProduct (f : Test j) (g : Test k) :
    IsReflectedProduct f g (reflectedProduct f g) :=
  (exists_reflectedProduct f g).choose_spec

theorem reflectedProduct_apply (f : Test j) (g : Test k) (x : Configuration (j + k)) :
    reflectedProduct f g x = f (timeReflectConfig j (firstPoints x)) * g (lastPoints x) :=
  isReflectedProduct f g x

theorem realPart_osConj (F : SchwartzNPoint 3 n) :
    realPart n F.osConj = timeReflect (realPart n F) := by
  ext x
  rw [timeReflect_apply, realPart_apply, realPart_apply, toPoints_timeReflect]
  rfl

theorem imagPart_osConj (F : SchwartzNPoint 3 n) :
    imagPart n F.osConj = -timeReflect (imagPart n F) := by
  ext x
  change _ = -(timeReflect (imagPart n F) x)
  rw [timeReflect_apply, imagPart_apply, imagPart_apply, toPoints_timeReflect]
  rfl

theorem osConj_split (F : SchwartzNPoint 3 j)
    (x : Configuration (j + k)) :
    F.osConj (splitFirst j k (toPoints x)) =
      starRingEnd ℂ (F (toPoints (timeReflectConfig j (firstPoints x)))) := by
  rw [toPoints_timeReflect, toPoints_firstPoints]
  rfl

theorem realPart_of_product {F : SchwartzNPoint 3 j} {G : SchwartzNPoint 3 k}
    {H : SchwartzNPoint 3 (j + k)}
    (hH : ∀ x, H x = F.osConj (splitFirst j k x) * G (splitLast j k x)) :
    realPart (j + k) H = reflectedProduct (realPart j F) (realPart k G) +
      reflectedProduct (imagPart j F) (imagPart k G) := by
  ext x
  change _ = reflectedProduct _ _ x + reflectedProduct _ _ x
  rw [reflectedProduct_apply, reflectedProduct_apply, realPart_apply, hH, osConj_split F,
    ← toPoints_lastPoints, realPart_apply, realPart_apply, imagPart_apply, imagPart_apply,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem imagPart_of_product {F : SchwartzNPoint 3 j} {G : SchwartzNPoint 3 k}
    {H : SchwartzNPoint 3 (j + k)}
    (hH : ∀ x, H x = F.osConj (splitFirst j k x) * G (splitLast j k x)) :
    imagPart (j + k) H = reflectedProduct (realPart j F) (imagPart k G) -
      reflectedProduct (imagPart j F) (realPart k G) := by
  ext x
  change _ = reflectedProduct _ _ x - reflectedProduct _ _ x
  rw [reflectedProduct_apply, reflectedProduct_apply, imagPart_apply, hH, osConj_split F,
    ← toPoints_lastPoints, realPart_apply, realPart_apply, imagPart_apply, imagPart_apply,
    Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

theorem positiveTimeOrdered_of_part {F : SchwartzNPoint 3 n}
    (hF : tsupport (F : NPointDomain 3 n → ℂ) ⊆ OrderedPositiveTimeRegion 3 n) {f : Test n}
    (hf : ∀ x, F (toPoints x) = 0 → f x = 0) : PositiveTimeOrdered f := by
  have hmem : ∀ x, f x ≠ 0 → toPoints x ∈ OrderedPositiveTimeRegion 3 n := fun x hx =>
    hF (subset_tsupport _ fun h => hx (hf x h))
  refine ⟨fun x ⟨i, hi⟩ => ?_, fun x hx i i' hii => ((hmem x hx) i).2 i' hii⟩
  by_contra hx
  have h : 0 < time (point x i) := ((hmem x hx) i).1
  rw [time_point] at h
  exact absurd h (not_lt.mpr hi)

theorem positiveTimeOrdered_realPart {F : SchwartzNPoint 3 n}
    (hF : tsupport (F : NPointDomain 3 n → ℂ) ⊆ OrderedPositiveTimeRegion 3 n) :
    PositiveTimeOrdered (realPart n F) :=
  positiveTimeOrdered_of_part hF fun _ h => congrArg Complex.re h

theorem positiveTimeOrdered_imagPart {F : SchwartzNPoint 3 n}
    (hF : tsupport (F : NPointDomain 3 n → ℂ) ⊆ OrderedPositiveTimeRegion 3 n) :
    PositiveTimeOrdered (imagPart n F) :=
  positiveTimeOrdered_of_part hF fun _ h => congrArg Complex.im h

def reflectionCLE (n : ℕ) : NPointDomain 3 n ≃L[ℝ] NPointDomain 3 n :=
  ((toPointsCLE n).symm.trans (timeReflectCLE n)).trans (toPointsCLE n)

theorem reflectionCLE_apply (p : NPointDomain 3 n) :
    reflectionCLE n p = timeReflectionN 3 p := by
  change toPoints (timeReflectConfig n (ofPoints p)) = _
  rw [toPoints_timeReflect, toPoints_ofPoints]

theorem reflection_mem_coincidence {p : NPointDomain 3 n} (hp : p ∈ CoincidenceLocus 3 n) :
    timeReflectionN 3 p ∈ CoincidenceLocus 3 n := by
  obtain ⟨i, j, hij, h⟩ := hp
  exact ⟨i, j, hij, congrArg (timeReflection 3) h⟩

theorem vanishes_osConj {F : SchwartzNPoint 3 n} (hF : VanishesToInfiniteOrderOnCoincidence F) :
    VanishesToInfiniteOrderOnCoincidence F.osConj := by
  intro l p hp
  have he : ((F.osConj : SchwartzNPoint 3 n) : NPointDomain 3 n → ℂ) =
      Complex.conjLIE ∘ ((F : NPointDomain 3 n → ℂ) ∘ reflectionCLE n) := by
    funext q
    rw [Function.comp_apply, Function.comp_apply, reflectionCLE_apply]
    rfl
  have h1 := Complex.conjLIE.norm_iteratedFDeriv_comp_left (𝕜 := ℝ)
    ((F : NPointDomain 3 n → ℂ) ∘ reflectionCLE n) p l
  have h2 := (reflectionCLE n : NPointDomain 3 n →L[ℝ] NPointDomain 3 n).iteratedFDeriv_comp_right
    (F.smooth l) p (i := l) le_rfl
  have h3 : iteratedFDeriv ℝ l F (reflectionCLE n p) = 0 := by
    rw [reflectionCLE_apply]
    exact hF l _ (reflection_mem_coincidence hp)
  rw [he, ← norm_eq_zero, h1, norm_eq_zero]
  refine h2.trans ?_
  change (iteratedFDeriv ℝ l F (reflectionCLE n p)).compContinuousLinearMap _ = 0
  rw [h3]
  rfl

end PhysProof.Bridge

end

noncomputable section

open PhysProof.OSSchwartz
open scoped SchwartzMap

namespace PhysProof.Bridge

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n j k : ℕ}

def wordWick (T : TensorType ι) (α : Fin n → ι) : ℂ := ∏ i, T.wick (α i)

theorem norm_wick (T : TensorType ι) (i : ι) : ‖T.wick i‖ = 1 := by
  rw [TensorType.wick]; split_ifs <;> simp

theorem norm_wordWick (T : TensorType ι) (α : Fin n → ι) : ‖wordWick T α‖ = 1 := by
  rw [wordWick, norm_prod]
  exact Finset.prod_eq_one fun i _ => norm_wick T (α i)

theorem wordWick_mul_conj (T : TensorType ι) (α : Fin n → ι) :
    wordWick T α * starRingEnd ℂ (wordWick T α) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_wordWick]
  simp

theorem wordWick_ne_zero (T : TensorType ι) (α : Fin n → ι) : wordWick T α ≠ 0 :=
  left_ne_zero_of_mul_eq_one (wordWick_mul_conj T α)

theorem conj_wordWick_eq_inv (T : TensorType ι) (α : Fin n → ι) :
    starRingEnd ℂ (wordWick T α) = (wordWick T α)⁻¹ :=
  eq_inv_of_mul_eq_one_right (wordWick_mul_conj T α)

theorem conj_wordWick (T : TensorType ι) (α : Fin n → ι) :
    starRingEnd ℂ (wordWick T α) = (T.wordSign α : ℂ) * wordWick T α := by
  rw [wordWick, map_prod, TensorType.wordSign, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => Spin.conj_wick T (α i)

theorem wordWick_append (T : TensorType ι) (α : Fin j → ι) (β : Fin k → ι) :
    wordWick T (Fin.append α β) = wordWick T α * wordWick T β := by
  rw [wordWick, Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rfl

theorem wordWick_perm (T : TensorType ι) (σ : Equiv.Perm (Fin n)) (α : Fin n → ι) :
    wordWick T (fun i => α (σ i)) = wordWick T α :=
  Equiv.prod_comp σ fun i => T.wick (α i)

def cS (T : TensorType ι) (S : Family ι) (n : ℕ) (α : Fin n → ι)
    (f : ZeroDiagonalSchwartz 3 n) : ℂ :=
  starRingEnd ℂ (wordWick T α) * extendFunctional (S n α) f.1

theorem wordWick_mul_cS (T : TensorType ι) (S : Family ι) (α : Fin n → ι)
    (f : ZeroDiagonalSchwartz 3 n) :
    wordWick T α * cS T S n α f = extendFunctional (S n α) f.1 := by
  rw [cS, ← mul_assoc, wordWick_mul_conj, one_mul]

theorem family_eq_wordWick_mul_cS (T : TensorType ι) (S : Family ι) (α : Fin n → ι) (f : Test n)
    (F : ZeroDiagonalSchwartz 3 n) (h : ∀ x, F.1 (toPoints x) = f x) :
    ((S n α f : ℝ) : ℂ) = (∏ i, T.wick (α i)) * cS T S n α F := by
  have h1 : realPart n F.1 = f := by
    ext x
    rw [realPart_apply, h, Complex.ofReal_re]
  have h2 : imagPart n F.1 = 0 := by
    ext x
    rw [imagPart_apply, h, Complex.ofReal_im]
    rfl
  rw [← wordWick, wordWick_mul_cS, extendFunctional, h1, h2, map_zero, Complex.ofReal_zero,
    zero_mul, add_zero]

theorem cS_continuous (T : TensorType ι) (S : Family ι) (α : Fin n → ι) :
    Continuous (cS T S n α) :=
  continuous_const.mul ((continuous_extendFunctional (S n α)).comp continuous_subtypeVal)

theorem cS_linear (T : TensorType ι) (S : Family ι) (α : Fin n → ι) :
    IsLinearMap ℂ (cS T S n α) where
  map_add f g := by
    change _ * extendFunctional _ (f.1 + g.1) = _
    rw [extendFunctional_add, mul_add]
    rfl
  map_smul c f := by
    change _ * extendFunctional _ (c • f.1) = c * _
    rw [extendFunctional_smul, cS]
    ring

variable {T : TensorType ι} {S : Family ι}

theorem cS_normalized (h : FamilyOSAxioms T S) (α : Fin 0 → ι) (f : ZeroDiagonalSchwartz 3 0) :
    cS T S 0 α f = f.1 0 := by
  have h0 : toPoints (0 : Configuration 0) = 0 := Subsingleton.elim _ _
  rw [cS, wordWick, Fin.prod_univ_zero, map_one, one_mul, extendFunctional, h.normalized,
    h.normalized, realPart_apply, imagPart_apply, h0]
  exact Complex.re_add_im _

theorem cS_growth (h : FamilyOSAxioms T S) :
    ∃ (s : ℕ) (a b c : ℝ), 0 < a ∧ 0 < b ∧ ∀ (n : ℕ) (α : Fin n → ι)
      (f : ZeroDiagonalSchwartz 3 n), ‖cS T S n α f‖ ≤ a * b ^ n * (n.factorial : ℝ) ^ c *
        OSReconstruction.osArityLinearSchwartzSeminorm 3 n s f.1 := by
  obtain ⟨r, a, b, hb⟩ := h.linear_growth
  refine ⟨r, 2 * |a| + 1, (5 * Real.exp 1) ^ r, ((b + r : ℕ) : ℝ), by positivity, by positivity,
    fun n α f => ?_⟩
  have hp : 0 ≤ OSReconstruction.osArityLinearSchwartzSeminorm 3 n r f.1 := apply_nonneg _ _
  have hf : (0 : ℝ) ≤ n.factorial := Nat.cast_nonneg _
  have key : ∀ g : Test n, VanishesAtCoincidence g →
      (∀ l x, ‖iteratedFDeriv ℝ l g x‖ ≤ ‖iteratedFDeriv ℝ l f.1 (toPoints x)‖) →
        |S n α g| ≤ |a| * (n.factorial : ℝ) ^ b * (((5 * Real.exp 1) ^ r) ^ n *
          (n.factorial : ℝ) ^ r * OSReconstruction.osArityLinearSchwartzSeminorm 3 n r f.1) := by
    intro g hg hd
    have h1 := (schwartzSize_le_of_deriv_le hd r).trans
      (mul_le_mul_of_nonneg_right (weight_pow_le n r) hp)
    refine (hb n α g hg).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self a) (pow_nonneg hf b)) h1
      (schwartzSize_nonneg _ _) (by positivity)
  have h1 := key _ (vanishes_realPart f.2) (norm_iteratedFDeriv_realPart_le f.1)
  have h2 := key _ (vanishes_imagPart f.2) (norm_iteratedFDeriv_imagPart_le f.1)
  have hR : 0 ≤ ((5 * Real.exp 1) ^ r) ^ n * (n.factorial : ℝ) ^ (b + r) *
      OSReconstruction.osArityLinearSchwartzSeminorm 3 n r f.1 := by positivity
  rw [Real.rpow_natCast]
  calc ‖cS T S n α f‖ = ‖extendFunctional (S n α) f.1‖ := by
        rw [cS, norm_mul, Complex.norm_conj, norm_wordWick, one_mul]
    _ ≤ _ := (norm_extendFunctional_le _ _).trans (add_le_add h1 h2)
    _ = 2 * |a| * (((5 * Real.exp 1) ^ r) ^ n * (n.factorial : ℝ) ^ (b + r) *
        OSReconstruction.osArityLinearSchwartzSeminorm 3 n r f.1) := by ring
    _ ≤ (2 * |a| + 1) * (((5 * Real.exp 1) ^ r) ^ n * (n.factorial : ℝ) ^ (b + r) *
        OSReconstruction.osArityLinearSchwartzSeminorm 3 n r f.1) :=
        mul_le_mul_of_nonneg_right (by linarith) hR
    _ = _ := by ring

theorem cS_translation (h : FamilyOSAxioms T S) (α : Fin n → ι) (a : SpacetimeDim 3)
    (f g : ZeroDiagonalSchwartz 3 n) (hg : ∀ x, g.1 x = f.1 (fun i => x i + a)) :
    cS T S n α f = cS T S n α g := by
  rw [cS, cS]
  refine congrArg _ (extendFunctional_transfer
    (fun x => x - blockDisp n ((WithLp.equiv 2 (Fin 4 → ℝ)).symm (-a))) ?_ f.2 ?_).symm
  · intro u v hu hv
    rw [← h.translation_invariant n α ((WithLp.equiv 2 (Fin 4 → ℝ)).symm (-a)) u hu]
    exact congrArg _ (DFunLike.ext _ _ hv)
  · intro x
    rw [hg, toPoints_sub_blockDisp, Equiv.apply_symm_apply]
    simp only [sub_neg_eq_add]

theorem cS_permutation (h : FamilyOSAxioms T S) (σ : Equiv.Perm (Fin n)) (α : Fin n → ι)
    (f g : ZeroDiagonalSchwartz 3 n) (hg : ∀ x, g.1 x = f.1 (fun i => x (σ i))) :
    cS T S n (fun i => α (σ i)) f = cS T S n α g := by
  rw [cS, cS, wordWick_perm]
  refine congrArg _ (extendFunctional_transfer (blockPermConfig n σ.symm) ?_ f.2 ?_).symm
  · intro u v hu hv
    have h1 := h.permutation_invariant n σ.symm α u hu
    rw [Equiv.symm_symm] at h1
    rw [← h1]
    exact congrArg _ (DFunLike.ext _ _ hv)
  · intro x
    rw [hg, toPoints_blockPerm, Equiv.symm_symm]

def timeReflectionRotation : Rotation :=
  ⟨Matrix.diagonal fun μ => if μ = 0 then -1 else 1, by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one]
    congr 1
    funext μ
    split_ifs <;> simp⟩

omit [Fintype ι] in
theorem prod_diagonal (d : ι → ℝ) (α β : Fin n → ι) :
    ∏ i, Matrix.diagonal d (α i) (β i) = if α = β then ∏ i, d (α i) else 0 := by
  by_cases h : α = β
  · subst h
    simp
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.diagonal_apply_ne _ hi)

theorem family_timeReflect (h : FamilyOSAxioms T S) (α : Fin n → ι) (f : Test n)
    (hf : VanishesAtCoincidence f) : S n α (timeReflect f) = T.wordSign α * S n α f := by
  have hR : (timeReflectionRotation : Matrix (Fin 4) (Fin 4) ℝ) =
      Matrix.diagonal fun μ => if μ = 0 then -1 else 1 := rfl
  have h1 := h.rotation_covariant n timeReflectionRotation α f (timeReflect f) hf fun x => by
    rw [timeReflect_apply]
    refine congrArg f (toPoints_injective ?_)
    rw [toPoints_timeReflect, toPoints_rotate]
    funext i μ
    rw [hR, timeReflectionN, timeReflection, Matrix.mulVec_diagonal, Matrix.mulVec_diagonal]
    by_cases hμ : μ = 0
    · subst hμ
      simp
    · simp [hμ]
  rw [h1, T.rep_timeReflection timeReflectionRotation hR]
  simp only [prod_diagonal, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rfl

theorem cS_reality (h : FamilyOSAxioms T S) (α : Fin n → ι) (f g : ZeroDiagonalSchwartz 3 n)
    (hg : ∀ x, g.1 x = starRingEnd ℂ (f.1 (timeReflectionN 3 x))) :
    starRingEnd ℂ (cS T S n α f) = cS T S n α g := by
  have hgf : g.1 = (f.1 : SchwartzNPoint 3 n).osConj := by
    ext x
    exact hg x
  have hre : S n α (realPart n g.1) = T.wordSign α * S n α (realPart n f.1) := by
    rw [hgf, realPart_osConj, family_timeReflect h α _ (vanishes_realPart f.2)]
  have him : S n α (imagPart n g.1) = -(T.wordSign α * S n α (imagPart n f.1)) := by
    rw [hgf, imagPart_osConj, map_neg, family_timeReflect h α _ (vanishes_imagPart f.2)]
  have hE : extendFunctional (S n α) g.1 =
      (T.wordSign α : ℂ) * starRingEnd ℂ (extendFunctional (S n α) f.1) := by
    rw [extendFunctional, extendFunctional, hre, him, map_add, map_mul, Complex.conj_ofReal,
      Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  have hs : (T.wordSign α : ℂ) * starRingEnd ℂ (wordWick T α) = wordWick T α := by
    have h1 := congrArg (starRingEnd ℂ) (conj_wordWick T α)
    rw [Complex.conj_conj, map_mul, Complex.conj_ofReal] at h1
    exact h1.symm
  rw [cS, cS, map_mul, Complex.conj_conj, hE, ← mul_assoc, mul_comm (starRingEnd ℂ (wordWick T α)),
    hs]

def complexRep (T : TensorType ι) : Rotation →* Matrix ι ι ℂ where
  toFun R := Matrix.of fun i i' => (T.wick i)⁻¹ * (T.rep R i i' : ℂ) * T.wick i'
  map_one' := by
    ext i i'
    rw [Matrix.of_apply, map_one, Matrix.one_apply, Matrix.one_apply]
    by_cases h : i = i'
    · subst h
      simp [Spin.wick_ne_zero T i]
    · simp [h]
  map_mul' R R' := by
    ext i i'
    rw [Matrix.of_apply, map_mul, Matrix.mul_apply, Matrix.mul_apply, Complex.ofReal_sum,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.of_apply, Matrix.of_apply, Complex.ofReal_mul]
    linear_combination (-(T.wick i)⁻¹ * (T.rep R i l : ℂ) * (T.rep R' l i' : ℂ) * T.wick i') *
      mul_inv_cancel₀ (Spin.wick_ne_zero T l)

theorem complexRep_apply (T : TensorType ι) (R : Rotation) (i i' : ι) :
    complexRep T R i i' = (T.wick i)⁻¹ * (T.rep R i i' : ℂ) * T.wick i' := rfl

theorem complexRep_eq_lorentzRep (T : TensorType ι) (R : Rotation) :
    complexRep T R = Spin.lorentzRep T (Spin.wickMatrix *
      Spin.complexify (R : Matrix (Fin 4) (Fin 4) ℝ) * Spin.wickMatrix⁻¹) := by
  ext i i'
  exact (Spin.lorentzRep_rotation T R i i').symm

theorem prod_complexRep (T : TensorType ι) (R : Rotation) (α β : Fin n → ι) :
    ∏ i, complexRep T R (α i) (β i) =
      (wordWick T α)⁻¹ * ((∏ i, T.rep R (α i) (β i) : ℝ) : ℂ) * wordWick T β := by
  simp only [complexRep_apply, Finset.prod_mul_distrib, Finset.prod_inv_distrib,
    Complex.ofReal_prod]
  rfl

theorem cS_rotation (h : FamilyOSAxioms T S) (R : Rotation) (α : Fin n → ι)
    (f g : ZeroDiagonalSchwartz 3 n)
    (hg : ∀ x, g.1 (fun i => (R : Matrix (Fin 4) (Fin 4) ℝ).mulVec (x i)) = f.1 x) :
    cS T S n α g =
      ∑ β : Fin n → ι, (∏ i, complexRep T R (α i) (β i)) * cS T S n β f := by
  have hx : ∀ x : Configuration n,
      g.1 (toPoints (assemble fun i => rotate R (point x i))) = f.1 (toPoints x) := fun x => by
    rw [toPoints_rotate]
    exact hg _
  have h1 := h.rotation_covariant n R α _ (realPart n g.1) (vanishes_realPart f.2)
    fun x => congrArg Complex.re (hx x)
  have h2 := h.rotation_covariant n R α _ (imagPart n g.1) (vanishes_imagPart f.2)
    fun x => congrArg Complex.im (hx x)
  rw [cS, extendFunctional, h1, h2, Complex.ofReal_sum, Complex.ofReal_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [prod_complexRep, mul_assoc _ (wordWick T β), wordWick_mul_cS, conj_wordWick_eq_inv,
    extendFunctional, Complex.ofReal_mul, Complex.ofReal_mul]
  ring

theorem extendFunctional_re_of_product {L : Functional (j + k)} {F : SchwartzNPoint 3 j}
    {G : SchwartzNPoint 3 k} {H : SchwartzNPoint 3 (j + k)}
    (hH : ∀ x, H x = F.osConj (splitFirst j k x) * G (splitLast j k x)) :
    (extendFunctional L H).re = L (reflectedProduct (realPart j F) (realPart k G)) +
      L (reflectedProduct (imagPart j F) (imagPart k G)) := by
  rw [extendFunctional_re, realPart_of_product hH, map_add]

theorem cS_append_osConj (α : Fin j → ι) (β : Fin k → ι) (F : SchwartzNPoint 3 j)
    (G : SchwartzNPoint 3 k)
    (hF : tsupport (F : NPointDomain 3 j → ℂ) ⊆ OrderedPositiveTimeRegion 3 j)
    (hG : tsupport (G : NPointDomain 3 k → ℂ) ⊆ OrderedPositiveTimeRegion 3 k) :
    cS T S (j + k) (Fin.append α β) (ZeroDiagonalSchwartz.ofClassical (F.osConjTensorProduct G)) =
      T.wordSign α * extendFunctional (S (j + k) (Fin.append α β))
        ((starRingEnd ℂ (wordWick T α) • F).osConjTensorProduct
          (starRingEnd ℂ (wordWick T β) • G)) := by
  have hE : (starRingEnd ℂ (wordWick T α) • F).osConjTensorProduct
      (starRingEnd ℂ (wordWick T β) • G) =
        (wordWick T α * starRingEnd ℂ (wordWick T β)) • F.osConjTensorProduct G := by
    ext x
    change starRingEnd ℂ (starRingEnd ℂ (wordWick T α) * F _) *
      (starRingEnd ℂ (wordWick T β) * G _) = wordWick T α * starRingEnd ℂ (wordWick T β) *
        (starRingEnd ℂ (F _) * G _)
    rw [map_mul, Complex.conj_conj]
    ring
  rw [cS, ZeroDiagonalSchwartz.coe_ofClassical_of_vanishes _
    (VanishesToInfiniteOrderOnCoincidence_osConjTensorProduct_of_tsupport_subset_orderedPositiveTimeRegion
      F G hF hG), hE, extendFunctional_smul, wordWick_append, map_mul, conj_wordWick T α]
  ring

theorem tsupport_smul_subset {F : SchwartzNPoint 3 n} (c : ℂ)
    (hF : tsupport (F : NPointDomain 3 n → ℂ) ⊆ OrderedPositiveTimeRegion 3 n) :
    tsupport ((c • F : SchwartzNPoint 3 n) : NPointDomain 3 n → ℂ) ⊆
      OrderedPositiveTimeRegion 3 n := by
  refine (closure_mono fun x hx => ?_).trans hF
  exact right_ne_zero_of_mul (a := c) hx

theorem cS_positive (h : FamilyOSAxioms T S) (N : ℕ)
    (F : (n : ℕ) → (Fin n → ι) → SchwartzNPoint 3 n)
    (hF : ∀ n α, tsupport (F n α : NPointDomain 3 n → ℂ) ⊆ OrderedPositiveTimeRegion 3 n) :
    0 ≤ (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, ∑ α : Fin j → ι, ∑ β : Fin k → ι,
      cS T S (j + k) (Fin.append α β)
        (ZeroDiagonalSchwartz.ofClassical ((F j α).osConjTensorProduct (F k β)))).re := by
  let F' : (n : ℕ) → (Fin n → ι) → SchwartzNPoint 3 n := fun n α =>
    starRingEnd ℂ (wordWick T α) • F n α
  have hF' : ∀ n α, tsupport (F' n α : NPointDomain 3 n → ℂ) ⊆ OrderedPositiveTimeRegion 3 n :=
    fun n α => tsupport_smul_subset _ (hF n α)
  have h1 := h.reflection_positive N (fun n α => realPart n (F' n α))
    (fun j k α β => reflectedProduct (realPart j (F' j α)) (realPart k (F' k β)))
    (fun n α => positiveTimeOrdered_realPart (hF' n α)) fun j k α β => isReflectedProduct _ _
  have h2 := h.reflection_positive N (fun n α => imagPart n (F' n α))
    (fun j k α β => reflectedProduct (imagPart j (F' j α)) (imagPart k (F' k β)))
    (fun n α => positiveTimeOrdered_imagPart (hF' n α)) fun j k α β => isReflectedProduct _ _
  refine (add_nonneg h1 h2).trans_eq ?_
  simp only [Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  rw [cS_append_osConj α β _ _ (hF j α) (hF k β), Complex.re_ofReal_mul,
    extendFunctional_re_of_product (F := F' j α) (G := F' k β) fun x => rfl]
  exact (mul_add _ _ _).symm

theorem realPart_blockTranslate {G H : SchwartzNPoint 3 n} (a : Spacetime)
    (hH : ∀ x, H x = G (fun i => x i - WithLp.equiv 2 (Fin 4 → ℝ) a)) :
    realPart n H = blockTranslate a (realPart n G) ∧
      imagPart n H = blockTranslate a (imagPart n G) := by
  constructor
  · ext x
    rw [blockTranslate_apply, realPart_apply, realPart_apply, hH, toPoints_sub_blockDisp]
  · ext x
    rw [blockTranslate_apply, imagPart_apply, imagPart_apply, hH, toPoints_sub_blockDisp]

def timeShift (d : ℕ) (t : ℝ) : SpacetimeDim d := fun μ => if μ = 0 then t else 0

theorem timeSpacetime_eq (t : ℝ) :
    WithLp.equiv 2 (Fin 4 → ℝ) (timeSpacetime t) = timeShift 3 t := by
  funext μ
  rw [timeSpacetime_coord]
  change (if (μ : ℕ) = 0 then t else 0) = if μ = 0 then t else 0
  simp only [Fin.ext_iff]
  rfl

def clusterDefect (S : Family ι) (α : Fin j → ι) (β : Fin k → ι) (f : Test j) (g g' : Test k) :
    ℝ :=
  S (j + k) (Fin.append α β) (reflectedProduct f g') - S j α (timeReflect f) * S k β g

theorem norm_cS_sub_le (α : Fin j → ι) (β : Fin k → ι) (F : SchwartzNPoint 3 j)
    (G G' : SchwartzNPoint 3 k) (H : ZeroDiagonalSchwartz 3 (j + k))
    (hF : tsupport (F : NPointDomain 3 j → ℂ) ⊆ OrderedPositiveTimeRegion 3 j)
    (hG : tsupport (G : NPointDomain 3 k → ℂ) ⊆ OrderedPositiveTimeRegion 3 k)
    (hH' : ∀ x, H.1 x = F.osConj (splitFirst j k x) * G' (splitLast j k x)) :
    ‖cS T S (j + k) (Fin.append α β) H -
      cS T S j α (ZeroDiagonalSchwartz.ofClassical F.osConj) *
        cS T S k β (ZeroDiagonalSchwartz.ofClassical G)‖ ≤
      (|clusterDefect S α β (realPart j F) (realPart k G) (realPart k G')| +
        |clusterDefect S α β (imagPart j F) (imagPart k G) (imagPart k G')|) +
      (|clusterDefect S α β (realPart j F) (imagPart k G) (imagPart k G')| +
        |clusterDefect S α β (imagPart j F) (realPart k G) (realPart k G')|) := by
  have hvF := VanishesToInfiniteOrderOnCoincidence_of_support_subset_orderedPositiveTimeRegion F hF
  have hvG := VanishesToInfiniteOrderOnCoincidence_of_support_subset_orderedPositiveTimeRegion G hG
  have hcs : cS T S (j + k) (Fin.append α β) H -
      cS T S j α (ZeroDiagonalSchwartz.ofClassical F.osConj) *
        cS T S k β (ZeroDiagonalSchwartz.ofClassical G) =
      starRingEnd ℂ (wordWick T α * wordWick T β) *
        (extendFunctional (S (j + k) (Fin.append α β)) H.1 -
          extendFunctional (S j α) F.osConj * extendFunctional (S k β) G) := by
    rw [cS, cS, cS, wordWick_append,
      ZeroDiagonalSchwartz.coe_ofClassical_of_vanishes _ (vanishes_osConj hvF),
      ZeroDiagonalSchwartz.coe_ofClassical_of_vanishes _ hvG, map_mul]
    ring
  rw [hcs, norm_mul, Complex.norm_conj, norm_mul, norm_wordWick, norm_wordWick, one_mul, one_mul]
  have hre : (extendFunctional (S (j + k) (Fin.append α β)) H.1 -
      extendFunctional (S j α) F.osConj * extendFunctional (S k β) G).re =
      (S (j + k) (Fin.append α β) (reflectedProduct (realPart j F) (realPart k G')) -
        S j α (timeReflect (realPart j F)) * S k β (realPart k G)) +
      (S (j + k) (Fin.append α β) (reflectedProduct (imagPart j F) (imagPart k G')) -
        S j α (timeReflect (imagPart j F)) * S k β (imagPart k G)) := by
    rw [Complex.sub_re, Complex.mul_re, extendFunctional_re, extendFunctional_re,
      extendFunctional_re, extendFunctional_im, extendFunctional_im, realPart_osConj,
      imagPart_osConj, realPart_of_product hH', map_add, map_neg]
    ring
  have him : (extendFunctional (S (j + k) (Fin.append α β)) H.1 -
      extendFunctional (S j α) F.osConj * extendFunctional (S k β) G).im =
      (S (j + k) (Fin.append α β) (reflectedProduct (realPart j F) (imagPart k G')) -
        S j α (timeReflect (realPart j F)) * S k β (imagPart k G)) -
      (S (j + k) (Fin.append α β) (reflectedProduct (imagPart j F) (realPart k G')) -
        S j α (timeReflect (imagPart j F)) * S k β (realPart k G)) := by
    rw [Complex.sub_im, Complex.mul_im, extendFunctional_im, extendFunctional_re,
      extendFunctional_re, extendFunctional_im, extendFunctional_im, realPart_osConj,
      imagPart_osConj, imagPart_of_product hH', map_sub, map_neg]
    ring
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [hre, him]
  exact add_le_add (abs_add_le _ _) (abs_sub _ _)

theorem cS_clustering {Δ : ℝ} (hS : FamilyExponentialClustering S Δ) (α : Fin j → ι)
    (β : Fin k → ι) (F : SchwartzNPoint 3 j) (G : SchwartzNPoint 3 k)
    (hF : tsupport (F : NPointDomain 3 j → ℂ) ⊆ OrderedPositiveTimeRegion 3 j)
    (hG : tsupport (G : NPointDomain 3 k → ℂ) ⊆ OrderedPositiveTimeRegion 3 k) :
    ∃ C : ℝ, ∀ (t : ℝ) (H : ZeroDiagonalSchwartz 3 (j + k)), 0 ≤ t →
      (∀ x, H.1 x = F.osConj (splitFirst j k x) *
        G (fun i => splitLast j k x i - timeShift 3 t)) →
        ‖cS T S (j + k) (Fin.append α β) H -
          cS T S j α (ZeroDiagonalSchwartz.ofClassical F.osConj) *
            cS T S k β (ZeroDiagonalSchwartz.ofClassical G)‖ ≤ C * Real.exp (-(Δ * t)) := by
  have hF1 := positiveTimeOrdered_realPart hF
  have hF2 := positiveTimeOrdered_imagPart hF
  have hG1 := positiveTimeOrdered_realPart hG
  have hG2 := positiveTimeOrdered_imagPart hG
  obtain ⟨C₁, h₁⟩ := hS j k α β _ _ hF1 hG1
  obtain ⟨C₂, h₂⟩ := hS j k α β _ _ hF2 hG2
  obtain ⟨C₃, h₃⟩ := hS j k α β _ _ hF1 hG2
  obtain ⟨C₄, h₄⟩ := hS j k α β _ _ hF2 hG1
  refine ⟨C₁ + C₂ + (C₃ + C₄), fun t H ht hH => ?_⟩
  obtain ⟨G', hG'⟩ : ∃ G' : SchwartzNPoint 3 k, ∀ x, G' x = G (fun i => x i - timeShift 3 t) :=
    ⟨SchwartzMap.compSubConstCLM ℂ (fun _ : Fin k => timeShift 3 t) G, fun x => rfl⟩
  obtain ⟨hr, hi⟩ := realPart_blockTranslate (timeSpacetime t) (G := G) (H := G') fun x => by
    rw [hG', timeSpacetime_eq]
  refine (norm_cS_sub_le α β F G G' H hF hG fun x => by rw [hH, hG']).trans ?_
  rw [hr, hi]
  calc _ ≤ (C₁ * Real.exp (-(Δ * t)) + C₂ * Real.exp (-(Δ * t))) +
        (C₃ * Real.exp (-(Δ * t)) + C₄ * Real.exp (-(Δ * t))) :=
        add_le_add
          (add_le_add (h₁ t _ ht (isReflectedProduct _ _)) (h₂ t _ ht (isReflectedProduct _ _)))
          (add_le_add (h₃ t _ ht (isReflectedProduct _ _)) (h₄ t _ ht (isReflectedProduct _ _)))
    _ = _ := by ring

theorem cS_cluster_ray (h : FamilyOSAxioms T S) (α : Fin j → ι) (β : Fin k → ι)
    (F : SchwartzNPoint 3 j) (G : SchwartzNPoint 3 k)
    (hF : tsupport (F : NPointDomain 3 j → ℂ) ⊆ OrderedPositiveTimeRegion 3 j)
    (hG : tsupport (G : NPointDomain 3 k → ℂ) ⊆ OrderedPositiveTimeRegion 3 k)
    (a : SpacetimeDim 3) (ha0 : a 0 = 0) (ha : a ≠ 0)
    (H : ℝ → ZeroDiagonalSchwartz 3 (j + k))
    (hH : ∀ t x, (H t).1 x = F.osConj (splitFirst j k x) *
      G (fun i => splitLast j k x i - t • a)) :
    Filter.Tendsto (fun t => cS T S (j + k) (Fin.append α β) (H t)) Filter.atTop
      (nhds (cS T S j α (ZeroDiagonalSchwartz.ofClassical F.osConj) *
        cS T S k β (ZeroDiagonalSchwartz.ofClassical G))) := by
  let a' : Spacetime := (WithLp.equiv 2 (Fin 4 → ℝ)).symm a
  have ha' : a' ≠ 0 := fun h0 => ha (congrArg (WithLp.equiv 2 (Fin 4 → ℝ)) h0)
  have key : ∀ (f : Test j) (g : Test k), PositiveTimeOrdered f → PositiveTimeOrdered g →
      Filter.Tendsto (fun t : ℝ => |clusterDefect S α β f g (blockTranslate (t • a') g)|)
        Filter.atTop (nhds 0) := by
    intro f g hf hg
    have h1 := h.cluster j k α β f g a' _ hf hg ha0 ha' fun t => isReflectedProduct _ _
    exact (tendsto_iff_norm_sub_tendsto_zero.mp h1 :)
  have hlim := ((key _ _ (positiveTimeOrdered_realPart hF) (positiveTimeOrdered_realPart hG)).add
    (key _ _ (positiveTimeOrdered_imagPart hF) (positiveTimeOrdered_imagPart hG))).add
    ((key _ _ (positiveTimeOrdered_realPart hF) (positiveTimeOrdered_imagPart hG)).add
      (key _ _ (positiveTimeOrdered_imagPart hF) (positiveTimeOrdered_realPart hG)))
  rw [add_zero, add_zero] at hlim
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun t => norm_nonneg _) (fun t => ?_) hlim)
  obtain ⟨G', hG'⟩ : ∃ G' : SchwartzNPoint 3 k, ∀ x, G' x = G (fun i => x i - t • a) :=
    ⟨SchwartzMap.compSubConstCLM ℂ (fun _ : Fin k => t • a) G, fun x => rfl⟩
  obtain ⟨hr, hi⟩ := realPart_blockTranslate (t • a') (G := G) (H := G') fun x => hG' x
  have h1 := norm_cS_sub_le (T := T) (S := S) α β F G G' (H t) hF hG fun x => by rw [hH, hG']
  rwa [hr, hi] at h1

end PhysProof.Bridge

end

noncomputable section

open PhysProof.OSSchwartz
open scoped SchwartzMap

namespace PhysProof.Bridge

abbrev OrthogonalMatrix (d : ℕ) : Type := Matrix.orthogonalGroup (Fin (d + 1)) ℝ

abbrev FamilyFunctions (ι : Type) (d : ℕ) : Type :=
  (n : ℕ) → (Fin n → ι) → ZeroDiagonalSchwartz d n → ℂ

structure IsComplexFamily {ι : Type} [Fintype ι] [DecidableEq ι] (d : ℕ) [NeZero d]
    (rep : OrthogonalMatrix d →* Matrix ι ι ℂ) (S : FamilyFunctions ι d) : Prop where
  normalized : ∀ (α : Fin 0 → ι) (f : ZeroDiagonalSchwartz d 0), S 0 α f = f.1 0
  continuous : ∀ (n : ℕ) (α : Fin n → ι), Continuous (S n α)
  linear : ∀ (n : ℕ) (α : Fin n → ι), IsLinearMap ℂ (S n α)
  growth : ∃ (s : ℕ) (a b c : ℝ), 0 < a ∧ 0 < b ∧ ∀ (n : ℕ) (α : Fin n → ι)
    (f : ZeroDiagonalSchwartz d n), ‖S n α f‖ ≤ a * b ^ n * (n.factorial : ℝ) ^ c *
      OSReconstruction.osArityLinearSchwartzSeminorm d n s f.1
  reality : ∀ (n : ℕ) (α : Fin n → ι) (f g : ZeroDiagonalSchwartz d n),
    (∀ x, g.1 x = starRingEnd ℂ (f.1 (timeReflectionN d x))) →
      starRingEnd ℂ (S n α f) = S n α g
  translation : ∀ (n : ℕ) (α : Fin n → ι) (a : SpacetimeDim d) (f g : ZeroDiagonalSchwartz d n),
    (∀ x, g.1 x = f.1 (fun i => x i + a)) → S n α f = S n α g
  rotation : ∀ (n : ℕ) (R : OrthogonalMatrix d) (α : Fin n → ι) (f g : ZeroDiagonalSchwartz d n),
    (∀ x, g.1 (fun i => (R : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ).mulVec (x i)) = f.1 x) →
      S n α g = ∑ β : Fin n → ι, (∏ i, rep R (α i) (β i)) * S n β f
  permutation : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (α : Fin n → ι)
    (f g : ZeroDiagonalSchwartz d n), (∀ x, g.1 x = f.1 (fun i => x (σ i))) →
      S n (fun i => α (σ i)) f = S n α g
  reflection_positive : ∀ (N : ℕ) (F : (n : ℕ) → (Fin n → ι) → SchwartzNPoint d n),
    (∀ n α, tsupport (F n α : NPointDomain d n → ℂ) ⊆ OrderedPositiveTimeRegion d n) →
      0 ≤ (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, ∑ α : Fin j → ι, ∑ β : Fin k → ι,
        S (j + k) (Fin.append α β)
          (ZeroDiagonalSchwartz.ofClassical ((F j α).osConjTensorProduct (F k β)))).re

structure ComplexFamily (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ) [NeZero d] where
  rep : OrthogonalMatrix d →* Matrix ι ι ℂ
  S : FamilyFunctions ι d
  axioms : IsComplexFamily d rep S

def HasComplexClustering {ι : Type} (d : ℕ) [NeZero d] (S : FamilyFunctions ι d) (Δ : ℝ) :
    Prop :=
  ∀ (j k : ℕ) (α : Fin j → ι) (β : Fin k → ι) (F : SchwartzNPoint d j) (G : SchwartzNPoint d k),
    tsupport (F : NPointDomain d j → ℂ) ⊆ OrderedPositiveTimeRegion d j →
    tsupport (G : NPointDomain d k → ℂ) ⊆ OrderedPositiveTimeRegion d k →
      ∃ C : ℝ, ∀ (t : ℝ) (H : ZeroDiagonalSchwartz d (j + k)), 0 ≤ t →
        (∀ x, H.1 x = F.osConj (splitFirst j k x) *
          G (fun i => splitLast j k x i - timeShift d t)) →
          ‖S (j + k) (Fin.append α β) H -
            S j α (ZeroDiagonalSchwartz.ofClassical F.osConj) *
              S k β (ZeroDiagonalSchwartz.ofClassical G)‖ ≤ C * Real.exp (-(Δ * t))

section bridge

variable {ι : Type} [Fintype ι] [DecidableEq ι] {T : TensorType ι} {S : Family ι}

theorem complexFamily_of (h : FamilyOSAxioms T S) :
    IsComplexFamily 3 (complexRep T) (cS T S) where
  normalized := cS_normalized h
  continuous _ := cS_continuous T S
  linear _ := cS_linear T S
  growth := cS_growth h
  reality _ := cS_reality h
  translation _ := cS_translation h
  rotation _ := cS_rotation h
  permutation _ := cS_permutation h
  reflection_positive := cS_positive h

theorem complexClustering_of (T : TensorType ι) {Δ : ℝ} (hS : FamilyExponentialClustering S Δ) :
    HasComplexClustering 3 (cS T S) Δ :=
  fun _ _ => cS_clustering hS

def complexFamily (h : FamilyOSAxioms T S) : ComplexFamily ι 3 :=
  ⟨complexRep T, cS T S, complexFamily_of h⟩

end bridge

namespace IsComplexFamily

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ} [NeZero d]
  {rep : OrthogonalMatrix d →* Matrix ι ι ℂ} {S : FamilyFunctions ι d}

theorem reindex (h : IsComplexFamily d rep S) {m n : ℕ} (e : Fin m ≃ Fin n) (α : Fin n → ι)
    (f : ZeroDiagonalSchwartz d m) (g : ZeroDiagonalSchwartz d n)
    (hg : ∀ x, g.1 x = f.1 (fun i => x (e i))) :
    S m (fun i => α (e i)) f = S n α g := by
  obtain rfl : m = n := by simpa using Fintype.card_congr e
  exact h.permutation m e α f g hg

theorem hermitian (h : IsComplexFamily d rep S) {j k : ℕ} (α : Fin j → ι) (β : Fin k → ι)
    (F : SchwartzNPoint d j) (G : SchwartzNPoint d k)
    (hFG : VanishesToInfiniteOrderOnCoincidence (F.osConjTensorProduct G))
    (hGF : VanishesToInfiniteOrderOnCoincidence (G.osConjTensorProduct F)) :
    starRingEnd ℂ (S (j + k) (Fin.append α β)
      (ZeroDiagonalSchwartz.ofClassical (F.osConjTensorProduct G))) =
        S (k + j) (Fin.append β α)
          (ZeroDiagonalSchwartz.ofClassical (G.osConjTensorProduct F)) := by
  rw [ZeroDiagonalSchwartz.ofClassical_of_vanishes _ hFG,
    ZeroDiagonalSchwartz.ofClassical_of_vanishes _ hGF]
  let e : Fin (k + j) ≃ Fin (j + k) := finAddFlip
  let B : ZeroDiagonalSchwartz d (j + k) :=
    ⟨reindexSchwartz (d := d) e (G.osConjTensorProduct F),
      VanishesToInfiniteOrderOnCoincidence.compCLMOfContinuousLinearEquiv hGF e⟩
  have hB : ∀ x, B.1 x = starRingEnd ℂ (G (timeReflectionN d (splitLast j k x))) *
      F (splitFirst j k x) := by
    intro x
    change starRingEnd ℂ (G (timeReflectionN d fun i => x (e (Fin.castAdd j i)))) *
      F (fun i => x (e (Fin.natAdd k i))) = _
    simp only [e, finAddFlip_apply_castAdd, finAddFlip_apply_natAdd]
    rfl
  refine (h.reality (j + k) (Fin.append α β) ⟨_, hFG⟩ B fun x => ?_).trans
    ((h.reindex e (Fin.append α β) ⟨_, hGF⟩ B fun x => rfl).symm.trans ?_)
  rotate_left
  · refine congrArg (fun γ => S (k + j) γ _) ?_
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp [e]
    · simp [e]
  · rw [hB]
    change _ = starRingEnd ℂ (starRingEnd ℂ (F (timeReflectionN d (timeReflectionN d
      (splitFirst j k x)))) * G (timeReflectionN d (splitLast j k x)))
    have hθ : timeReflectionN d (timeReflectionN d (splitFirst j k x)) = splitFirst j k x :=
      funext fun i => timeReflection_timeReflection d _
    rw [map_mul, Complex.conj_conj, hθ, mul_comm]

end IsComplexFamily

end PhysProof.Bridge

end
