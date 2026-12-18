import PhysProof.Algebra.LieGroup.SU2PolynomialIrreducibility
import Mathlib.LinearAlgebra.UnitaryGroup

/-! SU2 Polynomial Unitarity — The binomial Gram identity is earned from an invariant polynomial kernel in four independent formal variables. -/

noncomputable section
open scoped BigOperators
open MvPolynomial
namespace PhysProof.SU2PolynomialUnitarity
open SU2PolynomialRepresentation

abbrev BiPoly := MvPolynomial (Fin 2) Poly

def pair (p q : Poly) : BiPoly := C p * MvPolynomial.map C q

@[simp] theorem pair_mul (p q r s : Poly) :
    pair (p*r) (q*s) = pair p q * pair r s := by
  simp [pair, map_mul]
  ring

@[simp] theorem pair_pow (p q : Poly) (n : ℕ) :
    pair (p^n) (q^n) = pair p q ^ n := by simp [pair, map_pow, mul_pow]

theorem coeff_pair (p q : Poly) (d e : Fin 2 →₀ ℕ) :
    ((pair p q).coeff e).coeff d = p.coeff d * q.coeff e := by
  simp only [pair, coeff_C_mul, coeff_map]
  rw [mul_comm p (C _), coeff_C_mul, mul_comm]

def bar (p : Poly) : Poly := MvPolynomial.map (starRingEnd ℂ) p

@[simp] theorem coeff_bar (p : Poly) (d : Fin 2 →₀ ℕ) :
    (bar p).coeff d = starRingEnd ℂ (p.coeff d) := by simp [bar, coeff_map]

@[simp] theorem bar_mul (p q : Poly) : bar (p*q) = bar p * bar q := by simp [bar]

@[simp] theorem bar_pow (p : Poly) (n : ℕ) : bar (p^n) = bar p ^ n := by simp [bar]

theorem coeff_weighted_pair (a : ℂ) (p q : Poly) (d e : Fin 2 →₀ ℕ) :
    ((C (C a) * pair p q).coeff e).coeff d = a * p.coeff d * q.coeff e := by
  rw [coeff_C_mul, coeff_C_mul, coeff_pair]
  ring

def column (U : SU2) (j : Fin 2) : Poly := substitute U.val (X j)

theorem kernel_invariant (U : SU2) :
    (∑ j : Fin 2, pair (column U j) (bar (column U j))) =
      pair (X 0) (X 0) + pair (X 1) (X 1) := by
  have h (i l : Fin 2) :
      (∑ j : Fin 2, U.val i j * starRingEnd ℂ (U.val l j)) =
        if i = l then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
      congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A i l) U.property.1
  calc
    _ = ∑ i : Fin 2, ∑ l : Fin 2,
        C (C (∑ j : Fin 2, U.val i j * starRingEnd ℂ (U.val l j))) * C (X i) * X l := by
      simp [Fin.sum_univ_two, pair, column, substitute_X, bar, map_add, map_mul]
      ring
    _ = _ := by simp [h, Fin.sum_univ_two, pair]

theorem kernel_power (p q r s : Poly) (n : ℕ) :
    (pair p r + pair q s)^n = ∑ k : Fin (n + 1),
      C (C (n.choose k : ℂ)) * pair (p^(n - k)*q^(k : ℕ)) (r^(n - k)*s^(k : ℕ)) := by
  rw [add_comm, add_pow, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  simp only [pair_mul, pair_pow, map_natCast]
  ring

def rawMatrix (n : ℕ) (U : SU2) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  fun i k => (substitute U.val (monomialVector n k).val).coeff (exponent n i)

theorem weighted_gram (n : ℕ) (U : SU2) (i j : Fin (n + 1)) :
    (∑ k : Fin (n + 1), (n.choose k : ℂ) * rawMatrix n U i k *
      starRingEnd ℂ (rawMatrix n U j k)) = if i = j then (n.choose i : ℂ) else 0 := by
  have hk := congrArg (fun p : BiPoly => p^n) (kernel_invariant U)
  simp only [Fin.sum_univ_two] at hk
  rw [kernel_power, kernel_power] at hk
  have hc := congrArg (fun p : BiPoly => (p.coeff (exponent n j)).coeff (exponent n i)) hk
  simp only [coeff_sum, coeff_weighted_pair] at hc
  have hsub (k : Fin (n + 1)) :
      column U 0 ^ (n - k) * column U 1 ^ (k : ℕ) =
        substitute U.val (monomialVector n k).val := by
    simp [monomialVector_coe, column]
  have hb (k : Fin (n + 1)) :
      bar (column U 0) ^ (n - k) * bar (column U 1) ^ (k : ℕ) =
        bar (substitute U.val (monomialVector n k).val) := by
    rw [← bar_pow, ← bar_pow, ← bar_mul, hsub]
  simp only [hsub, hb, coeff_bar, ← monomialVector_coe] at hc
  change (∑ k : Fin (n + 1), (n.choose k : ℂ) * rawMatrix n U i k *
    starRingEnd ℂ (rawMatrix n U j k)) = _ at hc
  rw [hc]
  classical
  by_cases hij : i = j
  · subst j; simp [monomialVector, coeff_monomial, (exponent_injective n).eq_iff]
  · simp [monomialVector, coeff_monomial, (exponent_injective n).eq_iff, hij, Ne.symm hij]

def scale (n : ℕ) (k : Fin (n + 1)) : ℂ := (Real.sqrt (n.choose k : ℝ) : ℂ)

theorem scale_ne_zero (n : ℕ) (k : Fin (n + 1)) : scale n k ≠ 0 := by
  have h : 0 < (n.choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ k.isLt)
  unfold scale
  exact_mod_cast (Real.sqrt_pos.2 h).ne'

theorem scale_sq (n : ℕ) (k : Fin (n + 1)) : scale n k ^ 2 = (n.choose k : ℂ) := by
  unfold scale
  exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (n.choose k) : (0:ℝ) ≤ n.choose k)

@[simp] theorem star_scale (n : ℕ) (k : Fin (n + 1)) :
    starRingEnd ℂ (scale n k) = scale n k := by simp [scale]

def normalization (n : ℕ) : Vec n ≃ₗ[ℂ] Vec n where
  toFun v k := scale n k * v k
  invFun v k := v k / scale n k
  left_inv v := by ext k; simp [scale_ne_zero]
  right_inv v := by ext k; field_simp [scale_ne_zero]
  map_add' v w := by ext k; simp [mul_add]
  map_smul' c v := by ext k; simp [mul_left_comm]

@[simp] theorem normalization_apply (n : ℕ) (v : Vec n) (k : Fin (n + 1)) :
    normalization n v k = scale n k * v k := rfl

@[simp] theorem normalization_symm_apply (n : ℕ) (v : Vec n) (k : Fin (n + 1)) :
    (normalization n).symm v k = v k / scale n k := rfl

def normalizedMatrix (n : ℕ) (U : SU2) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  fun i k => rawMatrix n U i k * scale n k / scale n i

theorem normalizedMatrix_mul_conjTranspose (n : ℕ) (U : SU2) :
    normalizedMatrix n U * (normalizedMatrix n U).conjTranspose = 1 := by
  classical
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  have ht (k : Fin (n + 1)) :
      normalizedMatrix n U i k * star (normalizedMatrix n U j k) =
        ((n.choose k : ℂ) * rawMatrix n U i k *
          starRingEnd ℂ (rawMatrix n U j k)) / (scale n i * scale n j) := by
    change normalizedMatrix n U i k * starRingEnd ℂ (normalizedMatrix n U j k) = _
    simp only [normalizedMatrix, map_div₀, map_mul, star_scale, div_mul_div_comm]
    congr 1
    calc
      _ = scale n k ^ 2 * rawMatrix n U i k *
          starRingEnd ℂ (rawMatrix n U j k) := by ring
      _ = _ := by rw [scale_sq]
  simp_rw [ht]
  rw [← Finset.sum_div, weighted_gram, Matrix.one_apply]
  by_cases h : i = j
  · subst j
    rw [if_pos rfl, ← scale_sq]
    simp [pow_two, scale_ne_zero]
  · simp [h]

def unitaryMatrix (n : ℕ) (U : SU2) : Matrix.unitaryGroup (Fin (n + 1)) ℂ :=
  ⟨normalizedMatrix n U, Matrix.mem_unitaryGroup_iff.mpr
    (normalizedMatrix_mul_conjTranspose n U)⟩

def normalizedAction (n : ℕ) (U : SU2) : Vec n →ₗ[ℂ] Vec n :=
  (normalization n).symm.toLinearMap.comp ((action n U).comp (normalization n).toLinearMap)

theorem normalizedAction_apply (n : ℕ) (U : SU2) (v : Vec n) :
    normalizedAction n U v = (normalization n).symm (action n U (normalization n v)) := rfl

theorem normalizedAction_matrix (n : ℕ) (U : SU2) (v : Vec n) :
    normalizedAction n U v = (normalizedMatrix n U).mulVec v := by
  ext i
  simp only [normalizedAction_apply, normalization_symm_apply, action_apply_sum,
    normalization_apply, Matrix.mulVec, dotProduct, normalizedMatrix, rawMatrix, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  ring

@[simp] theorem normalizedAction_one (n : ℕ) : normalizedAction n 1 = LinearMap.id := by
  apply LinearMap.ext
  intro v
  change (normalization n).symm (action n 1 (normalization n v)) = v
  rw [action_one]
  exact (normalization n).symm_apply_apply v

theorem normalizedAction_mul (n : ℕ) (U V : SU2) :
    normalizedAction n (U * V) = (normalizedAction n U).comp (normalizedAction n V) := by
  ext v i
  simp [normalizedAction_apply, action_mul]

def normalizedRepresentation (n : ℕ) : Representation ℂ SU2 (Vec n) where
  toFun := normalizedAction n
  map_one' := normalizedAction_one n
  map_mul' := normalizedAction_mul n

@[simp] theorem normalizedMatrix_one (n : ℕ) : normalizedMatrix n 1 = 1 := by
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_one]
  apply LinearMap.ext
  intro v
  funext i
  change (normalizedMatrix n 1).mulVec v i = v i
  rw [← normalizedAction_matrix, normalizedAction_one]
  rfl

theorem normalizedMatrix_mul (n : ℕ) (U V : SU2) :
    normalizedMatrix n (U * V) = normalizedMatrix n U * normalizedMatrix n V := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  funext i
  change (normalizedMatrix n (U * V)).mulVec v i =
    (normalizedMatrix n U * normalizedMatrix n V).mulVec v i
  rw [← Matrix.mulVec_mulVec, ← normalizedAction_matrix, ← normalizedAction_matrix,
    ← normalizedAction_matrix, normalizedAction_mul]
  rfl

def unitaryRepresentation (n : ℕ) : SU2 →* Matrix.unitaryGroup (Fin (n + 1)) ℂ where
  toFun := unitaryMatrix n
  map_one' := Subtype.ext (normalizedMatrix_one n)
  map_mul' U V := Subtype.ext (normalizedMatrix_mul n U V)

theorem continuous_normalizedMatrix (n : ℕ) : Continuous (normalizedMatrix n) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro k
  exact (((continuous_coefficient _ _).comp continuous_subtype_val).mul_const
    (scale n k)).div_const (scale n i)

theorem continuous_unitaryRepresentation (n : ℕ) : Continuous (unitaryRepresentation n) :=
  (continuous_normalizedMatrix n).subtype_mk _

def euclideanAction (n : ℕ) (U : SU2) :
    EuclideanSpace ℂ (Fin (n + 1)) →ₗ[ℂ] EuclideanSpace ℂ (Fin (n + 1)) :=
  Matrix.toEuclideanLin (normalizedMatrix n U)

theorem euclideanAction_coordinates (n : ℕ) (U : SU2)
    (v : EuclideanSpace ℂ (Fin (n + 1))) :
    WithLp.ofLp (euclideanAction n U v) = normalizedAction n U (WithLp.ofLp v) :=
  (normalizedAction_matrix n U _).symm

theorem continuous_euclideanAction (n : ℕ) :
    Continuous (fun z : SU2 × EuclideanSpace ℂ (Fin (n + 1)) => euclideanAction n z.1 z.2) := by
  have h : (fun z : SU2 × EuclideanSpace ℂ (Fin (n + 1)) => euclideanAction n z.1 z.2) =
      fun z => WithLp.toLp 2 ((normalizedMatrix n z.1).mulVec (WithLp.ofLp z.2)) := rfl
  rw [h]
  apply (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℂ)).comp
  apply continuous_pi
  intro i
  simp only [Matrix.mulVec, dotProduct]
  apply continuous_finsetSum
  intro k _
  exact (((continuous_apply k).comp ((continuous_apply i).comp
    (continuous_normalizedMatrix n))).comp continuous_fst).mul
      (((continuous_apply k).comp (PiLp.continuous_ofLp 2 _)).comp continuous_snd)

theorem euclideanAction_inner (n : ℕ) (U : SU2)
    (v w : EuclideanSpace ℂ (Fin (n + 1))) :
    inner ℂ (euclideanAction n U v) (euclideanAction n U w) = inner ℂ v w := by
  have hh : (normalizedMatrix n U).conjTranspose * normalizedMatrix n U = 1 :=
    mul_eq_one_comm.mp (normalizedMatrix_mul_conjTranspose n U)
  simp only [euclideanAction, EuclideanSpace.inner_eq_star_dotProduct,
    Matrix.ofLp_toLpLin]
  change dotProduct ((normalizedMatrix n U).mulVec (WithLp.ofLp w))
    (star ((normalizedMatrix n U).mulVec (WithLp.ofLp v))) = _
  rw [dotProduct_comm, Matrix.star_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul, hh, Matrix.vecMul_one, dotProduct_comm]

theorem continuous_normalizedAction (n : ℕ) :
    Continuous (fun z : SU2 × Vec n => normalizedAction n z.1 z.2) := by
  simp only [normalizedAction_matrix]
  apply continuous_pi
  intro i
  simp only [Matrix.mulVec, dotProduct]
  apply continuous_finsetSum
  intro k _
  exact (((continuous_apply k).comp ((continuous_apply i).comp
    (continuous_normalizedMatrix n))).comp continuous_fst).mul
      ((continuous_apply k).comp continuous_snd)

theorem normalization_intertwines (n : ℕ) (U : SU2) (v : Vec n) :
    normalization n (normalizedAction n U v) = action n U (normalization n v) :=
  (normalization n).apply_symm_apply _

theorem normalized_invariant_dichotomy (n : ℕ) (W : Submodule ℂ (Vec n))
    (hW : ∀ U : SU2, ∀ v ∈ W, normalizedAction n U v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  have hraw : SU2PolynomialIrreducibility.Invariant n
      (W.map (normalization n).toLinearMap) := by
    intro U v hv
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hv
    exact Submodule.mem_map.mpr ⟨normalizedAction n U w, hW U w hw,
      normalization_intertwines n U w⟩
  rcases SU2PolynomialIrreducibility.invariant_dichotomy n _ hraw with hb | ht
  · left
    apply bot_unique
    intro v hv
    have h : normalization n v ∈ W.map (normalization n).toLinearMap :=
      Submodule.mem_map.mpr ⟨v,hv,rfl⟩
    rw [hb, Submodule.mem_bot] at h
    exact (normalization n).map_eq_zero_iff.mp h
  · right
    apply top_unique
    intro v _
    have h : normalization n v ∈ W.map (normalization n).toLinearMap := by rw [ht]; trivial
    obtain ⟨w, hw, he⟩ := Submodule.mem_map.mp h
    exact (normalization n).injective he ▸ hw

theorem normalizedRepresentation_irreducible (n : ℕ) :
    Representation.IsIrreducible (normalizedRepresentation n) := by
  letI : Nontrivial (Subrepresentation (normalizedRepresentation n)) :=
    ⟨⟨⊥, ⊤, fun h => (bot_ne_top : (⊥ : Submodule ℂ (Vec n)) ≠ ⊤)
      (congrArg Subrepresentation.toSubmodule h)⟩⟩
  apply IsSimpleOrder.of_forall_eq_top
  intro W hW
  rcases normalized_invariant_dichotomy n W.toSubmodule
    (fun U v hv => W.apply_mem_toSubmodule U hv) with hb | ht
  · exact (hW (Subrepresentation.toSubmodule_injective hb)).elim
  · exact Subrepresentation.toSubmodule_injective ht

def euclideanIsometry (n : ℕ) (U : SU2) :
    EuclideanSpace ℂ (Fin (n + 1)) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n + 1)) :=
  (euclideanAction n U).isometryOfInner (euclideanAction_inner n U)

theorem euclideanAction_norm (n : ℕ) (U : SU2) (v : EuclideanSpace ℂ (Fin (n + 1))) :
    ‖euclideanAction n U v‖ = ‖v‖ := (euclideanIsometry n U).norm_map v

theorem normalized_monomial (n : ℕ) (k : Fin (n + 1)) :
    (encode n (normalization n (Pi.single k 1))).val =
      scale n k • (X 0 ^ (n - k) * X 1 ^ (k : ℕ) : Poly) := by
  classical
  simp [encode_coe, normalization_apply, Pi.single_apply]

theorem normalized_circle_weights (t : ℝ) (n : ℕ) (v : Vec n) (k : Fin (n + 1)) :
    normalizedAction n (SpecialUnitaryGroup.SU2.u1Subgroup t) v k =
      Complex.exp (((n : ℂ)-2*k.val)*t*Complex.I) * v k := by
  simp only [normalizedAction_apply, normalization_symm_apply, circle_weight_exponential,
    normalization_apply]
  field_simp [scale_ne_zero]

theorem normalized_central_parity (n : ℕ) (v : Vec n) :
    normalizedAction n SpecialUnitaryGroup.SU2.negOne v = (-1 : ℂ)^n • v := by
  rw [normalizedAction_apply, central_parity, map_smul]
  simp

@[simp] theorem scale_zero (k : Fin 1) : scale 0 k = 1 := by
  fin_cases k
  norm_num [scale]

@[simp] theorem scale_one (k : Fin 2) : scale 1 k = 1 := by
  fin_cases k <;> norm_num [scale]

theorem degree_zero_control (U : SU2) (v : Vec 0) :
    normalizedAction 0 U v = v := by
  rw [normalizedAction_apply, action_zero_degree]
  simp

theorem degree_one_control (U : SU2) (v : Vec 1) :
    normalizedAction 1 U v = U.val.mulVec v := by
  have hn : normalization 1 v = v := by ext k; simp
  rw [normalizedAction_apply, hn, action_one_degree]
  ext k
  simp

theorem degree_two_control (U : SU2) (v : Vec 2) :
    normalizedAction 2 U v = tripletAction U v := by
  have hn : normalization 2 v = normalize v := by
    ext k
    fin_cases k <;>
      norm_num [normalization_apply, scale, SU2PolynomialRepresentation.normalize, sqrtTwo]
  have hd (w : Vec 2) : (normalization 2).symm w = denormalize w := by
    ext k
    fin_cases k <;> norm_num [normalization_symm_apply, scale, denormalize, sqrtTwo]
  rw [normalizedAction_apply, hn, hd]
  rfl

theorem raw_mixer_control :
    action 2 SU2PolynomialIrreducibility.mixer (Pi.single 0 1) =
      ![9/25,-24/25,16/25] := by
  rw [action_two]
  ext k
  fin_cases k <;> norm_num [action_two, SU2PolynomialIrreducibility.mixer,
    SpecialUnitaryGroup.SU2.pythagoreanSU2, Pi.single_apply, Fin.ext_iff]

theorem raw_norm_negative_control :
    inner ℂ (WithLp.toLp 2 (action 2 SU2PolynomialIrreducibility.mixer (Pi.single 0 1)))
      (WithLp.toLp 2 (action 2 SU2PolynomialIrreducibility.mixer (Pi.single 0 1))) =
        (913/625 : ℂ) ∧ (913/625 : ℂ) ≠ 1 := by
  rw [raw_mixer_control]
  constructor
  · change dotProduct (![9/25,-24/25,16/25] : Fin 3 → ℂ)
      (star (![9/25,-24/25,16/25] : Fin 3 → ℂ)) = _
    norm_num [dotProduct, Fin.sum_univ_succ, Pi.star_apply, map_ofNat]
  · norm_num

theorem normalized_norm_positive_control :
    inner ℂ (euclideanAction 2 SU2PolynomialIrreducibility.mixer
      (WithLp.toLp 2 (Pi.single 0 1)))
      (euclideanAction 2 SU2PolynomialIrreducibility.mixer
      (WithLp.toLp 2 (Pi.single 0 1))) = 1 := by
  rw [euclideanAction_inner]
  norm_num [EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_succ, Pi.single_apply]

example : scale 2 1 = sqrtTwo := by norm_num [scale, sqrtTwo]
example : Representation.IsIrreducible (normalizedRepresentation 0) :=
  normalizedRepresentation_irreducible 0
example (U : SU2) : (unitaryRepresentation 3) (U*U⁻¹) = 1 := by simp

assert_pure_kernel BiPoly
assert_pure_kernel pair
assert_pure_kernel pair_mul
assert_pure_kernel pair_pow
assert_pure_kernel coeff_pair
assert_pure_kernel bar
assert_pure_kernel coeff_bar
assert_pure_kernel bar_mul
assert_pure_kernel bar_pow
assert_pure_kernel coeff_weighted_pair
assert_pure_kernel column
assert_pure_kernel kernel_invariant
assert_pure_kernel kernel_power
assert_pure_kernel rawMatrix
assert_pure_kernel weighted_gram
assert_pure_kernel scale
assert_pure_kernel scale_ne_zero
assert_pure_kernel scale_sq
assert_pure_kernel star_scale
assert_pure_kernel normalization
assert_pure_kernel normalization_apply
assert_pure_kernel normalization_symm_apply
assert_pure_kernel normalizedMatrix
assert_pure_kernel normalizedMatrix_mul_conjTranspose
assert_pure_kernel unitaryMatrix
assert_pure_kernel normalizedAction
assert_pure_kernel normalizedAction_apply
assert_pure_kernel normalizedAction_matrix
assert_pure_kernel normalizedAction_one
assert_pure_kernel normalizedAction_mul
assert_pure_kernel normalizedRepresentation
assert_pure_kernel normalizedMatrix_one
assert_pure_kernel normalizedMatrix_mul
assert_pure_kernel unitaryRepresentation
assert_pure_kernel continuous_normalizedMatrix
assert_pure_kernel continuous_unitaryRepresentation
assert_pure_kernel euclideanAction
assert_pure_kernel euclideanAction_coordinates
assert_pure_kernel continuous_euclideanAction
assert_pure_kernel euclideanAction_inner
assert_pure_kernel continuous_normalizedAction
assert_pure_kernel normalization_intertwines
assert_pure_kernel normalized_invariant_dichotomy
assert_pure_kernel normalizedRepresentation_irreducible
assert_pure_kernel euclideanIsometry
assert_pure_kernel euclideanAction_norm
assert_pure_kernel normalized_monomial
assert_pure_kernel normalized_circle_weights
assert_pure_kernel normalized_central_parity
assert_pure_kernel scale_zero
assert_pure_kernel scale_one
assert_pure_kernel degree_zero_control
assert_pure_kernel degree_one_control
assert_pure_kernel degree_two_control
assert_pure_kernel raw_mixer_control
assert_pure_kernel raw_norm_negative_control
assert_pure_kernel normalized_norm_positive_control
end PhysProof.SU2PolynomialUnitarity
