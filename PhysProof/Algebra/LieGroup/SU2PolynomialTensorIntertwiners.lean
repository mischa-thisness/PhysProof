import PhysProof.Algebra.LieGroup.SU2PolynomialUnitarity
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! Actual polynomial tensor intertwiners for native SU(2) — The two variable blocks are independent. -/

noncomputable section
open scoped BigOperators TensorProduct
open MvPolynomial
namespace PhysProof.SU2PolynomialTensorIntertwiners
open SU2PolynomialRepresentation SU2PolynomialUnitarity

def biHomogeneous (n m : ℕ) : Submodule ℂ BiPoly where
  carrier := {p | p.IsHomogeneous m ∧ ∀ e, (p.coeff e).IsHomogeneous n}
  zero_mem' := ⟨isHomogeneous_zero _ _ _, by simp [isHomogeneous_zero]⟩
  add_mem' hp hq := ⟨hp.1.add hq.1, fun e => by simpa using (hp.2 e).add (hq.2 e)⟩
  smul_mem' c p hp := ⟨((homogeneousSubmodule (Fin 2) Poly m).restrictScalars ℂ).smul_mem c hp.1,
    fun e => by simpa using (homogeneousSubmodule (Fin 2) ℂ n).smul_mem c (hp.2 e)⟩

abbrev BiHomogeneous (n m : ℕ) := biHomogeneous n m
abbrev BiVec (n m : ℕ) := Fin (m + 1) → Vec n

theorem pair_mem (n m : ℕ) (p : Homogeneous n) (q : Homogeneous m) :
    pair p.val q.val ∈ biHomogeneous n m := by
  refine ⟨(q.property.map C).C_mul p.val, ?_⟩
  intro e
  have he : (pair p.val q.val).coeff e = C (q.val.coeff e) * p.val := by
    simp [pair, coeff_C_mul, coeff_map, mul_comm]
  rw [he]
  exact p.property.C_mul _

def biMonomial (n m : ℕ) (i : Fin (n + 1)) (j : Fin (m + 1)) : BiHomogeneous n m :=
  ⟨pair (monomialVector n i).val (monomialVector m j).val, pair_mem n m _ _⟩

def biEncode (n m : ℕ) : BiVec n m →ₗ[ℂ] BiHomogeneous n m where
  toFun v := ∑ j, ∑ i, v j i • biMonomial n m i j
  map_add' v w := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.smul_sum, smul_smul]

def biDecode (n m : ℕ) : BiHomogeneous n m →ₗ[ℂ] BiVec n m where
  toFun p j i := (p.val.coeff (exponent m j)).coeff (exponent n i)
  map_add' p q := by ext j i; simp
  map_smul' c p := by ext j i; simp

@[simp] theorem biDecode_biEncode (n m : ℕ) (v : BiVec n m) :
    biDecode n m (biEncode n m v) = v := by
  classical
  ext j i
  simp [biDecode, biEncode, biMonomial, coeff_pair, monomialVector,
    coeff_monomial, (exponent_injective n).eq_iff, (exponent_injective m).eq_iff]

@[simp] theorem biEncode_biDecode (n m : ℕ) (p : BiHomogeneous n m) :
    biEncode n m (biDecode n m p) = p := by
  classical
  apply Subtype.ext
  ext e d
  by_cases he : e.degree = m
  · obtain ⟨j, rfl⟩ := exponent_exhaustive m e he
    by_cases hd : d.degree = n
    · obtain ⟨i, rfl⟩ := exponent_exhaustive n d hd
      exact congrFun (congrFun (biDecode_biEncode n m (biDecode n m p)) j) i
    · have hne : ∀ i : Fin (n + 1), d ≠ exponent n i := fun i h =>
        hd (h ▸ exponent_degree n i)
      simp [biEncode, biMonomial, coeff_sum, AddMonoidAlgebra.coeff_smul, coeff_pair,
        monomialVector, coeff_monomial, hne, (p.property.2 _).coeff_eq_zero hd]
  · have hne : ∀ j : Fin (m + 1), e ≠ exponent m j := fun j h =>
      he (h ▸ exponent_degree m j)
    simp [biEncode, biMonomial, coeff_sum, AddMonoidAlgebra.coeff_smul, coeff_pair,
      monomialVector, coeff_monomial, hne, p.property.1.coeff_eq_zero he]

def biCoordinates (n m : ℕ) : BiHomogeneous n m ≃ₗ[ℂ] BiVec n m :=
  { biDecode n m with
    invFun := biEncode n m
    left_inv := biEncode_biDecode n m
    right_inv := biDecode_biEncode n m }

def tensorCoordinates (n m : ℕ) : (Vec n ⊗[ℂ] Vec m) ≃ₗ[ℂ] BiHomogeneous n m :=
  (TensorProduct.piScalarRight ℂ ℂ (Vec n) (Fin (m + 1))).trans (biCoordinates n m).symm

theorem biEncode_coe (n m : ℕ) (v : BiVec n m) :
    (biEncode n m v).val = ∑ j, ∑ i, v j i •
      pair (monomialVector n i).val (monomialVector m j).val := by
  simp only [biEncode, biMonomial, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_sum,
    Submodule.coe_smul]

theorem tensorCoordinates_tmul (n m : ℕ) (v : Vec n) (w : Vec m) :
    (tensorCoordinates n m (v ⊗ₜ[ℂ] w)).val = pair (encode n v).val (encode m w).val := by
  simp only [tensorCoordinates, LinearEquiv.trans_apply, TensorProduct.piScalarRight_apply,
    TensorProduct.piScalarRightHom_tmul]
  change (biEncode n m (fun j => w j • v)).val = _
  ext e d
  rw [biEncode_coe, coeff_pair, encode_coe, encode_coe]
  simp only [coeff_sum, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_pair,
    Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

def biSubstitute (A : Matrix (Fin 2) (Fin 2) ℂ) : BiPoly →ₐ[ℂ] BiPoly :=
  ((MvPolynomial.aeval (fun j => ∑ i : Fin 2, C (C (A i j)) * X i) :
    BiPoly →ₐ[Poly] BiPoly).restrictScalars ℂ).comp
    (MvPolynomial.mapAlgHom (substitute A))

@[simp] theorem biSubstitute_pair (A : Matrix (Fin 2) (Fin 2) ℂ) (p q : Poly) :
    biSubstitute A (pair p q) = pair (substitute A p) (substitute A q) := by
  have h : (biSubstitute A).comp (MvPolynomial.mapAlgHom (Algebra.ofId ℂ Poly)) =
      (MvPolynomial.mapAlgHom (Algebra.ofId ℂ Poly)).comp (substitute A) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp [biSubstitute, substitute_X, Fin.sum_univ_two]
  simp only [pair, map_mul]
  rw [show biSubstitute A (C p) = C (substitute A p) by
    simp [biSubstitute]]
  exact congrArg (fun f : Poly →ₐ[ℂ] BiPoly => C (substitute A p) * f q) h

theorem bi_mul {n m a b : ℕ} {p q : BiPoly}
    (hp : p ∈ biHomogeneous n m) (hq : q ∈ biHomogeneous a b) :
    p*q ∈ biHomogeneous (n+a) (m+b) := by
  classical
  refine ⟨hp.1.mul hq.1, ?_⟩
  intro e
  rw [coeff_mul]
  exact IsHomogeneous.sum _ _ _ (fun ij _ => (hp.2 ij.1).mul (hq.2 ij.2))

theorem bi_one : (1 : BiPoly) ∈ biHomogeneous 0 0 := by
  refine ⟨isHomogeneous_one _ _, ?_⟩
  intro e
  classical
  by_cases h : e = 0
  · subst e; simp [coeff_one, isHomogeneous_one]
  · simp [coeff_one, h, isHomogeneous_zero]

theorem bi_pow {n m : ℕ} {p : BiPoly} (hp : p ∈ biHomogeneous n m) (r : ℕ) :
    p^r ∈ biHomogeneous (n*r) (m*r) := by
  induction r with
  | zero => simpa using bi_one
  | succ r ih => simpa [pow_succ, Nat.mul_succ] using bi_mul ih hp

theorem biSubstitute_mem (n m : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (p : BiHomogeneous n m) : biSubstitute A p.val ∈ biHomogeneous n m := by
  have he := congrArg Subtype.val (biEncode_biDecode n m p)
  rw [biEncode_coe] at he
  rw [← he]
  simp only [map_sum, map_smul, biSubstitute_pair]
  apply Submodule.sum_mem
  intro j _
  apply Submodule.sum_mem
  intro i _
  exact (biHomogeneous n m).smul_mem _ (pair_mem n m
    ⟨_, substitute_homogeneous A n (monomialVector n i)⟩
    ⟨_, substitute_homogeneous A m (monomialVector m j)⟩)

theorem tensorCoordinates_action (n m : ℕ) (U : SU2) (v : Vec n ⊗[ℂ] Vec m) :
    (tensorCoordinates n m (TensorProduct.map (action n U) (action m U) v)).val =
      biSubstitute U.val (tensorCoordinates n m v).val := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul v w =>
    simp only [TensorProduct.map_tmul, tensorCoordinates_tmul, biSubstitute_pair]
    congr 1
    · exact congrArg Subtype.val (encode_decode n (polynomialAction n U (encode n v)))
    · exact congrArg Subtype.val (encode_decode m (polynomialAction m U (encode m w)))
  | add v w hv hw => simpa [map_add] using congrArg₂ (· + ·) hv hw

def delta : BiPoly := pair (X 0) (X 1) - pair (X 1) (X 0)

theorem delta_mem : delta ∈ biHomogeneous 1 1 :=
  (biHomogeneous 1 1).sub_mem
    (pair_mem 1 1 ⟨X 0, isHomogeneous_X _ _⟩ ⟨X 1, isHomogeneous_X _ _⟩)
    (pair_mem 1 1 ⟨X 1, isHomogeneous_X _ _⟩ ⟨X 0, isHomogeneous_X _ _⟩)

theorem biSubstitute_delta (A : Matrix (Fin 2) (Fin 2) ℂ) :
    biSubstitute A delta = A.det • delta := by
  simp only [delta, map_sub, biSubstitute_pair]
  simp [substitute_X, Fin.sum_univ_two, pair, Matrix.det_fin_two, Algebra.smul_def]
  ring

theorem delta_invariant (U : SU2) : biSubstitute U.val delta = delta := by
  rw [biSubstitute_delta, U.property.2, one_smul]

def polarizationSubstitution : Poly →ₐ[ℂ] Polynomial BiPoly :=
  MvPolynomial.aeval (fun i => Polynomial.C (C (X i)) + Polynomial.C (X i) * Polynomial.X)

def polarization (b : ℕ) : Poly →ₗ[ℂ] BiPoly :=
  ((Polynomial.lcoeff BiPoly b).restrictScalars ℂ).comp polarizationSubstitution.toLinearMap

theorem polarizationSubstitution_natural (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (Polynomial.mapAlgHom (biSubstitute A)).comp polarizationSubstitution =
      polarizationSubstitution.comp (substitute A) := by
  apply MvPolynomial.algHom_ext
  intro j
  simp [polarizationSubstitution, biSubstitute, substitute_X, Fin.sum_univ_two]
  ring

theorem polarization_natural (A : Matrix (Fin 2) (Fin 2) ℂ) (b : ℕ) (p : Poly) :
    biSubstitute A (polarization b p) = polarization b (substitute A p) := by
  have h := congrArg (fun f : Poly →ₐ[ℂ] Polynomial BiPoly => (f p).coeff b)
    (polarizationSubstitution_natural A)
  simpa [polarization, Polynomial.coeff_mapAlgHom_apply] using h

def weightedSeries (d : ℕ) : Submodule ℂ (Polynomial BiPoly) where
  carrier := {F | ∀ k, F.coeff k ∈ biHomogeneous (d-k) k ∧ (d<k → F.coeff k=0)}
  zero_mem' := by simp
  add_mem' hF hG := by
    intro k
    exact ⟨by simpa using (biHomogeneous (d-k) k).add_mem (hF k).1 (hG k).1,
      fun hk => by simp [(hF k).2 hk, (hG k).2 hk]⟩
  smul_mem' c F hF := by
    intro k
    exact ⟨by simpa using (biHomogeneous (d-k) k).smul_mem c (hF k).1,
      fun hk => by simp [(hF k).2 hk]⟩

theorem weightedSeries_mul {a b : ℕ} {F G : Polynomial BiPoly}
    (hF : F ∈ weightedSeries a) (hG : G ∈ weightedSeries b) :
    F*G ∈ weightedSeries (a+b) := by
  intro k
  rw [Polynomial.coeff_mul]
  constructor
  · apply Submodule.sum_mem
    intro ij hij
    have hsum : ij.1+ij.2=k := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    by_cases hi : a < ij.1
    · simp [(hF ij.1).2 hi]
    by_cases hj : b < ij.2
    · simp [(hG ij.2).2 hj]
    have he : (a-ij.1)+(b-ij.2) = a+b-k := by omega
    simpa only [he, hsum] using bi_mul (hF ij.1).1 (hG ij.2).1
  · intro hk
    apply Finset.sum_eq_zero
    intro ij hij
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    by_cases hi : a < ij.1
    · simp [(hF ij.1).2 hi]
    have hj : b < ij.2 := by omega
    simp [(hG ij.2).2 hj]

theorem weightedSeries_one : (1 : Polynomial BiPoly) ∈ weightedSeries 0 := by
  intro k
  by_cases hk : k=0
  · subst k; simpa using And.intro bi_one (by omega : ¬(0<0))
  · simp [Polynomial.coeff_one, hk]

theorem weightedSeries_pow {a : ℕ} {F : Polynomial BiPoly}
    (hF : F ∈ weightedSeries a) (r : ℕ) : F^r ∈ weightedSeries (a*r) := by
  induction r with
  | zero => simpa using weightedSeries_one
  | succ r ih => simpa [pow_succ, Nat.mul_succ] using weightedSeries_mul ih hF

theorem weightedSeries_variable (i : Fin 2) :
    polarizationSubstitution (X i) ∈ weightedSeries 1 := by
  have hX : (C (X i) : BiPoly) ∈ biHomogeneous 1 0 := by
    simpa [pair] using pair_mem 1 0 ⟨X i, isHomogeneous_X _ _⟩ ⟨1, isHomogeneous_one _ _⟩
  have hY : (X i : BiPoly) ∈ biHomogeneous 0 1 := by
    simpa [pair] using pair_mem 0 1 ⟨1, isHomogeneous_one _ _⟩ ⟨X i, isHomogeneous_X _ _⟩
  intro k
  rcases k with _ | k
  · simpa [polarizationSubstitution] using hX
  rcases k with _ | k
  · simpa [polarizationSubstitution] using hY
  · simp [polarizationSubstitution]

theorem weightedSeries_monomial (n : ℕ) (i : Fin (n + 1)) :
    polarizationSubstitution (monomialVector n i).val ∈ weightedSeries n := by
  rw [monomialVector_coe, map_mul, map_pow, map_pow]
  simpa [Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt)] using
    weightedSeries_mul (weightedSeries_pow (weightedSeries_variable 0) (n-i))
      (weightedSeries_pow (weightedSeries_variable 1) i)

theorem weightedSeries_homogeneous (n : ℕ) (p : Homogeneous n) :
    polarizationSubstitution p.val ∈ weightedSeries n := by
  have he := congrArg Subtype.val (encode_decode n p)
  rw [encode_coe] at he
  rw [← he]
  simp only [map_sum, map_smul]
  apply Submodule.sum_mem
  intro i _
  exact (weightedSeries n).smul_mem _ (weightedSeries_monomial n i)

theorem polarization_mem (n b : ℕ) (p : Homogeneous n) :
    polarization b p.val ∈ biHomogeneous (n-b) b :=
  (weightedSeries_homogeneous n p b).1

def degree (n m r : ℕ) : ℕ := n+m-2*r

def rawPolynomialMap (n m r : ℕ) : Vec (degree n m r) →ₗ[ℂ] BiPoly :=
  (LinearMap.mulLeft ℂ (delta^r)).comp ((polarization (m-r)).comp
    ((Homogeneous (degree n m r)).subtype.comp (encode (degree n m r))))

theorem rawPolynomialMap_mem (n m r : ℕ) (hn : r ≤ n) (hm : r ≤ m)
    (v : Vec (degree n m r)) : rawPolynomialMap n m r v ∈ biHomogeneous n m := by
  have h := bi_mul (bi_pow delta_mem r)
    (polarization_mem (degree n m r) (m-r) (encode (degree n m r) v))
  have h1 : 1*r + (degree n m r-(m-r)) = n := by unfold degree; omega
  have h2 : 1*r + (m-r) = m := by omega
  simpa only [h1,h2] using! h

def rawInjection (n m r : ℕ) (hn : r ≤ n) (hm : r ≤ m) :
    Vec (degree n m r) →ₗ[ℂ] (Vec n ⊗[ℂ] Vec m) :=
  (tensorCoordinates n m).symm.toLinearMap.comp
    ((rawPolynomialMap n m r).codRestrict _ (rawPolynomialMap_mem n m r hn hm))

@[simp] theorem tensorCoordinates_rawInjection (n m r : ℕ) (hn : r ≤ n) (hm : r ≤ m)
    (v : Vec (degree n m r)) :
    (tensorCoordinates n m (rawInjection n m r hn hm v)).val = rawPolynomialMap n m r v := by
  simp [rawInjection]

theorem rawInjection_equivariant (n m r : ℕ) (hn : r ≤ n) (hm : r ≤ m)
    (U : SU2) (v : Vec (degree n m r)) :
    rawInjection n m r hn hm (action (degree n m r) U v) =
      TensorProduct.map (action n U) (action m U) (rawInjection n m r hn hm v) := by
  apply (tensorCoordinates n m).injective
  apply Subtype.ext
  rw [tensorCoordinates_rawInjection, tensorCoordinates_action,
    tensorCoordinates_rawInjection]
  change delta^r * polarization (m-r) (encode _ (action _ U v)).val =
    biSubstitute U.val (delta^r * polarization (m-r) (encode _ v).val)
  rw [map_mul, map_pow, delta_invariant, polarization_natural]
  congr 2
  exact congrArg Subtype.val (encode_decode _ (polynomialAction _ U (encode _ v)))

def rawIntertwiner (n m r : ℕ) (hn : r ≤ n) (hm : r ≤ m) :
    Representation.IntertwiningMap (representation (degree n m r))
      (Representation.tprod (representation n) (representation m)) :=
  { rawInjection n m r hn hm with
    isIntertwining' U := by
      apply LinearMap.ext
      intro v
      exact rawInjection_equivariant n m r hn hm U v }

theorem coefficient_linear_power (a b : BiPoly) (d k : ℕ) :
    ((Polynomial.C a + Polynomial.C b * Polynomial.X)^d).coeff k =
      a^(d-k) * (d.choose k : BiPoly) * b^k := by
  calc
    _ = (((Polynomial.X + Polynomial.C a)^d).comp
      (Polynomial.C b * Polynomial.X)).coeff k := by simp [add_comm]
    _ = (((Polynomial.X + Polynomial.C a)^d).coeff k) * b^k :=
      Polynomial.comp_C_mul_X_coeff
    _ = _ := by rw [Polynomial.coeff_X_add_C_pow]

theorem polarization_highest (d b : ℕ) :
    polarization b ((X 0 : Poly)^d) =
      (d.choose b : ℂ) • pair ((X 0)^(d-b)) ((X 0)^b) := by
  change (polarizationSubstitution ((X 0)^d)).coeff b = _
  rw [map_pow]
  simp only [polarizationSubstitution, aeval_X]
  rw [coefficient_linear_power]
  simp [pair, Algebra.smul_def]
  ring

theorem rawPolynomialMap_highest (n m r : ℕ) :
    rawPolynomialMap n m r (SU2PolynomialIrreducibility.basisVector (degree n m r) 0) =
      delta^r * ((degree n m r).choose (m-r) : ℂ) •
        pair ((X 0)^(degree n m r-(m-r))) ((X 0)^(m-r)) := by
  change delta^r * polarization (m-r)
    (encode _ (SU2PolynomialIrreducibility.basisVector _ 0)).val = _
  rw [SU2PolynomialIrreducibility.encode_basisVector, monomialVector_coe]
  simpa using congrArg (delta^r * ·) (polarization_highest (degree n m r) (m-r))

def witnessEvaluation : BiPoly →+* ℂ :=
  (MvPolynomial.eval ![1,1]).comp (MvPolynomial.map (MvPolynomial.eval ![1,0]))

theorem witnessEvaluation_highest (n m r : ℕ) :
    witnessEvaluation
      (rawPolynomialMap n m r (SU2PolynomialIrreducibility.basisVector (degree n m r) 0)) =
      ((degree n m r).choose (m-r) : ℂ) := by
  rw [rawPolynomialMap_highest]
  simp [witnessEvaluation, delta, pair, Algebra.smul_def]

theorem component_choose_pos (n m r : ℕ) (hn : r ≤ n) (hm : r ≤ m) :
    0 < (degree n m r).choose (m-r) := by
  apply Nat.choose_pos
  unfold degree
  omega

theorem rawIntertwiner_ne_zero (n m r : ℕ) (hn : r ≤ n) (hm : r ≤ m) :
    rawIntertwiner n m r hn hm ≠ 0 := by
  intro h
  have hv := congrArg (fun f : Representation.IntertwiningMap (representation (degree n m r))
      (Representation.tprod (representation n) (representation m)) =>
    witnessEvaluation (tensorCoordinates n m (f
      (SU2PolynomialIrreducibility.basisVector (degree n m r) 0))).val) h
  change witnessEvaluation (tensorCoordinates n m
    (rawInjection n m r hn hm
      (SU2PolynomialIrreducibility.basisVector (degree n m r) 0))).val = _ at hv
  rw [tensorCoordinates_rawInjection, witnessEvaluation_highest] at hv
  have hnz : ((degree n m r).choose (m-r) : ℂ) ≠ 0 := by
    exact_mod_cast (component_choose_pos n m r hn hm).ne'
  change ((degree n m r).choose (m-r) : ℂ) =
    witnessEvaluation (tensorCoordinates n m (0 : Vec n ⊗[ℂ] Vec m)).val at hv
  exact hnz (by simpa using hv)

theorem rawInjection_injective (n m r : ℕ) (hn : r ≤ n) (hm : r ≤ m) :
    Function.Injective (rawInjection n m r hn hm) := by
  letI := SU2PolynomialIrreducibility.representation_irreducible (degree n m r)
  exact (Representation.IsIrreducible.injective_or_eq_zero
    (rawIntertwiner n m r hn hm)).resolve_right
    (rawIntertwiner_ne_zero n m r hn hm)

def tensorNormalization (n m : ℕ) : (Vec n ⊗[ℂ] Vec m) ≃ₗ[ℂ] (Vec n ⊗[ℂ] Vec m) :=
  TensorProduct.congr (normalization n) (normalization m)

theorem tensorNormalization_intertwines (n m : ℕ) (U : SU2) (v : Vec n ⊗[ℂ] Vec m) :
    tensorNormalization n m (TensorProduct.map (normalizedAction n U) (normalizedAction m U) v) =
      TensorProduct.map (action n U) (action m U) (tensorNormalization n m v) := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul v w => simp [tensorNormalization, TensorProduct.map_tmul, normalization_intertwines]
  | add v w hv hw => simpa [map_add] using congrArg₂ (· + ·) hv hw

def injection (n m r : ℕ) (hn : r ≤ n) (hm : r ≤ m) :
    Vec (degree n m r) →ₗ[ℂ] (Vec n ⊗[ℂ] Vec m) :=
  (tensorNormalization n m).symm.toLinearMap.comp
    ((rawInjection n m r hn hm).comp (normalization (degree n m r)).toLinearMap)

theorem injection_injective (n m r : ℕ) (hn : r ≤ n) (hm : r ≤ m) :
    Function.Injective (injection n m r hn hm) := by
  have h := (tensorNormalization n m).symm.injective.comp
    ((rawInjection_injective n m r hn hm).comp (normalization (degree n m r)).injective)
  exact h

theorem injection_equivariant (n m r : ℕ) (hn : r ≤ n) (hm : r ≤ m)
    (U : SU2) (v : Vec (degree n m r)) :
    injection n m r hn hm (normalizedAction (degree n m r) U v) =
      TensorProduct.map (normalizedAction n U) (normalizedAction m U)
        (injection n m r hn hm v) := by
  apply (tensorNormalization n m).injective
  simp only [injection, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, tensorNormalization_intertwines, normalization_intertwines]
  exact rawInjection_equivariant n m r hn hm U _

def intertwiner (n m r : ℕ) (hn : r ≤ n) (hm : r ≤ m) :
    Representation.IntertwiningMap (normalizedRepresentation (degree n m r))
      (Representation.tprod (normalizedRepresentation n) (normalizedRepresentation m)) :=
  { injection n m r hn hm with
    isIntertwining' U := by
      apply LinearMap.ext
      intro v
      exact injection_equivariant n m r hn hm U v }

def highestProjection : BiPoly →+* Poly := MvPolynomial.map (MvPolynomial.eval ![1,0])

theorem highestProjection_coeff (n m : ℕ) (p : BiHomogeneous n m) (e : Fin 2 →₀ ℕ) :
    (highestProjection p.val).coeff e = (p.val.coeff e).coeff (exponent n 0) := by
  rw [highestProjection, coeff_map]
  let q : Homogeneous n := ⟨p.val.coeff e, p.property.2 e⟩
  have h := SU2PolynomialIrreducibility.eval_encode_highest n (decode n q)
  rw [encode_decode] at h
  exact h

theorem highestProjection_image (n m r : ℕ) (hm : r ≤ m) :
    highestProjection
      (rawPolynomialMap n m r (SU2PolynomialIrreducibility.basisVector (degree n m r) 0)) =
      ((degree n m r).choose (m-r) : ℂ) • (monomialVector m ⟨r, by omega⟩).val := by
  rw [rawPolynomialMap_highest]
  simp [highestProjection, delta, pair, Algebra.smul_def, monomialVector_coe]
  ring

theorem highest_image_coefficient (n m r : ℕ) (hn : r ≤ n) (hm : r ≤ m) :
    ((rawPolynomialMap n m r (SU2PolynomialIrreducibility.basisVector (degree n m r) 0)).coeff
      (exponent m ⟨r, by omega⟩)).coeff (exponent n 0) =
      ((degree n m r).choose (m-r) : ℂ) := by
  have h := congrArg (fun p : Poly => p.coeff (exponent m ⟨r, by omega⟩))
    (highestProjection_image n m r hm)
  rw [highestProjection_coeff n m ⟨_, rawPolynomialMap_mem n m r hn hm _⟩] at h
  simpa [monomialVector, coeff_monomial] using h

def entries (n m : ℕ) : (Vec n ⊗[ℂ] Vec m) ≃ₗ[ℂ] BiVec n m :=
  TensorProduct.piScalarRight ℂ ℂ (Vec n) (Fin (m + 1))

theorem entries_rawInjection (n m r : ℕ) (hn : r ≤ n) (hm : r ≤ m)
    (v : Vec (degree n m r)) (i : Fin (n + 1)) (j : Fin (m + 1)) :
    entries n m (rawInjection n m r hn hm v) j i =
      ((rawPolynomialMap n m r v).coeff (exponent m j)).coeff (exponent n i) := by
  simp [tensorCoordinates, biCoordinates, rawInjection, entries, biDecode]

theorem entries_tensorNormalization (n m : ℕ) (v : Vec n ⊗[ℂ] Vec m)
    (i : Fin (n + 1)) (j : Fin (m + 1)) :
    entries n m (tensorNormalization n m v) j i = scale n i * scale m j * entries n m v j i := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul v w => simp [tensorNormalization, entries, normalization_apply]; ring
  | add v w hv hw => simp [map_add, hv, hw]; ring

theorem entries_injection (n m r : ℕ) (hn : r ≤ n) (hm : r ≤ m)
    (v : Vec (degree n m r)) (i : Fin (n + 1)) (j : Fin (m + 1)) :
    entries n m (injection n m r hn hm v) j i =
      ((rawPolynomialMap n m r (normalization (degree n m r) v)).coeff
        (exponent m j)).coeff (exponent n i) / (scale n i * scale m j) := by
  have h := entries_tensorNormalization n m (injection n m r hn hm v) i j
  simp only [injection, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, entries_rawInjection] at h
  apply (eq_div_iff (mul_ne_zero (scale_ne_zero n i) (scale_ne_zero m j))).2
  simpa [mul_comm] using! h.symm

theorem polarization_zero (p : Poly) : polarization 0 p = C p := by
  have h : ((Polynomial.aeval (0 : BiPoly)).restrictScalars ℂ).comp
      polarizationSubstitution = IsScalarTower.toAlgHom ℂ Poly BiPoly := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [polarizationSubstitution]
  have hh := congrArg (fun f : Poly →ₐ[ℂ] BiPoly => f p) h
  simpa [polarization, Polynomial.coeff_zero_eq_aeval_zero] using hh

theorem weightedSeries_natDegree {d : ℕ} {F : Polynomial BiPoly}
    (hF : F ∈ weightedSeries d) : F.natDegree ≤ d := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  exact (hF k).2 hk

theorem polarization_variable_power (d b : ℕ) (i : Fin 2) :
    polarization b ((X i : Poly)^d) =
      (d.choose b : ℂ) • pair ((X i)^(d-b)) ((X i)^b) := by
  change (polarizationSubstitution ((X i)^d)).coeff b = _
  rw [map_pow]
  simp only [polarizationSubstitution, aeval_X]
  rw [coefficient_linear_power]
  simp [pair, Algebra.smul_def]
  ring

theorem polarization_top (n : ℕ) (p : Homogeneous n) :
    polarization n p.val = MvPolynomial.map C p.val := by
  have hm (i : Fin (n + 1)) : polarization n (monomialVector n i).val =
      MvPolynomial.map C (monomialVector n i).val := by
    change (polarizationSubstitution (monomialVector n i).val).coeff n = _
    rw [monomialVector_coe, map_mul, map_pow, map_pow]
    have hn : n = (n-i)+(i:ℕ) := (Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt)).symm
    conv_lhs => arg 2; rw [hn]
    have h0 : (polarizationSubstitution (X 0)^(n-i)).natDegree ≤ n-i := by
      simpa using weightedSeries_natDegree
        (weightedSeries_pow (weightedSeries_variable 0) (n-i))
    have h1 : (polarizationSubstitution (X 1)^(i:ℕ)).natDegree ≤ i := by
      simpa using weightedSeries_natDegree
        (weightedSeries_pow (weightedSeries_variable 1) i)
    rw [Polynomial.coeff_mul_add_eq_of_natDegree_le h0 h1]
    simp [polarizationSubstitution, coefficient_linear_power]
  have he := congrArg Subtype.val (encode_decode n p)
  rw [encode_coe] at he
  rw [← he]
  simp only [map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [hm]
  simp [Algebra.smul_def]

theorem raw_zero_right (n : ℕ) (v : Vec n) :
    rawInjection n 0 0 (Nat.zero_le _) (Nat.zero_le _) v =
      v ⊗ₜ[ℂ] SU2PolynomialIrreducibility.basisVector 0 0 := by
  apply (tensorCoordinates n 0).injective
  apply Subtype.ext
  rw [tensorCoordinates_rawInjection n 0 0 (Nat.zero_le _) (Nat.zero_le _) v, tensorCoordinates_tmul,
    SU2PolynomialIrreducibility.encode_basisVector]
  change delta^0 * polarization 0 (encode n v).val = _
  simp [polarization_zero, monomialVector_coe, pair]

theorem encode_cast (n m : ℕ) (h : n = m) (v : Vec n) :
    (encode n v).val = (encode m (fun j => v ⟨j, by omega⟩)).val := by
  subst m
  rfl

theorem raw_zero_left (m : ℕ) (v : Vec (degree 0 m 0)) :
    rawInjection 0 m 0 (Nat.zero_le _) (Nat.zero_le _) v =
      SU2PolynomialIrreducibility.basisVector 0 0 ⊗ₜ[ℂ]
        (fun j : Fin (m + 1) => v ⟨j, by simpa [degree] using j.isLt⟩) := by
  apply (tensorCoordinates 0 m).injective
  apply Subtype.ext
  rw [tensorCoordinates_rawInjection, tensorCoordinates_tmul,
    SU2PolynomialIrreducibility.encode_basisVector]
  have he : (encode (degree 0 m 0) v).val =
      (encode m (fun j : Fin (m + 1) => v ⟨j, by simpa [degree] using j.isLt⟩)).val := by
    exact encode_cast _ _ (by simp [degree]) v
  change delta^0 * polarization (m-0) (encode _ v).val = _
  rw [he]
  simp [polarization_top, monomialVector_coe, pair]

theorem normalization_basisVector (n : ℕ) (k : Fin (n + 1)) :
    normalization n (SU2PolynomialIrreducibility.basisVector n k) =
      scale n k • SU2PolynomialIrreducibility.basisVector n k := by
  classical
  ext i
  by_cases h : i=k
  · subst i; simp [normalization_apply, SU2PolynomialIrreducibility.basisVector]
  · simp [normalization_apply, SU2PolynomialIrreducibility.basisVector, h]

theorem determinant_negative_control :
    biSubstitute (!![2,0;0,1]) delta = (2:ℂ) • delta ∧
      biSubstitute (!![2,0;0,1]) delta ≠ delta := by
  constructor
  · rw [biSubstitute_delta]; norm_num [Matrix.det_fin_two]
  · rw [biSubstitute_delta]
    intro h
    have he := congrArg witnessEvaluation h
    norm_num [Matrix.det_fin_two, witnessEvaluation, delta, pair, Algebra.smul_def] at he

theorem rawPolynomialMap_basis (n m r : ℕ) (k : Fin (degree n m r + 1)) :
    rawPolynomialMap n m r (SU2PolynomialIrreducibility.basisVector (degree n m r) k) =
      delta^r * polarization (m-r) (monomialVector (degree n m r) k).val := by
  change delta^r * polarization (m-r)
    (encode _ (SU2PolynomialIrreducibility.basisVector _ k)).val = _
  rw [SU2PolynomialIrreducibility.encode_basisVector]

theorem entries_injection_basis (n m r : ℕ) (hn : r ≤ n) (hm : r ≤ m)
    (k : Fin (degree n m r + 1)) (i : Fin (n + 1)) (j : Fin (m + 1)) :
    entries n m (injection n m r hn hm
      (SU2PolynomialIrreducibility.basisVector (degree n m r) k)) j i =
      scale (degree n m r) k *
        ((delta^r * polarization (m-r) (monomialVector (degree n m r) k).val).coeff
          (exponent m j)).coeff (exponent n i) /
        (scale n i * scale m j) := by
  rw [entries_injection, normalization_basisVector, map_smul, rawPolynomialMap_basis]
  simp [AddMonoidAlgebra.coeff_smul]

theorem singlet_entries (i j : Fin 2) :
    entries 1 1 (injection 1 1 1 (by omega) (by omega)
      (SU2PolynomialIrreducibility.basisVector 0 0)) j i =
      if i=0 ∧ j=1 then 1 else if i=1 ∧ j=0 then -1 else 0 := by
  have h := entries_injection_basis 1 1 1 (by omega) (by omega) 0 i j
  simp only [monomialVector_coe] at h
  fin_cases i <;> fin_cases j <;>
    simpa [degree, scale, polarization_zero, monomialVector_coe, delta, pair,
      exponent, coeff_C_mul, AddMonoidAlgebra.coeff_sub] using! h

theorem polarization_pair_variables (i j : Fin 2) :
    polarization 1 ((X i : Poly)*X j) = pair (X i) (X j) + pair (X j) (X i) := by
  simp [polarization, polarizationSubstitution, Polynomial.mul_coeff_one, pair]
  ring

theorem triplet_entries (k : Fin 3) (i j : Fin 2) :
    entries 1 1 (injection 1 1 0 (by omega) (by omega)
      (SU2PolynomialIrreducibility.basisVector 2 k)) j i =
      if k=0 then (if i=0 ∧ j=0 then 2 else 0)
      else if k=1 then (if i≠j then sqrtTwo else 0)
      else (if i=1 ∧ j=1 then 2 else 0) := by
  have h := entries_injection_basis 1 1 0 (by omega) (by omega) k i j
  rw [monomialVector_coe (degree 1 1 0) k] at h
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    norm_num [degree, scale, monomialVector_coe, polarization_variable_power,
      polarization_pair_variables, pair, exponent, coeff_C_mul, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply,
      sqrtTwo] at h ⊢ <;>
    norm_num [Finsupp.single_zero, coeff_X, coeff_C] at h <;>
    norm_num [Finsupp.ext_iff, Fin.forall_fin_two, Finsupp.single_apply,
      coeff_one, coeff_X] at h <;> exact h

def tensorCoefficientNormSq (n m : ℕ) (v : Vec n ⊗[ℂ] Vec m) : ℝ :=
  ∑ j, ∑ i, Complex.normSq (entries n m v j i)

theorem singlet_norm_control :
    tensorCoefficientNormSq 1 1 (injection 1 1 1 (by omega) (by omega)
      (SU2PolynomialIrreducibility.basisVector 0 0)) = 2 := by
  change (∑ j : Fin 2, ∑ i : Fin 2, Complex.normSq (entries 1 1
    (injection 1 1 1 (by omega) (by omega)
      (SU2PolynomialIrreducibility.basisVector 0 0)) j i)) = 2
  simp only [Fin.sum_univ_two, singlet_entries]
  norm_num

theorem triplet_norm_control :
    tensorCoefficientNormSq 1 1 (injection 1 1 0 (by omega) (by omega)
      (SU2PolynomialIrreducibility.basisVector 2 0)) = 4 := by
  change (∑ j : Fin 2, ∑ i : Fin 2, Complex.normSq (entries 1 1
    (injection 1 1 0 (by omega) (by omega)
      (SU2PolynomialIrreducibility.basisVector 2 0)) j i)) = 4
  simp only [Fin.sum_univ_two, triplet_entries]
  norm_num

theorem tensorCoefficientNormSq_eq (n m : ℕ) (v : Vec n ⊗[ℂ] Vec m) :
    tensorCoefficientNormSq n m v =
      ‖(WithLp.toLp 2 (fun ij : Fin (n + 1) × Fin (m + 1) =>
        entries n m v ij.2 ij.1) : EuclideanSpace ℂ _)‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  change (∑ j, ∑ i, Complex.normSq (entries n m v j i)) =
    ∑ ij : Fin (n + 1) × Fin (m + 1), ‖entries n m v ij.2 ij.1‖^2
  simp only [Complex.sq_norm]
  rw [← Finset.univ_product_univ, Finset.sum_product]
  exact Finset.sum_comm

theorem injection_apply (n m r : ℕ) (hn : r ≤ n) (hm : r ≤ m)
    (v : Vec (degree n m r)) : injection n m r hn hm v =
      (tensorNormalization n m).symm
        (rawInjection n m r hn hm (normalization (degree n m r) v)) := rfl

theorem zero_right (n : ℕ) (v : Vec n) :
    injection n 0 0 (Nat.zero_le _) (Nat.zero_le _) v =
      v ⊗ₜ[ℂ] SU2PolynomialIrreducibility.basisVector 0 0 := by
  rw [injection_apply n 0 0 (Nat.zero_le _) (Nat.zero_le _) v]
  apply (tensorNormalization n 0).injective
  rw [LinearEquiv.apply_symm_apply, raw_zero_right n (normalization (degree n 0 0) v)]
  change normalization n v ⊗ₜ[ℂ] SU2PolynomialIrreducibility.basisVector 0 0 =
    normalization n v ⊗ₜ[ℂ] normalization 0 (SU2PolynomialIrreducibility.basisVector 0 0)
  rw [normalization_basisVector, scale_zero, one_smul]

theorem component_circle_weight (n m r : ℕ) (hn : r ≤ n) (hm : r ≤ m)
    (t : ℝ) (k : Fin (degree n m r + 1)) :
    TensorProduct.map (normalizedAction n (SpecialUnitaryGroup.SU2.u1Subgroup t))
      (normalizedAction m (SpecialUnitaryGroup.SU2.u1Subgroup t))
      (injection n m r hn hm (SU2PolynomialIrreducibility.basisVector _ k)) =
      Complex.exp (((degree n m r : ℂ)-2*k.val)*t*Complex.I) •
        injection n m r hn hm (SU2PolynomialIrreducibility.basisVector _ k) := by
  rw [← injection_equivariant]
  have h : normalizedAction (degree n m r) (SpecialUnitaryGroup.SU2.u1Subgroup t)
      (SU2PolynomialIrreducibility.basisVector _ k) =
      Complex.exp (((degree n m r : ℂ)-2*k.val)*t*Complex.I) •
        SU2PolynomialIrreducibility.basisVector _ k := by
    ext j
    rw [normalized_circle_weights]
    by_cases hj : j=k
    · subst j; simp [SU2PolynomialIrreducibility.basisVector]
    · simp [SU2PolynomialIrreducibility.basisVector, hj]
  rw [h, map_smul]

theorem component_central_parity (n m r : ℕ) (hn : r ≤ n) (hm : r ≤ m)
    (v : Vec (degree n m r)) :
    TensorProduct.map (normalizedAction n SpecialUnitaryGroup.SU2.negOne)
      (normalizedAction m SpecialUnitaryGroup.SU2.negOne) (injection n m r hn hm v) =
      (-1:ℂ)^(degree n m r) • injection n m r hn hm v := by
  rw [← injection_equivariant, normalized_central_parity, map_smul]

theorem zero_component_nonzero :
    injection 0 0 0 (by omega) (by omega)
      (SU2PolynomialIrreducibility.basisVector 0 0) ≠ 0 := by
  apply (map_ne_zero_iff _ (injection_injective 0 0 0 (by omega) (by omega))).2
  exact SU2PolynomialIrreducibility.basisVector_ne_zero 0 0

assert_pure_kernel biHomogeneous
assert_pure_kernel BiHomogeneous
assert_pure_kernel BiVec
assert_pure_kernel pair_mem
assert_pure_kernel biMonomial
assert_pure_kernel biEncode
assert_pure_kernel biDecode
assert_pure_kernel biDecode_biEncode
assert_pure_kernel biEncode_biDecode
assert_pure_kernel biCoordinates
assert_pure_kernel tensorCoordinates
assert_pure_kernel biEncode_coe
assert_pure_kernel tensorCoordinates_tmul
assert_pure_kernel biSubstitute
assert_pure_kernel biSubstitute_pair
assert_pure_kernel bi_mul
assert_pure_kernel bi_one
assert_pure_kernel bi_pow
assert_pure_kernel biSubstitute_mem
assert_pure_kernel tensorCoordinates_action
assert_pure_kernel delta
assert_pure_kernel delta_mem
assert_pure_kernel biSubstitute_delta
assert_pure_kernel delta_invariant
assert_pure_kernel polarizationSubstitution
assert_pure_kernel polarization
assert_pure_kernel polarizationSubstitution_natural
assert_pure_kernel polarization_natural
assert_pure_kernel weightedSeries
assert_pure_kernel weightedSeries_mul
assert_pure_kernel weightedSeries_one
assert_pure_kernel weightedSeries_pow
assert_pure_kernel weightedSeries_variable
assert_pure_kernel weightedSeries_monomial
assert_pure_kernel weightedSeries_homogeneous
assert_pure_kernel polarization_mem
assert_pure_kernel degree
assert_pure_kernel rawPolynomialMap
assert_pure_kernel rawPolynomialMap_mem
assert_pure_kernel rawInjection
assert_pure_kernel tensorCoordinates_rawInjection
assert_pure_kernel rawInjection_equivariant
assert_pure_kernel rawIntertwiner
assert_pure_kernel coefficient_linear_power
assert_pure_kernel polarization_highest
assert_pure_kernel rawPolynomialMap_highest
assert_pure_kernel witnessEvaluation
assert_pure_kernel witnessEvaluation_highest
assert_pure_kernel component_choose_pos
assert_pure_kernel rawIntertwiner_ne_zero
assert_pure_kernel rawInjection_injective
assert_pure_kernel tensorNormalization
assert_pure_kernel tensorNormalization_intertwines
assert_pure_kernel injection
assert_pure_kernel injection_injective
assert_pure_kernel injection_equivariant
assert_pure_kernel intertwiner
assert_pure_kernel highestProjection
assert_pure_kernel highestProjection_coeff
assert_pure_kernel highestProjection_image
assert_pure_kernel highest_image_coefficient
assert_pure_kernel entries
assert_pure_kernel entries_rawInjection
assert_pure_kernel entries_tensorNormalization
assert_pure_kernel entries_injection
assert_pure_kernel polarization_zero
assert_pure_kernel weightedSeries_natDegree
assert_pure_kernel polarization_variable_power
assert_pure_kernel polarization_top
assert_pure_kernel raw_zero_right
assert_pure_kernel encode_cast
assert_pure_kernel raw_zero_left
assert_pure_kernel normalization_basisVector
assert_pure_kernel determinant_negative_control
assert_pure_kernel rawPolynomialMap_basis
assert_pure_kernel entries_injection_basis
assert_pure_kernel singlet_entries
assert_pure_kernel polarization_pair_variables
assert_pure_kernel triplet_entries
assert_pure_kernel tensorCoefficientNormSq
assert_pure_kernel singlet_norm_control
assert_pure_kernel triplet_norm_control
assert_pure_kernel tensorCoefficientNormSq_eq
assert_pure_kernel injection_apply
assert_pure_kernel zero_right
assert_pure_kernel component_circle_weight
assert_pure_kernel component_central_parity
assert_pure_kernel zero_component_nonzero
end PhysProof.SU2PolynomialTensorIntertwiners
