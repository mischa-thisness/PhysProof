import PhysProof.Foundations.QuantumDarwinism.RecordCopiesDecoherence
import PhysProof.QuantumInfo.VonNeumann
import PhysProof.Util.AssertPureKernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Trigonometric

/-! Spin-Environment Decoherence — Unitary spin-star records, 1/(g√N) decay, and QD plateau. -/

noncomputable section

open scoped BigOperators RealInnerProductSpace Matrix ComplexOrder MatrixOrder Kronecker
open Complex Filter Topology Set

namespace PhysProof.QuantumDarwinism.SpinEnvironmentDecoherence

abbrev SpinConfig (N : ℕ) : Type := Fin N → Fin 2

def bitFlip (b : Fin 2) : Fin 2 :=
  if b = 0 then 1 else 0

def zSign (s : Fin 2) : ℝ :=
  if s = 0 then 1 else -1

def sigmaZ : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, -1]

def sigmaX : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 1, 0]

def spinXRot (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos (θ / 2) : ℂ), -I * (Real.sin (θ / 2) : ℂ);
     -I * (Real.sin (θ / 2) : ℂ), (Real.cos (θ / 2) : ℂ)]

def singleSpinX {N : ℕ} (k : Fin N) : Matrix (SpinConfig N) (SpinConfig N) ℂ :=
  Matrix.of fun x y => if y = Function.update x k (bitFlip (x k)) then 1 else 0

def spinStarHamiltonian {N : ℕ} (g : Fin N → ℝ) :
    Matrix (Fin 2 × SpinConfig N) (Fin 2 × SpinConfig N) ℂ :=
  ((1 / 2 : ℂ) • sigmaZ) ⊗ₖ (∑ k : Fin N, (g k : ℂ) • singleSpinX k)

def spinStarUnitaryMat {N : ℕ} (g : Fin N → ℝ) (t : ℝ) :
    Matrix (Fin 2 × SpinConfig N) (Fin 2 × SpinConfig N) ℂ :=
  Matrix.of fun p q =>
    if p.1 = q.1 then ∏ k : Fin N, spinXRot (zSign p.1 * g k * t) (p.2 k) (q.2 k) else 0

private theorem bitFlip_invol (b : Fin 2) : bitFlip (bitFlip b) = b := by
  fin_cases b <;> rfl

private theorem bitFlip_ne (b : Fin 2) : bitFlip b ≠ b := by
  fin_cases b <;> decide

private theorem update_bitFlip_symm {N : ℕ} (k : Fin N) (x y : SpinConfig N) :
    y = Function.update x k (bitFlip (x k)) ↔ x = Function.update y k (bitFlip (y k)) := by
  constructor
  · intro h
    subst h
    ext j
    by_cases hj : j = k
    · subst hj
      simp [bitFlip_invol]
    · simp [hj]
  · intro h
    subst h
    ext j
    by_cases hj : j = k
    · subst hj
      simp [bitFlip_invol]
    · simp [hj]

private theorem sigmaZ_apply (s s' : Fin 2) :
    sigmaZ s s' = if s = s' then (zSign s : ℂ) else 0 := by
  fin_cases s <;> fin_cases s' <;> simp [sigmaZ, zSign]

private theorem sigmaZ_isHermitian : sigmaZ.IsHermitian := by
  ext s s'
  fin_cases s <;> fin_cases s' <;> simp [sigmaZ]

private theorem singleSpinX_isHermitian {N : ℕ} (k : Fin N) :
    (singleSpinX k).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, singleSpinX, Matrix.of_apply]
  split_ifs with h1 h2 h2
  · exact star_one ℂ
  · exact absurd ((update_bitFlip_symm k x y).mpr h1) h2
  · exact absurd ((update_bitFlip_symm k x y).mp h2) h1
  · exact star_zero ℂ

theorem singleSpinX_apply_eq_sigmaX_prod {N : ℕ} (k : Fin N) (x y : SpinConfig N) :
    singleSpinX k x y =
      sigmaX (x k) (y k) * ∏ j ∈ Finset.univ.erase k, if x j = y j then (1 : ℂ) else 0 := by
  simp only [singleSpinX, Matrix.of_apply]
  by_cases h : y = Function.update x k (bitFlip (x k))
  · simp only [h, ite_true]
    have hk : sigmaX (x k) (Function.update x k (bitFlip (x k)) k) = 1 := by
      simp only [Function.update_self]
      generalize x k = a
      fin_cases a <;> simp [sigmaX, bitFlip]
    have hprod : (∏ j ∈ Finset.univ.erase k,
        if x j = Function.update x k (bitFlip (x k)) j then (1 : ℂ) else 0) = 1 := by
      refine Finset.prod_eq_one fun j hj => ?_
      have hjk : j ≠ k := Finset.ne_of_mem_erase hj
      simp [Function.update_of_ne hjk]
    rw [hk, hprod, mul_one]
  · simp only [h, ite_false]
    by_cases hk : y k = bitFlip (x k)
    · have hex : ∃ j : Fin N, j ≠ k ∧ x j ≠ y j := by
        by_contra hall
        push Not at hall
        apply h
        funext j
        by_cases hjk : j = k
        · subst hjk
          simpa using hk
        · simp [Function.update_of_ne hjk, (hall j hjk).symm]
      obtain ⟨j, hjk, hxy⟩ := hex
      have hmem : j ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩
      have hprod : (∏ i ∈ Finset.univ.erase k, if x i = y i then (1 : ℂ) else 0) = 0 :=
        Finset.prod_eq_zero hmem (by simp [hxy])
      rw [hprod, mul_zero]
    · have hsig : sigmaX (x k) (y k) = 0 := by
        generalize ha : x k = a
        generalize hb : y k = b
        rw [ha, hb] at hk
        fin_cases a <;> fin_cases b <;> simp [sigmaX, bitFlip] at hk ⊢
      rw [hsig, zero_mul]

theorem spinStarHamiltonian_isHermitian {N : ℕ} (g : Fin N → ℝ) :
    (spinStarHamiltonian g).IsHermitian := by
  ext ⟨s, x⟩ ⟨s', y⟩
  simp only [Matrix.conjTranspose_apply, spinStarHamiltonian, Matrix.kroneckerMap_apply,
    Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, star_mul', star_sum]
  have hz : star (sigmaZ s' s) = sigmaZ s s' := by
    simpa [Matrix.conjTranspose_apply] using congrFun₂ sigmaZ_isHermitian.eq s s'
  have hx : ∀ k : Fin N, star (singleSpinX k y x) = singleSpinX k x y := fun k => by
    simpa [Matrix.conjTranspose_apply] using congrFun₂ (singleSpinX_isHermitian k).eq x y
  have hhalf : star ((1 / 2 : ℂ)) = (1 / 2 : ℂ) := by norm_num
  have hsum : (∑ k : Fin N, star ((g k : ℂ)) * star (singleSpinX k y x)) =
      ∑ k : Fin N, (g k : ℂ) * singleSpinX k x y := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hx k, Complex.star_def, Complex.conj_ofReal]
  rw [hhalf, hz, hsum]

private theorem spinXRot_zero : spinXRot 0 = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [spinXRot]

private theorem spinXRot_conjTranspose (θ : ℝ) :
    (spinXRot θ)ᴴ = spinXRot (-θ) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp only [Matrix.conjTranspose_apply, spinXRot, Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, neg_div, Real.cos_neg, Real.sin_neg,
      Complex.star_def, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg,
      Complex.ofReal_neg, neg_mul_neg]

private theorem spinXRot_mul (θ₁ θ₂ : ℝ) :
    spinXRot θ₁ * spinXRot θ₂ = spinXRot (θ₁ + θ₂) := by
  ext a b
  have hadd : (θ₁ + θ₂) / 2 = θ₁ / 2 + θ₂ / 2 := by ring
  fin_cases a <;> fin_cases b <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, spinXRot, Fin.zero_eta, Fin.mk_one,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hadd, Real.cos_add, Real.sin_add,
      Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
  · have hI : I * I = -1 := I_mul_I
    linear_combination ((Real.sin (θ₁ / 2) : ℂ) * (Real.sin (θ₂ / 2) : ℂ)) * hI
  · ring
  · ring
  · have hI : I * I = -1 := I_mul_I
    linear_combination ((Real.sin (θ₁ / 2) : ℂ) * (Real.sin (θ₂ / 2) : ℂ)) * hI

private theorem spinXRot_deriv (c t : ℝ) (a b : Fin 2) :
    HasDerivAt (fun τ : ℝ => spinXRot (c * τ) a b)
      ((-I * ((c / 2 : ℝ) : ℂ)) * spinXRot (c * t) (bitFlip a) b) t := by
  have hlin : HasDerivAt (fun τ : ℝ => c * τ / 2) (c / 2) t :=
    (((hasDerivAt_id' t).const_mul c).div_const 2).congr_deriv (by ring)
  have hcos : HasDerivAt (fun τ : ℝ => (Real.cos (c * τ / 2) : ℂ))
      (((-Real.sin (c * t / 2)) * (c / 2) : ℝ) : ℂ) t :=
    hlin.cos.ofReal_comp
  have hsin : HasDerivAt (fun τ : ℝ => (Real.sin (c * τ / 2) : ℂ))
      (((Real.cos (c * t / 2)) * (c / 2) : ℝ) : ℂ) t :=
    hlin.sin.ofReal_comp
  fin_cases a <;> fin_cases b
  · refine hcos.congr_deriv ?_
    change (((-Real.sin (c * t / 2)) * (c / 2) : ℝ) : ℂ) =
      (-I * ((c / 2 : ℝ) : ℂ)) * (-I * (Real.sin (c * t / 2) : ℂ))
    simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat]
    have hI : I * I = -1 := I_mul_I
    linear_combination -(((c : ℂ) / 2) * (Real.sin (c * t / 2) : ℂ)) * hI
  · refine (hsin.const_mul (-I)).congr_deriv ?_
    change (-I) * (((Real.cos (c * t / 2)) * (c / 2) : ℝ) : ℂ) =
      (-I * ((c / 2 : ℝ) : ℂ)) * (Real.cos (c * t / 2) : ℂ)
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
    ring
  · refine (hsin.const_mul (-I)).congr_deriv ?_
    change (-I) * (((Real.cos (c * t / 2)) * (c / 2) : ℝ) : ℂ) =
      (-I * ((c / 2 : ℝ) : ℂ)) * (Real.cos (c * t / 2) : ℂ)
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
    ring
  · refine hcos.congr_deriv ?_
    change (((-Real.sin (c * t / 2)) * (c / 2) : ℝ) : ℂ) =
      (-I * ((c / 2 : ℝ) : ℂ)) * (-I * (Real.sin (c * t / 2) : ℂ))
    simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat]
    have hI : I * I = -1 := I_mul_I
    linear_combination -(((c : ℂ) / 2) * (Real.sin (c * t / 2) : ℂ)) * hI

theorem spinStarUnitaryMat_zero {N : ℕ} (g : Fin N → ℝ) :
    spinStarUnitaryMat g 0 = 1 := by
  ext ⟨s, x⟩ ⟨s', y⟩
  simp only [spinStarUnitaryMat, Matrix.of_apply, Matrix.one_apply, mul_zero, spinXRot_zero,
    Prod.mk.injEq]
  by_cases hs : s = s'
  · subst hs
    simp only [ite_true, true_and]
    by_cases hxy : x = y
    · subst hxy
      simp
    · simp only [hxy, ite_false]
      have hex : ∃ k : Fin N, x k ≠ y k := by
        by_contra hall
        push Not at hall
        exact hxy (funext hall)
      obtain ⟨k, hk⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
  · simp [hs]

theorem spinStarUnitaryMat_conjTranspose {N : ℕ} (g : Fin N → ℝ) (t : ℝ) :
    (spinStarUnitaryMat g t)ᴴ = spinStarUnitaryMat g (-t) := by
  ext ⟨s, x⟩ ⟨s', y⟩
  simp only [Matrix.conjTranspose_apply, spinStarUnitaryMat, Matrix.of_apply]
  by_cases hs : s = s'
  · subst hs
    simp only [ite_true, star_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    have h := congrFun₂ (spinXRot_conjTranspose (zSign s * g k * t)) (x k) (y k)
    have harg : -(zSign s * g k * t) = zSign s * g k * -t := by ring
    simpa only [Matrix.conjTranspose_apply, harg] using h
  · have hs' : s' ≠ s := Ne.symm hs
    simp [hs, hs']

theorem spinStarUnitaryMat_mul {N : ℕ} (g : Fin N → ℝ) (t₁ t₂ : ℝ) :
    spinStarUnitaryMat g t₁ * spinStarUnitaryMat g t₂ = spinStarUnitaryMat g (t₁ + t₂) := by
  ext ⟨s, x⟩ ⟨s', y⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, spinStarUnitaryMat, Matrix.of_apply]
  by_cases hs : s = s'
  · subst hs
    simp only [ite_true]
    rw [Finset.sum_eq_single s]
    · simp only [ite_true]
      simp_rw [← Finset.prod_mul_distrib]
      have h := Finset.prod_univ_sum (fun _ : Fin N => (Finset.univ : Finset (Fin 2)))
        fun k b => spinXRot (zSign s * g k * t₁) (x k) b * spinXRot (zSign s * g k * t₂) b (y k)
      simp only [Fintype.piFinset_univ] at h
      rw [← h]
      refine Finset.prod_congr rfl fun k _ => ?_
      have hm := congrFun₂ (spinXRot_mul (zSign s * g k * t₁) (zSign s * g k * t₂)) (x k) (y k)
      have harg : zSign s * g k * t₁ + zSign s * g k * t₂ = zSign s * g k * (t₁ + t₂) := by ring
      simpa only [Matrix.mul_apply, harg] using hm
    · intro s'' _ hs''
      have h1 : s ≠ s'' := Ne.symm hs''
      simp [h1]
    · intro h; exact absurd (Finset.mem_univ s) h
  · simp only [hs, ite_false]
    refine Finset.sum_eq_zero fun s'' _ => ?_
    by_cases h1 : s = s''
    · subst h1
      simp [hs]
    · simp [h1]

theorem spinStarUnitaryMat_mem_unitary {N : ℕ} (g : Fin N → ℝ) (t : ℝ) :
    spinStarUnitaryMat g t ∈ Matrix.unitaryGroup (Fin 2 × SpinConfig N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change spinStarUnitaryMat g t * (spinStarUnitaryMat g t)ᴴ = 1
  rw [spinStarUnitaryMat_conjTranspose, spinStarUnitaryMat_mul, add_neg_cancel,
    spinStarUnitaryMat_zero]

def spinStarUnitary {N : ℕ} (g : Fin N → ℝ) (t : ℝ) : 𝐔[Fin 2 × SpinConfig N] :=
  ⟨spinStarUnitaryMat g t, spinStarUnitaryMat_mem_unitary g t⟩

private theorem hasDerivAt_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℂ) (f' : ι → ℂ) (t : ℝ) (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun τ : ℝ => ∏ i ∈ s, f i τ)
      (∑ i ∈ s, f' i * ∏ j ∈ s.erase i, f j t) t := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t (1 : ℂ)
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hmul := hfa.mul hfs
    have hfun : (fun τ : ℝ => ∏ i ∈ insert a s, f i τ) =
        fun τ : ℝ => f a τ * ∏ i ∈ s, f i τ := funext fun τ => Finset.prod_insert ha
    rw [hfun]
    refine hmul.congr_deriv ?_
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hia : i ≠ a := fun h => ha (h ▸ hi)
    have hnot : a ∉ s.erase i := fun h => ha (Finset.mem_of_mem_erase h)
    rw [Finset.erase_insert_of_ne hia.symm, Finset.prod_insert hnot]
    ring

theorem spinStarUnitaryMat_schrodinger {N : ℕ} (g : Fin N → ℝ) (t : ℝ)
    (p q : Fin 2 × SpinConfig N) :
    HasDerivAt (fun τ : ℝ => spinStarUnitaryMat g τ p q)
      (((-I • spinStarHamiltonian g) * spinStarUnitaryMat g t) p q) t := by
  rcases p with ⟨s, x⟩
  rcases q with ⟨s', y⟩
  have hrhs : ((-I • spinStarHamiltonian g) * spinStarUnitaryMat g t) (s, x) (s', y) =
      if s = s' then
        ∑ k : Fin N, (-I * ((zSign s * g k / 2 : ℝ) : ℂ)) *
          spinXRot (zSign s * g k * t) (bitFlip (x k)) (y k) *
          ∏ j ∈ Finset.univ.erase k, spinXRot (zSign s * g j * t) (x j) (y j)
      else 0 := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.smul_apply, smul_eq_mul,
      spinStarHamiltonian, Matrix.kroneckerMap_apply, Matrix.sum_apply, sigmaZ_apply,
      singleSpinX, Matrix.of_apply, spinStarUnitaryMat]
    rw [Finset.sum_eq_single s]
    · by_cases hs : s = s'
      · subst hs
        simp only [ite_true, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_eq_single (Function.update x k (bitFlip (x k)))]
        · simp only [ite_true, mul_one]
          have hprod : (∏ j : Fin N,
              spinXRot (zSign s * g j * t) (Function.update x k (bitFlip (x k)) j) (y j)) =
              spinXRot (zSign s * g k * t) (bitFlip (x k)) (y k) *
              ∏ j ∈ Finset.univ.erase k, spinXRot (zSign s * g j * t) (x j) (y j) := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
            congr 1
            · simp
            · refine Finset.prod_congr rfl fun j hj => ?_
              have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
              simp [hjk]
          rw [hprod]
          push_cast
          ring
        · intro z _ hz
          simp [hz]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hs, ite_false, mul_zero, Finset.sum_const_zero]
    · intro s'' _ hs''
      have h1 : s ≠ s'' := Ne.symm hs''
      simp [h1]
    · intro h; exact absurd (Finset.mem_univ s) h
  rw [hrhs]
  by_cases hs : s = s'
  · subst hs
    simp only [spinStarUnitaryMat, Matrix.of_apply, ite_true]
    have hprod := hasDerivAt_finset_prod (Finset.univ : Finset (Fin N))
      (fun k τ => spinXRot (zSign s * g k * τ) (x k) (y k))
      (fun k => (-I * ((zSign s * g k / 2 : ℝ) : ℂ)) *
        spinXRot (zSign s * g k * t) (bitFlip (x k)) (y k)) t
      (fun k _ => spinXRot_deriv (zSign s * g k) t (x k) (y k))
    exact hprod
  · simp only [spinStarUnitaryMat, Matrix.of_apply, hs, ite_false]
    exact hasDerivAt_const t (0 : ℂ)

private theorem spinStarHamiltonian_comm_unitary {N : ℕ} (g : Fin N → ℝ) (t : ℝ) :
    spinStarUnitaryMat g t * spinStarHamiltonian g =
      spinStarHamiltonian g * spinStarUnitaryMat g t := by
  ext ⟨s, x⟩ ⟨s', y⟩
  have h1 : ∀ k : Fin N,
      (spinStarUnitaryMat g t * ((((1 / 2 : ℂ) • sigmaZ) ⊗ₖ ((g k : ℂ) • singleSpinX k))))
        (s, x) (s', y) =
      ((((1 / 2 : ℂ) • sigmaZ) ⊗ₖ ((g k : ℂ) • singleSpinX k)) * spinStarUnitaryMat g t)
        (s, x) (s', y) := by
    intro k
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, spinStarUnitaryMat, Matrix.of_apply,
      Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, sigmaZ_apply, singleSpinX]
    by_cases hs : s = s'
    · subst hs
      rw [Finset.sum_eq_single s (fun s'' _ hs'' => by simp [Ne.symm hs''])
        (fun h => absurd (Finset.mem_univ s) h)]
      rw [Finset.sum_eq_single s (fun s'' _ hs'' => by simp [Ne.symm hs''])
        (fun h => absurd (Finset.mem_univ s) h)]
      rw [Finset.sum_eq_single (Function.update y k (bitFlip (y k)))]
      · rw [Finset.sum_eq_single (Function.update x k (bitFlip (x k)))]
        · have hyk : y = Function.update (Function.update y k (bitFlip (y k))) k
              (bitFlip (Function.update y k (bitFlip (y k)) k)) :=
            (update_bitFlip_symm k _ y).mpr rfl
          simp only [ite_true, hyk.symm, mul_one]
          have hL : (∏ j : Fin N,
              spinXRot (zSign s * g j * t) (x j) (Function.update y k (bitFlip (y k)) j)) =
              spinXRot (zSign s * g k * t) (x k) (bitFlip (y k)) *
              ∏ j ∈ Finset.univ.erase k, spinXRot (zSign s * g j * t) (x j) (y j) := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
            congr 1
            · simp
            · refine Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
          have hR : (∏ j : Fin N,
              spinXRot (zSign s * g j * t) (Function.update x k (bitFlip (x k)) j) (y j)) =
              spinXRot (zSign s * g k * t) (bitFlip (x k)) (y k) *
              ∏ j ∈ Finset.univ.erase k, spinXRot (zSign s * g j * t) (x j) (y j) := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
            congr 1
            · simp
            · refine Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
          have hrot : spinXRot (zSign s * g k * t) (x k) (bitFlip (y k)) =
              spinXRot (zSign s * g k * t) (bitFlip (x k)) (y k) := by
            generalize zSign s * g k * t = θ
            generalize x k = a
            generalize y k = b
            fin_cases a <;> fin_cases b <;> simp [spinXRot, bitFlip]
          rw [hL, hR, hrot]
          ring
        · intro z _ hz; simp [hz]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro z _ hz
        have hz' : y ≠ Function.update z k (bitFlip (z k)) := fun h =>
          hz ((update_bitFlip_symm k z y).mp h)
        simp [hz']
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero (fun s'' _ => by
        by_cases h1 : s = s''
        · subst h1; simp [hs]
        · simp [h1])]
      rw [Finset.sum_eq_zero (fun s'' _ => by
        by_cases h1 : s = s''
        · subst h1; simp [hs]
        · simp [h1])]
  have hsum : spinStarHamiltonian g =
      ∑ k : Fin N, ((1 / 2 : ℂ) • sigmaZ) ⊗ₖ ((g k : ℂ) • singleSpinX k) := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp [spinStarHamiltonian, Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]
  rw [hsum, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun k _ => h1 k

theorem spinStarUnitaryMat_unique_schrodinger {N : ℕ} (g : Fin N → ℝ)
    (V : ℝ → Matrix (Fin 2 × SpinConfig N) (Fin 2 × SpinConfig N) ℂ)
    (hV0 : V 0 = 1)
    (hVderiv : ∀ t p q, HasDerivAt (fun τ : ℝ => V τ p q)
      (((-I • spinStarHamiltonian g) * V t) p q) t) :
    ∀ t : ℝ, V t = spinStarUnitaryMat g t := by
  have hW_const : ∀ t : ℝ, spinStarUnitaryMat g (-t) * V t = 1 := by
    intro t
    have hentry : ∀ p q, (spinStarUnitaryMat g (-t) * V t) p q = (1 : Matrix _ _ ℂ) p q := by
      intro p q
      let f : ℝ → ℂ := fun τ => (spinStarUnitaryMat g (-τ) * V τ) p q
      have hderiv : ∀ τ : ℝ, HasDerivAt f 0 τ := by
        intro τ
        have hterm : ∀ r : Fin 2 × SpinConfig N,
            HasDerivAt (fun s : ℝ => spinStarUnitaryMat g (-s) p r * V s r q)
              ((I • (spinStarHamiltonian g * spinStarUnitaryMat g (-τ))) p r * V τ r q +
                spinStarUnitaryMat g (-τ) p r *
                  (((-I • spinStarHamiltonian g) * V τ) r q)) τ := by
          intro r
          have hneg : HasDerivAt (fun s : ℝ => -s) (-1) τ := (hasDerivAt_id' τ).neg
          have hU : HasDerivAt (fun s : ℝ => spinStarUnitaryMat g (-s) p r)
              ((-1 : ℝ) • (((-I • spinStarHamiltonian g) * spinStarUnitaryMat g (-τ)) p r)) τ :=
            (spinStarUnitaryMat_schrodinger g (-τ) p r).scomp τ hneg
          have hU' : HasDerivAt (fun s : ℝ => spinStarUnitaryMat g (-s) p r)
              ((I • (spinStarHamiltonian g * spinStarUnitaryMat g (-τ))) p r) τ := by
            refine hU.congr_deriv ?_
            simp
          exact hU'.mul (hVderiv τ r q)
        have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun r _ => hterm r)
        refine hsum.congr_deriv ?_
        rw [Finset.sum_add_distrib]
        have hL : (∑ r, (I • (spinStarHamiltonian g * spinStarUnitaryMat g (-τ))) p r *
            V τ r q) =
            (I • ((spinStarUnitaryMat g (-τ) * spinStarHamiltonian g) * V τ)) p q := by
          have : ((I • (spinStarHamiltonian g * spinStarUnitaryMat g (-τ))) * V τ) p q =
              (I • ((spinStarUnitaryMat g (-τ) * spinStarHamiltonian g) * V τ)) p q := by
            rw [Matrix.smul_mul, spinStarHamiltonian_comm_unitary]
          rw [← this, Matrix.mul_apply]
        have hR : (∑ r, spinStarUnitaryMat g (-τ) p r *
            (((-I • spinStarHamiltonian g) * V τ) r q)) =
            -(I • ((spinStarUnitaryMat g (-τ) * spinStarHamiltonian g) * V τ)) p q := by
          have : (spinStarUnitaryMat g (-τ) * ((-I • spinStarHamiltonian g) * V τ)) p q =
              -(I • ((spinStarUnitaryMat g (-τ) * spinStarHamiltonian g) * V τ)) p q := by
            rw [Matrix.smul_mul, Matrix.mul_smul, neg_smul, Matrix.neg_apply, Matrix.mul_assoc]
          rw [← this, Matrix.mul_apply]
        rw [hL, hR, add_neg_cancel]
      have hconst := is_const_of_deriv_eq_zero (fun τ => (hderiv τ).differentiableAt)
        (fun τ => (hderiv τ).deriv) t 0
      simpa [f, hV0, spinStarUnitaryMat_zero] using hconst
    ext p q
    exact hentry p q
  intro t
  calc V t = 1 * V t := (Matrix.one_mul _).symm
    _ = (spinStarUnitaryMat g t * spinStarUnitaryMat g (-t)) * V t := by
        rw [spinStarUnitaryMat_mul, add_neg_cancel, spinStarUnitaryMat_zero]
    _ = spinStarUnitaryMat g t * (spinStarUnitaryMat g (-t) * V t) := Matrix.mul_assoc _ _ _
    _ = spinStarUnitaryMat g t * 1 := by rw [hW_const t]
    _ = spinStarUnitaryMat g t := Matrix.mul_one _

open scoped Matrix.Norms.L2Operator in
theorem spinStarUnitaryMat_eq_exp {N : ℕ} (g : Fin N → ℝ) (t : ℝ) :
    spinStarUnitaryMat g t =
      NormedSpace.exp ((-I * (t : ℂ)) • spinStarHamiltonian g) := by
  let A : Matrix (Fin 2 × SpinConfig N) (Fin 2 × SpinConfig N) ℂ :=
    (-I) • spinStarHamiltonian g
  let V : ℝ → Matrix (Fin 2 × SpinConfig N) (Fin 2 × SpinConfig N) ℂ :=
    fun τ => NormedSpace.exp (τ • A)
  have hV0 : V 0 = 1 := by simp [V, NormedSpace.exp_zero]
  have hVderiv : ∀ τ p q, HasDerivAt (fun s : ℝ => V s p q) ((A * V τ) p q) τ := by
    intro τ p q
    let eval : Matrix (Fin 2 × SpinConfig N) (Fin 2 × SpinConfig N) ℂ →L[ℝ] ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M => M p q
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
    have hd : HasDerivAt V (V τ * A) τ := hasDerivAt_exp_smul_const A τ
    have hcomm : V τ * A = A * V τ := by
      have hc : Commute (τ • A) A := (Commute.refl A).smul_left τ
      exact hc.exp_left
    rw [hcomm] at hd
    exact eval.hasFDerivAt.comp_hasDerivAt τ hd
  have heq := (spinStarUnitaryMat_unique_schrodinger g V hV0 hVderiv t).symm
  refine heq.trans ?_
  dsimp [V, A]
  congr 1
  rw [← smul_assoc, Complex.real_smul, mul_comm]

section DecoherenceAndIndependentRecords

def envZeroKet (N : ℕ) : Ket (SpinConfig N) where
  vec x := if x = (fun _ => 0) then 1 else 0
  normalized' := by
    have hterm : ∀ x : SpinConfig N,
        ‖(if x = (fun _ => 0) then (1 : ℂ) else 0)‖ ^ 2 =
          if x = (fun _ => 0) then (1 : ℝ) else 0 := fun x => by
      split_ifs <;> simp
    simp_rw [hterm]
    simp

def envZeroState (N : ℕ) : MState (SpinConfig N) :=
  MState.pure (envZeroKet N)

def spinRecordKet (s : Fin 2) (θ : ℝ) : Ket (Fin 2) where
  vec y := spinXRot (zSign s * θ) y 0
  normalized' := by
    simp only [Fin.sum_univ_two, spinXRot, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_mul, norm_neg,
      Complex.norm_I, one_mul]
    exact Real.cos_sq_add_sin_sq (zSign s * θ / 2)

theorem spinRecordKet_inner (θ : ℝ) :
    ∑ y : Fin 2, star (spinRecordKet 0 θ y) * spinRecordKet 1 θ y = (Real.cos θ : ℂ) := by
  simp only [Fin.sum_univ_two, spinRecordKet, Ket.apply, spinXRot, zSign, Fin.isValue, ite_true,
    Fin.reduceEq, ite_false, one_mul, neg_one_mul, neg_div, Real.cos_neg, Real.sin_neg,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hcos : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    have h2 : θ = 2 * (θ / 2) := by ring
    conv_lhs => rw [h2, Real.cos_two_mul']
  rw [hcos]
  simp only [Complex.star_def, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg,
    Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_pow]
  have hI : I * I = -1 := I_mul_I
  linear_combination ((Real.sin (θ / 2) : ℂ) ^ 2) * hI

theorem spinRecordKet_inner_self (s : Fin 2) (θ : ℝ) :
    ∑ y : Fin 2, star (spinRecordKet s θ y) * spinRecordKet s θ y = 1 := by
  have hterm : ∀ y : Fin 2, star (spinRecordKet s θ y) * spinRecordKet s θ y =
      ((‖spinRecordKet s θ y‖ ^ 2 : ℝ) : ℂ) := fun y => by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  simp_rw [hterm, ← Complex.ofReal_sum]
  rw [(spinRecordKet s θ).normalized, Complex.ofReal_one]

def prodRecordKet {N : ℕ} (g : Fin N → ℝ) (t : ℝ) (s : Fin 2) : Ket (SpinConfig N) where
  vec x := ∏ k : Fin N, spinRecordKet s (g k * t) (x k)
  normalized' := by
    simp_rw [norm_prod, ← Finset.prod_pow]
    have h := Finset.prod_univ_sum (fun _ : Fin N => (Finset.univ : Finset (Fin 2)))
      fun k b => ‖spinRecordKet s (g k * t) b‖ ^ 2
    simp only [Fintype.piFinset_univ] at h
    rw [← h]
    exact Finset.prod_eq_one fun k _ => (spinRecordKet s (g k * t)).normalized

def evolvedState {N : ℕ} (ρ_S : MState (Fin 2)) (g : Fin N → ℝ) (t : ℝ) :
    MState (Fin 2 × SpinConfig N) :=
  (ρ_S ⊗ᴹ envZeroState N).U_conj (spinStarUnitary g t)

def reducedSystemState {N : ℕ} (ρ_S : MState (Fin 2)) (g : Fin N → ℝ) (t : ℝ) :
    MState (Fin 2) :=
  (evolvedState ρ_S g t).traceRight

def decoherenceFactor {N : ℕ} (g : Fin N → ℝ) (t : ℝ) : ℝ :=
  ∏ k : Fin N, Real.cos (g k * t)

def decoherenceTime (g₀ : ℝ) (N : ℕ) : ℝ :=
  1 / (g₀ * Real.sqrt N)

theorem evolvedState_entry {N : ℕ} (ρ_S : MState (Fin 2)) (g : Fin N → ℝ) (t : ℝ)
    (s s' : Fin 2) (x y : SpinConfig N) :
    (evolvedState ρ_S g t).m (s, x) (s', y) =
      ρ_S.m s s' * prodRecordKet g t s x * star (prodRecordKet g t s' y) := by
  change ((spinStarUnitaryMat g t * (ρ_S.m ⊗ₖ (envZeroState N).m)) *
    (spinStarUnitaryMat g t)ᴴ) (s, x) (s', y) = _
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.conjTranspose_apply, spinStarUnitaryMat, Matrix.of_apply, envZeroState,
    MState.pure_apply, envZeroKet, Ket.apply]
  rw [Finset.sum_eq_single s' (fun r _ hr => by simp [Ne.symm hr])
    (fun h => absurd (Finset.mem_univ s') h)]
  rw [Finset.sum_eq_single (fun _ => (0 : Fin 2))]
  · simp only [ite_true, star_one, mul_one]
    rw [Finset.sum_eq_single s (fun r _ hr => by simp [Ne.symm hr])
      (fun h => absurd (Finset.mem_univ s) h)]
    rw [Finset.sum_eq_single (fun _ => (0 : Fin 2))]
    · simp only [ite_true, mul_one, prodRecordKet, spinRecordKet, Ket.apply, star_prod]
      have h1 : ∀ k : Fin N, zSign s * g k * t = zSign s * (g k * t) := fun k => by ring
      have h2 : ∀ k : Fin N, zSign s' * g k * t = zSign s' * (g k * t) := fun k => by ring
      simp_rw [h1, h2]
      ring
    · intro z _ hz; simp [hz]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro w _ hw
    refine mul_eq_zero_of_left ?_ _
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun z _ => ?_
    simp [hw]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem prodRecordKet_inner_zero_one {N : ℕ} (g : Fin N → ℝ) (t : ℝ) :
    ∑ x : SpinConfig N, star (prodRecordKet g t 0 x) * prodRecordKet g t 1 x =
      (decoherenceFactor g t : ℂ) := by
  have hterm : ∀ x : SpinConfig N,
      star (prodRecordKet g t 0 x) * prodRecordKet g t 1 x =
        ∏ k : Fin N, star (spinRecordKet 0 (g k * t) (x k)) * spinRecordKet 1 (g k * t) (x k) := by
    intro x
    change star (∏ k : Fin N, spinRecordKet 0 (g k * t) (x k)) *
      (∏ k : Fin N, spinRecordKet 1 (g k * t) (x k)) = _
    rw [star_prod, ← Finset.prod_mul_distrib]
  simp_rw [hterm]
  have h := Finset.prod_univ_sum (fun _ : Fin N => (Finset.univ : Finset (Fin 2)))
    fun k b => star (spinRecordKet 0 (g k * t) b) * spinRecordKet 1 (g k * t) b
  simp only [Fintype.piFinset_univ] at h
  rw [← h, decoherenceFactor, Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun k _ => spinRecordKet_inner (g k * t)

theorem reducedSystemState_diag {N : ℕ} (ρ_S : MState (Fin 2)) (g : Fin N → ℝ) (t : ℝ)
    (s : Fin 2) :
    (reducedSystemState ρ_S g t).m s s = ρ_S.m s s := by
  change (∑ x : SpinConfig N, (evolvedState ρ_S g t).m (s, x) (s, x)) = ρ_S.m s s
  simp_rw [evolvedState_entry, mul_assoc, ← Finset.mul_sum]
  have hsum : (∑ x : SpinConfig N, prodRecordKet g t s x * star (prodRecordKet g t s x)) = 1 := by
    have hterm : ∀ x : SpinConfig N,
        prodRecordKet g t s x * star (prodRecordKet g t s x) =
          ((‖prodRecordKet g t s x‖ ^ 2 : ℝ) : ℂ) := fun x => by
      rw [mul_comm, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    simp_rw [hterm, ← Complex.ofReal_sum, (prodRecordKet g t s).normalized, Complex.ofReal_one]
  rw [hsum, mul_one]

theorem reducedSystemState_offDiag {N : ℕ} (ρ_S : MState (Fin 2)) (g : Fin N → ℝ) (t : ℝ) :
    (reducedSystemState ρ_S g t).m 0 1 = (decoherenceFactor g t : ℂ) * ρ_S.m 0 1 ∧
    ‖(reducedSystemState ρ_S g t).m 0 1‖ =
      ‖ρ_S.m 0 1‖ * ∏ k : Fin N, |Real.cos (g k * t)| := by
  have hm : (reducedSystemState ρ_S g t).m 0 1 = (decoherenceFactor g t : ℂ) * ρ_S.m 0 1 := by
    change (∑ x : SpinConfig N, (evolvedState ρ_S g t).m (0, x) (1, x)) = _
    simp_rw [evolvedState_entry, mul_assoc, ← Finset.mul_sum]
    have hsum : (∑ x : SpinConfig N,
        prodRecordKet g t 0 x * star (prodRecordKet g t 1 x)) =
        (decoherenceFactor g t : ℂ) := by
      have hconj := congrArg star (prodRecordKet_inner_zero_one g t)
      simp only [star_sum, star_mul', star_star] at hconj
      have hre : star ((decoherenceFactor g t : ℂ)) = (decoherenceFactor g t : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal]
      rw [hre] at hconj
      exact hconj
    rw [hsum, mul_comm]
  refine ⟨hm, ?_⟩
  rw [hm, norm_mul, Complex.norm_real, Real.norm_eq_abs, decoherenceFactor, Finset.abs_prod,
    mul_comm]

theorem abs_cos_le_exp_neg_half_sq {x : ℝ} (hx : |x| ≤ Real.pi / 2) :
    |Real.cos x| ≤ Real.exp (-(x ^ 2 / 2)) := by
  have hnonneg : ∀ y : ℝ, 0 ≤ y → y ≤ Real.pi / 2 → Real.cos y ≤ Real.exp (-(y ^ 2 / 2)) := by
    intro y hy0 hy1
    have haux : ∀ z : ℝ, 0 ≤ z → z ≤ Real.pi / 2 → z * Real.cos z ≤ Real.sin z := by
      intro z hz0 hz1
      let h : ℝ → ℝ := fun u => Real.sin u - u * Real.cos u
      have hderiv : ∀ u : ℝ, HasDerivAt h (u * Real.sin u) u := by
        intro u
        have h1 := Real.hasDerivAt_sin u
        have h2 := (hasDerivAt_id' u).mul (Real.hasDerivAt_cos u)
        refine (h1.sub h2).congr_deriv ?_
        ring
      have hmono : MonotoneOn h (Icc 0 (Real.pi / 2)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (fun u _ => (hderiv u).continuousAt.continuousWithinAt)
          (fun u _ => (hderiv u).differentiableAt.differentiableWithinAt) fun u hu => ?_
        rw [(hderiv u).deriv]
        rw [interior_Icc] at hu
        exact mul_nonneg hu.1.le (Real.sin_nonneg_of_nonneg_of_le_pi hu.1.le
          (by linarith [hu.2, Real.pi_pos]))
      have hge := hmono ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hz0, hz1⟩ hz0
      dsimp [h] at hge
      simp only [Real.sin_zero, zero_mul, sub_self] at hge
      linarith
    let f : ℝ → ℝ := fun u => Real.cos u * Real.exp (u ^ 2 / 2)
    have hfderiv : ∀ u : ℝ,
        HasDerivAt f (-(Real.sin u - u * Real.cos u) * Real.exp (u ^ 2 / 2)) u := by
      intro u
      have h1 := Real.hasDerivAt_cos u
      have hsq : HasDerivAt (fun v : ℝ => v ^ 2 / 2) u u := by
        have := ((hasDerivAt_id' u).pow 2).div_const 2
        refine this.congr_deriv ?_
        ring
      have h2 := (Real.hasDerivAt_exp (u ^ 2 / 2)).comp u hsq
      refine (h1.mul h2).congr_deriv ?_
      dsimp only [Function.comp_apply]
      ring
    have hanti : AntitoneOn f (Icc 0 (Real.pi / 2)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun u _ => (hfderiv u).continuousAt.continuousWithinAt)
        (fun u _ => (hfderiv u).differentiableAt.differentiableWithinAt) fun u hu => ?_
      rw [(hfderiv u).deriv]
      rw [interior_Icc] at hu
      have h0 := haux u hu.1.le hu.2.le
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
    have hle := hanti ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hy0, hy1⟩ hy0
    dsimp [f] at hle
    simp only [Real.cos_zero, zero_pow two_ne_zero, zero_div, Real.exp_zero, mul_one] at hle
    have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-(y ^ 2 / 2))).le
    rw [one_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul
    exact hmul
  have hcos_nonneg : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc (abs_le.mp hx)
  rw [abs_of_nonneg hcos_nonneg]
  rcases le_total 0 x with hx0 | hx0
  · exact hnonneg x hx0 (by rwa [abs_of_nonneg hx0] at hx)
  · have h := hnonneg (-x) (neg_nonneg.mpr hx0) (by rwa [abs_of_nonpos hx0] at hx)
    simpa [Real.cos_neg, neg_sq] using h

theorem decoherence_gaussian_timescale {N : ℕ} (ρ_S : MState (Fin 2)) (g : Fin N → ℝ) {t : ℝ}
    (ht : ∀ k : Fin N, |g k * t| ≤ Real.pi / 2) :
    ‖(reducedSystemState ρ_S g t).m 0 1‖ ≤
      ‖ρ_S.m 0 1‖ * Real.exp (-((∑ k : Fin N, g k ^ 2) * t ^ 2 / 2)) := by
  rw [(reducedSystemState_offDiag ρ_S g t).2]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hprod : (∏ k : Fin N, |Real.cos (g k * t)|) ≤
      ∏ k : Fin N, Real.exp (-((g k * t) ^ 2 / 2)) :=
    Finset.prod_le_prod₀ (fun k _ => abs_nonneg _)
      (fun k _ => abs_cos_le_exp_neg_half_sq (ht k))
  refine hprod.trans_eq ?_
  rw [← Real.exp_sum]
  congr 1
  simp_rw [mul_pow, Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.sum_mul]

theorem decoherence_uniform_timescale {N : ℕ} (hN : 0 < N) (ρ_S : MState (Fin 2))
    {g₀ t : ℝ} (hg : 0 < g₀) (ht : |g₀ * t| ≤ Real.pi / 2) :
    0 < decoherenceTime g₀ N ∧
    decoherenceTime g₀ N * (g₀ * Real.sqrt N) = 1 ∧
    ‖(reducedSystemState ρ_S (fun _ : Fin N => g₀) t).m 0 1‖ ≤
      ‖ρ_S.m 0 1‖ * Real.exp (-(t ^ 2 / (2 * decoherenceTime g₀ N ^ 2))) := by
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsqN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNr
  have hτ : 0 < decoherenceTime g₀ N := div_pos zero_lt_one (mul_pos hg hsqN)
  have hmul : decoherenceTime g₀ N * (g₀ * Real.sqrt N) = 1 := by
    unfold decoherenceTime
    exact one_div_mul_cancel (mul_pos hg hsqN).ne'
  refine ⟨hτ, hmul, ?_⟩
  have h := decoherence_gaussian_timescale ρ_S (fun _ : Fin N => g₀) (fun _ => ht)
  refine h.trans_eq ?_
  congr 2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold decoherenceTime
  rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hNr.le]
  field_simp [hg.ne', hNr.ne']

theorem decoherence_uniform_exp_decay_in_N (ρ_S : MState (Fin 2)) {g₀ t : ℝ}
    (hlt : |Real.cos (g₀ * t)| < 1) :
    (∀ N : ℕ, ‖(reducedSystemState ρ_S (fun _ : Fin N => g₀) t).m 0 1‖ =
      ‖ρ_S.m 0 1‖ * |Real.cos (g₀ * t)| ^ N) ∧
    Tendsto (fun N : ℕ => ‖(reducedSystemState ρ_S (fun _ : Fin N => g₀) t).m 0 1‖)
      atTop (𝓝 0) := by
  have hexact : ∀ N : ℕ, ‖(reducedSystemState ρ_S (fun _ : Fin N => g₀) t).m 0 1‖ =
      ‖ρ_S.m 0 1‖ * |Real.cos (g₀ * t)| ^ N := fun N => by
    rw [(reducedSystemState_offDiag ρ_S (fun _ : Fin N => g₀) t).2, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  refine ⟨hexact, ?_⟩
  have hpow : Tendsto (fun N : ℕ => |Real.cos (g₀ * t)| ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) hlt
  have hlim : Tendsto (fun N : ℕ => ‖ρ_S.m 0 1‖ * |Real.cos (g₀ * t)| ^ N) atTop (𝓝 0) := by
    simpa only [mul_zero] using hpow.const_mul ‖ρ_S.m 0 1‖
  exact hlim.congr fun N => (hexact N).symm

def helstromError (θ : ℝ) : ℝ :=
  (1 - |Real.sin θ|) / 2

theorem helstromError_bounds (θ : ℝ) :
    0 ≤ helstromError θ ∧ helstromError θ ≤ 1 / 2 := by
  unfold helstromError
  have h1 : |Real.sin θ| ≤ 1 := Real.abs_sin_le_one θ
  have h0 : 0 ≤ |Real.sin θ| := abs_nonneg _
  constructor <;> linarith

theorem noisyOverlap_helstromError (θ : ℝ) :
    RecordCopiesDecoherence.noisyOverlap (helstromError θ) = |Real.cos θ| := by
  unfold RecordCopiesDecoherence.noisyOverlap helstromError
  have hprod : ((1 - |Real.sin θ|) / 2) * (1 - (1 - |Real.sin θ|) / 2) =
      (Real.cos θ / 2) ^ 2 := by
    have hcs := Real.sin_sq_add_cos_sq θ
    have habs : |Real.sin θ| ^ 2 = Real.sin θ ^ 2 := sq_abs (Real.sin θ)
    nlinarith
  rw [hprod, Real.sqrt_sq_eq_abs, abs_div, show |(2 : ℝ)| = 2 by norm_num]
  ring

private def helstromKet (θ : ℝ) (y : Fin 2) : Ket (Fin 2) where
  vec b :=
    let σ : ℝ := if 0 ≤ Real.sin θ then 1 else -1
    if b = 0 then ((Real.sqrt (1 / 2) : ℝ) : ℂ)
    else ((Real.sqrt (1 / 2) : ℝ) : ℂ) * (-I * ((σ * zSign y : ℝ) : ℂ))
  normalized' := by
    simp only [Fin.sum_univ_two, Fin.isValue, ite_true, Fin.reduceEq, ite_false, norm_mul,
      norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hz : (zSign y) ^ 2 = 1 := by fin_cases y <;> norm_num [zSign]
    have hσ : (if 0 ≤ Real.sin θ then (1 : ℝ) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
    have hhalf : Real.sqrt (1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
    rw [mul_pow, mul_pow, sq_abs, sq_abs, sq_abs, hσ, hz, mul_one, mul_one, hhalf]
    norm_num

private theorem helstromKet_complete (θ : ℝ) (a b : Fin 2) :
    ∑ y : Fin 2, helstromKet θ y a * star (helstromKet θ y b) = if a = b then 1 else 0 := by
  have hhalf : (Real.sqrt (1 / 2) : ℂ) * (Real.sqrt (1 / 2) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hσ2 : ((if 0 ≤ Real.sin θ then (1 : ℝ) else -1 : ℝ) : ℂ) ^ 2 = 1 := by
    split_ifs <;> norm_num
  have hI : I * I = -1 := I_mul_I
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.sum_univ_two, helstromKet, Ket.apply, zSign, Fin.zero_eta, Fin.mk_one,
      Fin.isValue, ite_true, Fin.reduceEq, ite_false, Complex.star_def, map_mul, map_neg,
      Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg, neg_neg, mul_one, mul_neg]
  · rw [hhalf]; norm_num
  · ring
  · ring
  · linear_combination -2 * (I * I) *
        ((if 0 ≤ Real.sin θ then (1 : ℝ) else -1 : ℝ) : ℂ) ^ 2 * hhalf -
      ((if 0 ≤ Real.sin θ then (1 : ℝ) else -1 : ℝ) : ℂ) ^ 2 * hI + hσ2

private theorem helstromKet_prob (θ : ℝ) (s y : Fin 2) :
    ‖∑ b : Fin 2, star (helstromKet θ y b) * spinRecordKet s θ b‖ ^ 2 =
      if y = s then 1 - helstromError θ else helstromError θ := by
  let σ : ℝ := if 0 ≤ Real.sin θ then 1 else -1
  have hinner : (∑ b : Fin 2, star (helstromKet θ y b) * spinRecordKet s θ b) =
      ((Real.sqrt (1 / 2) * (Real.cos (θ / 2) +
        σ * zSign y * zSign s * Real.sin (θ / 2)) : ℝ) : ℂ) := by
    simp only [Fin.sum_univ_two, helstromKet, spinRecordKet, Ket.apply, spinXRot, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, ite_true, Fin.reduceEq, ite_false,
      Complex.star_def, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
    have hcos : Real.cos (zSign s * θ / 2) = Real.cos (θ / 2) := by
      fin_cases s <;> simp [zSign, neg_div, Real.cos_neg]
    have hsin : Real.sin (zSign s * θ / 2) = zSign s * Real.sin (θ / 2) := by
      fin_cases s <;> simp [zSign, neg_div, Real.sin_neg]
    rw [hcos, hsin]
    simp only [Complex.ofReal_mul, Complex.ofReal_add]
    have hI : I * I = -1 := I_mul_I
    dsimp [σ]
    linear_combination -((Real.sqrt (1 / 2) : ℂ) *
      ((if 0 ≤ Real.sin θ then (1 : ℝ) else -1 : ℝ) : ℂ) * (zSign y : ℂ) * (zSign s : ℂ) *
      (Real.sin (θ / 2) : ℂ)) * hI
  rw [hinner, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have h2sin : 2 * Real.sin (θ / 2) * Real.cos (θ / 2) = Real.sin θ := by
    have h := Real.sin_two_mul (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rw [h2] at h
    exact h.symm
  have hcs := Real.cos_sq_add_sin_sq (θ / 2)
  have hσs : σ * Real.sin θ = |Real.sin θ| := by
    dsimp [σ]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
  have hσ2 : σ ^ 2 = 1 := by dsimp [σ]; split_ifs <;> norm_num
  have hzz : ∀ a b : Fin 2, zSign a * zSign b = if a = b then 1 else -1 := by
    intro a b; fin_cases a <;> fin_cases b <;> norm_num [zSign]
  unfold helstromError
  rw [mul_assoc σ (zSign y) (zSign s), hzz y s]
  by_cases hys : y = s
  · simp only [hys, ite_true]
    linear_combination (1 / 2) * hcs + (1 / 2) * Real.sin (θ / 2) ^ 2 * hσ2 +
      (1 / 2) * σ * h2sin + (1 / 2) * hσs
  · simp only [hys, ite_false]
    linear_combination (1 / 2) * hcs + (1 / 2) * Real.sin (θ / 2) ^ 2 * hσ2 -
      (1 / 2) * σ * h2sin - (1 / 2) * hσs

def helstromProdKet {N : ℕ} (g : Fin N → ℝ) (t : ℝ) (x : SpinConfig N) : Ket (SpinConfig N) where
  vec z := ∏ k : Fin N, helstromKet (g k * t) (x k) (z k)
  normalized' := by
    simp_rw [norm_prod, ← Finset.prod_pow]
    have h := Finset.prod_univ_sum (fun _ : Fin N => (Finset.univ : Finset (Fin 2)))
      fun k b => ‖helstromKet (g k * t) (x k) b‖ ^ 2
    simp only [Fintype.piFinset_univ] at h
    rw [← h]
    exact Finset.prod_eq_one fun k _ => (helstromKet (g k * t) (x k)).normalized

def helstromSpinPOVM {N : ℕ} (g : Fin N → ℝ) (t : ℝ) : POVM (SpinConfig N) (SpinConfig N) where
  mats x := (MState.pure (helstromProdKet g t x)).M
  nonneg x := (MState.pure (helstromProdKet g t x)).nonneg
  normalized := by
    apply HermitianMat.ext
    ext z w
    rw [HermitianMat.mat_finset_sum, Matrix.sum_apply, HermitianMat.mat_one, Matrix.one_apply]
    have hterm : ∀ x : SpinConfig N, (MState.pure (helstromProdKet g t x)).m z w =
        ∏ k : Fin N, helstromKet (g k * t) (x k) (z k) *
          star (helstromKet (g k * t) (x k) (w k)) := fun x => by
      rw [MState.pure_apply]
      change (∏ k : Fin N, helstromKet (g k * t) (x k) (z k)) *
        star (∏ k : Fin N, helstromKet (g k * t) (x k) (w k)) = _
      rw [star_prod, ← Finset.prod_mul_distrib]
    change (∑ x : SpinConfig N, (MState.pure (helstromProdKet g t x)).m z w) = _
    simp_rw [hterm]
    have h := Finset.prod_univ_sum (fun _ : Fin N => (Finset.univ : Finset (Fin 2)))
      fun k y => helstromKet (g k * t) y (z k) * star (helstromKet (g k * t) y (w k))
    simp only [Fintype.piFinset_univ] at h
    rw [← h]
    simp_rw [helstromKet_complete]
    by_cases hzw : z = w
    · subst hzw
      simp
    · simp only [hzw, ite_false]
      have hex : ∃ k : Fin N, z k ≠ w k := by
        by_contra hall
        push Not at hall
        exact hzw (funext hall)
      obtain ⟨k, hk⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

def helstromDist {N : ℕ} (g : Fin N → ℝ) (t : ℝ) (s : Fin 2) (k : Fin N) :
    ProbDistribution (Fin 2) :=
  ProbDistribution.mk'
    (fun y => if y = s then 1 - helstromError (g k * t) else helstromError (g k * t))
    (fun y => by
      have hb := helstromError_bounds (g k * t)
      split_ifs <;> linarith)
    (by
      fin_cases s <;> simp [Fin.sum_univ_two])

theorem spinStar_independentRecords {N : ℕ} (ρ_S : MState (Fin 2)) (g : Fin N → ℝ) (t : ℝ)
    (s : Fin 2) (hs : 0 < (ρ_S.m s s).re) :
    RecordCopiesDecoherence.IndependentRecords (evolvedState ρ_S g t) (helstromSpinPOVM g t)
      s (helstromDist g t s) ∧
    (∀ k : Fin N, (helstromDist g t s k s : ℝ) = 1 - helstromError (g k * t)) := by
  have hprior : (SpectrumBroadcastPointerDephasing.pointerPrior (evolvedState ρ_S g t) s : ℝ) =
      (ρ_S.m s s).re := by
    have h := SpectrumBroadcastInformationLoss.pointerPrior_diagonal (evolvedState ρ_S g t) s
    change (reducedSystemState ρ_S g t).m s s = _ at h
    rw [reducedSystemState_diag] at h
    have hre := congrArg Complex.re h
    simpa only [Complex.ofReal_re] using hre.symm
  have hblock : SpectrumBroadcastPointerDephasing.principalBlock (evolvedState ρ_S g t) s =
      (ρ_S.m s s).re • (MState.pure (prodRecordKet g t s)).M := by
    apply HermitianMat.ext
    ext z w
    change (evolvedState ρ_S g t).m (s, z) (s, w) =
      ((ρ_S.m s s).re : ℂ) * (MState.pure (prodRecordKet g t s)).m z w
    rw [evolvedState_entry, MState.pure_apply]
    have him : (ρ_S.m s s).im = 0 := by
      have h := Complex.le_def.mp (ρ_S.psd.diag_nonneg (i := s))
      exact h.2.symm
    have hreal : ρ_S.m s s = ((ρ_S.m s s).re : ℂ) := Complex.ext (by simp) (by simp [him])
    rw [hreal, Complex.ofReal_re, mul_assoc]
  refine ⟨fun x => ?_, fun k => by simp [helstromDist]⟩
  have hinner := EnvironmentRecordDecoherence.inner_principalBlock (evolvedState ρ_S g t)
    (helstromSpinPOVM g t) s x
  rw [hprior, hblock, HermitianMat.inner_smul_right] at hinner
  have hprob : ⟪(helstromSpinPOVM g t).mats x, (MState.pure (prodRecordKet g t s)).M⟫ =
      ∏ k : Fin N, (helstromDist g t s k (x k) : ℝ) := by
    rw [HermitianMat.inner_eq_re_trace]
    have htr : ((helstromSpinPOVM g t).mats x).mat * (MState.pure (prodRecordKet g t s)).m =
        Matrix.of fun z w =>
          helstromProdKet g t x z *
            (∑ u : SpinConfig N, star (helstromProdKet g t x u) * prodRecordKet g t s u) *
            star (prodRecordKet g t s w) := by
      ext z w
      change (∑ u : SpinConfig N,
          (helstromProdKet g t x z * star (helstromProdKet g t x u)) *
            (prodRecordKet g t s u * star (prodRecordKet g t s w))) = _
      simp only [Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => by ring
    let α : ℂ := ∑ u : SpinConfig N, star (helstromProdKet g t x u) * prodRecordKet g t s u
    have htrace : (((helstromSpinPOVM g t).mats x).mat *
        (MState.pure (prodRecordKet g t s)).m).trace = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
      rw [htr]
      change (∑ z : SpinConfig N,
          helstromProdKet g t x z * α * star (prodRecordKet g t s z)) = _
      have hreord : (∑ z : SpinConfig N,
          helstromProdKet g t x z * α * star (prodRecordKet g t s z)) =
          α * star α := by
        dsimp only [α]
        rw [star_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        simp only [star_mul', star_star]
        ring
      rw [hreord, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [htrace, Complex.ofReal_re]
    have hα : α = ∏ k : Fin N,
        ∑ b : Fin 2, star (helstromKet (g k * t) (x k) b) * spinRecordKet s (g k * t) b := by
      have hterm : ∀ u : SpinConfig N,
          star (helstromProdKet g t x u) * prodRecordKet g t s u =
            ∏ k : Fin N, star (helstromKet (g k * t) (x k) (u k)) *
              spinRecordKet s (g k * t) (u k) := fun u => by
        change star (∏ k : Fin N, helstromKet (g k * t) (x k) (u k)) *
          (∏ k : Fin N, spinRecordKet s (g k * t) (u k)) = _
        rw [star_prod, ← Finset.prod_mul_distrib]
      dsimp only [α]
      simp_rw [hterm]
      have h := Finset.prod_univ_sum (fun _ : Fin N => (Finset.univ : Finset (Fin 2)))
        fun k b => star (helstromKet (g k * t) (x k) b) * spinRecordKet s (g k * t) b
      simpa only [Fintype.piFinset_univ] using h.symm
    rw [hα, norm_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [helstromKet_prob]
    rfl
  rw [hprob] at hinner
  exact mul_left_cancel₀ hs.ne' hinner.symm

theorem spinStar_bridges_recordCopies_bound {N : ℕ} (ρ_S : MState (Fin 2)) (g₀ t : ℝ)
    (h0 : 0 < (ρ_S.m 0 0).re) (h1 : 0 < (ρ_S.m 1 1).re) :
    RecordCopiesDecoherence.IndependentRecords (evolvedState ρ_S (fun _ : Fin N => g₀) t)
      (helstromSpinPOVM (fun _ : Fin N => g₀) t) 0 (helstromDist (fun _ : Fin N => g₀) t 0) ∧
    RecordCopiesDecoherence.IndependentRecords (evolvedState ρ_S (fun _ : Fin N => g₀) t)
      (helstromSpinPOVM (fun _ : Fin N => g₀) t) 1 (helstromDist (fun _ : Fin N => g₀) t 1) ∧
    ‖(reducedSystemState ρ_S (fun _ : Fin N => g₀) t).m 0 1‖ =
      ‖ρ_S.m 0 1‖ * RecordCopiesDecoherence.noisyOverlap (helstromError (g₀ * t)) ^ N ∧
    ‖(reducedSystemState ρ_S (fun _ : Fin N => g₀) t).m 0 1‖ ≤
      RecordCopiesDecoherence.coherenceCeiling (evolvedState ρ_S (fun _ : Fin N => g₀) t) 0 1 *
        RecordCopiesDecoherence.noisyOverlap (helstromError (g₀ * t)) ^ N := by
  obtain ⟨hind0, hacc0⟩ := spinStar_independentRecords ρ_S (fun _ : Fin N => g₀) t 0 h0
  obtain ⟨hind1, hacc1⟩ := spinStar_independentRecords ρ_S (fun _ : Fin N => g₀) t 1 h1
  have hle := RecordCopiesDecoherence.norm_reduced_le_of_independent_records
    (evolvedState ρ_S (fun _ : Fin N => g₀) t) (helstromSpinPOVM (fun _ : Fin N => g₀) t)
    (by decide : (0 : Fin 2) ≠ 1) hind0 hind1 (helstromError_bounds (g₀ * t)).2
    (fun k => (hacc0 k).ge) (fun k => (hacc1 k).ge)
  have hexact : ‖(reducedSystemState ρ_S (fun _ : Fin N => g₀) t).m 0 1‖ =
      ‖ρ_S.m 0 1‖ * RecordCopiesDecoherence.noisyOverlap (helstromError (g₀ * t)) ^ N := by
    rw [(reducedSystemState_offDiag ρ_S (fun _ : Fin N => g₀) t).2, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, noisyOverlap_helstromError]
  exact ⟨hind0, hind1, hexact, hle⟩

end DecoherenceAndIndependentRecords

section QuantumDarwinismPlateau

def binaryEntropy (p : ℝ) : ℝ :=
  Real.negMulLog p + Real.negMulLog (1 - p)

def dephasedEntropy (p γ : ℝ) : ℝ :=
  binaryEntropy ((1 + Real.sqrt (1 - 4 * p * (1 - p) * (1 - γ ^ 2))) / 2)

theorem binaryEntropy_symm (p : ℝ) : binaryEntropy (1 - p) = binaryEntropy p := by
  unfold binaryEntropy
  ring_nf

theorem binaryEntropy_zero : binaryEntropy 0 = 0 := by
  unfold binaryEntropy
  simp [Real.negMulLog]

theorem binaryEntropy_one : binaryEntropy 1 = 0 := by
  rw [← binaryEntropy_symm]
  simpa using binaryEntropy_zero

theorem binaryEntropy_half : binaryEntropy (1 / 2) = Real.log 2 := by
  unfold binaryEntropy Real.negMulLog
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1, one_div, Real.log_inv]
  ring

theorem dephasedEntropy_zero (p : ℝ) :
    dephasedEntropy p 0 = binaryEntropy p := by
  unfold dephasedEntropy
  have hsq : 1 - 4 * p * (1 - p) * (1 - (0 : ℝ) ^ 2) = (2 * p - 1) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq_eq_abs]
  rcases le_total (1 / 2) p with hge | hle
  · rw [abs_of_nonneg (by linarith)]
    have h1 : (1 + (2 * p - 1)) / 2 = p := by ring
    rw [h1]
  · rw [abs_of_nonpos (by linarith)]
    have h1 : (1 + -(2 * p - 1)) / 2 = 1 - p := by ring
    rw [h1, binaryEntropy_symm]

theorem dephasedEntropy_one {p : ℝ} : dephasedEntropy p 1 = 0 := by
  unfold dephasedEntropy
  have h : (1 + Real.sqrt (1 - 4 * p * (1 - p) * (1 - (1 : ℝ) ^ 2))) / 2 = 1 := by
    norm_num
  rw [h, binaryEntropy_one]

theorem dephasedEntropy_neg (p γ : ℝ) : dephasedEntropy p (-γ) = dephasedEntropy p γ := by
  unfold dephasedEntropy
  rw [neg_sq]

theorem dephasedEntropy_continuous (p : ℝ) : Continuous (dephasedEntropy p) := by
  unfold dephasedEntropy binaryEntropy
  fun_prop

def qubitKet (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Ket (Fin 2) where
  vec s := if s = 0 then ((Real.sqrt p : ℝ) : ℂ) else ((Real.sqrt (1 - p) : ℝ) : ℂ)
  normalized' := by
    simp only [Fin.sum_univ_two, Fin.isValue, ite_true, Fin.reduceEq, ite_false,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hp0,
      Real.sq_sqrt (sub_nonneg.mpr hp1)]
    ring

def qubitDephasedState (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (γ : ℝ) (hγ : |γ| ≤ 1) :
    MState (Fin 2) where
  M := ⟨!![(p : ℂ), ((Real.sqrt (p * (1 - p)) * γ : ℝ) : ℂ);
           ((Real.sqrt (p * (1 - p)) * γ : ℝ) : ℂ), ((1 - p : ℝ) : ℂ)], by
    ext i j
    fin_cases i <;> fin_cases j <;> simp⟩
  nonneg := by
    apply HermitianMat.zero_le_iff.mpr
    change Matrix.PosSemidef !![(p : ℂ), ((Real.sqrt (p * (1 - p)) * γ : ℝ) : ℂ);
      ((Real.sqrt (p * (1 - p)) * γ : ℝ) : ℂ), ((1 - p : ℝ) : ℂ)]
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp
    · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply]
      have hre : ((star (v 0) * ((p : ℂ) * v 0 + ((Real.sqrt (p * (1 - p)) * γ : ℝ) : ℂ) * v 1) +
          star (v 1) * (((Real.sqrt (p * (1 - p)) * γ : ℝ) : ℂ) * v 0 +
            ((1 - p : ℝ) : ℂ) * v 1))).re =
          p * ‖v 0‖ ^ 2 + (1 - p) * ‖v 1‖ ^ 2 +
            2 * (Real.sqrt (p * (1 - p)) * γ) * (star (v 0) * v 1).re := by
        have h0 : (star (v 0) * ((p : ℂ) * v 0)).re = p * ‖v 0‖ ^ 2 := by
          have : star (v 0) * ((p : ℂ) * v 0) = ((p * ‖v 0‖ ^ 2 : ℝ) : ℂ) := by
            rw [← mul_assoc, mul_comm (star (v 0)) (p : ℂ), mul_assoc, Complex.star_def,
              Complex.conj_mul', Complex.ofReal_mul, Complex.ofReal_pow]
          rw [this, Complex.ofReal_re]
        have h1 : (star (v 1) * (((1 - p : ℝ) : ℂ) * v 1)).re = (1 - p) * ‖v 1‖ ^ 2 := by
          have : star (v 1) * (((1 - p : ℝ) : ℂ) * v 1) = (((1 - p) * ‖v 1‖ ^ 2 : ℝ) : ℂ) := by
            rw [← mul_assoc, mul_comm (star (v 1)) ((1 - p : ℝ) : ℂ), mul_assoc, Complex.star_def,
              Complex.conj_mul', Complex.ofReal_mul, Complex.ofReal_pow]
          rw [this, Complex.ofReal_re]
        have hc : (star (v 1) * v 0).re = (star (v 0) * v 1).re := by
          simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
          ring
        simp only [mul_add, Complex.add_re, h0, h1]
        have hm1 : (star (v 0) * (((Real.sqrt (p * (1 - p)) * γ : ℝ) : ℂ) * v 1)).re =
            Real.sqrt (p * (1 - p)) * γ * (star (v 0) * v 1).re := by
          have : star (v 0) * (((Real.sqrt (p * (1 - p)) * γ : ℝ) : ℂ) * v 1) =
              ((Real.sqrt (p * (1 - p)) * γ : ℝ) : ℂ) * (star (v 0) * v 1) := by ring
          rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        have hm2 : (star (v 1) * (((Real.sqrt (p * (1 - p)) * γ : ℝ) : ℂ) * v 0)).re =
            Real.sqrt (p * (1 - p)) * γ * (star (v 1) * v 0).re := by
          have : star (v 1) * (((Real.sqrt (p * (1 - p)) * γ : ℝ) : ℂ) * v 0) =
              ((Real.sqrt (p * (1 - p)) * γ : ℝ) : ℂ) * (star (v 1) * v 0) := by ring
          rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rw [hm1, hm2, hc]
        ring
      have him : ((star (v 0) * ((p : ℂ) * v 0 + ((Real.sqrt (p * (1 - p)) * γ : ℝ) : ℂ) * v 1) +
          star (v 1) * (((Real.sqrt (p * (1 - p)) * γ : ℝ) : ℂ) * v 0 +
            ((1 - p : ℝ) : ℂ) * v 1))).im = 0 := by
        have h0 : (star (v 0) * ((p : ℂ) * v 0)).im = 0 := by
          have : star (v 0) * ((p : ℂ) * v 0) = ((p * ‖v 0‖ ^ 2 : ℝ) : ℂ) := by
            rw [← mul_assoc, mul_comm (star (v 0)) (p : ℂ), mul_assoc, Complex.star_def,
              Complex.conj_mul', Complex.ofReal_mul, Complex.ofReal_pow]
          rw [this, Complex.ofReal_im]
        have h1 : (star (v 1) * (((1 - p : ℝ) : ℂ) * v 1)).im = 0 := by
          have : star (v 1) * (((1 - p : ℝ) : ℂ) * v 1) = (((1 - p) * ‖v 1‖ ^ 2 : ℝ) : ℂ) := by
            rw [← mul_assoc, mul_comm (star (v 1)) ((1 - p : ℝ) : ℂ), mul_assoc, Complex.star_def,
              Complex.conj_mul', Complex.ofReal_mul, Complex.ofReal_pow]
          rw [this, Complex.ofReal_im]
        have hc : (star (v 1) * v 0).im = -(star (v 0) * v 1).im := by
          simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
          ring
        simp only [mul_add, Complex.add_im, h0, h1, zero_add, add_zero]
        have hm1 : (star (v 0) * (((Real.sqrt (p * (1 - p)) * γ : ℝ) : ℂ) * v 1)).im =
            Real.sqrt (p * (1 - p)) * γ * (star (v 0) * v 1).im := by
          have : star (v 0) * (((Real.sqrt (p * (1 - p)) * γ : ℝ) : ℂ) * v 1) =
              ((Real.sqrt (p * (1 - p)) * γ : ℝ) : ℂ) * (star (v 0) * v 1) := by ring
          rw [this, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        have hm2 : (star (v 1) * (((Real.sqrt (p * (1 - p)) * γ : ℝ) : ℂ) * v 0)).im =
            Real.sqrt (p * (1 - p)) * γ * (star (v 1) * v 0).im := by
          have : star (v 1) * (((Real.sqrt (p * (1 - p)) * γ : ℝ) : ℂ) * v 0) =
              ((Real.sqrt (p * (1 - p)) * γ : ℝ) : ℂ) * (star (v 1) * v 0) := by ring
          rw [this, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        rw [hm1, hm2, hc]
        ring
      rw [Complex.le_def]
      refine ⟨?_, by rw [Complex.zero_im, him]⟩
      rw [Complex.zero_re, hre]
      have habs : |(star (v 0) * v 1).re| ≤ ‖v 0‖ * ‖v 1‖ := by
        calc |(star (v 0) * v 1).re| ≤ ‖star (v 0) * v 1‖ := Complex.abs_re_le_norm _
          _ = ‖v 0‖ * ‖v 1‖ := by rw [norm_mul, norm_star]
      have hcs : |Real.sqrt (p * (1 - p)) * γ * (star (v 0) * v 1).re| ≤
          Real.sqrt p * ‖v 0‖ * (Real.sqrt (1 - p) * ‖v 1‖) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul hp0]
        calc Real.sqrt p * Real.sqrt (1 - p) * |γ| * |(star (v 0) * v 1).re|
            ≤ Real.sqrt p * Real.sqrt (1 - p) * 1 * (‖v 0‖ * ‖v 1‖) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hγ
                (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) habs (abs_nonneg _)
                (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) zero_le_one)
          _ = Real.sqrt p * ‖v 0‖ * (Real.sqrt (1 - p) * ‖v 1‖) := by ring
      have hsq : 0 ≤ (Real.sqrt p * ‖v 0‖ - Real.sqrt (1 - p) * ‖v 1‖) ^ 2 := sq_nonneg _
      have hsp : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp0
      have hs1p : Real.sqrt (1 - p) ^ 2 = 1 - p := Real.sq_sqrt (sub_nonneg.mpr hp1)
      have hneg := (abs_le.mp hcs).1
      nlinarith [hsq, hsp, hs1p, hneg]
  tr := by
    change ((!![(p : ℂ), ((Real.sqrt (p * (1 - p)) * γ : ℝ) : ℂ);
      ((Real.sqrt (p * (1 - p)) * γ : ℝ) : ℂ), ((1 - p : ℝ) : ℂ)]).trace).re = 1
    simp [Matrix.trace, Fin.sum_univ_two]

theorem qubitDephasedState_Sᵥₙ {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {γ : ℝ} (hγ : |γ| ≤ 1) :
    Sᵥₙ (qubitDephasedState p hp0 hp1 γ hγ) = dephasedEntropy p γ := by
  let ρ := qubitDephasedState p hp0 hp1 γ hγ
  have hdisc_nonneg : 0 ≤ 1 - 4 * p * (1 - p) * (1 - γ ^ 2) := by
    have : 1 - 4 * p * (1 - p) * (1 - γ ^ 2) = (2 * p - 1) ^ 2 + 4 * p * (1 - p) * γ ^ 2 := by
      ring
    rw [this]
    have h1 : 0 ≤ 4 * p * (1 - p) * γ ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp0) (sub_nonneg.mpr hp1)) (sq_nonneg γ)
    linarith [sq_nonneg (2 * p - 1)]
  let d : ℝ := Real.sqrt (1 - 4 * p * (1 - p) * (1 - γ ^ 2))
  let e₁ : ℝ := (1 + d) / 2
  let e₂ : ℝ := (1 - d) / 2
  have hsum : e₁ + e₂ = 1 := by dsimp [e₁, e₂]; ring
  have hprod : e₁ * e₂ = p * (1 - p) - (Real.sqrt (p * (1 - p)) * γ) ^ 2 := by
    dsimp [e₁, e₂, d]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hp0 (sub_nonneg.mpr hp1))]
    have hsq := Real.sq_sqrt hdisc_nonneg
    nlinarith
  have hcp : ρ.m.charpoly =
      (Polynomial.X - Polynomial.C (e₁ : ℂ)) * (Polynomial.X - Polynomial.C (e₂ : ℂ)) := by
    have h00 : Polynomial.C.mapMatrix ρ.m 0 0 = Polynomial.C (p : ℂ) := rfl
    have h11 : Polynomial.C.mapMatrix ρ.m 1 1 = Polynomial.C ((1 - p : ℝ) : ℂ) := rfl
    have h01 : Polynomial.C.mapMatrix ρ.m 0 1 =
        Polynomial.C ((Real.sqrt (p * (1 - p)) * γ : ℝ) : ℂ) := rfl
    have h10 : Polynomial.C.mapMatrix ρ.m 1 0 =
        Polynomial.C ((Real.sqrt (p * (1 - p)) * γ : ℝ) : ℂ) := rfl
    rw [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Fin.isValue,
      ite_true, Fin.reduceEq, ite_false, zero_sub, neg_mul, mul_neg, h00, h11, h01, h10]
    have hsumC : (e₁ : ℂ) + (e₂ : ℂ) = 1 := by exact_mod_cast hsum
    have hprodC : (e₁ : ℂ) * (e₂ : ℂ) =
        (p : ℂ) * ((1 - p : ℝ) : ℂ) - ((Real.sqrt (p * (1 - p)) * γ : ℝ) : ℂ) ^ 2 := by
      exact_mod_cast hprod
    have h1 : (Polynomial.X - Polynomial.C (e₁ : ℂ)) * (Polynomial.X - Polynomial.C (e₂ : ℂ)) =
        Polynomial.X ^ 2 - Polynomial.C ((e₁ : ℂ) + (e₂ : ℂ)) * Polynomial.X +
          Polynomial.C ((e₁ : ℂ) * (e₂ : ℂ)) := by
      rw [map_add, map_mul]; ring
    have h2 : (Polynomial.X - Polynomial.C (p : ℂ)) *
          (Polynomial.X - Polynomial.C ((1 - p : ℝ) : ℂ)) -
        Polynomial.C ((Real.sqrt (p * (1 - p)) * γ : ℝ) : ℂ) *
          Polynomial.C ((Real.sqrt (p * (1 - p)) * γ : ℝ) : ℂ) =
        Polynomial.X ^ 2 - Polynomial.C ((p : ℂ) + ((1 - p : ℝ) : ℂ)) * Polynomial.X +
          Polynomial.C ((p : ℂ) * ((1 - p : ℝ) : ℂ) -
            ((Real.sqrt (p * (1 - p)) * γ : ℝ) : ℂ) ^ 2) := by
      rw [map_add, map_sub, map_mul, map_pow]; ring
    have hp1C : (p : ℂ) + ((1 - p : ℝ) : ℂ) = 1 := by push_cast; ring
    rw [h1, hsumC, hprodC, sub_neg_eq_add, ← sub_eq_add_neg]
    simpa only [hp1C] using h2
  have hroots_eq : ρ.m.charpoly.roots = (e₁ : ℂ) ::ₘ {(e₂ : ℂ)} := by
    rw [hcp, Polynomial.roots_mul
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Multiset.singleton_add]
  have hperm : Multiset.map ρ.M.H.eigenvalues Finset.univ.val = e₁ ::ₘ {e₂} := by
    have h1 := ρ.M.H.roots_charpoly_eq_eigenvalues
    rw [hroots_eq] at h1
    have h2 : Multiset.map Complex.ofReal (Multiset.map ρ.M.H.eigenvalues Finset.univ.val) =
        Multiset.map Complex.ofReal (e₁ ::ₘ {e₂}) := by
      rw [Multiset.map_map, Multiset.map_cons, Multiset.map_singleton]
      exact h1.symm
    exact Multiset.map_injective Complex.ofReal_injective h2
  change (∑ i : Fin 2, Real.negMulLog (ρ.M.H.eigenvalues i)) = dephasedEntropy p γ
  rw [Finset.sum_eq_multiset_sum]
  change (Multiset.map (Real.negMulLog ∘ ρ.M.H.eigenvalues) Finset.univ.val).sum = _
  rw [← Multiset.map_map, hperm]
  simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton]
  have he₂ : e₂ = 1 - e₁ := by linarith
  rw [he₂]
  rfl

abbrev FragConfig {N : ℕ} (F : Finset (Fin N)) : Type :=
  {k : Fin N // k ∈ F} → Fin 2

abbrev CompConfig {N : ℕ} (F : Finset (Fin N)) : Type :=
  FragConfig Fᶜ

def spinConfigSplitEquiv {N : ℕ} (F : Finset (Fin N)) :
    SpinConfig N ≃ FragConfig F × CompConfig F where
  toFun x := (fun k => x k.val, fun k => x k.val)
  invFun p k := if hk : k ∈ F then p.1 ⟨k, hk⟩ else p.2 ⟨k, Finset.mem_compl.mpr hk⟩
  left_inv x := by
    funext k
    by_cases hk : k ∈ F <;> simp [hk]
  right_inv p := by
    rcases p with ⟨xF, xC⟩
    ext k
    · simp [k.property]
    · have hnot : k.val ∉ F := Finset.mem_compl.mp k.property
      simp [hnot]

def evolvedPureKet {N : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (g : Fin N → ℝ) (t : ℝ) :
    Ket (Fin 2 × SpinConfig N) where
  vec z := qubitKet p hp0 hp1 z.1 * prodRecordKet g t z.1 z.2
  normalized' := by
    rw [Fintype.sum_prod_type]
    simp_rw [norm_mul, mul_pow, ← Finset.mul_sum, (prodRecordKet g t _).normalized, mul_one]
    exact (qubitKet p hp0 hp1).normalized

theorem evolvedState_pure_eq {N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (g : Fin N → ℝ) (t : ℝ) :
    evolvedState (MState.pure (qubitKet p hp0 hp1)) g t =
      MState.pure (evolvedPureKet p hp0 hp1 g t) := by
  apply MState.ext_m
  ext ⟨s, x⟩ ⟨s', y⟩
  rw [evolvedState_entry, MState.pure_apply, MState.pure_apply]
  simp only [evolvedPureKet, Ket.apply, star_mul']
  ring

def jointSFState {N : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (g : Fin N → ℝ) (t : ℝ)
    (F : Finset (Fin N)) : MState (Fin 2 × FragConfig F) :=
  let e : (Fin 2 × FragConfig F) × CompConfig F ≃ Fin 2 × SpinConfig N :=
    (Equiv.prodAssoc (Fin 2) (FragConfig F) (CompConfig F)).trans
      (Equiv.prodCongr (Equiv.refl (Fin 2)) (spinConfigSplitEquiv F).symm)
  ((evolvedState (MState.pure (qubitKet p hp0 hp1)) g t).relabel e).traceRight

def fragOverlap {N : ℕ} (g : Fin N → ℝ) (t : ℝ) (F : Finset (Fin N)) : ℝ :=
  ∏ k ∈ F, Real.cos (g k * t)

private theorem abs_fragOverlap_le_one {N : ℕ} (g : Fin N → ℝ) (t : ℝ) (F : Finset (Fin N)) :
    |fragOverlap g t F| ≤ 1 := by
  unfold fragOverlap
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun k _ => abs_nonneg _) (fun k _ => Real.abs_cos_le_one _)

private def subsetRecordKet {N : ℕ} (g : Fin N → ℝ) (t : ℝ) (S : Finset (Fin N))
    (s : Fin 2) : Ket (FragConfig S) where
  vec x := ∏ k : {k : Fin N // k ∈ S}, spinRecordKet s (g k.val * t) (x k)
  normalized' := by
    simp_rw [norm_prod, ← Finset.prod_pow]
    have h := Finset.prod_univ_sum
      (fun _ : {k : Fin N // k ∈ S} => (Finset.univ : Finset (Fin 2)))
      fun k b => ‖spinRecordKet s (g k.val * t) b‖ ^ 2
    simp only [Fintype.piFinset_univ] at h
    rw [← h]
    exact Finset.prod_eq_one fun k _ => (spinRecordKet s (g k.val * t)).normalized

private theorem subsetRecordKet_inner_zero_one {N : ℕ} (g : Fin N → ℝ) (t : ℝ)
    (S : Finset (Fin N)) :
    ∑ x : FragConfig S,
        star (subsetRecordKet g t S 0 x) * subsetRecordKet g t S 1 x =
      (fragOverlap g t S : ℂ) := by
  have hterm : ∀ x : FragConfig S,
      star (subsetRecordKet g t S 0 x) * subsetRecordKet g t S 1 x =
        ∏ k : {k : Fin N // k ∈ S},
          star (spinRecordKet 0 (g k.val * t) (x k)) * spinRecordKet 1 (g k.val * t) (x k) := by
    intro x
    change star (∏ k : {k : Fin N // k ∈ S}, spinRecordKet 0 (g k.val * t) (x k)) *
      (∏ k : {k : Fin N // k ∈ S}, spinRecordKet 1 (g k.val * t) (x k)) = _
    rw [star_prod, ← Finset.prod_mul_distrib]
  simp_rw [hterm]
  have h := Finset.prod_univ_sum
    (fun _ : {k : Fin N // k ∈ S} => (Finset.univ : Finset (Fin 2)))
    fun k b => star (spinRecordKet 0 (g k.val * t) b) * spinRecordKet 1 (g k.val * t) b
  simp only [Fintype.piFinset_univ] at h
  rw [← h, fragOverlap, Complex.ofReal_prod, ← Finset.prod_attach S]
  have hbij : (∏ k : {k : Fin N // k ∈ S},
      ∑ b : Fin 2, star (spinRecordKet 0 (g k.val * t) b) * spinRecordKet 1 (g k.val * t) b) =
      ∏ k ∈ S.attach, (Real.cos (g k.val * t) : ℂ) := by
    refine Finset.prod_congr rfl fun k _ => spinRecordKet_inner (g k.val * t)
  exact hbij

private theorem prodRecordKet_split {N : ℕ} (g : Fin N → ℝ) (t : ℝ) (F : Finset (Fin N))
    (s : Fin 2) (xF : FragConfig F) (xC : CompConfig F) :
    prodRecordKet g t s ((spinConfigSplitEquiv F).symm (xF, xC)) =
      subsetRecordKet g t F s xF * subsetRecordKet g t Fᶜ s xC := by
  change (∏ k : Fin N,
      spinRecordKet s (g k * t) ((spinConfigSplitEquiv F).symm (xF, xC) k)) =
    (∏ k : {k : Fin N // k ∈ F}, spinRecordKet s (g k.val * t) (xF k)) *
      (∏ k : {k : Fin N // k ∈ Fᶜ}, spinRecordKet s (g k.val * t) (xC k))
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin N => k ∈ F)]
  have hF_set : Finset.univ.filter (fun k : Fin N => k ∈ F) = F := by
    ext k; simp
  have hFc_set : Finset.univ.filter (fun k : Fin N => k ∉ F) = Fᶜ := by
    ext k; simp
  rw [hF_set, hFc_set, ← Finset.prod_attach F, ← Finset.prod_attach Fᶜ]
  congr 1
  · refine Finset.prod_congr rfl fun k _ => ?_
    simp [spinConfigSplitEquiv, k.property]
  · refine Finset.prod_congr rfl fun k _ => ?_
    have hnot : k.val ∉ F := Finset.mem_compl.mp k.property
    simp [spinConfigSplitEquiv, hnot]

private def subsetPurificationKet {N : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (g : Fin N → ℝ) (t : ℝ) (S : Finset (Fin N)) :
    Ket (Fin 2 × FragConfig S) where
  vec z := qubitKet p hp0 hp1 z.1 * subsetRecordKet g t S z.1 z.2
  normalized' := by
    rw [Fintype.sum_prod_type]
    simp_rw [norm_mul, mul_pow, ← Finset.mul_sum, (subsetRecordKet g t S _).normalized, mul_one]
    exact (qubitKet p hp0 hp1).normalized

private theorem subsetPurification_traceRight {N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (g : Fin N → ℝ) (t : ℝ) (S : Finset (Fin N)) :
    (MState.pure (subsetPurificationKet p hp0 hp1 g t S)).traceRight =
      qubitDephasedState p hp0 hp1 (fragOverlap g t S) (abs_fragOverlap_le_one g t S) := by
  apply MState.ext_m
  ext s s'
  change (∑ x : FragConfig S,
      (MState.pure (subsetPurificationKet p hp0 hp1 g t S)).m (s, x) (s', x)) = _
  have hterm : ∀ x : FragConfig S,
      (MState.pure (subsetPurificationKet p hp0 hp1 g t S)).m (s, x) (s', x) =
        qubitKet p hp0 hp1 s * star (qubitKet p hp0 hp1 s') *
          (subsetRecordKet g t S s x * star (subsetRecordKet g t S s' x)) := fun x => by
    rw [MState.pure_apply]
    change (qubitKet p hp0 hp1 s * subsetRecordKet g t S s x) *
      star (qubitKet p hp0 hp1 s' * subsetRecordKet g t S s' x) = _
    rw [star_mul']
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hself : ∀ r : Fin 2,
      (∑ x : FragConfig S, subsetRecordKet g t S r x * star (subsetRecordKet g t S r x)) = 1 := by
    intro r
    have ht : ∀ x : FragConfig S,
        subsetRecordKet g t S r x * star (subsetRecordKet g t S r x) =
        ((‖subsetRecordKet g t S r x‖ ^ 2 : ℝ) : ℂ) := fun x => by
      rw [mul_comm, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    simp_rw [ht, ← Complex.ofReal_sum, (subsetRecordKet g t S r).normalized, Complex.ofReal_one]
  have h01 : (∑ x : FragConfig S,
      subsetRecordKet g t S 0 x * star (subsetRecordKet g t S 1 x)) = (fragOverlap g t S : ℂ) := by
    have hconj := congrArg star (subsetRecordKet_inner_zero_one g t S)
    simp only [star_sum, star_mul', star_star] at hconj
    have hre : star ((fragOverlap g t S : ℂ)) = (fragOverlap g t S : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    rw [hre] at hconj
    exact hconj
  have h10 : (∑ x : FragConfig S,
      subsetRecordKet g t S 1 x * star (subsetRecordKet g t S 0 x)) = (fragOverlap g t S : ℂ) := by
    rw [← subsetRecordKet_inner_zero_one g t S]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  fin_cases s <;> fin_cases s' <;> simp only [Fin.zero_eta, Fin.mk_one]
  · rw [hself 0, mul_one]
    change ((Real.sqrt p : ℝ) : ℂ) * star ((Real.sqrt p : ℝ) : ℂ) = (p : ℂ)
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hp0]
  · rw [h01]
    change ((Real.sqrt p : ℝ) : ℂ) * star ((Real.sqrt (1 - p) : ℝ) : ℂ) *
        (fragOverlap g t S : ℂ) =
      ((Real.sqrt (p * (1 - p)) * fragOverlap g t S : ℝ) : ℂ)
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Real.sqrt_mul hp0]
  · rw [h10]
    change ((Real.sqrt (1 - p) : ℝ) : ℂ) * star ((Real.sqrt p : ℝ) : ℂ) *
        (fragOverlap g t S : ℂ) =
      ((Real.sqrt (p * (1 - p)) * fragOverlap g t S : ℝ) : ℂ)
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      mul_comm (Real.sqrt (1 - p)), Real.sqrt_mul hp0]
  · rw [hself 1, mul_one]
    change ((Real.sqrt (1 - p) : ℝ) : ℂ) * star ((Real.sqrt (1 - p) : ℝ) : ℂ) = ((1 - p : ℝ) : ℂ)
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (sub_nonneg.mpr hp1)]

theorem system_entropy_exact {N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (g : Fin N → ℝ) (t : ℝ) (F : Finset (Fin N)) :
    Sᵥₙ (jointSFState p hp0 hp1 g t F).traceRight =
      dephasedEntropy p (fragOverlap g t Finset.univ) := by
  have heq : (jointSFState p hp0 hp1 g t F).traceRight =
      qubitDephasedState p hp0 hp1 (fragOverlap g t Finset.univ)
        (abs_fragOverlap_le_one g t Finset.univ) := by
    apply MState.ext_m
    ext s s'
    have htr : (jointSFState p hp0 hp1 g t F).traceRight.m s s' =
        (reducedSystemState (MState.pure (qubitKet p hp0 hp1)) g t).m s s' := by
      change (∑ xF : FragConfig F, ∑ xC : CompConfig F,
          (evolvedState (MState.pure (qubitKet p hp0 hp1)) g t).m
            (s, (spinConfigSplitEquiv F).symm (xF, xC))
            (s', (spinConfigSplitEquiv F).symm (xF, xC))) =
        ∑ x : SpinConfig N,
          (evolvedState (MState.pure (qubitKet p hp0 hp1)) g t).m (s, x) (s', x)
      rw [← Fintype.sum_prod_type']
      exact (spinConfigSplitEquiv F).symm.sum_comp (fun x =>
        (evolvedState (MState.pure (qubitKet p hp0 hp1)) g t).m (s, x) (s', x))
    rw [htr]
    fin_cases s <;> fin_cases s'
    · change (reducedSystemState (MState.pure (qubitKet p hp0 hp1)) g t).m 0 0 = (p : ℂ)
      rw [reducedSystemState_diag, MState.pure_apply]
      change ((Real.sqrt p : ℝ) : ℂ) * star ((Real.sqrt p : ℝ) : ℂ) = (p : ℂ)
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hp0]
    · change (reducedSystemState (MState.pure (qubitKet p hp0 hp1)) g t).m 0 1 =
        ((Real.sqrt (p * (1 - p)) * fragOverlap g t Finset.univ : ℝ) : ℂ)
      rw [(reducedSystemState_offDiag _ g t).1, MState.pure_apply]
      change (fragOverlap g t Finset.univ : ℂ) *
          (((Real.sqrt p : ℝ) : ℂ) * star ((Real.sqrt (1 - p) : ℝ) : ℂ)) =
        ((Real.sqrt (p * (1 - p)) * fragOverlap g t Finset.univ : ℝ) : ℂ)
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        Real.sqrt_mul hp0, mul_comm]
    · change (reducedSystemState (MState.pure (qubitKet p hp0 hp1)) g t).m 1 0 =
        ((Real.sqrt (p * (1 - p)) * fragOverlap g t Finset.univ : ℝ) : ℂ)
      have h10 : (reducedSystemState (MState.pure (qubitKet p hp0 hp1)) g t).m 1 0 =
          star ((reducedSystemState (MState.pure (qubitKet p hp0 hp1)) g t).m 0 1) :=
        ((reducedSystemState (MState.pure (qubitKet p hp0 hp1)) g t).Hermitian.apply 1 0).symm
      rw [h10, (reducedSystemState_offDiag _ g t).1, MState.pure_apply]
      change star ((fragOverlap g t Finset.univ : ℂ) *
          (((Real.sqrt p : ℝ) : ℂ) * star ((Real.sqrt (1 - p) : ℝ) : ℂ))) =
        ((Real.sqrt (p * (1 - p)) * fragOverlap g t Finset.univ : ℝ) : ℂ)
      rw [star_mul', star_mul', star_star, Complex.star_def, Complex.conj_ofReal,
        Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        Real.sqrt_mul hp0, mul_comm]
    · change (reducedSystemState (MState.pure (qubitKet p hp0 hp1)) g t).m 1 1 = ((1 - p : ℝ) : ℂ)
      rw [reducedSystemState_diag, MState.pure_apply]
      change ((Real.sqrt (1 - p) : ℝ) : ℂ) * star ((Real.sqrt (1 - p) : ℝ) : ℂ) = ((1 - p : ℝ) : ℂ)
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (sub_nonneg.mpr hp1)]
  rw [heq, qubitDephasedState_Sᵥₙ]

theorem fragment_entropy_exact {N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (g : Fin N → ℝ) (t : ℝ) (F : Finset (Fin N)) :
    Sᵥₙ (jointSFState p hp0 hp1 g t F).traceLeft =
      dephasedEntropy p (fragOverlap g t F) := by
  have heq : (jointSFState p hp0 hp1 g t F).traceLeft =
      (MState.pure (subsetPurificationKet p hp0 hp1 g t F)).traceLeft := by
    apply MState.ext_m
    ext xF yF
    change (∑ s : Fin 2, ∑ xC : CompConfig F,
        (evolvedState (MState.pure (qubitKet p hp0 hp1)) g t).m
          (s, (spinConfigSplitEquiv F).symm (xF, xC))
          (s, (spinConfigSplitEquiv F).symm (yF, xC))) =
      ∑ s : Fin 2, (MState.pure (subsetPurificationKet p hp0 hp1 g t F)).m (s, xF) (s, yF)
    refine Finset.sum_congr rfl fun s _ => ?_
    have hterm : ∀ xC : CompConfig F,
        (evolvedState (MState.pure (qubitKet p hp0 hp1)) g t).m
          (s, (spinConfigSplitEquiv F).symm (xF, xC))
          (s, (spinConfigSplitEquiv F).symm (yF, xC)) =
        (MState.pure (subsetPurificationKet p hp0 hp1 g t F)).m (s, xF) (s, yF) *
          (subsetRecordKet g t Fᶜ s xC * star (subsetRecordKet g t Fᶜ s xC)) := fun xC => by
      rw [evolvedState_entry, prodRecordKet_split, prodRecordKet_split, MState.pure_apply,
        MState.pure_apply]
      change qubitKet p hp0 hp1 s * star (qubitKet p hp0 hp1 s) *
          (subsetRecordKet g t F s xF * subsetRecordKet g t Fᶜ s xC) *
          star (subsetRecordKet g t F s yF * subsetRecordKet g t Fᶜ s xC) =
        qubitKet p hp0 hp1 s * subsetRecordKet g t F s xF *
          star (qubitKet p hp0 hp1 s * subsetRecordKet g t F s yF) *
          (subsetRecordKet g t Fᶜ s xC * star (subsetRecordKet g t Fᶜ s xC))
      rw [star_mul', star_mul']
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hnormC : (∑ xC : CompConfig F,
        subsetRecordKet g t Fᶜ s xC * star (subsetRecordKet g t Fᶜ s xC)) = 1 := by
      have ht : ∀ xC : CompConfig F,
          subsetRecordKet g t Fᶜ s xC * star (subsetRecordKet g t Fᶜ s xC) =
          ((‖subsetRecordKet g t Fᶜ s xC‖ ^ 2 : ℝ) : ℂ) := fun xC => by
        rw [mul_comm, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      simp_rw [ht, ← Complex.ofReal_sum, (subsetRecordKet g t Fᶜ s).normalized, Complex.ofReal_one]
    rw [hnormC, mul_one]
  rw [heq, Sᵥₙ_of_partial_eq, subsetPurification_traceRight, qubitDephasedState_Sᵥₙ]

theorem jointSF_entropy_exact {N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (g : Fin N → ℝ) (t : ℝ) (F : Finset (Fin N)) :
    Sᵥₙ (jointSFState p hp0 hp1 g t F) =
      dephasedEntropy p (fragOverlap g t Fᶜ) := by
  let e : (Fin 2 × FragConfig F) × CompConfig F ≃ Fin 2 × SpinConfig N :=
    (Equiv.prodAssoc (Fin 2) (FragConfig F) (CompConfig F)).trans
      (Equiv.prodCongr (Equiv.refl (Fin 2)) (spinConfigSplitEquiv F).symm)
  let ψ : Ket ((Fin 2 × FragConfig F) × CompConfig F) :=
    { vec := fun z => evolvedPureKet p hp0 hp1 g t (e z)
      normalized' := (e.sum_comp (fun x => ‖evolvedPureKet p hp0 hp1 g t x‖ ^ 2)).trans
        (evolvedPureKet p hp0 hp1 g t).normalized }
  have hpure : (evolvedState (MState.pure (qubitKet p hp0 hp1)) g t).relabel e =
      MState.pure ψ := by
    rw [evolvedState_pure_eq]
    apply MState.ext_m
    ext z w
    rfl
  have hS_eq : Sᵥₙ (jointSFState p hp0 hp1 g t F) = Sᵥₙ (MState.pure ψ).traceLeft := by
    unfold jointSFState
    change Sᵥₙ (((evolvedState (MState.pure (qubitKet p hp0 hp1)) g t).relabel e).traceRight) = _
    rw [hpure, Sᵥₙ_of_partial_eq]
  have heq : (MState.pure ψ).traceLeft =
      (MState.pure (subsetPurificationKet p hp0 hp1 g t Fᶜ)).traceLeft := by
    apply MState.ext_m
    ext xC yC
    change (∑ q : Fin 2 × FragConfig F, (MState.pure ψ).m (q, xC) (q, yC)) =
      ∑ s : Fin 2, (MState.pure (subsetPurificationKet p hp0 hp1 g t Fᶜ)).m (s, xC) (s, yC)
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hterm : ∀ xF : FragConfig F,
        (MState.pure ψ).m ((s, xF), xC) ((s, xF), yC) =
        (MState.pure (subsetPurificationKet p hp0 hp1 g t Fᶜ)).m (s, xC) (s, yC) *
          (subsetRecordKet g t F s xF * star (subsetRecordKet g t F s xF)) := fun xF => by
      rw [MState.pure_apply, MState.pure_apply]
      change qubitKet p hp0 hp1 s * prodRecordKet g t s ((spinConfigSplitEquiv F).symm (xF, xC)) *
          star (qubitKet p hp0 hp1 s *
            prodRecordKet g t s ((spinConfigSplitEquiv F).symm (xF, yC))) =
        qubitKet p hp0 hp1 s * subsetRecordKet g t Fᶜ s xC *
          star (qubitKet p hp0 hp1 s * subsetRecordKet g t Fᶜ s yC) *
          (subsetRecordKet g t F s xF * star (subsetRecordKet g t F s xF))
      rw [prodRecordKet_split, prodRecordKet_split, star_mul', star_mul', star_mul']
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hnormF : (∑ xF : FragConfig F,
        subsetRecordKet g t F s xF * star (subsetRecordKet g t F s xF)) = 1 := by
      have ht : ∀ xF : FragConfig F,
          subsetRecordKet g t F s xF * star (subsetRecordKet g t F s xF) =
          ((‖subsetRecordKet g t F s xF‖ ^ 2 : ℝ) : ℂ) := fun xF => by
        rw [mul_comm, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      simp_rw [ht, ← Complex.ofReal_sum, (subsetRecordKet g t F s).normalized, Complex.ofReal_one]
    rw [hnormF, mul_one]
  rw [hS_eq, heq, Sᵥₙ_of_partial_eq, subsetPurification_traceRight, qubitDephasedState_Sᵥₙ]

theorem quantum_darwinism_mutual_info_exact {N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (g : Fin N → ℝ) (t : ℝ) (F : Finset (Fin N)) :
    qMutualInfo (jointSFState p hp0 hp1 g t F) =
      dephasedEntropy p (fragOverlap g t Finset.univ) +
        dephasedEntropy p (fragOverlap g t F) -
        dephasedEntropy p (fragOverlap g t Fᶜ) := by
  unfold qMutualInfo
  rw [system_entropy_exact, fragment_entropy_exact, jointSF_entropy_exact]

theorem quantum_darwinism_exact_plateau {N : ℕ} (hN : 0 < N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (g : Fin N → ℝ) (t : ℝ) (horth : ∀ k : Fin N, Real.cos (g k * t) = 0) :
    qMutualInfo (jointSFState p hp0 hp1 g t ∅) = 0 ∧
    (∀ F : Finset (Fin N), F.Nonempty → Fᶜ.Nonempty →
      qMutualInfo (jointSFState p hp0 hp1 g t F) = binaryEntropy p) ∧
    qMutualInfo (jointSFState p hp0 hp1 g t Finset.univ) = 2 * binaryEntropy p := by
  have huniv_ne : (Finset.univ : Finset (Fin N)).Nonempty :=
    ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hoverlap_zero : ∀ S : Finset (Fin N), S.Nonempty → fragOverlap g t S = 0 := by
    intro S ⟨k, hk⟩
    exact Finset.prod_eq_zero hk (horth k)
  have hoverlap_empty : fragOverlap g t ∅ = 1 := by simp [fragOverlap]
  refine ⟨?_, ?_, ?_⟩
  · rw [quantum_darwinism_mutual_info_exact, Finset.compl_empty,
      hoverlap_zero _ huniv_ne, hoverlap_empty, dephasedEntropy_zero, dephasedEntropy_one]
    ring
  · intro F hF hFc
    rw [quantum_darwinism_mutual_info_exact, hoverlap_zero _ huniv_ne, hoverlap_zero _ hF,
      hoverlap_zero _ hFc, dephasedEntropy_zero]
    ring
  · rw [quantum_darwinism_mutual_info_exact, Finset.compl_univ,
      hoverlap_zero _ huniv_ne, hoverlap_empty, dephasedEntropy_zero, dephasedEntropy_one]
    ring

theorem quantum_darwinism_asymptotic_plateau_and_redundancy {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {g₀ t : ℝ} (hlt : |Real.cos (g₀ * t)| < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (η : ℝ),
      1 ≤ m ∧
      0 < η ∧
      |Real.cos (g₀ * t)| ^ m < η ∧
      (∀ γ : ℝ, |γ| < η → |dephasedEntropy p γ - binaryEntropy p| ≤ δ / 3) ∧
      (∀ (N : ℕ) (F : Finset (Fin N)), m ≤ F.card → m ≤ Fᶜ.card →
        |qMutualInfo (jointSFState p hp0 hp1 (fun _ => g₀) t F) - binaryEntropy p| ≤ δ) ∧
      (∀ (N : ℕ), 2 * m ≤ N →
        ∃ obs : Fin (N / m) → Finset (Fin N),
          (∀ i j : Fin (N / m), i ≠ j → Disjoint (obs i) (obs j)) ∧
          (∀ i : Fin (N / m), (obs i).card = m) ∧
          (∀ i : Fin (N / m),
            |qMutualInfo (jointSFState p hp0 hp1 (fun _ => g₀) t (obs i)) -
              binaryEntropy p| ≤ δ)) := by
  have hcont : ContinuousAt (dephasedEntropy p) 0 := (dephasedEntropy_continuous p).continuousAt
  obtain ⟨η, hη, hball⟩ := Metric.continuousAt_iff.mp hcont (δ / 3) (by positivity)
  have hmod : ∀ γ : ℝ, |γ| < η → |dephasedEntropy p γ - binaryEntropy p| ≤ δ / 3 := by
    intro γ hγ
    have h := hball (by simpa [Real.dist_eq] using hγ)
    rw [dephasedEntropy_zero, Real.dist_eq] at h
    exact h.le
  have hpow : Tendsto (fun k : ℕ => |Real.cos (g₀ * t)| ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) hlt
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp (hpow.eventually (Iio_mem_nhds hη))
  let m : ℕ := max 1 m₀
  have hm1 : 1 ≤ m := le_max_left 1 m₀
  have hcm : |Real.cos (g₀ * t)| ^ m < η := hm₀ m (le_max_right 1 m₀)
  have hfrag_bound : ∀ (N : ℕ) (F : Finset (Fin N)), m ≤ F.card → m ≤ Fᶜ.card →
      |qMutualInfo (jointSFState p hp0 hp1 (fun _ => g₀) t F) - binaryEntropy p| ≤ δ := by
    intro N F hF hFc
    have hcard_univ : m ≤ (Finset.univ : Finset (Fin N)).card := by
      have hsum : F.card + Fᶜ.card = N := by
        simpa only [Fintype.card_fin] using Finset.card_add_card_compl F
      rw [Finset.card_univ, Fintype.card_fin]
      omega
    have hpow_le : ∀ S : Finset (Fin N), m ≤ S.card →
        |fragOverlap (fun _ => g₀) t S| < η := by
      intro S hS
      unfold fragOverlap
      rw [Finset.prod_const, abs_pow]
      exact lt_of_le_of_lt
        (pow_le_pow_of_le_one (abs_nonneg _) hlt.le hS) hcm
    have h1 := hmod _ (hpow_le Finset.univ hcard_univ)
    have h2 := hmod _ (hpow_le F hF)
    have h3 := hmod _ (hpow_le Fᶜ hFc)
    rw [quantum_darwinism_mutual_info_exact]
    have htri : |dephasedEntropy p (fragOverlap (fun _ : Fin N => g₀) t Finset.univ) +
        dephasedEntropy p (fragOverlap (fun _ : Fin N => g₀) t F) -
        dephasedEntropy p (fragOverlap (fun _ : Fin N => g₀) t Fᶜ) - binaryEntropy p| ≤
        |dephasedEntropy p (fragOverlap (fun _ : Fin N => g₀) t Finset.univ) - binaryEntropy p| +
        |dephasedEntropy p (fragOverlap (fun _ : Fin N => g₀) t F) - binaryEntropy p| +
        |dephasedEntropy p (fragOverlap (fun _ : Fin N => g₀) t Fᶜ) - binaryEntropy p| := by
      have hre : dephasedEntropy p (fragOverlap (fun _ : Fin N => g₀) t Finset.univ) +
          dephasedEntropy p (fragOverlap (fun _ : Fin N => g₀) t F) -
          dephasedEntropy p (fragOverlap (fun _ : Fin N => g₀) t Fᶜ) - binaryEntropy p =
          ((dephasedEntropy p (fragOverlap (fun _ : Fin N => g₀) t Finset.univ) - binaryEntropy p) +
          (dephasedEntropy p (fragOverlap (fun _ : Fin N => g₀) t F) - binaryEntropy p)) -
          (dephasedEntropy p (fragOverlap (fun _ : Fin N => g₀) t Fᶜ) - binaryEntropy p) := by ring
      rw [hre]
      exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    linarith
  refine ⟨m, η, hm1, hη, hcm, hmod, hfrag_bound, fun N hN => ?_⟩
  let obs : Fin (N / m) → Finset (Fin N) := fun i =>
    Finset.univ.filter fun k : Fin N => i.val * m ≤ k.val ∧ k.val < (i.val + 1) * m
  have hcard : ∀ i : Fin (N / m), (obs i).card = m := by
    intro i
    have hi_le : (i.val + 1) * m ≤ N := by
      have hi1 : i.val + 1 ≤ N / m := Nat.succ_le_of_lt i.isLt
      exact (Nat.mul_le_mul_right m hi1).trans (Nat.div_mul_le_self N m)
    have hi_add : (i.val + 1) * m = i.val * m + m := by ring
    have hbij : (obs i).card = (Finset.univ : Finset (Fin m)).card := by
      refine Finset.card_bij (fun k hk => ⟨k.val - i.val * m, by
          have h := (Finset.mem_filter.mp hk).2
          omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb h => by
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          have hval := congrArg Fin.val h
          dsimp only at hval
          exact Fin.ext (by omega))
        (fun j _ => ⟨⟨i.val * m + j.val, by
            have hj := j.isLt
            omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            dsimp only
            omega, by
            have hj := j.isLt
            dsimp only
            omega⟩,
          Fin.ext (by simp)⟩)
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  refine ⟨obs, fun i j hij => ?_, hcard, fun i => ?_⟩
  · rw [Finset.disjoint_left]
    intro k hki hkj
    have hi := (Finset.mem_filter.mp hki).2
    have hj := (Finset.mem_filter.mp hkj).2
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt' | hgt'
    · have : (i.val + 1) * m ≤ j.val * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hlt')
      omega
    · have : (j.val + 1) * m ≤ i.val * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hgt')
      omega
  · have hFc : m ≤ (obs i)ᶜ.card := by
      have hsum : (obs i).card + (obs i)ᶜ.card = N := by
        simpa only [Fintype.card_fin] using Finset.card_add_card_compl (obs i)
      rw [hcard i] at hsum
      omega
    exact hfrag_bound N (obs i) (hcard i).ge hFc

end QuantumDarwinismPlateau

section ConcreteWitnesses

theorem spinStar_darwinism_concrete_witness :
    let hp0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    let hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
    let g : Fin 4 → ℝ := fun _ => 1
    let t : ℝ := Real.pi / 2
    0 < binaryEntropy (1 / 2) ∧
    binaryEntropy (1 / 2) = Real.log 2 ∧
    helstromError (1 * t) = 0 ∧
    ‖(reducedSystemState (MState.pure (qubitKet (1 / 2) hp0 hp1)) g t).m 0 1‖ = 0 ∧
    qMutualInfo (jointSFState (1 / 2) hp0 hp1 g t ∅) = 0 ∧
    (∀ F : Finset (Fin 4), F.Nonempty → Fᶜ.Nonempty →
      qMutualInfo (jointSFState (1 / 2) hp0 hp1 g t F) = Real.log 2) ∧
    qMutualInfo (jointSFState (1 / 2) hp0 hp1 g t Finset.univ) = 2 * Real.log 2 := by
  intro hp0 hp1 g t
  have horth : ∀ k : Fin 4, Real.cos (g k * t) = 0 := fun _ => by
    simp [g, t, Real.cos_pi_div_two]
  obtain ⟨h0, hmid, hall⟩ := quantum_darwinism_exact_plateau (by norm_num : 0 < 4) hp0 hp1 g t horth
  refine ⟨by rw [binaryEntropy_half]; exact Real.log_pos one_lt_two, binaryEntropy_half, ?_, ?_,
    h0, fun F hF hFc => by rw [hmid F hF hFc, binaryEntropy_half],
    by rw [hall, binaryEntropy_half]⟩
  · unfold helstromError
    simp [t, Real.sin_pi_div_two]
  · rw [(reducedSystemState_offDiag _ g t).2]
    have hprod : (∏ k : Fin 4, |Real.cos (g k * t)|) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ ⟨0, by norm_num⟩) (by simp [horth])
    rw [hprod, mul_zero]

theorem spinStar_partial_record_witness :
    let hp0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    let hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
    let t : ℝ := Real.pi / 4
    0 < |Real.cos (1 * t)| ∧
    |Real.cos (1 * t)| < 1 ∧
    0 < helstromError (1 * t) ∧
    helstromError (1 * t) < 1 / 2 ∧
    (∀ N : ℕ, ‖(reducedSystemState (MState.pure (qubitKet (1 / 2) hp0 hp1))
        (fun _ : Fin N => (1 : ℝ)) t).m 0 1‖ ≤
      (1 / 2) * Real.exp (-((N : ℝ) * Real.pi ^ 2 / 32))) ∧
    (∀ δ : ℝ, 0 < δ → ∃ m : ℕ, 1 ≤ m ∧ ∀ N : ℕ, 2 * m ≤ N →
      ∃ obs : Fin (N / m) → Finset (Fin N),
        (∀ i j : Fin (N / m), i ≠ j → Disjoint (obs i) (obs j)) ∧
        (∀ i : Fin (N / m), (obs i).card = m) ∧
        (∀ i : Fin (N / m),
          |qMutualInfo (jointSFState (1 / 2) hp0 hp1 (fun _ : Fin N => (1 : ℝ)) t (obs i)) -
            Real.log 2| ≤ δ)) := by
  intro hp0 hp1 t
  have hcos : Real.cos (1 * t) = Real.sqrt 2 / 2 := by simp [t, Real.cos_pi_div_four]
  have hsin : Real.sin (1 * t) = Real.sqrt 2 / 2 := by simp [t, Real.sin_pi_div_four]
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hsq2_lt : Real.sqrt 2 < 2 := by
    have h : Real.sqrt 2 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hcos_pos : 0 < |Real.cos (1 * t)| := by
    rw [hcos, abs_of_pos (div_pos hsq2_pos two_pos)]
    exact div_pos hsq2_pos two_pos
  have hcos_lt : |Real.cos (1 * t)| < 1 := by
    rw [hcos, abs_of_pos (div_pos hsq2_pos two_pos)]
    linarith
  have herr_pos : 0 < helstromError (1 * t) := by
    unfold helstromError
    rw [hsin, abs_of_pos (div_pos hsq2_pos two_pos)]
    linarith
  have herr_lt : helstromError (1 * t) < 1 / 2 := by
    unfold helstromError
    rw [hsin, abs_of_pos (div_pos hsq2_pos two_pos)]
    linarith
  refine ⟨hcos_pos, hcos_lt, herr_pos, herr_lt, fun N => ?_, fun δ hδ => ?_⟩
  · have ht : ∀ _ : Fin N, |(1 : ℝ) * t| ≤ Real.pi / 2 := fun _ => by
      rw [one_mul, abs_of_pos (by dsimp [t]; positivity)]
      dsimp [t]
      linarith [Real.pi_pos]
    have h := decoherence_gaussian_timescale (MState.pure (qubitKet (1 / 2) hp0 hp1))
      (fun _ : Fin N => (1 : ℝ)) ht
    have hnorm01 : ‖(MState.pure (qubitKet (1 / 2) hp0 hp1)).m 0 1‖ = 1 / 2 := by
      rw [MState.pure_apply]
      simp only [qubitKet, Ket.apply, Fin.isValue, ite_true, Fin.reduceEq, ite_false,
        Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.norm_real,
        Real.norm_eq_abs]
      have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [h12, Real.mul_self_sqrt (by norm_num)]
      norm_num
    rw [hnorm01] at h
    refine h.trans_eq ?_
    congr 2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_pow,
      mul_one, t]
    ring
  · obtain ⟨m, -, hm1, -, -, -, -, hobs⟩ :=
      quantum_darwinism_asymptotic_plateau_and_redundancy hp0 hp1 hcos_lt hδ
    refine ⟨m, hm1, fun N hN => ?_⟩
    obtain ⟨obs, hdisj, hcard, hmi⟩ := hobs N hN
    refine ⟨obs, hdisj, hcard, fun i => ?_⟩
    simpa only [binaryEntropy_half] using hmi i

end ConcreteWitnesses

assert_pure_kernel singleSpinX_apply_eq_sigmaX_prod
assert_pure_kernel spinStarHamiltonian_isHermitian
assert_pure_kernel spinStarUnitaryMat_zero
assert_pure_kernel spinStarUnitaryMat_conjTranspose
assert_pure_kernel spinStarUnitaryMat_mul
assert_pure_kernel spinStarUnitaryMat_mem_unitary
assert_pure_kernel spinStarUnitaryMat_schrodinger
assert_pure_kernel spinStarUnitaryMat_unique_schrodinger
assert_pure_kernel spinStarUnitaryMat_eq_exp
assert_pure_kernel spinRecordKet_inner
assert_pure_kernel spinRecordKet_inner_self
assert_pure_kernel evolvedState_entry
assert_pure_kernel prodRecordKet_inner_zero_one
assert_pure_kernel reducedSystemState_diag
assert_pure_kernel reducedSystemState_offDiag
assert_pure_kernel abs_cos_le_exp_neg_half_sq
assert_pure_kernel decoherence_gaussian_timescale
assert_pure_kernel decoherence_uniform_timescale
assert_pure_kernel decoherence_uniform_exp_decay_in_N
assert_pure_kernel helstromError_bounds
assert_pure_kernel noisyOverlap_helstromError
assert_pure_kernel spinStar_independentRecords
assert_pure_kernel spinStar_bridges_recordCopies_bound
assert_pure_kernel binaryEntropy_symm
assert_pure_kernel binaryEntropy_zero
assert_pure_kernel binaryEntropy_one
assert_pure_kernel binaryEntropy_half
assert_pure_kernel dephasedEntropy_zero
assert_pure_kernel dephasedEntropy_one
assert_pure_kernel dephasedEntropy_neg
assert_pure_kernel dephasedEntropy_continuous
assert_pure_kernel qubitDephasedState_Sᵥₙ
assert_pure_kernel evolvedState_pure_eq
assert_pure_kernel system_entropy_exact
assert_pure_kernel fragment_entropy_exact
assert_pure_kernel jointSF_entropy_exact
assert_pure_kernel quantum_darwinism_mutual_info_exact
assert_pure_kernel quantum_darwinism_exact_plateau
assert_pure_kernel quantum_darwinism_asymptotic_plateau_and_redundancy
assert_pure_kernel spinStar_darwinism_concrete_witness
assert_pure_kernel spinStar_partial_record_witness

end PhysProof.QuantumDarwinism.SpinEnvironmentDecoherence
