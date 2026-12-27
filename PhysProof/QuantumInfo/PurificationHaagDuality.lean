import PhysProof.QuantumInfo.Ket
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Star.Subalgebra
import PhysProof.Util.AssertPureKernel

/-! Purification Uniqueness and Haag Duality — For commuting *-algebras of finite matrices, purifications are unique up to Bob's unitaries exactly when Bob has every operator that commutes with Alice's. Not in infinite dimensions. -/

set_option linter.style.longLine false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

noncomputable section

open scoped BigOperators ComplexOrder Matrix Kronecker
open Submodule Module

namespace PhysProof.QuantumInfo.PurificationHaagDuality

section AlgebraDefs

variable {d : Type*} [Fintype d] [DecidableEq d]

def commutant (M : StarSubalgebra ℂ (Matrix d d ℂ)) :
    StarSubalgebra ℂ (Matrix d d ℂ) where
  carrier := { X | ∀ a ∈ M, X * a = a * X }
  mul_mem' {X Y} hX hY a ha := by
    rw [Matrix.mul_assoc, hY a ha, ← Matrix.mul_assoc, hX a ha, Matrix.mul_assoc]
  one_mem' a _ := by simp
  add_mem' {X Y} hX hY a ha := by
    rw [Matrix.add_mul, Matrix.mul_add, hX a ha, hY a ha]
  zero_mem' a _ := by simp
  algebraMap_mem' c a _ := by
    rw [Algebra.algebraMap_eq_smul_one]
    simp
  star_mem' {X} hX a ha := by
    have hstar : star a ∈ M := star_mem ha
    have h1 := hX (star a) hstar
    have h2 := congrArg star h1
    simpa [star_mul, star_star] using h2.symm

def Commutes (M_A M_B : StarSubalgebra ℂ (Matrix d d ℂ)) : Prop :=
  M_B ≤ commutant M_A

def HaagDuality (M_A M_B : StarSubalgebra ℂ (Matrix d d ℂ)) : Prop :=
  M_B = commutant M_A

def ketToEuclid {d : Type*} [Fintype d] (ψ : Ket d) : EuclideanSpace ℂ d :=
  WithLp.toLp 2 ψ.vec

theorem norm_ketToEuclid {d : Type*} [Fintype d] (ψ : Ket d) : ‖ketToEuclid ψ‖ = 1 := by
  have hsq : ‖ketToEuclid ψ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa [ketToEuclid, Real.norm_eq_abs] using ψ.normalized'
  nlinarith [norm_nonneg (ketToEuclid ψ)]

def SameMarginal (M_A : StarSubalgebra ℂ (Matrix d d ℂ)) (ψ φ : Ket d) : Prop :=
  ∀ a ∈ M_A,
    inner ℂ (ketToEuclid ψ) (a.toEuclideanLin (ketToEuclid ψ)) =
    inner ℂ (ketToEuclid φ) (a.toEuclideanLin (ketToEuclid φ))

def UhlmannProperty (M_A M_B : StarSubalgebra ℂ (Matrix d d ℂ)) : Prop :=
  ∀ ψ φ : Ket d, SameMarginal M_A ψ φ →
    ∀ ε : ℝ, 0 < ε →
      ∃ U ∈ M_B, Uᴴ * U = 1 ∧
        1 - ε ≤ ‖inner ℂ (ketToEuclid φ) (U.toEuclideanLin (ketToEuclid ψ))‖

def ExactUnitaryPurification (M_A M_B : StarSubalgebra ℂ (Matrix d d ℂ)) : Prop :=
  ∀ ψ φ : Ket d, SameMarginal M_A ψ φ →
    ∃ U ∈ M_B, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      U.toEuclideanLin (ketToEuclid ψ) = ketToEuclid φ

end AlgebraDefs

section ProjectionsAndBicommutant

variable {d : Type*} [Fintype d] [DecidableEq d]

private theorem orth_proj_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (K : Submodule ℂ E) (x : E) :
    x = (K.orthogonalProjectionOnto x : E) + (Kᗮ.orthogonalProjectionOnto x : E) := by
  obtain ⟨y, hy, z, hz, rfl⟩ := K.exists_add_mem_mem_orthogonal x
  have h1 : (K.orthogonalProjectionOnto (y + z) : E) = y := by
    rw [map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨y, hy⟩,
      Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hz]
    simp
  have h2 : (Kᗮ.orthogonalProjectionOnto (y + z) : E) = z := by
    have hy' : y ∈ Kᗮᗮ := Submodule.le_orthogonal_orthogonal K hy
    rw [map_add, Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hy',
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨z, hz⟩]
    simp
  rw [h1, h2]

private def projEndo (K : Submodule ℂ (EuclideanSpace ℂ d)) :
    EuclideanSpace ℂ d →ₗ[ℂ] EuclideanSpace ℂ d :=
  K.subtype.comp K.orthogonalProjectionOnto.toLinearMap

private def projMat (K : Submodule ℂ (EuclideanSpace ℂ d)) : Matrix d d ℂ :=
  Matrix.toEuclideanLin.symm (projEndo K)

private theorem toEuclideanLin_projMat (K : Submodule ℂ (EuclideanSpace ℂ d)) :
    (projMat K).toEuclideanLin = projEndo K :=
  Matrix.toEuclideanLin.apply_symm_apply (projEndo K)

private theorem projMat_apply_mem {K : Submodule ℂ (EuclideanSpace ℂ d)}
    {x : EuclideanSpace ℂ d} (hx : x ∈ K) :
    (projMat K).toEuclideanLin x = x := by
  rw [toEuclideanLin_projMat]
  change (K.orthogonalProjectionOnto x : EuclideanSpace ℂ d) = x
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x, hx⟩]

private theorem projMat_apply_orthogonal {K : Submodule ℂ (EuclideanSpace ℂ d)}
    {x : EuclideanSpace ℂ d} (hx : x ∈ Kᗮ) :
    (projMat K).toEuclideanLin x = 0 := by
  rw [toEuclideanLin_projMat]
  change (K.orthogonalProjectionOnto x : EuclideanSpace ℂ d) = 0
  rw [Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hx]
  rfl

private theorem projMat_mem_range (K : Submodule ℂ (EuclideanSpace ℂ d))
    (x : EuclideanSpace ℂ d) :
    (projMat K).toEuclideanLin x ∈ K := by
  rw [toEuclideanLin_projMat]
  exact (K.orthogonalProjectionOnto x).property

private theorem projMat_mem_commutant
    (M : StarSubalgebra ℂ (Matrix d d ℂ))
    (K : Submodule ℂ (EuclideanSpace ℂ d))
    (hinv : ∀ a ∈ M, ∀ x ∈ K, a.toEuclideanLin x ∈ K) :
    projMat K ∈ commutant M := by
  intro a ha
  apply Matrix.toEuclideanLin.injective
  ext x
  obtain ⟨y, hy, z, hz, rfl⟩ := K.exists_add_mem_mem_orthogonal x
  have hay : a.toEuclideanLin y ∈ K := hinv a ha y hy
  have haz : a.toEuclideanLin z ∈ Kᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    have hadj : inner ℂ w (a.toEuclideanLin z) =
        inner ℂ (aᴴ.toEuclideanLin w) z := by
      rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      exact (LinearMap.adjoint_inner_left a.toEuclideanLin z w).symm
    rw [hadj]
    exact (K.mem_orthogonal z).mp hz (aᴴ.toEuclideanLin w) (hinv aᴴ (star_mem ha) w hw)
  have hmul_lhs : (projMat K * a).toEuclideanLin (y + z) =
      (projMat K).toEuclideanLin (a.toEuclideanLin (y + z)) := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have hmul_rhs : (a * projMat K).toEuclideanLin (y + z) =
      a.toEuclideanLin ((projMat K).toEuclideanLin (y + z)) := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  rw [hmul_lhs, hmul_rhs, map_add, map_add, map_add,
    projMat_apply_mem hay, projMat_apply_orthogonal haz, add_zero,
    projMat_apply_mem hy, projMat_apply_orthogonal hz, add_zero]

private def ampMat (A : Matrix d d ℂ) : Matrix (d × d) (d × d) ℂ :=
  A ⊗ₖ (1 : Matrix d d ℂ)

private theorem ampMat_mul (A B : Matrix d d ℂ) :
    ampMat (A * B) = ampMat A * ampMat B := by
  unfold ampMat
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

omit [Fintype d] in
private theorem ampMat_conjTranspose (A : Matrix d d ℂ) :
    (ampMat A)ᴴ = ampMat Aᴴ := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [ampMat, Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]

private def ampAlgebra (M : StarSubalgebra ℂ (Matrix d d ℂ)) :
    StarSubalgebra ℂ (Matrix (d × d) (d × d) ℂ) where
  carrier := { Y | ∃ a ∈ M, Y = ampMat a }
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, M.mul_mem ha hb, (ampMat_mul a b).symm⟩
  one_mem' := ⟨1, M.one_mem, by
    ext ⟨i, k⟩ ⟨j, l⟩
    simp only [ampMat, Matrix.kronecker_apply, Matrix.one_apply]
    by_cases hij : i = j <;> by_cases hkl : k = l <;> simp [hij, hkl]⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    refine ⟨a + b, M.add_mem ha hb, ?_⟩
    ext ⟨i, k⟩ ⟨j, l⟩
    simp [ampMat, add_mul]
  zero_mem' := ⟨0, M.zero_mem, by
    ext ⟨i, k⟩ ⟨j, l⟩
    simp [ampMat]⟩
  algebraMap_mem' c := ⟨algebraMap ℂ (Matrix d d ℂ) c, M.algebraMap_mem c, by
    ext ⟨i, k⟩ ⟨j, l⟩
    simp only [ampMat, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.kronecker_apply,
      Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j <;> by_cases hkl : k = l <;> simp [hij, hkl]⟩
  star_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨star a, star_mem ha, ampMat_conjTranspose a⟩

theorem double_commutant (M : StarSubalgebra ℂ (Matrix d d ℂ)) :
    commutant (commutant M) = M := by
  apply le_antisymm
  · intro X hX
    let Ω : EuclideanSpace ℂ (d × d) :=
      WithLp.toLp 2 (fun p : d × d => if p.1 = p.2 then (1 : ℂ) else 0)
    let K : Submodule ℂ (EuclideanSpace ℂ (d × d)) :=
      { carrier := { v | ∃ a ∈ M, v = (ampMat a).toEuclideanLin Ω }
        add_mem' := by
          rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
          refine ⟨a + b, M.add_mem ha hb, ?_⟩
          ext ⟨i, k⟩
          simp [ampMat, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
            add_mul, Finset.sum_add_distrib]
        zero_mem' := ⟨0, M.zero_mem, by
          ext ⟨i, k⟩
          simp [ampMat, Matrix.toEuclideanLin]⟩
        smul_mem' := by
          rintro c _ ⟨a, ha, rfl⟩
          refine ⟨c • a, M.smul_mem ha c, ?_⟩
          ext ⟨i, k⟩
          simp [ampMat, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
            mul_assoc, Finset.mul_sum] }
    have hK_inv : ∀ Y ∈ ampAlgebra M, ∀ v ∈ K, Y.toEuclideanLin v ∈ K := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      refine ⟨a * b, M.mul_mem ha hb, ?_⟩
      rw [ampMat_mul]
      ext ⟨i, k⟩
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    let Q : Matrix (d × d) (d × d) ℂ := projMat K
    have hQ_comm : Q ∈ commutant (ampAlgebra M) := projMat_mem_commutant (ampAlgebra M) K hK_inv
    have hQ_blocks : ∀ k l : d,
        (Matrix.of fun i j => Q (i, k) (j, l)) ∈ commutant M := by
      intro k l a ha
      have hQa := hQ_comm (ampMat a) ⟨a, ha, rfl⟩
      ext i j
      have hent := congrFun₂ hQa (i, k) (j, l)
      simp only [Matrix.mul_apply, ampMat, Matrix.kronecker_apply, Matrix.one_apply,
        Fintype.sum_prod_type] at hent
      have hlhs : (∑ r : d, ∑ s : d, Q (i, k) (r, s) * (a r j * if s = l then (1 : ℂ) else 0)) =
          ∑ r : d, Q (i, k) (r, l) * a r j := by
        refine Finset.sum_congr rfl fun r _ => ?_
        have : ∀ s : d, Q (i, k) (r, s) * (a r j * if s = l then (1 : ℂ) else 0) =
            if s = l then Q (i, k) (r, l) * a r j else 0 := fun s => by
          by_cases hsl : s = l
          · subst hsl; simp
          · simp [hsl]
        simp_rw [this]
        simp
      have hrhs : (∑ r : d, ∑ s : d, (a i r * if k = s then (1 : ℂ) else 0) * Q (r, s) (j, l)) =
          ∑ r : d, a i r * Q (r, k) (j, l) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        have : ∀ s : d, (a i r * if k = s then (1 : ℂ) else 0) * Q (r, s) (j, l) =
            if s = k then a i r * Q (r, k) (j, l) else 0 := fun s => by
          by_cases hsk : s = k
          · subst hsk; simp
          · simp [hsk, Ne.symm hsk]
        simp_rw [this]
        simp
      rw [hlhs, hrhs] at hent
      simpa [Matrix.mul_apply, Matrix.of_apply] using hent
    have hQX : Q * ampMat X = ampMat X * Q := by
      ext ⟨i, k⟩ ⟨j, l⟩
      have hblock := hX (Matrix.of fun r s => Q (r, k) (s, l)) (hQ_blocks k l)
      have hent := congrFun₂ hblock i j
      simp only [Matrix.mul_apply, Matrix.of_apply] at hent
      simp only [Matrix.mul_apply, ampMat, Matrix.kronecker_apply, Matrix.one_apply,
        Fintype.sum_prod_type]
      have hlhs : (∑ r : d, ∑ s : d, Q (i, k) (r, s) * (X r j * if s = l then (1 : ℂ) else 0)) =
          ∑ r : d, Q (i, k) (r, l) * X r j := by
        refine Finset.sum_congr rfl fun r _ => ?_
        have : ∀ s : d, Q (i, k) (r, s) * (X r j * if s = l then (1 : ℂ) else 0) =
            if s = l then Q (i, k) (r, l) * X r j else 0 := fun s => by
          by_cases hsl : s = l
          · subst hsl; simp
          · simp [hsl]
        simp_rw [this]
        simp
      have hrhs : (∑ r : d, ∑ s : d, (X i r * if k = s then (1 : ℂ) else 0) * Q (r, s) (j, l)) =
          ∑ r : d, X i r * Q (r, k) (j, l) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        have : ∀ s : d, (X i r * if k = s then (1 : ℂ) else 0) * Q (r, s) (j, l) =
            if s = k then X i r * Q (r, k) (j, l) else 0 := fun s => by
          by_cases hsk : s = k
          · subst hsk; simp
          · simp [hsk, Ne.symm hsk]
        simp_rw [this]
        simp
      rw [hlhs, hrhs]
      exact hent.symm
    have evalAmp : ∀ (A : Matrix d d ℂ) (i k : d),
        ((ampMat A).toEuclideanLin Ω).ofLp (i, k) = A i k := fun A i k => by
      simp only [ampMat, Ω, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.kronecker_apply, Matrix.one_apply, Fintype.sum_prod_type]
      have : ∀ r : d, (∑ s : d, A i r * (if k = s then (1 : ℂ) else 0) *
          (if r = s then (1 : ℂ) else 0)) = if r = k then A i k else 0 := fun r => by
        by_cases hrk : r = k
        · subst hrk
          simp only [ite_true]
          have h2 : ∀ s : d, A i r * (if r = s then (1 : ℂ) else 0) *
              (if r = s then (1 : ℂ) else 0) = if s = r then A i r else 0 := fun s => by
            by_cases hsr : s = r
            · subst hsr; simp
            · simp [hsr, Ne.symm hsr]
          simp_rw [h2]
          simp
        · simp only [hrk, ite_false]
          apply Finset.sum_eq_zero
          intro s _
          by_cases hks : k = s
          · subst hks; simp [hrk]
          · simp [hks]
      simp_rw [this]
      simp
    have hΩ_mem : Ω ∈ K := by
      refine ⟨1, M.one_mem, ?_⟩
      ext ⟨i, k⟩
      change Ω.ofLp (i, k) = ((ampMat (1 : Matrix d d ℂ)).toEuclideanLin Ω).ofLp (i, k)
      rw [evalAmp 1 i k]
      simp [Ω, Matrix.one_apply]
    have hXΩ_mem : (ampMat X).toEuclideanLin Ω ∈ K := by
      have h1 : (ampMat X).toEuclideanLin Ω =
          Q.toEuclideanLin ((ampMat X).toEuclideanLin Ω) := by
        have hmul1 : (Q * ampMat X).toEuclideanLin Ω = Q.toEuclideanLin ((ampMat X).toEuclideanLin Ω) := by
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
        have hmul2 : (ampMat X * Q).toEuclideanLin Ω = (ampMat X).toEuclideanLin (Q.toEuclideanLin Ω) := by
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
        rw [← hmul1, hQX, hmul2, projMat_apply_mem hΩ_mem]
      rw [h1]
      exact projMat_mem_range K _
    rcases hXΩ_mem with ⟨b, hb, hXb⟩
    have hXeq : X = b := by
      ext i k
      have hent := congrFun (congrArg WithLp.ofLp hXb) (i, k)
      rw [evalAmp X i k, evalAmp b i k] at hent
      exact hent
    rwa [hXeq]
  · intro a ha b hb
    exact (hb a ha).symm

theorem haagDuality_symm (M_A M_B : StarSubalgebra ℂ (Matrix d d ℂ)) :
    HaagDuality M_A M_B ↔ HaagDuality M_B M_A := by
  constructor
  · intro h
    rw [HaagDuality, h, double_commutant]
  · intro h
    rw [HaagDuality, h, double_commutant]

end ProjectionsAndBicommutant

section SpectralLagrange

variable {d : Type*} [Fintype d] [DecidableEq d]

private def listProdMat : List (Matrix d d ℂ) → Matrix d d ℂ
  | [] => 1
  | A :: L => A * listProdMat L

private theorem listProdMat_mem {N : StarSubalgebra ℂ (Matrix d d ℂ)} :
    ∀ L : List (Matrix d d ℂ), (∀ A ∈ L, A ∈ N) → listProdMat L ∈ N
  | [], _ => N.one_mem
  | A :: L, h =>
    N.mul_mem (h A (List.mem_cons_self ..))
      (listProdMat_mem L fun B hB => h B (List.mem_cons_of_mem A hB))

private def spectralProj {H : Matrix d d ℂ} (hH : H.IsHermitian) (μ : ℝ) : Matrix d d ℂ :=
  let L : List ℝ := ((Finset.univ.image hH.eigenvalues).erase μ).toList
  listProdMat (L.map fun ν => (((μ - ν : ℝ) : ℂ)⁻¹ • (H - ((ν : ℝ) : ℂ) • (1 : Matrix d d ℂ))))

private theorem spectralProj_mem {N : StarSubalgebra ℂ (Matrix d d ℂ)}
    {H : Matrix d d ℂ} (hHN : H ∈ N) (hH : H.IsHermitian) (μ : ℝ) :
    spectralProj hH μ ∈ N := by
  unfold spectralProj
  refine listProdMat_mem _ ?_
  intro A hA
  rcases List.mem_map.mp hA with ⟨ν, _, rfl⟩
  exact N.smul_mem (N.sub_mem hHN (N.smul_mem N.one_mem _)) _

private theorem spectralProj_apply_eigenvector {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (μ : ℝ) (i : d) :
    (spectralProj hH μ).toEuclideanLin (hH.eigenvectorBasis i) =
      if hH.eigenvalues i = μ then hH.eigenvectorBasis i else 0 := by
  have hfactor : ∀ (L : List ℝ),
      (listProdMat (L.map fun ν => (((μ - ν : ℝ) : ℂ)⁻¹ •
          (H - ((ν : ℝ) : ℂ) • (1 : Matrix d d ℂ))))).toEuclideanLin
        (hH.eigenvectorBasis i) =
      ((L.map fun ν => (((μ - ν : ℝ) : ℂ)⁻¹ * (((hH.eigenvalues i - ν : ℝ) : ℂ)))).prod) •
        hH.eigenvectorBasis i := by
    intro L
    induction L with
    | nil =>
      change (1 : Matrix d d ℂ).toEuclideanLin (hH.eigenvectorBasis i) =
        (1 : ℂ) • hH.eigenvectorBasis i
      simp [Matrix.toEuclideanLin]
    | cons a t ih =>
      simp only [List.map_cons, listProdMat, List.prod_cons]
      have hmul : ((((μ - a : ℝ) : ℂ)⁻¹ • (H - ((a : ℝ) : ℂ) • (1 : Matrix d d ℂ))) *
          listProdMat (t.map fun ν => (((μ - ν : ℝ) : ℂ)⁻¹ •
            (H - ((ν : ℝ) : ℂ) • (1 : Matrix d d ℂ))))).toEuclideanLin (hH.eigenvectorBasis i) =
          (((μ - a : ℝ) : ℂ)⁻¹ • (H - ((a : ℝ) : ℂ) • (1 : Matrix d d ℂ))).toEuclideanLin
            ((listProdMat (t.map fun ν => (((μ - ν : ℝ) : ℂ)⁻¹ •
              (H - ((ν : ℝ) : ℂ) • (1 : Matrix d d ℂ))))).toEuclideanLin (hH.eigenvectorBasis i)) := by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
      rw [hmul, ih, map_smul]
      have hev : H.toEuclideanLin (hH.eigenvectorBasis i) =
          ((hH.eigenvalues i : ℝ) : ℂ) • hH.eigenvectorBasis i := by
        ext k
        have h1 := congrFun (hH.mulVec_eigenvectorBasis i) k
        simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Pi.smul_apply] using h1
      have hsub : ((((μ - a : ℝ) : ℂ)⁻¹ • (H - ((a : ℝ) : ℂ) • (1 : Matrix d d ℂ))).toEuclideanLin
          (hH.eigenvectorBasis i)) =
          (((μ - a : ℝ) : ℂ)⁻¹ * ((hH.eigenvalues i - a : ℝ) : ℂ)) • hH.eigenvectorBasis i := by
        rw [map_smul, map_sub, map_smul]
        simp only [LinearMap.smul_apply, LinearMap.sub_apply, hev]
        have h1 : (1 : Matrix d d ℂ).toEuclideanLin (hH.eigenvectorBasis i) =
            hH.eigenvectorBasis i := by
          simp [Matrix.toEuclideanLin]
        rw [h1, ← sub_smul, smul_smul, ← Complex.ofReal_sub]
      rw [hsub, smul_smul]
      congr 1
      ring
  unfold spectralProj
  rw [hfactor]
  by_cases hEq : hH.eigenvalues i = μ
  · simp only [hEq, ite_true]
    have hprod : (((((Finset.univ.image hH.eigenvalues).erase μ).toList).map
        fun ν => (((μ - ν : ℝ) : ℂ)⁻¹ * (((μ - ν : ℝ) : ℂ)))).prod) = 1 := by
      refine List.prod_eq_one ?_
      intro c hc
      rcases List.mem_map.mp hc with ⟨ν, hν, rfl⟩
      rw [Finset.mem_toList, Finset.mem_erase] at hν
      have hne : (μ - ν : ℝ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hν.1)
      exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hne)
    rw [hprod, one_smul]
  · simp only [hEq, ite_false]
    have hmem : hH.eigenvalues i ∈ ((Finset.univ.image hH.eigenvalues).erase μ).toList := by
      rw [Finset.mem_toList, Finset.mem_erase]
      exact ⟨hEq, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    have hzero_mem : (0 : ℂ) ∈ ((((Finset.univ.image hH.eigenvalues).erase μ).toList).map
        fun ν => (((μ - ν : ℝ) : ℂ)⁻¹ * (((hH.eigenvalues i - ν : ℝ) : ℂ)))) :=
      List.mem_map.mpr ⟨hH.eigenvalues i, hmem, by simp⟩
    rw [List.prod_eq_zero hzero_mem, zero_smul]

private theorem spectralProj_isHermitian {H : Matrix d d ℂ} (hH : H.IsHermitian) (μ : ℝ) :
    (spectralProj hH μ).IsHermitian := by
  rw [← Matrix.isSymmetric_toEuclideanLin_iff]
  intro x y
  have hbase : ∀ i j : d,
      inner ℂ ((spectralProj hH μ).toEuclideanLin (hH.eigenvectorBasis i)) (hH.eigenvectorBasis j) =
      inner ℂ (hH.eigenvectorBasis i) ((spectralProj hH μ).toEuclideanLin (hH.eigenvectorBasis j)) := by
    intro i j
    rw [spectralProj_apply_eigenvector, spectralProj_apply_eigenvector]
    by_cases hi : hH.eigenvalues i = μ <;> by_cases hj : hH.eigenvalues j = μ
    · simp [hi, hj]
    · simp only [hi, hj, ite_true, ite_false, inner_zero_right]
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      exact hH.eigenvectorBasis.orthonormal.2 hij
    · simp only [hi, hj, ite_true, ite_false, inner_zero_left]
      have hij : i ≠ j := fun h => hi (h ▸ hj)
      exact (hH.eigenvectorBasis.orthonormal.2 hij).symm
    · simp [hi, hj]
  rw [← hH.eigenvectorBasis.sum_repr' x, ← hH.eigenvectorBasis.sum_repr' y]
  simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hbase j i]

private theorem spectralProj_idempotent {H : Matrix d d ℂ} (hH : H.IsHermitian) (μ : ℝ) :
    spectralProj hH μ * spectralProj hH μ = spectralProj hH μ := by
  apply Matrix.toEuclideanLin.injective
  apply hH.eigenvectorBasis.toBasis.ext
  intro i
  change (spectralProj hH μ * spectralProj hH μ).toEuclideanLin (hH.eigenvectorBasis i) =
    (spectralProj hH μ).toEuclideanLin (hH.eigenvectorBasis i)
  have hmul : (spectralProj hH μ * spectralProj hH μ).toEuclideanLin (hH.eigenvectorBasis i) =
      (spectralProj hH μ).toEuclideanLin ((spectralProj hH μ).toEuclideanLin (hH.eigenvectorBasis i)) := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  rw [hmul, spectralProj_apply_eigenvector]
  split_ifs with h
  · rw [spectralProj_apply_eigenvector]
    simp [h]
  · simp

private theorem sum_spectralProj_eq {H : Matrix d d ℂ} (hH : H.IsHermitian) :
    ∑ μ ∈ Finset.univ.image hH.eigenvalues, ((μ : ℝ) : ℂ) • spectralProj hH μ = H := by
  apply Matrix.toEuclideanLin.injective
  apply hH.eigenvectorBasis.toBasis.ext
  intro i
  change (∑ μ ∈ Finset.univ.image hH.eigenvalues,
      ((μ : ℝ) : ℂ) • spectralProj hH μ).toEuclideanLin (hH.eigenvectorBasis i) =
    H.toEuclideanLin (hH.eigenvectorBasis i)
  rw [map_sum]
  simp only [LinearMap.sum_apply, map_smul, LinearMap.smul_apply, spectralProj_apply_eigenvector]
  have hterm : ∀ μ : ℝ,
      ((μ : ℝ) : ℂ) • (if hH.eigenvalues i = μ then hH.eigenvectorBasis i else 0) =
      if μ = hH.eigenvalues i then ((hH.eigenvalues i : ℝ) : ℂ) • hH.eigenvectorBasis i else 0 := fun μ => by
    by_cases h : μ = hH.eigenvalues i
    · subst h; simp
    · simp [h, Ne.symm h]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  have hmem : hH.eigenvalues i ∈ Finset.univ.image hH.eigenvalues :=
    Finset.mem_image_of_mem _ (Finset.mem_univ i)
  simp only [hmem, ite_true]
  ext k
  have h1 := congrFun (hH.mulVec_eigenvectorBasis i) k
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Pi.smul_apply] using h1.symm

private theorem refl_unitary_of_proj {P : Matrix d d ℂ}
    (hH : P.IsHermitian) (hP : P * P = P) :
    ((2 : ℂ) • P - 1)ᴴ * ((2 : ℂ) • P - 1) = 1 := by
  have h1 : ((2 : ℂ) • P - 1)ᴴ = (2 : ℂ) • P - 1 := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hH.eq]
    simp
  rw [h1, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, hP]
  simp only [Matrix.one_mul, Matrix.mul_one]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem hermitian_decomp_parts {N : StarSubalgebra ℂ (Matrix d d ℂ)}
    {X : Matrix d d ℂ} (hX : X ∈ N) :
    ∃ H₁ H₂ : Matrix d d ℂ, H₁ ∈ N ∧ H₂ ∈ N ∧
      H₁.IsHermitian ∧ H₂.IsHermitian ∧ X = H₁ + Complex.I • H₂ := by
  let H₁ : Matrix d d ℂ := ((2 : ℂ)⁻¹) • (X + Xᴴ)
  let H₂ : Matrix d d ℂ := (-(Complex.I / 2)) • (X - Xᴴ)
  have hXs : Xᴴ ∈ N := star_mem hX
  refine ⟨H₁, H₂, ?_, ?_, ?_, ?_, ?_⟩
  · exact N.smul_mem (N.add_mem hX hXs) _
  · exact N.smul_mem (N.sub_mem hX hXs) _
  · change H₁ᴴ = H₁
    simp only [H₁, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose]
    have hinv : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by simp
    rw [hinv, add_comm]
  · change H₂ᴴ = H₂
    simp only [H₂, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose]
    ext i j
    simp [Matrix.smul_apply, Matrix.sub_apply]
    ring
  · ext i j
    simp only [H₁, H₂, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination ((X i j - Xᴴ i j) / 2) * hI

end SpectralLagrange

section ConverseDirection

variable {d : Type*} [Fintype d] [DecidableEq d]

private def cyclicSubmodule (M : StarSubalgebra ℂ (Matrix d d ℂ))
    (v : EuclideanSpace ℂ d) : Submodule ℂ (EuclideanSpace ℂ d) where
  carrier := { w | ∃ b ∈ M, w = b.toEuclideanLin v }
  add_mem' := by
    rintro _ _ ⟨b₁, hb₁, rfl⟩ ⟨b₂, hb₂, rfl⟩
    exact ⟨b₁ + b₂, M.add_mem hb₁ hb₂, by simp⟩
  zero_mem' := ⟨0, M.zero_mem, by simp⟩
  smul_mem' := by
    rintro c _ ⟨b, hb, rfl⟩
    exact ⟨c • b, M.smul_mem hb c, by simp⟩

private theorem vec_mem_cyclic_of_uhlmann
    {M_A M_B : StarSubalgebra ℂ (Matrix d d ℂ)}
    (hUhl : UhlmannProperty M_A M_B)
    {V : Matrix d d ℂ} (hVcomm : V ∈ commutant M_A) (hVunit : Vᴴ * V = 1)
    (ψ : Ket d) :
    V.toEuclideanLin (ketToEuclid ψ) ∈ cyclicSubmodule M_B (ketToEuclid ψ) := by
  have hnormV : ∀ x : EuclideanSpace ℂ d, ‖V.toEuclideanLin x‖ = ‖x‖ := by
    intro x
    have hsq : ‖V.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
      have h1 : ((‖V.toEuclideanLin x‖ ^ 2 : ℝ) : ℂ) =
          inner ℂ (V.toEuclideanLin x) (V.toEuclideanLin x) := by
        rw [Complex.ofReal_pow]
        exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (V.toEuclideanLin x)).symm
      have h2 : ((‖x‖ ^ 2 : ℝ) : ℂ) = inner ℂ x x := by
        rw [Complex.ofReal_pow]
        exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x).symm
      have h3 : inner ℂ (V.toEuclideanLin x) (V.toEuclideanLin x) = inner ℂ x x := by
        rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
        have hmul : Vᴴ.toEuclideanLin (V.toEuclideanLin x) = (Vᴴ * V).toEuclideanLin x := by
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
        rw [hmul, hVunit]
        simp [Matrix.toEuclideanLin]
      exact Complex.ofReal_injective (h1.trans (h3.trans h2.symm))
    nlinarith [norm_nonneg (V.toEuclideanLin x), norm_nonneg x]
  let φ : Ket d :=
    { vec := (V.toEuclideanLin (ketToEuclid ψ)).ofLp
      normalized' := by
        have h1 : ‖V.toEuclideanLin (ketToEuclid ψ)‖ ^ 2 = 1 := by
          rw [hnormV, norm_ketToEuclid, one_pow]
        rw [EuclideanSpace.norm_sq_eq] at h1
        simpa [Real.norm_eq_abs] using h1 }
  have hφ_eq : ketToEuclid φ = V.toEuclideanLin (ketToEuclid ψ) := rfl
  have hsame : SameMarginal M_A ψ φ := by
    intro a ha
    rw [hφ_eq]
    have hcomm_apply : a.toEuclideanLin (V.toEuclideanLin (ketToEuclid ψ)) =
        V.toEuclideanLin (a.toEuclideanLin (ketToEuclid ψ)) := by
      have h1 : (a * V).toEuclideanLin (ketToEuclid ψ) =
          a.toEuclideanLin (V.toEuclideanLin (ketToEuclid ψ)) := by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
      have h2 : (V * a).toEuclideanLin (ketToEuclid ψ) =
          V.toEuclideanLin (a.toEuclideanLin (ketToEuclid ψ)) := by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
      rw [← h1, ← hVcomm a ha, h2]
    rw [hcomm_apply, ← LinearMap.adjoint_inner_right,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    have hmul : Vᴴ.toEuclideanLin (V.toEuclideanLin (a.toEuclideanLin (ketToEuclid ψ))) =
        (Vᴴ * V).toEuclideanLin (a.toEuclideanLin (ketToEuclid ψ)) := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    rw [hmul, hVunit]
    simp [Matrix.toEuclideanLin]
  let K := cyclicSubmodule M_B (ketToEuclid ψ)
  let pV : EuclideanSpace ℂ d := K.orthogonalProjectionOnto (ketToEuclid φ)
  let qV : EuclideanSpace ℂ d := Kᗮ.orthogonalProjectionOnto (ketToEuclid φ)
  have hdecomp : ketToEuclid φ = pV + qV := orth_proj_add K (ketToEuclid φ)
  have hpyth : ‖pV‖ ^ 2 + ‖qV‖ ^ 2 = 1 := by
    have horth : inner ℂ pV qV = 0 :=
      (K.mem_orthogonal qV).mp (Kᗮ.orthogonalProjectionOnto (ketToEuclid φ)).property pV
        (K.orthogonalProjectionOnto (ketToEuclid φ)).property
    have hadd : ‖pV + qV‖ * ‖pV + qV‖ = ‖pV‖ * ‖pV‖ + ‖qV‖ * ‖qV‖ :=
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero pV qV horth
    rw [← sq, ← sq, ← sq, ← hdecomp, norm_ketToEuclid, one_pow] at hadd
    exact hadd.symm
  have hp_ge : ∀ ε : ℝ, 0 < ε → 1 - ε ≤ ‖pV‖ := by
    intro ε hε
    obtain ⟨U, hUM, hUunit, hUeps⟩ := hUhl ψ φ hsame ε hε
    have hUmem : U.toEuclideanLin (ketToEuclid ψ) ∈ K := ⟨U, hUM, rfl⟩
    have hUnorm : ‖U.toEuclideanLin (ketToEuclid ψ)‖ = 1 := by
      have hsq : ‖U.toEuclideanLin (ketToEuclid ψ)‖ ^ 2 = 1 := by
        have h1 : ((‖U.toEuclideanLin (ketToEuclid ψ)‖ ^ 2 : ℝ) : ℂ) =
            inner ℂ (U.toEuclideanLin (ketToEuclid ψ)) (U.toEuclideanLin (ketToEuclid ψ)) := by
          rw [Complex.ofReal_pow]
          exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (U.toEuclideanLin (ketToEuclid ψ))).symm
        have h2 : inner ℂ (U.toEuclideanLin (ketToEuclid ψ)) (U.toEuclideanLin (ketToEuclid ψ)) =
            inner ℂ (ketToEuclid ψ) (ketToEuclid ψ) := by
          rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
          have hmul : Uᴴ.toEuclideanLin (U.toEuclideanLin (ketToEuclid ψ)) =
              (Uᴴ * U).toEuclideanLin (ketToEuclid ψ) := by
            simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
          rw [hmul, hUunit]
          simp [Matrix.toEuclideanLin]
        have h3 : ((‖ketToEuclid ψ‖ ^ 2 : ℝ) : ℂ) = inner ℂ (ketToEuclid ψ) (ketToEuclid ψ) := by
          rw [Complex.ofReal_pow]
          exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (ketToEuclid ψ)).symm
        have h4 : ((‖U.toEuclideanLin (ketToEuclid ψ)‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
          rw [h1, h2, ← h3, norm_ketToEuclid, one_pow]
        exact Complex.ofReal_injective h4
      nlinarith [norm_nonneg (U.toEuclideanLin (ketToEuclid ψ))]
    have hq_orth : inner ℂ qV (U.toEuclideanLin (ketToEuclid ψ)) = 0 := by
      have h0 : inner ℂ (U.toEuclideanLin (ketToEuclid ψ)) qV = 0 :=
        (K.mem_orthogonal qV).mp (Kᗮ.orthogonalProjectionOnto (ketToEuclid φ)).property _ hUmem
      rw [← inner_conj_symm, h0, map_zero]
    have hinner_eq : inner ℂ (ketToEuclid φ) (U.toEuclideanLin (ketToEuclid ψ)) =
        inner ℂ pV (U.toEuclideanLin (ketToEuclid ψ)) := by
      rw [hdecomp, inner_add_left, hq_orth, add_zero]
    have hcs : ‖inner ℂ pV (U.toEuclideanLin (ketToEuclid ψ))‖ ≤ ‖pV‖ * 1 := by
      simpa [hUnorm] using norm_inner_le_norm pV (U.toEuclideanLin (ketToEuclid ψ))
    linarith [hUeps, hinner_eq ▸ hcs]
  have hp_one : 1 ≤ ‖pV‖ := by
    by_contra hlt
    push Not at hlt
    have hε : 0 < (1 - ‖pV‖) / 2 := by linarith
    have hbad := hp_ge ((1 - ‖pV‖) / 2) hε
    linarith
  have hq_zero : qV = 0 := by
    have hqsq : ‖qV‖ ^ 2 ≤ 0 := by nlinarith [norm_nonneg pV, norm_nonneg qV]
    have hqnorm : ‖qV‖ = 0 := by nlinarith [norm_nonneg qV]
    exact norm_eq_zero.mp hqnorm
  rw [← hφ_eq, hdecomp, hq_zero, add_zero]
  exact (K.orthogonalProjectionOnto (ketToEuclid φ)).property

theorem uhlmannProperty_implies_haagDuality
    (M_A M_B : StarSubalgebra ℂ (Matrix d d ℂ))
    (hcomm : Commutes M_A M_B)
    (hUhl : UhlmannProperty M_A M_B) :
    HaagDuality M_A M_B := by
  apply le_antisymm hcomm
  intro X hX
  have hunit_mem : ∀ (V : Matrix d d ℂ), V ∈ commutant M_A → Vᴴ * V = 1 →
      ∀ v : EuclideanSpace ℂ d, V.toEuclideanLin v ∈ cyclicSubmodule M_B v := by
    intro V hVcomm hVunit v
    by_cases hv : v = 0
    · subst hv; simp [cyclicSubmodule]
    · have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let ψ : Ket d :=
        { vec := ((‖v‖ : ℂ)⁻¹ • v).ofLp
          normalized' := by
            have h1 : ‖(‖v‖ : ℂ)⁻¹ • v‖ ^ 2 = 1 := by
              rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg v),
                inv_mul_cancel₀ hnorm_pos.ne', one_pow]
            rw [EuclideanSpace.norm_sq_eq] at h1
            simpa [Real.norm_eq_abs] using h1 }
      have hv_eq : v = (‖v‖ : ℂ) • ketToEuclid ψ := by
        ext i
        have hne : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
        simp [ketToEuclid, ψ, mul_inv_cancel_left₀ hne]
      have hmem := vec_mem_cyclic_of_uhlmann hUhl hVcomm hVunit ψ
      rcases hmem with ⟨b, hb, hVb⟩
      refine ⟨b, hb, ?_⟩
      rw [hv_eq, map_smul, map_smul, hVb]
  have hX_cyclic : ∀ v : EuclideanSpace ℂ d, X.toEuclideanLin v ∈ cyclicSubmodule M_B v := by
    intro v
    obtain ⟨H₁, H₂, hH₁M, hH₂M, hH₁, hH₂, hXeq⟩ := hermitian_decomp_parts hX
    have hH_mem : ∀ (H : Matrix d d ℂ), H ∈ commutant M_A → H.IsHermitian →
        H.toEuclideanLin v ∈ cyclicSubmodule M_B v := by
      intro H hHM hH
      rw [← sum_spectralProj_eq hH, map_sum, LinearMap.sum_apply]
      refine Submodule.sum_mem _ fun μ _ => ?_
      rw [map_smul, LinearMap.smul_apply]
      refine Submodule.smul_mem _ _ ?_
      set P := spectralProj hH μ
      have hPM : P ∈ commutant M_A := spectralProj_mem hHM hH μ
      let V := (2 : ℂ) • P - 1
      have hVM : V ∈ commutant M_A :=
        (commutant M_A).sub_mem ((commutant M_A).smul_mem hPM _) (commutant M_A).one_mem
      have hVunit : Vᴴ * V = 1 :=
        refl_unitary_of_proj (spectralProj_isHermitian hH μ) (spectralProj_idempotent hH μ)
      have hVv : V.toEuclideanLin v ∈ cyclicSubmodule M_B v := hunit_mem V hVM hVunit v
      have h1v : (1 : Matrix d d ℂ).toEuclideanLin v ∈ cyclicSubmodule M_B v := ⟨1, M_B.one_mem, rfl⟩
      have hPeq : P = ((2 : ℂ)⁻¹) • (V + 1) := by
        ext i j
        simp only [V, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
        ring
      rw [hPeq, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply]
      exact Submodule.smul_mem _ _ (Submodule.add_mem _ hVv h1v)
    rw [hXeq, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    exact Submodule.add_mem _ (hH_mem H₁ hH₁M hH₁)
      (Submodule.smul_mem _ _ (hH_mem H₂ hH₂M hH₂))
  rw [← double_commutant M_B]
  intro Y hY
  have hP_comm : ∀ (P : Matrix d d ℂ), P ∈ commutant M_B → P.IsHermitian → P * P = P →
      X * P = P * X := by
    intro P hPM hPH hP2
    have hPXP : P * X * P = X * P := by
      apply Matrix.toEuclideanLin.injective
      ext v
      have hmul_lhs : (P * X * P).toEuclideanLin v =
          P.toEuclideanLin (X.toEuclideanLin (P.toEuclideanLin v)) := by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
      have hmul_rhs : (X * P).toEuclideanLin v =
          X.toEuclideanLin (P.toEuclideanLin v) := by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
      rw [hmul_lhs, hmul_rhs]
      obtain ⟨b, hb, hXb⟩ := hX_cyclic (P.toEuclideanLin v)
      rw [hXb]
      have hPb : (P * b * P).toEuclideanLin v = (b * P).toEuclideanLin v := by
        rw [hPM b hb, Matrix.mul_assoc, hP2]
      have h1 : P.toEuclideanLin (b.toEuclideanLin (P.toEuclideanLin v)) =
          (P * b * P).toEuclideanLin v := by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
      have h2 : b.toEuclideanLin (P.toEuclideanLin v) = (b * P).toEuclideanLin v := by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
      rw [h1, h2, hPb]
    have hQ : (1 - P) ∈ commutant M_B := (commutant M_B).sub_mem (commutant M_B).one_mem hPM
    have hQ2 : (1 - P) * (1 - P) = 1 - P := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hP2]
      ext i j
      simp only [Matrix.sub_apply]
      ring
    have hQXQ : (1 - P) * X * (1 - P) = X * (1 - P) := by
      apply Matrix.toEuclideanLin.injective
      ext v
      have hmul_lhs : ((1 - P) * X * (1 - P)).toEuclideanLin v =
          (1 - P).toEuclideanLin (X.toEuclideanLin ((1 - P).toEuclideanLin v)) := by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
      have hmul_rhs : (X * (1 - P)).toEuclideanLin v =
          X.toEuclideanLin ((1 - P).toEuclideanLin v) := by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      rw [hmul_lhs, hmul_rhs]
      obtain ⟨b, hb, hXb⟩ := hX_cyclic ((1 - P).toEuclideanLin v)
      rw [hXb]
      have hQb : ((1 - P) * b * (1 - P)).toEuclideanLin v = (b * (1 - P)).toEuclideanLin v := by
        rw [hQ b hb, Matrix.mul_assoc, hQ2]
      have h1 : (1 - P).toEuclideanLin (b.toEuclideanLin ((1 - P).toEuclideanLin v)) =
          ((1 - P) * b * (1 - P)).toEuclideanLin v := by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
      have h2 : b.toEuclideanLin ((1 - P).toEuclideanLin v) = (b * (1 - P)).toEuclideanLin v := by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      rw [h1, h2, hQb]
    have hPX : P * X = P * X * P := by
      have hL : (1 - P) * X * (1 - P) = X - X * P - P * X + P * X * P := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
        ext i j
        simp only [Matrix.sub_apply, Matrix.add_apply]
        ring
      have hR : X * (1 - P) = X - X * P := by
        rw [Matrix.mul_sub, Matrix.mul_one]
      have hexp : X - X * P - P * X + P * X * P = X - X * P := hL.symm.trans (hQXQ.trans hR)
      calc P * X = (X - X * P) - (X - X * P - P * X + P * X * P) + P * X * P := by abel
        _ = (X - X * P) - (X - X * P) + P * X * P := by rw [hexp]
        _ = P * X * P := by abel
    exact hPXP.symm.trans hPX.symm
  obtain ⟨H₁, H₂, hH₁M, hH₂M, hH₁, hH₂, hYeq⟩ := hermitian_decomp_parts hY
  have hcomm_H : ∀ (H : Matrix d d ℂ), H ∈ commutant M_B → H.IsHermitian → X * H = H * X := by
    intro H hHM hH
    rw [← sum_spectralProj_eq hH, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    exact hP_comm (spectralProj hH μ) (spectralProj_mem hHM hH μ)
      (spectralProj_isHermitian hH μ) (spectralProj_idempotent hH μ)
  rw [hYeq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    hcomm_H H₁ hH₁M hH₁, hcomm_H H₂ hH₂M hH₂]

end ConverseDirection

section ForwardDirection

universe u

variable {d : Type u} [Fintype d] [DecidableEq d]

set_option genInjectivity false in
set_option genSizeOfSpec false in
private structure FinStarRep (M : StarSubalgebra ℂ (Matrix d d ℂ)) where
  E : Type u
  [normed : NormedAddCommGroup E]
  [ips : InnerProductSpace ℂ E]
  [finDim : FiniteDimensional ℂ E]
  act : M → (E →ₗ[ℂ] E)
  act_one : act 1 = LinearMap.id
  act_mul : ∀ a b, act (a * b) = (act a).comp (act b)
  act_adjoint : ∀ (a : M) (x y : E),
    inner ℂ x (act a y) = inner ℂ (act (star a) x) y

attribute [local instance] FinStarRep.normed FinStarRep.ips FinStarRep.finDim

set_option genInjectivity false in
set_option genSizeOfSpec false in
private structure RepIso {M : StarSubalgebra ℂ (Matrix d d ℂ)} (R₁ R₂ : FinStarRep M) where
  equiv : R₁.E ≃ₗᵢ[ℂ] R₂.E
  intertwine : ∀ a x, equiv (R₁.act a x) = R₂.act a (equiv x)

private def RepIso.refl {M : StarSubalgebra ℂ (Matrix d d ℂ)} (R : FinStarRep M) : RepIso R R where
  equiv := LinearIsometryEquiv.refl ℂ R.E
  intertwine _ _ := rfl

private def RepIso.symm {M : StarSubalgebra ℂ (Matrix d d ℂ)} {R₁ R₂ : FinStarRep M}
    (f : RepIso R₁ R₂) : RepIso R₂ R₁ where
  equiv := f.equiv.symm
  intertwine a y := by
    apply f.equiv.injective
    rw [f.intertwine, f.equiv.apply_symm_apply, f.equiv.apply_symm_apply]

private def RepIso.trans {M : StarSubalgebra ℂ (Matrix d d ℂ)} {R₁ R₂ R₃ : FinStarRep M}
    (f : RepIso R₁ R₂) (g : RepIso R₂ R₃) : RepIso R₁ R₃ where
  equiv := f.equiv.trans g.equiv
  intertwine a x := by
    change g.equiv (f.equiv (R₁.act a x)) = R₃.act a (g.equiv (f.equiv x))
    rw [f.intertwine, g.intertwine]

private def FinStarRep.subRep {M : StarSubalgebra ℂ (Matrix d d ℂ)} (R : FinStarRep M)
    (K : Submodule ℂ R.E) (hK : ∀ a, ∀ x ∈ K, R.act a x ∈ K) : FinStarRep M where
  E := K
  act a :=
    { toFun := fun x => ⟨R.act a x.val, hK a x.val x.property⟩
      map_add' := fun x y => Subtype.ext (map_add (R.act a) x.val y.val)
      map_smul' := fun c x => Subtype.ext (map_smul (R.act a) c x.val) }
  act_one := by
    ext x; exact congrArg (· x.val) R.act_one
  act_mul a b := by
    ext x; exact congrArg (· x.val) (R.act_mul a b)
  act_adjoint a x y := R.act_adjoint a x.val y.val

private theorem FinStarRep.orth_invariant {M : StarSubalgebra ℂ (Matrix d d ℂ)} (R : FinStarRep M)
    (K : Submodule ℂ R.E) (hK : ∀ a, ∀ x ∈ K, R.act a x ∈ K) :
    ∀ a, ∀ x ∈ Kᗮ, R.act a x ∈ Kᗮ := by
  intro a x hx
  rw [Submodule.mem_orthogonal]
  intro w hw
  rw [R.act_adjoint]
  exact (K.mem_orthogonal x).mp hx (R.act (star a) w) (hK (star a) w hw)

private def FinStarRep.prod {M : StarSubalgebra ℂ (Matrix d d ℂ)} (R₁ R₂ : FinStarRep M) :
    FinStarRep M where
  E := WithLp 2 (R₁.E × R₂.E)
  act a :=
    { toFun := fun p => WithLp.toLp 2 (R₁.act a (WithLp.ofLp p).1, R₂.act a (WithLp.ofLp p).2)
      map_add' := fun p q => by
        apply WithLp.ofLp_injective 2
        ext <;> simp [map_add]
      map_smul' := fun c p => by
        apply WithLp.ofLp_injective 2
        ext <;> simp [map_smul] }
  act_one := by
    apply LinearMap.ext; intro p; apply WithLp.ofLp_injective 2
    exact Prod.ext (congrArg (· (WithLp.ofLp p).1) R₁.act_one)
      (congrArg (· (WithLp.ofLp p).2) R₂.act_one)
  act_mul a b := by
    apply LinearMap.ext; intro p; apply WithLp.ofLp_injective 2
    exact Prod.ext (congrArg (· (WithLp.ofLp p).1) (R₁.act_mul a b))
      (congrArg (· (WithLp.ofLp p).2) (R₂.act_mul a b))
  act_adjoint a p q := by
    change inner ℂ (WithLp.ofLp p).1 (R₁.act a (WithLp.ofLp q).1) +
        inner ℂ (WithLp.ofLp p).2 (R₂.act a (WithLp.ofLp q).2) =
      inner ℂ (R₁.act (star a) (WithLp.ofLp p).1) (WithLp.ofLp q).1 +
        inner ℂ (R₂.act (star a) (WithLp.ofLp p).2) (WithLp.ofLp q).2
    rw [R₁.act_adjoint, R₂.act_adjoint]

private def RepIso.prodCongr {M : StarSubalgebra ℂ (Matrix d d ℂ)}
    {R₁ R₂ S₁ S₂ : FinStarRep M} (f : RepIso R₁ S₁) (g : RepIso R₂ S₂) :
    RepIso (R₁.prod R₂) (S₁.prod S₂) where
  equiv := LinearIsometryEquiv.withLpProdCongr 2 f.equiv g.equiv
  intertwine a p := by
    apply WithLp.ofLp_injective 2
    exact Prod.ext (f.intertwine a (WithLp.ofLp p).1) (g.intertwine a (WithLp.ofLp p).2)

private theorem finStarRep_prod_norm_sq {M : StarSubalgebra ℂ (Matrix d d ℂ)}
    (R₁ R₂ : FinStarRep M) (p : (R₁.prod R₂).E) :
    ‖p‖ ^ 2 = ‖(WithLp.ofLp p).1‖ ^ 2 + ‖(WithLp.ofLp p).2‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 p

private def RepIso.prodAssoc {M : StarSubalgebra ℂ (Matrix d d ℂ)}
    (R₁ R₂ R₃ : FinStarRep M) :
    RepIso ((R₁.prod R₂).prod R₃) (R₁.prod (R₂.prod R₃)) where
  equiv :=
    { toFun := fun p =>
        WithLp.toLp 2 ((WithLp.ofLp (WithLp.ofLp p).1).1,
          WithLp.toLp 2 ((WithLp.ofLp (WithLp.ofLp p).1).2, (WithLp.ofLp p).2))
      invFun := fun q =>
        WithLp.toLp 2 (WithLp.toLp 2 ((WithLp.ofLp q).1, (WithLp.ofLp (WithLp.ofLp q).2).1),
          (WithLp.ofLp (WithLp.ofLp q).2).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      norm_map' := fun p => by
        let q : (R₁.prod (R₂.prod R₃)).E :=
          WithLp.toLp 2 ((WithLp.ofLp (WithLp.ofLp p).1).1,
            WithLp.toLp 2 ((WithLp.ofLp (WithLp.ofLp p).1).2, (WithLp.ofLp p).2))
        have hl : ‖q‖ ^ 2 = ‖(WithLp.ofLp (WithLp.ofLp p).1).1‖ ^ 2 +
            (‖(WithLp.ofLp (WithLp.ofLp p).1).2‖ ^ 2 + ‖(WithLp.ofLp p).2‖ ^ 2) := by
          rw [finStarRep_prod_norm_sq R₁ (R₂.prod R₃) q,
            finStarRep_prod_norm_sq R₂ R₃ (WithLp.ofLp q).2]
        have hr : ‖p‖ ^ 2 = (‖(WithLp.ofLp (WithLp.ofLp p).1).1‖ ^ 2 +
            ‖(WithLp.ofLp (WithLp.ofLp p).1).2‖ ^ 2) + ‖(WithLp.ofLp p).2‖ ^ 2 := by
          rw [finStarRep_prod_norm_sq (R₁.prod R₂) R₃ p,
            finStarRep_prod_norm_sq R₁ R₂ (WithLp.ofLp p).1]
        have hsq : ‖q‖ ^ 2 = ‖p‖ ^ 2 := by rw [hl, hr]; ring
        change ‖q‖ = ‖p‖
        nlinarith [norm_nonneg q, norm_nonneg p] }
  intertwine _ _ := rfl

private def FinStarRep.decompIso {M : StarSubalgebra ℂ (Matrix d d ℂ)} (R : FinStarRep M)
    (K : Submodule ℂ R.E) (hK : ∀ a, ∀ x ∈ K, R.act a x ∈ K) :
    RepIso R ((R.subRep K hK).prod (R.subRep Kᗮ (R.orth_invariant K hK))) where
  equiv := K.orthogonalDecomposition
  intertwine a x := by
    apply K.orthogonalDecomposition.symm.injective
    have hlhs : K.orthogonalDecomposition.symm (K.orthogonalDecomposition (R.act a x)) = R.act a x :=
      K.orthogonalDecomposition.symm_apply_apply (R.act a x)
    have hrhs : K.orthogonalDecomposition.symm
        (((R.subRep K hK).prod (R.subRep Kᗮ (R.orth_invariant K hK))).act a
          (K.orthogonalDecomposition x)) =
        R.act a ((K.orthogonalDecomposition x).ofLp.1).val +
        R.act a ((K.orthogonalDecomposition x).ofLp.2).val := rfl
    have hmid : R.act a x =
        R.act a ((K.orthogonalDecomposition x).ofLp.1).val +
        R.act a ((K.orthogonalDecomposition x).ofLp.2).val := by
      rw [← map_add]
      congr 1
      exact (K.orthogonalDecomposition.symm_apply_apply x).symm
    exact hlhs.trans (hmid.trans hrhs.symm)

private theorem cancel_irred {M : StarSubalgebra ℂ (Matrix d d ℂ)}
    (L E₁ E₂ : FinStarRep M)
    (hLpos : 0 < Module.finrank ℂ L.E)
    (hLirred : ∀ K : Submodule ℂ L.E,
      (∀ a, ∀ x ∈ K, L.act a x ∈ K) → K = ⊥ ∨ K = ⊤)
    (Φ : RepIso (L.prod E₁) (L.prod E₂)) :
    Nonempty (RepIso E₁ E₂) := by
  let inl : L.E →ₗ[ℂ] WithLp 2 (L.E × E₁.E) :=
    { toFun := fun x => WithLp.toLp 2 (x, 0)
      map_add' := fun _ _ => by apply WithLp.ofLp_injective 2; simp
      map_smul' := fun _ _ => by apply WithLp.ofLp_injective 2; simp }
  let inr : E₁.E →ₗ[ℂ] WithLp 2 (L.E × E₁.E) :=
    { toFun := fun e => WithLp.toLp 2 (0, e)
      map_add' := fun _ _ => by apply WithLp.ofLp_injective 2; simp
      map_smul' := fun _ _ => by apply WithLp.ofLp_injective 2; simp }
  let fst : WithLp 2 (L.E × E₂.E) →ₗ[ℂ] L.E :=
    { toFun := fun p => (WithLp.ofLp p).1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let snd : WithLp 2 (L.E × E₂.E) →ₗ[ℂ] E₂.E :=
    { toFun := fun p => (WithLp.ofLp p).2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let α : L.E →ₗ[ℂ] L.E := fst.comp (Φ.equiv.toLinearMap.comp inl)
  let β : E₁.E →ₗ[ℂ] L.E := fst.comp (Φ.equiv.toLinearMap.comp inr)
  let γ : L.E →ₗ[ℂ] E₂.E := snd.comp (Φ.equiv.toLinearMap.comp inl)
  let δ : E₁.E →ₗ[ℂ] E₂.E := snd.comp (Φ.equiv.toLinearMap.comp inr)
  have hα_int : ∀ a x, α (L.act a x) = L.act a (α x) := fun a x => by
    have h := congrArg (fun p => (WithLp.ofLp p).1) (Φ.intertwine a (WithLp.toLp 2 (x, (0 : E₁.E))))
    change (Φ.equiv (WithLp.toLp 2 (L.act a x, E₁.act a 0))).ofLp.1 =
      L.act a (Φ.equiv (WithLp.toLp 2 (x, (0 : E₁.E)))).ofLp.1 at h
    rw [map_zero] at h
    exact h
  have hβ_int : ∀ a e, β (E₁.act a e) = L.act a (β e) := fun a e => by
    have h := congrArg (fun p => (WithLp.ofLp p).1) (Φ.intertwine a (WithLp.toLp 2 ((0 : L.E), e)))
    change (Φ.equiv (WithLp.toLp 2 (L.act a 0, E₁.act a e))).ofLp.1 =
      L.act a (Φ.equiv (WithLp.toLp 2 ((0 : L.E), e))).ofLp.1 at h
    rw [map_zero] at h
    exact h
  have hγ_int : ∀ a x, γ (L.act a x) = E₂.act a (γ x) := fun a x => by
    have h := congrArg (fun p => (WithLp.ofLp p).2) (Φ.intertwine a (WithLp.toLp 2 (x, (0 : E₁.E))))
    change (Φ.equiv (WithLp.toLp 2 (L.act a x, E₁.act a 0))).ofLp.2 =
      E₂.act a (Φ.equiv (WithLp.toLp 2 (x, (0 : E₁.E)))).ofLp.2 at h
    rw [map_zero] at h
    exact h
  have hδ_int : ∀ a e, δ (E₁.act a e) = E₂.act a (δ e) := fun a e => by
    have h := congrArg (fun p => (WithLp.ofLp p).2) (Φ.intertwine a (WithLp.toLp 2 ((0 : L.E), e)))
    change (Φ.equiv (WithLp.toLp 2 (L.act a 0, E₁.act a e))).ofLp.2 =
      E₂.act a (Φ.equiv (WithLp.toLp 2 ((0 : L.E), e))).ofLp.2 at h
    rw [map_zero] at h
    exact h
  have hLnt : Nontrivial L.E := Module.nontrivial_of_finrank_pos hLpos
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue α
  let Kμ : Submodule ℂ L.E := LinearMap.ker (α - μ • LinearMap.id)
  have hKμ_inv : ∀ a, ∀ x ∈ Kμ, L.act a x ∈ Kμ := by
    intro a x hx
    rw [LinearMap.mem_ker] at hx ⊢
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hx ⊢
    rw [hα_int, hx, map_smul]
  have hKμ_ne_bot : Kμ ≠ ⊥ := by
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    intro hbot
    have hvmem : v ∈ Kμ := by
      rw [LinearMap.mem_ker]
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
      exact hv.apply_eq_smul
    rw [hbot, Submodule.mem_bot] at hvmem
    exact hv.right hvmem
  have hKμ_top : Kμ = ⊤ := (hLirred Kμ hKμ_inv).resolve_left hKμ_ne_bot
  have hα_scalar : ∀ x : L.E, α x = μ • x := by
    intro x
    have hx : x ∈ Kμ := by rw [hKμ_top]; trivial
    rw [LinearMap.mem_ker] at hx
    simpa [sub_eq_zero] using hx
  have hfin_eq : Module.finrank ℂ E₁.E = Module.finrank ℂ E₂.E := by
    have htot : Module.finrank ℂ (WithLp 2 (L.E × E₁.E)) =
        Module.finrank ℂ (WithLp 2 (L.E × E₂.E)) := Φ.equiv.toLinearEquiv.finrank_eq
    have h1 : Module.finrank ℂ (WithLp 2 (L.E × E₁.E)) =
        Module.finrank ℂ L.E + Module.finrank ℂ E₁.E := by
      have heq := (WithLp.linearEquiv 2 ℂ (L.E × E₁.E)).finrank_eq
      rw [heq, Module.finrank_prod]
    have h2 : Module.finrank ℂ (WithLp 2 (L.E × E₂.E)) =
        Module.finrank ℂ L.E + Module.finrank ℂ E₂.E := by
      have heq := (WithLp.linearEquiv 2 ℂ (L.E × E₂.E)).finrank_eq
      rw [heq, Module.finrank_prod]
    omega
  have hγ_norm : ∀ x : L.E, ‖γ x‖ ^ 2 = (1 - ‖μ‖ ^ 2) * ‖x‖ ^ 2 := by
    intro x
    let p : (L.prod E₁).E := WithLp.toLp 2 (x, (0 : E₁.E))
    have hnorm : ‖Φ.equiv p‖ = ‖p‖ := Φ.equiv.norm_map p
    have hsq : ‖Φ.equiv p‖ ^ 2 = ‖p‖ ^ 2 := by rw [hnorm]
    rw [finStarRep_prod_norm_sq L E₂ (Φ.equiv p), finStarRep_prod_norm_sq L E₁ p] at hsq
    change ‖α x‖ ^ 2 + ‖γ x‖ ^ 2 = ‖x‖ ^ 2 + ‖(0 : E₁.E)‖ ^ 2 at hsq
    rw [norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero, hα_scalar, norm_smul, mul_pow] at hsq
    linarith
  have hδ_norm : ∀ e : E₁.E, ‖δ e‖ ^ 2 = ‖e‖ ^ 2 - ‖β e‖ ^ 2 := by
    intro e
    let p : (L.prod E₁).E := WithLp.toLp 2 ((0 : L.E), e)
    have hnorm : ‖Φ.equiv p‖ = ‖p‖ := Φ.equiv.norm_map p
    have hsq : ‖Φ.equiv p‖ ^ 2 = ‖p‖ ^ 2 := by rw [hnorm]
    rw [finStarRep_prod_norm_sq L E₂ (Φ.equiv p), finStarRep_prod_norm_sq L E₁ p] at hsq
    change ‖β e‖ ^ 2 + ‖δ e‖ ^ 2 = ‖(0 : L.E)‖ ^ 2 + ‖e‖ ^ 2 at hsq
    rw [norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add] at hsq
    linarith
  have horth : ∀ (e : E₁.E) (x : L.E), inner ℂ (δ e) (γ x) = -(μ * inner ℂ (β e) x) := by
    intro e x
    have h0 : inner ℂ (Φ.equiv (WithLp.toLp 2 ((0 : L.E), e)))
        (Φ.equiv (WithLp.toLp 2 (x, (0 : E₁.E)))) =
        inner ℂ (WithLp.toLp 2 ((0 : L.E), e) : WithLp 2 (L.E × E₁.E))
          (WithLp.toLp 2 (x, (0 : E₁.E))) :=
      Φ.equiv.inner_map_map _ _
    have hrhs : inner ℂ (WithLp.toLp 2 ((0 : L.E), e) : WithLp 2 (L.E × E₁.E))
        (WithLp.toLp 2 (x, (0 : E₁.E))) = 0 := by
      change inner ℂ (0 : L.E) x + inner ℂ e (0 : E₁.E) = 0
      simp
    rw [hrhs] at h0
    change inner ℂ (β e) (α x) + inner ℂ (δ e) (γ x) = 0 at h0
    rw [hα_scalar, inner_smul_right] at h0
    linear_combination h0
  have hμ_le : ‖μ‖ ≤ 1 := by
    obtain ⟨x0, hx0⟩ := exists_ne (0 : L.E)
    have hxpos : 0 < ‖x0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
    have h1 := hγ_norm x0
    have h2 : 0 ≤ (1 - ‖μ‖ ^ 2) * ‖x0‖ ^ 2 := by rw [← h1]; positivity
    have h3 : 0 ≤ 1 - ‖μ‖ ^ 2 := nonneg_of_mul_nonneg_left h2 hxpos
    nlinarith [norm_nonneg μ]
  have mkIso : ∀ (W : E₁.E →ₗ[ℂ] E₂.E),
      (∀ e, ‖W e‖ = ‖e‖) → (∀ a e, W (E₁.act a e) = E₂.act a (W e)) →
      Nonempty (RepIso E₁ E₂) := by
    intro W hWnorm hWint
    have hWinj : Function.Injective W := by
      rw [injective_iff_map_eq_zero]
      intro e he
      have h0 : ‖e‖ = 0 := by rw [← hWnorm e, he, norm_zero]
      exact norm_eq_zero.mp h0
    have hWsurj : Function.Surjective W :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hWinj
    let Weq : E₁.E ≃ₗ[ℂ] E₂.E := LinearEquiv.ofBijective W ⟨hWinj, hWsurj⟩
    exact ⟨{ equiv := { Weq with norm_map' := hWnorm }, intertwine := hWint }⟩
  by_cases hμ1 : ‖μ‖ = 1
  · have hβ0 : ∀ e : E₁.E, β e = 0 := by
      intro e
      have hγ0 : γ (β e) = 0 := by
        have h1 := hγ_norm (β e)
        rw [hμ1, one_pow, sub_self, zero_mul] at h1
        exact norm_eq_zero.mp (by nlinarith [norm_nonneg (γ (β e))])
      have h0 := horth e (β e)
      rw [hγ0, inner_zero_right] at h0
      have hμne : μ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      have hinner0 : inner ℂ (β e) (β e) = 0 := by
        have hneg : μ * inner ℂ (β e) (β e) = 0 := by
          have := congrArg Neg.neg h0
          simpa using this.symm
        exact (mul_eq_zero.mp hneg).resolve_left hμne
      exact inner_self_eq_zero.mp hinner0
    refine mkIso δ (fun e => ?_) hδ_int
    have hsq := hδ_norm e
    rw [hβ0 e, norm_zero, zero_pow (by decide : 2 ≠ 0), sub_zero] at hsq
    nlinarith [norm_nonneg (δ e), norm_nonneg e]
  · have hμlt : ‖μ‖ < 1 := lt_of_le_of_ne hμ_le hμ1
    set r2 : ℝ := 1 - ‖μ‖ ^ 2 with hr2_def
    have hr2_pos : 0 < r2 := by rw [hr2_def]; nlinarith [norm_nonneg μ]
    let c : ℂ := (star μ + 1) / (r2 : ℂ)
    let W : E₁.E →ₗ[ℂ] E₂.E := δ + c • (γ.comp β)
    have hWint : ∀ a e, W (E₁.act a e) = E₂.act a (W e) := fun a e => by
      simp only [W, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply]
      rw [hδ_int, hβ_int, hγ_int, map_add, map_smul]
    refine mkIso W (fun e => ?_) hWint
    have hWsq : ‖W e‖ ^ 2 = ‖e‖ ^ 2 := by
      change ‖δ e + c • γ (β e)‖ ^ 2 = ‖e‖ ^ 2
      rw [norm_add_sq (𝕜 := ℂ)]
      rw [inner_smul_right, horth e (β e), norm_smul, mul_pow, hγ_norm (β e), hδ_norm e]
      have hinner_re : inner ℂ (β e) (β e) = ((‖β e‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_pow]
        exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (β e)
      rw [hinner_re]
      have hcoef : (2 * (c * -(μ * ((‖β e‖ ^ 2 : ℝ) : ℂ))).re) +
          ‖c‖ ^ 2 * (r2 * ‖β e‖ ^ 2) - ‖β e‖ ^ 2 = 0 := by
        have hre_cμ : (c * -(μ * ((‖β e‖ ^ 2 : ℝ) : ℂ))).re =
            -((‖μ‖ ^ 2 + μ.re) / r2) * ‖β e‖ ^ 2 := by
          have hr2ne : (r2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr2_pos.ne'
          have h1 : c * -(μ * ((‖β e‖ ^ 2 : ℝ) : ℂ)) =
              -(((star μ * μ + μ) / (r2 : ℂ)) * ((‖β e‖ ^ 2 : ℝ) : ℂ)) := by
            simp only [c]; field_simp [hr2ne]
          rw [h1, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            mul_zero, sub_zero, Complex.div_ofReal_re, Complex.add_re]
          have hsm : (star μ * μ).re = ‖μ‖ ^ 2 := by
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
              Complex.ofReal_re]
          rw [hsm]
          ring
        have hnorm_c : ‖c‖ ^ 2 = (‖μ‖ ^ 2 + 2 * μ.re + 1) / r2 ^ 2 := by
          simp only [c, norm_div, Complex.norm_real, Real.norm_of_nonneg hr2_pos.le, div_pow]
          congr 1
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.one_re,
            Complex.add_im, Complex.conj_im, Complex.one_im, add_zero]
          have hns : ‖μ‖ ^ 2 = μ.re * μ.re + μ.im * μ.im := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          linarith
        rw [hre_cμ, hnorm_c]
        have hr2ne : r2 ≠ 0 := hr2_pos.ne'
        rw [hr2_def] at hr2ne ⊢
        field_simp [hr2ne]
        ring
      simp only [RCLike.re_to_complex]
      linarith
    nlinarith [norm_nonneg (W e), norm_nonneg e]

private theorem cancel_finStarRep {M : StarSubalgebra ℂ (Matrix d d ℂ)} :
    ∀ (n : ℕ) (A E₁ E₂ : FinStarRep M),
      Module.finrank ℂ A.E = n →
      Nonempty (RepIso (A.prod E₁) (A.prod E₂)) →
      Nonempty (RepIso E₁ E₂) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A E₁ E₂ hdim ⟨Φ⟩
    by_cases hn0 : n = 0
    · subst hn0
      have hAsub : Subsingleton A.E := Module.finrank_zero_iff.mp hdim
      let toP : E₁.E →ₗ[ℂ] (A.prod E₁).E :=
        { toFun := fun e => WithLp.toLp 2 (0, e)
          map_add' := fun _ _ => by
            apply WithLp.ofLp_injective 2
            exact Prod.ext (add_zero (0 : A.E)).symm rfl
          map_smul' := fun c _ => by
            apply WithLp.ofLp_injective 2
            exact Prod.ext (smul_zero c).symm rfl }
      let ofP : (A.prod E₂).E →ₗ[ℂ] E₂.E :=
        { toFun := fun p => (WithLp.ofLp p).2
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let toQ : E₂.E →ₗ[ℂ] (A.prod E₂).E :=
        { toFun := fun e => WithLp.toLp 2 (0, e)
          map_add' := fun _ _ => by
            apply WithLp.ofLp_injective 2
            exact Prod.ext (add_zero (0 : A.E)).symm rfl
          map_smul' := fun c _ => by
            apply WithLp.ofLp_injective 2
            exact Prod.ext (smul_zero c).symm rfl }
      let ofQ : (A.prod E₁).E →ₗ[ℂ] E₁.E :=
        { toFun := fun p => (WithLp.ofLp p).2
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let eq0 : E₁.E ≃ₗᵢ[ℂ] E₂.E :=
        { toFun := fun e => ofP (Φ.equiv (toP e))
          invFun := fun e => ofQ (Φ.equiv.symm (toQ e))
          left_inv := fun e => by
            have h1 : toQ (ofP (Φ.equiv (toP e))) = Φ.equiv (toP e) := by
              apply WithLp.ofLp_injective 2
              exact Prod.ext (Subsingleton.elim _ _) rfl
            change ofQ (Φ.equiv.symm (toQ (ofP (Φ.equiv (toP e))))) = e
            rw [h1, Φ.equiv.symm_apply_apply]
            rfl
          right_inv := fun e => by
            have h1 : toP (ofQ (Φ.equiv.symm (toQ e))) = Φ.equiv.symm (toQ e) := by
              apply WithLp.ofLp_injective 2
              exact Prod.ext (Subsingleton.elim _ _) rfl
            change ofP (Φ.equiv (toP (ofQ (Φ.equiv.symm (toQ e))))) = e
            rw [h1, Φ.equiv.apply_symm_apply]
            rfl
          map_add' := fun x y => by
            change ofP (Φ.equiv (toP (x + y))) = ofP (Φ.equiv (toP x)) + ofP (Φ.equiv (toP y))
            rw [map_add, Φ.equiv.map_add, map_add]
          map_smul' := fun c x => by
            change ofP (Φ.equiv (toP (c • x))) = c • ofP (Φ.equiv (toP x))
            rw [map_smul, Φ.equiv.map_smul, map_smul]
          norm_map' := fun e => by
            have h1 : ‖Φ.equiv (toP e)‖ = ‖toP e‖ := Φ.equiv.norm_map _
            have h2 : ‖Φ.equiv (toP e)‖ ^ 2 = ‖ofP (Φ.equiv (toP e))‖ ^ 2 := by
              rw [finStarRep_prod_norm_sq A E₂ (Φ.equiv (toP e))]
              have hz : (WithLp.ofLp (Φ.equiv (toP e))).1 = 0 := Subsingleton.elim _ _
              rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add]
              rfl
            have h3 : ‖toP e‖ ^ 2 = ‖e‖ ^ 2 := by
              rw [finStarRep_prod_norm_sq A E₁ (toP e)]
              change ‖(0 : A.E)‖ ^ 2 + ‖e‖ ^ 2 = ‖e‖ ^ 2
              rw [norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add]
            change ‖ofP (Φ.equiv (toP e))‖ = ‖e‖
            rw [h1, h3] at h2
            nlinarith [norm_nonneg (ofP (Φ.equiv (toP e))), norm_nonneg e] }
      have hint : ∀ a e, eq0 (E₁.act a e) = E₂.act a (eq0 e) := fun a e => by
        have h := congrArg (fun p => (WithLp.ofLp p).2) (Φ.intertwine a (toP e))
        change (Φ.equiv (WithLp.toLp 2 (A.act a 0, E₁.act a e))).ofLp.2 =
          E₂.act a (Φ.equiv (toP e)).ofLp.2 at h
        rw [map_zero] at h
        exact h
      exact ⟨{ equiv := eq0, intertwine := hint }⟩
    · have hApos : 0 < Module.finrank ℂ A.E := by omega
      let P : ℕ → Prop := fun k =>
        0 < k ∧ ∃ K : Submodule ℂ A.E,
          (∀ a, ∀ x ∈ K, A.act a x ∈ K) ∧ Module.finrank ℂ K = k
      have hPex : ∃ k, P k :=
        ⟨Module.finrank ℂ A.E, hApos, ⊤, fun _ _ _ => trivial, finrank_top ℂ A.E⟩
      classical
      let k0 := Nat.find hPex
      obtain ⟨hk0_pos, Lsub, hLsub_inv, hLsub_dim⟩ := Nat.find_spec hPex
      let L := A.subRep Lsub hLsub_inv
      let B := A.subRep Lsubᗮ (A.orth_invariant Lsub hLsub_inv)
      have hLdim : Module.finrank ℂ L.E = k0 := hLsub_dim
      have hLirred : ∀ K : Submodule ℂ L.E,
          (∀ a, ∀ x ∈ K, L.act a x ∈ K) → K = ⊥ ∨ K = ⊤ := by
        intro K hK
        by_cases hKbot : K = ⊥
        · exact Or.inl hKbot
        · right
          let f : L.E →ₗ[ℂ] A.E :=
            { toFun := Subtype.val
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          have hf_inj : Function.Injective f := Subtype.val_injective
          let K' : Submodule ℂ A.E := K.map f
          have hK'inv : ∀ a, ∀ x ∈ K', A.act a x ∈ K' := by
            rintro a _ ⟨y, hy, rfl⟩
            exact ⟨⟨A.act a y.val, hLsub_inv a y.val y.property⟩, hK a y hy, rfl⟩
          have hK'dim : Module.finrank ℂ K' = Module.finrank ℂ K :=
            (Submodule.equivMapOfInjective f hf_inj K).finrank_eq.symm
          have hKpos : 0 < Module.finrank ℂ K := by
            by_contra h0
            have hz : Module.finrank ℂ K = 0 := by omega
            have hsub := Module.finrank_zero_iff.mp hz
            apply hKbot
            ext x
            simp only [Submodule.mem_bot]
            constructor
            · intro hx
              have : (⟨x, hx⟩ : K) = ⟨0, K.zero_mem⟩ := Subsingleton.elim _ _
              exact congrArg Subtype.val this
            · rintro rfl
              exact K.zero_mem
          have hge : k0 ≤ Module.finrank ℂ K := by
            have := Nat.find_min' hPex ⟨by omega, K', hK'inv, rfl⟩
            omega
          have hle : Module.finrank ℂ K ≤ k0 := by
            rw [← hLdim]
            exact Submodule.finrank_le K
          exact Submodule.eq_top_of_finrank_eq (by omega)
      have hAdecomp : RepIso A (L.prod B) := A.decompIso Lsub hLsub_inv
      have hPhi' : RepIso (L.prod (B.prod E₁)) (L.prod (B.prod E₂)) :=
        (RepIso.prodAssoc L B E₁).symm.trans
          (((hAdecomp.symm.prodCongr (RepIso.refl E₁)).trans Φ).trans
            ((hAdecomp.prodCongr (RepIso.refl E₂)).trans (RepIso.prodAssoc L B E₂)))
      obtain ⟨Ψ⟩ := cancel_irred L (B.prod E₁) (B.prod E₂) (by omega) hLirred hPhi'
      have hBdim_lt : Module.finrank ℂ B.E < n := by
        have htot : Module.finrank ℂ A.E = Module.finrank ℂ (WithLp 2 (L.E × B.E)) :=
          hAdecomp.equiv.toLinearEquiv.finrank_eq
        have hprod : Module.finrank ℂ (WithLp 2 (L.E × B.E)) =
            Module.finrank ℂ L.E + Module.finrank ℂ B.E := by
          rw [(WithLp.linearEquiv 2 ℂ (L.E × B.E)).finrank_eq, Module.finrank_prod]
        omega
      exact ih (Module.finrank ℂ B.E) hBdim_lt B E₁ E₂ rfl ⟨Ψ⟩

theorem haagDuality_implies_exactUnitaryPurification
    (M_A M_B : StarSubalgebra ℂ (Matrix d d ℂ))
    (hHaag : HaagDuality M_A M_B) :
    ExactUnitaryPurification M_A M_B := by
  intro ψ φ hsame
  let Hrep : FinStarRep M_A :=
    { E := EuclideanSpace ℂ d
      act := fun a => a.val.toEuclideanLin
      act_one := by
        ext x; simp [Matrix.toEuclideanLin]
      act_mul := fun a b => by
        ext x; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
      act_adjoint := fun a x y => by
        change inner ℂ x (a.val.toEuclideanLin y) = inner ℂ (a.valᴴ.toEuclideanLin x) y
        rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
        exact (LinearMap.adjoint_inner_left a.val.toEuclideanLin y x).symm }
  let Kψ := cyclicSubmodule M_A (ketToEuclid ψ)
  let Kφ := cyclicSubmodule M_A (ketToEuclid φ)
  have hKψ_inv : ∀ a : M_A, ∀ x ∈ Kψ, Hrep.act a x ∈ Kψ := by
    rintro a _ ⟨b, hb, rfl⟩
    refine ⟨a.val * b, M_A.mul_mem a.property hb, ?_⟩
    simp [Hrep, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have hKφ_inv : ∀ a : M_A, ∀ x ∈ Kφ, Hrep.act a x ∈ Kφ := by
    rintro a _ ⟨b, hb, rfl⟩
    refine ⟨a.val * b, M_A.mul_mem a.property hb, ?_⟩
    simp [Hrep, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have hnorm_eq : ∀ a ∈ M_A,
      ‖a.toEuclideanLin (ketToEuclid ψ)‖ = ‖a.toEuclideanLin (ketToEuclid φ)‖ := by
    intro a ha
    have hsq : ‖a.toEuclideanLin (ketToEuclid ψ)‖ ^ 2 = ‖a.toEuclideanLin (ketToEuclid φ)‖ ^ 2 := by
      have h1 : ∀ (ξ : Ket d), ((‖a.toEuclideanLin (ketToEuclid ξ)‖ ^ 2 : ℝ) : ℂ) =
          inner ℂ (ketToEuclid ξ) ((aᴴ * a).toEuclideanLin (ketToEuclid ξ)) := fun ξ => by
        have hself : ((‖a.toEuclideanLin (ketToEuclid ξ)‖ ^ 2 : ℝ) : ℂ) =
            inner ℂ (a.toEuclideanLin (ketToEuclid ξ)) (a.toEuclideanLin (ketToEuclid ξ)) := by
          rw [Complex.ofReal_pow]
          exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (a.toEuclideanLin (ketToEuclid ξ))).symm
        rw [hself, ← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
        congr 1
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
      have has : aᴴ ∈ M_A := star_mem ha
      have h2 := hsame (aᴴ * a) (M_A.mul_mem has ha)
      exact Complex.ofReal_injective ((h1 ψ).trans (h2.trans (h1 φ).symm))
    nlinarith [norm_nonneg (a.toEuclideanLin (ketToEuclid ψ)),
      norm_nonneg (a.toEuclideanLin (ketToEuclid φ))]
  have hzero_iff : ∀ a ∈ M_A,
      a.toEuclideanLin (ketToEuclid ψ) = 0 ↔ a.toEuclideanLin (ketToEuclid φ) = 0 := by
    intro a ha
    constructor <;> intro h
    · exact norm_eq_zero.mp (by rw [← hnorm_eq a ha, h, norm_zero])
    · exact norm_eq_zero.mp (by rw [hnorm_eq a ha, h, norm_zero])
  classical
  let mapF : Kψ → Kφ := fun x =>
    let a := Classical.choose x.property
    have ha := Classical.choose_spec x.property
    ⟨a.toEuclideanLin (ketToEuclid φ), ⟨a, ha.1, rfl⟩⟩
  have hmapF_eq : ∀ (a : Matrix d d ℂ) (ha : a ∈ M_A),
      mapF ⟨a.toEuclideanLin (ketToEuclid ψ), ⟨a, ha, rfl⟩⟩ =
      ⟨a.toEuclideanLin (ketToEuclid φ), ⟨a, ha, rfl⟩⟩ := by
    intro a ha
    apply Subtype.ext
    change (Classical.choose (⟨a, ha, rfl⟩ : a.toEuclideanLin (ketToEuclid ψ) ∈ Kψ)).toEuclideanLin
      (ketToEuclid φ) = a.toEuclideanLin (ketToEuclid φ)
    set b := Classical.choose (⟨a, ha, rfl⟩ : a.toEuclideanLin (ketToEuclid ψ) ∈ Kψ)
    have hb := Classical.choose_spec (⟨a, ha, rfl⟩ : a.toEuclideanLin (ketToEuclid ψ) ∈ Kψ)
    have hdiff : (b - a).toEuclideanLin (ketToEuclid ψ) = 0 := by
      rw [map_sub, LinearMap.sub_apply, hb.2.symm, sub_self]
    have hdiff' := (hzero_iff (b - a) (M_A.sub_mem hb.1 ha)).mp hdiff
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at hdiff'
    exact hdiff'
  let mapG : Kφ → Kψ := fun y =>
    let a := Classical.choose y.property
    have ha := Classical.choose_spec y.property
    ⟨a.toEuclideanLin (ketToEuclid ψ), ⟨a, ha.1, rfl⟩⟩
  have hmapG_eq : ∀ (a : Matrix d d ℂ) (ha : a ∈ M_A),
      mapG ⟨a.toEuclideanLin (ketToEuclid φ), ⟨a, ha, rfl⟩⟩ =
      ⟨a.toEuclideanLin (ketToEuclid ψ), ⟨a, ha, rfl⟩⟩ := by
    intro a ha
    apply Subtype.ext
    change (Classical.choose (⟨a, ha, rfl⟩ : a.toEuclideanLin (ketToEuclid φ) ∈ Kφ)).toEuclideanLin
      (ketToEuclid ψ) = a.toEuclideanLin (ketToEuclid ψ)
    set b := Classical.choose (⟨a, ha, rfl⟩ : a.toEuclideanLin (ketToEuclid φ) ∈ Kφ)
    have hb := Classical.choose_spec (⟨a, ha, rfl⟩ : a.toEuclideanLin (ketToEuclid φ) ∈ Kφ)
    have hdiff : (b - a).toEuclideanLin (ketToEuclid φ) = 0 := by
      rw [map_sub, LinearMap.sub_apply, hb.2.symm, sub_self]
    have hdiff' := (hzero_iff (b - a) (M_A.sub_mem hb.1 ha)).mpr hdiff
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at hdiff'
    exact hdiff'
  let u0 : RepIso (Hrep.subRep Kψ hKψ_inv) (Hrep.subRep Kφ hKφ_inv) :=
    { equiv :=
        { toFun := mapF
          invFun := mapG
          left_inv := fun ⟨_, a, ha, rfl⟩ => by rw [hmapF_eq a ha, hmapG_eq a ha]
          right_inv := fun ⟨_, a, ha, rfl⟩ => by rw [hmapG_eq a ha, hmapF_eq a ha]
          map_add' := fun ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩ => by
            change mapF (⟨a.toEuclideanLin (ketToEuclid ψ), ⟨a, ha, rfl⟩⟩ +
                ⟨b.toEuclideanLin (ketToEuclid ψ), ⟨b, hb, rfl⟩⟩) =
              mapF ⟨a.toEuclideanLin (ketToEuclid ψ), ⟨a, ha, rfl⟩⟩ +
              mapF ⟨b.toEuclideanLin (ketToEuclid ψ), ⟨b, hb, rfl⟩⟩
            have hadd : (⟨a.toEuclideanLin (ketToEuclid ψ), ⟨a, ha, rfl⟩⟩ : Kψ) +
                ⟨b.toEuclideanLin (ketToEuclid ψ), ⟨b, hb, rfl⟩⟩ =
                ⟨(a + b).toEuclideanLin (ketToEuclid ψ), ⟨a + b, M_A.add_mem ha hb, rfl⟩⟩ := by
              apply Subtype.ext; simp
            rw [hadd, hmapF_eq (a + b) (M_A.add_mem ha hb), hmapF_eq a ha, hmapF_eq b hb]
            apply Subtype.ext; simp
          map_smul' := fun c ⟨_, a, ha, rfl⟩ => by
            change mapF (c • (⟨a.toEuclideanLin (ketToEuclid ψ), ⟨a, ha, rfl⟩⟩ : Kψ)) =
              c • mapF ⟨a.toEuclideanLin (ketToEuclid ψ), ⟨a, ha, rfl⟩⟩
            have hsm : c • (⟨a.toEuclideanLin (ketToEuclid ψ), ⟨a, ha, rfl⟩⟩ : Kψ) =
                ⟨(c • a).toEuclideanLin (ketToEuclid ψ), ⟨c • a, M_A.smul_mem ha c, rfl⟩⟩ := by
              apply Subtype.ext; simp
            rw [hsm, hmapF_eq (c • a) (M_A.smul_mem ha c), hmapF_eq a ha]
            apply Subtype.ext; simp
          norm_map' := fun ⟨_, a, ha, rfl⟩ => by
            change ‖mapF ⟨a.toEuclideanLin (ketToEuclid ψ), ⟨a, ha, rfl⟩⟩‖ =
              ‖(⟨a.toEuclideanLin (ketToEuclid ψ), ⟨a, ha, rfl⟩⟩ : Kψ)‖
            rw [hmapF_eq a ha]
            exact (hnorm_eq a ha).symm }
      intertwine := fun a ⟨_, b, hb, rfl⟩ => by
        have hactL : ((Hrep.subRep Kψ hKψ_inv).act a)
            ⟨b.toEuclideanLin (ketToEuclid ψ), ⟨b, hb, rfl⟩⟩ =
            ⟨(a.val * b).toEuclideanLin (ketToEuclid ψ),
              ⟨a.val * b, M_A.mul_mem a.property hb, rfl⟩⟩ := by
          apply Subtype.ext
          change (a.val).toEuclideanLin (b.toEuclideanLin (ketToEuclid ψ)) =
            (a.val * b).toEuclideanLin (ketToEuclid ψ)
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
        change mapF (((Hrep.subRep Kψ hKψ_inv).act a)
            ⟨b.toEuclideanLin (ketToEuclid ψ), ⟨b, hb, rfl⟩⟩) =
          ((Hrep.subRep Kφ hKφ_inv).act a)
            (mapF ⟨b.toEuclideanLin (ketToEuclid ψ), ⟨b, hb, rfl⟩⟩)
        rw [hactL, hmapF_eq (a.val * b) (M_A.mul_mem a.property hb), hmapF_eq b hb]
        apply Subtype.ext
        change (a.val * b).toEuclideanLin (ketToEuclid φ) =
          (a.val).toEuclideanLin (b.toEuclideanLin (ketToEuclid φ))
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec] }
  let Rψ := Hrep.subRep Kψ hKψ_inv
  let Rφ := Hrep.subRep Kφ hKφ_inv
  let Rψp := Hrep.subRep Kψᗮ (Hrep.orth_invariant Kψ hKψ_inv)
  let Rφp := Hrep.subRep Kφᗮ (Hrep.orth_invariant Kφ hKφ_inv)
  have hPhiProd : RepIso (Rψ.prod Rψp) (Rψ.prod Rφp) :=
    (Hrep.decompIso Kψ hKψ_inv).symm.trans
      ((Hrep.decompIso Kφ hKφ_inv).trans (u0.symm.prodCongr (RepIso.refl Rφp)))
  obtain ⟨w0⟩ := cancel_finStarRep (Module.finrank ℂ Rψ.E) Rψ Rψp Rφp rfl ⟨hPhiProd⟩
  let Uiso : RepIso Hrep Hrep :=
    (Hrep.decompIso Kψ hKψ_inv).trans
      ((u0.prodCongr w0).trans (Hrep.decompIso Kφ hKφ_inv).symm)
  let U : Matrix d d ℂ := Matrix.toEuclideanLin.symm Uiso.equiv.toLinearMap
  have hUlin : U.toEuclideanLin = Uiso.equiv.toLinearMap :=
    Matrix.toEuclideanLin.apply_symm_apply _
  have hU_comm : U ∈ commutant M_A := by
    intro a ha
    apply Matrix.toEuclideanLin.injective
    apply LinearMap.ext
    intro x
    have hlhs : (U * a).toEuclideanLin x = U.toEuclideanLin (a.toEuclideanLin x) := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    have hrhs : (a * U).toEuclideanLin x = a.toEuclideanLin (U.toEuclideanLin x) := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    rw [hlhs, hrhs, hUlin]
    exact Uiso.intertwine ⟨a, ha⟩ x
  have hU_mem : U ∈ M_B := by rw [hHaag]; exact hU_comm
  have hU_left : Uᴴ * U = 1 := by
    apply Matrix.toEuclideanLin.injective
    apply LinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    have hmul : (Uᴴ * U).toEuclideanLin x = Uᴴ.toEuclideanLin (U.toEuclideanLin x) := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    rw [hmul, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right, hUlin]
    simp [Matrix.toEuclideanLin]
  have hU_right : U * Uᴴ = 1 := by
    apply Matrix.toEuclideanLin.injective
    apply LinearMap.ext
    intro x
    let y : EuclideanSpace ℂ d := Uiso.equiv.symm x
    have hUy : U.toEuclideanLin y = x := by
      rw [hUlin]
      exact Uiso.equiv.apply_symm_apply x
    have hmul : (U * Uᴴ).toEuclideanLin x = U.toEuclideanLin (Uᴴ.toEuclideanLin x) := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    have hmul2 : Uᴴ.toEuclideanLin (U.toEuclideanLin y) = (Uᴴ * U).toEuclideanLin y := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    rw [hmul, ← hUy, hmul2, hU_left]
    simp [Matrix.toEuclideanLin, hUy]
  refine ⟨U, hU_mem, hU_left, hU_right, ?_⟩
  rw [hUlin]
  have hψ_mem : ketToEuclid ψ ∈ Kψ := ⟨1, M_A.one_mem, by simp [Matrix.toEuclideanLin]⟩
  have hφ_mem : ketToEuclid φ ∈ Kφ := ⟨1, M_A.one_mem, by simp [Matrix.toEuclideanLin]⟩
  change (Hrep.decompIso Kφ hKφ_inv).equiv.symm
    ((u0.prodCongr w0).equiv ((Hrep.decompIso Kψ hKψ_inv).equiv (ketToEuclid ψ))) =
    ketToEuclid φ
  have h1 : (Hrep.decompIso Kψ hKψ_inv).equiv (ketToEuclid ψ) =
      WithLp.toLp 2 (⟨ketToEuclid ψ, hψ_mem⟩, 0) := by
    apply Kψ.orthogonalDecomposition.symm.injective
    have hl : Kψ.orthogonalDecomposition.symm ((Hrep.decompIso Kψ hKψ_inv).equiv (ketToEuclid ψ)) =
        ketToEuclid ψ := Kψ.orthogonalDecomposition.symm_apply_apply (ketToEuclid ψ)
    have hr : Kψ.orthogonalDecomposition.symm (WithLp.toLp 2 (⟨ketToEuclid ψ, hψ_mem⟩, (0 : Kψᗮ))) =
        ketToEuclid ψ + 0 := rfl
    exact hl.trans ((add_zero (ketToEuclid ψ)).symm.trans hr.symm)
  rw [h1]
  have h2 : (u0.prodCongr w0).equiv (WithLp.toLp 2 (⟨ketToEuclid ψ, hψ_mem⟩, (0 : Rψp.E))) =
      WithLp.toLp 2 (⟨ketToEuclid φ, hφ_mem⟩, 0) := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · apply Subtype.ext
      have hu := hmapF_eq 1 M_A.one_mem
      have heq1 : (⟨ketToEuclid ψ, hψ_mem⟩ : Kψ) =
          ⟨(1 : Matrix d d ℂ).toEuclideanLin (ketToEuclid ψ), ⟨1, M_A.one_mem, rfl⟩⟩ := by
        apply Subtype.ext; simp [Matrix.toEuclideanLin]
      change (mapF ⟨ketToEuclid ψ, hψ_mem⟩ : EuclideanSpace ℂ d) = ketToEuclid φ
      rw [heq1, hu]
      simp [Matrix.toEuclideanLin]
    · exact map_zero w0.equiv
  rw [h2]
  change (Kφ.orthogonalDecomposition.symm
    (WithLp.toLp 2 (⟨ketToEuclid φ, hφ_mem⟩, (0 : Kφᗮ)))) = ketToEuclid φ
  simp [Submodule.orthogonalDecomposition_symm_apply]

theorem exactUnitaryPurification_implies_uhlmannProperty
    (M_A M_B : StarSubalgebra ℂ (Matrix d d ℂ))
    (hEx : ExactUnitaryPurification M_A M_B) :
    UhlmannProperty M_A M_B := by
  intro ψ φ hsame ε hε
  obtain ⟨U, hUM, hUleft, _, hUψ⟩ := hEx ψ φ hsame
  refine ⟨U, hUM, hUleft, ?_⟩
  rw [hUψ]
  have h1 : inner ℂ (ketToEuclid φ) (ketToEuclid φ) = 1 := by
    have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (ketToEuclid φ)
    rw [norm_ketToEuclid] at h
    simpa using h
  rw [h1, norm_one]
  linarith

theorem uhlmannProperty_iff_haagDuality
    (M_A M_B : StarSubalgebra ℂ (Matrix d d ℂ))
    (hcomm : Commutes M_A M_B) :
    UhlmannProperty M_A M_B ↔ HaagDuality M_A M_B :=
  ⟨uhlmannProperty_implies_haagDuality M_A M_B hcomm,
   fun h => exactUnitaryPurification_implies_uhlmannProperty M_A M_B
     (haagDuality_implies_exactUnitaryPurification M_A M_B h)⟩

theorem exactUnitaryPurification_iff_haagDuality
    (M_A M_B : StarSubalgebra ℂ (Matrix d d ℂ))
    (hcomm : Commutes M_A M_B) :
    ExactUnitaryPurification M_A M_B ↔ HaagDuality M_A M_B :=
  ⟨fun h => uhlmannProperty_implies_haagDuality M_A M_B hcomm
     (exactUnitaryPurification_implies_uhlmannProperty M_A M_B h),
   haagDuality_implies_exactUnitaryPurification M_A M_B⟩

end ForwardDirection

section ControlsAndCounterexamples

def leftFactorAlg (a b : Type*) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] :
    StarSubalgebra ℂ (Matrix (a × b) (a × b) ℂ) where
  carrier := { M | ∃ A : Matrix a a ℂ, M = A ⊗ₖ (1 : Matrix b b ℂ) }
  mul_mem' := by
    rintro _ _ ⟨A, rfl⟩ ⟨B, rfl⟩
    exact ⟨A * B, by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]⟩
  one_mem' := ⟨1, by
    ext ⟨i, k⟩ ⟨j, l⟩
    simp only [Matrix.kronecker_apply, Matrix.one_apply]
    by_cases hij : i = j <;> by_cases hkl : k = l <;> simp [hij, hkl]⟩
  add_mem' := by
    rintro _ _ ⟨A, rfl⟩ ⟨B, rfl⟩
    refine ⟨A + B, ?_⟩
    ext ⟨i, k⟩ ⟨j, l⟩
    simp [add_mul]
  zero_mem' := ⟨0, by
    ext ⟨i, k⟩ ⟨j, l⟩
    simp⟩
  algebraMap_mem' c := ⟨algebraMap ℂ (Matrix a a ℂ) c, by
    ext ⟨i, k⟩ ⟨j, l⟩
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.kronecker_apply,
      Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j <;> by_cases hkl : k = l <;> simp [hij, hkl]⟩
  star_mem' := by
    rintro _ ⟨A, rfl⟩
    refine ⟨Aᴴ, ?_⟩
    ext ⟨i, k⟩ ⟨j, l⟩
    simp [Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]

def rightFactorAlg (a b : Type*) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] :
    StarSubalgebra ℂ (Matrix (a × b) (a × b) ℂ) where
  carrier := { M | ∃ B : Matrix b b ℂ, M = (1 : Matrix a a ℂ) ⊗ₖ B }
  mul_mem' := by
    rintro _ _ ⟨A, rfl⟩ ⟨B, rfl⟩
    exact ⟨A * B, by rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]⟩
  one_mem' := ⟨1, by
    ext ⟨i, k⟩ ⟨j, l⟩
    simp only [Matrix.kronecker_apply, Matrix.one_apply]
    by_cases hij : i = j <;> by_cases hkl : k = l <;> simp [hij, hkl]⟩
  add_mem' := by
    rintro _ _ ⟨A, rfl⟩ ⟨B, rfl⟩
    refine ⟨A + B, ?_⟩
    ext ⟨i, k⟩ ⟨j, l⟩
    simp [mul_add]
  zero_mem' := ⟨0, by
    ext ⟨i, k⟩ ⟨j, l⟩
    simp⟩
  algebraMap_mem' c := ⟨algebraMap ℂ (Matrix b b ℂ) c, by
    ext ⟨i, k⟩ ⟨j, l⟩
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.kronecker_apply,
      Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j <;> by_cases hkl : k = l <;> simp [hij, hkl]⟩
  star_mem' := by
    rintro _ ⟨B, rfl⟩
    refine ⟨Bᴴ, ?_⟩
    ext ⟨i, k⟩ ⟨j, l⟩
    simp [Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]

theorem bipartite_haagDuality_witness
    (a b : Type*) [Fintype a] [DecidableEq a] [Nonempty a] [Fintype b] [DecidableEq b] :
    Commutes (leftFactorAlg a b) (rightFactorAlg a b) ∧
    HaagDuality (leftFactorAlg a b) (rightFactorAlg a b) ∧
    ExactUnitaryPurification (leftFactorAlg a b) (rightFactorAlg a b) := by
  have hcomm : Commutes (leftFactorAlg a b) (rightFactorAlg a b) := by
    rintro _ ⟨B, rfl⟩ _ ⟨A, rfl⟩
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_one]
  have hHaag : HaagDuality (leftFactorAlg a b) (rightFactorAlg a b) := by
    apply le_antisymm hcomm
    intro X hX
    obtain ⟨i0⟩ := ‹Nonempty a›
    refine ⟨Matrix.of fun k l => X (i0, k) (i0, l), ?_⟩
    ext ⟨i, k⟩ ⟨j, l⟩
    have hE := hX (Matrix.single i0 i (1 : ℂ) ⊗ₖ (1 : Matrix b b ℂ)) ⟨Matrix.single i0 i 1, rfl⟩
    have h1 := congrFun₂ hE (i0, k) (j, l)
    have hlhs : (X * (Matrix.single i0 i (1 : ℂ) ⊗ₖ (1 : Matrix b b ℂ))) (i0, k) (j, l) =
        if i = j then X (i0, k) (i0, l) else 0 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (i0, l)]
      · simp only [Matrix.kronecker_apply, Matrix.single_apply, Matrix.one_apply, true_and,
          ite_true, mul_one]
        by_cases hij : i = j <;> simp only [hij, ite_true, ite_false, mul_one, mul_zero]
      · intro p _ hne
        rcases p with ⟨r, s⟩
        simp only [Matrix.kronecker_apply, Matrix.single_apply, Matrix.one_apply]
        by_cases h1 : i0 = r
        · subst h1
          have hs : s ≠ l := fun h => hne (by subst h; rfl)
          simp only [hs, ite_false, mul_zero]
        · have h1' : ¬ (i0 = r ∧ i = j) := fun h => h1 h.1
          simp only [h1', ite_false, zero_mul, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hrhs : ((Matrix.single i0 i (1 : ℂ) ⊗ₖ (1 : Matrix b b ℂ)) * X) (i0, k) (j, l) =
        X (i, k) (j, l) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (i, k)]
      · simp only [Matrix.kronecker_apply, Matrix.single_apply, Matrix.one_apply, and_self,
          ite_true, one_mul]
      · intro p _ hne
        rcases p with ⟨r, s⟩
        simp only [Matrix.kronecker_apply, Matrix.single_apply, Matrix.one_apply, true_and]
        by_cases h1 : i = r
        · subst h1
          have hs : k ≠ s := fun h => hne (by subst h; rfl)
          simp only [hs, ite_false, mul_zero, zero_mul]
        · simp only [h1, ite_false, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hlhs, hrhs] at h1
    simp only [Matrix.kronecker_apply, Matrix.one_apply, Matrix.of_apply]
    by_cases hij : i = j
    · simp only [hij, ite_true, one_mul] at h1 ⊢; exact h1.symm
    · simp only [hij, ite_false, zero_mul] at h1 ⊢; exact h1.symm
  exact ⟨hcomm, hHaag, haagDuality_implies_exactUnitaryPurification _ _ hHaag⟩

def scalarAlg : StarSubalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ) := ⊥

def diagAlg : StarSubalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := { M | M 0 1 = 0 ∧ M 1 0 = 0 }
  mul_mem' {A B} hA hB := by
    constructor
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hA.1, hB.1]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hA.2, hB.2]
  one_mem' := by simp
  add_mem' {A B} hA hB := by simp [hA.1, hA.2, hB.1, hB.2]
  zero_mem' := by simp
  algebraMap_mem' c := by simp [Algebra.algebraMap_eq_smul_one]
  star_mem' {A} hA := by
    simp [hA.1, hA.2]

theorem superselection_haagDuality_failure_counterexample :
    Commutes scalarAlg diagAlg ∧
    ¬ HaagDuality scalarAlg diagAlg ∧
    ¬ UhlmannProperty scalarAlg diagAlg := by
  have hcomm : Commutes scalarAlg diagAlg := by
    intro b _ a ha
    rw [scalarAlg, StarSubalgebra.mem_bot] at ha
    rcases ha with ⟨c, rfl⟩
    simp [Algebra.algebraMap_eq_smul_one]
  have hnotUhl : ¬ UhlmannProperty scalarAlg diagAlg := by
    intro hUhl
    have hsame : SameMarginal scalarAlg (Ket.basis (0 : Fin 2)) (Ket.basis (1 : Fin 2)) := by
      intro a ha
      rw [scalarAlg, StarSubalgebra.mem_bot] at ha
      rcases ha with ⟨c, rfl⟩
      have hcalc : ∀ k : Fin 2,
          inner ℂ (ketToEuclid (Ket.basis k))
            ((algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) c).toEuclideanLin (ketToEuclid (Ket.basis k))) =
          c := fun k => by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply, inner_smul_right]
        have h1 : inner ℂ (ketToEuclid (Ket.basis k)) (ketToEuclid (Ket.basis k)) = 1 := by
          have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (ketToEuclid (Ket.basis k))
          rw [norm_ketToEuclid] at h
          simpa using h
        have hone : (1 : Matrix (Fin 2) (Fin 2) ℂ).toEuclideanLin (ketToEuclid (Ket.basis k)) =
            ketToEuclid (Ket.basis k) := by
          simp [Matrix.toEuclideanLin]
        rw [hone, h1, mul_one]
      rw [hcalc 0, hcalc 1]
    obtain ⟨U, hUdiag, _, hUeps⟩ := hUhl (Ket.basis 0) (Ket.basis 1) hsame (1 / 2) (by norm_num)
    have hzero : inner ℂ (ketToEuclid (Ket.basis (1 : Fin 2)))
        (U.toEuclideanLin (ketToEuclid (Ket.basis (0 : Fin 2)))) = 0 := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
        ketToEuclid, Ket.basis, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec]
      simp [hUdiag.2]
    rw [hzero, norm_zero] at hUeps
    norm_num at hUeps
  have hnotHaag : ¬ HaagDuality scalarAlg diagAlg := fun h =>
    hnotUhl ((uhlmannProperty_iff_haagDuality scalarAlg diagAlg hcomm).mpr h)
  exact ⟨hcomm, hnotHaag, hnotUhl⟩

theorem noncommuting_full_algebra_control :
    ¬ Commutes (⊤ : StarSubalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ)) ⊤ ∧
    UhlmannProperty (⊤ : StarSubalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ)) ⊤ ∧
    ¬ HaagDuality (⊤ : StarSubalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ)) ⊤ := by
  let X : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
  let Z : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
  have hXZ : X * Z ≠ Z * X := by
    intro h
    have hent := congrFun₂ h 0 1
    simp [X, Z, Matrix.mul_apply, Fin.sum_univ_two] at hent
    norm_num at hent
  have hnotComm : ¬ Commutes (⊤ : StarSubalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ)) ⊤ := by
    intro h
    have hXmem : X ∈ commutant (⊤ : StarSubalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ)) := h trivial
    exact hXZ (hXmem Z trivial)
  have hnotHaag : ¬ HaagDuality (⊤ : StarSubalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ)) ⊤ := by
    intro h
    have hmem : X ∈ commutant (⊤ : StarSubalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ)) := by
      rw [← h]; trivial
    exact hXZ (hmem Z trivial)
  have hUhl : UhlmannProperty (⊤ : StarSubalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ)) ⊤ := by
    have hHaagScalar : HaagDuality (⊥ : StarSubalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ)) ⊤ := by
      apply le_antisymm
      · intro b _ a ha
        rw [StarSubalgebra.mem_bot] at ha
        rcases ha with ⟨c, rfl⟩
        simp [Algebra.algebraMap_eq_smul_one]
      · intro _ _; trivial
    intro ψ φ hsame ε hε
    have hsameBot : SameMarginal (⊥ : StarSubalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ)) ψ φ :=
      fun a _ => hsame a trivial
    exact exactUnitaryPurification_implies_uhlmannProperty _ _
      (haagDuality_implies_exactUnitaryPurification _ _ hHaagScalar) ψ φ hsameBot ε hε
  exact ⟨hnotComm, hUhl, hnotHaag⟩

end ControlsAndCounterexamples

assert_pure_kernel double_commutant
assert_pure_kernel haagDuality_symm
assert_pure_kernel haagDuality_implies_exactUnitaryPurification
assert_pure_kernel uhlmannProperty_implies_haagDuality
assert_pure_kernel uhlmannProperty_iff_haagDuality
assert_pure_kernel exactUnitaryPurification_iff_haagDuality
assert_pure_kernel bipartite_haagDuality_witness
assert_pure_kernel superselection_haagDuality_failure_counterexample
assert_pure_kernel noncommuting_full_algebra_control

end PhysProof.QuantumInfo.PurificationHaagDuality
