/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
/-
Copyright (c) 2025 ModularPhysics Contributors.
Released under Apache 2.0 license.
Authors: ModularPhysics Contributors
-/
module

public import OSReconstruction.ComplexLieGroups.DifferenceCoordinates
public import OSReconstruction.ComplexLieGroups.Connectedness.Action
public import OSReconstruction.ComplexLieGroups.Connectedness.ForwardTubeDomain

@[expose] public section

noncomputable section

open Complex Topology Matrix LorentzLieGroup Classical Filter Finset

namespace BHW

variable {d n : ℕ}

/-- The full difference-coordinate chart is Lorentz-equivariant. -/
theorem diffCoordEquiv_action (Λ : ComplexLorentzGroup d)
    (z : Fin n → Fin (d + 1) → ℂ) :
    diffCoordEquiv n d (complexLorentzAction Λ z) =
      complexLorentzAction Λ (diffCoordEquiv n d z) := by
  ext k μ
  by_cases hk : k.val = 0
  · have hleft :
        diffCoordEquiv n d (complexLorentzAction Λ z) k μ =
          complexLorentzVectorAction Λ (z k) μ := by
      rw [diffCoordEquiv_apply]
      simp [hk, complexLorentzAction]
    have hright :
        complexLorentzAction Λ (diffCoordEquiv n d z) k μ =
          complexLorentzVectorAction Λ (z k) μ := by
      have hcoord : (diffCoordEquiv n d z) k = z k := by
        ext ν
        rw [diffCoordEquiv_apply]
        simp [hk]
      simp [complexLorentzAction, hcoord]
    rw [hleft, hright]
  · have hleft :
        diffCoordEquiv n d (complexLorentzAction Λ z) k μ =
          complexLorentzVectorAction Λ (z k) μ -
            complexLorentzVectorAction Λ (z ⟨k.val - 1, by omega⟩) μ := by
      rw [diffCoordEquiv_apply]
      simp [hk, complexLorentzAction]
    have hright :
        complexLorentzAction Λ (diffCoordEquiv n d z) k μ =
          complexLorentzVectorAction Λ (z k) μ -
            complexLorentzVectorAction Λ (z ⟨k.val - 1, by omega⟩) μ := by
      have hcoord :
          (diffCoordEquiv n d z) k =
            fun ν => z k ν - z ⟨k.val - 1, by omega⟩ ν := by
        ext ν
        rw [diffCoordEquiv_apply]
        simp [hk]
      simp [complexLorentzAction, hcoord, complexLorentzVectorAction, mul_sub,
        Finset.sum_sub_distrib]
    rw [hleft, hright]

/-- Drop the basepoint difference coordinate `ξ₀`, keeping `ξ₁, ..., ξ_{n-1}`. -/
noncomputable def tailDiffProj (n d : ℕ) :
    (Fin n → Fin (d + 1) → ℂ) →L[ℂ] (Fin (n - 1) → Fin (d + 1) → ℂ) :=
  ContinuousLinearMap.pi fun j =>
    ContinuousLinearMap.proj (R := ℂ) (ι := Fin n)
      (φ := fun _ => Fin (d + 1) → ℂ) ⟨j.val + 1, by omega⟩

@[simp] theorem tailDiffProj_apply (n d : ℕ)
    (ξ : Fin n → Fin (d + 1) → ℂ) (j : Fin (n - 1)) :
    tailDiffProj n d ξ j = ξ ⟨j.val + 1, by omega⟩ := rfl

/-- Reinsert a zero basepoint difference coordinate in front of a reduced
    difference configuration. -/
noncomputable def prependZeroDiff (n d : ℕ) :
    (Fin (n - 1) → Fin (d + 1) → ℂ) →L[ℂ] (Fin n → Fin (d + 1) → ℂ) :=
  ContinuousLinearMap.pi fun k =>
    if hk : k.val = 0 then 0
    else
      ContinuousLinearMap.proj (R := ℂ) (ι := Fin (n - 1))
        (φ := fun _ => Fin (d + 1) → ℂ) ⟨k.val - 1, by omega⟩

@[simp] theorem prependZeroDiff_apply_succ (n d : ℕ)
    (η : Fin (n - 1) → Fin (d + 1) → ℂ) (k : Fin n) (hk : k.val ≠ 0) :
    prependZeroDiff n d η k = η ⟨k.val - 1, by omega⟩ := by
  simp [prependZeroDiff, hk]

/-- Dropping the prepended zero recovers the reduced difference configuration. -/
@[simp] theorem tailDiffProj_prependZeroDiff (n d : ℕ)
    (η : Fin (n - 1) → Fin (d + 1) → ℂ) :
    tailDiffProj n d (prependZeroDiff n d η) = η := by
  ext j μ
  simp [tailDiffProj, prependZeroDiff]

/-- Absolute coordinates to reduced `(n-1)`-difference coordinates. -/
noncomputable def reducedDiffMap (n d : ℕ) :
    (Fin n → Fin (d + 1) → ℂ) →L[ℂ] (Fin (n - 1) → Fin (d + 1) → ℂ) :=
  (tailDiffProj n d).comp (diffCoordEquiv n d).toContinuousLinearMap

@[simp] theorem reducedDiffMap_apply (n d : ℕ)
    (z : Fin n → Fin (d + 1) → ℂ) (j : Fin (n - 1)) :
    reducedDiffMap n d z j = diffCoordEquiv n d z ⟨j.val + 1, by omega⟩ := by
  rfl

/-- The reduced difference map records the successive differences
    `z_{j+1} - z_j`. -/
theorem reducedDiffMap_eq_successive_differences (n d : ℕ)
    (z : Fin n → Fin (d + 1) → ℂ) (j : Fin (n - 1)) (μ : Fin (d + 1)) :
    reducedDiffMap n d z j μ =
      z ⟨j.val + 1, by omega⟩ μ - z ⟨j.val, by omega⟩ μ := by
  simp [reducedDiffMap_apply, diffCoordEquiv_apply]

/-- Uniform translations are invisible in reduced difference coordinates. -/
theorem reducedDiffMap_translate_uniform_eq (n d : ℕ)
    (z : Fin n → Fin (d + 1) → ℂ) (c : Fin (d + 1) → ℂ) :
    reducedDiffMap n d (fun k μ => z k μ + c μ) = reducedDiffMap n d z := by
  ext j μ
  rw [reducedDiffMap_eq_successive_differences, reducedDiffMap_eq_successive_differences]
  ring

/-- A zero-basepoint section from reduced differences back to absolute coordinates. -/
noncomputable def reducedDiffSection (n d : ℕ) :
    (Fin (n - 1) → Fin (d + 1) → ℂ) →L[ℂ] (Fin n → Fin (d + 1) → ℂ) :=
  (diffCoordEquiv n d).symm.toContinuousLinearMap.comp (prependZeroDiff n d)

/-- The reduced section is a right inverse to the reduced difference map. -/
@[simp] theorem reducedDiffMap_section (n d : ℕ)
    (η : Fin (n - 1) → Fin (d + 1) → ℂ) :
    reducedDiffMap n d (reducedDiffSection n d η) = η := by
  calc
    reducedDiffMap n d (reducedDiffSection n d η)
        = tailDiffProj n d
            ((diffCoordEquiv n d)
              ((diffCoordEquiv n d).symm (prependZeroDiff n d η))) := by
              rfl
    _ = tailDiffProj n d (prependZeroDiff n d η) := by
          simp
    _ = η := tailDiffProj_prependZeroDiff n d η

/-- The reduced forward cone is the product forward cone on the reduced
    `(n-1)`-difference variables. -/
abbrev ReducedForwardCone (d n : ℕ) :
    Set (Fin (n - 1) → Fin (d + 1) → ℂ) :=
  ProductForwardCone d (n - 1)

/-- The reduced forward tube is the reduced product forward cone. -/
def ReducedForwardTube (d n : ℕ) :
    Set (Fin (n - 1) → Fin (d + 1) → ℂ) :=
  ReducedForwardCone d n

/-- Permute absolute configurations by reindexing the particle slot. -/
noncomputable def permuteConfigCLM (π : Equiv.Perm (Fin n)) :
    (Fin n → Fin (d + 1) → ℂ) →L[ℂ] (Fin n → Fin (d + 1) → ℂ) :=
  ContinuousLinearMap.pi fun k =>
    ContinuousLinearMap.proj (R := ℂ) (ι := Fin n)
      (φ := fun _ => Fin (d + 1) → ℂ) (π k)

@[simp] theorem permuteConfigCLM_apply (π : Equiv.Perm (Fin n))
    (z : Fin n → Fin (d + 1) → ℂ) (k : Fin n) :
    permuteConfigCLM (d := d) π z k = z (π k) := rfl

/-- The permutation action induced on reduced difference coordinates, defined by
    permuting a zero-basepoint representative and then quotienting again. -/
noncomputable def permOnReducedDiff (π : Equiv.Perm (Fin n)) :
    (Fin (n - 1) → Fin (d + 1) → ℂ) →L[ℂ]
      (Fin (n - 1) → Fin (d + 1) → ℂ) :=
  (reducedDiffMap n d).comp
    ((permuteConfigCLM (d := d) π).comp (reducedDiffSection n d))

@[simp] theorem permOnReducedDiff_apply (π : Equiv.Perm (Fin n))
    (η : Fin (n - 1) → Fin (d + 1) → ℂ) :
    permOnReducedDiff (d := d) (n := n) π η =
      reducedDiffMap n d (fun k => reducedDiffSection n d η (π k)) := rfl

@[simp] theorem permOnReducedDiff_one (η : Fin (n - 1) → Fin (d + 1) → ℂ) :
    permOnReducedDiff (d := d) (n := n) (1 : Equiv.Perm (Fin n)) η = η := by
  simp [permOnReducedDiff, permuteConfigCLM, reducedDiffMap_section]

/-- Reduced permuted forward tube: the reduced difference configuration becomes
    forward after applying the induced permutation action. -/
def ReducedPermutedForwardTube (d n : ℕ) (π : Equiv.Perm (Fin n)) :
    Set (Fin (n - 1) → Fin (d + 1) → ℂ) :=
  {η | permOnReducedDiff (d := d) (n := n) π η ∈ ReducedForwardTube d n}

@[simp] theorem mem_reducedPermutedForwardTube (π : Equiv.Perm (Fin n))
    (η : Fin (n - 1) → Fin (d + 1) → ℂ) :
    η ∈ ReducedPermutedForwardTube d n π ↔
      permOnReducedDiff (d := d) (n := n) π η ∈ ReducedForwardTube d n := by
  rfl

/-- Real reduced difference map on `n` spacetime points:
    `δ_j = x_{j+1} - x_j` for `j = 0, ..., n-2`. -/
def reducedDiffMapReal (n d : ℕ) :
    (Fin n → Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin (n - 1) → Fin (d + 1) → ℝ) where
  toFun := fun x j μ => x ⟨j.val + 1, by omega⟩ μ - x ⟨j.val, by omega⟩ μ
  map_add' x y := by
    ext j μ
    simp
    ring
  map_smul' a x := by
    ext j μ
    simp [smul_eq_mul]
    ring

/-- Real full difference coordinates:
    `ξ₀ = x₀`, `ξ_k = x_k - x_{k-1}` for `k > 0`. -/
def realDiffCoordFun (n d : ℕ) (x : Fin n → Fin (d + 1) → ℝ) :
    Fin n → Fin (d + 1) → ℝ :=
  fun k μ =>
    if h : k.val = 0 then x k μ
    else x k μ - x ⟨k.val - 1, by omega⟩ μ

/-- Real partial sums, inverse to `realDiffCoordFun`. -/
def realPartialSumFun (n d : ℕ) (ξ : Fin n → Fin (d + 1) → ℝ) :
    Fin n → Fin (d + 1) → ℝ :=
  fun k μ => ∑ j : Fin (k.val + 1), ξ ⟨j.val, by omega⟩ μ

lemma realPartialSum_diffCoord_val (n d : ℕ)
    (x : Fin n → Fin (d + 1) → ℝ) (m : ℕ) (hm : m < n) (μ : Fin (d + 1)) :
    (∑ j : Fin (m + 1), realDiffCoordFun n d x ⟨j.val, by omega⟩ μ) =
      x ⟨m, hm⟩ μ := by
  induction m with
  | zero =>
      simp [realDiffCoordFun]
  | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp_rw [Fin.val_castSucc]
      rw [ih (by omega)]
      simp only [Fin.val_last, realDiffCoordFun,
        show ¬ (m + 1 = 0) from Nat.succ_ne_zero m, ↓reduceDIte]
      have : (⟨m + 1 - 1, by omega⟩ : Fin n) = ⟨m, by omega⟩ :=
        Fin.ext (show m + 1 - 1 = m by omega)
      rw [this]
      ring

/-- Partial sums invert real difference coordinates. -/
theorem realPartialSum_diffCoord (n d : ℕ) (x : Fin n → Fin (d + 1) → ℝ) :
    realPartialSumFun n d (realDiffCoordFun n d x) = x := by
  funext k μ
  exact realPartialSum_diffCoord_val n d x k.val k.isLt μ

/-- Real difference coordinates invert real partial sums. -/
theorem realDiffCoord_partialSum (n d : ℕ) (ξ : Fin n → Fin (d + 1) → ℝ) :
    realDiffCoordFun n d (realPartialSumFun n d ξ) = ξ := by
  have h_left_inv : ∀ x, realPartialSumFun n d (realDiffCoordFun n d x) = x :=
    realPartialSum_diffCoord n d
  have h_inj : Function.Injective
      ({ toFun := realDiffCoordFun n d
         map_add' := by
           intro x y
           funext k μ
           simp only [realDiffCoordFun, Pi.add_apply]
           by_cases hk : k.val = 0 <;> simp [hk, sub_add_sub_comm]
         map_smul' := by
           intro a x
           funext k μ
           simp only [realDiffCoordFun, Pi.smul_apply, RingHom.id_apply]
           by_cases hk : k.val = 0 <;> simp [hk, mul_sub] } :
        (Fin n → Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin n → Fin (d + 1) → ℝ)) := by
    intro x y hxy
    have : realDiffCoordFun n d x = realDiffCoordFun n d y := hxy
    calc
      x = realPartialSumFun n d (realDiffCoordFun n d x) := (h_left_inv x).symm
      _ = realPartialSumFun n d (realDiffCoordFun n d y) := by rw [this]
      _ = y := h_left_inv y
  have h_surj :
      Function.Surjective
        ({ toFun := realDiffCoordFun n d
           map_add' := by
             intro x y
             funext k μ
             simp only [realDiffCoordFun, Pi.add_apply]
             by_cases hk : k.val = 0 <;> simp [hk, sub_add_sub_comm]
           map_smul' := by
             intro a x
             funext k μ
             simp only [realDiffCoordFun, Pi.smul_apply, RingHom.id_apply]
             by_cases hk : k.val = 0 <;> simp [hk, mul_sub] } :
          (Fin n → Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin n → Fin (d + 1) → ℝ)) :=
    LinearMap.injective_iff_surjective.mp h_inj
  obtain ⟨x, rfl⟩ := h_surj ξ
  exact congrArg (realDiffCoordFun n d) (h_left_inv x)

/-- Real full difference coordinates as a continuous linear equivalence. -/
def realDiffCoordLinearEquiv (n d : ℕ) :
    (Fin n → Fin (d + 1) → ℝ) ≃ₗ[ℝ] (Fin n → Fin (d + 1) → ℝ) where
  toLinearMap :=
    { toFun := realDiffCoordFun n d
      map_add' := by
        intro x y
        funext k μ
        simp only [realDiffCoordFun, Pi.add_apply]
        by_cases hk : k.val = 0 <;> simp [hk, sub_add_sub_comm]
      map_smul' := by
        intro a x
        funext k μ
        simp only [realDiffCoordFun, Pi.smul_apply, RingHom.id_apply]
        by_cases hk : k.val = 0 <;> simp [hk, mul_sub] }
  invFun := realPartialSumFun n d
  left_inv := realPartialSum_diffCoord n d
  right_inv := realDiffCoord_partialSum n d

/-- Continuous real full difference coordinates. -/
def realDiffCoordCLE (n d : ℕ) :
    (Fin n → Fin (d + 1) → ℝ) ≃L[ℝ] (Fin n → Fin (d + 1) → ℝ) :=
  (realDiffCoordLinearEquiv n d).toContinuousLinearEquiv

@[simp] theorem realDiffCoordCLE_apply (n d : ℕ)
    (x : Fin n → Fin (d + 1) → ℝ) (k : Fin n) (μ : Fin (d + 1)) :
    realDiffCoordCLE n d x k μ =
      if _h : k.val = 0 then x k μ
      else x k μ - x ⟨k.val - 1, by omega⟩ μ := by
  rfl

@[simp] theorem realDiffCoordCLE_symm_apply (n d : ℕ)
    (ξ : Fin n → Fin (d + 1) → ℝ) (k : Fin n) (μ : Fin (d + 1)) :
    (realDiffCoordCLE n d).symm ξ k μ =
      ∑ j : Fin (k.val + 1), ξ ⟨j.val, by omega⟩ μ := by
  rfl

/-- Continuous real reduced difference map on `n` spacetime points. -/
noncomputable def reducedDiffMapRealCLM (n d : ℕ) :
    (Fin n → Fin (d + 1) → ℝ) →L[ℝ] (Fin (n - 1) → Fin (d + 1) → ℝ) :=
  (reducedDiffMapReal n d).toContinuousLinearMap

@[simp] theorem reducedDiffMapReal_apply (n d : ℕ)
    (x : Fin n → Fin (d + 1) → ℝ) (j : Fin (n - 1)) (μ : Fin (d + 1)) :
    reducedDiffMapReal n d x j μ =
      x ⟨j.val + 1, by omega⟩ μ - x ⟨j.val, by omega⟩ μ := rfl

/-- Uniform real translations are invisible in reduced real difference coordinates. -/
theorem reducedDiffMapReal_translate_uniform_eq (n d : ℕ)
    (x : Fin n → Fin (d + 1) → ℝ) (a : Fin (d + 1) → ℝ) :
    reducedDiffMapReal n d (fun k μ => x k μ + a μ) = reducedDiffMapReal n d x := by
  ext j μ
  simp [reducedDiffMapReal]

end BHW
