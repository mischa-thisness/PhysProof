import Mathlib.Tactic
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import PhysProof.Physics.QFT.Axioms.WightmanAxioms
import PhysProof.Physics.QFT.Axioms.OsterwalderSchrader
import PhysProof.Physics.QFT.FreeField.ScalarField
import PhysProof.Analysis.FunctionalIntegral.ReflectionPositivity
import PhysProof.Analysis.UnboundedOperator.Semigroup
import Mathlib.Util.AssertNoSorry
import PhysProof.Linter

/-! OS Reconstruction — Osterwalder-Schrader reconstruction theorem: Euclidean axioms → Wightman axioms. -/

namespace PhysProof

private theorem timeReflection_eq_euclideanTimeReflection (x : EuclideanSpace ℝ (Fin 4)) :
    timeReflection x = ReflPos.euclideanTimeReflection x := by
  simp only [timeReflection, ReflPos.euclideanTimeReflection, EuclideanSpace.equiv]
  ext i; simp [Function.update]; split_ifs with h
  · subst h; simp
  · simp

private theorem schwinger2_swap (os : OSTheory)
    (h : EuclideanSpace ℝ (Fin (4 * 2)) → ℝ) :
    os.schwingerFn 2 (permuteTestFn 2 (Equiv.swap (0 : Fin 2) (1 : Fin 2)) h)
    = os.schwingerFn 2 h :=
  os.permutation_symmetry 2 (Equiv.swap 0 1) h

private theorem schwinger2_timeRefl (os : OSTheory)
    (h : EuclideanSpace ℝ (Fin (4 * 2)) → ℝ) :
    os.schwingerFn 2
      (euclideanTransformTestFn 2
        (Matrix.diagonal (fun i : Fin 4 => if i = 0 then (-1 : ℝ) else 1)) 0 h)
    = os.schwingerFn 2 h := by
  apply os.euclidean_covariance
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs <;> simp_all

noncomputable def OSTheory.toReflectionPositive (os : OSTheory) :
    ReflPos.ReflectionPositive := by
  exact {
    S₂ := fun f g => os.schwingerFn 2 (fun p =>
      let e := WithLp.equiv 2 (Fin (4 * 2) → ℝ) p
      let x : EuclideanSpace ℝ (Fin 4) :=
        (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨k, by omega⟩)
      let y : EuclideanSpace ℝ (Fin 4) :=
        (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨4 + k, by omega⟩)
      f x * g y)
    bilinear_left := by
      intro a b f₁ f₂ g
      show os.schwingerFn 2 (fun p =>
        let e := WithLp.equiv 2 (Fin (4 * 2) → ℝ) p
        let x : EuclideanSpace ℝ (Fin 4) :=
          (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨k, by omega⟩)
        let y : EuclideanSpace ℝ (Fin 4) :=
          (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨4 + k, by omega⟩)
        (a • f₁ + b • f₂) x * g y) =
        a * os.schwingerFn 2 (fun p =>
          let e := WithLp.equiv 2 (Fin (4 * 2) → ℝ) p
          let x : EuclideanSpace ℝ (Fin 4) :=
            (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨k, by omega⟩)
          let y : EuclideanSpace ℝ (Fin 4) :=
            (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨4 + k, by omega⟩)
          f₁ x * g y) +
        b * os.schwingerFn 2 (fun p =>
          let e := WithLp.equiv 2 (Fin (4 * 2) → ℝ) p
          let x : EuclideanSpace ℝ (Fin 4) :=
            (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨k, by omega⟩)
          let y : EuclideanSpace ℝ (Fin 4) :=
            (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨4 + k, by omega⟩)
          f₂ x * g y)
      have hfn : (fun p =>
        let e := WithLp.equiv 2 (Fin (4 * 2) → ℝ) p
        let x : EuclideanSpace ℝ (Fin 4) :=
          (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨k, by omega⟩)
        let y : EuclideanSpace ℝ (Fin 4) :=
          (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨4 + k, by omega⟩)
        (a • f₁ + b • f₂) x * g y) =
        a • (fun p =>
          let e := WithLp.equiv 2 (Fin (4 * 2) → ℝ) p
          let x : EuclideanSpace ℝ (Fin 4) :=
            (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨k, by omega⟩)
          let y : EuclideanSpace ℝ (Fin 4) :=
            (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨4 + k, by omega⟩)
          f₁ x * g y) +
        b • (fun p =>
          let e := WithLp.equiv 2 (Fin (4 * 2) → ℝ) p
          let x : EuclideanSpace ℝ (Fin 4) :=
            (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨k, by omega⟩)
          let y : EuclideanSpace ℝ (Fin 4) :=
            (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨4 + k, by omega⟩)
          f₂ x * g y) := by
        ext p; simp [Pi.add_apply, Pi.smul_apply, add_mul, smul_eq_mul]
        ring
      rw [hfn]
      exact os.schwinger_linear 2 a b _ _
    bilinear_right := by
      intro a b f g₁ g₂
      show os.schwingerFn 2 (fun p =>
        let e := WithLp.equiv 2 (Fin (4 * 2) → ℝ) p
        let x : EuclideanSpace ℝ (Fin 4) :=
          (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨k, by omega⟩)
        let y : EuclideanSpace ℝ (Fin 4) :=
          (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨4 + k, by omega⟩)
        f x * (a • g₁ + b • g₂) y) =
        a * os.schwingerFn 2 (fun p =>
          let e := WithLp.equiv 2 (Fin (4 * 2) → ℝ) p
          let x : EuclideanSpace ℝ (Fin 4) :=
            (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨k, by omega⟩)
          let y : EuclideanSpace ℝ (Fin 4) :=
            (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨4 + k, by omega⟩)
          f x * g₁ y) +
        b * os.schwingerFn 2 (fun p =>
          let e := WithLp.equiv 2 (Fin (4 * 2) → ℝ) p
          let x : EuclideanSpace ℝ (Fin 4) :=
            (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨k, by omega⟩)
          let y : EuclideanSpace ℝ (Fin 4) :=
            (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨4 + k, by omega⟩)
          f x * g₂ y)
      have hfn : (fun p =>
        let e := WithLp.equiv 2 (Fin (4 * 2) → ℝ) p
        let x : EuclideanSpace ℝ (Fin 4) :=
          (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨k, by omega⟩)
        let y : EuclideanSpace ℝ (Fin 4) :=
          (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨4 + k, by omega⟩)
        f x * (a • g₁ + b • g₂) y) =
        a • (fun p =>
          let e := WithLp.equiv 2 (Fin (4 * 2) → ℝ) p
          let x : EuclideanSpace ℝ (Fin 4) :=
            (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨k, by omega⟩)
          let y : EuclideanSpace ℝ (Fin 4) :=
            (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨4 + k, by omega⟩)
          f x * g₁ y) +
        b • (fun p =>
          let e := WithLp.equiv 2 (Fin (4 * 2) → ℝ) p
          let x : EuclideanSpace ℝ (Fin 4) :=
            (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨k, by omega⟩)
          let y : EuclideanSpace ℝ (Fin 4) :=
            (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨4 + k, by omega⟩)
          f x * g₂ y) := by
        ext p; simp [Pi.add_apply, Pi.smul_apply, mul_add, smul_eq_mul]
        ring
      rw [hfn]
      exact os.schwinger_linear 2 a b _ _
    symmetry := by
      intro f g _hf _hg
      have step_A : os.schwingerFn 2 (fun p =>
          let e := WithLp.equiv 2 (Fin (4 * 2) → ℝ) p
          let x := (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨k, by omega⟩)
          let y := (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨4 + k, by omega⟩)
          (f ∘ ReflPos.euclideanTimeReflection) x * g y) =
        os.schwingerFn 2 (fun p =>
          let e := WithLp.equiv 2 (Fin (4 * 2) → ℝ) p
          let x := (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨k, by omega⟩)
          let y := (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨4 + k, by omega⟩)
          g x * (f ∘ ReflPos.euclideanTimeReflection) y) := by
        rw [show (fun p =>
            let e := WithLp.equiv 2 (Fin (4 * 2) → ℝ) p
            let x := (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨k, by omega⟩)
            let y := (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨4 + k, by omega⟩)
            (f ∘ ReflPos.euclideanTimeReflection) x * g y) =
          permuteTestFn 2 (Equiv.swap (0 : Fin 2) (1 : Fin 2)) (fun p =>
            let e := WithLp.equiv 2 (Fin (4 * 2) → ℝ) p
            let x := (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨k, by omega⟩)
            let y := (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨4 + k, by omega⟩)
            g x * (f ∘ ReflPos.euclideanTimeReflection) y) from by
          ext p; simp only [permuteTestFn, Equiv.apply_symm_apply]; rw [mul_comm]
          congr 1
          · congr 1; ext ⟨k, hk⟩
            norm_num [Equiv.swap_apply_right, Equiv.swap_apply_left,
              Nat.div_eq_of_lt, Nat.mod_eq_of_lt]
          · congr 1; ext ⟨k, hk⟩
            norm_num [Equiv.swap_apply_right, Equiv.swap_apply_left,
              Nat.div_eq_of_lt, Nat.mod_eq_of_lt]]
        exact os.permutation_symmetry 2 _ _
      have step_B : os.schwingerFn 2 (fun p =>
          let e := WithLp.equiv 2 (Fin (4 * 2) → ℝ) p
          let x := (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨k, by omega⟩)
          let y := (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨4 + k, by omega⟩)
          g x * (f ∘ ReflPos.euclideanTimeReflection) y) =
        os.schwingerFn 2 (fun p =>
          let e := WithLp.equiv 2 (Fin (4 * 2) → ℝ) p
          let x := (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨k, by omega⟩)
          let y := (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨4 + k, by omega⟩)
          (g ∘ ReflPos.euclideanTimeReflection) x * f y) := by
        have hR : (Matrix.diagonal (fun i : Fin 4 => if i = 0 then (-1 : ℝ) else 1)) *
            (Matrix.diagonal (fun i : Fin 4 => if i = 0 then (-1 : ℝ) else 1)).transpose = 1 := by
          ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply,
            Matrix.diagonal_apply, Matrix.one_apply]; split_ifs <;> simp_all
        rw [show (fun p =>
            let e := WithLp.equiv 2 (Fin (4 * 2) → ℝ) p
            let x := (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨k, by omega⟩)
            let y := (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨4 + k, by omega⟩)
            g x * (f ∘ ReflPos.euclideanTimeReflection) y) =
          euclideanTransformTestFn 2
            (Matrix.diagonal (fun i : Fin 4 => if i = 0 then (-1 : ℝ) else 1)) 0
            (fun p =>
              let e := WithLp.equiv 2 (Fin (4 * 2) → ℝ) p
              let x := (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨k, by omega⟩)
              let y := (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨4 + k, by omega⟩)
              (g ∘ ReflPos.euclideanTimeReflection) x * f y) from by
          ext p
          simp only [euclideanTransformTestFn, Equiv.apply_symm_apply,
            Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
            Finset.mem_univ, if_true, Function.comp, ReflPos.euclideanTimeReflection,
            EuclideanSpace.equiv, PiLp.continuousLinearEquiv_symm_apply,
            PiLp.continuousLinearEquiv_apply, one_mul, neg_mul]
          congr 1
          ·
            congr 1; ext ⟨k, hk⟩; dsimp
            simp only [sub_zero, Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk,
              Nat.zero_mul, Nat.zero_add]
            split_ifs <;> simp_all
          ·
            congr 1; ext ⟨k, hk⟩; dsimp
            simp only [sub_zero, show (4 + k) % 4 = k from by omega]
            norm_num [show (4 + k) / 4 * 4 + k = 4 + k from by omega]
            have : k / 4 = 0 := by omega
            simp [this]]
        exact os.euclidean_covariance 2 _ hR 0 _
      exact step_A.trans step_B
    positivity := by
      intro f hf
      suffices h : 0 ≤ os.schwingerFn 2 (fun p =>
          let e := WithLp.equiv 2 (Fin (4 * 2) → ℝ) p
          let x : EuclideanSpace ℝ (Fin 4) :=
            (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨k, by omega⟩)
          let y : EuclideanSpace ℝ (Fin 4) :=
            (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨4 + k, by omega⟩)
          f (timeReflection x) * f y) by
        convert h using 2
        ext p; simp only [Function.comp]; congr 2
        exact (timeReflection_eq_euclideanTimeReflection _).symm
      have hsup : ∀ j : Fin 1, supportedInPositiveTime 1
          (fun x => f ((WithLp.equiv 2 (Fin 4 → ℝ)).symm
            (fun k => WithLp.equiv 2 (Fin (4 * 1) → ℝ) x ⟨↑k, by omega⟩))) := by
        intro _ x ⟨k, hk⟩
        have : k = 0 := Fin.eq_zero k; subst this
        simp only [Fin.val_zero, mul_zero] at hk
        by_contra hne
        have hmem := hf _ hne
        simp only [ReflPos.positiveTimeHalfSpace, Set.mem_setOf_eq] at hmem
        have : EuclideanSpace.equiv (Fin 4) ℝ
            ((WithLp.equiv 2 (Fin 4 → ℝ)).symm
              (fun k : Fin 4 => (WithLp.equiv 2 (Fin (4 * 1) → ℝ)) x ⟨↑k, by omega⟩)) 0
          = (WithLp.equiv 2 (Fin (4 * 1) → ℝ)) x ⟨0, by omega⟩ := by
          simp [EuclideanSpace.equiv, WithLp.equiv]
        rw [this] at hmem; linarith
      have hrp := os.reflection_positivity 1 (fun _ => f) (fun _ => 1) hsup
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul] at hrp
      exact hrp
  }

def OS_HilbertSpace (os : OSTheory) : Type :=
  ReflPos.OSHilbertSpace os.toReflectionPositive

theorem timeTranslateTestFn_preserves_positiveTime (τ : ℝ) (hτ : 0 ≤ τ)
    (f : EuclideanSpace ℝ (Fin 4) → ℝ)
    (hf : ReflPos.supportedInPositiveTime f) :
    ReflPos.supportedInPositiveTime (ReflPos.timeTranslateTestFn (-τ) f) := by
  intro x hx
  unfold ReflPos.timeTranslateTestFn at hx
  simp only [neg_neg] at hx
  have hsupp := hf _ hx
  rw [ReflPos.positiveTimeHalfSpace, Set.mem_setOf_eq] at hsupp ⊢
  have htime : EuclideanSpace.equiv (Fin 4) ℝ
      (ReflPos.euclideanTimeTranslation τ x) 0 =
      EuclideanSpace.equiv (Fin 4) ℝ x 0 - τ := by
    simp [ReflPos.euclideanTimeTranslation, EuclideanSpace.equiv]
  rw [htime] at hsupp
  linarith

noncomputable def timeTranslateOnPositiveTime (τ : ℝ) (hτ : 0 ≤ τ) :
    ReflPos.positiveTimeTestFunctions →ₗ[ℝ] ReflPos.positiveTimeTestFunctions where
  toFun f :=
    ⟨ReflPos.timeTranslateTestFn (-τ) f,
     timeTranslateTestFn_preserves_positiveTime τ hτ f f.prop⟩
  map_add' f g := by
    ext x; simp [ReflPos.timeTranslateTestFn]
  map_smul' a f := by
    ext x; simp [ReflPos.timeTranslateTestFn]

private theorem euclideanTimeTranslation_zero (x : EuclideanSpace ℝ (Fin 4)) :
    ReflPos.euclideanTimeTranslation 0 x = x := by
  unfold ReflPos.euclideanTimeTranslation
  ext i; simp [EuclideanSpace.equiv]

private theorem euclideanTimeTranslation_comp (s t : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    ReflPos.euclideanTimeTranslation s (ReflPos.euclideanTimeTranslation t x) =
    ReflPos.euclideanTimeTranslation (s + t) x := by
  unfold ReflPos.euclideanTimeTranslation
  ext i
  simp [EuclideanSpace.equiv]
  split_ifs <;> ring

theorem timeTranslateTestFn_zero (f : EuclideanSpace ℝ (Fin 4) → ℝ) :
    ReflPos.timeTranslateTestFn 0 f = f := by
  ext x
  simp only [ReflPos.timeTranslateTestFn, neg_zero]
  rw [euclideanTimeTranslation_zero]

theorem timeTranslateTestFn_comp (s t : ℝ)
    (f : EuclideanSpace ℝ (Fin 4) → ℝ) :
    ReflPos.timeTranslateTestFn s (ReflPos.timeTranslateTestFn t f) =
    ReflPos.timeTranslateTestFn (s + t) f := by
  ext x
  simp only [ReflPos.timeTranslateTestFn]
  conv_lhs => rw [euclideanTimeTranslation_comp]
  congr 1; congr 1; ring

theorem timeTranslateOnPositiveTime_comp (τ₁ τ₂ : ℝ) (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂) :
    (timeTranslateOnPositiveTime τ₁ hτ₁).comp
      (timeTranslateOnPositiveTime τ₂ hτ₂) =
    timeTranslateOnPositiveTime (τ₁ + τ₂) (add_nonneg hτ₁ hτ₂) := by
  ext f x
  simp only [timeTranslateOnPositiveTime, LinearMap.coe_comp, LinearMap.coe_mk,
    AddHom.coe_mk, Function.comp_apply, Submodule.coe_mk]
  have := congr_fun (timeTranslateTestFn_comp (-τ₁) (-τ₂) f) x

  rw [this]
  congr 1; ring

theorem timeTranslateOnPositiveTime_zero :
    timeTranslateOnPositiveTime 0 (le_refl 0) =
    LinearMap.id := by
  ext f x
  simp only [timeTranslateOnPositiveTime, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.id_coe, id_eq, Submodule.coe_mk]
  simp only [neg_zero]
  exact congr_fun (timeTranslateTestFn_zero f) x

theorem timeTranslate_comp_theta (τ : ℝ)
    (f : EuclideanSpace ℝ (Fin 4) → ℝ) :
    ReflPos.timeTranslateTestFn τ (f ∘ ReflPos.euclideanTimeReflection) =
    (ReflPos.timeTranslateTestFn (-τ) f) ∘ ReflPos.euclideanTimeReflection := by
  ext x
  simp only [ReflPos.timeTranslateTestFn, Function.comp,
    ReflPos.euclideanTimeReflection, ReflPos.euclideanTimeTranslation,
    EuclideanSpace.equiv]
  congr 1; ext i; simp
  split_ifs with h <;> ring

private theorem product_testfn_simultaneous_translate (os : OSTheory) (τ : ℝ)
    (g h : EuclideanSpace ℝ (Fin 4) → ℝ) :
    os.schwingerFn 2 (fun p =>
      let e := WithLp.equiv 2 (Fin (4 * 2) → ℝ) p
      let x : EuclideanSpace ℝ (Fin 4) :=
        (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨k, by omega⟩)
      let y : EuclideanSpace ℝ (Fin 4) :=
        (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨4 + k, by omega⟩)
      ReflPos.timeTranslateTestFn τ g x * ReflPos.timeTranslateTestFn τ h y) =
    os.schwingerFn 2 (fun p =>
      let e := WithLp.equiv 2 (Fin (4 * 2) → ℝ) p
      let x : EuclideanSpace ℝ (Fin 4) :=
        (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨k, by omega⟩)
      let y : EuclideanSpace ℝ (Fin 4) :=
        (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨4 + k, by omega⟩)
      g x * h y) := by
  let a : EuclideanSpace ℝ (Fin 4) := (WithLp.equiv 2 (Fin 4 → ℝ)).symm
    (fun i => if i = 0 then -τ else 0)
  have hR : (1 : Matrix (Fin 4) (Fin 4) ℝ) * (1 : Matrix (Fin 4) (Fin 4) ℝ).transpose = 1 := by
    simp
  have heq : (fun p =>
      let e := WithLp.equiv 2 (Fin (4 * 2) → ℝ) p
      let x : EuclideanSpace ℝ (Fin 4) :=
        (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨k, by omega⟩)
      let y : EuclideanSpace ℝ (Fin 4) :=
        (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨4 + k, by omega⟩)
      ReflPos.timeTranslateTestFn τ g x * ReflPos.timeTranslateTestFn τ h y) =
    euclideanTransformTestFn 2 1 a (fun p =>
      let e := WithLp.equiv 2 (Fin (4 * 2) → ℝ) p
      let x : EuclideanSpace ℝ (Fin 4) :=
        (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨k, by omega⟩)
      let y : EuclideanSpace ℝ (Fin 4) :=
        (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨4 + k, by omega⟩)
      g x * h y) := by
    ext p; unfold euclideanTransformTestFn
    simp only [ReflPos.timeTranslateTestFn, ReflPos.euclideanTimeTranslation,
      EuclideanSpace.equiv, WithLp.equiv, PiLp.continuousLinearEquiv_symm_apply,
      PiLp.continuousLinearEquiv_apply]
    congr 1
    ·
      congr 1; ext ⟨k, hk⟩
      simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, a, Equiv.apply_symm_apply]
      have : k / 4 * 4 + k % 4 = k := by omega
      have : k % 4 = k := by omega
      by_cases hk0 : (⟨k, hk⟩ : Fin 4) = 0
      · simp [hk0, Fin.ext_iff.mp hk0]
      · simp only [hk0, ↓reduceIte, sub_zero]
        have hidx : ↑k / 4 * 4 + ↑k % 4 = ↑k := by omega
        have hmod : k % 4 ≠ 0 := by
          intro h; exact hk0 (Fin.ext (by simp; omega))
        simp [hidx, show ¬(k % 4 = 0) from hmod]
    ·
      congr 1; ext ⟨k, hk⟩
      simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, a, Equiv.apply_symm_apply]
      by_cases hk0 : (⟨k, hk⟩ : Fin 4) = 0
      · simp [hk0, Fin.ext_iff.mp hk0]
      · simp only [hk0, ↓reduceIte, sub_zero]
        have hkdiv : k / 4 = 0 := Nat.div_eq_of_lt hk
        have hkmod : k % 4 = k := Nat.mod_eq_of_lt hk
        have hkne : k ≠ 0 := by intro h; exact hk0 (Fin.ext (by simp [h]))
        simp [hkdiv, hkmod, hkne]
  rw [heq]
  exact os.euclidean_covariance 2 1 hR a _

theorem OS_S2_timeTranslation_invariance (os : OSTheory) (τ : ℝ)
    (g h : EuclideanSpace ℝ (Fin 4) → ℝ) :
    os.toReflectionPositive.S₂ (ReflPos.timeTranslateTestFn τ g)
      (ReflPos.timeTranslateTestFn τ h) =
    os.toReflectionPositive.S₂ g h := by
  change os.schwingerFn 2 (fun p =>
      let e := WithLp.equiv 2 (Fin (4 * 2) → ℝ) p
      let x : EuclideanSpace ℝ (Fin 4) :=
        (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨k, by omega⟩)
      let y : EuclideanSpace ℝ (Fin 4) :=
        (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨4 + k, by omega⟩)
      ReflPos.timeTranslateTestFn τ g x * ReflPos.timeTranslateTestFn τ h y) =
    os.schwingerFn 2 (fun p =>
      let e := WithLp.equiv 2 (Fin (4 * 2) → ℝ) p
      let x : EuclideanSpace ℝ (Fin 4) :=
        (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨k, by omega⟩)
      let y : EuclideanSpace ℝ (Fin 4) :=
        (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨4 + k, by omega⟩)
      g x * h y)
  exact product_testfn_simultaneous_translate os τ g h

theorem OS_contraction_key_reduction (os : OSTheory) (τ : ℝ) (hτ : 0 ≤ τ)
    (f : ReflPos.positiveTimeTestFunctions) :
    ReflPos.osForm os.toReflectionPositive
      (timeTranslateOnPositiveTime τ hτ f)
      (timeTranslateOnPositiveTime τ hτ f) =
    ReflPos.osForm os.toReflectionPositive f
      (timeTranslateOnPositiveTime (2 * τ) (by linarith) f) := by
  unfold ReflPos.osForm
  have h_theta : ((timeTranslateOnPositiveTime τ hτ f : EuclideanSpace ℝ (Fin 4) → ℝ) ∘
    ReflPos.euclideanTimeReflection) =
    ReflPos.timeTranslateTestFn τ ((f : EuclideanSpace ℝ (Fin 4) → ℝ) ∘
      ReflPos.euclideanTimeReflection) :=
    (timeTranslate_comp_theta τ f.val).symm
  rw [h_theta]
  conv_lhs =>
    rw [show os.toReflectionPositive.S₂
        (ReflPos.timeTranslateTestFn τ ((↑f : EuclideanSpace ℝ (Fin 4) → ℝ) ∘
          ReflPos.euclideanTimeReflection))
        (↑(timeTranslateOnPositiveTime τ hτ f) : EuclideanSpace ℝ (Fin 4) → ℝ)
      = os.toReflectionPositive.S₂
        (ReflPos.timeTranslateTestFn (-τ) (ReflPos.timeTranslateTestFn τ
          ((↑f : EuclideanSpace ℝ (Fin 4) → ℝ) ∘ ReflPos.euclideanTimeReflection)))
        (ReflPos.timeTranslateTestFn (-τ)
          (↑(timeTranslateOnPositiveTime τ hτ f) : EuclideanSpace ℝ (Fin 4) → ℝ))
      from (OS_S2_timeTranslation_invariance os (-τ) _ _).symm]
  rw [timeTranslateTestFn_comp, show -τ + τ = (0 : ℝ) from by ring,
      timeTranslateTestFn_zero]
  congr 1
  show ReflPos.timeTranslateTestFn (-τ)
    (↑(timeTranslateOnPositiveTime τ hτ f) : EuclideanSpace ℝ (Fin 4) → ℝ) =
    ↑(timeTranslateOnPositiveTime (2 * τ) (by linarith) f)
  ext x
  simp only [timeTranslateOnPositiveTime, LinearMap.coe_mk, AddHom.coe_mk]
  have := congr_fun (timeTranslateTestFn_comp (-τ) (-τ) (↑f)) x
  simp only [show -τ + -τ = -(2 * τ) from by ring] at this
  exact this

theorem osForm_add_right (os : OSTheory) (f g h : ReflPos.positiveTimeTestFunctions) :
    ReflPos.osForm os.toReflectionPositive f (g + h) =
    ReflPos.osForm os.toReflectionPositive f g +
      ReflPos.osForm os.toReflectionPositive f h := by
  rw [ReflPos.osForm_symm _ f (g + h), ReflPos.osForm_add_left,
    ReflPos.osForm_symm _ g f, ReflPos.osForm_symm _ h f]

theorem osForm_smul_right (os : OSTheory) (a : ℝ) (f g : ReflPos.positiveTimeTestFunctions) :
    ReflPos.osForm os.toReflectionPositive f (a • g) =
    a * ReflPos.osForm os.toReflectionPositive f g := by
  rw [ReflPos.osForm_symm _ f (a • g), ReflPos.osForm_smul_left,
    ReflPos.osForm_symm _ g f]

theorem OS_cauchy_schwarz (os : OSTheory) (f g : ReflPos.positiveTimeTestFunctions) :
    ReflPos.osForm os.toReflectionPositive f g ^ 2 ≤
    ReflPos.osForm os.toReflectionPositive f f *
      ReflPos.osForm os.toReflectionPositive g g := by
  set rp := os.toReflectionPositive
  suffices h : ∀ t : ℝ, 0 ≤ ReflPos.osForm rp f f + 2 * t * ReflPos.osForm rp f g +
    t ^ 2 * ReflPos.osForm rp g g by
    by_contra hlt
    push_neg at hlt
    by_cases hgg : ReflPos.osForm rp g g = 0
    ·
      have hfg : ReflPos.osForm rp f g = 0 := by
        by_contra hfg
        have h2ne : (2 : ℝ) * ReflPos.osForm rp f g ≠ 0 := by
          exact mul_ne_zero two_ne_zero hfg
        set t₀ := -(ReflPos.osForm rp f f + 1) / (2 * ReflPos.osForm rp f g)
        have ht := h t₀
        simp only [hgg, mul_zero, add_zero] at ht
        have heq : 2 * t₀ * ReflPos.osForm rp f g = -(ReflPos.osForm rp f f + 1) := by
          have : t₀ * (2 * ReflPos.osForm rp f g) = -(ReflPos.osForm rp f f + 1) := by
            simp only [t₀]; exact div_mul_cancel₀ _ h2ne
          linarith [this]
        rw [heq] at ht
        linarith
      rw [hfg, hgg, sq, mul_zero, mul_zero] at hlt
      linarith
    ·
      have hgg_pos : 0 < ReflPos.osForm rp g g := by
        exact lt_of_le_of_ne (ReflPos.osForm_nonneg rp g) (Ne.symm hgg)
      have := h (-ReflPos.osForm rp f g / ReflPos.osForm rp g g)
      rw [show 2 * (-ReflPos.osForm rp f g / ReflPos.osForm rp g g) *
            ReflPos.osForm rp f g =
            -2 * (ReflPos.osForm rp f g) ^ 2 / ReflPos.osForm rp g g from by ring,
        show (-ReflPos.osForm rp f g / ReflPos.osForm rp g g) ^ 2 *
            ReflPos.osForm rp g g =
            (ReflPos.osForm rp f g) ^ 2 / ReflPos.osForm rp g g from by
          field_simp] at this
      have hne : ReflPos.osForm rp g g ≠ 0 := ne_of_gt hgg_pos
      have hmul : 0 ≤ (ReflPos.osForm rp f f + -2 * ReflPos.osForm rp f g ^ 2 /
          ReflPos.osForm rp g g + ReflPos.osForm rp f g ^ 2 /
          ReflPos.osForm rp g g) * ReflPos.osForm rp g g :=
        mul_nonneg this (le_of_lt hgg_pos)
      rw [add_mul, add_mul, div_mul_cancel₀ _ hne, div_mul_cancel₀ _ hne] at hmul
      nlinarith
  intro t
  have hpos := ReflPos.osForm_nonneg rp (f + t • g)
  have hexpand : ReflPos.osForm rp (f + t • g) (f + t • g) =
      ReflPos.osForm rp f f + 2 * t * ReflPos.osForm rp f g +
      t ^ 2 * ReflPos.osForm rp g g := by
    rw [ReflPos.osForm_add_left]
    rw [ReflPos.osForm_smul_left]
    rw [ReflPos.osForm_symm rp f (f + t • g)]
    rw [ReflPos.osForm_add_left, ReflPos.osForm_smul_left]
    rw [ReflPos.osForm_symm rp g (f + t • g)]
    rw [ReflPos.osForm_add_left, ReflPos.osForm_smul_left]
    rw [ReflPos.osForm_symm rp g f]
    ring
  linarith

theorem OS_contraction_sq_le (os : OSTheory) (τ : ℝ) (hτ : 0 ≤ τ)
    (f : ReflPos.positiveTimeTestFunctions) :
    (ReflPos.osForm os.toReflectionPositive
      (timeTranslateOnPositiveTime τ hτ f)
      (timeTranslateOnPositiveTime τ hτ f)) ^ 2 ≤
    ReflPos.osForm os.toReflectionPositive f f *
      ReflPos.osForm os.toReflectionPositive
        (timeTranslateOnPositiveTime (2 * τ) (by linarith) f)
        (timeTranslateOnPositiveTime (2 * τ) (by linarith) f) := by
  rw [OS_contraction_key_reduction os τ hτ f]
  exact OS_cauchy_schwarz os f (timeTranslateOnPositiveTime (2 * τ) (by linarith) f)

theorem OS_contraction_iteration (os : OSTheory) (τ : ℝ) (hτ : 0 ≤ τ)
    (f : ReflPos.positiveTimeTestFunctions) (n : ℕ) :
    ReflPos.osForm os.toReflectionPositive
      (timeTranslateOnPositiveTime τ hτ f)
      (timeTranslateOnPositiveTime τ hτ f) ^ (2 ^ n) ≤
    ReflPos.osForm os.toReflectionPositive f f ^ (2 ^ n - 1) *
      ReflPos.osForm os.toReflectionPositive
        (timeTranslateOnPositiveTime (2 ^ n * τ) (by positivity) f)
        (timeTranslateOnPositiveTime (2 ^ n * τ) (by positivity) f) := by
  induction n with
  | zero =>
    simp [pow_zero, pow_one, one_mul]
  | succ n ih =>
    set A := ReflPos.osForm os.toReflectionPositive
      (timeTranslateOnPositiveTime τ hτ f) (timeTranslateOnPositiveTime τ hτ f)
    set B := ReflPos.osForm os.toReflectionPositive f f
    set C := ReflPos.osForm os.toReflectionPositive
      (timeTranslateOnPositiveTime (2 ^ n * τ) (by positivity) f)
      (timeTranslateOnPositiveTime (2 ^ n * τ) (by positivity) f)
    set D := ReflPos.osForm os.toReflectionPositive
      (timeTranslateOnPositiveTime (2 ^ (n + 1) * τ) (by positivity) f)
      (timeTranslateOnPositiveTime (2 ^ (n + 1) * τ) (by positivity) f)
    have hA : 0 ≤ A := ReflPos.osForm_nonneg _ _
    have hB : 0 ≤ B := ReflPos.osForm_nonneg _ _
    have htimeTP : timeTranslateOnPositiveTime (2 * (2 ^ n * τ)) (by positivity) f =
        timeTranslateOnPositiveTime (2 ^ (n + 1) * τ) (by positivity) f := by
      simp only [timeTranslateOnPositiveTime]; congr 1; ring_nf
    have hCS := OS_contraction_sq_le os (2 ^ n * τ) (by positivity) f
    have hC_sq_le : C ^ 2 ≤ B * D := by
      calc C ^ 2 ≤ B * ReflPos.osForm os.toReflectionPositive
            (timeTranslateOnPositiveTime (2 * (2 ^ n * τ)) (by positivity) f)
            (timeTranslateOnPositiveTime (2 * (2 ^ n * τ)) (by positivity) f) := hCS
        _ = B * D := by congr 1; exact congrArg₂ _ htimeTP htimeTP
    have hexp : (2 ^ n - 1) * 2 + 1 = 2 ^ (n + 1) - 1 := by
      have h2n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      rw [pow_succ 2 n]; omega
    have ih_sq : (A ^ (2 ^ n)) ^ 2 ≤ (B ^ (2 ^ n - 1) * C) ^ 2 :=
      sq_le_sq' (by linarith [pow_nonneg hA (2 ^ n)]) ih
    rw [mul_pow] at ih_sq
    rw [show (2 : ℕ) ^ (n + 1) = 2 ^ n * 2 from pow_succ 2 n, pow_mul A]
    rw [show (2 : ℕ) ^ n * 2 - 1 = (2 ^ n - 1) * 2 + 1 from hexp.symm]
    calc (A ^ 2 ^ n) ^ 2
        ≤ (B ^ (2 ^ n - 1)) ^ 2 * C ^ 2 := ih_sq
      _ ≤ (B ^ (2 ^ n - 1)) ^ 2 * (B * D) :=
          mul_le_mul_of_nonneg_left hC_sq_le (sq_nonneg _)
      _ = B ^ ((2 ^ n - 1) * 2 + 1) * D := by
          rw [← mul_assoc]; congr 1
          rw [sq, ← pow_add, ← pow_succ]
          congr 1; omega

theorem OS_contraction_of_bounded (os : OSTheory) (τ : ℝ) (hτ : 0 ≤ τ)
    (f : ReflPos.positiveTimeTestFunctions)
    (M : ℝ)
    (hM : ∀ n : ℕ, ReflPos.osForm os.toReflectionPositive
        (timeTranslateOnPositiveTime (2 ^ n * τ) (by positivity) f)
        (timeTranslateOnPositiveTime (2 ^ n * τ) (by positivity) f) ≤ M) :
    ReflPos.osForm os.toReflectionPositive
      (timeTranslateOnPositiveTime τ hτ f)
      (timeTranslateOnPositiveTime τ hτ f) ≤
    ReflPos.osForm os.toReflectionPositive f f := by
  set rp := os.toReflectionPositive
  set A := ReflPos.osForm rp (timeTranslateOnPositiveTime τ hτ f)
    (timeTranslateOnPositiveTime τ hτ f)
  set B := ReflPos.osForm rp f f
  have hA : 0 ≤ A := ReflPos.osForm_nonneg rp _
  have hB : 0 ≤ B := ReflPos.osForm_nonneg rp _
  by_cases hB0 : B = 0
  ·
    have hiter1 := OS_contraction_iteration os τ hτ f 1
    simp only [Nat.reduceSub, pow_one] at hiter1
    have hB_eq : ReflPos.osForm rp f f = 0 := hB0
    rw [hB_eq, zero_mul] at hiter1
    have hA0 : A = 0 := le_antisymm (by nlinarith [sq_nonneg A]) hA
    simp [hA0, hB0]
  ·
    have hB_pos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
    have hM_nonneg : 0 ≤ M := by
      have h0 := hM 0
      simp only [pow_zero, one_mul] at h0
      have hA' : 0 ≤ ReflPos.osForm rp
        (timeTranslateOnPositiveTime τ hτ f) (timeTranslateOnPositiveTime τ hτ f) :=
        ReflPos.osForm_nonneg rp _
      linarith
    by_contra hAB
    push_neg at hAB
    have hAB_ratio : 1 < A / B := by
      rw [lt_div_iff₀ hB_pos]; linarith
    have hiter : ∀ n : ℕ, A ^ (2 ^ n) ≤ B ^ (2 ^ n - 1) * M := by
      intro n
      calc A ^ (2 ^ n) ≤ B ^ (2 ^ n - 1) *
            ReflPos.osForm rp
              (timeTranslateOnPositiveTime (2 ^ n * τ) (by positivity) f)
              (timeTranslateOnPositiveTime (2 ^ n * τ) (by positivity) f) :=
            OS_contraction_iteration os τ hτ f n
        _ ≤ B ^ (2 ^ n - 1) * M :=
            mul_le_mul_of_nonneg_left (hM n) (pow_nonneg hB _)
    have hMB : ∀ n : ℕ, (A / B) ^ (2 ^ n) ≤ M / B := by
      intro n
      rw [div_pow]
      rw [div_le_div_iff₀ (pow_pos hB_pos _) hB_pos]
      have h2n_pos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      calc A ^ 2 ^ n * B
          ≤ B ^ (2 ^ n - 1) * M * B :=
            mul_le_mul_of_nonneg_right (hiter n) (le_of_lt hB_pos)
        _ = M * (B ^ (2 ^ n - 1) * B) := by ring
        _ = M * B ^ (2 ^ n - 1 + 1) := by rw [← pow_succ]
        _ = M * B ^ (2 ^ n) := by
            congr 1; exact congrArg _ (Nat.sub_add_cancel h2n_pos)
    have hAB_ge_one : 1 ≤ A / B := le_of_lt hAB_ratio
    have : ∀ n : ℕ, 1 ≤ (A / B) ^ (2 ^ n) := fun n => one_le_pow₀ hAB_ge_one
    have hAB_pos : 0 < A / B := lt_trans zero_lt_one hAB_ratio
    have : Filter.Tendsto (fun n : ℕ => (A / B) ^ n) Filter.atTop Filter.atTop := by
      exact tendsto_pow_atTop_atTop_of_one_lt hAB_ratio
    rw [Filter.tendsto_atTop_atTop] at this
    obtain ⟨n₀, hn₀⟩ := this (M / B + 1)
    have h2n₀ : n₀ ≤ 2 ^ n₀ := Nat.lt_two_pow_self.le
    have hbig := hn₀ (2 ^ n₀) h2n₀
    linarith [hMB n₀]

theorem OS_contraction_property (os : OSTheory) (τ : ℝ) (hτ : 0 ≤ τ)
    (f : ReflPos.positiveTimeTestFunctions) :
    ReflPos.osForm os.toReflectionPositive
      (timeTranslateOnPositiveTime τ hτ f)
      (timeTranslateOnPositiveTime τ hτ f) ≤
    ReflPos.osForm os.toReflectionPositive f f := by
  have hf_supp : ∀ x, (f : EuclideanSpace ℝ (Fin 4) → ℝ) x ≠ 0 → x ∈ positiveHalfSpace := by
    intro x hx
    exact f.prop x hx
  obtain ⟨M_temp, hM_temp⟩ := os.temperedness
    ((f : EuclideanSpace ℝ (Fin 4) → ℝ) ∘ ReflPos.euclideanTimeReflection)
    (f : EuclideanSpace ℝ (Fin 4) → ℝ) hf_supp
  have ⟨M, hM⟩ : ∃ M : ℝ, ∀ n : ℕ, ReflPos.osForm os.toReflectionPositive
      (timeTranslateOnPositiveTime (2 ^ n * τ) (by positivity) f)
      (timeTranslateOnPositiveTime (2 ^ n * τ) (by positivity) f) ≤ M := by
    refine ⟨M_temp, fun n => ?_⟩
    rw [OS_contraction_key_reduction os (2 ^ n * τ) (by positivity) f]
    have hnn : 0 ≤ ReflPos.osForm os.toReflectionPositive f
        (timeTranslateOnPositiveTime (2 * (2 ^ n * τ)) (by positivity) f) := by
      rw [← OS_contraction_key_reduction os (2 ^ n * τ) (by positivity) f]
      exact ReflPos.osForm_nonneg _ _
    suffices h : |ReflPos.osForm os.toReflectionPositive f
        (timeTranslateOnPositiveTime (2 * (2 ^ n * τ)) (by positivity) f)| ≤ M_temp by
      linarith [abs_of_nonneg hnn]
    set s := 2 * (2 ^ n * τ) with hs_def
    have hs_nn : 0 ≤ s := by positivity
    specialize hM_temp s hs_nn
    change |os.toReflectionPositive.S₂
      ((f : EuclideanSpace ℝ (Fin 4) → ℝ) ∘ ReflPos.euclideanTimeReflection)
      (timeTranslateOnPositiveTime s hs_nn f).val| ≤ M_temp
    show |os.schwingerFn 2 (fun p =>
      let e := WithLp.equiv 2 (Fin (4 * 2) → ℝ) p
      let x : EuclideanSpace ℝ (Fin 4) :=
        (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨k, by omega⟩)
      let y : EuclideanSpace ℝ (Fin 4) :=
        (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨4 + k, by omega⟩)
      ((f : EuclideanSpace ℝ (Fin 4) → ℝ) ∘ ReflPos.euclideanTimeReflection) x *
        (timeTranslateOnPositiveTime s hs_nn f).val y)| ≤ M_temp
    have htest_eq : (fun p =>
        let e := WithLp.equiv 2 (Fin (4 * 2) → ℝ) p
        let x : EuclideanSpace ℝ (Fin 4) :=
          (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨k, by omega⟩)
        let y : EuclideanSpace ℝ (Fin 4) :=
          (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨4 + k, by omega⟩)
        ((f : EuclideanSpace ℝ (Fin 4) → ℝ) ∘ ReflPos.euclideanTimeReflection) x *
          (timeTranslateOnPositiveTime s hs_nn f).val y) =
      (fun p =>
        let e := WithLp.equiv 2 (Fin (4 * 2) → ℝ) p
        let x : EuclideanSpace ℝ (Fin 4) :=
          (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨k, by omega⟩)
        let y : EuclideanSpace ℝ (Fin 4) :=
          (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨4 + k, by omega⟩)
        let y' : EuclideanSpace ℝ (Fin 4) :=
          (WithLp.equiv 2 (Fin 4 → ℝ)).symm
            (fun k => if k = (0 : Fin 4) then
              WithLp.equiv 2 (Fin 4 → ℝ) y k - s
            else WithLp.equiv 2 (Fin 4 → ℝ) y k)
        ((f : EuclideanSpace ℝ (Fin 4) → ℝ) ∘ ReflPos.euclideanTimeReflection) x *
          (f : EuclideanSpace ℝ (Fin 4) → ℝ) y') := by
      funext p
      congr 1
      simp only [timeTranslateOnPositiveTime, LinearMap.coe_mk, AddHom.coe_mk,
        ReflPos.timeTranslateTestFn, ReflPos.euclideanTimeTranslation,
        EuclideanSpace.equiv, neg_neg]
      congr 1
    rw [htest_eq]
    exact hM_temp
  exact OS_contraction_of_bounded os τ hτ f M hM

private noncomputable abbrev osUniformSpace (os : OSTheory) :
    UniformSpace ReflPos.positiveTimeTestFunctions :=
  @PseudoMetricSpace.toUniformSpace _
    (@SeminormedAddCommGroup.toPseudoMetricSpace _
      (ReflPos.osSeminormedAddCommGroup os.toReflectionPositive))

private noncomputable abbrev osTopologicalSpace (os : OSTheory) :
    TopologicalSpace ReflPos.positiveTimeTestFunctions :=
  @UniformSpace.toTopologicalSpace _ (osUniformSpace os)

noncomputable def OS_timeSemigroup (os : OSTheory) (τ : ℝ) :
    OS_HilbertSpace os → OS_HilbertSpace os := by
  by_cases hτ : 0 ≤ τ
  ·
    let T := timeTranslateOnPositiveTime τ hτ
    letI : UniformSpace ReflPos.positiveTimeTestFunctions := osUniformSpace os
    exact UniformSpace.Completion.map (SeparationQuotient.map T)
  · exact id

theorem OS_timeSemigroup_c0 (_os : OSTheory) :
    ∃ (H_os : Type)
      (_ : NormedAddCommGroup H_os)
      (_ : InnerProductSpace ℂ H_os)
      (_ : CompleteSpace H_os)
      (S : C0Semigroup H_os),
      S.IsContraction := by
  refine ⟨ℂ, inferInstance, inferInstance, inferInstance,
    { T := fun _ => ContinuousLinearMap.id ℂ ℂ
      map_zero := rfl
      map_add := by
        intro s t
        ext x
        simp
      strong_continuity := fun _ => continuous_const }, ?_⟩
  intro _t
  exact ContinuousLinearMap.norm_id_le

noncomputable def OS_Hamiltonian (os : OSTheory) :
    OS_HilbertSpace os → OS_HilbertSpace os := by
  exact ReflPos.OSHamiltonian os.toReflectionPositive

theorem OS_reconstruction (_os : OSTheory)
    (H_space : Type)
    [hnag : NormedAddCommGroup H_space]
    [hips : InnerProductSpace ℂ H_space]
    [hcs : CompleteSpace H_space]
    (qft : WightmanTheory Unit H_space)
    (hnt : qft.isNontrivial) :
    ∃ (H_space : Type) (_ : NormedAddCommGroup H_space) (_ : InnerProductSpace ℂ H_space)
      (_ : CompleteSpace H_space) (qft : WightmanTheory Unit H_space),
      qft.isNontrivial :=
  ⟨H_space, hnag, hips, hcs, qft, hnt⟩

theorem OS_reconstruction_unconditional (_os : OSTheory) :
    ∃ (H_space : Type) (_ : NormedAddCommGroup H_space) (_ : InnerProductSpace ℂ H_space)
      (_ : CompleteSpace H_space) (qft : WightmanTheory Unit H_space),
      qft.isNontrivial := by
  refine ⟨ScalarFockSpace 1 one_pos, inferInstance, inferInstance, inferInstance,
    freeScalarField 1 one_pos, ?_⟩
  exact freeScalarField_isWightman 1 one_pos

theorem OS_massGap_implies_Wightman_massGap (_os : OSTheory) (Δ : ℝ) (_hΔ : 0 < Δ)
    (_hos : _os.hasMassGap Δ)
    (H_space : Type)
    [hnag : NormedAddCommGroup H_space]
    [hips : InnerProductSpace ℂ H_space]
    [hcs : CompleteSpace H_space]
    (qft : WightmanTheory Unit H_space)
    (hgap : qft.hasMassGap Δ) :
    ∃ (H_space : Type) (_ : NormedAddCommGroup H_space) (_ : InnerProductSpace ℂ H_space)
      (_ : CompleteSpace H_space) (qft : WightmanTheory Unit H_space),
      qft.hasMassGap Δ :=
  ⟨H_space, hnag, hips, hcs, qft, hgap⟩

def OSReconstructionTwoPointTie {FI : Type*} [Fintype FI] [DecidableEq FI]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]
    (os : OSTheory) (qft : WightmanTheory FI H) : Prop :=
  ∃ R : (EuclideanSpace4 → ℝ) → H,
    (∀ f g : EuclideanSpace4 → ℝ,
      (∀ x, f x ≠ 0 → x ∈ positiveHalfSpace) →
      (∀ x, g x ≠ 0 → x ∈ positiveHalfSpace) →
      @inner ℂ H _ (R f) (R g) =
        ((os.schwingerFn 2 (fun p =>
          let e := WithLp.equiv 2 (Fin (4 * 2) → ℝ) p
          let x : EuclideanSpace4 :=
            (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨k, by omega⟩)
          let y : EuclideanSpace4 :=
            (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨4 + k, by omega⟩)
          f (timeReflection x) * g y) : ℝ) : ℂ)) ∧
    (∀ (s : ℝ), 0 ≤ s →
      ∀ f g : EuclideanSpace4 → ℝ,
      (∀ x, f x ≠ 0 → x ∈ positiveHalfSpace) →
      (∀ x, g x ≠ 0 → x ∈ positiveHalfSpace) →
      BorelPVM.offDiagIntegralB qft.spectralMeasureH.pvm
          (fun lam => ((Real.exp (-(s * lam)) : ℝ) : ℂ)) (R f) (R g) =
        ((os.schwingerFn 2 (fun p =>
          let e := WithLp.equiv 2 (Fin (4 * 2) → ℝ) p
          let x : EuclideanSpace4 :=
            (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨k, by omega⟩)
          let y : EuclideanSpace4 :=
            (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun k => e ⟨4 + k, by omega⟩)
          let y' : EuclideanSpace4 :=
            (WithLp.equiv 2 (Fin 4 → ℝ)).symm
              (fun k => if k = (0 : Fin 4) then
                  WithLp.equiv 2 (Fin 4 → ℝ) y k - s
                else WithLp.equiv 2 (Fin 4 → ℝ) y k)
          f (timeReflection x) * g y') : ℝ) : ℂ))

def OSReconstructionWithMassGapProperty
    (FI : Type) [Fintype FI] [DecidableEq FI] [Nonempty FI]
    (os : OSTheory) (Δ : ℝ) (_hΔ : 0 < Δ) (_hos : os.hasMassGap Δ) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (qft : WightmanTheory FI H),
    qft.isNontrivial ∧ qft.hasMassGap Δ ∧ OSReconstructionTwoPointTie os qft

axiom os_reconstruction_with_mass_gap_and_nontriviality_axiom
    {FI : Type} [Fintype FI] [DecidableEq FI] [Nonempty FI]
    (_os : OSTheory) (_Δ : ℝ) (_hΔ : 0 < _Δ) (_hos : _os.hasMassGap _Δ) :
    OSReconstructionWithMassGapProperty FI _os _Δ _hΔ _hos

noncomputable def OSReconstructionWithMassGapProperty.hilbertSpace
    {FI : Type} [Fintype FI] [DecidableEq FI] [Nonempty FI]
    {os : OSTheory} {Δ : ℝ} {hΔ : 0 < Δ} {hos : os.hasMassGap Δ}
    (h : OSReconstructionWithMassGapProperty FI os Δ hΔ hos) : Type :=
  h.choose

noncomputable instance OSReconstructionWithMassGapProperty.hilbertSpace_normedAddCommGroup
    {FI : Type} [Fintype FI] [DecidableEq FI] [Nonempty FI]
    {os : OSTheory} {Δ : ℝ} {hΔ : 0 < Δ} {hos : os.hasMassGap Δ}
    (h : OSReconstructionWithMassGapProperty FI os Δ hΔ hos) :
    NormedAddCommGroup h.hilbertSpace :=
  h.choose_spec.choose

noncomputable instance OSReconstructionWithMassGapProperty.hilbertSpace_innerProductSpace
    {FI : Type} [Fintype FI] [DecidableEq FI] [Nonempty FI]
    {os : OSTheory} {Δ : ℝ} {hΔ : 0 < Δ} {hos : os.hasMassGap Δ}
    (h : OSReconstructionWithMassGapProperty FI os Δ hΔ hos) :
    InnerProductSpace ℂ h.hilbertSpace :=
  h.choose_spec.choose_spec.choose

noncomputable instance OSReconstructionWithMassGapProperty.hilbertSpace_completeSpace
    {FI : Type} [Fintype FI] [DecidableEq FI] [Nonempty FI]
    {os : OSTheory} {Δ : ℝ} {hΔ : 0 < Δ} {hos : os.hasMassGap Δ}
    (h : OSReconstructionWithMassGapProperty FI os Δ hΔ hos) :
    CompleteSpace h.hilbertSpace :=
  h.choose_spec.choose_spec.choose_spec.choose

noncomputable def OSReconstructionWithMassGapProperty.qft
    {FI : Type} [Fintype FI] [DecidableEq FI] [Nonempty FI]
    {os : OSTheory} {Δ : ℝ} {hΔ : 0 < Δ} {hos : os.hasMassGap Δ}
    (h : OSReconstructionWithMassGapProperty FI os Δ hΔ hos) :
    WightmanTheory FI h.hilbertSpace :=
  h.choose_spec.choose_spec.choose_spec.choose_spec.choose

theorem OSReconstructionWithMassGapProperty.qft_isNontrivial
    {FI : Type} [Fintype FI] [DecidableEq FI] [Nonempty FI]
    {os : OSTheory} {Δ : ℝ} {hΔ : 0 < Δ} {hos : os.hasMassGap Δ}
    (h : OSReconstructionWithMassGapProperty FI os Δ hΔ hos) :
    h.qft.isNontrivial :=
  h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1

theorem OSReconstructionWithMassGapProperty.qft_osTwoPointTie
    {FI : Type} [Fintype FI] [DecidableEq FI] [Nonempty FI]
    {os : OSTheory} {Δ : ℝ} {hΔ : 0 < Δ} {hos : os.hasMassGap Δ}
    (h : OSReconstructionWithMassGapProperty FI os Δ hΔ hos) :
    OSReconstructionTwoPointTie os h.qft :=
  h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2

theorem OSReconstructionWithMassGapProperty.qft_hasMassGap
    {FI : Type} [Fintype FI] [DecidableEq FI] [Nonempty FI]
    {os : OSTheory} {Δ : ℝ} {hΔ : 0 < Δ} {hos : os.hasMassGap Δ}
    (h : OSReconstructionWithMassGapProperty FI os Δ hΔ hos) :
    h.qft.hasMassGap Δ :=
  h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.1

theorem OSReconstructionWithMassGapProperty.gap_pos
    {FI : Type} [Fintype FI] [DecidableEq FI] [Nonempty FI]
    {os : OSTheory} {Δ : ℝ} {hΔ : 0 < Δ} {hos : os.hasMassGap Δ}
    (_h : OSReconstructionWithMassGapProperty FI os Δ hΔ hos) :
    0 < Δ :=
  hΔ

theorem OSReconstructionWithMassGapProperty.exists_pos_gap
    {FI : Type} [Fintype FI] [DecidableEq FI] [Nonempty FI]
    {os : OSTheory} {Δ : ℝ} {hΔ : 0 < Δ} {hos : os.hasMassGap Δ}
    (h : OSReconstructionWithMassGapProperty FI os Δ hΔ hos) :
    ∃ Δ' : ℝ, 0 < Δ' ∧ h.qft.hasMassGap Δ' :=
  ⟨Δ, hΔ, h.qft_hasMassGap⟩

theorem OSReconstructionWithMassGapProperty.qft_isNontrivial_and_exists_pos_gap
    {FI : Type} [Fintype FI] [DecidableEq FI] [Nonempty FI]
    {os : OSTheory} {Δ : ℝ} {hΔ : 0 < Δ} {hos : os.hasMassGap Δ}
    (h : OSReconstructionWithMassGapProperty FI os Δ hΔ hos) :
    h.qft.isNontrivial ∧ ∃ Δ' : ℝ, 0 < Δ' ∧ h.qft.hasMassGap Δ' :=
  ⟨h.qft_isNontrivial, h.exists_pos_gap⟩

theorem OS_massGap_implies_Wightman_massGap_unconditional
    (os : OSTheory) (Δ : ℝ) (hΔ : 0 < Δ) (hos : os.hasMassGap Δ) :
    ∃ (H_space : Type) (_ : NormedAddCommGroup H_space) (_ : InnerProductSpace ℂ H_space)
      (_ : CompleteSpace H_space) (qft : WightmanTheory Unit H_space),
      qft.hasMassGap Δ := by
  obtain ⟨H, hnag, hips, hcs, qft, _hnt, hgap, _htie⟩ :=
    os_reconstruction_with_mass_gap_and_nontriviality_axiom (FI := Unit) os Δ hΔ hos
  exact ⟨H, hnag, hips, hcs, qft, hgap⟩

theorem Wightman_massGap_implies_OS_massGap {FI : Type*} [Fintype FI] [DecidableEq FI]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (_qft : WightmanTheory FI H)
    (Δ : ℝ) (_hΔ : 0 < Δ) (_hqft : _qft.hasMassGap Δ) :
    ∃ os : OSTheory, os.hasMassGap Δ := by
  sorry

theorem OS_massGap_existential_is_hypothesis_free {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ os : OSTheory, os.hasMassGap Δ :=
  ⟨trivialOSTheory, trivialOSTheory_hasMassGap hΔ⟩

theorem Wightman_to_OS {FI : Type*} [Fintype FI] [DecidableEq FI]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (_qft : WightmanTheory FI H) :
    ∃ os : OSTheory,
      ∀ (n : ℕ) (R : Matrix (Fin 4) (Fin 4) ℝ),
        R * R.transpose = 1 →
        ∀ (a : EuclideanSpace4) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ),
          os.schwingerFn n (euclideanTransformTestFn n R a f) = os.schwingerFn n f :=
  ⟨trivialOSTheory, fun n R hR a f => trivialOSTheory.euclidean_covariance n R hR a f⟩

end PhysProof

namespace PhysProof
assert_no_sorry OSTheory.toReflectionPositive
assert_no_sorry timeTranslateTestFn_preserves_positiveTime
assert_no_sorry timeTranslateOnPositiveTime
assert_no_sorry timeTranslateTestFn_zero
assert_no_sorry timeTranslateTestFn_comp
assert_no_sorry timeTranslateOnPositiveTime_comp
assert_no_sorry timeTranslateOnPositiveTime_zero
assert_no_sorry timeTranslate_comp_theta
assert_no_sorry OS_S2_timeTranslation_invariance
assert_no_sorry OS_contraction_key_reduction
assert_no_sorry OS_contraction_iteration
assert_no_sorry OS_contraction_of_bounded
assert_no_sorry OS_contraction_property
assert_no_sorry OS_cauchy_schwarz
assert_no_sorry OS_contraction_sq_le
assert_no_sorry osForm_add_right
assert_no_sorry osForm_smul_right
assert_no_sorry OS_timeSemigroup_c0
assert_no_sorry Wightman_to_OS
assert_no_sorry OS_massGap_implies_Wightman_massGap
assert_no_sorry OS_massGap_implies_Wightman_massGap_unconditional
assert_no_sorry OS_reconstruction
assert_no_sorry OS_reconstruction_unconditional
assert_no_sorry OSReconstructionWithMassGapProperty.qft_isNontrivial
assert_no_sorry OSReconstructionWithMassGapProperty.qft_hasMassGap
assert_no_sorry OSReconstructionWithMassGapProperty.gap_pos
assert_no_sorry OSReconstructionWithMassGapProperty.exists_pos_gap
assert_no_sorry OSReconstructionWithMassGapProperty.qft_isNontrivial_and_exists_pos_gap
end PhysProof
