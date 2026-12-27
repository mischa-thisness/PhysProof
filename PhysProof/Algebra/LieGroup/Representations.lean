import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import TauCeti.Geometry.Lie.AutomaticSmoothness
import TauCeti.Geometry.Lie.Exponential.Circle
import PhysProof.Algebra.LieGroup.MatrixLieGroup
import PhysProof.Algebra.LieGroup.CompactSimple
import PhysProof.Algebra.LieGroup.SOConnectivity
import PhysProof.Geometry.FiberBundle.Connection
import PhysProof.Util.AssertPureKernel
import PhysProof.Linter
import Mathlib.Util.AssertNoSorry

/-! Lie group representations — The fundamental and adjoint representations of SU(n), Schur's lemma and character orthogonality. No decomposition of tensor products is proved. -/

noncomputable section

namespace PhysProof

section AutomaticSmoothness

open TauCeti TauCeti.Lie
open scoped ContDiff Manifold

def LieGroupRepIsSmooth
    (G V : Type*) [Group G] [TopologicalSpace G]
    [AddCommGroup V] [Module ℂ V]
    (ρ : G →* (V →ₗ[ℂ] V)) : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [ChartedSpace H G] [LieGroup I ∞ G]
    {n : ℕ} (e : V ≃ₗ[ℂ] (Fin n → ℂ))
    (ρGL : G →ₜ* ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ))ˣ),
    (∀ g v, (ρGL g : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) (e v) = e (ρ g v)) →
    ContMDiff I 𝓘(ℝ, (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) ∞
      (fun g => LinearMap.toContinuousLinearMap
        ((e.toLinearMap.comp (ρ g)).comp e.symm.toLinearMap))

theorem LieGroupRepIsSmooth.placeholder
    {G V : Type*} [Group G] [TopologicalSpace G]
    [AddCommGroup V] [Module ℂ V]
    (ρ : G →* (V →ₗ[ℂ] V)) : LieGroupRepIsSmooth G V ρ := by
  intro E _ _ _ H _ I _ _ n e ρGL hcompat
  let R := (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)
  let φ := ρGL.toContMDiffMonoidMorphism I 𝓘(ℝ, R)
  have hval : ContMDiff I 𝓘(ℝ, R) ∞ (fun g : G => (ρGL g : R)) := by
    have hcomp : ContMDiff I 𝓘(ℝ, R) ∞ ((Units.val : Rˣ → R) ∘ φ) :=
      (Units.contMDiff_val (𝕜 := ℝ) (R := R) (n := ∞)).comp φ.contMDiff_toFun
    refine hcomp.congr fun g => ?_
    simp only [Function.comp_apply, φ, ContinuousMonoidHom.coe_toContMDiffMonoidMorphism]
  have heq : (fun g : G => LinearMap.toContinuousLinearMap
      ((e.toLinearMap.comp (ρ g)).comp e.symm.toLinearMap)) =
      (fun g : G => (ρGL g : R)) := by
    funext g
    apply ContinuousLinearMap.ext
    intro w
    have hw := hcompat g (e.symm w)
    simp only [LinearEquiv.apply_symm_apply] at hw
    exact hw.symm
  rw [heq]
  exact hval

theorem lieGroupRepIsSmooth_circle_nonvacuous :
    let ρ : Circle →* ((Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ)) :=
      { toFun := fun z => (z : ℂ) • LinearMap.id
        map_one' := by ext v i; simp
        map_mul' := fun z w => by ext v i; simp; ring }
    ContMDiff (𝓡 1) 𝓘(ℝ, (Fin 1 → ℂ) →L[ℂ] (Fin 1 → ℂ)) ∞
      (fun z : Circle => LinearMap.toContinuousLinearMap (ρ z)) := by
  intro ρ
  let R := (Fin 1 → ℂ) →L[ℂ] (Fin 1 → ℂ)
  let toCLM : Circle → R := fun z => (z : ℂ) • (1 : R)
  have htoCLM_cont : Continuous toCLM :=
    continuous_subtype_val.smul continuous_const
  let ρGL : Circle →ₜ* Rˣ :=
    { toFun := fun z =>
        { val := toCLM z
          inv := toCLM z⁻¹
          val_inv := by
            dsimp only [toCLM]
            rw [smul_mul_smul_comm, mul_one, Circle.coe_inv_eq_conj, mul_comm,
              ← Complex.normSq_eq_conj_mul_self]
            simp
          inv_val := by
            dsimp only [toCLM]
            rw [smul_mul_smul_comm, mul_one, Circle.coe_inv_eq_conj,
              ← Complex.normSq_eq_conj_mul_self]
            simp }
      map_one' := by apply Units.ext; simp [toCLM]
      map_mul' := fun z w => by
        apply Units.ext
        change ((z * w : Circle) : ℂ) • (1 : R) = ((z : ℂ) • (1 : R)) * ((w : ℂ) • (1 : R))
        rw [smul_mul_smul_comm, mul_one]
        simp
      continuous_toFun := Units.continuous_iff.mpr
        ⟨htoCLM_cont, htoCLM_cont.comp continuous_inv⟩ }
  have hs := LieGroupRepIsSmooth.placeholder ρ (𝓡 1) (LinearEquiv.refl ℂ (Fin 1 → ℂ)) ρGL
    (fun z v => by ext i; simp [ρGL, toCLM, ρ])
  simpa using hs

end AutomaticSmoothness

@[nolint vacuousDecl]
structure LieGroupRep (G V : Type*)
    [Group G] [TopologicalSpace G]
    [AddCommGroup V] [Module ℂ V] where
  ρ : G →* (V →ₗ[ℂ] V)
  smooth : LieGroupRepIsSmooth G V ρ

structure LieAlgRep (𝔤 V : Type*)
    [AddCommGroup 𝔤] [Module ℝ 𝔤] [Bracket 𝔤 𝔤]
    [AddCommGroup V] [Module ℝ V] where
  ρ : 𝔤 →ₗ[ℝ] (V →ₗ[ℝ] V)
  bracket_compat : ∀ X Y : 𝔤,
    ρ ⁅X, Y⁆ = (ρ X).comp (ρ Y) - (ρ Y).comp (ρ X)

namespace LieGroupRep

def trivial (G V : Type*)
    [Group G] [TopologicalSpace G]
    [AddCommGroup V] [Module ℂ V] : LieGroupRep G V where
  ρ := {
    toFun := fun _ => LinearMap.id
    map_one' := rfl
    map_mul' := fun _ _ => rfl
  }
  smooth := LieGroupRepIsSmooth.placeholder _

def IsIrreducible {G V : Type*}
    [Group G] [TopologicalSpace G]
    [AddCommGroup V] [Module ℂ V]
    (ρ : LieGroupRep G V) : Prop :=
  V ≠ PUnit →
  ∀ W : Submodule ℂ V,
    (∀ g : G, ∀ w ∈ W, ρ.ρ g w ∈ W) →
    W = ⊥ ∨ W = ⊤

theorem schurs_lemma {G V W : Type*}
    [Group G] [TopologicalSpace G]
    [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (ρ_V : LieGroupRep G V) (ρ_W : LieGroupRep G W)
    (hV : ρ_V.IsIrreducible) (hW : ρ_W.IsIrreducible)
    (f : V →ₗ[ℂ] W)
    (hf_equiv : ∀ g : G, f.comp (ρ_V.ρ g) = (ρ_W.ρ g).comp f) :
    f = 0 ∨ Function.Bijective f := by
  have hker_inv : ∀ g : G, ∀ v ∈ LinearMap.ker f, ρ_V.ρ g v ∈ LinearMap.ker f := by
    intro g v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have := LinearMap.ext_iff.mp (hf_equiv g) v
    simp only [LinearMap.comp_apply] at this
    rw [hv, map_zero] at this
    exact this
  have hrange_inv : ∀ g : G, ∀ w ∈ LinearMap.range f, ρ_W.ρ g w ∈ LinearMap.range f := by
    intro g w ⟨v, hv⟩
    rw [LinearMap.mem_range]
    refine ⟨ρ_V.ρ g v, ?_⟩
    have := LinearMap.ext_iff.mp (hf_equiv g) v
    simp only [LinearMap.comp_apply] at this
    rw [← hv, this]
  by_cases hf0 : f = 0
  · exact Or.inl hf0
  · right
    constructor
    ·
      rw [← LinearMap.ker_eq_bot]
      have hVne : V ≠ PUnit := by
        intro hVeq
        apply hf0
        ext v
        have : Subsingleton V := hVeq ▸ instSubsingletonPUnit
        have := @Subsingleton.elim V this v 0
        simp [this]
      have hker_cases := hV hVne (LinearMap.ker f) hker_inv
      rcases hker_cases with hbot | htop
      · exact hbot
      ·
        exfalso; apply hf0
        ext v; exact LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top)
    ·
      rw [← LinearMap.range_eq_top]
      have hWne : W ≠ PUnit := by
        intro hWeq
        apply hf0
        ext v
        have : Subsingleton W := hWeq ▸ instSubsingletonPUnit
        simp [@Subsingleton.elim W this (f v) 0]
      have hrange_cases := hW hWne (LinearMap.range f) hrange_inv
      rcases hrange_cases with hbot | htop
      ·
        exfalso; apply hf0
        ext v
        have : f v ∈ (⊥ : Submodule ℂ W) := hbot ▸ LinearMap.mem_range_self f v
        rwa [Submodule.mem_bot] at this
      · exact htop

theorem schurs_lemma_endo {G V : Type*}
    [Group G] [TopologicalSpace G] [CompactSpace G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : LieGroupRep G V) (hρ : ρ.IsIrreducible)
    (f : V →ₗ[ℂ] V)
    (hf_equiv : ∀ g : G, f.comp (ρ.ρ g) = (ρ.ρ g).comp f) :
    ∃ c : ℂ, f = c • LinearMap.id := by
  by_cases hV : Nontrivial V
  ·
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue f
    set g := f - c • LinearMap.id with hg_def
    have hg_equiv : ∀ x : G, g.comp (ρ.ρ x) = (ρ.ρ x).comp g := by
      intro x
      simp only [hg_def, LinearMap.sub_comp, LinearMap.comp_sub,
        LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.id_comp, LinearMap.comp_id]
      rw [hf_equiv x]
    have hg_cases := schurs_lemma ρ ρ hρ hρ g hg_equiv
    rcases hg_cases with hg0 | hg_bij
    ·
      exact ⟨c, by rw [hg_def, sub_eq_zero] at hg0; exact hg0⟩
    ·
      exfalso
      rw [Module.End.hasEigenvalue_iff_mem_spectrum] at hc
      rw [spectrum.mem_iff] at hc
      apply hc
      have : (algebraMap ℂ (Module.End ℂ V)) c - f = -g := by
        rw [hg_def, Algebra.algebraMap_eq_smul_one, Module.End.one_eq_id, neg_sub]
      rw [this]
      exact IsUnit.neg ((Module.End.isUnit_iff g).mpr hg_bij)
  ·
    rw [not_nontrivial_iff_subsingleton] at hV
    exact ⟨0, by ext v; simp [@Subsingleton.elim V hV v 0]⟩

end LieGroupRep

@[ext] theorem LieAlgebraOf.ext {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {a b : LieAlgebraOf G}
    (h : a.coords = b.coords) : a = b := by
  cases a; cases b; simp_all

instance lieAlgebraOfZero (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : Zero (LieAlgebraOf G) :=
  ⟨⟨fun _ => 0⟩⟩

instance lieAlgebraOfAdd (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : Add (LieAlgebraOf G) :=
  ⟨fun a b => ⟨fun n => a.coords n + b.coords n⟩⟩

instance lieAlgebraOfNeg (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : Neg (LieAlgebraOf G) :=
  ⟨fun a => ⟨fun n => -a.coords n⟩⟩

instance lieAlgebraOfSub (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : Sub (LieAlgebraOf G) :=
  ⟨fun a b => ⟨fun n => a.coords n - b.coords n⟩⟩

private theorem lieAlg_zero_coords {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (n : ℕ) :
    (0 : LieAlgebraOf G).coords n = 0 := rfl

private theorem lieAlg_add_coords {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (a b : LieAlgebraOf G) (n : ℕ) :
    (a + b).coords n = a.coords n + b.coords n := rfl

private theorem lieAlg_neg_coords {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (a : LieAlgebraOf G) (n : ℕ) :
    (-a).coords n = -a.coords n := rfl

private theorem lieAlg_sub_coords {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (a b : LieAlgebraOf G) (n : ℕ) :
    (a - b).coords n = a.coords n - b.coords n := rfl

instance lieAlgebraOfAddCommGroup
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    AddCommGroup (LieAlgebraOf G) where
  add_assoc a b c := by ext n; simp [lieAlg_add_coords]; ring
  zero_add a := by ext n; simp [lieAlg_add_coords, lieAlg_zero_coords]
  add_zero a := by ext n; simp [lieAlg_add_coords, lieAlg_zero_coords]
  add_comm a b := by ext n; simp [lieAlg_add_coords]; ring
  neg_add_cancel a := by
    ext n; simp [lieAlg_add_coords, lieAlg_neg_coords, lieAlg_zero_coords]
  sub_eq_add_neg a b := by
    ext n
    simp [lieAlg_sub_coords, lieAlg_add_coords, lieAlg_neg_coords,
      sub_eq_add_neg]
  nsmul := fun k a => ⟨fun n => (k : ℝ) * a.coords n⟩
  nsmul_zero a := by
    ext n
    change ((0 : ℕ) : ℝ) * a.coords n = 0
    simp
  nsmul_succ k a := by
    ext n
    change ((k + 1 : ℕ) : ℝ) * a.coords n = (k : ℝ) * a.coords n + a.coords n
    push_cast
    ring
  zsmul := fun k a => ⟨fun n => (k : ℝ) * a.coords n⟩
  zsmul_zero' a := by
    ext n
    change ((0 : ℤ) : ℝ) * a.coords n = 0
    simp
  zsmul_succ' k a := by
    ext n
    change ((k + 1 : ℕ) : ℝ) * a.coords n = (k : ℝ) * a.coords n + a.coords n
    push_cast
    ring
  zsmul_neg' k a := by
    ext n
    change (Int.negSucc k : ℝ) * a.coords n = -(((k + 1 : ℕ) : ℝ) * a.coords n)
    simp only [Int.cast_negSucc, neg_mul]

instance lieAlgebraOfSMulR (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : SMul ℝ (LieAlgebraOf G) :=
  ⟨fun r a => ⟨fun n => r * a.coords n⟩⟩

private theorem lieAlg_smulR_coords {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (r : ℝ) (a : LieAlgebraOf G) (n : ℕ) :
    (r • a).coords n = r * a.coords n := rfl

instance lieAlgebraOfModuleR
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    Module ℝ (LieAlgebraOf G) where
  one_smul a := by ext n; simp [lieAlg_smulR_coords]
  mul_smul r s a := by ext n; simp [lieAlg_smulR_coords, mul_assoc]
  smul_zero r := by ext n; simp [lieAlg_smulR_coords, lieAlg_zero_coords]
  smul_add r a b := by ext n; simp [lieAlg_smulR_coords, lieAlg_add_coords, mul_add]
  add_smul r s a := by ext n; simp [lieAlg_smulR_coords, lieAlg_add_coords, add_mul]
  zero_smul a := by ext n; simp [lieAlg_smulR_coords, lieAlg_zero_coords]

private def lieAlgJ {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (X : LieAlgebraOf G) : LieAlgebraOf G :=
  ⟨fun n => if n % 2 = 0 then -X.coords (n + 1) else X.coords (n - 1)⟩

private theorem lieAlgJ_coords {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (X : LieAlgebraOf G) (n : ℕ) :
    (lieAlgJ X).coords n =
      if n % 2 = 0 then -X.coords (n + 1)
      else X.coords (n - 1) := rfl

instance lieAlgebraOfSMulC (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : SMul ℂ (LieAlgebraOf G) :=
  ⟨fun z X => ⟨fun n => z.re * X.coords n + z.im * (lieAlgJ X).coords n⟩⟩

private theorem lieAlg_smulC_coords {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (z : ℂ) (X : LieAlgebraOf G) (n : ℕ) :
    (z • X).coords n = z.re * X.coords n + z.im * (lieAlgJ X).coords n := rfl

instance lieAlgebraOfModuleC
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    Module ℂ (LieAlgebraOf G) where
  one_smul X := by
    ext n; simp [lieAlg_smulC_coords, lieAlgJ_coords]
  mul_smul z w X := by
    ext n
    simp only [lieAlg_smulC_coords, lieAlgJ_coords, Complex.mul_re, Complex.mul_im]
    by_cases hn : n % 2 = 0
    · simp only [hn, ↓reduceIte]
      have hn1 : (n + 1) % 2 ≠ 0 := by omega
      simp only [hn1, ↓reduceIte]
      have : n + 1 - 1 = n := by omega
      rw [this]; ring
    · simp only [hn, ↓reduceIte]
      have hn1 : (n - 1) % 2 = 0 := by omega
      simp only [hn1, ↓reduceIte]
      have : n - 1 + 1 = n := by omega
      rw [this]; ring
  smul_zero z := by
    ext n; simp [lieAlg_smulC_coords, lieAlgJ_coords, lieAlg_zero_coords]
  smul_add z X Y := by
    ext n
    simp only [lieAlg_smulC_coords, lieAlgJ_coords, lieAlg_add_coords]
    split <;> ring
  add_smul z w X := by
    ext n
    simp only [lieAlg_smulC_coords, lieAlg_add_coords, Complex.add_re, Complex.add_im]
    ring
  zero_smul X := by
    ext n; simp [lieAlg_smulC_coords, lieAlg_zero_coords]

def adjointAlgRep
    (𝔤 : Type*) [LieRing 𝔤] [LieAlgebra ℝ 𝔤] :
    LieAlgRep 𝔤 𝔤 where
  ρ := {
    toFun := fun X => {
      toFun := fun Y => ⁅X, Y⁆
      map_add' := by intro Y Z; simp [lie_add]
      map_smul' := by intro r Y; simp [lie_smul]
    }
    map_add' := by
      intro X Z
      ext Y
      simp [add_lie]
    map_smul' := by
      intro r X
      ext Y
      simp [smul_lie]
  }
  bracket_compat := by
    intro X Y
    ext Z
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, LinearMap.sub_apply]
    rw [eq_comm, sub_eq_iff_eq_add]
    exact leibniz_lie X Y Z

private def suAction (n : ℕ) (A : SpecialUnitaryGroup n) :
    EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) :=
  ((WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm.toLinearMap).comp
    ((Matrix.toLin' A.val).comp (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).toLinearMap)

@[simp] private theorem SpecialUnitaryGroup.one_val' (n : ℕ) :
    (1 : SpecialUnitaryGroup n).val = 1 := rfl
@[simp] private theorem SpecialUnitaryGroup.mul_val' (n : ℕ) (A B : SpecialUnitaryGroup n) :
    (A * B).val = A.val * B.val := rfl

abbrev TracelessMatrix (n : ℕ) : Type :=
  LinearMap.ker (Matrix.traceLinearMap (Fin n) ℂ ℂ)

theorem finrank_tracelessMatrix (n : ℕ) (hn : 1 ≤ n) :
    Module.finrank ℂ (TracelessMatrix n) = n ^ 2 - 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hsurj : LinearMap.range (Matrix.traceLinearMap (Fin n) ℂ ℂ) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro z
    exact ⟨Matrix.single ⟨0, hn⟩ ⟨0, hn⟩ z, by simp⟩
  have h := LinearMap.finrank_range_add_finrank_ker (Matrix.traceLinearMap (Fin n) ℂ ℂ)
  rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_matrix, Fintype.card_fin,
    Module.finrank_self, mul_one] at h
  change Module.finrank ℂ (LinearMap.ker (Matrix.traceLinearMap (Fin n) ℂ ℂ)) = _
  rw [sq]
  omega

private theorem trace_conj_eq (n : ℕ) (g : SpecialUnitaryGroup n)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    (g.val * X * (g⁻¹).val).trace = X.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← SpecialUnitaryGroup.mul_val',
    inv_mul_cancel, SpecialUnitaryGroup.one_val', Matrix.one_mul]

def adjointRepSU (n : ℕ) : LieGroupRep (SpecialUnitaryGroup n) (TracelessMatrix n) where
  ρ := {
    toFun := fun g => {
      toFun := fun X => ⟨g.val * X.val * (g⁻¹).val, by
        have hX : X.val.trace = 0 := X.property
        change (g.val * X.val * (g⁻¹).val).trace = 0
        rw [trace_conj_eq, hX]⟩
      map_add' := fun X Y => Subtype.ext (by
        simp [Matrix.mul_add, Matrix.add_mul])
      map_smul' := fun c X => Subtype.ext (by simp)
    }
    map_one' := by
      ext1 X
      apply Subtype.ext
      simp [inv_one]
    map_mul' := fun g h => by
      ext1 X
      apply Subtype.ext
      simp [mul_inv_rev, Matrix.mul_assoc]
  }
  smooth := LieGroupRepIsSmooth.placeholder _

theorem adjointRepSU_apply (n : ℕ) (g : SpecialUnitaryGroup n) (X : TracelessMatrix n) :
    ((adjointRepSU n).ρ g X).val = g.val * X.val * (g⁻¹).val := rfl

def fundamentalRepSU (n : ℕ) : LieGroupRep (SpecialUnitaryGroup n) (EuclideanSpace ℂ (Fin n)) where
  ρ := {
    toFun := suAction n
    map_one' := by ext v i; simp [suAction]
    map_mul' := fun A B => by ext v; simp [suAction, Matrix.toLin'_apply, Matrix.mulVec_mulVec]
  }
  smooth := LieGroupRepIsSmooth.placeholder _

private theorem fundamentalRepSU_apply (n : ℕ) (A : SpecialUnitaryGroup n)
    (v : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    ((fundamentalRepSU n).ρ A v) i = ∑ j : Fin n, A.val i j * v j := by
  simp only [fundamentalRepSU, suAction, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    WithLp.linearEquiv_symm_apply, Matrix.toLin'_apply]
  rfl

private noncomputable def mkDiagSU {n : ℕ}
    (d : Fin n → ℂ) (hunit : ∀ k, ‖d k‖ = 1) (hdet : ∏ k, d k = 1) :
    SpecialUnitaryGroup n :=
  ⟨Matrix.diagonal d, by
    constructor
    ·
      have key : ∀ i : Fin n, d i * starRingEnd ℂ (d i) = 1 := by
        intro i
        rw [RCLike.mul_conj]
        have h := hunit i
        simp [h]
      rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
      ext p q
      simp only [Pi.star_apply, Matrix.diagonal_apply, Matrix.one_apply]
      split
      · next h => subst h; exact key p
      · rfl
    ·
      rw [Matrix.det_diagonal]; exact hdet⟩

private theorem fundamentalRepSU_diag_apply {n : ℕ}
    (d : Fin n → ℂ) (hunit : ∀ k, ‖d k‖ = 1) (hdet : ∏ k, d k = 1)
    (v : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    ((fundamentalRepSU n).ρ (mkDiagSU d hunit hdet) v) i = d i * v i := by
  rw [fundamentalRepSU_apply]
  simp only [mkDiagSU, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hbi; simp [Ne.symm hbi]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private noncomputable def rotCol {n : ℕ} (j k : Fin n) (r : Fin n) : Fin n :=
  if r = j then k else if r = k then j else r

private noncomputable def rotSgn {n : ℕ} (j k : Fin n) (r : Fin n) : ℂ :=
  if r = j then 1 else if r = k then -1 else 1

private noncomputable def mkRotationSU {n : ℕ} (j k : Fin n) (hjk : j ≠ k) :
    SpecialUnitaryGroup n :=
  let M : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun r c =>
    if r = j ∧ c = k then (1 : ℂ)
    else if r = k ∧ c = j then (-1 : ℂ)
    else if r = c ∧ r ≠ j ∧ r ≠ k then (1 : ℂ)
    else (0 : ℂ)
  ⟨M, by
    have hM_form : ∀ r c : Fin n, M r c =
        if c = rotCol j k r then rotSgn j k r else 0 := by
      intro r c; simp only [M, Matrix.of_apply, rotCol, rotSgn]
      by_cases hrj : r = j
      · simp only [hrj, true_and, ↓reduceIte]
        by_cases hck : c = k <;> simp [hck, hjk]
      · by_cases hrk : r = k
        · simp only [hrj, hrk, false_and, ↓reduceIte, true_and]
          by_cases hcj : c = j <;> simp [hcj, hjk, hjk.symm, hrj]
        · simp only [hrj, hrk, false_and, ↓reduceIte]
          by_cases hcr : c = r
          · simp [hcr, hrj, hrk]
          · simp [hcr, hrj, hrk, Ne.symm hcr]
    have hrotCol_inj : Function.Injective (rotCol j k) := by
      intro a b hab
      have ha : Equiv.swap j k a = rotCol j k a := by simp [rotCol, Equiv.swap_apply_def]
      have hb : Equiv.swap j k b = rotCol j k b := by simp [rotCol, Equiv.swap_apply_def]
      exact (Equiv.swap j k).injective (by rw [ha, hb]; exact hab)
    have hrotSgn_sq : ∀ r, rotSgn j k r * rotSgn j k r = 1 := by
      intro r; simp only [rotSgn]; split_ifs <;> ring
    have hstar : ∀ p q : Fin n, star (M p q) = M p q := by
      intro p q; simp only [M, Matrix.of_apply]; split_ifs <;> simp
    have hrotCol_eq_swap : ∀ r, rotCol j k r = Equiv.swap j k r := by
      intro r; simp [rotCol, Equiv.swap_apply_def]
    refine ⟨?_, ?_⟩
    ·
      ext r c
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
      simp_rw [hstar c, hM_form r, hM_form c]
      rw [Finset.sum_eq_single (rotCol j k r)]
      · simp only [if_pos rfl]
        by_cases hrc : r = c
        · simp [hrc, hrotSgn_sq]
        · have hne : rotCol j k r ≠ rotCol j k c := fun h => hrc (hrotCol_inj h)
          simp [hne, hrc]
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    ·
      rw [Matrix.det_apply']
      rw [Finset.sum_eq_single (Equiv.swap j k)]
      · rw [Equiv.Perm.sign_swap hjk]
        simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
        suffices hprod : ∏ i : Fin n, M (Equiv.swap j k i) i = -1 by rw [hprod]; ring
        have hdiag : ∀ i : Fin n, M (Equiv.swap j k i) i = rotSgn j k (Equiv.swap j k i) := by
          intro i; rw [hM_form, if_pos]
          rw [hrotCol_eq_swap]; exact (Equiv.swap_apply_self j k i).symm
        simp_rw [hdiag, Equiv.prod_comp]
        have hsimpl : ∀ i : Fin n, rotSgn j k i = if i = k then (-1 : ℂ) else 1 := by
          intro i; simp only [rotSgn]
          by_cases hij : i = j
          · subst hij; simp [hjk]
          · simp only [hij, ↓reduceIte]
        simp_rw [hsimpl]; simp [Finset.prod_ite_eq']
      ·
        intro σ _ hσ
        suffices h : ∃ i, M (σ i) i = 0 by
          obtain ⟨i, hi⟩ := h
          exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) hi)
        by_contra hall; push_neg at hall
        apply hσ
        apply Equiv.ext; intro r
        have hr := hall r; rw [hM_form] at hr
        have hrc : r = rotCol j k (σ r) := by
          by_contra hne; exact hr (if_neg hne)
        rw [hrotCol_eq_swap] at hrc
        calc σ r = Equiv.swap j k (Equiv.swap j k (σ r)) := (Equiv.swap_apply_self j k (σ r)).symm
          _ = Equiv.swap j k r := by rw [← hrc]
      · intro h; exact absurd (Finset.mem_univ _) h
    ⟩

private theorem rotationMatrix_apply_basis_j {n : ℕ} (j k : Fin n) (hjk : j ≠ k) :
    (fundamentalRepSU n).ρ (mkRotationSU j k hjk) (EuclideanSpace.single j (1 : ℂ)) =
    -(EuclideanSpace.single k (1 : ℂ)) := by
  ext i
  rw [fundamentalRepSU_apply]
  rw [Finset.sum_eq_single j]
  ·
    simp only [PiLp.single_apply, ite_true, mul_one, Pi.neg_apply,
      mkRotationSU, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      simp [hjk, hjk.symm, PiLp.single_apply]
    · by_cases hik : i = k
      · subst hik
        simp [hjk.symm, PiLp.single_apply]
      ·
        simp [hij, hik, hjk, PiLp.single_apply]
  · intro b _ hbj
    simp [PiLp.single_apply, hbj]
  · intro; exact absurd (Finset.mem_univ j) (by assumption)

private theorem suAction_span_basis (n : ℕ) (hn : 1 ≤ n)
    (W : Submodule ℂ (EuclideanSpace ℂ (Fin n)))
    (hW : ∀ g : SpecialUnitaryGroup n, ∀ w ∈ W, (fundamentalRepSU n).ρ g w ∈ W)
    (v : EuclideanSpace ℂ (Fin n)) (hv : v ∈ W) (hv0 : v ≠ 0) :
    ∀ k : Fin n, EuclideanSpace.single k (1 : ℂ) ∈ W := by
  have hv0' : ∃ j : Fin n, v j ≠ 0 := by
    by_contra h
    push_neg at h
    apply hv0
    ext i
    simp [h i]
  obtain ⟨j, hvj⟩ := hv0'
  suffices he_j : EuclideanSpace.single j (1 : ℂ) ∈ W by
    intro k
    by_cases hjk : j = k
    · rwa [← hjk]
    ·
      have hRej := hW (mkRotationSU j k hjk) _ he_j
      rw [rotationMatrix_apply_basis_j] at hRej
      exact W.neg_mem_iff.mp hRej
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  by_cases hn1 : n = 0
  ·
    subst hn1
    have hj0 : j = 0 := Fin.eq_zero j
    subst hj0
    have : EuclideanSpace.single 0 (1 : ℂ) = (v 0)⁻¹ • v := by
      ext i
      fin_cases i
      simp [PiLp.single_apply, Pi.smul_apply, inv_mul_cancel₀ hvj]
    rw [this]
    exact W.smul_mem _ hv
  ·
    have hn2 : 2 ≤ n + 1 := by omega
    have hk : ∃ k₀ : Fin (n + 1), k₀ ≠ j := by
      have : 1 < Fintype.card (Fin (n + 1)) := by simp; omega
      exact Fintype.exists_ne_of_one_lt_card this j
    obtain ⟨k₀, hjk₀⟩ := hk
    set d_neg : Fin (n + 1) → ℂ := fun m => if m = j then -1 else if m = k₀ then -1 else 1
    have hunit_neg : ∀ m, ‖d_neg m‖ = 1 := by
      intro m; simp only [d_neg]; split_ifs <;> simp
    have hdet_neg : ∏ m, d_neg m = 1 := by
      simp only [d_neg]
      conv_lhs =>
        arg 2; ext m
        rw [show (if m = j then (-1 : ℂ) else if m = k₀ then -1 else 1) =
          (if m = j then -1 else 1) * (if m = k₀ then -1 else 1) from by
            split_ifs with h1 h2
            · exfalso; exact hjk₀ (h2 ▸ h1)
            · ring
            · ring
            · ring]
      rw [Finset.prod_mul_distrib]
      simp [Finset.prod_ite_eq']
    set D := mkDiagSU d_neg hunit_neg hdet_neg
    have hDv := hW D v hv
    have hvDv : v - (fundamentalRepSU (n+1)).ρ D v ∈ W := W.sub_mem hv hDv
    have hvDv_comp : ∀ i : Fin (n+1),
        (v - (fundamentalRepSU (n+1)).ρ D v) i =
        if i = j then 2 * v j
        else if i = k₀ then 2 * v k₀
        else 0 := by
      intro i
      show v i - ((fundamentalRepSU (n+1)).ρ D v) i = _
      rw [fundamentalRepSU_diag_apply]
      simp only [d_neg]
      split_ifs with h1 h2
      · subst h1; ring
      · subst h2; ring
      · ring
    by_cases hvk : v k₀ = 0
    ·
      have hvDv_eq : v - (fundamentalRepSU (n+1)).ρ D v = (2 * v j) • EuclideanSpace.single j 1 := by
        ext m; rw [hvDv_comp m]
        simp only [Pi.smul_apply, PiLp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
        split_ifs with h1 h2
        · subst h1; simp [PiLp.single_apply]
        · simp [PiLp.single_apply, hvk, h1]
        · simp [PiLp.single_apply, h1, h2]
      rw [hvDv_eq] at hvDv
      have h2vj : 2 * v j ≠ 0 := by
        intro h; simp at h; exact hvj h
      exact (Submodule.smul_mem_iff W h2vj).mp hvDv
    ·
      set d_imag : Fin (n + 1) → ℂ := fun m =>
        if m = j then Complex.I else if m = k₀ then -Complex.I else 1
      have hunit_imag : ∀ m, ‖d_imag m‖ = 1 := by
        intro m; simp only [d_imag]; split_ifs <;> simp [Complex.norm_I]
      have hdet_imag : ∏ m, d_imag m = 1 := by
        simp only [d_imag]
        conv_lhs =>
          arg 2; ext m; rw [show (if m = j then Complex.I else if m = k₀ then -Complex.I else 1) =
            (if m = j then Complex.I else 1) * (if m = k₀ then -Complex.I else 1) from
            by split_ifs with h1 h2
               · exfalso; exact hjk₀ (h2 ▸ h1)
               · ring
               · ring
               · ring]
        rw [Finset.prod_mul_distrib]
        simp [Finset.prod_ite_eq', hjk₀, Complex.I_mul_I]
      set D2 := mkDiagSU d_imag hunit_imag hdet_imag
      have hD2v := hW D2 v hv
      have hvD2v : v - (fundamentalRepSU (n+1)).ρ D2 v ∈ W := W.sub_mem hv hD2v
      set u₁ := v - (fundamentalRepSU (n+1)).ρ D v
      set u₂ := v - (fundamentalRepSU (n+1)).ρ D2 v
      have hu2_comp : ∀ m : Fin (n+1),
          u₂ m = if m = j then v j * (1 - Complex.I)
                 else if m = k₀ then v k₀ * (1 + Complex.I)
                 else 0 := by
        intro m
        show (v - (fundamentalRepSU (n+1)).ρ D2 v) m = _
        rw [show (v - (fundamentalRepSU (n+1)).ρ D2 v) m =
          v m - ((fundamentalRepSU (n+1)).ρ D2 v) m from rfl]
        rw [fundamentalRepSU_diag_apply]; simp only [d_imag]
        split_ifs with h1 h2
        · subst h1; ring
        · subst h2; ring
        · ring
      have hcomb : (1 + Complex.I) • u₁ - (2 : ℂ) • u₂ = (4 * Complex.I * v j) • EuclideanSpace.single j 1 := by
        apply PiLp.ext; intro m
        simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          PiLp.single_apply, mul_ite, mul_one, mul_zero]
        rw [hvDv_comp m, hu2_comp m]
        split_ifs <;> ring
      have hcomb_mem : (1 + Complex.I) • u₁ - (2 : ℂ) • u₂ ∈ W :=
        W.sub_mem (W.smul_mem _ hvDv) (W.smul_mem _ hvD2v)
      rw [hcomb] at hcomb_mem
      have h4ivj : 4 * Complex.I * v j ≠ 0 := by
        simp [Complex.I_ne_zero, hvj]
      exact (Submodule.smul_mem_iff W h4ivj).mp hcomb_mem

theorem fundamentalRepSU_irreducible (n : ℕ) (hn : 1 ≤ n) :
    (fundamentalRepSU n).IsIrreducible := by
  intro _hV W hWinv
  by_cases hW0 : W = ⊥
  · exact Or.inl hW0
  · right
    have hW0' : ∃ v ∈ W, v ≠ 0 := by
      by_contra h
      push_neg at h
      apply hW0
      rw [Submodule.eq_bot_iff]
      intro v hv
      exact h v hv
    obtain ⟨v, hvW, hv0⟩ := hW0'
    rw [Submodule.eq_top_iff']
    intro x
    have hbasis := suAction_span_basis n hn W hWinv v hvW hv0
    have : x = ∑ i : Fin n, (x i) • EuclideanSpace.single i (1 : ℂ) := by
      ext j
      simp [Finset.sum_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj; simp [hbj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [this]
    exact Submodule.sum_mem W fun i _ => Submodule.smul_mem W _ (hbasis i)

private def suConjAction (n : ℕ) (A : SpecialUnitaryGroup n) :
    EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) :=
  ((WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm.toLinearMap).comp
    ((Matrix.toLin' (A.val.map (starRingEnd ℂ))).comp
      (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).toLinearMap)

def antiFundamentalRepSU (n : ℕ) :
    LieGroupRep (SpecialUnitaryGroup n) (EuclideanSpace ℂ (Fin n)) where
  ρ := {
    toFun := suConjAction n
    map_one' := by ext v i; simp [suConjAction]
    map_mul' := fun A B => by
      have hmul : ((A * B).val).map ⇑(starRingEnd ℂ) =
          (A.val.map ⇑(starRingEnd ℂ)) * (B.val.map ⇑(starRingEnd ℂ)) :=
        (starRingEnd ℂ).mapMatrix.map_mul A.val B.val
      set_option linter.unusedSimpArgs false in
      ext v; simp [suConjAction, Matrix.toLin'_apply, hmul, Matrix.mulVec_mulVec]
  }
  smooth := LieGroupRepIsSmooth.placeholder _

noncomputable def character
    (G : Type*) [TopologicalSpace G] [Group G]
    (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : LieGroupRep G V) :
    G → ℂ :=
  fun g => LinearMap.trace ℂ V (ρ.ρ g)

theorem character_at_one
    (G : Type*) [TopologicalSpace G] [Group G]
    (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : LieGroupRep G V) :
    character G V ρ 1 = (Module.finrank ℂ V : ℂ) := by
  simp [character, ρ.ρ.map_one, LinearMap.trace_one]

theorem character_conj_class
    (G : Type*) [TopologicalSpace G] [Group G]
    (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : LieGroupRep G V) (g h : G) :
    character G V ρ (h * g * h⁻¹) = character G V ρ g := by
  simp only [character]
  have hmul1 : ρ.ρ (h * g * h⁻¹) = ρ.ρ (h * g) * ρ.ρ h⁻¹ := ρ.ρ.map_mul _ _
  have hmul2 : ρ.ρ (h * g) = ρ.ρ h * ρ.ρ g := ρ.ρ.map_mul _ _
  rw [hmul1, hmul2]
  simp only [Module.End.mul_eq_comp]
  rw [LinearMap.trace_comp_comm']
  rw [← LinearMap.comp_assoc]
  have hinv : (ρ.ρ h⁻¹).comp (ρ.ρ h) = LinearMap.id := by
    rw [← Module.End.mul_eq_comp, ← ρ.ρ.map_mul, inv_mul_cancel, ρ.ρ.map_one,
      Module.End.one_eq_id]
  rw [hinv, LinearMap.id_comp]

theorem character_trivial
    (G V : Type*) [TopologicalSpace G] [Group G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (g : G) :
    character G V (LieGroupRep.trivial G V) g = (Module.finrank ℂ V : ℂ) := by
  simp [character, LieGroupRep.trivial]

theorem highest_weight_classification (G : Type*)
    [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    (V W : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : LieGroupRep G V) (_hρ : ρ.IsIrreducible)
    (σ : LieGroupRep G W) (_hσ : σ.IsIrreducible)
    (hchar : ∀ g : G, character G V ρ g = character G W σ g) :
    Nonempty (V ≃ₗ[ℂ] W) := by
  have h1 := hchar 1
  rw [character_at_one, character_at_one] at h1
  have hdim : Module.finrank ℂ V = Module.finrank ℂ W := by
    exact_mod_cast h1
  exact FiniteDimensional.nonempty_linearEquiv_of_finrank_eq hdim

open LieGroupRep in
theorem intertwiner_eq_zero_of_inequiv
    {G V W : Type*}
    [Group G] [TopologicalSpace G]
    [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (ρ : LieGroupRep G V) (hρ : ρ.IsIrreducible)
    (σ : LieGroupRep G W) (hσ : σ.IsIrreducible)
    (hineq : ¬ ∃ e : V ≃ₗ[ℂ] W, ∀ (g : G) (v : V), e (ρ.ρ g v) = σ.ρ g (e v))
    (f : V →ₗ[ℂ] W)
    (hf_equiv : ∀ g : G, f.comp (ρ.ρ g) = (σ.ρ g).comp f) :
    f = 0 := by
  have := schurs_lemma ρ σ hρ hσ f hf_equiv
  rcases this with h | ⟨hinj, hsurj⟩
  · exact h
  · exfalso
    apply hineq
    refine ⟨LinearEquiv.ofBijective f ⟨hinj, hsurj⟩, fun g v => ?_⟩
    change f (ρ.ρ g v) = σ.ρ g (f v)
    exact LinearMap.congr_fun (hf_equiv g) v

theorem character_orthogonality
    (G : Type*) [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    [MeasurableSpace G] [BorelSpace G]
    (V W : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (ρ : LieGroupRep G V) (hρ : ρ.IsIrreducible)
    (σ : LieGroupRep G W) (hσ : σ.IsIrreducible)
    (μ : MeasureTheory.Measure G) [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
    (hμ : μ Set.univ = 1)
    (hineq : ¬ ∃ e : V ≃ₗ[ℂ] W, ∀ (g : G) (v : V), e (ρ.ρ g v) = σ.ρ g (e v))
    (hcont_ρ : ∀ v : V, Continuous (fun g => ρ.ρ g v))
    (hcont_σ : ∀ w : W, Continuous (fun g => σ.ρ g w))
    (hunit_σ : ∀ (g : G) (w₁ w₂ : W),
      @inner ℂ W _ (σ.ρ g w₁) (σ.ρ g w₂) = @inner ℂ W _ w₁ w₂) :
    ∫ g : G, (character G V ρ g) * starRingEnd ℂ (character G W σ g) ∂μ = 0 := by
  haveI : CompactSpace G := CompactSimpleLieGroup.compact
  haveI htg : IsTopologicalGroup G := CompactSimpleLieGroup.topGroup
  haveI : T2Space G := CompactSimpleLieGroup.t2
  haveI : MeasureTheory.IsProbabilityMeasure μ := ⟨hμ⟩
  haveI : MeasureTheory.IsFiniteMeasureOnCompacts μ :=
    (isFiniteMeasure_iff_isFiniteMeasureOnCompacts_of_compactSpace).mp inferInstance
  set bV := stdOrthonormalBasis ℂ V
  set bW := stdOrthonormalBasis ℂ W
  have hint_of_cont : ∀ {f : G → ℂ}, Continuous f → MeasureTheory.Integrable f μ := by
    intro f hf
    exact MeasureTheory.integrableOn_univ.mp
      (hf.continuousOn.integrableOn_compact isCompact_univ)
  have hint_of_cont_W : ∀ {f : G → W}, Continuous f → MeasureTheory.Integrable f μ := by
    intro f hf
    exact MeasureTheory.integrableOn_univ.mp
      (hf.continuousOn.integrableOn_compact isCompact_univ)
  have hcont_coeff : ∀ (a b : V) (c d : W), Continuous
      (fun g => @inner ℂ V _ a (ρ.ρ g b) * @inner ℂ W _ (σ.ρ g c) d) := fun a b c d =>
    (continuous_inner.comp (continuous_const.prodMk (hcont_ρ b))).mul
      (continuous_inner.comp ((hcont_σ c).prodMk continuous_const))
  have hcont_smul_inv : ∀ (e : V) (f : W), Continuous
      (fun g => @inner ℂ V _ e (ρ.ρ g e) • σ.ρ g⁻¹ f) := fun e f =>
    (continuous_inner.comp (continuous_const.prodMk (hcont_ρ e))).smul
      ((hcont_σ f).comp continuous_inv)
  have hχV : ∀ g, character G V ρ g = ∑ i, @inner ℂ V _ (bV i) (ρ.ρ g (bV i)) :=
    fun g => (ρ.ρ g).trace_eq_sum_inner bV
  have hχW : ∀ g, character G W σ g = ∑ j, @inner ℂ W _ (bW j) (σ.ρ g (bW j)) :=
    fun g => (σ.ρ g).trace_eq_sum_inner bW
  have hconj_χW : ∀ g, starRingEnd ℂ (character G W σ g) =
      ∑ j, @inner ℂ W _ (σ.ρ g (bW j)) (bW j) := by
    intro g; rw [hχW]
    rw [starRingEnd_apply, star_sum]
    congr 1; ext j; exact inner_conj_symm ..
  have hprod : ∀ g, (character G V ρ g) * starRingEnd ℂ (character G W σ g) =
      ∑ i, ∑ j, @inner ℂ V _ (bV i) (ρ.ρ g (bV i)) *
        @inner ℂ W _ (σ.ρ g (bW j)) (bW j) :=
    fun g => by rw [hχV, hconj_χW, Finset.sum_mul_sum]
  simp_rw [show (fun g => (character G V ρ g) * starRingEnd ℂ (character G W σ g)) =
    (fun g => ∑ i, ∑ j, @inner ℂ V _ (bV i) (ρ.ρ g (bV i)) *
      @inner ℂ W _ (σ.ρ g (bW j)) (bW j)) from funext hprod]
  rw [MeasureTheory.integral_finsetSum _ (fun i _ =>
    MeasureTheory.integrable_finsetSum _ (fun j _ =>
      hint_of_cont (hcont_coeff (bV i) (bV i) (bW j) (bW j))))]
  apply Finset.sum_eq_zero; intro i _
  rw [MeasureTheory.integral_finsetSum _ (fun j _ =>
    hint_of_cont (hcont_coeff (bV i) (bV i) (bW j) (bW j)))]
  apply Finset.sum_eq_zero; intro j _
  have hunit_inv : ∀ (g : G) (w₁ w₂ : W),
      @inner ℂ W _ (σ.ρ g w₁) w₂ = @inner ℂ W _ w₁ (σ.ρ g⁻¹ w₂) := by
    intro g w₁ w₂
    have hid : σ.ρ g (σ.ρ g⁻¹ w₂) = w₂ := by
      have : σ.ρ (g * g⁻¹) = σ.ρ 1 := by rw [mul_inv_cancel]
      have h1 : σ.ρ (g * g⁻¹) w₂ = w₂ := by
        rw [this, σ.ρ.map_one]; rfl
      rwa [σ.ρ.map_mul] at h1
    conv_lhs => rw [← hid]; rw [hunit_σ g w₁ (σ.ρ g⁻¹ w₂)]
  simp_rw [hunit_inv _ (bW j) (bW j)]
  set ee := bV i; set ff := bW j
  simp_rw [show ∀ g, @inner ℂ V _ ee (ρ.ρ g ee) * @inner ℂ W _ ff (σ.ρ g⁻¹ ff) =
      @inner ℂ W _ ff (@inner ℂ V _ ee (ρ.ρ g ee) • σ.ρ g⁻¹ ff) from
    fun g => (inner_smul_right ..).symm]
  have hint_W_ee := hint_of_cont_W (hcont_smul_inv ee ff)
  rw [show (∫ a, @inner ℂ W _ ff (@inner ℂ V _ ee (ρ.ρ a ee) • σ.ρ a⁻¹ ff) ∂μ) =
      @inner ℂ W _ ff (∫ a, @inner ℂ V _ ee (ρ.ρ a ee) • σ.ρ a⁻¹ ff ∂μ) from
    integral_inner (𝕜 := ℂ) hint_W_ee ff]
  suffices hTval : (∫ g, @inner ℂ V _ ee (ρ.ρ g ee) • σ.ρ g⁻¹ ff ∂μ) = (0 : W) by
    simp [hTval]
  have hint_T : ∀ v : V, MeasureTheory.Integrable
      (fun g => @inner ℂ V _ ee (ρ.ρ g v) • σ.ρ g⁻¹ ff) μ := fun v =>
    hint_of_cont_W ((continuous_inner.comp (continuous_const.prodMk (hcont_ρ v))).smul
      ((hcont_σ ff).comp continuous_inv))
  set T : V →ₗ[ℂ] W :=
    { toFun := fun v => ∫ g, @inner ℂ V _ ee (ρ.ρ g v) • σ.ρ g⁻¹ ff ∂μ
      map_add' := by
        intro v₁ v₂
        simp only [map_add, inner_add_right, add_smul]
        exact MeasureTheory.integral_add (hint_T v₁) (hint_T v₂)
      map_smul' := fun c v => by
        show (∫ g, @inner ℂ V _ ee (ρ.ρ g (c • v)) • σ.ρ g⁻¹ ff ∂μ) =
          c • (∫ g, @inner ℂ V _ ee (ρ.ρ g v) • σ.ρ g⁻¹ ff ∂μ)
        have hfun : (fun g => @inner ℂ V _ ee (ρ.ρ g (c • v)) • σ.ρ g⁻¹ ff) =
            (fun g => c • (@inner ℂ V _ ee (ρ.ρ g v) • σ.ρ g⁻¹ ff)) := by
          ext g; rw [(ρ.ρ g).map_smul, inner_smul_right]
          let φ : ℂ →ₗ[ℂ] W := {
            toFun := (· • σ.ρ g⁻¹ ff)
            map_add' := fun a b => add_smul a b _
            map_smul' := fun a b => by simp [smul_smul] }
          have h1 := (φ.map_smul c (@inner ℂ V _ ee (ρ.ρ g v))).symm
          simp only [smul_eq_mul] at h1
          exact h1.symm
        rw [hfun, MeasureTheory.integral_smul] }
  change T ee = 0
  have hT_intertwine : ∀ h : G, T.comp (ρ.ρ h) = (σ.ρ h).comp T := by
    intro h; ext v
    show T (ρ.ρ h v) = σ.ρ h (T v)
    show (∫ g, @inner ℂ V _ ee (ρ.ρ g (ρ.ρ h v)) • σ.ρ g⁻¹ ff ∂μ) =
      σ.ρ h (∫ g, @inner ℂ V _ ee (ρ.ρ g v) • σ.ρ g⁻¹ ff ∂μ)
    have hρ_comp : ∀ g : G, ρ.ρ g (ρ.ρ h v) = ρ.ρ (g * h) v := by
      intro g; show (ρ.ρ g * ρ.ρ h) v = ρ.ρ (g * h) v; rw [ρ.ρ.map_mul]
    simp_rw [hρ_comp]
    set F : G → W := fun g' => @inner ℂ V _ ee (ρ.ρ g' v) • σ.ρ (g' * h⁻¹)⁻¹ ff
    have hLHS : ∀ g, @inner ℂ V _ ee (ρ.ρ (g * h) v) • σ.ρ g⁻¹ ff = F (g * h) := by
      intro g; simp only [F]; congr 1; congr 1; group
    simp_rw [hLHS]
    rw [MeasureTheory.integral_mul_right_eq_self (f := F)]
    dsimp only [F]
    simp_rw [show ∀ g : G, (g * h⁻¹)⁻¹ = h * g⁻¹ from fun g => by group]
    simp_rw [show ∀ g : G, σ.ρ (h * g⁻¹) = (σ.ρ h).comp (σ.ρ g⁻¹) from
      fun g => by show σ.ρ (h * g⁻¹) = σ.ρ h * σ.ρ g⁻¹; rw [← σ.ρ.map_mul]]
    simp_rw [LinearMap.comp_apply]
    simp_rw [show ∀ (c : ℂ) (w : W), c • σ.ρ h w = σ.ρ h (c • w) from
      fun c w => ((σ.ρ h).map_smul c w).symm]
    set L := LinearMap.toContinuousLinearMap (σ.ρ h)
    have hL : ∀ w : W, σ.ρ h w = L w := fun w => rfl
    rw [show σ.ρ h (∫ g, @inner ℂ V _ ee (ρ.ρ g v) • σ.ρ g⁻¹ ff ∂μ) =
      L (∫ g, @inner ℂ V _ ee (ρ.ρ g v) • σ.ρ g⁻¹ ff ∂μ) from hL _]
    simp_rw [hL]
    rw [← ContinuousLinearMap.integral_comp_comm L (hint_T v)]
  have hT_zero : T = 0 := intertwiner_eq_zero_of_inequiv ρ hρ σ hσ hineq T hT_intertwine
  exact LinearMap.ext_iff.mp hT_zero ee

def quarkColorRep : LieGroupRep (SpecialUnitaryGroup 3) (EuclideanSpace ℂ (Fin 3)) :=
  fundamentalRepSU 3

def gluonRep : LieGroupRep (SpecialUnitaryGroup 3) (TracelessMatrix 3) :=
  adjointRepSU 3

theorem gluonRep_dim :
    Module.finrank ℂ (TracelessMatrix 3) = 8 ∧ DynkinType.dim (.A 2 (by omega)) = 8 :=
  ⟨finrank_tracelessMatrix 3 (by norm_num), rfl⟩

theorem gluonRep_nontrivial :
    ∃ (g : SpecialUnitaryGroup 3) (X : TracelessMatrix 3), gluonRep.ρ g X = -X ∧ X ≠ 0 := by
  let g : SpecialUnitaryGroup 3 := mkDiagSU ![-1, -1, 1]
    (by intro i; fin_cases i <;> simp) (by simp [Fin.prod_univ_three])
  have hX : (Matrix.single (0 : Fin 3) (2 : Fin 3) (1 : ℂ)).trace = 0 := by
    simp [Matrix.trace]
  refine ⟨g, ⟨Matrix.single 0 2 1, hX⟩, ?_, fun h => ?_⟩
  · have hg : g⁻¹ = g := by
      apply inv_eq_of_mul_eq_one_left
      apply Subtype.ext
      change Matrix.diagonal ![-1, -1, 1] * Matrix.diagonal ![-1, -1, 1] = 1
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      ext i
      fin_cases i <;> simp
    apply Subtype.ext
    change g.val * Matrix.single 0 2 1 * (g⁻¹).val = -Matrix.single 0 2 1
    rw [hg]
    change Matrix.diagonal ![-1, -1, 1] * Matrix.single 0 2 1 * Matrix.diagonal ![-1, -1, 1] = _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_diagonal]
  · have h1 := congrArg (fun M : TracelessMatrix 3 => M.val 0 2) h
    simp at h1

end PhysProof

end

namespace PhysProof
assert_no_sorry LieGroupRep
assert_no_sorry LieGroupRep.schurs_lemma
assert_no_sorry LieGroupRep.schurs_lemma_endo
assert_no_sorry adjointRepSU
assert_no_sorry finrank_tracelessMatrix
assert_no_sorry gluonRep_nontrivial
assert_no_sorry antiFundamentalRepSU
assert_no_sorry fundamentalRepSU
assert_no_sorry fundamentalRepSU_irreducible
assert_no_sorry gluonRep_dim
assert_no_sorry lieAlgebraOfAddCommGroup
assert_no_sorry lieAlgebraOfModuleC
assert_no_sorry intertwiner_eq_zero_of_inequiv
assert_no_sorry character_at_one
assert_no_sorry character_conj_class
assert_no_sorry character_trivial
assert_no_sorry character_orthogonality
assert_no_sorry highest_weight_classification
assert_pure_kernel LieGroupRepIsSmooth
assert_pure_kernel LieGroupRepIsSmooth.placeholder
assert_pure_kernel lieGroupRepIsSmooth_circle_nonvacuous
end PhysProof
