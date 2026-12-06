/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (see LICENSES/Apache-2.0.txt).
Ported from google-deepmind/formal-papers at commit 642cfe616ff9cac7357068d0bb3f4043ef4a7be6
(PaperLib/AlgebraicTopology/Sphere/HopfHomotopy.lean).
Modifications: rewrote `PaperLib.*` / `Papers.*` imports to `PhysProof.ThirdParty.DeepMind.*`
(retained Lean 4.36 `module` headers verbatim).
-/

module

public import PhysProof.ThirdParty.DeepMind.PaperLib.AlgebraicTopology.Sphere.ProjectiveLine
public import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Exact
public import TauCeti.Topology.QuaternionicProjectiveSpace.Hopf.Exact

import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Absolute

/-! Higher Homotopy Groups of Spheres and Homological Invisibility via Hopf Fibrations — Combining the explicit projective-line homeomorphisms $\mathbb{CP}^1 \simeq_t S^2$ and. -/

public section

noncomputable section

open CategoryTheory Limits Metric Module Set Topology
open scoped Quaternion RightActions Topology.Homotopy

namespace TauCeti

section ComplexHopfHomotopy

variable {N : Type*}

theorem bijective_homotopyGroupMap_classicalHopfMap [Finite N] [Nontrivial N]
    (v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    Function.Bijective (HomotopyGroup.map (N := Option N) (x := v) classicalHopfMap rfl) := by
  have hcomp : classicalHopfMap =
      (⟨ComplexProjectiveSpace.hopfHomeomorphSphere2,
          ComplexProjectiveSpace.hopfHomeomorphSphere2.continuous⟩ : C(_, _)).comp
        ⟨ComplexProjectiveSpace.mk 1, ComplexProjectiveSpace.continuous_mk 1⟩ :=
    ContinuousMap.ext fun w ↦ (ComplexProjectiveSpace.hopfHomeomorphSphere2_mk w).symm
  have hmap : HomotopyGroup.map (N := Option N) (x := v) classicalHopfMap rfl =
      HomotopyGroup.homeomorphEquivOfEq (N := Option N)
          ComplexProjectiveSpace.hopfHomeomorphSphere2
          (ComplexProjectiveSpace.hopfHomeomorphSphere2_mk v) ∘
        HomotopyGroup.map (N := Option N) (x := v)
          ⟨ComplexProjectiveSpace.mk 1, ComplexProjectiveSpace.continuous_mk 1⟩ rfl := by
    funext a
    rw [Function.comp_apply, HomotopyGroup.homeomorphEquivOfEq_apply, HomotopyGroup.map_comp_apply]
    exact HomotopyGroup.map_congr hcomp rfl _ a
  rw [hmap]
  exact (Equiv.bijective _).comp (ComplexProjectiveSpace.bijective_homotopyGroupMap_mk v)

def classicalHopfHomotopyGroupMulEquiv [Finite N] [Nontrivial N] [DecidableEq N]
    (v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    HomotopyGroup (Option N) (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) v ≃*
      HomotopyGroup (Option N) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (classicalHopfMap v) :=
  (ComplexProjectiveSpace.hopfHomotopyGroupMulEquiv v).trans
    (HomotopyGroup.homeomorphMulEquivOfEq ComplexProjectiveSpace.hopfHomeomorphSphere2
      (ComplexProjectiveSpace.hopfHomeomorphSphere2_mk v))

theorem classicalHopfHomotopyGroupMulEquiv_def [Finite N] [Nontrivial N] [DecidableEq N]
    (v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    classicalHopfHomotopyGroupMulEquiv (N := N) v =
      (ComplexProjectiveSpace.hopfHomotopyGroupMulEquiv v).trans
        (HomotopyGroup.homeomorphMulEquivOfEq ComplexProjectiveSpace.hopfHomeomorphSphere2
          (ComplexProjectiveSpace.hopfHomeomorphSphere2_mk v)) := by rfl

@[simp, grind =]
theorem classicalHopfHomotopyGroupMulEquiv_apply [Finite N] [Nontrivial N] [DecidableEq N]
    (v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)
    (a : HomotopyGroup (Option N) (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) v) :
    classicalHopfHomotopyGroupMulEquiv v a = HomotopyGroup.map classicalHopfMap rfl a := by
  simp only [classicalHopfHomotopyGroupMulEquiv_def, MulEquiv.trans_apply,
    ComplexProjectiveSpace.hopfHomotopyGroupMulEquiv_apply,
    HomotopyGroup.homeomorphMulEquivOfEq_apply, HomotopyGroup.map_comp_apply]
  exact HomotopyGroup.map_congr
    (ContinuousMap.ext fun w ↦ ComplexProjectiveSpace.hopfHomeomorphSphere2_mk w) _ rfl a

def classicalHopfPiMulEquiv (m : ℕ) (v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    π_ (m + 3) (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) v ≃*
      π_ (m + 3) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (classicalHopfMap v) :=
  (HomotopyGroup.congrMulEquiv (finSuccEquiv (m + 2))).trans
    ((classicalHopfHomotopyGroupMulEquiv (N := Fin (m + 2)) v).trans
      (HomotopyGroup.congrMulEquiv (finSuccEquiv (m + 2))).symm)

theorem classicalHopfPiMulEquiv_def (m : ℕ) (v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    classicalHopfPiMulEquiv m v =
      (HomotopyGroup.congrMulEquiv (finSuccEquiv (m + 2))).trans
        ((classicalHopfHomotopyGroupMulEquiv (N := Fin (m + 2)) v).trans
          (HomotopyGroup.congrMulEquiv (finSuccEquiv (m + 2))).symm) := by rfl

@[simp, grind =]
theorem classicalHopfPiMulEquiv_apply (m : ℕ) (v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)
    (a : π_ (m + 3) (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) v) :
    classicalHopfPiMulEquiv m v a = HomotopyGroup.map classicalHopfMap rfl a := by
  simp only [classicalHopfPiMulEquiv_def, MulEquiv.trans_apply,
    classicalHopfHomotopyGroupMulEquiv_apply, HomotopyGroup.congrMulEquiv_apply,
    HomotopyGroup.congrMulEquiv_symm_apply, HomotopyGroup.map_congrEquiv,
    Equiv.symm_apply_apply]

def euclideanFin4EquivComplexFin2 :
    EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 2) where
  toFun x := !₂[(x.ofLp 0 : ℂ) + (x.ofLp 1 : ℂ) * Complex.I,
    (x.ofLp 2 : ℂ) + (x.ofLp 3 : ℂ) * Complex.I]
  invFun v := !₂[(v.ofLp 0).re, (v.ofLp 0).im, (v.ofLp 1).re, (v.ofLp 1).im]
  map_add' x y := by
    ext i; fin_cases i <;> dsimp <;> simp only [Complex.ofReal_add] <;> ring
  map_smul' r x := by
    ext i; fin_cases i <;> dsimp <;> simp only [Complex.ofReal_mul] <;> ring
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp [Complex.re_add_im]
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, PiLp.norm_sq_eq_of_L2]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Real.norm_eq_abs, sq_abs]
    have h0 : ‖((x.ofLp 0 : ℂ) + (x.ofLp 1 : ℂ) * Complex.I)‖ ^ 2 =
        (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
    have h1 : ‖((x.ofLp 2 : ℂ) + (x.ofLp 3 : ℂ) * Complex.I)‖ ^ 2 =
        (x.ofLp 2) ^ 2 + (x.ofLp 3) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
    change ‖((x.ofLp 0 : ℂ) + (x.ofLp 1 : ℂ) * Complex.I)‖ ^ 2 +
        ‖((x.ofLp 2 : ℂ) + (x.ofLp 3 : ℂ) * Complex.I)‖ ^ 2 =
      (x.ofLp 0) ^ 2 + ((x.ofLp 1) ^ 2 + ((x.ofLp 2) ^ 2 + (x.ofLp 3) ^ 2))
    linarith

theorem euclideanFin4EquivComplexFin2_def (x : EuclideanSpace ℝ (Fin 4)) :
    euclideanFin4EquivComplexFin2 x =
      !₂[(x 0 : ℂ) + (x 1 : ℂ) * Complex.I, (x 2 : ℂ) + (x 3 : ℂ) * Complex.I] := by rfl

@[simp, grind =]
theorem euclideanFin4EquivComplexFin2_apply_zero (x : EuclideanSpace ℝ (Fin 4)) :
    euclideanFin4EquivComplexFin2 x 0 = (x 0 : ℂ) + (x 1 : ℂ) * Complex.I := by rfl

@[simp, grind =]
theorem euclideanFin4EquivComplexFin2_apply_one (x : EuclideanSpace ℝ (Fin 4)) :
    euclideanFin4EquivComplexFin2 x 1 = (x 2 : ℂ) + (x 3 : ℂ) * Complex.I := by rfl

@[simp, grind =]
theorem euclideanFin4EquivComplexFin2_symm_apply_zero (v : EuclideanSpace ℂ (Fin 2)) :
    euclideanFin4EquivComplexFin2.symm v 0 = (v 0).re := by rfl

@[simp, grind =]
theorem euclideanFin4EquivComplexFin2_symm_apply_one (v : EuclideanSpace ℂ (Fin 2)) :
    euclideanFin4EquivComplexFin2.symm v 1 = (v 0).im := by rfl

@[simp, grind =]
theorem euclideanFin4EquivComplexFin2_symm_apply_two (v : EuclideanSpace ℂ (Fin 2)) :
    euclideanFin4EquivComplexFin2.symm v 2 = (v 1).re := by rfl

@[simp, grind =]
theorem euclideanFin4EquivComplexFin2_symm_apply_three (v : EuclideanSpace ℂ (Fin 2)) :
    euclideanFin4EquivComplexFin2.symm v 3 = (v 1).im := by rfl

@[expose] def euclideanHopfMap :
    C(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  classicalHopfMap.comp
    ⟨euclideanFin4EquivComplexFin2.unitSphereIsometryEquiv.toHomeomorph,
      euclideanFin4EquivComplexFin2.unitSphereIsometryEquiv.toHomeomorph.continuous⟩

theorem euclideanHopfMap_def :
    euclideanHopfMap =
      classicalHopfMap.comp
        ⟨euclideanFin4EquivComplexFin2.unitSphereIsometryEquiv.toHomeomorph,
          euclideanFin4EquivComplexFin2.unitSphereIsometryEquiv.toHomeomorph.continuous⟩ := by rfl

@[simp, grind =]
theorem euclideanHopfMap_apply (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    euclideanHopfMap x =
      classicalHopfMap (euclideanFin4EquivComplexFin2.unitSphereIsometryEquiv x) := by rfl

def sphere3ToSphere2PiMulEquiv (m : ℕ) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    π_ (m + 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) x ≃*
      π_ (m + 3) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (euclideanHopfMap x) :=
  (HomotopyGroup.homeomorphMulEquiv
      euclideanFin4EquivComplexFin2.unitSphereIsometryEquiv.toHomeomorph x).trans
    (classicalHopfPiMulEquiv m (euclideanFin4EquivComplexFin2.unitSphereIsometryEquiv x))

theorem sphere3ToSphere2PiMulEquiv_def (m : ℕ) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphere3ToSphere2PiMulEquiv m x =
      (HomotopyGroup.homeomorphMulEquiv
          euclideanFin4EquivComplexFin2.unitSphereIsometryEquiv.toHomeomorph x).trans
        (classicalHopfPiMulEquiv m
          (euclideanFin4EquivComplexFin2.unitSphereIsometryEquiv x)) := by rfl

@[simp, grind =]
theorem sphere3ToSphere2PiMulEquiv_apply (m : ℕ) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (a : π_ (m + 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) x) :
    sphere3ToSphere2PiMulEquiv m x a = HomotopyGroup.map euclideanHopfMap rfl a := by
  rw [sphere3ToSphere2PiMulEquiv_def]
  erw [MulEquiv.trans_apply, HomotopyGroup.homeomorphMulEquiv_apply,
    classicalHopfPiMulEquiv_apply, HomotopyGroup.map_comp_apply]
  rfl

def sphereFundamentalClass (n : ℕ) :
    π_ (n + 1) (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) (sphereNorthPole (n + 1)) :=
  ⟦sphereGenLoop (n + 1)⟧

theorem sphereFundamentalClass_def (n : ℕ) :
    sphereFundamentalClass n = ⟦sphereGenLoop (n + 1)⟧ := by rfl

theorem zpowers_sphereFundamentalClass (n : ℕ) :
    Subgroup.zpowers (sphereFundamentalClass (n + 1)) = ⊤ := by
  have hS (k : ℕ) (hk : k < n + 2) :
      Subsingleton (HomotopyGroup (Fin k)
        (sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1) (sphereNorthPole (n + 2))) :=
    subsingleton_homotopyGroup_sphere_of_lt (n := n + 2) (by simp) (by simpa using hk) _
  let e_hur := HomotopyGroup.hurewiczAddEquiv hS
  let e_gen := (asIso (GenLoop.hurewicz (ModuleCat.of ℤ ℤ)
    (sphereGenLoop (n + 2)))).toLinearEquiv.toAddEquiv
  let g₀ : HomotopyGroup (Fin (n + 2))
      (sphere (0 : EuclideanSpace ℝ (Fin (n + 3))) 1) (sphereNorthPole (n + 2)) :=
    ⟦sphereGenLoop (n + 2)⟧
  have hg : e_hur (Additive.ofMul g₀) = e_gen (1 : ℤ) := by
    rw [HomotopyGroup.hurewiczAddEquiv_apply, HomotopyGroup.hurewiczHom_apply, toMul_ofMul,
      HomotopyGroup.hurewicz_mk]
    rfl
  refine eq_top_iff.2 fun a _ ↦ ?_
  let a' : HomotopyGroup (Fin (n + 2)) _ _ := a
  let m : ℤ := e_gen.symm (e_hur (Additive.ofMul a'))
  refine Subgroup.mem_zpowers_iff.2 ⟨m, ?_⟩
  change g₀ ^ m = a'
  apply Additive.ofMul.injective
  apply e_hur.injective
  rw [ofMul_zpow, map_zsmul, hg, ← map_zsmul, zsmul_one]
  exact e_gen.apply_symm_apply _

def euclideanHopfClass :
    π_ 3 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (euclideanHopfMap (sphereNorthPole 3)) :=
  ⟦(GenLoop.sphereEquiv 3 _ _).symm ⟨euclideanHopfMap, rfl⟩⟧

theorem euclideanHopfClass_def :
    euclideanHopfClass =
      ⟦(GenLoop.sphereEquiv 3 _ _).symm ⟨euclideanHopfMap, rfl⟩⟧ := by rfl

@[simp, grind =]
theorem map_euclideanHopfMap_sphereFundamentalClass :
    HomotopyGroup.map euclideanHopfMap rfl (sphereFundamentalClass 2) = euclideanHopfClass := by
  rw [sphereFundamentalClass_def, HomotopyGroup.map_mk, euclideanHopfClass_def]
  congr 1; ext z; simp

theorem sphere3ToSphere2PiMulEquiv_sphereFundamentalClass :
    sphere3ToSphere2PiMulEquiv 0 (sphereNorthPole 3) (sphereFundamentalClass 2) =
      euclideanHopfClass := by
  rw [sphere3ToSphere2PiMulEquiv_apply, map_euclideanHopfMap_sphereFundamentalClass]

theorem zpowers_euclideanHopfClass : Subgroup.zpowers euclideanHopfClass = ⊤ := by
  refine eq_top_iff.2 fun b _ ↦ ?_
  let e := sphere3ToSphere2PiMulEquiv 0 (sphereNorthPole 3)
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1
    (eq_top_iff.1 (zpowers_sphereFundamentalClass 1) (Subgroup.mem_top (e.symm b)))
  refine Subgroup.mem_zpowers_iff.2 ⟨m, ?_⟩
  rw [← sphere3ToSphere2PiMulEquiv_sphereFundamentalClass, ← map_zpow, hm, e.apply_symm_apply]

theorem zpowers_map_classicalHopfMap_eq_top_iff
    (v : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)
    (g : π_ 3 (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) v) :
    Subgroup.zpowers (HomotopyGroup.map classicalHopfMap rfl g) = ⊤ ↔
      Subgroup.zpowers g = ⊤ := by
  rw [← classicalHopfPiMulEquiv_apply 0 v g]
  let e := classicalHopfPiMulEquiv 0 v
  refine ⟨fun h ↦ eq_top_iff.2 fun a _ ↦ ?_, fun h ↦ eq_top_iff.2 fun b _ ↦ ?_⟩
  · obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (eq_top_iff.1 h (Subgroup.mem_top (e a)))
    exact Subgroup.mem_zpowers_iff.2 ⟨m, e.injective ((map_zpow e g m).trans hm)⟩
  · obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (eq_top_iff.1 h (Subgroup.mem_top (e.symm b)))
    exact Subgroup.mem_zpowers_iff.2 ⟨m, by rw [← map_zpow, hm, e.apply_symm_apply]⟩

def euclideanHopfSection (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  euclideanFin4EquivComplexFin2.unitSphereIsometryEquiv.symm (complexHopfSection x)

theorem euclideanHopfSection_def (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    euclideanHopfSection x =
      euclideanFin4EquivComplexFin2.unitSphereIsometryEquiv.symm (complexHopfSection x) := by rfl

@[simp, grind =]
theorem unitSphereIsometryEquiv_euclideanHopfSection (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    euclideanFin4EquivComplexFin2.unitSphereIsometryEquiv (euclideanHopfSection x) =
      complexHopfSection x := by
  rw [euclideanHopfSection_def, IsometryEquiv.apply_symm_apply]

theorem euclideanHopfMap_euclideanHopfSection (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    euclideanHopfMap (euclideanHopfSection x) = x := by
  rw [euclideanHopfMap_apply, unitSphereIsometryEquiv_euclideanHopfSection,
    classicalHopfMap_complexHopfSection]

def piThreeSphereTwoAddEquiv (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Additive (π_ 3 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x) ≃+ ℤ :=
  ((HomotopyGroup.homeomorphMulEquivOfEq (Homeomorph.refl _)
      (euclideanHopfMap_euclideanHopfSection x).symm).trans
    (sphere3ToSphere2PiMulEquiv 0 (euclideanHopfSection x)).symm).toAdditive.trans
    (homotopyGroupSphereAddEquiv (n := 1) (EuclideanSpace.basisFun (Fin 4) ℝ)
      (euclideanHopfSection x))

theorem piThreeSphereTwoAddEquiv_def (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    piThreeSphereTwoAddEquiv x =
      ((HomotopyGroup.homeomorphMulEquivOfEq (Homeomorph.refl _)
          (euclideanHopfMap_euclideanHopfSection x).symm).trans
        (sphere3ToSphere2PiMulEquiv 0 (euclideanHopfSection x)).symm).toAdditive.trans
        (homotopyGroupSphereAddEquiv (n := 1) (EuclideanSpace.basisFun (Fin 4) ℝ)
          (euclideanHopfSection x)) := by rfl

theorem isUnit_piThreeSphereTwoAddEquiv_euclideanHopfClass :
    IsUnit (piThreeSphereTwoAddEquiv (euclideanHopfMap (sphereNorthPole 3))
      (Additive.ofMul euclideanHopfClass)) := by
  let e := piThreeSphereTwoAddEquiv (euclideanHopfMap (sphereNorthPole 3))
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1
    (eq_top_iff.1 zpowers_euclideanHopfClass (Subgroup.mem_top (e.symm 1).toMul))
  have h1 : e (Additive.ofMul euclideanHopfClass) * m = 1 := by
    calc e (Additive.ofMul euclideanHopfClass) * m
        = m * e (Additive.ofMul euclideanHopfClass) := mul_comm _ _
      _ = e (Additive.ofMul (euclideanHopfClass ^ m)) := by
            rw [ofMul_zpow, map_zsmul, smul_eq_mul]
      _ = e (Additive.ofMul (e.symm 1).toMul) := by rw [hm]
      _ = 1 := by rw [ofMul_toMul, e.apply_symm_apply]
  exact ⟨Units.mkOfMulEqOne _ m h1, rfl⟩

theorem infinite_pi_three_sphere_of_finrank_eq_three {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hE : finrank ℝ E = 3) (x : sphere (0 : E) 1) :
    Infinite (π_ 3 (sphere (0 : E) 1) x) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
  let e := sphereHomeomorphOfFinrankEq
    (hE.trans (finrank_euclideanSpace_fin (n := 3)).symm :
      finrank ℝ E = finrank ℝ (EuclideanSpace ℝ (Fin 3)))
  have : Infinite (π_ 3 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (e x)) :=
    (Additive.ofMul.trans (piThreeSphereTwoAddEquiv (e x)).toEquiv).infinite_iff.2 inferInstance
  exact (HomotopyGroup.homeomorphEquiv e x).infinite_iff.2 this

theorem nontrivial_pi_three_sphere_of_finrank_eq_three {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hE : finrank ℝ E = 3) (x : sphere (0 : E) 1) :
    Nontrivial (π_ 3 (sphere (0 : E) 1) x) :=
  have := infinite_pi_three_sphere_of_finrank_eq_three hE x; inferInstance

end ComplexHopfHomotopy

section Essentiality

theorem not_nullhomotopic_complexProjectiveSpace_mk (n : ℕ) [NeZero n] :
    ¬ (⟨ComplexProjectiveSpace.mk n, ComplexProjectiveSpace.continuous_mk n⟩ :
      C(sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1,
        ComplexProjectiveSpace n)).Nullhomotopic := by
  intro hnull
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne n)
  let v : sphere (0 : EuclideanSpace ℂ (Fin (m + 1 + 1))) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hfinrank : finrank ℝ (EuclideanSpace ℂ (Fin (m + 1 + 1))) = (2 * m + 1) + 3 := by
    rw [finrank_real_of_complex, finrank_euclideanSpace_fin]; omega
  have : Nontrivial (π_ ((2 * m + 1) + 2)
      (sphere (0 : EuclideanSpace ℂ (Fin (m + 1 + 1))) 1) v) :=
    nontrivial_homotopyGroup_sphere hfinrank v
  have : Nontrivial (HomotopyGroup (Option (Fin (2 * m + 2)))
      (sphere (0 : EuclideanSpace ℂ (Fin (m + 1 + 1))) 1) v) :=
    (HomotopyGroup.congrEquiv (finSuccEquiv (2 * m + 2))).symm.nontrivial
  have : Nontrivial (Fin (2 * m + 2)) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨a, ha⟩ := exists_ne (1 : HomotopyGroup (Option (Fin (2 * m + 2)))
      (sphere (0 : EuclideanSpace ℂ (Fin (m + 1 + 1))) 1) v)
  have hbij := ComplexProjectiveSpace.bijective_homotopyGroupMap_mk (N := Fin (2 * m + 2)) v
  have h1 : HomotopyGroup.map ⟨ComplexProjectiveSpace.mk (m + 1),
      ComplexProjectiveSpace.continuous_mk (m + 1)⟩ rfl a = 1 :=
    HomotopyGroup.map_eq_one_of_nullhomotopic hnull rfl a
  have h0 : HomotopyGroup.map ⟨ComplexProjectiveSpace.mk (m + 1),
      ComplexProjectiveSpace.continuous_mk (m + 1)⟩ rfl
      (1 : HomotopyGroup (Option (Fin (2 * m + 2))) _ v) = 1 :=
    HomotopyGroup.map_one _ rfl
  exact ha (hbij.1 (h1.trans h0.symm))

@[simp, grind =]
theorem nullhomotopic_complexProjectiveSpace_mk_iff (n : ℕ) :
    (⟨ComplexProjectiveSpace.mk n, ComplexProjectiveSpace.continuous_mk n⟩ :
      C(sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1, ComplexProjectiveSpace n)).Nullhomotopic ↔
      n = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra hn
    have : NeZero n := ⟨hn⟩
    exact not_nullhomotopic_complexProjectiveSpace_mk n h
  · rintro rfl
    let p₀ : ComplexProjectiveSpace 0 := Classical.arbitrary (ComplexProjectiveSpace 0)
    have hconst : (⟨ComplexProjectiveSpace.mk 0, ComplexProjectiveSpace.continuous_mk 0⟩ :
        C(sphere (0 : EuclideanSpace ℂ (Fin 1)) 1, ComplexProjectiveSpace 0)) =
        ContinuousMap.const _ p₀ :=
      ContinuousMap.ext fun _ ↦ Subsingleton.elim _ _
    rw [hconst]
    exact ContinuousMap.nullhomotopic_of_constant p₀

theorem not_nullhomotopic_classicalHopfMap : ¬ classicalHopfMap.Nullhomotopic := by
  intro h
  have hfac : (⟨ComplexProjectiveSpace.hopfHomeomorphSphere2.symm,
      ComplexProjectiveSpace.hopfHomeomorphSphere2.symm.continuous⟩ : C(_, _)).comp
      classicalHopfMap =
      ⟨ComplexProjectiveSpace.mk 1, ComplexProjectiveSpace.continuous_mk 1⟩ :=
    ContinuousMap.ext fun v ↦ by simp [← ComplexProjectiveSpace.hopfHomeomorphSphere2_mk]
  have hmk := h.comp_right ⟨ComplexProjectiveSpace.hopfHomeomorphSphere2.symm,
    ComplexProjectiveSpace.hopfHomeomorphSphere2.symm.continuous⟩
  rw [hfac] at hmk
  exact not_nullhomotopic_complexProjectiveSpace_mk 1 hmk

theorem not_nullhomotopic_euclideanHopfMap : ¬ euclideanHopfMap.Nullhomotopic := by
  intro h
  have hfac : euclideanHopfMap.comp
      ⟨euclideanFin4EquivComplexFin2.unitSphereIsometryEquiv.symm.toHomeomorph,
        euclideanFin4EquivComplexFin2.unitSphereIsometryEquiv.symm.toHomeomorph.continuous⟩ =
      classicalHopfMap :=
    ContinuousMap.ext fun v ↦ by
      simp only [ContinuousMap.comp_apply, euclideanHopfMap_apply, ContinuousMap.coe_mk,
        IsometryEquiv.coe_toHomeomorph, IsometryEquiv.apply_symm_apply]
  have hcl := h.comp_left
    ⟨euclideanFin4EquivComplexFin2.unitSphereIsometryEquiv.symm.toHomeomorph,
      euclideanFin4EquivComplexFin2.unitSphereIsometryEquiv.symm.toHomeomorph.continuous⟩
  rw [hfac] at hcl
  exact not_nullhomotopic_classicalHopfMap hcl

theorem reducedSingularHomologyFunctor_map_sphere_eq_zero_of_ne.{u, v, w}
    {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)
    {E F : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {m n : ℕ}
    (hE : finrank ℝ E = m + 1) (hF : finrank ℝ F = n + 1) (hmn : m ≠ n)
    (f : C(sphere (0 : E) 1, sphere (0 : F) 1)) (q : ℕ) :
    (reducedSingularHomologyFunctor R q).map (TopCat.ofHom f) = 0 := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hE
  have : FiniteDimensional ℝ F := Module.finite_of_finrank_eq_succ hF
  by_cases hqm : q = m
  · subst hqm
    have hzeroF : IsZero ((reducedSingularHomologyFunctor R q).obj
        (TopCat.of (sphere (0 : F) 1))) :=
      (isZero_reducedSingularHomologyFunctor_sphere_of_ne R
        (E := EuclideanSpace ℝ (ULift.{w} (Fin (n + 1))))
        (finrank_euclideanSpace_ulift_fin (n + 1)) hmn).of_iso
        (reducedSingularHomologySphereIsoOfFinrankEq R
          (hF.trans (finrank_euclideanSpace_ulift_fin.{w} (n + 1)).symm) q)
    exact hzeroF.eq_zero_of_tgt _
  · have hzeroE : IsZero ((reducedSingularHomologyFunctor R q).obj
        (TopCat.of (sphere (0 : E) 1))) :=
      (isZero_reducedSingularHomologyFunctor_sphere_of_ne R
        (E := EuclideanSpace ℝ (ULift.{w} (Fin (m + 1))))
        (finrank_euclideanSpace_ulift_fin (m + 1)) hqm).of_iso
        (reducedSingularHomologySphereIsoOfFinrankEq R
          (hE.trans (finrank_euclideanSpace_ulift_fin.{w} (m + 1)).symm) q)
    exact hzeroE.eq_zero_of_src _

theorem singularHomologyMap_sphere_eq_zero_of_ne.{w}
    {E F : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {m n : ℕ}
    (hE : finrank ℝ E = m + 1) (hF : finrank ℝ F = n + 1) (hmn : m ≠ n)
    (f : C(sphere (0 : E) 1, sphere (0 : F) 1)) (k : Type w) [Ring k] (q : ℕ) :
    f.singularHomologyMap k (q + 1) = 0 := by
  have hz := reducedSingularHomologyFunctor_map_sphere_eq_zero_of_ne
    (ModuleCat.of k k) hE hF hmn f (q + 1)
  rw [reducedSingularHomologyFunctor_succ] at hz
  exact congrArg ModuleCat.Hom.hom hz

@[simp]
theorem reducedSingularHomologyFunctor_map_classicalHopfMap.{u, v}
    {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C] (R : C) (q : ℕ) :
    (reducedSingularHomologyFunctor R q).map (TopCat.ofHom classicalHopfMap) = 0 :=
  reducedSingularHomologyFunctor_map_sphere_eq_zero_of_ne R
    (m := 3) (n := 2)
    (by rw [finrank_real_of_complex, finrank_euclideanSpace_fin])
    (finrank_euclideanSpace_fin (n := 3))
    (by decide) classicalHopfMap q

@[simp]
theorem singularHomologyMap_classicalHopfMap (k : Type) [Ring k] (q : ℕ) :
    classicalHopfMap.singularHomologyMap k (q + 1) = 0 :=
  singularHomologyMap_sphere_eq_zero_of_ne (m := 3) (n := 2)
    (by rw [finrank_real_of_complex, finrank_euclideanSpace_fin])
    (finrank_euclideanSpace_fin (n := 3))
    (by decide) classicalHopfMap k q

@[simp]
theorem reducedSingularHomologyFunctor_map_euclideanHopfMap.{u, v}
    {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C] (R : C) (q : ℕ) :
    (reducedSingularHomologyFunctor R q).map (TopCat.ofHom euclideanHopfMap) = 0 :=
  reducedSingularHomologyFunctor_map_sphere_eq_zero_of_ne R
    (m := 3) (n := 2)
    (finrank_euclideanSpace_fin (n := 4))
    (finrank_euclideanSpace_fin (n := 3))
    (by decide) euclideanHopfMap q

@[simp]
theorem singularHomologyMap_euclideanHopfMap (k : Type) [Ring k] (q : ℕ) :
    euclideanHopfMap.singularHomologyMap k (q + 1) = 0 :=
  singularHomologyMap_sphere_eq_zero_of_ne (m := 3) (n := 2)
    (finrank_euclideanSpace_fin (n := 4))
    (finrank_euclideanSpace_fin (n := 3))
    (by decide) euclideanHopfMap k q

theorem classicalHopfMap_not_nullhomotopic_and_singularHomologyMap_eq_zero :
    ¬ classicalHopfMap.Nullhomotopic ∧
      ∀ (k : Type) [Ring k] (q : ℕ), classicalHopfMap.singularHomologyMap k (q + 1) = 0 :=
  ⟨not_nullhomotopic_classicalHopfMap, fun k _ q ↦ singularHomologyMap_classicalHopfMap k q⟩

end Essentiality

section QuaternionicHopfHomotopy

variable {N : Type*}

def quaternionicHopfSphere4BoundaryMulEquiv [Finite N] [DecidableEq N] [Nonempty N]
    (hN : Nat.card N < 6) (x₄ : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :
    HomotopyGroup (Option N) (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) x₄ ≃*
      HomotopyGroup N (sphere (0 : ℍ) 1) 1 :=
  (HomotopyGroup.homeomorphMulEquivOfEq QuaternionicProjectiveSpace.hopfHomeomorphSphere4.symm
      (QuaternionicProjectiveSpace.mk_quaternionicHopfSection x₄).symm).trans
    (QuaternionicProjectiveSpace.hopfBoundaryMulEquiv (n := 1) (quaternionicHopfSection x₄)
      (by omega : Nat.card N < 4 * 1 + 2))

theorem quaternionicHopfSphere4BoundaryMulEquiv_def [Finite N] [DecidableEq N] [Nonempty N]
    (hN : Nat.card N < 6) (x₄ : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :
    quaternionicHopfSphere4BoundaryMulEquiv hN x₄ =
      (HomotopyGroup.homeomorphMulEquivOfEq QuaternionicProjectiveSpace.hopfHomeomorphSphere4.symm
          (QuaternionicProjectiveSpace.mk_quaternionicHopfSection x₄).symm).trans
        (QuaternionicProjectiveSpace.hopfBoundaryMulEquiv (n := 1) (quaternionicHopfSection x₄)
          (by omega : Nat.card N < 4 * 1 + 2)) := by rfl

def quaternionicHopfSphere4PiMulEquiv {k : ℕ} [NeZero k] (hk : k ≤ 5)
    (x₄ : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :
    π_ (k + 1) (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) x₄ ≃*
      π_ k (sphere (0 : ℍ) 1) 1 :=
  (HomotopyGroup.congrMulEquiv (finSuccEquiv k)).trans
    (quaternionicHopfSphere4BoundaryMulEquiv (N := Fin k)
      (by rw [Nat.card_fin]; omega) x₄)

theorem quaternionicHopfSphere4PiMulEquiv_def {k : ℕ} [NeZero k] (hk : k ≤ 5)
    (x₄ : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :
    quaternionicHopfSphere4PiMulEquiv hk x₄ =
      (HomotopyGroup.congrMulEquiv (finSuccEquiv k)).trans
        (quaternionicHopfSphere4BoundaryMulEquiv (N := Fin k)
          (by rw [Nat.card_fin]; omega) x₄) := by rfl

def unitQuaternionHomeomorphSphere3At (x₃ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphere (0 : ℍ) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  (Homeomorph.mulLeft (Quaternion.linearIsometryEquivTuple.unitSphereIsometryEquiv.symm x₃)).trans
    Quaternion.linearIsometryEquivTuple.unitSphereIsometryEquiv.toHomeomorph

theorem unitQuaternionHomeomorphSphere3At_def (x₃ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    unitQuaternionHomeomorphSphere3At x₃ =
      (Homeomorph.mulLeft
        (Quaternion.linearIsometryEquivTuple.unitSphereIsometryEquiv.symm x₃)).trans
        Quaternion.linearIsometryEquivTuple.unitSphereIsometryEquiv.toHomeomorph := by rfl

@[simp, grind =]
theorem unitQuaternionHomeomorphSphere3At_one (x₃ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    unitQuaternionHomeomorphSphere3At x₃ 1 = x₃ := by
  change Quaternion.linearIsometryEquivTuple.unitSphereIsometryEquiv
    (Quaternion.linearIsometryEquivTuple.unitSphereIsometryEquiv.symm x₃ * 1) = x₃
  rw [mul_one, IsometryEquiv.apply_symm_apply]

def quaternionicHopfSphere4ToSphere3PiMulEquiv {k : ℕ} [NeZero k] (hk : k ≤ 5)
    (x₄ : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
    (x₃ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    π_ (k + 1) (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) x₄ ≃*
      π_ k (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) x₃ :=
  (quaternionicHopfSphere4PiMulEquiv hk x₄).trans
    (HomotopyGroup.homeomorphMulEquivOfEq (unitQuaternionHomeomorphSphere3At x₃)
      (unitQuaternionHomeomorphSphere3At_one x₃))

theorem quaternionicHopfSphere4ToSphere3PiMulEquiv_def {k : ℕ} [NeZero k] (hk : k ≤ 5)
    (x₄ : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
    (x₃ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    quaternionicHopfSphere4ToSphere3PiMulEquiv hk x₄ x₃ =
      (quaternionicHopfSphere4PiMulEquiv hk x₄).trans
        (HomotopyGroup.homeomorphMulEquivOfEq (unitQuaternionHomeomorphSphere3At x₃)
          (unitQuaternionHomeomorphSphere3At_one x₃)) := by rfl

def piFiveSphereFourMulEquivPiFourSphereThree
    (x₄ : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
    (x₃ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    π_ 5 (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) x₄ ≃*
      π_ 4 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) x₃ :=
  quaternionicHopfSphere4ToSphere3PiMulEquiv (k := 4) (by decide) x₄ x₃

theorem piFiveSphereFourMulEquivPiFourSphereThree_def
    (x₄ : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
    (x₃ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    piFiveSphereFourMulEquivPiFourSphereThree x₄ x₃ =
      quaternionicHopfSphere4ToSphere3PiMulEquiv (k := 4) (by decide) x₄ x₃ := by rfl

def piFiveSphereFourMulEquivPiFourSphereTwo
    (x₄ : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
    (x₂ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    π_ 5 (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) x₄ ≃*
      π_ 4 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x₂ :=
  ((piFiveSphereFourMulEquivPiFourSphereThree x₄ (euclideanHopfSection x₂)).trans
    (sphere3ToSphere2PiMulEquiv 1 (euclideanHopfSection x₂))).trans
    (HomotopyGroup.homeomorphMulEquivOfEq (Homeomorph.refl _)
      (euclideanHopfMap_euclideanHopfSection x₂))

theorem piFiveSphereFourMulEquivPiFourSphereTwo_def
    (x₄ : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
    (x₂ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    piFiveSphereFourMulEquivPiFourSphereTwo x₄ x₂ =
      ((piFiveSphereFourMulEquivPiFourSphereThree x₄ (euclideanHopfSection x₂)).trans
        (sphere3ToSphere2PiMulEquiv 1 (euclideanHopfSection x₂))).trans
        (HomotopyGroup.homeomorphMulEquivOfEq (Homeomorph.refl _)
          (euclideanHopfMap_euclideanHopfSection x₂)) := by rfl

def piFourSphereFourAddEquiv (x₄ : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :
    Additive (π_ 4 (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) x₄) ≃+ ℤ :=
  (quaternionicHopfSphere4ToSphere3PiMulEquiv (k := 3) (by decide) x₄
      (sphereNorthPole 3)).toAdditive.trans
    (homotopyGroupSphereAddEquiv (n := 1) (EuclideanSpace.basisFun (Fin 4) ℝ)
      (sphereNorthPole 3))

theorem piFourSphereFourAddEquiv_def (x₄ : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :
    piFourSphereFourAddEquiv x₄ =
      (quaternionicHopfSphere4ToSphere3PiMulEquiv (k := 3) (by decide) x₄
          (sphereNorthPole 3)).toAdditive.trans
        (homotopyGroupSphereAddEquiv (n := 1) (EuclideanSpace.basisFun (Fin 4) ℝ)
          (sphereNorthPole 3)) := by rfl

end QuaternionicHopfHomotopy

end TauCeti

end
