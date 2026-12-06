/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (see LICENSES/Apache-2.0.txt).
Ported from google-deepmind/formal-papers at commit 642cfe616ff9cac7357068d0bb3f4043ef4a7be6
(PaperLib/Algebra/Lie/Normed.lean).
Modifications: rewrote `PaperLib.*`/`Papers.*` imports to `PhysProof.ThirdParty.DeepMind.*`.
-/

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Normed Lie Rings and Normed Lie Algebras — This module defines `PaperLib.NormedLieRing` and `PaperLib.NormedLieAlgebra` with diamond-free. -/

public section

namespace PaperLib

class NormedLieRing (𝔤 : Type*) extends NormedAddCommGroup 𝔤, LieRing 𝔤 where
  exists_norm_lie_le : ∃ C : ℝ, 0 < C ∧ ∀ x y : 𝔤, ‖⁅x, y⁆‖ ≤ C * ‖x‖ * ‖y‖

namespace NormedLieRing

@[expose, instance_reducible]
def ofNormedRing (A : Type*) [NormedRing A] : NormedLieRing A :=
  { (inferInstance : NormedAddCommGroup A), LieRing.ofAssociativeRing (A := A) with
    exists_norm_lie_le := ⟨2, by positivity, fun x y ↦ by
      change ‖x * y - y * x‖ ≤ 2 * ‖x‖ * ‖y‖
      calc ‖x * y - y * x‖ ≤ ‖x * y‖ + ‖y * x‖ := norm_sub_le _ _
        _ ≤ ‖x‖ * ‖y‖ + ‖y‖ * ‖x‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ = 2 * ‖x‖ * ‖y‖ := by ring⟩ }

theorem exists_norm_bilinear_le_of_finiteDimensional {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (B : E →ₗ[𝕜] E →ₗ[𝕜] F) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : E, ‖B x y‖ ≤ C * ‖x‖ * ‖y‖ := by
  let B' : E →L[𝕜] E →L[𝕜] F :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ LinearMap.toContinuousLinearMap (B x)
        map_add' := fun x y ↦ by ext z; simp
        map_smul' := fun c x ↦ by ext z; simp }
  refine ⟨‖B'‖ + 1, by positivity, fun x y ↦ ?_⟩
  have hB : ‖B' x y‖ ≤ ‖B'‖ * ‖x‖ * ‖y‖ := B'.le_opNorm₂ x y
  have hle : ‖B'‖ * ‖x‖ * ‖y‖ ≤ (‖B'‖ + 1) * ‖x‖ * ‖y‖ := by
    gcongr
    linarith
  exact hB.trans hle

theorem continuous_bracket {𝔤 : Type*} [NormedLieRing 𝔤] :
    Continuous (fun p : 𝔤 × 𝔤 ↦ ⁅p.1, p.2⁆) := by
  let ⟨C, hCpos, hC⟩ := exists_norm_lie_le (𝔤 := 𝔤)
  have hbdd : IsBoundedBilinearMap ℕ (fun p : 𝔤 × 𝔤 ↦ ⁅p.1, p.2⁆) :=
    { add_left := add_lie
      smul_left := fun c x y ↦ nsmul_lie x y c
      add_right := lie_add
      smul_right := fun c x y ↦ lie_nsmul x y c
      bound := ⟨C, hCpos, hC⟩ }
  exact hbdd.continuous

theorem continuous_lie_left {𝔤 : Type*} [NormedLieRing 𝔤] (x : 𝔤) :
    Continuous (fun y : 𝔤 ↦ ⁅x, y⁆) :=
  continuous_bracket.comp (continuous_const.prodMk continuous_id)

theorem continuous_lie_right {𝔤 : Type*} [NormedLieRing 𝔤] (y : 𝔤) :
    Continuous (fun x : 𝔤 ↦ ⁅x, y⁆) :=
  continuous_bracket.comp (continuous_id.prodMk continuous_const)

end NormedLieRing

class NormedLieAlgebra (𝕜 : Type*) [NormedField 𝕜] (𝔤 : Type*) [NormedLieRing 𝔤]
  extends NormedSpace 𝕜 𝔤, LieAlgebra 𝕜 𝔤

namespace NormedLieAlgebra

@[expose, instance_reducible]
def ofNormedAlgebra (𝕜 A : Type*) [NormedField 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A] :
    @NormedLieAlgebra 𝕜 _ A (NormedLieRing.ofNormedRing A) :=
  let _ := NormedLieRing.ofNormedRing A
  { toModule := (inferInstance : Module 𝕜 A)
    norm_smul_le := fun c x ↦ norm_smul_le c x
    lie_smul := fun t x y ↦ by
      change x * (t • y) - (t • y) * x = t • (x * y - y * x)
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub] }

theorem isBoundedBilinearMap_bracket (𝕜 𝔤 : Type*) [NormedField 𝕜] [NormedLieRing 𝔤]
    [NormedLieAlgebra 𝕜 𝔤] :
    IsBoundedBilinearMap 𝕜 (fun p : 𝔤 × 𝔤 ↦ ⁅p.1, p.2⁆) where
  add_left := add_lie
  smul_left := smul_lie
  add_right := lie_add
  smul_right := lie_smul
  bound := NormedLieRing.exists_norm_lie_le

noncomputable def lieBracketCLM (𝕜 𝔤 : Type*) [NontriviallyNormedField 𝕜] [NormedLieRing 𝔤]
    [NormedLieAlgebra 𝕜 𝔤] : 𝔤 →L[𝕜] 𝔤 →L[𝕜] 𝔤 :=
  (isBoundedBilinearMap_bracket 𝕜 𝔤).toContinuousLinearMap

@[simp] theorem lieBracketCLM_apply {𝕜 𝔤 : Type*} [NontriviallyNormedField 𝕜] [NormedLieRing 𝔤]
    [NormedLieAlgebra 𝕜 𝔤] (x y : 𝔤) :
    lieBracketCLM 𝕜 𝔤 x y = ⁅x, y⁆ := by
  simp [lieBracketCLM]

end NormedLieAlgebra

end PaperLib
