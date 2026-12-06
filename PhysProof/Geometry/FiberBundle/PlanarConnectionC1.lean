import PhysProof.Geometry.FiberBundle.UnitaryBundleLift
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! The C1 planar connection and the field strength F — road-002 U2 — PlanarConnectionC1, the differentiability-carrying extension of PlanarConnection. -/

open Set
open scoped NNReal

namespace PhysProof
namespace UnitaryBundleLift

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
  [StarRing 𝔸] [StarModule ℝ 𝔸] [ContinuousStar 𝔸]

structure PlanarConnectionC1 (𝔸 : Type*) [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] [StarRing 𝔸] [StarModule ℝ 𝔸] [ContinuousStar 𝔸]
    extends PlanarConnection 𝔸 where
  d₁A₂ : ℝ → ℝ → 𝔸
  d₂A₁ : ℝ → ℝ → 𝔸
  hd₁A₂ : ∀ s t : ℝ,
    HasDerivAt (fun s' => toPlanarConnection.A₂ s' t) (d₁A₂ s t) s
  hd₂A₁ : ∀ s t : ℝ,
    HasDerivAt (fun t' => toPlanarConnection.A₁ s t') (d₂A₁ s t) t
  contd₁A₂ : Continuous (Function.uncurry d₁A₂)
  contd₂A₁ : Continuous (Function.uncurry d₂A₁)

namespace PlanarConnectionC1

variable (P : PlanarConnectionC1 𝔸)

def F (s t : ℝ) : 𝔸 :=
  P.d₁A₂ s t - P.d₂A₁ s t
    + (P.toPlanarConnection.A₁ s t * P.toPlanarConnection.A₂ s t
        - P.toPlanarConnection.A₂ s t * P.toPlanarConnection.A₁ s t)

end PlanarConnectionC1

noncomputable def constPlanarC1 (a b : 𝔸) (ha : star a = -a)
    (hb : star b = -b) : PlanarConnectionC1 𝔸 where
  toPlanarConnection := PlanarConnection.constPlanar a b ha hb
  d₁A₂ := fun _ _ => 0
  d₂A₁ := fun _ _ => 0
  hd₁A₂ := fun s t => by
    simpa [PlanarConnection.constPlanar] using hasDerivAt_const s b
  hd₂A₁ := fun s t => by
    simpa [PlanarConnection.constPlanar] using hasDerivAt_const t a
  contd₁A₂ := continuous_const
  contd₂A₁ := continuous_const

theorem constPlanarC1_F (a b : 𝔸) (ha : star a = -a) (hb : star b = -b)
    (s t : ℝ) :
    (constPlanarC1 a b ha hb).F s t = a * b - b * a := by
  simp [constPlanarC1, PlanarConnectionC1.F, PlanarConnection.constPlanar]

theorem constPlanarC1_quat_F_ne_zero (s t : ℝ) :
    (constPlanarC1 quatI quatJ star_quatI star_quatJ).F s t ≠ 0 := by
  rw [constPlanarC1_F]
  exact quat_curvature_ne_zero

noncomputable def sinShear (c : 𝔸) (hc : star c = -c) : PlanarConnectionC1 𝔸 where
  A₁ := fun _ t => Real.sin t • c
  A₂ := fun _ _ => 0
  bd := ‖c‖₊
  bd₁ := by
    intro s t
    rw [nnnorm_smul]
    apply mul_le_of_le_one_left zero_le
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, NNReal.coe_one]
    exact Real.abs_sin_le_one t
  bd₂ := by intro _ _; simp
  cont₁ := by
    have : Continuous fun p : ℝ × ℝ => Real.sin p.2 • c :=
      (Real.continuous_sin.comp continuous_snd).smul continuous_const
    convert this using 1 <;> rfl
  cont₂ := continuous_const
  anti₁ := by
    intro s t
    rw [star_smul, star_trivial, hc, smul_neg]
  anti₂ := by intro _ _; simp
  d₁A₂ := fun _ _ => 0
  d₂A₁ := fun _ t => Real.cos t • c
  hd₁A₂ := fun s t => hasDerivAt_const s (0 : 𝔸)
  hd₂A₁ := fun s t => (Real.hasDerivAt_sin t).smul_const c
  contd₁A₂ := continuous_const
  contd₂A₁ := by
    have : Continuous fun p : ℝ × ℝ => Real.cos p.2 • c :=
      (Real.continuous_cos.comp continuous_snd).smul continuous_const
    convert this using 1 <;> rfl

theorem sinShear_F_zero (c : 𝔸) (hc : star c = -c) :
    (sinShear c hc).F 0 0 = -c := by
  simp [sinShear, PlanarConnectionC1.F, Real.cos_zero]

theorem sinShear_quat_F_ne_zero :
    (sinShear quatI star_quatI).F 0 0 ≠ 0 := by
  rw [sinShear_F_zero]
  intro h
  have : quatI = 0 := by
    have := neg_eq_zero.mp h
    exact this
  have hnorm := norm_quatI
  rw [this, norm_zero] at hnorm
  norm_num at hnorm

example (a b : 𝔸) (ha : star a = -a) (hb : star b = -b) :
    (constPlanarC1 a b ha hb).toPlanarConnection
      = PlanarConnection.constPlanar a b ha hb := rfl

end UnitaryBundleLift
end PhysProof

namespace PhysProof.UnitaryBundleLift
assert_no_sorry constPlanarC1_F
assert_no_sorry constPlanarC1_quat_F_ne_zero
assert_no_sorry sinShear_F_zero
assert_no_sorry sinShear_quat_F_ne_zero
end PhysProof.UnitaryBundleLift

namespace PhysProof.UnitaryBundleLift
assert_pure_kernel constPlanarC1_F
assert_pure_kernel constPlanarC1_quat_F_ne_zero
assert_pure_kernel sinShear_F_zero
assert_pure_kernel sinShear_quat_F_ne_zero
end PhysProof.UnitaryBundleLift
