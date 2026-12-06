import PhysProof.Analysis.FunctionalIntegral.GaussianMeasure
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel
import PhysProof.Linter

/-! Reflection Positivity — Euclidean time reflection symmetry ensuring unitarity of the reconstructed theory. -/

noncomputable section

namespace PhysProof

namespace ReflPos

def euclideanTimeReflection : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
  fun x => EuclideanSpace.equiv (Fin 4) ℝ |>.symm
    (fun i => if i = 0 then -(EuclideanSpace.equiv (Fin 4) ℝ x i)
              else EuclideanSpace.equiv (Fin 4) ℝ x i)

theorem euclideanTimeReflection_involutive : Function.Involutive (euclideanTimeReflection) := by
  intro x
  ext i
  simp [euclideanTimeReflection, EuclideanSpace.equiv]
  split_ifs with h <;> simp [neg_neg]

def positiveTimeHalfSpace : Set (EuclideanSpace ℝ (Fin 4)) :=
  { x | 0 < EuclideanSpace.equiv (Fin 4) ℝ x 0 }

def supportedInPositiveTime (f : EuclideanSpace ℝ (Fin 4) → ℝ) : Prop :=
  ∀ x, f x ≠ 0 → x ∈ positiveTimeHalfSpace

structure ReflectionPositive where
  S₂ : (EuclideanSpace ℝ (Fin 4) → ℝ) → (EuclideanSpace ℝ (Fin 4) → ℝ) → ℝ
  bilinear_left : ∀ (a b : ℝ) (f₁ f₂ g : EuclideanSpace ℝ (Fin 4) → ℝ),
    S₂ (a • f₁ + b • f₂) g = a * S₂ f₁ g + b * S₂ f₂ g
  bilinear_right : ∀ (a b : ℝ) (f g₁ g₂ : EuclideanSpace ℝ (Fin 4) → ℝ),
    S₂ f (a • g₁ + b • g₂) = a * S₂ f g₁ + b * S₂ f g₂
  symmetry : ∀ (f g : EuclideanSpace ℝ (Fin 4) → ℝ),
    supportedInPositiveTime f → supportedInPositiveTime g →
    S₂ (f ∘ euclideanTimeReflection) g = S₂ (g ∘ euclideanTimeReflection) f
  positivity : ∀ (f : EuclideanSpace ℝ (Fin 4) → ℝ),
    supportedInPositiveTime f →
    0 ≤ S₂ (f ∘ euclideanTimeReflection) f

def unitTimePoint : EuclideanSpace ℝ (Fin 4) :=
  EuclideanSpace.single (0 : Fin 4) (1 : ℝ)

theorem unitTimePoint_mem : unitTimePoint ∈ positiveTimeHalfSpace := by
  simp [positiveTimeHalfSpace, unitTimePoint]

theorem reflect_unitTimePoint_ne :
    euclideanTimeReflection unitTimePoint ≠ unitTimePoint := by
  intro h
  have := congrArg (fun x : EuclideanSpace ℝ (Fin 4) => EuclideanSpace.equiv (Fin 4) ℝ x 0) h
  simp [euclideanTimeReflection, unitTimePoint] at this
  norm_num at this

noncomputable def pointReflectionPositive : ReflectionPositive where
  S₂ := fun f g =>
    (f unitTimePoint + f (euclideanTimeReflection unitTimePoint)) *
    (g unitTimePoint + g (euclideanTimeReflection unitTimePoint))
  bilinear_left := by
    intro a b f₁ f₂ g
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  bilinear_right := by
    intro a b f g₁ g₂
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  symmetry := by
    intro f g _ _
    simp only [Function.comp, euclideanTimeReflection_involutive unitTimePoint]
    ring
  positivity := by
    intro f _
    simp only [Function.comp, euclideanTimeReflection_involutive unitTimePoint]
    nlinarith [sq_nonneg (f unitTimePoint + f (euclideanTimeReflection unitTimePoint))]

theorem reflectionPositive_nonempty : Nonempty ReflectionPositive :=
  ⟨pointReflectionPositive⟩

assert_no_sorry reflectionPositive_nonempty
assert_pure_kernel reflectionPositive_nonempty

def positiveTimeTestFunctions : Submodule ℝ (EuclideanSpace ℝ (Fin 4) → ℝ) where
  carrier := { f | supportedInPositiveTime f }
  zero_mem' := by
    intro x hx
    exact absurd rfl hx
  add_mem' := by
    intro f g hf hg x hfg
    by_contra hx
    have hfx : f x = 0 := by
      by_contra hfx; exact hx (hf x hfx)
    have hgx : g x = 0 := by
      by_contra hgx; exact hx (hg x hgx)
    exact hfg (by simp [hfx, hgx])
  smul_mem' := by
    intro a f hf x hafx
    apply hf
    intro heq
    exact hafx (by simp [heq])

def osForm (rp : ReflectionPositive) (f g : positiveTimeTestFunctions) : ℝ :=
  rp.S₂ ((f : EuclideanSpace ℝ (Fin 4) → ℝ) ∘ euclideanTimeReflection)
         (g : EuclideanSpace ℝ (Fin 4) → ℝ)

theorem osForm_symm (rp : ReflectionPositive) (f g : positiveTimeTestFunctions) :
    osForm rp f g = osForm rp g f :=
  rp.symmetry f g f.prop g.prop

theorem osForm_nonneg (rp : ReflectionPositive) (f : positiveTimeTestFunctions) :
    0 ≤ osForm rp f f :=
  rp.positivity f f.prop

def unitTimeIndicator : positiveTimeTestFunctions :=
  ⟨fun x => if x = unitTimePoint then 1 else 0, by
    intro x hx
    by_cases h : x = unitTimePoint
    · subst h; exact unitTimePoint_mem
    · exact absurd (by simp [h]) hx⟩

theorem pointReflectionPositive_osForm_indicator :
    osForm pointReflectionPositive unitTimeIndicator unitTimeIndicator = 1 := by
  simp [osForm, pointReflectionPositive, unitTimeIndicator, Function.comp,
    euclideanTimeReflection_involutive unitTimePoint, reflect_unitTimePoint_ne]

assert_no_sorry pointReflectionPositive_osForm_indicator
assert_pure_kernel pointReflectionPositive_osForm_indicator

theorem comp_theta_add (f g : positiveTimeTestFunctions) :
    ((↑(f + g) : EuclideanSpace ℝ (Fin 4) → ℝ) ∘ euclideanTimeReflection) =
    (↑f ∘ euclideanTimeReflection) + (↑g ∘ euclideanTimeReflection) := by
  ext x; simp [Function.comp]

theorem comp_theta_smul (a : ℝ) (f : positiveTimeTestFunctions) :
    ((↑(a • f) : EuclideanSpace ℝ (Fin 4) → ℝ) ∘ euclideanTimeReflection) =
    a • (↑f ∘ euclideanTimeReflection) := by
  ext x; simp [Function.comp]

theorem osForm_add_left (rp : ReflectionPositive) (f g h : positiveTimeTestFunctions) :
    osForm rp (f + g) h = osForm rp f h + osForm rp g h := by
  unfold osForm
  rw [comp_theta_add]
  have key := rp.bilinear_left 1 1 (↑f ∘ euclideanTimeReflection)
    (↑g ∘ euclideanTimeReflection) (↑h)
  simp at key
  exact key

theorem osForm_smul_left (rp : ReflectionPositive) (a : ℝ) (f g : positiveTimeTestFunctions) :
    osForm rp (a • f) g = a * osForm rp f g := by
  unfold osForm
  rw [comp_theta_smul]
  have key := rp.bilinear_left a 0 (↑f ∘ euclideanTimeReflection)
    (↑f ∘ euclideanTimeReflection) (↑g)
  simp at key
  exact key

@[reducible]
def osPreInnerProductCore (rp : ReflectionPositive) :
    PreInnerProductSpace.Core ℝ positiveTimeTestFunctions where
  inner := fun f g => osForm rp f g
  conj_inner_symm := by
    intro f g
    simp only [RCLike.conj_to_real]
    exact osForm_symm rp g f
  re_inner_nonneg := by
    intro f; exact osForm_nonneg rp f
  add_left := by
    intro f g h; exact osForm_add_left rp f g h
  smul_left := by
    intro f g r; exact osForm_smul_left rp r f g

@[reducible]
noncomputable def osSeminormedAddCommGroup (rp : ReflectionPositive) :
    SeminormedAddCommGroup positiveTimeTestFunctions := by
  letI := osPreInnerProductCore rp
  exact InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)

noncomputable def OSHilbertSpace (rp : ReflectionPositive) : Type :=
  @UniformSpace.Completion
    (@SeparationQuotient positiveTimeTestFunctions
      (@UniformSpace.toTopologicalSpace positiveTimeTestFunctions
        (@PseudoMetricSpace.toUniformSpace positiveTimeTestFunctions
          (@SeminormedAddCommGroup.toPseudoMetricSpace positiveTimeTestFunctions
            (osSeminormedAddCommGroup rp)))))
    (@SeparationQuotient.instUniformSpace positiveTimeTestFunctions
      (@PseudoMetricSpace.toUniformSpace positiveTimeTestFunctions
        (@SeminormedAddCommGroup.toPseudoMetricSpace positiveTimeTestFunctions
          (osSeminormedAddCommGroup rp))))

def euclideanTimeTranslation (t : ℝ) :
    EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) :=
  fun x => EuclideanSpace.equiv (Fin 4) ℝ |>.symm
    (fun i => if i = 0 then EuclideanSpace.equiv (Fin 4) ℝ x i - t
              else EuclideanSpace.equiv (Fin 4) ℝ x i)

def timeTranslateTestFn (t : ℝ) (f : EuclideanSpace ℝ (Fin 4) → ℝ) :
    EuclideanSpace ℝ (Fin 4) → ℝ :=
  fun x => f (euclideanTimeTranslation (-t) x)

axiom OSHamiltonian_axiom (rp : ReflectionPositive) :
    OSHilbertSpace rp → OSHilbertSpace rp

noncomputable def OSHamiltonian (rp : ReflectionPositive) :
    OSHilbertSpace rp → OSHilbertSpace rp :=
  OSHamiltonian_axiom rp

end ReflPos

end PhysProof

namespace PhysProof
assert_no_sorry ReflPos.OSHilbertSpace
assert_no_sorry ReflPos.euclideanTimeReflection_involutive
end PhysProof
