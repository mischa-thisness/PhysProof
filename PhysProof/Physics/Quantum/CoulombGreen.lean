import PhysProof.Physics.Quantum.CoulombDomain

/-! Green identities for the Coulomb test domain — Complex conjugation is real-linear, so Mathlib's bilinear Schwartz integration by parts applies directly to the complex. -/

noncomputable section
namespace PhysProof.HydrogenForm
open MeasureTheory CoulombAtom LineDeriv
open scoped LineDeriv ComplexConjugate

def conjugatePairing : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℝ ℂ).comp Complex.conjCLE.toContinuousLinearMap

@[simp] theorem conjugatePairing_apply (z w : ℂ) :
    conjugatePairing z w = star z * w := rfl

theorem schwartz_partial_integration (f g : SchwartzMap Space ℂ) (v : Space) :
    (∫ x, star (f x) * (∂_{v} g) x) =
      -(∫ x, star ((∂_{v} f) x) * g x) :=
  SchwartzMap.integral_bilinear_lineDerivOp_right_eq_neg_left
    (μ := volume) f g conjugatePairing v

theorem schwartz_second_green (f g : SchwartzMap Space ℂ) (v : Space) :
    (∫ x, star ((∂_{v} (∂_{v} f)) x) * g x) =
      (∫ x, star (f x) * (∂_{v} (∂_{v} g)) x) := by
  have h₁ := schwartz_partial_integration (∂_{v} f) g v
  have h₂ := schwartz_partial_integration f (∂_{v} g) v
  calc
    (∫ x, star ((∂_{v} (∂_{v} f)) x) * g x) =
        -(∫ x, star ((∂_{v} f) x) * (∂_{v} g) x) := by rw [h₁, neg_neg]
    _ = (∫ x, star (f x) * (∂_{v} (∂_{v} g)) x) := h₂.symm

theorem schwartz_gradient_energy (f : SchwartzMap Space ℂ) (v : Space) :
    ((∫ x, ‖(∂_{v} f) x‖ ^ 2 : ℝ) : ℂ) =
      -(∫ x, star (f x) * (∂_{v} (∂_{v} f)) x) := by
  have h := schwartz_partial_integration f (∂_{v} f) v
  have he : (∫ x, star ((∂_{v} f) x) * (∂_{v} f) x) =
      ((∫ x, ‖(∂_{v} f) x‖ ^ 2 : ℝ) : ℂ) := by
    change (∫ x, (starRingEnd ℂ) ((∂_{v} f) x) * (∂_{v} f) x) = _
    simp only [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
      integral_complex_ofReal]
  rw [he] at h
  rw [h, neg_neg]

example (f : SchwartzMap Space ℂ) :
    ((∫ x, ‖(∂_{EuclideanSpace.single (0 : Fin 3) (1 : ℝ)} f) x‖ ^ 2 : ℝ) : ℂ) =
      -(∫ x, star (f x) *
        (∂_{EuclideanSpace.single (0 : Fin 3) (1 : ℝ)}
          (∂_{EuclideanSpace.single (0 : Fin 3) (1 : ℝ)} f)) x) :=
  schwartz_gradient_energy f _
assert_pure_kernel conjugatePairing
assert_pure_kernel schwartz_partial_integration
assert_pure_kernel schwartz_second_green
assert_pure_kernel schwartz_gradient_energy
end PhysProof.HydrogenForm
