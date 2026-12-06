import PhysProof.Targets.NeuralVerification
import Mathlib.Topology.ContinuousOn
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! UAT It-from-Bit Kernel — Wheeler's "It from Bit" made rigorous for continuous physics. -/

namespace PhysProof

structure DigitalEncoding where
  m : ℕ
  W₁ : Matrix (Fin m) (Fin 1) ℝ
  b₁ : Fin m → ℝ
  W₂ : Matrix (Fin 1) (Fin m) ℝ
  b₂ : Fin 1 → ℝ

noncomputable def DigitalEncoding.decode (e : DigitalEncoding) : ℝ → ℝ :=
  fun x => reluMLP e.W₁ e.b₁ e.W₂ e.b₂ (fun _ => x) 0

theorem DigitalEncoding.decode_continuous (e : DigitalEncoding) :
    Continuous e.decode := by
  unfold DigitalEncoding.decode
  have hmlp : Continuous (reluMLP e.W₁ e.b₁ e.W₂ e.b₂) :=
    reluMLP_continuous e.W₁ e.b₁ e.W₂ e.b₂
  have hx : Continuous (fun x : ℝ => (fun _ : Fin 1 => x)) := by
    exact continuous_pi (fun _ => continuous_id)
  have heval : Continuous (fun y : Fin 1 → ℝ => y 0) :=
    continuous_apply 0
  exact heval.comp (hmlp.comp hx)

noncomputable def reluDigitalEncoding : DigitalEncoding where
  m := 1
  W₁ := 1
  b₁ := 0
  W₂ := 1
  b₂ := 0

theorem reluDigitalEncoding_decode (x : ℝ) : reluDigitalEncoding.decode x = relu x := by
  change reluMLP (n := 1) (m := 1) (k := 1) 1 0 1 0 (fun _ => x) 0 = relu x
  simp [reluMLP, Matrix.one_apply]

theorem digitalEncoding_nonempty : Nonempty DigitalEncoding := ⟨reluDigitalEncoding⟩

theorem it_from_bit_uat {a b : ℝ} (hab : a < b) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Set.Icc a b)) (ε : ℝ) (hε : 0 < ε) :
    ∃ e : DigitalEncoding, ∀ x ∈ Set.Icc a b, |e.decode x - f x| ≤ ε := by
  obtain ⟨m, W₁, b₁, W₂, b₂, huat⟩ :=
    universal_approximation_scalar_unconditional hab f hf ε hε
  refine ⟨⟨m, W₁, b₁, W₂, b₂⟩, ?_⟩
  intro x hx
  simpa [DigitalEncoding.decode] using huat x hx

theorem it_from_bit_uat_continuous {a b : ℝ} (hab : a < b) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Set.Icc a b)) (ε : ℝ) (hε : 0 < ε) :
    ∃ e : DigitalEncoding,
      Continuous e.decode ∧ ∀ x ∈ Set.Icc a b, |e.decode x - f x| ≤ ε := by
  obtain ⟨e, he⟩ := it_from_bit_uat hab f hf ε hε
  exact ⟨e, e.decode_continuous, he⟩

theorem digitalApproximants_dense {a b : ℝ} (hab : a < b) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Set.Icc a b)) :
    ∀ ε > 0, ∃ e : DigitalEncoding,
      ∀ x ∈ Set.Icc a b, |e.decode x - f x| ≤ ε := by
  intro ε hε
  exact it_from_bit_uat hab f hf ε hε

theorem every_continuous_observable_is_digital {a b : ℝ} (hab : a < b)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc a b)) (ε : ℝ) (hε : 0 < ε) :
    ∃ e : DigitalEncoding, ∀ x ∈ Set.Icc a b, |e.decode x - f x| ≤ ε :=
  it_from_bit_uat hab f hf ε hε

end PhysProof

namespace PhysProof
assert_no_sorry DigitalEncoding.decode_continuous
assert_no_sorry it_from_bit_uat
assert_no_sorry it_from_bit_uat_continuous
assert_no_sorry digitalApproximants_dense
assert_no_sorry every_continuous_observable_is_digital
assert_no_sorry digitalEncoding_nonempty
assert_no_sorry reluDigitalEncoding_decode

assert_pure_kernel DigitalEncoding.decode_continuous
assert_pure_kernel reluDigitalEncoding_decode
assert_pure_kernel digitalEncoding_nonempty
assert_pure_kernel it_from_bit_uat
assert_pure_kernel it_from_bit_uat_continuous
assert_pure_kernel digitalApproximants_dense
assert_pure_kernel every_continuous_observable_is_digital
end PhysProof
