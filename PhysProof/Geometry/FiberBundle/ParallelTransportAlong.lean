import PhysProof.Geometry.FiberBundle.HorizontalVelocity

/-! Parallel transport along a subdivision — The subdivision-indexed parallel-transport API at the derivative grade. -/

namespace PhysProof

open Set

section TransportAlong

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {P M ι : Type*} [TopologicalSpace P] [TopologicalSpace M]
variable [MulAction (Multiplicative E) P]

def IsSubdivision (t : ℕ → ℝ) : Prop :=
  t 0 = 0 ∧ Monotone t ∧ ∃ N : ℕ, ∀ m ≥ N, t m = 1

def IsDerivHorizontalLiftOver
    (LTB : LocallyTrivialPrincipalBundle (Multiplicative E) P M ι)
    (A : ι → ℝ → (E →L[ℝ] E)) (γ : ℝ → M)
    (t : ℕ → ℝ) (idx : ℕ → ι) (σ : ℝ → P) (p₀ : P) : Prop :=
  σ 0 = p₀ ∧
  (∀ s ∈ Icc (0 : ℝ) 1, LTB.proj (σ s) = γ s) ∧
  (∀ n, ∀ s ∈ Icc (t n) (t (n + 1)), γ s ∈ LTB.baseSet (idx n)) ∧
  (∀ n, ∀ s ∈ Icc (t n) (t (n + 1)),
    HasHorizontalVelocityAt LTB A (idx n) σ (t n) (t (n + 1)) s)

theorem exists_derivHorizontalLiftOver [CompleteSpace E]
    (LTB : LocallyTrivialPrincipalBundle (Multiplicative E) P M ι)
    {γ : ℝ → M} (hγ : Continuous γ)
    (A : ι → ℝ → (E →L[ℝ] E)) (Mb : ι → NNReal)
    (hA : ∀ i t, ‖A i t‖ ≤ ((Mb i : ℝ)))
    (hcont : ∀ (i : ι) (x : E), Continuous (fun t => -(A i t x)))
    (p₀ : P) (hp₀ : LTB.proj p₀ = γ 0) :
    ∃ (t : ℕ → ℝ) (idx : ℕ → ι) (σ : ℝ → P),
      IsSubdivision t ∧ IsDerivHorizontalLiftOver LTB A γ t idx σ p₀ := by
  obtain ⟨t, idx, σ, ht0, hmono, hfin, hσ0, hcov, hpatch, hhor⟩ :=
    horizontalLift_deriv_existence LTB hγ A Mb hA hcont p₀ hp₀
  exact ⟨t, idx, σ, ⟨ht0, hmono, hfin⟩, hσ0, hcov, hpatch, hhor⟩

theorem derivHorizontalLift_agree
    (LTB : LocallyTrivialPrincipalBundle (Multiplicative E) P M ι)
    (A : ι → ℝ → (E →L[ℝ] E)) (Mb : ι → NNReal)
    (hA : ∀ i t, ‖A i t‖ ≤ ((Mb i : ℝ)))
    {γ : ℝ → M} {t : ℕ → ℝ} {idx : ℕ → ι} {σ₁ σ₂ : ℝ → P} {p₀ : P}
    (hsub : IsSubdivision t)
    (h₁ : IsDerivHorizontalLiftOver LTB A γ t idx σ₁ p₀)
    (h₂ : IsDerivHorizontalLiftOver LTB A γ t idx σ₂ p₀) :
    ∀ s ∈ Icc (0 : ℝ) 1, σ₁ s = σ₂ s := by
  obtain ⟨ht0, hmono, hfin⟩ := hsub
  obtain ⟨hσ₁0, hcov₁, hpatch, hhor₁⟩ := h₁
  obtain ⟨hσ₂0, hcov₂, _, hhor₂⟩ := h₂
  exact horizontalLift_deriv_uniqueness LTB A Mb hA γ t idx σ₁ σ₂
    ht0 hmono hfin (hσ₁0.trans hσ₂0.symm) hcov₁ hcov₂ hpatch hhor₁ hhor₂

theorem derivHorizontalLift_endpoint_eq
    (LTB : LocallyTrivialPrincipalBundle (Multiplicative E) P M ι)
    (A : ι → ℝ → (E →L[ℝ] E)) (Mb : ι → NNReal)
    (hA : ∀ i t, ‖A i t‖ ≤ ((Mb i : ℝ)))
    {γ : ℝ → M} {t : ℕ → ℝ} {idx : ℕ → ι} {σ₁ σ₂ : ℝ → P} {p₀ : P}
    (hsub : IsSubdivision t)
    (h₁ : IsDerivHorizontalLiftOver LTB A γ t idx σ₁ p₀)
    (h₂ : IsDerivHorizontalLiftOver LTB A γ t idx σ₂ p₀) :
    σ₁ 1 = σ₂ 1 :=
  derivHorizontalLift_agree LTB A Mb hA hsub h₁ h₂ 1 ⟨zero_le_one, le_rfl⟩

noncomputable def parallelTransportAlong
    (LTB : LocallyTrivialPrincipalBundle (Multiplicative E) P M ι)
    (A : ι → ℝ → (E →L[ℝ] E)) (γ : ℝ → M)
    (t : ℕ → ℝ) (idx : ℕ → ι) (p₀ : P)
    (h : ∃ σ : ℝ → P, IsDerivHorizontalLiftOver LTB A γ t idx σ p₀) : P :=
  h.choose 1

theorem parallelTransportAlong_eq_of_lift
    (LTB : LocallyTrivialPrincipalBundle (Multiplicative E) P M ι)
    (A : ι → ℝ → (E →L[ℝ] E)) (Mb : ι → NNReal)
    (hA : ∀ i t, ‖A i t‖ ≤ ((Mb i : ℝ)))
    {γ : ℝ → M} {t : ℕ → ℝ} {idx : ℕ → ι} {p₀ : P} {σ : ℝ → P}
    (hsub : IsSubdivision t)
    (h : ∃ σ' : ℝ → P, IsDerivHorizontalLiftOver LTB A γ t idx σ' p₀)
    (hσ : IsDerivHorizontalLiftOver LTB A γ t idx σ p₀) :
    parallelTransportAlong LTB A γ t idx p₀ h = σ 1 :=
  derivHorizontalLift_endpoint_eq LTB A Mb hA hsub h.choose_spec hσ

theorem parallelTransportAlong_fiber
    (LTB : LocallyTrivialPrincipalBundle (Multiplicative E) P M ι)
    (A : ι → ℝ → (E →L[ℝ] E)) (γ : ℝ → M)
    (t : ℕ → ℝ) (idx : ℕ → ι) (p₀ : P)
    (h : ∃ σ : ℝ → P, IsDerivHorizontalLiftOver LTB A γ t idx σ p₀) :
    LTB.proj (parallelTransportAlong LTB A γ t idx p₀ h) = γ 1 :=
  h.choose_spec.2.1 1 ⟨zero_le_one, le_rfl⟩

theorem fibreCoordPath_const
    (LTB : LocallyTrivialPrincipalBundle (Multiplicative E) P M ι)
    (i : ι) (p₀ : P) :
    fibreCoordPath LTB i (fun _ => p₀)
      = fun _ => Multiplicative.toAdd ((LTB.triv i).coord p₀) :=
  rfl

theorem isDerivHorizontalLiftOver_const
    (LTB : LocallyTrivialPrincipalBundle (Multiplicative E) P M ι)
    (A : ι → ℝ → (E →L[ℝ] E)) {γ : ℝ → M}
    (t : ℕ → ℝ) (idx : ℕ → ι) (p₀ : P)
    (hγconst : ∀ s ∈ Icc (0 : ℝ) 1, γ s = LTB.proj p₀)
    (hpatch : ∀ n, ∀ s ∈ Icc (t n) (t (n + 1)), γ s ∈ LTB.baseSet (idx n))
    (hAann : ∀ n, ∀ s ∈ Icc (t n) (t (n + 1)),
      A (idx n) s (Multiplicative.toAdd ((LTB.triv (idx n)).coord p₀)) = 0) :
    IsDerivHorizontalLiftOver LTB A γ t idx (fun _ => p₀) p₀ := by
  refine ⟨rfl, ?_, hpatch, ?_⟩
  · intro s hs
    exact (hγconst s hs).symm
  · intro n s hs
    show HasDerivWithinAt (fibreCoordPath LTB (idx n) (fun _ => p₀))
      (-(A (idx n) s (fibreCoordPath LTB (idx n) (fun _ => p₀) s)))
      (Icc (t n) (t (n + 1))) s
    rw [fibreCoordPath_const, hAann n s hs, neg_zero]
    exact hasDerivWithinAt_const _ _ _

theorem parallelTransportAlong_const
    (LTB : LocallyTrivialPrincipalBundle (Multiplicative E) P M ι)
    (A : ι → ℝ → (E →L[ℝ] E)) (Mb : ι → NNReal)
    (hA : ∀ i t, ‖A i t‖ ≤ ((Mb i : ℝ)))
    {γ : ℝ → M} {t : ℕ → ℝ} {idx : ℕ → ι} (p₀ : P)
    (hsub : IsSubdivision t)
    (hγconst : ∀ s ∈ Icc (0 : ℝ) 1, γ s = LTB.proj p₀)
    (hpatch : ∀ n, ∀ s ∈ Icc (t n) (t (n + 1)), γ s ∈ LTB.baseSet (idx n))
    (hAann : ∀ n, ∀ s ∈ Icc (t n) (t (n + 1)),
      A (idx n) s (Multiplicative.toAdd ((LTB.triv (idx n)).coord p₀)) = 0)
    (h : ∃ σ : ℝ → P, IsDerivHorizontalLiftOver LTB A γ t idx σ p₀) :
    parallelTransportAlong LTB A γ t idx p₀ h = p₀ :=
  parallelTransportAlong_eq_of_lift LTB A Mb hA hsub h
    (isDerivHorizontalLiftOver_const LTB A t idx p₀ hγconst hpatch hAann)

end TransportAlong

end PhysProof

namespace PhysProof

assert_no_sorry exists_derivHorizontalLiftOver
assert_no_sorry derivHorizontalLift_agree
assert_no_sorry derivHorizontalLift_endpoint_eq
assert_no_sorry parallelTransportAlong_eq_of_lift
assert_no_sorry parallelTransportAlong_fiber
assert_no_sorry isDerivHorizontalLiftOver_const
assert_no_sorry parallelTransportAlong_const

assert_pure_kernel exists_derivHorizontalLiftOver
assert_pure_kernel derivHorizontalLift_agree
assert_pure_kernel derivHorizontalLift_endpoint_eq
assert_pure_kernel parallelTransportAlong_eq_of_lift
assert_pure_kernel parallelTransportAlong_fiber
assert_pure_kernel isDerivHorizontalLiftOver_const
assert_pure_kernel parallelTransportAlong_const

assert_not_axiom_matching parallelTransportAlong_const uses
  "PhysProof.horizontalLift_ode_existence"
assert_not_axiom_matching parallelTransportAlong_const uses
  "PhysProof.horizontalLift_ode_uniqueness"
assert_not_axiom_matching derivHorizontalLift_agree uses
  "PhysProof.horizontalLift_ode_uniqueness"
assert_not_axiom_matching exists_derivHorizontalLiftOver uses
  "PhysProof.horizontalLift_ode_existence"

end PhysProof
