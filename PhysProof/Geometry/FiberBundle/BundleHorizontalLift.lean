import PhysProof.Geometry.FiberBundle.CrossChartLift
import PhysProof.Geometry.FiberBundle.Connection
import PhysProof.Util.AssertPureKernel
import PhysProof.Util.AssertNotAxiom
import Mathlib.Util.AssertNoSorry

/-! Bundle-Level Horizontal Lift — Stage 5 — the first statement in the repository that is genuinely a horizontal lift over a bundle. -/

namespace PhysProof

section Ode

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def SolOde {ι : Type*} (A : ι → ℝ → (E →L[ℝ] E)) (i : ι) (lo hi : ℝ)
    (c : ℝ → Multiplicative E) : Prop :=
  ∀ t ∈ Set.Icc lo hi,
    HasDerivWithinAt (fun s => Multiplicative.toAdd (c s))
      (-(A i t (Multiplicative.toAdd (c t)))) (Set.Icc lo hi) t

theorem exists_solOde [CompleteSpace E] {ι : Type*}
    (A : ι → ℝ → (E →L[ℝ] E)) (Mb : ι → NNReal)
    (hA : ∀ i t, ‖A i t‖ ≤ ((Mb i : ℝ)))
    (hcont : ∀ (i : ι) (x : E), Continuous (fun t => -(A i t x)))
    (i : ι) (lo hi : ℝ) (a : Multiplicative E) :
    ∃ c : ℝ → Multiplicative E, c lo = a ∧ SolOde A i lo hi c := by
  by_cases hab : lo ≤ hi
  · obtain ⟨g, hg0, hgd⟩ := exists_horizontalLift_Icc_of_linear (A := A i) hab (Mb i)
      (fun t _ => hA i t) (fun x => (hcont i x).continuousOn) (Multiplicative.toAdd a)
    exact ⟨fun s => Multiplicative.ofAdd (g s), by simp [hg0], fun t ht => by
      simpa using hgd t ht⟩
  · refine ⟨fun _ => a, rfl, ?_⟩
    intro t ht
    exact absurd (le_trans ht.1 ht.2) hab

end Ode

section Bundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {P M ι : Type*} [TopologicalSpace P] [TopologicalSpace M]
variable [MulAction (Multiplicative E) P]

theorem exists_bundle_horizontalLift
    (LTB : LocallyTrivialPrincipalBundle (Multiplicative E) P M ι)
    {γ : ℝ → M} (hγ : Continuous γ)
    (A : ι → ℝ → (E →L[ℝ] E)) (Mb : ι → NNReal)
    (hA : ∀ i t, ‖A i t‖ ≤ ((Mb i : ℝ)))
    (hcont : ∀ (i : ι) (x : E), Continuous (fun t => -(A i t x)))
    (c₀ : Multiplicative E) :
    ∃ (t : ℕ → ℝ) (idx : ℕ → ι) (c : ℕ → ℝ → Multiplicative E) (p : ℝ → P),
      t 0 = 0 ∧ Monotone t ∧ (∃ N : ℕ, ∀ m ≥ N, t m = 1) ∧
      c 0 (t 0) = c₀ ∧
      (∀ n, SolOde A (idx n) (t n) (t (n + 1)) (c n)) ∧
      (∀ n, ∀ s ∈ Set.Icc (t n) (t (n + 1)),
        p s = PrincipalBundle.LocalTrivialization.chartPoint
          (LTB.triv (idx n)) (c n s) (γ s)) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, LTB.proj (p s) = γ s) :=
  LTB.exists_crossChart_pointCurve hγ (SolOde A) c₀
    (exists_solOde A Mb hA hcont)

theorem exists_bundle_horizontalLift_from
    (LTB : LocallyTrivialPrincipalBundle (Multiplicative E) P M ι)
    {γ : ℝ → M} (hγ : Continuous γ)
    (A : ι → ℝ → (E →L[ℝ] E)) (Mb : ι → NNReal)
    (hA : ∀ i t, ‖A i t‖ ≤ ((Mb i : ℝ)))
    (hcont : ∀ (i : ι) (x : E), Continuous (fun t => -(A i t x)))
    (p₀ : P) (hp₀ : LTB.proj p₀ = γ 0) :
    ∃ (t : ℕ → ℝ) (idx : ℕ → ι) (c : ℕ → ℝ → Multiplicative E) (p : ℝ → P),
      t 0 = 0 ∧ Monotone t ∧ (∃ N : ℕ, ∀ m ≥ N, t m = 1) ∧
      p 0 = p₀ ∧
      (∀ n, ∀ s ∈ Set.Icc (t n) (t (n + 1)), γ s ∈ LTB.baseSet (idx n)) ∧
      (∀ n, SolOde A (idx n) (t n) (t (n + 1)) (c n)) ∧
      (∀ n, ∀ s ∈ Set.Icc (t n) (t (n + 1)),
        p s = PrincipalBundle.LocalTrivialization.chartPoint
          (LTB.triv (idx n)) (c n s) (γ s)) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, LTB.proj (p s) = γ s) :=
  LTB.exists_crossChart_pointCurve_from hγ (SolOde A) p₀ hp₀
    (exists_solOde A Mb hA hcont)

end Bundle

namespace CrossChartWitness

open scoped PhysProof.CrossChartWitness

theorem exists_bundle_horizontalLift_twoPatch (c₀ : Multiplicative ℝ) :
    ∃ (t : ℕ → ℝ) (idx : ℕ → Bool) (c : ℕ → ℝ → Multiplicative ℝ) (p : ℝ → ℝ × Gc),
      t 0 = 0 ∧ Monotone t ∧ (∃ N : ℕ, ∀ m ≥ N, t m = 1) ∧
      c 0 (t 0) = c₀ ∧
      (∀ n, SolOde (fun _ (_ : ℝ) => (1 : ℝ →L[ℝ] ℝ)) (idx n) (t n) (t (n + 1)) (c n)) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, (twoPatch hc).proj (p s) = id s) := by
  obtain ⟨t, idx, c, p, h0, hm, hN, hc0, hsol, -, hproj⟩ :=
    exists_bundle_horizontalLift (twoPatch hc) continuous_id
      (fun _ _ => (1 : ℝ →L[ℝ] ℝ)) (fun _ => 1)
      (fun _ _ => by simpa using ContinuousLinearMap.norm_id_le)
      (fun _ _ => by simpa using continuous_const)
      c₀
  exact ⟨t, idx, c, p, h0, hm, hN, hc0, hsol, hproj⟩

end CrossChartWitness

section Boundary

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {P M : Type*} [TopologicalSpace P] [MulAction G P] [TopologicalSpace M]
variable {PB : PrincipalBundle G P M}

theorem connectionForm_apply_coords (ω : ConnectionForm G P M PB) (p : P) (c : ℕ → ℝ) :
    ω.form.apply p ⟨p, c⟩ = ⟨c⟩ := by
  have h := ω.reproduces_fundamental ⟨c⟩ p
  simpa [fundamentalVectorField] using h

theorem horizontality_iff_velocity_zero (ω : ConnectionForm G P M PB)
    (σ : Set.Icc (0 : ℝ) 1 → P) (t : Set.Icc (0 : ℝ) 1) :
    ω.form.apply (σ t) (pathVelocity σ t) = LieAlgebraOf.zero G
      ↔ pathVelocity_coords σ t = fun _ => 0 := by
  rw [show pathVelocity σ t = ⟨σ t, pathVelocity_coords σ t⟩ from rfl,
    connectionForm_apply_coords ω (σ t) (pathVelocity_coords σ t)]
  constructor
  · intro h
    simpa [LieAlgebraOf.zero, LieAlgebraOf.mk.injEq] using h
  · intro h
    simp [LieAlgebraOf.zero, h]

theorem horizontal_of_const_path (ω : ConnectionForm G P M PB) (p : P)
    (t : Set.Icc (0 : ℝ) 1) :
    ω.form.apply ((fun _ => p) t) (pathVelocity (fun _ => p) t)
      = LieAlgebraOf.zero G :=
  (horizontality_iff_velocity_zero ω (fun _ => p) t).mpr
    ((pathVelocity_coords_property P).choose_spec p t)

theorem uniqueness_property_refutes_zero_witness
    (ω : ConnectionForm G P M PB) {x : M} {p₀ : P} (hp₀ : PB.proj p₀ = x)
    {g : G} (hfree : g • p₀ ≠ p₀)
    (hprop : HorizontalLiftOdeUniquenessProperty ω (fun _ => x)) :
    ∃ (s : Set.Icc (0 : ℝ) 1 → P) (t : Set.Icc (0 : ℝ) 1),
      pathVelocity_coords s t ≠ fun _ => 0 := by
  by_contra hcon
  push_neg at hcon
  have hhoriz : ∀ (s : Set.Icc (0:ℝ) 1 → P) (t : Set.Icc (0:ℝ) 1),
      ω.form.apply (s t) (pathVelocity s t) = LieAlgebraOf.zero G :=
    fun s t => (horizontality_iff_velocity_zero ω s t).mpr (hcon s t)
  set s₁ : Set.Icc (0:ℝ) 1 → P := fun _ => p₀ with hs₁
  set s₂ : Set.Icc (0:ℝ) 1 → P := fun u => if (u : ℝ) = 0 then p₀ else g • p₀ with hs₂
  have hcov₁ : ∀ t, PB.proj (s₁ t) = x := fun _ => hp₀
  have hcov₂ : ∀ t, PB.proj (s₂ t) = x := by
    intro t; simp only [hs₂]; split
    · exact hp₀
    · rw [PB.action_preserves_fiber]; exact hp₀
  have hstart : s₁ ⟨0, by norm_num⟩ = s₂ ⟨0, by norm_num⟩ := by simp [hs₁, hs₂]
  have huniq := hprop s₁ s₂ hstart hcov₁ hcov₂
    (fun t => hhoriz s₁ t) (fun t => hhoriz s₂ t)
  have h1 := huniq ⟨1, by norm_num⟩
  simp only [hs₁, hs₂] at h1
  norm_num at h1
  exact hfree h1.symm

theorem subsingleton_group_of_proj_injective {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {P M : Type*} [TopologicalSpace P] [MulAction G P]
    [TopologicalSpace M] (PB : PrincipalBundle G P M)
    (hinj : Function.Injective PB.proj) (p : P) : Subsingleton G := by
  constructor
  intro a b
  have ha : a • p = p := hinj (PB.action_preserves_fiber p a)
  have hb : b • p = p := hinj (PB.action_preserves_fiber p b)
  rw [PB.action_free p a ha, PB.action_free p b hb]

theorem proj_not_injective_of_nontrivial {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Nontrivial G] {P M : Type*} [TopologicalSpace P]
    [MulAction G P] [TopologicalSpace M] (PB : PrincipalBundle G P M) (p : P) :
    ¬ Function.Injective PB.proj := by
  intro hinj
  obtain ⟨a, b, hab⟩ := exists_pair_ne G
  exact hab ((subsingleton_group_of_proj_injective PB hinj p).allEq a b)

theorem existence_property_forces_zero {P : Type} [TopologicalSpace P]
    [MulAction PUnit.{1} P] {PB : PrincipalBundle PUnit.{1} P P} (hproj : ∀ p, PB.proj p = p)
    (ω : ConnectionForm PUnit.{1} P P PB)
    (σ₀ : Set.Icc (0:ℝ) 1 → P) (t : Set.Icc (0:ℝ) 1)
    (hex : HorizontalLiftOdeExistenceProperty ω σ₀ (σ₀ ⟨0, by norm_num⟩) (hproj _)) :
    pathVelocity_coords σ₀ t = fun _ => 0 := by
  obtain ⟨σ, _, hcov, hhor⟩ := hex
  have hσ : σ = σ₀ := funext fun u => by have h := hcov u; rwa [hproj] at h
  have h := (horizontality_iff_velocity_zero ω σ t).mp (hhor t)
  rwa [hσ] at h

theorem horizontality_bundle_independent
    {G₁ : Type*} [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
    {G₂ : Type*} [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
    {P : Type*} [TopologicalSpace P] [MulAction G₁ P] [MulAction G₂ P]
    {M₁ M₂ : Type*} [TopologicalSpace M₁] [TopologicalSpace M₂]
    {PB₁ : PrincipalBundle G₁ P M₁} {PB₂ : PrincipalBundle G₂ P M₂}
    (ω₁ : ConnectionForm G₁ P M₁ PB₁) (ω₂ : ConnectionForm G₂ P M₂ PB₂)
    (σ : Set.Icc (0 : ℝ) 1 → P) (t : Set.Icc (0 : ℝ) 1) :
    ω₁.form.apply (σ t) (pathVelocity σ t) = LieAlgebraOf.zero G₁
      ↔ ω₂.form.apply (σ t) (pathVelocity σ t) = LieAlgebraOf.zero G₂ :=
  (horizontality_iff_velocity_zero ω₁ σ t).trans
    (horizontality_iff_velocity_zero ω₂ σ t).symm

theorem horizontal_collapses_to_const_of_subsingleton_base
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P M : Type*} [TopologicalSpace P] [MulAction G P] [TopologicalSpace M]
    [Subsingleton M] {PB : PrincipalBundle G P M} (ω : ConnectionForm G P M PB)
    {x : M} (huniq : HorizontalLiftOdeUniquenessProperty ω (fun _ => x))
    (σ : Set.Icc (0 : ℝ) 1 → P)
    (hhor : ∀ t, ω.form.apply (σ t) (pathVelocity σ t) = LieAlgebraOf.zero G)
    (t : Set.Icc (0 : ℝ) 1) :
    σ t = σ ⟨0, by norm_num⟩ := by
  have hconstlift : ∀ u, ω.form.apply ((fun _ => σ ⟨0, by norm_num⟩) u)
      (pathVelocity (fun _ => σ ⟨0, by norm_num⟩) u) = LieAlgebraOf.zero G :=
    fun u => horizontal_of_const_path ω _ u
  exact huniq σ (fun _ => σ ⟨0, by norm_num⟩) rfl
    (fun _ => Subsingleton.elim _ _) (fun _ => Subsingleton.elim _ _)
    hhor hconstlift t

theorem ode_axiom_pair_unsatisfiable {P : Type} [TopologicalSpace P]
    [MulAction PUnit.{1} P] {PB : PrincipalBundle PUnit.{1} P P} (hproj : ∀ p, PB.proj p = p)
    (ω : ConnectionForm PUnit.{1} P P PB)
    (hex : ∀ σ₀ : Set.Icc (0:ℝ) 1 → P,
      HorizontalLiftOdeExistenceProperty ω σ₀ (σ₀ ⟨0, by norm_num⟩) (hproj _))
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {M : Type*} [TopologicalSpace M] [MulAction G P]
    {PB' : PrincipalBundle G P M} (ω' : ConnectionForm G P M PB')
    {x : M} {p₀ : P} (hp₀ : PB'.proj p₀ = x) {g : G} (hfree : g • p₀ ≠ p₀)
    (huniq : HorizontalLiftOdeUniquenessProperty ω' (fun _ => x)) :
    False := by
  obtain ⟨s, t, hs⟩ := uniqueness_property_refutes_zero_witness ω' hp₀ hfree huniq
  exact hs (existence_property_forces_zero hproj ω s t (hex s))

end Boundary

assert_no_sorry exists_solOde
assert_no_sorry exists_bundle_horizontalLift
assert_no_sorry exists_bundle_horizontalLift_from
assert_no_sorry CrossChartWitness.exists_bundle_horizontalLift_twoPatch
assert_no_sorry connectionForm_apply_coords
assert_no_sorry horizontality_iff_velocity_zero
assert_no_sorry horizontal_of_const_path
assert_no_sorry uniqueness_property_refutes_zero_witness
assert_no_sorry existence_property_forces_zero
assert_no_sorry ode_axiom_pair_unsatisfiable
assert_no_sorry horizontality_bundle_independent
assert_no_sorry horizontal_collapses_to_const_of_subsingleton_base
assert_no_sorry subsingleton_group_of_proj_injective
assert_no_sorry proj_not_injective_of_nontrivial

assert_pure_kernel exists_solOde
assert_pure_kernel exists_bundle_horizontalLift
assert_pure_kernel exists_bundle_horizontalLift_from
assert_pure_kernel connectionForm_apply_coords
assert_pure_kernel horizontality_iff_velocity_zero
assert_pure_kernel horizontal_of_const_path
assert_pure_kernel existence_property_forces_zero
assert_pure_kernel uniqueness_property_refutes_zero_witness
assert_pure_kernel ode_axiom_pair_unsatisfiable
assert_pure_kernel horizontality_bundle_independent
assert_pure_kernel horizontal_collapses_to_const_of_subsingleton_base
assert_pure_kernel subsingleton_group_of_proj_injective
assert_pure_kernel proj_not_injective_of_nontrivial
assert_pure_kernel CrossChartWitness.exists_bundle_horizontalLift_twoPatch

assert_not_axiom_matching exists_bundle_horizontalLift uses
  "PhysProof.horizontalLift_ode_existence"
assert_not_axiom_matching exists_bundle_horizontalLift uses
  "PhysProof.horizontalLift_ode_uniqueness"
assert_not_axiom_matching exists_bundle_horizontalLift_from uses
  "PhysProof.horizontalLift_ode_existence"
assert_not_axiom_matching exists_bundle_horizontalLift_from uses
  "PhysProof.horizontalLift_ode_uniqueness"
assert_not_axiom_matching horizontal_of_const_path uses
  "PhysProof.horizontalLift_ode_existence"

end PhysProof
