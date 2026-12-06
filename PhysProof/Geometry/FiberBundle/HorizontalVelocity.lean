import PhysProof.Geometry.FiberBundle.BundleHorizontalLift
import Mathlib.Analysis.ODE.Gronwall
import PhysProof.Util.AssertPureKernel
import PhysProof.Util.AssertNotAxiom
import Mathlib.Util.AssertNoSorry

/-! Horizontal velocity (derivative interface) — The derivative-based horizontality interface for the option-(2) restatement of the two inconsistent ODE axioms. -/

namespace PhysProof

section DerivInterface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def horizontalVelocitySlice {ι : Type*} (A : ι → ℝ → (E →L[ℝ] E)) (i : ι)
    (t : ℝ) (g : E) : Set E :=
  {v : E | v + A i t g = 0}

theorem mem_horizontalVelocitySlice_iff {ι : Type*} (A : ι → ℝ → (E →L[ℝ] E))
    (i : ι) (t : ℝ) (g v : E) :
    v ∈ horizontalVelocitySlice A i t g ↔ v = -(A i t g) := by
  rw [horizontalVelocitySlice, Set.mem_setOf_eq, add_eq_zero_iff_eq_neg]

variable {P M ι : Type*} [TopologicalSpace P] [TopologicalSpace M]
variable [MulAction (Multiplicative E) P]

def fibreCoordPath (LTB : LocallyTrivialPrincipalBundle (Multiplicative E) P M ι)
    (i : ι) (σ : ℝ → P) : ℝ → E :=
  fun s => Multiplicative.toAdd ((LTB.triv i).coord (σ s))

def HasHorizontalVelocityAt (LTB : LocallyTrivialPrincipalBundle (Multiplicative E) P M ι)
    (A : ι → ℝ → (E →L[ℝ] E)) (i : ι) (σ : ℝ → P) (lo hi t : ℝ) : Prop :=
  HasDerivWithinAt (fibreCoordPath LTB i σ)
    (-(A i t (fibreCoordPath LTB i σ t))) (Set.Icc lo hi) t

theorem horizontalVelocity_forall_iff_solOde
    (LTB : LocallyTrivialPrincipalBundle (Multiplicative E) P M ι)
    (A : ι → ℝ → (E →L[ℝ] E)) (i : ι) (σ : ℝ → P) (lo hi : ℝ) :
    (∀ t ∈ Set.Icc lo hi, HasHorizontalVelocityAt LTB A i σ lo hi t) ↔
      SolOde A i lo hi (fun s => (LTB.triv i).coord (σ s)) :=
  Iff.rfl

theorem velocity_mem_horizontalVelocitySlice
    (LTB : LocallyTrivialPrincipalBundle (Multiplicative E) P M ι)
    (A : ι → ℝ → (E →L[ℝ] E)) (i : ι) (σ : ℝ → P) {lo hi t : ℝ}
    (hlt : lo < hi) (ht : t ∈ Set.Icc lo hi)
    (h : HasHorizontalVelocityAt LTB A i σ lo hi t) :
    ∀ v : E, HasDerivWithinAt (fibreCoordPath LTB i σ) v (Set.Icc lo hi) t →
      v ∈ horizontalVelocitySlice A i t (fibreCoordPath LTB i σ t) := by
  intro v hv
  have huniq : UniqueDiffWithinAt ℝ (Set.Icc lo hi) t := uniqueDiffOn_Icc hlt t ht
  have hv_eq : v = -(A i t (fibreCoordPath LTB i σ t)) :=
    (hv.derivWithin huniq).symm.trans (h.derivWithin huniq)
  rw [mem_horizontalVelocitySlice_iff]
  exact hv_eq

end DerivInterface

section WindowUniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem solOde_unique_on_window {ι : Type*}
    (A : ι → ℝ → (E →L[ℝ] E)) (Mb : ι → NNReal)
    (hA : ∀ i t, ‖A i t‖ ≤ ((Mb i : ℝ)))
    (i : ι) (lo hi : ℝ)
    {c₁ c₂ : ℝ → Multiplicative E}
    (h₁ : SolOde A i lo hi c₁) (h₂ : SolOde A i lo hi c₂)
    (hstart : c₁ lo = c₂ lo) :
    ∀ t ∈ Set.Icc lo hi, c₁ t = c₂ t := by
  have key : Set.EqOn (fun s => Multiplicative.toAdd (c₁ s))
      (fun s => Multiplicative.toAdd (c₂ s)) (Set.Icc lo hi) := by
    have hv : ∀ u ∈ Set.Ico lo hi,
        LipschitzOnWith (Mb i) ((fun u x => -(A i u x)) u)
          ((fun (_ : ℝ) => (Set.univ : Set E)) u) := by
      intro u _
      have hK : ‖-(A i u)‖₊ ≤ Mb i := by
        rw [nnnorm_neg, ← NNReal.coe_le_coe, coe_nnnorm]
        exact hA i u
      have hlip : LipschitzOnWith (Mb i) (⇑(-(A i u))) (Set.univ : Set E) :=
        ((-(A i u)).lipschitz.weaken hK).lipschitzOnWith
      have hfun : ⇑(-(A i u)) = fun x : E => -(A i u x) := by
        funext x
        simp
      rw [hfun] at hlip
      exact hlip
    exact ODE_solution_unique_of_mem_Icc_right
      (v := fun u x => -(A i u x)) (s := fun _ => (Set.univ : Set E))
      hv
      (fun u hu => (h₁ u hu).continuousWithinAt)
      (fun u hu => (h₁ u ⟨hu.1, hu.2.le⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hu))
      (fun _ _ => Set.mem_univ _)
      (fun u hu => (h₂ u hu).continuousWithinAt)
      (fun u hu => (h₂ u ⟨hu.1, hu.2.le⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hu))
      (fun _ _ => Set.mem_univ _)
      (congrArg (fun x => Multiplicative.toAdd x) hstart)
  intro t ht
  exact Multiplicative.toAdd.injective (key ht)

variable {P M ι : Type*} [TopologicalSpace P] [TopologicalSpace M]
variable [MulAction (Multiplicative E) P]

theorem coord_unique_on_window
    (LTB : LocallyTrivialPrincipalBundle (Multiplicative E) P M ι)
    (A : ι → ℝ → (E →L[ℝ] E)) (Mb : ι → NNReal)
    (hA : ∀ i t, ‖A i t‖ ≤ ((Mb i : ℝ)))
    (i : ι) (lo hi : ℝ) {σ₁ σ₂ : ℝ → P}
    (h₁ : ∀ t ∈ Set.Icc lo hi, HasHorizontalVelocityAt LTB A i σ₁ lo hi t)
    (h₂ : ∀ t ∈ Set.Icc lo hi, HasHorizontalVelocityAt LTB A i σ₂ lo hi t)
    (hstart : (LTB.triv i).coord (σ₁ lo) = (LTB.triv i).coord (σ₂ lo)) :
    ∀ t ∈ Set.Icc lo hi, (LTB.triv i).coord (σ₁ t) = (LTB.triv i).coord (σ₂ t) :=
  solOde_unique_on_window A Mb hA i lo hi
    ((horizontalVelocity_forall_iff_solOde LTB A i σ₁ lo hi).mp h₁)
    ((horizontalVelocity_forall_iff_solOde LTB A i σ₂ lo hi).mp h₂)
    hstart

end WindowUniqueness

section PositiveControl

theorem derivative_horizontality_certifies_motion :
    ∃ c : ℝ → Multiplicative ℝ,
      SolOde (fun (_ : Unit) (_ : ℝ) => (1 : ℝ →L[ℝ] ℝ)) () 0 1 c ∧
      c 0 ≠ c 1 := by
  refine ⟨fun s => Multiplicative.ofAdd (Real.exp (-s)), ?_, ?_⟩
  · intro t ht
    have h : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
      ((hasDerivAt_id t).neg).exp
    have h2 := h.hasDerivWithinAt (s := Set.Icc (0 : ℝ) 1)
    simpa [mul_neg_one] using h2
  · intro hcontra
    have h' : Real.exp (-(0 : ℝ)) = Real.exp (-(1 : ℝ)) := by
      have := congrArg (fun x => Multiplicative.toAdd x) hcontra
      simp only [toAdd_ofAdd] at this
      exact this
    have h'' := Real.exp_injective h'
    norm_num at h''

end PositiveControl

section ReplacementStatements

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {P M ι : Type*} [TopologicalSpace P] [TopologicalSpace M]
variable [MulAction (Multiplicative E) P]

def HorizontalLiftDerivExistenceProperty
    (LTB : LocallyTrivialPrincipalBundle (Multiplicative E) P M ι)
    (A : ι → ℝ → (E →L[ℝ] E)) (γ : ℝ → M) (p₀ : P) : Prop :=
  ∃ (t : ℕ → ℝ) (idx : ℕ → ι) (σ : ℝ → P),
    t 0 = 0 ∧ Monotone t ∧ (∃ N : ℕ, ∀ m ≥ N, t m = 1) ∧
    σ 0 = p₀ ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, LTB.proj (σ s) = γ s) ∧
    (∀ n, ∀ s ∈ Set.Icc (t n) (t (n + 1)), γ s ∈ LTB.baseSet (idx n)) ∧
    (∀ n, ∀ s ∈ Set.Icc (t n) (t (n + 1)),
      HasHorizontalVelocityAt LTB A (idx n) σ (t n) (t (n + 1)) s)

def HorizontalLiftDerivUniquenessProperty
    (LTB : LocallyTrivialPrincipalBundle (Multiplicative E) P M ι)
    (A : ι → ℝ → (E →L[ℝ] E)) (γ : ℝ → M) : Prop :=
  ∀ (t : ℕ → ℝ) (idx : ℕ → ι) (σ₁ σ₂ : ℝ → P),
    t 0 = 0 → Monotone t → (∃ N : ℕ, ∀ m ≥ N, t m = 1) →
    σ₁ 0 = σ₂ 0 →
    (∀ s ∈ Set.Icc (0 : ℝ) 1, LTB.proj (σ₁ s) = γ s) →
    (∀ s ∈ Set.Icc (0 : ℝ) 1, LTB.proj (σ₂ s) = γ s) →
    (∀ n, ∀ s ∈ Set.Icc (t n) (t (n + 1)), γ s ∈ LTB.baseSet (idx n)) →
    (∀ n, ∀ s ∈ Set.Icc (t n) (t (n + 1)),
      HasHorizontalVelocityAt LTB A (idx n) σ₁ (t n) (t (n + 1)) s) →
    (∀ n, ∀ s ∈ Set.Icc (t n) (t (n + 1)),
      HasHorizontalVelocityAt LTB A (idx n) σ₂ (t n) (t (n + 1)) s) →
    ∀ s ∈ Set.Icc (0 : ℝ) 1, σ₁ s = σ₂ s

theorem horizontalLift_deriv_existence [CompleteSpace E]
    (LTB : LocallyTrivialPrincipalBundle (Multiplicative E) P M ι)
    {γ : ℝ → M} (hγ : Continuous γ)
    (A : ι → ℝ → (E →L[ℝ] E)) (Mb : ι → NNReal)
    (hA : ∀ i t, ‖A i t‖ ≤ ((Mb i : ℝ)))
    (hcont : ∀ (i : ι) (x : E), Continuous (fun t => -(A i t x)))
    (p₀ : P) (hp₀ : LTB.proj p₀ = γ 0) :
    HorizontalLiftDerivExistenceProperty LTB A γ p₀ := by
  obtain ⟨t, idx, c, σ, ht0, hmono, hfin, hσ0, hwin, hsol, hchart, hcov⟩ :=
    exists_bundle_horizontalLift_from LTB hγ A Mb hA hcont p₀ hp₀
  refine ⟨t, idx, σ, ht0, hmono, hfin, hσ0, hcov, hwin, ?_⟩
  intro n s hs
  have hagree : ∀ u ∈ Set.Icc (t n) (t (n + 1)),
      fibreCoordPath LTB (idx n) σ u = Multiplicative.toAdd (c n u) := by
    intro u hu
    show Multiplicative.toAdd ((LTB.triv (idx n)).coord (σ u))
      = Multiplicative.toAdd (c n u)
    rw [hchart n u hu,
      PrincipalBundle.LocalTrivialization.coord_chartPoint _ _ (hwin n u hu)]
  show HasDerivWithinAt (fibreCoordPath LTB (idx n) σ)
      (-(A (idx n) s (fibreCoordPath LTB (idx n) σ s))) (Set.Icc (t n) (t (n + 1))) s
  rw [hagree s hs]
  exact (hsol n s hs).congr_of_mem hagree hs

theorem horizontalLift_deriv_uniqueness
    (LTB : LocallyTrivialPrincipalBundle (Multiplicative E) P M ι)
    (A : ι → ℝ → (E →L[ℝ] E)) (Mb : ι → NNReal)
    (hA : ∀ i t, ‖A i t‖ ≤ ((Mb i : ℝ)))
    (γ : ℝ → M) :
    HorizontalLiftDerivUniquenessProperty LTB A γ := by
  intro t idx σ₁ σ₂ ht0 hmono hfin hstart hcov₁ hcov₂ hpatch hhor₁ hhor₂
  obtain ⟨N, hN⟩ := hfin
  have htmem : ∀ n, t n ∈ Set.Icc (0 : ℝ) 1 := by
    intro n
    constructor
    · simpa [ht0] using hmono (Nat.zero_le n)
    · rcases le_total n N with h | h
      · calc t n ≤ t N := hmono h
          _ = 1 := hN N le_rfl
      · exact le_of_eq (hN n h)
  have hwin_sub : ∀ n, Set.Icc (t n) (t (n + 1)) ⊆ Set.Icc (0 : ℝ) 1 := by
    intro n s hs
    exact ⟨le_trans (htmem n).1 hs.1, le_trans hs.2 (htmem (n + 1)).2⟩
  have hwindow : ∀ n, σ₁ (t n) = σ₂ (t n) →
      ∀ s ∈ Set.Icc (t n) (t (n + 1)), σ₁ s = σ₂ s := by
    intro n hseam s hs
    have hcoord :=
      coord_unique_on_window LTB A Mb hA (idx n) (t n) (t (n + 1))
        (hhor₁ n) (hhor₂ n)
        (congrArg (LTB.triv (idx n)).coord hseam) s hs
    have hs01 := hwin_sub n hs
    have hproj₁ : LTB.proj (σ₁ s) = γ s := hcov₁ s hs01
    have hproj₂ : LTB.proj (σ₂ s) = γ s := hcov₂ s hs01
    exact (LTB.triv (idx n)).eq_of_coord_eq
      (by rw [hproj₁]; exact hpatch n s hs)
      (hproj₁.trans hproj₂.symm) hcoord
  have hseam : ∀ n, σ₁ (t n) = σ₂ (t n) := by
    intro n
    induction n with
    | zero => simpa [ht0] using hstart
    | succ m ih =>
        exact hwindow m ih (t (m + 1))
          ⟨hmono (Nat.le_succ m), le_rfl⟩
  intro s hs
  classical
  have hex : ∃ k, s ≤ t k := ⟨N, by rw [hN N le_rfl]; exact hs.2⟩
  obtain ⟨n, hlo, hhi⟩ : ∃ n, t n ≤ s ∧ s ≤ t (n + 1) := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    ·
      have hs0 : s ≤ t 0 := h0 ▸ Nat.find_spec hex
      have hst0 : s = t 0 := le_antisymm hs0 (by simpa [ht0] using hs.1)
      refine ⟨0, le_of_eq hst0.symm, ?_⟩
      calc s = t 0 := hst0
        _ ≤ t 1 := hmono (Nat.zero_le 1)
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
      have hupper : s ≤ t (m + 1) := by
        have := Nat.find_spec hex
        rwa [hm] at this
      have hlower : ¬ s ≤ t m := Nat.find_min hex (by omega)
      exact ⟨m, (not_le.mp hlower).le, hupper⟩
  exact hwindow n (hseam n) s ⟨hlo, hhi⟩

end ReplacementStatements

end PhysProof

namespace PhysProof

example : (-(3 : ℝ)) ∈
    horizontalVelocitySlice (fun (_ : Unit) (_ : ℝ) => (1 : ℝ →L[ℝ] ℝ)) () 0 3 := by
  rw [mem_horizontalVelocitySlice_iff]
  simp

example : (0 : ℝ) ∉
    horizontalVelocitySlice (fun (_ : Unit) (_ : ℝ) => (1 : ℝ →L[ℝ] ℝ)) () 0 3 := by
  rw [mem_horizontalVelocitySlice_iff]
  norm_num

assert_no_sorry mem_horizontalVelocitySlice_iff
assert_no_sorry horizontalVelocity_forall_iff_solOde
assert_no_sorry velocity_mem_horizontalVelocitySlice
assert_no_sorry solOde_unique_on_window
assert_no_sorry coord_unique_on_window
assert_no_sorry derivative_horizontality_certifies_motion

assert_pure_kernel mem_horizontalVelocitySlice_iff
assert_pure_kernel horizontalVelocity_forall_iff_solOde
assert_pure_kernel velocity_mem_horizontalVelocitySlice
assert_pure_kernel solOde_unique_on_window
assert_pure_kernel coord_unique_on_window
assert_pure_kernel derivative_horizontality_certifies_motion
assert_no_sorry horizontalLift_deriv_uniqueness
assert_pure_kernel horizontalLift_deriv_uniqueness
assert_no_sorry horizontalLift_deriv_existence
assert_pure_kernel horizontalLift_deriv_existence

assert_not_axiom_matching horizontalLift_deriv_existence uses
  "PhysProof.horizontalLift_ode_existence"
assert_not_axiom_matching horizontalLift_deriv_existence uses
  "PhysProof.horizontalLift_ode_uniqueness"

assert_not_axiom_matching solOde_unique_on_window uses
  "PhysProof.horizontalLift_ode_uniqueness"
assert_not_axiom_matching solOde_unique_on_window uses
  "PhysProof.horizontalLift_ode_existence"

end PhysProof
