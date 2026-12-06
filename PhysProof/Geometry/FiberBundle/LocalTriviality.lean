import PhysProof.Geometry.FiberBundle.PrincipalBundle
import PhysProof.Topology.StacksCoreCover
import PhysProof.Util.AssertPureKernel
import Mathlib.Topology.UnitInterval
import Mathlib.Util.AssertNoSorry

/-! Local Triviality (principal bundle charts) — Local trivializations of a principal G-bundle, indexed open cover, chart transitions and the cocycle law. -/

namespace PhysProof

open scoped unitInterval

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {P : Type*} [TopologicalSpace P] [MulAction G P]
variable {M : Type*} [TopologicalSpace M]

structure PrincipalBundle.LocalTrivialization
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P : Type*} [TopologicalSpace P] [MulAction G P]
    {M : Type*} [TopologicalSpace M]
    (PB : PrincipalBundle G P M) (U : Set M) where
  toFun : P → M × G
  invFun : M × G → P
  open_baseSet : IsOpen U
  proj_toFun : ∀ p : P, PB.proj p ∈ U → (toFun p).1 = PB.proj p
  proj_invFun : ∀ x ∈ U, ∀ g : G, PB.proj (invFun (x, g)) = x
  left_inv : ∀ p : P, PB.proj p ∈ U → invFun (toFun p) = p
  right_inv : ∀ x ∈ U, ∀ g : G, toFun (invFun (x, g)) = (x, g)
  continuousOn_toFun : ContinuousOn toFun (PB.proj ⁻¹' U)
  continuousOn_invFun : ContinuousOn invFun (U ×ˢ (Set.univ : Set G))
  equivariant : ∀ (g : G) (p : P), PB.proj p ∈ U →
    toFun (g • p) = ((toFun p).1, g * (toFun p).2)

namespace PrincipalBundle.LocalTrivialization

variable {PB : PrincipalBundle G P M} {U U₁ U₂ U₃ V : Set M}

def coord (e : PB.LocalTrivialization U) (p : P) : G := (e.toFun p).2

def sect (e : PB.LocalTrivialization U) (x : M) : P := e.invFun (x, 1)

@[simp]
theorem coord_def (e : PB.LocalTrivialization U) (p : P) : e.coord p = (e.toFun p).2 := rfl

@[simp]
theorem sect_def (e : PB.LocalTrivialization U) (x : M) : e.sect x = e.invFun (x, 1) := rfl

theorem proj_sect (e : PB.LocalTrivialization U) {x : M} (hx : x ∈ U) :
    PB.proj (e.sect x) = x :=
  e.proj_invFun x hx 1

theorem coord_sect (e : PB.LocalTrivialization U) {x : M} (hx : x ∈ U) :
    e.coord (e.sect x) = 1 := by
  simp only [coord, sect]
  rw [e.right_inv x hx 1]

theorem coord_smul (e : PB.LocalTrivialization U) (g : G) {p : P} (hp : PB.proj p ∈ U) :
    e.coord (g • p) = g * e.coord p := by
  simp only [coord]
  rw [e.equivariant g p hp]

theorem smul_sect (e : PB.LocalTrivialization U) {p : P} (hp : PB.proj p ∈ U) :
    e.coord p • e.sect (PB.proj p) = p := by
  have hproj : PB.proj (e.sect (PB.proj p)) = PB.proj p := e.proj_sect hp
  obtain ⟨h, hh, -⟩ := PB.fiber_is_torsor (e.sect (PB.proj p)) p hproj
  have hcoord : e.coord (h • e.sect (PB.proj p)) = h * e.coord (e.sect (PB.proj p)) :=
    e.coord_smul h (by rw [hproj]; exact hp)
  rw [hh, e.coord_sect hp, mul_one] at hcoord
  rw [hcoord]
  exact hh

theorem division_eq_coord (e : PB.LocalTrivialization U) {p q : P} (hp : PB.proj p ∈ U)
    (hpq : PB.proj p = PB.proj q) : PB.division (p, q) = e.coord q * (e.coord p)⁻¹ := by
  have h := e.coord_smul (PB.division (p, q)) hp
  rw [PB.division_smul hpq] at h
  rw [h, mul_inv_cancel_right]

theorem eq_of_coord_eq (e : PB.LocalTrivialization U) {p q : P} (hp : PB.proj p ∈ U)
    (hpq : PB.proj p = PB.proj q) (hc : e.coord p = e.coord q) : p = q := by
  have hq : PB.proj q ∈ U := hpq ▸ hp
  rw [← e.smul_sect hp, ← e.smul_sect hq, hc, hpq]

theorem continuousOn_coord (e : PB.LocalTrivialization U) :
    ContinuousOn e.coord (PB.proj ⁻¹' U) :=
  continuous_snd.comp_continuousOn e.continuousOn_toFun

theorem continuousOn_sect (e : PB.LocalTrivialization U) : ContinuousOn e.sect U := by
  have h : ContinuousOn (fun x : M => (x, (1 : G))) U :=
    (continuous_id.prodMk continuous_const).continuousOn
  exact e.continuousOn_invFun.comp h (fun x hx => ⟨hx, Set.mem_univ _⟩)

def toLocalSection (e : PB.LocalTrivialization U) : PB.LocalSection U where
  toFun := fun x _ => e.sect x
  in_fiber := fun _ hx => e.proj_sect hx

theorem localSection_exists (e : PB.LocalTrivialization U) :
    ∃ sigma : M → P, (∀ x ∈ U, PB.proj (sigma x) = x) ∧ ContinuousOn sigma U :=
  ⟨e.sect, fun _ hx => e.proj_sect hx, e.continuousOn_sect⟩

def restrict (e : PB.LocalTrivialization U) (V : Set M) (hV : IsOpen V) (hVU : V ⊆ U) :
    PB.LocalTrivialization V where
  toFun := e.toFun
  invFun := e.invFun
  open_baseSet := hV
  proj_toFun := fun p hp => e.proj_toFun p (hVU hp)
  proj_invFun := fun x hx g => e.proj_invFun x (hVU hx) g
  left_inv := fun p hp => e.left_inv p (hVU hp)
  right_inv := fun x hx g => e.right_inv x (hVU hx) g
  continuousOn_toFun := e.continuousOn_toFun.mono (Set.preimage_mono hVU)
  continuousOn_invFun := e.continuousOn_invFun.mono (Set.prod_mono hVU (subset_refl _))
  equivariant := fun g p hp => e.equivariant g p (hVU hp)

@[simp]
theorem restrict_coord (e : PB.LocalTrivialization U) (V : Set M) (hV : IsOpen V)
    (hVU : V ⊆ U) (p : P) : (e.restrict V hV hVU).coord p = e.coord p := rfl

@[simp]
theorem restrict_sect (e : PB.LocalTrivialization U) (V : Set M) (hV : IsOpen V)
    (hVU : V ⊆ U) (x : M) : (e.restrict V hV hVU).sect x = e.sect x := rfl

def transition (e₁ : PB.LocalTrivialization U₁) (e₂ : PB.LocalTrivialization U₂)
    (x : M) : G :=
  e₂.coord (e₁.sect x)

theorem coord_eq_coord_mul_transition (e₁ : PB.LocalTrivialization U₁)
    (e₂ : PB.LocalTrivialization U₂) {p : P} (h₁ : PB.proj p ∈ U₁) (h₂ : PB.proj p ∈ U₂) :
    e₂.coord p = e₁.coord p * transition e₁ e₂ (PB.proj p) := by
  have hs : PB.proj (e₁.sect (PB.proj p)) ∈ U₂ := by rw [e₁.proj_sect h₁]; exact h₂
  calc e₂.coord p
      = e₂.coord (e₁.coord p • e₁.sect (PB.proj p)) := by rw [e₁.smul_sect h₁]
    _ = e₁.coord p * e₂.coord (e₁.sect (PB.proj p)) := e₂.coord_smul _ hs
    _ = e₁.coord p * transition e₁ e₂ (PB.proj p) := rfl

@[simp]
theorem transition_self (e : PB.LocalTrivialization U) {x : M} (hx : x ∈ U) :
    transition e e x = 1 :=
  e.coord_sect hx

theorem transition_cocycle (e₁ : PB.LocalTrivialization U₁)
    (e₂ : PB.LocalTrivialization U₂) (e₃ : PB.LocalTrivialization U₃)
    {x : M} (h₁ : x ∈ U₁) (h₂ : x ∈ U₂) (h₃ : x ∈ U₃) :
    transition e₁ e₂ x * transition e₂ e₃ x = transition e₁ e₃ x := by
  have hproj : PB.proj (e₁.sect x) = x := e₁.proj_sect h₁
  have h := coord_eq_coord_mul_transition e₂ e₃ (p := e₁.sect x)
    (by rw [hproj]; exact h₂) (by rw [hproj]; exact h₃)
  rw [hproj] at h
  exact h.symm

theorem transition_mul_transition_symm (e₁ : PB.LocalTrivialization U₁)
    (e₂ : PB.LocalTrivialization U₂) {x : M} (h₁ : x ∈ U₁) (h₂ : x ∈ U₂) :
    transition e₁ e₂ x * transition e₂ e₁ x = 1 := by
  rw [transition_cocycle e₁ e₂ e₁ h₁ h₂ h₁]
  exact transition_self e₁ h₁

theorem continuousOn_transition (e₁ : PB.LocalTrivialization U₁)
    (e₂ : PB.LocalTrivialization U₂) :
    ContinuousOn (transition e₁ e₂) (U₁ ∩ U₂) := by
  have h1 : ContinuousOn e₁.sect (U₁ ∩ U₂) :=
    e₁.continuousOn_sect.mono Set.inter_subset_left
  have hmaps : Set.MapsTo e₁.sect (U₁ ∩ U₂) (PB.proj ⁻¹' U₂) := by
    intro x hx
    simp only [Set.mem_preimage, e₁.proj_sect hx.1]
    exact hx.2
  exact e₂.continuousOn_coord.comp h1 hmaps

theorem sect_eq_transition_smul (e₁ : PB.LocalTrivialization U₁)
    (e₂ : PB.LocalTrivialization U₂) {x : M} (h₁ : x ∈ U₁) (h₂ : x ∈ U₂) :
    e₁.sect x = transition e₁ e₂ x • e₂.sect x := by
  have hproj : PB.proj (e₁.sect x) = x := e₁.proj_sect h₁
  have h := e₂.smul_sect (p := e₁.sect x) (by rw [hproj]; exact h₂)
  rw [hproj] at h
  exact h.symm

theorem transition_eq_transitionFunction (e₁ : PB.LocalTrivialization U₁)
    (e₂ : PB.LocalTrivialization U₂) {x : M} (h₁ : x ∈ U₁) (h₂ : x ∈ U₂) :
    transition e₁ e₂ x
      = PB.transitionFunction U₂ U₁ e₂.toLocalSection e₁.toLocalSection x ⟨h₂, h₁⟩ := by
  have hfib : PB.proj (e₂.sect x) = PB.proj (e₁.sect x) := by
    rw [e₂.proj_sect h₂, e₁.proj_sect h₁]
  have huniq := (PB.fiber_is_torsor (e₂.sect x) (e₁.sect x) hfib).choose_spec.2
  exact huniq _ (sect_eq_transition_smul e₁ e₂ h₁ h₂).symm

end PrincipalBundle.LocalTrivialization

def PrincipalBundle.Trivialization.toLocalTrivialization {PB : PrincipalBundle G P M}
    (t : PB.Trivialization) : PB.LocalTrivialization (Set.univ : Set M) where
  toFun := t.toHomeomorph
  invFun := t.toHomeomorph.symm
  open_baseSet := isOpen_univ
  proj_toFun := fun p _ => t.proj_commutes p
  proj_invFun := fun x _ g => by
    rw [← t.proj_commutes, t.toHomeomorph.apply_symm_apply]
  left_inv := fun p _ => t.toHomeomorph.symm_apply_apply p
  right_inv := fun x _ g => t.toHomeomorph.apply_symm_apply (x, g)
  continuousOn_toFun := t.toHomeomorph.continuous.continuousOn
  continuousOn_invFun := t.toHomeomorph.symm.continuous.continuousOn
  equivariant := fun g p _ => t.equivariant g p

structure LocallyTrivialPrincipalBundle (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (P : Type*) [TopologicalSpace P] [MulAction G P]
    (M : Type*) [TopologicalSpace M] (ι : Type*)
    extends PrincipalBundle G P M where
  baseSet : ι → Set M
  open_baseSet : ∀ i, IsOpen (baseSet i)
  cover : ⋃ i, baseSet i = Set.univ
  triv : ∀ i, toPrincipalBundle.LocalTrivialization (baseSet i)

namespace LocallyTrivialPrincipalBundle

variable {ι : Type*} (LTB : LocallyTrivialPrincipalBundle G P M ι)

theorem exists_mem_baseSet (x : M) : ∃ i, x ∈ LTB.baseSet i := by
  have hx : x ∈ (Set.univ : Set M) := Set.mem_univ x
  rw [← LTB.cover] at hx
  simpa using hx

theorem localSection_exists (i : ι) :
    ∃ sigma : M → P, (∀ x ∈ LTB.baseSet i, LTB.proj (sigma x) = x) ∧
      ContinuousOn sigma (LTB.baseSet i) :=
  (LTB.triv i).localSection_exists

theorem localSection_nonempty (i : ι) :
    Nonempty (LTB.toPrincipalBundle.LocalSection (LTB.baseSet i)) :=
  ⟨(LTB.triv i).toLocalSection⟩

theorem exists_mem_fiber_with_coord (i : ι) {x : M} (hx : x ∈ LTB.baseSet i) (g : G) :
    ∃ p : P, LTB.proj p = x ∧ (LTB.triv i).coord p = g :=
  ⟨g • (LTB.triv i).sect x, by
      rw [LTB.action_preserves_fiber, (LTB.triv i).proj_sect hx], by
      rw [(LTB.triv i).coord_smul g (by rw [(LTB.triv i).proj_sect hx]; exact hx),
        (LTB.triv i).coord_sect hx, mul_one]⟩

def transition (i j : ι) (x : M) : G :=
  PrincipalBundle.LocalTrivialization.transition (LTB.triv i) (LTB.triv j) x

theorem transition_cocycle {i j k : ι} {x : M} (hi : x ∈ LTB.baseSet i)
    (hj : x ∈ LTB.baseSet j) (hk : x ∈ LTB.baseSet k) :
    LTB.transition i j x * LTB.transition j k x = LTB.transition i k x :=
  PrincipalBundle.LocalTrivialization.transition_cocycle _ _ _ hi hj hk

theorem coord_eq_coord_mul_transition {i j : ι} {p : P} (hi : LTB.proj p ∈ LTB.baseSet i)
    (hj : LTB.proj p ∈ LTB.baseSet j) :
    (LTB.triv j).coord p = (LTB.triv i).coord p * LTB.transition i j (LTB.proj p) :=
  PrincipalBundle.LocalTrivialization.coord_eq_coord_mul_transition _ _ hi hj

theorem continuousOn_transition (i j : ι) :
    ContinuousOn (LTB.transition i j) (LTB.baseSet i ∩ LTB.baseSet j) :=
  PrincipalBundle.LocalTrivialization.continuousOn_transition _ _

theorem exists_subdivision_along_path (γ : ℝ → M) (hγ : Continuous γ) :
    ∃ (t : ℕ → ℝ) (idx : ℕ → ι),
      t 0 = 0 ∧ Monotone t ∧ (∃ N : ℕ, ∀ m ≥ N, t m = 1) ∧
      (∀ n, t n ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ n, ∀ s ∈ Set.Icc (t n) (t (n + 1)), γ s ∈ LTB.baseSet (idx n)) := by
  classical
  have hcont : Continuous (fun s : I => γ (s : ℝ)) := hγ.comp continuous_subtype_val
  have hopen : ∀ i, IsOpen ((fun s : I => γ (s : ℝ)) ⁻¹' LTB.baseSet i) :=
    fun i => (LTB.open_baseSet i).preimage hcont
  have hcover : (Set.univ : Set I) ⊆ ⋃ i, (fun s : I => γ (s : ℝ)) ⁻¹' LTB.baseSet i := by
    intro s _
    obtain ⟨i, hi⟩ := LTB.exists_mem_baseSet (γ (s : ℝ))
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨t, ht0, htmono, ⟨N, hN⟩, hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval hopen hcover
  choose idx hidx using hsub
  refine ⟨fun n => (t n : ℝ), idx, ?_, ?_, ⟨N, ?_⟩, ?_, ?_⟩
  · show ((t 0 : I) : ℝ) = 0
    rw [ht0]
    exact Set.Icc.coe_zero
  · exact fun a b hab => htmono hab
  · intro m hm
    show ((t m : I) : ℝ) = 1
    rw [hN m hm]
    exact Set.Icc.coe_one
  · exact fun n => (t n).2
  · intro n s hs
    have hs0 : (0 : ℝ) ≤ s := le_trans (t n).2.1 hs.1
    have hs1 : s ≤ 1 := le_trans hs.2 (t (n + 1)).2.2
    exact hidx n (show (⟨s, ⟨hs0, hs1⟩⟩ : I) ∈ Set.Icc (t n) (t (n + 1)) from ⟨hs.1, hs.2⟩)

theorem seam_mem_overlap {t : ℕ → ℝ} {idx : ℕ → ι} {γ : ℝ → M} (htmono : Monotone t)
    (hwin : ∀ n, ∀ s ∈ Set.Icc (t n) (t (n + 1)), γ s ∈ LTB.baseSet (idx n)) (n : ℕ) :
    γ (t (n + 1)) ∈ LTB.baseSet (idx n) ∩ LTB.baseSet (idx (n + 1)) :=
  ⟨hwin n _ ⟨htmono (Nat.le_succ n), le_refl _⟩,
    hwin (n + 1) _ ⟨le_refl _, htmono (Nat.le_succ (n + 1))⟩⟩

theorem exists_relatively_compact_refinement [T2Space M] [CompactSpace M] :
    ∃ LTB' : LocallyTrivialPrincipalBundle G P M ι,
      LTB'.toPrincipalBundle = LTB.toPrincipalBundle ∧
      (∀ i, closure (LTB'.baseSet i) ⊆ LTB.baseSet i) ∧
      (∀ i p, (LTB'.triv i).coord p = (LTB.triv i).coord p) ∧
      (∀ i x, (LTB'.triv i).sect x = (LTB.triv i).sect x) := by
  obtain ⟨V, hVopen, hVcov, hVcl⟩ :=
    PhysProof.Topology.StacksCoreCover.relatively_compact_refinement
      LTB.baseSet LTB.open_baseSet LTB.cover
  refine ⟨{
    toPrincipalBundle := LTB.toPrincipalBundle
    baseSet := V
    open_baseSet := hVopen
    cover := hVcov
    triv := fun i => (LTB.triv i).restrict (V i) (hVopen i) (subset_closure.trans (hVcl i))
  }, rfl, hVcl, fun _ _ => rfl, fun _ _ => rfl⟩

end LocallyTrivialPrincipalBundle

def PrincipalBundle.Trivialization.toLocallyTrivial {PB : PrincipalBundle G P M}
    (t : PB.Trivialization) : LocallyTrivialPrincipalBundle G P M Unit where
  toPrincipalBundle := PB
  baseSet := fun _ => Set.univ
  open_baseSet := fun _ => isOpen_univ
  cover := Set.iUnion_const _
  triv := fun _ => t.toLocalTrivialization

theorem PrincipalBundle.IsTrivializable.locallyTrivial {PB : PrincipalBundle G P M}
    (h : PB.IsTrivializable) :
    ∃ LTB : LocallyTrivialPrincipalBundle G P M Unit, LTB.toPrincipalBundle = PB :=
  h.elim fun t => ⟨t.toLocallyTrivial, rfl⟩

end PhysProof

namespace PhysProof
assert_no_sorry PrincipalBundle.LocalTrivialization.proj_sect
assert_no_sorry PrincipalBundle.LocalTrivialization.coord_sect
assert_no_sorry PrincipalBundle.LocalTrivialization.coord_smul
assert_no_sorry PrincipalBundle.LocalTrivialization.smul_sect
assert_no_sorry PrincipalBundle.LocalTrivialization.division_eq_coord
assert_no_sorry PrincipalBundle.LocalTrivialization.eq_of_coord_eq
assert_no_sorry PrincipalBundle.LocalTrivialization.continuousOn_coord
assert_no_sorry PrincipalBundle.LocalTrivialization.continuousOn_sect
assert_no_sorry PrincipalBundle.LocalTrivialization.toLocalSection
assert_no_sorry PrincipalBundle.LocalTrivialization.localSection_exists
assert_no_sorry PrincipalBundle.LocalTrivialization.restrict
assert_no_sorry PrincipalBundle.LocalTrivialization.transition
assert_no_sorry PrincipalBundle.LocalTrivialization.coord_eq_coord_mul_transition
assert_no_sorry PrincipalBundle.LocalTrivialization.transition_self
assert_no_sorry PrincipalBundle.LocalTrivialization.transition_cocycle
assert_no_sorry PrincipalBundle.LocalTrivialization.transition_mul_transition_symm
assert_no_sorry PrincipalBundle.LocalTrivialization.continuousOn_transition
assert_no_sorry PrincipalBundle.LocalTrivialization.sect_eq_transition_smul
assert_no_sorry PrincipalBundle.LocalTrivialization.transition_eq_transitionFunction
assert_no_sorry PrincipalBundle.Trivialization.toLocalTrivialization
assert_no_sorry LocallyTrivialPrincipalBundle.exists_mem_baseSet
assert_no_sorry LocallyTrivialPrincipalBundle.localSection_exists
assert_no_sorry LocallyTrivialPrincipalBundle.localSection_nonempty
assert_no_sorry LocallyTrivialPrincipalBundle.exists_mem_fiber_with_coord
assert_no_sorry LocallyTrivialPrincipalBundle.transition_cocycle
assert_no_sorry LocallyTrivialPrincipalBundle.coord_eq_coord_mul_transition
assert_no_sorry LocallyTrivialPrincipalBundle.continuousOn_transition
assert_no_sorry LocallyTrivialPrincipalBundle.exists_subdivision_along_path
assert_no_sorry LocallyTrivialPrincipalBundle.seam_mem_overlap
assert_no_sorry LocallyTrivialPrincipalBundle.exists_relatively_compact_refinement
assert_pure_kernel LocallyTrivialPrincipalBundle.exists_relatively_compact_refinement
assert_no_sorry PrincipalBundle.Trivialization.toLocallyTrivial
assert_no_sorry PrincipalBundle.IsTrivializable.locallyTrivial

section Probes

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def probeUnitBundle : PrincipalBundle G G Unit where
  proj := fun _ => ()
  proj_continuous := continuous_const
  proj_surjective := fun _ => ⟨1, rfl⟩
  action_continuous := continuous_mul
  action_preserves_fiber := fun _ _ => rfl
  action_free := fun p g h => by
    have h' : g * p = 1 * p := by rw [one_mul]; simpa [smul_eq_mul] using h
    exact mul_right_cancel h'
  action_transitive := fun p q _ => ⟨q * p⁻¹, by simp [smul_eq_mul]⟩
  division_continuous := ⟨fun pq => pq.2 * pq.1⁻¹,
    (continuous_snd.mul continuous_fst.inv).continuousOn, fun p q _ => by simp [smul_eq_mul]⟩

def probeUnitTrivialization : (probeUnitBundle (G := G)).Trivialization where
  toHomeomorph :=
    { toFun := fun g => ((), g)
      invFun := Prod.snd
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_const.prodMk continuous_id
      continuous_invFun := continuous_snd }
  proj_commutes := fun _ => rfl
  equivariant := fun _ _ => rfl

example : LocallyTrivialPrincipalBundle G G Unit Unit :=
  (probeUnitTrivialization (G := G)).toLocallyTrivial

example (g : G) :
    ((probeUnitTrivialization (G := G)).toLocallyTrivial.triv ()).coord g = g := rfl

example :
    (probeUnitTrivialization (G := G)).toLocallyTrivial.transition () () () = 1 :=
  PrincipalBundle.LocalTrivialization.transition_self _ (Set.mem_univ _)

example (γ : ℝ → Unit) (hγ : Continuous γ) :
    ∃ (t : ℕ → ℝ) (idx : ℕ → Unit),
      t 0 = 0 ∧ Monotone t ∧ (∃ N : ℕ, ∀ m ≥ N, t m = 1) ∧
      (∀ n, t n ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ n, ∀ s ∈ Set.Icc (t n) (t (n + 1)),
        γ s ∈ (probeUnitTrivialization (G := G)).toLocallyTrivial.baseSet (idx n)) :=
  (probeUnitTrivialization (G := G)).toLocallyTrivial.exists_subdivision_along_path γ hγ

example {P : Type*} [TopologicalSpace P] [MulAction G P] {M : Type*} [TopologicalSpace M]
    {PB : PrincipalBundle G P M} {U V : Set M} (e : PB.LocalTrivialization U)
    (hV : IsOpen V) (hVU : V ⊆ U) (p : P) :
    (e.restrict V hV hVU).coord p = e.coord p := rfl

example {P : Type*} [TopologicalSpace P] [MulAction G P] {M : Type*} [TopologicalSpace M]
    {ι : Type*} (LTB : LocallyTrivialPrincipalBundle G P M ι) :
    HasContinuousDivision G LTB.proj :=
  hasContinuousDivision_of_local_coords LTB.proj LTB.proj_continuous LTB.baseSet
    LTB.open_baseSet LTB.exists_mem_baseSet (fun i => (LTB.triv i).coord)
    (fun i => (LTB.triv i).continuousOn_coord) (fun i g _ hp => (LTB.triv i).coord_smul g hp)
    LTB.action_transitive

example :
    ∃ LTB' : LocallyTrivialPrincipalBundle G G Unit Unit,
      LTB'.toPrincipalBundle = (probeUnitTrivialization (G := G)).toLocallyTrivial.toPrincipalBundle ∧
      (∀ i, closure (LTB'.baseSet i) ⊆ (probeUnitTrivialization (G := G)).toLocallyTrivial.baseSet i) ∧
      (∀ i p, (LTB'.triv i).coord p = ((probeUnitTrivialization (G := G)).toLocallyTrivial.triv i).coord p) ∧
      (∀ i x, (LTB'.triv i).sect x = ((probeUnitTrivialization (G := G)).toLocallyTrivial.triv i).sect x) :=
  (probeUnitTrivialization (G := G)).toLocallyTrivial.exists_relatively_compact_refinement

end Probes
end PhysProof
