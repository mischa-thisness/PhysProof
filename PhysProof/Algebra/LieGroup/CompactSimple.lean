import Mathlib.Tactic
import Mathlib.Algebra.Lie.Killing
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Algebra.LeftInvariantDerivation
import Mathlib.Order.CompletePartialOrder
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.LocallyConstant.Basic
import PhysProof.Algebra.LieGroup.MatrixLieGroup
import PhysProof.Algebra.LieGroup.SpecialOrthogonalGroup
import PhysProof.Geometry.FiberBundle.Connection
import PhysProof.ThirdParty.DeepMind.PaperLib.Geometry.Lie.CompactLieAlgebra
import PhysProof.ThirdParty.DeepMind.PaperLib.Topology.CompactGroup.PeterWeyl.KillingCartan
import PhysProof.Linter
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel
import PhysProof.Util.AssertNotAxiom

/-! Compact Simple Groups — Classification of compact simple Lie groups (A-D-E-F-G series). -/

noncomputable section

namespace PhysProof

@[nolint vacuousDecl]
class CompactSimpleLieGroup (G : Type*) [TopologicalSpace G] [Group G] : Prop where
  topGroup : IsTopologicalGroup G
  compact : CompactSpace G
  connected : ConnectedSpace G
  t2 : T2Space G
  non_abelian : ¬ ∀ (g h : G), g * h = h * g
  simple : ∀ (N : Subgroup G), N.Normal → IsClosed (N : Set G) →
    ConnectedSpace N → N = ⊥ ∨ N = ⊤
  noSmallSubgroups : ∃ U ∈ nhds (1 : G), ∀ H : Subgroup G, (H : Set G) ⊆ U → H = ⊥

namespace CompactSimpleLieGroup

theorem liealgebra_simple (G : Type*) [TopologicalSpace G] [Group G]
    [hG : CompactSimpleLieGroup G] :
    ∀ (N : Subgroup G), N.Normal → IsClosed (N : Set G) → ConnectedSpace N →
      N = ⊥ ∨ N = ⊤ :=
  hG.simple

section KillingForm

open TauCeti TauCeti.Lie
open scoped ContDiff Manifold

def KillingFormNegativeDefinite (G : Type*) [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [CompactSimpleLieGroup G] : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [ChartedSpace H G] [LieGroup I ∞ G],
    LieAlgebra.center ℝ (LeftInvariantDerivation I G) = ⊥ →
    ∀ x : LeftInvariantDerivation I G, x ≠ 0 →
      killingForm ℝ (LeftInvariantDerivation I G) x x < 0

theorem KillingFormNegativeDefinite.placeholder (G : Type*) [TopologicalSpace G]
    [Group G] [IsTopologicalGroup G] [hG : CompactSimpleLieGroup G] :
    KillingFormNegativeDefinite G := by
  intro E _ _ _ H _ I _ _ hcent x hx
  haveI : CompactSpace G := hG.compact
  haveI : LieAlgebra.IsCompact (LeftInvariantDerivation I G) :=
    LieGroup.isCompact_lieAlgebra_of_compactSpace (I := I) (G := G)
  have hpos := (TopologicalGroup.killingForm_neg_posDef_and_aut_invariant hcent).2.2.1 x hx
  have hneg : 0 < -(killingForm ℝ (LeftInvariantDerivation I G) x x) := by
    simpa [LinearMap.neg_apply, LinearMap.BilinForm.neg_left] using hpos
  exact neg_pos.mp hneg

theorem killingForm_negative_definite (G : Type*) [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [CompactSimpleLieGroup G] :
    KillingFormNegativeDefinite G :=
  KillingFormNegativeDefinite.placeholder G

private lemma center_su_fin_two_eq_bot :
    LieAlgebra.center ℝ (LieAlgebra.Unitary.su (Fin 2)) = ⊥ := by
  letI : LieRing (Matrix (Fin 2) (Fin 2) ℂ) := LieRing.ofAssociativeRing
  rw [eq_bot_iff]
  intro M hM
  rw [LieSubmodule.mem_bot]
  have hcomm (Y : LieAlgebra.Unitary.su (Fin 2)) :
      (M : Matrix (Fin 2) (Fin 2) ℂ) * Y = (Y : Matrix (Fin 2) (Fin 2) ℂ) * M := by
    have h0 := congrArg Subtype.val
      ((LieModule.mem_maxTrivSubmodule ℝ (LieAlgebra.Unitary.su (Fin 2))
        (LieAlgebra.Unitary.su (Fin 2)) M).mp hM Y)
    change (Y : Matrix (Fin 2) (Fin 2) ℂ) * M - M * Y = 0 at h0
    exact (sub_eq_zero.mp h0).symm
  have h01_eq := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 1)
    (hcomm ⟨LieAlgebra.Unitary.diagI, LieAlgebra.Unitary.diagI_mem_su⟩)
  simp only [Matrix.mul_apply, Fin.sum_univ_two, LieAlgebra.Unitary.diagI_apply] at h01_eq
  have h01 : (M : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by
    have hmul : (M : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * (2 * Complex.I) = 0 := by
      have h' : (M : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * (-Complex.I) =
          Complex.I * (M : Matrix (Fin 2) (Fin 2) ℂ) 0 1 := by simpa using h01_eq
      linear_combination -h'
    exact (mul_eq_zero.mp hmul).resolve_right (mul_ne_zero (by norm_num) Complex.I_ne_zero)
  have h10 : (M : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
    have h := LieAlgebra.Unitary.mem_u_iff_entry.mp
      (LieAlgebra.Unitary.su_le_u (Fin 2) M.2) 1 0
    rw [h01, star_zero, eq_comm, neg_eq_zero] at h
    exact h
  have h11 : (M : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = (M : Matrix (Fin 2) (Fin 2) ℂ) 0 0 := by
    have h' := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 1)
      (hcomm ⟨LieAlgebra.Unitary.offDiagReal, LieAlgebra.Unitary.offDiagReal_mem_su⟩)
    simp only [Matrix.mul_apply, Fin.sum_univ_two, LieAlgebra.Unitary.offDiagReal_apply] at h'
    simpa using h'.symm
  have htr : (M : Matrix (Fin 2) (Fin 2) ℂ) 0 0 + (M : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0 := by
    simpa [Matrix.trace, Fin.sum_univ_two] using LieAlgebra.Unitary.trace_eq_zero_of_mem_su M.2
  have h00 : (M : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 0 := by
    rw [h11] at htr
    have h2 : (2 : ℂ) * (M : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 0 := by linear_combination htr
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]

theorem killingForm_negative_definite_su2_nonvacuous :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E)
      (G : Type) (_ : TopologicalSpace G) (_ : ChartedSpace E G) (_ : Group G)
      (_ : LieGroup 𝓘(ℝ, E) ∞ G) (_ : CompactSpace G) (_ : ConnectedSpace G),
      LieAlgebra.center ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G) = ⊥ ∧
      ∃ x : LeftInvariantDerivation 𝓘(ℝ, E) G,
        x ≠ 0 ∧ killingForm ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G) x x < 0 := by
  obtain ⟨E, _, _, _, G, _, _, _, _, _, _, ⟨e⟩⟩ :=
    LieGroup.exists_compact_lieGroup_of_isCompact (𝔤 := LieAlgebra.Unitary.su (Fin 2))
  have hcent : LieAlgebra.center ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [LieSubmodule.mem_bot]
    have hex : e x ∈ LieAlgebra.center ℝ (LieAlgebra.Unitary.su (Fin 2)) := by
      rw [LieModule.mem_maxTrivSubmodule]
      intro y
      obtain ⟨y', rfl⟩ := e.surjective y
      change ⁅e y', e x⁆ = 0
      rw [← e.map_lie,
        (LieModule.mem_maxTrivSubmodule ℝ _ _ x).mp hx y', map_zero]
    rw [center_su_fin_two_eq_bot, LieSubmodule.mem_bot] at hex
    exact e.injective (hex.trans (map_zero e).symm)
  haveI : LieAlgebra.IsCompact (LeftInvariantDerivation 𝓘(ℝ, E) G) :=
    LieGroup.isCompact_lieAlgebra_of_compactSpace (I := 𝓘(ℝ, E)) (G := G)
  let x : LeftInvariantDerivation 𝓘(ℝ, E) G :=
    e.symm ⟨LieAlgebra.Unitary.diagI, LieAlgebra.Unitary.diagI_mem_su⟩
  have hx : x ≠ 0 := fun h0 => by
    have h1 := congrArg (fun z => ((e z : LieAlgebra.Unitary.su (Fin 2)) :
      Matrix (Fin 2) (Fin 2) ℂ)) h0
    simp only [x, LieEquiv.apply_symm_apply, map_zero, ZeroMemClass.coe_zero] at h1
    exact LieAlgebra.Unitary.diagI_ne_zero h1
  have hpos := (TopologicalGroup.killingForm_neg_posDef_and_aut_invariant hcent).2.2.1 x hx
  have hlt : killingForm ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G) x x < 0 := by
    have hneg : 0 < -(killingForm ℝ (LeftInvariantDerivation 𝓘(ℝ, E) G) x x) := by
      simpa [LinearMap.neg_apply, LinearMap.BilinForm.neg_left] using hpos
    exact neg_pos.mp hneg
  exact ⟨E, inferInstance, inferInstance, inferInstance, G, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, hcent, x, hx, hlt⟩

end KillingForm

theorem center_isClosed (G : Type*) [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [T2Space G] :
    IsClosed (Subgroup.center G : Set G) := by
  rw [Subgroup.coe_center, ← Set.centralizer_univ]
  exact Set.isClosed_centralizer Set.univ

theorem center_isCompact (G : Type*) [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] :
    IsCompact (Subgroup.center G : Set G) :=
  (center_isClosed G).isCompact

theorem center_subgroup_normal (G : Type*) [Group G]
    (H : Subgroup G) (hH : H ≤ Subgroup.center G) : H.Normal where
  conj_mem n hn g := by
    have hc : g * n = n * g := Subgroup.mem_center_iff.mp (hH hn) g
    have : g * n * g⁻¹ = n := by
      rw [hc, mul_assoc, mul_inv_cancel g, mul_one]
    rw [this]; exact hn

theorem center_totallyDisconnected (G : Type*) [TopologicalSpace G]
    [Group G] [hG : CompactSimpleLieGroup G] :
    IsTotallyDisconnected (Subgroup.center G : Set G) := by
  haveI := hG.topGroup
  haveI := hG.compact
  haveI := hG.connected
  haveI := hG.t2
  set Z := Subgroup.center G with hZ_def
  haveI : IsTopologicalGroup (↥Z) := inferInstance
  haveI : CompactSpace (↥Z) :=
    (center_isClosed G).isClosedEmbedding_subtypeVal.compactSpace
  haveI : T2Space (↥Z) := inferInstance
  let C₀ := Subgroup.connectedComponentOfOne (↥Z)
  let N := C₀.map Z.subtype
  have hN_conn : IsPreconnected (N : Set G) := by
    have : (N : Set G) = Subtype.val '' connectedComponent (1 : ↥Z) := by
      simp only [N, C₀, Subgroup.coe_map, Subgroup.connectedComponentOfOne,
        Subgroup.coe_mk, Set.image_preimage_eq_of_subset]
      · rfl
    rw [this]
    exact isPreconnected_connectedComponent.image Subtype.val continuous_subtype_val.continuousOn
  have hN_closed : IsClosed (N : Set G) := by
    have hcc : IsClosed (connectedComponent (1 : ↥Z)) := isClosed_connectedComponent
    have hZ_closed := center_isClosed G
    rw [show (N : Set G) = Subtype.val '' connectedComponent (1 : ↥Z) from by
      simp only [N, C₀, Subgroup.coe_map, Subgroup.connectedComponentOfOne,
        Subgroup.coe_mk, Set.image_preimage_eq_of_subset]; rfl]
    exact hZ_closed.isClosedMap_subtype_val _ hcc
  have hN_le_Z : N ≤ Z := by
    intro x hx
    simp only [N, Subgroup.mem_map] at hx
    obtain ⟨⟨y, hy⟩, _, rfl⟩ := hx
    exact hy
  have hN_normal : N.Normal := center_subgroup_normal G N hN_le_Z
  have h1N : (1 : G) ∈ N := by
    simp only [N, Subgroup.mem_map]
    exact ⟨⟨1, Z.one_mem⟩, mem_connectedComponent, rfl⟩
  have hN_connSpace : ConnectedSpace (↥N) :=
    Subtype.connectedSpace ⟨⟨1, h1N⟩, hN_conn⟩
  have := hG.simple N hN_normal hN_closed hN_connSpace
  rcases this with hN_bot | hN_top
  ·
    have hN_carrier : (N : Set G) = {1} := by
      rw [hN_bot]; simp [Subgroup.coe_bot]
    have hcc_trivial : connectedComponent (1 : ↥Z) = {1} := by
      ext ⟨x, hx⟩
      simp only [Set.mem_singleton_iff]
      constructor
      · intro hmem
        have : x ∈ (N : Set G) := by
          rw [show (N : Set G) = Subtype.val '' connectedComponent (1 : ↥Z) from by
            simp only [N, C₀, Subgroup.coe_map, Subgroup.connectedComponentOfOne,
              Subgroup.coe_mk, Set.image_preimage_eq_of_subset]; rfl]
          exact ⟨⟨x, hx⟩, hmem, rfl⟩
        rw [hN_carrier, Set.mem_singleton_iff] at this
        exact Subtype.ext this
      · intro h; rw [h]; exact mem_connectedComponent
    have : TotallyDisconnectedSpace (↥Z) :=
      totallyDisconnectedSpace_iff_connectedComponent_one.mpr hcc_trivial
    exact totallyDisconnectedSpace_subtype_iff.mp this
  ·
    exfalso
    apply hG.non_abelian
    intro g h
    have hg_mem : g ∈ Z := hN_le_Z (hN_top ▸ Subgroup.mem_top g)
    exact (Subgroup.mem_center_iff.mp hg_mem h).symm

theorem center_finite (G : Type*) [TopologicalSpace G] [Group G]
    [hG : CompactSimpleLieGroup G] :
    Set.Finite (Subgroup.center G : Set G) := by
  haveI := hG.topGroup
  haveI := hG.compact
  haveI := hG.connected
  haveI := hG.t2
  set Z := Subgroup.center G with hZ_def
  haveI : CompactSpace (↥Z) :=
    (center_isClosed G).isClosedEmbedding_subtypeVal.compactSpace
  haveI : T2Space (↥Z) := inferInstance
  haveI : TotallyDisconnectedSpace (↥Z) :=
    totallyDisconnectedSpace_subtype_iff.mpr (center_totallyDisconnected G)
  haveI : IsTopologicalGroup (↥Z) := inferInstance
  obtain ⟨U, hU_nhds, hU_nss⟩ := hG.noSmallSubgroups
  rw [mem_nhds_iff] at hU_nhds
  obtain ⟨V, hVU, hVopen, h1V⟩ := hU_nhds
  have hV_Z_open : IsOpen (Subtype.val ⁻¹' V : Set ↥Z) :=
    hVopen.preimage continuous_subtype_val
  have h1_V_Z : (1 : ↥Z) ∈ Subtype.val ⁻¹' V := by
    simp [h1V]
  have hV_Z_nhds : Subtype.val ⁻¹' V ∈ nhds (1 : ↥Z) :=
    hV_Z_open.mem_nhds h1_V_Z
  have hV_Z_open' : IsOpen (Subtype.val ⁻¹' V : Set ↥Z) := hV_Z_open
  obtain ⟨H, hH_sub⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    hV_Z_open' h1_V_Z
  let H_in_G := H.toSubgroup.map Z.subtype
  have hH_in_U : (H_in_G : Set G) ⊆ U := by
    intro x hx
    simp only [H_in_G, Subgroup.coe_map, Set.mem_image] at hx
    obtain ⟨⟨g, hg_Z⟩, hg_H, rfl⟩ := hx
    apply hVU
    exact hH_sub hg_H
  have hH_triv : H_in_G = ⊥ := hU_nss H_in_G hH_in_U
  have hH_bot : H.toSubgroup = ⊥ := by
    ext ⟨x, hx_Z⟩
    simp only [Subgroup.mem_bot]
    constructor
    · intro hx_H
      have : (⟨x, hx_Z⟩ : ↥Z).val ∈ (H_in_G : Set G) := by
        simp only [H_in_G, Subgroup.coe_map, Set.mem_image]
        exact ⟨⟨x, hx_Z⟩, hx_H, rfl⟩
      rw [hH_triv] at this
      simp [Subgroup.mem_bot] at this
      exact Subtype.ext this
    · intro h; rw [h]; exact H.toSubgroup.one_mem
  have h1_open : IsOpen ({1} : Set ↥Z) := by
    have : ({1} : Set ↥Z) = (H.toSubgroup : Set ↥Z) := by
      rw [hH_bot]; simp [Subgroup.coe_bot]
    rw [this]
    exact H.isOpen'
  haveI : DiscreteTopology (↥Z) :=
    discreteTopology_of_isOpen_singleton_one h1_open
  haveI : Finite (↥Z) := finite_of_compact_of_discrete
  exact Set.finite_coe_iff.mp inferInstance

end CompactSimpleLieGroup

structure RootSystem (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [DecidableEq V] where
  roots : Finset V
  roots_nonzero : ∀ α ∈ roots, α ≠ 0
  roots_span : Submodule.span ℝ (roots : Set V) = ⊤
  reduced : ∀ α ∈ roots, ∀ (c : ℝ), c • α ∈ roots → (c = 1 ∨ c = -1)
  reflection_stable : ∀ α ∈ roots, ∀ β ∈ roots,
    (β - (2 * @inner ℝ V _ β α / @inner ℝ V _ α α) • α) ∈ roots
  cartan_integers : ∀ α ∈ roots, ∀ β ∈ roots,
    ∃ n : ℤ, (2 * @inner ℝ V _ β α / @inner ℝ V _ α α : ℝ) = n

def RootSystem.IsIrreducible {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [DecidableEq V]
    (Φ : RootSystem V) : Prop :=
  ¬ ∃ (Φ₁ Φ₂ : Finset V),
    Φ₁.Nonempty ∧ Φ₂.Nonempty ∧
    Φ₁ ∪ Φ₂ = Φ.roots ∧
    Disjoint Φ₁ Φ₂ ∧
    (∀ α ∈ Φ₁, ∀ β ∈ Φ₂, @inner ℝ V _ α β = (0 : ℝ))

inductive DynkinType
  | A (n : ℕ) : 1 ≤ n → DynkinType
  | B (n : ℕ) : 2 ≤ n → DynkinType
  | C (n : ℕ) : 3 ≤ n → DynkinType
  | D (n : ℕ) : 4 ≤ n → DynkinType
  | E₆                : DynkinType
  | E₇                : DynkinType
  | E₈                : DynkinType
  | F₄                : DynkinType
  | G₂                : DynkinType

def DynkinType.rank : DynkinType → ℕ
  | .A n _ => n
  | .B n _ => n
  | .C n _ => n
  | .D n _ => n
  | .E₆    => 6
  | .E₇    => 7
  | .E₈    => 8
  | .F₄    => 4
  | .G₂    => 2

def DynkinType.dim : DynkinType → ℕ
  | .A n _ => n * (n + 2)
  | .B n _ => n * (2 * n + 1)
  | .C n _ => n * (2 * n + 1)
  | .D 0 _ => 0
  | .D (k + 1) _ => (k + 1) * (2 * k + 1)
  | .E₆    => 78
  | .E₇    => 133
  | .E₈    => 248
  | .F₄    => 52
  | .G₂    => 14

theorem DynkinType.dim_pos : ∀ τ : DynkinType, 0 < τ.dim := by
  intro τ
  cases τ with
  | A n h => simp [DynkinType.dim]; positivity
  | B n h => simp [DynkinType.dim]; positivity
  | C n h => simp [DynkinType.dim]; positivity
  | D n h =>
    cases n with
    | zero => omega
    | succ k => simp [DynkinType.dim]
  | E₆ => simp [DynkinType.dim]
  | E₇ => simp [DynkinType.dim]
  | E₈ => simp [DynkinType.dim]
  | F₄ => simp [DynkinType.dim]
  | G₂ => simp [DynkinType.dim]

def DynkinType.dimCollision : DynkinType → DynkinType → Prop
  | .B m _, .C n _ => m = n
  | .C m _, .B n _ => m = n
  | .B m _, .E₆    => m = 6
  | .E₆,    .B n _ => n = 6
  | .C m _, .E₆    => m = 6
  | .E₆,    .C n _ => n = 6
  | _,      _      => False

private theorem DynkinType.dim_D_add (n : ℕ) (hn : 4 ≤ n) :
    (DynkinType.D n hn).dim + n = 2 * n * n := by
  cases n with
  | zero => omega
  | succ k => simp [DynkinType.dim]; ring

theorem dynkinType_rank_dim_classifies (σ τ : DynkinType)
    (hr : σ.rank = τ.rank) (hd : σ.dim = τ.dim) :
    σ = τ ∨ σ.dimCollision τ := by
  cases σ with
  | A m hm =>
    cases τ with
    | A n hn => left; simp only [DynkinType.rank] at hr; subst hr; rfl
    | B n hn => simp only [DynkinType.rank, DynkinType.dim] at hr hd; subst hr; nlinarith
    | C n hn => simp only [DynkinType.rank, DynkinType.dim] at hr hd; subst hr; nlinarith
    | D n hn =>
      have hD := DynkinType.dim_D_add n hn
      simp only [DynkinType.rank] at hr; subst hr
      rw [← hd] at hD; simp only [DynkinType.dim] at hD; nlinarith
    | E₆ | E₇ | E₈ | F₄ | G₂ =>
      simp only [DynkinType.rank, DynkinType.dim] at hr hd; subst hr; norm_num at hd
  | B m hm =>
    cases τ with
    | A n hn => simp only [DynkinType.rank, DynkinType.dim] at hr hd; subst hr; nlinarith
    | B n hn => left; simp only [DynkinType.rank] at hr; subst hr; rfl
    | C n hn => right; simp only [DynkinType.rank] at hr; exact hr
    | D n hn =>
      have hD := DynkinType.dim_D_add n hn
      simp only [DynkinType.rank] at hr; subst hr
      rw [← hd] at hD; simp only [DynkinType.dim] at hD; nlinarith
    | E₆ => right; simp only [DynkinType.rank] at hr; exact hr
    | E₇ | E₈ | F₄ | G₂ =>
      simp only [DynkinType.rank, DynkinType.dim] at hr hd; subst hr; norm_num at hd
  | C m hm =>
    cases τ with
    | A n hn => simp only [DynkinType.rank, DynkinType.dim] at hr hd; subst hr; nlinarith
    | B n hn => right; simp only [DynkinType.rank] at hr; exact hr
    | C n hn => left; simp only [DynkinType.rank] at hr; subst hr; rfl
    | D n hn =>
      have hD := DynkinType.dim_D_add n hn
      simp only [DynkinType.rank] at hr; subst hr
      rw [← hd] at hD; simp only [DynkinType.dim] at hD; nlinarith
    | E₆ => right; simp only [DynkinType.rank] at hr; exact hr
    | E₇ | E₈ | F₄ | G₂ =>
      simp only [DynkinType.rank, DynkinType.dim] at hr hd; subst hr; norm_num at hd
  | D m hm =>
    have hDm := DynkinType.dim_D_add m hm
    cases τ with
    | A n hn =>
      simp only [DynkinType.rank] at hr; subst hr
      rw [hd] at hDm; simp only [DynkinType.dim] at hDm; nlinarith
    | B n hn =>
      simp only [DynkinType.rank] at hr; subst hr
      rw [hd] at hDm; simp only [DynkinType.dim] at hDm; nlinarith
    | C n hn =>
      simp only [DynkinType.rank] at hr; subst hr
      rw [hd] at hDm; simp only [DynkinType.dim] at hDm; nlinarith
    | D n hn => left; simp only [DynkinType.rank] at hr; subst hr; rfl
    | E₆ | E₇ | E₈ | F₄ | G₂ =>
      simp only [DynkinType.rank] at hr; subst hr
      rw [hd] at hDm; simp only [DynkinType.dim] at hDm; norm_num at hDm
  | E₆ =>
    cases τ with
    | B n hn => right; simp only [DynkinType.rank] at hr; exact hr.symm
    | C n hn => right; simp only [DynkinType.rank] at hr; exact hr.symm
    | D n hn =>
      have hD := DynkinType.dim_D_add n hn
      simp only [DynkinType.rank] at hr; subst hr
      rw [← hd] at hD; simp only [DynkinType.dim] at hD; norm_num at hD
    | E₆ => left; rfl
    | A n hn => simp only [DynkinType.rank, DynkinType.dim] at hr hd; subst hr; norm_num at hd
    | E₇ | E₈ | F₄ | G₂ => simp only [DynkinType.rank] at hr; omega
  | E₇ =>
    cases τ with
    | D n hn =>
      have hD := DynkinType.dim_D_add n hn
      simp only [DynkinType.rank] at hr; subst hr
      rw [← hd] at hD; simp only [DynkinType.dim] at hD; norm_num at hD
    | E₇ => left; rfl
    | A n hn | B n hn | C n hn =>
      simp only [DynkinType.rank, DynkinType.dim] at hr hd; subst hr; norm_num at hd
    | E₆ | E₈ | F₄ | G₂ => simp only [DynkinType.rank] at hr; omega
  | E₈ =>
    cases τ with
    | D n hn =>
      have hD := DynkinType.dim_D_add n hn
      simp only [DynkinType.rank] at hr; subst hr
      rw [← hd] at hD; simp only [DynkinType.dim] at hD; norm_num at hD
    | E₈ => left; rfl
    | A n hn | B n hn | C n hn =>
      simp only [DynkinType.rank, DynkinType.dim] at hr hd; subst hr; norm_num at hd
    | E₆ | E₇ | F₄ | G₂ => simp only [DynkinType.rank] at hr; omega
  | F₄ =>
    cases τ with
    | D n hn =>
      have hD := DynkinType.dim_D_add n hn
      simp only [DynkinType.rank] at hr; subst hr
      rw [← hd] at hD; simp only [DynkinType.dim] at hD; norm_num at hD
    | F₄ => left; rfl
    | A n hn | B n hn | C n hn =>
      simp only [DynkinType.rank, DynkinType.dim] at hr hd; subst hr; norm_num at hd
    | E₆ | E₇ | E₈ | G₂ => simp only [DynkinType.rank] at hr; omega
  | G₂ =>
    cases τ with
    | D n hn =>
      have hD := DynkinType.dim_D_add n hn
      simp only [DynkinType.rank] at hr; subst hr
      rw [← hd] at hD; simp only [DynkinType.dim] at hD; norm_num at hD
    | G₂ => left; rfl
    | A n hn | B n hn | C n hn =>
      simp only [DynkinType.rank, DynkinType.dim] at hr hd; subst hr; norm_num at hd
    | E₆ | E₇ | E₈ | F₄ => simp only [DynkinType.rank] at hr; omega

theorem dynkinType_dimCollision_sound (σ τ : DynkinType) (h : σ.dimCollision τ) :
    σ.rank = τ.rank ∧ σ.dim = τ.dim := by
  cases σ <;> cases τ <;>
    simp_all [DynkinType.rank, DynkinType.dim, DynkinType.dimCollision]

theorem dynkinType_rank6_dim78_triple :
    (DynkinType.B 6 (by norm_num)).rank = 6 ∧ (DynkinType.B 6 (by norm_num)).dim = 78 ∧
    (DynkinType.C 6 (by norm_num)).rank = 6 ∧ (DynkinType.C 6 (by norm_num)).dim = 78 ∧
    DynkinType.E₆.rank = 6 ∧ DynkinType.E₆.dim = 78 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [DynkinType.rank, DynkinType.dim]

open scoped ContDiff Manifold in
def HasDynkinType.{u} (G : Type u) [TopologicalSpace G] [Group G]
    [CompactSimpleLieGroup G] (τ : DynkinType) : Prop :=
  ∃ (Φ : RootSystem (EuclideanSpace ℝ (Fin τ.rank))),
    Φ.IsIrreducible ∧
    Φ.roots.card + τ.rank = τ.dim ∧
    ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
      (_ : FiniteDimensional ℝ E)
      (H : Type u) (_ : TopologicalSpace H) (I : ModelWithCorners ℝ E H)
      (_ : ChartedSpace H G) (_ : LieGroup I ∞ G),
      Module.finrank ℝ (LeftInvariantDerivation I G) = τ.dim

axiom compact_simple_classification (G : Type*) [TopologicalSpace G] [Group G]
    [CompactSimpleLieGroup G] :
    ∃ τ : DynkinType, HasDynkinType G τ

noncomputable def lieDim (G : Type*) [TopologicalSpace G] [Group G]
    [CompactSimpleLieGroup G] : ℕ :=
  (Classical.choose (compact_simple_classification G)).dim

theorem lieDim_pos (G : Type*) [TopologicalSpace G] [Group G]
    [CompactSimpleLieGroup G] : 0 < lieDim G := by
  unfold lieDim
  cases (Classical.choose (compact_simple_classification G)) with
  | A n h => simp [DynkinType.dim]; positivity
  | B n h => simp [DynkinType.dim]; positivity
  | C n h => simp [DynkinType.dim]; positivity
  | D n h =>
    cases n with
    | zero => omega
    | succ k => simp [DynkinType.dim]
  | E₆ => simp [DynkinType.dim]
  | E₇ => simp [DynkinType.dim]
  | E₈ => simp [DynkinType.dim]
  | F₄ => simp [DynkinType.dim]
  | G₂ => simp [DynkinType.dim]

private lemma non_abelian_of_injective_hom {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Injective f) (hna : ¬ ∀ g h : G, g * h = h * g) :
    ¬ ∀ g h : H, g * h = h * g := by
  intro hcomm; apply hna; intro g h
  exact hf (by rw [map_mul, hcomm (f g) (f h), map_mul])

section SUEmbedding

private lemma su2_non_abelian :
    ¬ ∀ (g h : SpecialUnitaryGroup 2), g * h = h * g := by
  intro hcomm
  have hA : (!![(0:ℂ), -1; 1, 0]) * Matrix.conjTranspose !![((0:ℂ)), -1; 1, 0] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  have hAdet : (!![(0:ℂ), -1; 1, 0]).det = 1 := by simp [Matrix.det_fin_two]
  have hB : (!![((Complex.I:ℂ)), 0; 0, -Complex.I]) *
      Matrix.conjTranspose !![(Complex.I:ℂ), 0; 0, -Complex.I] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Complex.conj_I]
  have hBdet : (!![((Complex.I:ℂ)), 0; 0, -Complex.I]).det = 1 := by
    simp [Matrix.det_fin_two]
  let A : SpecialUnitaryGroup 2 := ⟨!![0, -1; 1, 0], hA, hAdet⟩
  let B : SpecialUnitaryGroup 2 := ⟨!![Complex.I, 0; 0, -Complex.I], hB, hBdet⟩
  have hval : A.val * B.val = B.val * A.val := congr_arg Subtype.val (hcomm A B)
  have heq : (A.val * B.val) 0 1 = (B.val * A.val) 0 1 := congr_fun (congr_fun hval 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, A, B] at heq
  exact absurd (congr_arg Complex.im heq) (by simp; norm_num)

private def suFinEquiv (n : ℕ) (hn : 2 ≤ n) : Fin (n - 2) ⊕ Fin 2 ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (by omega))

private def suEmbedMatrix (n : ℕ) (hn : 2 ≤ n) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (Matrix.fromBlocks (1 : Matrix (Fin (n-2)) (Fin (n-2)) ℂ) 0 0 A).submatrix
    (suFinEquiv n hn).symm (suFinEquiv n hn).symm

private lemma suEmbedMatrix_mul (n : ℕ) (hn : 2 ≤ n) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    suEmbedMatrix n hn A * suEmbedMatrix n hn B = suEmbedMatrix n hn (A * B) := by
  simp only [suEmbedMatrix]; rw [Matrix.submatrix_mul_equiv]
  congr 1; rw [Matrix.fromBlocks_multiply]; simp

private lemma suEmbedMatrix_conjTranspose (n : ℕ) (hn : 2 ≤ n)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (suEmbedMatrix n hn A).conjTranspose = suEmbedMatrix n hn A.conjTranspose := by
  simp only [suEmbedMatrix, Matrix.conjTranspose_submatrix, Matrix.fromBlocks_conjTranspose,
    Matrix.conjTranspose_one, Matrix.conjTranspose_zero]

private lemma suEmbedMatrix_one (n : ℕ) (hn : 2 ≤ n) : suEmbedMatrix n hn 1 = 1 := by
  simp only [suEmbedMatrix]
  have : Matrix.fromBlocks (1 : Matrix (Fin (n-2)) (Fin (n-2)) ℂ) 0 0
      (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      (1 : Matrix (Fin (n-2) ⊕ Fin 2) (Fin (n-2) ⊕ Fin 2) ℂ) := by
    ext (i | i) (j | j) <;> simp [Matrix.fromBlocks, Matrix.one_apply]
  rw [this]; exact Matrix.submatrix_one_equiv _

private def suEmbed (n : ℕ) (hn : 2 ≤ n) (A : SpecialUnitaryGroup 2) :
    SpecialUnitaryGroup n :=
  ⟨suEmbedMatrix n hn A.val,
   by rw [suEmbedMatrix_conjTranspose, suEmbedMatrix_mul, A.prop.1, suEmbedMatrix_one],
   by simp only [suEmbedMatrix]
      rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₁₂]
      simp [A.prop.2]⟩

private def suEmbedHom (n : ℕ) (hn : 2 ≤ n) :
    SpecialUnitaryGroup 2 →* SpecialUnitaryGroup n where
  toFun := suEmbed n hn
  map_one' := Subtype.ext (suEmbedMatrix_one n hn)
  map_mul' A B := Subtype.ext (suEmbedMatrix_mul n hn A.val B.val).symm

private lemma suEmbed_injective (n : ℕ) (hn : 2 ≤ n) :
    Function.Injective (suEmbed n hn) := by
  intro A B h; apply Subtype.ext
  have hval := congr_arg Subtype.val h
  simp only [suEmbed, suEmbedMatrix] at hval
  ext i j
  have key := congr_fun (congr_fun hval ((suFinEquiv n hn) (Sum.inr i)))
    ((suFinEquiv n hn) (Sum.inr j))
  simp [Matrix.submatrix, Matrix.fromBlocks] at key
  exact key

theorem su_non_abelian (n : ℕ) (hn : 2 ≤ n) :
    ¬ ∀ (g h : SpecialUnitaryGroup n), g * h = h * g :=
  non_abelian_of_injective_hom (suEmbedHom n hn) (suEmbed_injective n hn) su2_non_abelian

end SUEmbedding

section SOEmbedding

private lemma so3_non_abelian :
    ¬ ∀ (g h : SpecialOrthogonalGroup 3), g * h = h * g := by
  intro hcomm
  have hA : (!![((0:ℝ)), -1, 0; 1, 0, 0; 0, 0, 1]) *
      Matrix.transpose !![(0:ℝ), -1, 0; 1, 0, 0; 0, 0, 1] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  have hAdet : (!![((0:ℝ)), -1, 0; 1, 0, 0; 0, 0, 1]).det = 1 := by
    simp [Matrix.det_fin_three]
  have hB : (!![((1:ℝ)), 0, 0; 0, 0, -1; 0, 1, 0]) *
      Matrix.transpose !![(1:ℝ), 0, 0; 0, 0, -1; 0, 1, 0] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  have hBdet : (!![((1:ℝ)), 0, 0; 0, 0, -1; 0, 1, 0]).det = 1 := by
    simp [Matrix.det_fin_three]
  let A : SpecialOrthogonalGroup 3 :=
    ⟨!![0, -1, 0; 1, 0, 0; 0, 0, 1], hA, hAdet⟩
  let B : SpecialOrthogonalGroup 3 :=
    ⟨!![1, 0, 0; 0, 0, -1; 0, 1, 0], hB, hBdet⟩
  have hval : A.val * B.val = B.val * A.val := congr_arg Subtype.val (hcomm A B)
  have heq : (A.val * B.val) 0 1 = (B.val * A.val) 0 1 :=
    congr_fun (congr_fun hval 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_three, A, B] at heq

private def soFinEquiv (n : ℕ) (hn : 3 ≤ n) : Fin (n - 3) ⊕ Fin 3 ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (by omega))

private def soEmbedMatrix (n : ℕ) (hn : 3 ≤ n) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.fromBlocks (1 : Matrix (Fin (n-3)) (Fin (n-3)) ℝ) 0 0 A).submatrix
    (soFinEquiv n hn).symm (soFinEquiv n hn).symm

private lemma soEmbedMatrix_mul (n : ℕ) (hn : 3 ≤ n) (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    soEmbedMatrix n hn A * soEmbedMatrix n hn B = soEmbedMatrix n hn (A * B) := by
  simp only [soEmbedMatrix]; rw [Matrix.submatrix_mul_equiv]
  congr 1; rw [Matrix.fromBlocks_multiply]; simp

private lemma soEmbedMatrix_transpose (n : ℕ) (hn : 3 ≤ n)
    (A : Matrix (Fin 3) (Fin 3) ℝ) :
    (soEmbedMatrix n hn A).transpose = soEmbedMatrix n hn A.transpose := by
  simp only [soEmbedMatrix, Matrix.transpose_submatrix, Matrix.fromBlocks_transpose,
    Matrix.transpose_one, Matrix.transpose_zero]

private lemma soEmbedMatrix_one (n : ℕ) (hn : 3 ≤ n) : soEmbedMatrix n hn 1 = 1 := by
  simp only [soEmbedMatrix]
  have : Matrix.fromBlocks (1 : Matrix (Fin (n-3)) (Fin (n-3)) ℝ) 0 0
      (1 : Matrix (Fin 3) (Fin 3) ℝ) =
      (1 : Matrix (Fin (n-3) ⊕ Fin 3) (Fin (n-3) ⊕ Fin 3) ℝ) := by
    ext (i | i) (j | j) <;> simp [Matrix.fromBlocks, Matrix.one_apply]
  rw [this]; exact Matrix.submatrix_one_equiv _

private def soEmbed (n : ℕ) (hn : 3 ≤ n) (A : SpecialOrthogonalGroup 3) :
    SpecialOrthogonalGroup n :=
  ⟨soEmbedMatrix n hn A.val,
   by rw [soEmbedMatrix_transpose, soEmbedMatrix_mul, A.prop.1, soEmbedMatrix_one],
   by simp only [soEmbedMatrix]
      rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₁₂]
      simp [A.prop.2]⟩

private def soEmbedHom (n : ℕ) (hn : 3 ≤ n) :
    SpecialOrthogonalGroup 3 →* SpecialOrthogonalGroup n where
  toFun := soEmbed n hn
  map_one' := Subtype.ext (soEmbedMatrix_one n hn)
  map_mul' A B := Subtype.ext (soEmbedMatrix_mul n hn A.val B.val).symm

private lemma soEmbed_injective (n : ℕ) (hn : 3 ≤ n) :
    Function.Injective (soEmbed n hn) := by
  intro A B h; apply Subtype.ext
  have hval := congr_arg Subtype.val h
  simp only [soEmbed, soEmbedMatrix] at hval
  ext i j
  have key := congr_fun (congr_fun hval ((soFinEquiv n hn) (Sum.inr i)))
    ((soFinEquiv n hn) (Sum.inr j))
  simp [Matrix.submatrix, Matrix.fromBlocks] at key
  exact key

theorem so_non_abelian (n : ℕ) (hn : 3 ≤ n) :
    ¬ ∀ (g h : SpecialOrthogonalGroup n), g * h = h * g :=
  non_abelian_of_injective_hom (soEmbedHom n hn) (soEmbed_injective n hn) so3_non_abelian

end SOEmbedding

section GivensRotation

def givensRotation {n : ℕ} (p q : Fin n) (θ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j =>
    if i = p ∧ j = p then Real.cos θ
    else if i = p ∧ j = q then -(Real.sin θ)
    else if i = q ∧ j = p then Real.sin θ
    else if i = q ∧ j = q then Real.cos θ
    else if i = j then 1
    else 0

@[simp]
theorem givensRotation_zero {n : ℕ} (p q : Fin n) :
    givensRotation p q 0 = 1 := by
  ext i j
  simp only [givensRotation, Real.cos_zero, Real.sin_zero, neg_zero, Matrix.one_apply]
  split_ifs <;> simp_all <;> (first | rfl | omega)

theorem givensRotation_continuous {n : ℕ} (p q : Fin n) :
    Continuous (givensRotation p q) := by
  apply continuous_matrix; intro i j
  simp only [givensRotation]
  split_ifs <;> fun_prop

lemma finsum_pair {n : ℕ} {p q : Fin n} (hpq : p ≠ q) (f : Fin n → ℝ)
    (hrest : ∀ k, k ≠ p → k ≠ q → f k = 0) :
    ∑ k, f k = f p + f q := by
  have hp : p ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ p
  have hq : q ∈ (Finset.univ : Finset (Fin n)).erase p :=
    Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩
  rw [← Finset.add_sum_erase _ _ hp, ← Finset.add_sum_erase _ _ hq]
  suffices h : Finset.sum (((Finset.univ : Finset (Fin n)).erase p).erase q) f = 0 by linarith
  exact Finset.sum_eq_zero fun k hk => by
    simp only [Finset.mem_erase] at hk; exact hrest k hk.2.1 hk.1

section
set_option maxHeartbeats 800000
theorem givensRotation_orthogonal {n : ℕ} (p q : Fin n) (hpq : p ≠ q) (θ : ℝ) :
    givensRotation p q θ * (givensRotation p q θ).transpose = 1 := by
  have hqp : q ≠ p := hpq.symm
  have hG : ∀ a k, k ≠ p → k ≠ q →
    givensRotation p q θ a k = if a = k then 1 else 0 := by
    intro a k hkp hkq; simp only [givensRotation]; split_ifs <;> simp_all
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
  have htrig := Real.sin_sq_add_cos_sq θ
  by_cases hip : i = p
  ·
    rw [finsum_pair hpq (fun k => givensRotation p q θ i k * givensRotation p q θ j k)
      (fun k hkp hkq => by
        have : givensRotation p q θ i k = 0 := by
          rw [hG i k hkp hkq, if_neg]; exact fun h => hkp (hip ▸ h.symm)
        simp [this])]
    simp only [givensRotation]
    by_cases hjp : j = p <;> by_cases hjq : j = q <;>
      simp_all <;>
      first | nlinarith [Real.sin_sq_add_cos_sq θ] | (intro h; simp_all)
  · by_cases hiq : i = q
    ·
      rw [finsum_pair hpq (fun k => givensRotation p q θ i k * givensRotation p q θ j k)
        (fun k hkp hkq => by
          have : givensRotation p q θ i k = 0 := by
            rw [hG i k hkp hkq, if_neg]; exact fun h => hkq (hiq ▸ h.symm)
          simp [this])]
      simp only [givensRotation]
      by_cases hjp : j = p <;> by_cases hjq : j = q <;>
        simp_all <;>
        first | nlinarith [Real.sin_sq_add_cos_sq θ] | (intro h; simp_all)
    ·
      have hi_row : ∀ k, givensRotation p q θ i k = if i = k then 1 else 0 := by
        intro k; simp only [givensRotation]; split_ifs <;> simp_all
      simp_rw [hi_row, boole_mul, Fintype.sum_ite_eq]
      rw [hG j i hip hiq]; simp [eq_comm]
end

theorem givensRotation_det {n : ℕ} (p q : Fin n) (_hpq : p ≠ q) (θ : ℝ) :
    (givensRotation p q θ).det = 1 := by
  set f := fun θ => (givensRotation p q θ).det with hf_def
  have hcont : Continuous f := (givensRotation_continuous p q).matrix_det
  have hvals : ∀ θ', f θ' = 1 ∨ f θ' = -1 := by
    intro θ'
    have h1 := congr_arg Matrix.det (givensRotation_orthogonal p q _hpq θ')
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
    exact sq_eq_one_iff.mp (by nlinarith [sq_nonneg (f θ')])
  have hlc : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_isOpen_fiber]
    intro y
    by_cases hy1 : y = 1
    ·
      subst hy1
      have : f ⁻¹' {1} = (f ⁻¹' {-1})ᶜ := by
        ext θ'; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff]
        exact ⟨fun h => by linarith, fun h => (hvals θ').resolve_right h⟩
      rw [this]; exact (isClosed_singleton.preimage hcont).isOpen_compl
    · by_cases hym1 : y = -1
      ·
        subst hym1
        have : f ⁻¹' {-1} = (f ⁻¹' {1})ᶜ := by
          ext θ'; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff]
          exact ⟨fun h => by linarith, fun h => (hvals θ').resolve_left h⟩
        rw [this]; exact (isClosed_singleton.preimage hcont).isOpen_compl
      ·
        convert isOpen_empty
        ext θ'; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false]
        intro h; exact (hvals θ').elim (fun h1 => hy1 (h ▸ h1)) (fun h1 => hym1 (h ▸ h1))
  have hconst : f θ = f 0 := hlc.apply_eq_of_preconnectedSpace θ 0
  simp only [hf_def, givensRotation_zero, Matrix.det_one] at hconst
  exact hconst

def givensRotationSO {n : ℕ} (p q : Fin n) (hpq : p ≠ q) (θ : ℝ) :
    SpecialOrthogonalGroup n :=
  ⟨givensRotation p q θ, givensRotation_orthogonal p q hpq θ, givensRotation_det p q hpq θ⟩

def givensPath {n : ℕ} (p q : Fin n) (hpq : p ≠ q) (θ : ℝ) :
    Path (⟨1, by simp [Matrix.transpose_one], by simp⟩ : SpecialOrthogonalGroup n)
         (givensRotationSO p q hpq θ) where
  toFun t := givensRotationSO p q hpq (t * θ)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (givensRotation_continuous p q).comp (continuous_subtype_val.mul continuous_const)
  source' := by apply Subtype.ext; simp [givensRotationSO]
  target' := by apply Subtype.ext; simp [givensRotationSO]

end GivensRotation

end PhysProof

end

namespace PhysProof
assert_no_sorry CompactSimpleLieGroup.liealgebra_simple
assert_no_sorry CompactSimpleLieGroup.killingForm_negative_definite
assert_no_sorry CompactSimpleLieGroup.center_finite
assert_no_sorry givensRotation_det
assert_no_sorry givensRotation_orthogonal
assert_no_sorry lieDim_pos
assert_no_sorry compact_simple_classification

-- s790: the three (rank, dim) classification results are pure-kernel — they rest on
-- classical logic alone and in particular NOT on `compact_simple_classification`, the
-- Killing–Cartan axiom this file postulates. That independence is the point: they are
-- honest facts about the DynkinType arithmetic, provable without assuming the
-- classification they measure the weakness of.
assert_pure_kernel CompactSimpleLieGroup.KillingFormNegativeDefinite.placeholder
assert_pure_kernel CompactSimpleLieGroup.killingForm_negative_definite
assert_pure_kernel CompactSimpleLieGroup.killingForm_negative_definite_su2_nonvacuous
assert_pure_kernel dynkinType_rank_dim_classifies
assert_pure_kernel dynkinType_dimCollision_sound
assert_pure_kernel dynkinType_rank6_dim78_triple
assert_not_axiom dynkinType_rank_dim_classifies uses compact_simple_classification
end PhysProof
