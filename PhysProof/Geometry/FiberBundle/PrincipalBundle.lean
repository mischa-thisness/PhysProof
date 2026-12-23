import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.Sheaf.Basic
import Mathlib.Geometry.Manifold.VectorField.Pullback
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Util.AssertNoSorry

/-! Principal G-Bundles — Principal fiber bundles with structure group G and free transitive G-action on fibers. -/

namespace PhysProof

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {P : Type*} [TopologicalSpace P]
variable {M : Type*} [TopologicalSpace M]

def HasContinuousDivision (G : Type*) [Group G] [TopologicalSpace G]
    {P : Type*} [TopologicalSpace P] [MulAction G P] {M : Type*} (proj : P → M) : Prop :=
  ∃ δ : P × P → G, ContinuousOn δ {pq : P × P | proj pq.1 = proj pq.2} ∧
    ∀ p q : P, proj p = proj q → δ (p, q) • p = q

theorem hasContinuousDivision_of_local_coords
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P : Type*} [TopologicalSpace P] [MulAction G P] {M : Type*} [TopologicalSpace M]
    {ι : Type*} (proj : P → M) (hproj : Continuous proj)
    (U : ι → Set M) (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i)
    (c : ι → P → G) (hc : ∀ i, ContinuousOn (c i) (proj ⁻¹' U i))
    (hc_smul : ∀ i (g : G) (p : P), proj p ∈ U i → c i (g • p) = g * c i p)
    (htrans : ∀ p q : P, proj p = proj q → ∃ g : G, g • p = q) :
    HasContinuousDivision G proj := by
  classical
  let F : Set (P × P) := {pq | proj pq.1 = proj pq.2}
  let δ : P × P → G := fun pq =>
    if h : proj pq.1 = proj pq.2 then (htrans pq.1 pq.2 h).choose else 1
  have hδ : ∀ p q : P, proj p = proj q → δ (p, q) • p = q := by
    intro p q h
    simp only [δ, dif_pos h]
    exact (htrans p q h).choose_spec
  refine ⟨δ, ?_, hδ⟩
  intro pq hpq
  obtain ⟨i, hi⟩ := hcover (proj pq.1)
  let W : Set (P × P) := (proj ⁻¹' U i) ×ˢ (proj ⁻¹' U i)
  have hWopen : IsOpen W := ((hU i).preimage hproj).prod ((hU i).preimage hproj)
  have hpq' : proj pq.1 = proj pq.2 := hpq
  have hpqW : pq ∈ W := ⟨hi, show proj pq.2 ∈ U i by rw [← hpq']; exact hi⟩
  have heq : Set.EqOn δ (fun pq : P × P => c i pq.2 * (c i pq.1)⁻¹) (W ∩ F) := by
    rintro ⟨p, q⟩ ⟨⟨hp, -⟩, hF⟩
    have h1 := hc_smul i (δ (p, q)) p hp
    rw [hδ p q hF] at h1
    change δ (p, q) = c i q * (c i p)⁻¹
    rw [h1, mul_inv_cancel_right]
  have hform : ContinuousOn (fun pq : P × P => c i pq.2 * (c i pq.1)⁻¹) W :=
    ((hc i).comp continuous_snd.continuousOn (fun x (hx : x ∈ W) => hx.2)).mul
      ((hc i).comp continuous_fst.continuousOn (fun x (hx : x ∈ W) => hx.1)).inv
  have hon : ContinuousOn δ (W ∩ F) := (hform.mono Set.inter_subset_left).congr heq
  have hnhds : W ∩ F ∈ nhdsWithin pq F :=
    Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (hWopen.mem_nhds hpqW)) self_mem_nhdsWithin
  exact (hon pq ⟨hpqW, hpq⟩).mono_of_mem_nhdsWithin hnhds

structure PrincipalBundle (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (P : Type*) [TopologicalSpace P] [MulAction G P]
    (M : Type*) [TopologicalSpace M] where
  proj : P -> M
  proj_continuous : Continuous proj
  proj_surjective : Function.Surjective proj
  action_continuous : Continuous (fun gp : G × P => gp.1 • gp.2)
  action_preserves_fiber : ∀ (p : P) (g : G),
    proj (g • p) = proj p
  action_free : ∀ (p : P) (g : G),
    g • p = p -> g = 1
  action_transitive : ∀ (p q : P),
    proj p = proj q -> ∃ g : G, g • p = q
  division_continuous : HasContinuousDivision G proj

structure PrincipalBundle.LocalSection
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P : Type*} [TopologicalSpace P] [MulAction G P]
    {M : Type*} [TopologicalSpace M]
    (PB : PrincipalBundle G P M) (U : Set M) where
  toFun : ∀ x ∈ U, P
  in_fiber : ∀ (x : M) (hx : x ∈ U), PB.proj (toFun x hx) = x

namespace PrincipalBundle

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {P : Type*} [TopologicalSpace P] [MulAction G P]
variable {M : Type*} [TopologicalSpace M]
variable (PB : PrincipalBundle G P M)

theorem fiber_nonempty (x : M) : (PB.proj ⁻¹' {x}).Nonempty := by
  obtain ⟨p, hp⟩ := PB.proj_surjective x
  exact ⟨p, Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr hp)⟩

theorem fiber_is_torsor (p q : P) (hpq : PB.proj p = PB.proj q) :
    ∃! g : G, g • p = q := by
  obtain ⟨g, hg⟩ := PB.action_transitive p q hpq
  exact ⟨g, hg, fun g' hg' => by
    have h1 : (g⁻¹ * g') • p = p := by
      rw [mul_smul, hg']
      rw [← hg, ← mul_smul, inv_mul_cancel, one_smul]
    have h2 := PB.action_free p _ h1
    calc g' = g * (g⁻¹ * g') := by group
    _ = g * 1 := by rw [h2]
    _ = g := by group⟩

theorem stabilizer_trivial {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P : Type*} [TopologicalSpace P] [MulAction G P]
    {M : Type*} [TopologicalSpace M]
    (PB : PrincipalBundle G P M) (p : P) (g : G) (hg : g • p = p) : g = 1 :=
  PB.action_free p g hg

noncomputable def division : P × P → G := PB.division_continuous.choose

theorem division_smul {p q : P} (h : PB.proj p = PB.proj q) : PB.division (p, q) • p = q :=
  PB.division_continuous.choose_spec.2 p q h

theorem continuousOn_division :
    ContinuousOn PB.division {pq : P × P | PB.proj pq.1 = PB.proj pq.2} :=
  PB.division_continuous.choose_spec.1

theorem eq_division {p q : P} {g : G} (hg : g • p = q) : g = PB.division (p, q) := by
  have h : PB.proj p = PB.proj q := by rw [← hg, PB.action_preserves_fiber]
  exact (PB.fiber_is_torsor p q h).unique hg (PB.division_smul h)

noncomputable def transitionFunction (U V : Set M)
    (sigma_U : LocalSection PB U)
    (sigma_V : LocalSection PB V) : ∀ x ∈ U ∩ V, G := by
  intro x hx
  exact (PB.fiber_is_torsor (sigma_U.toFun x hx.1) (sigma_V.toFun x hx.2)
    (by rw [sigma_U.in_fiber x hx.1, sigma_V.in_fiber x hx.2])).choose

theorem transition_cocycle (U V W : Set M)
    (sigma_U : LocalSection PB U)
    (sigma_V : LocalSection PB V)
    (sigma_W : LocalSection PB W) :
    ∀ (x : M) (hx : x ∈ U ∩ V ∩ W),
      let g_UV := PB.transitionFunction U V sigma_U sigma_V x ⟨hx.1.1, hx.1.2⟩
      let g_VW := PB.transitionFunction V W sigma_V sigma_W x ⟨hx.1.2, hx.2⟩
      let g_UW := PB.transitionFunction U W sigma_U sigma_W x ⟨hx.1.1, hx.2⟩
      g_VW * g_UV = g_UW := by
  intro x hx
  simp only
  set pU := sigma_U.toFun x hx.1.1
  set pV := sigma_V.toFun x hx.1.2
  set pW := sigma_W.toFun x hx.2
  set g_UV := PB.transitionFunction U V sigma_U sigma_V x ⟨hx.1.1, hx.1.2⟩
  set g_VW := PB.transitionFunction V W sigma_V sigma_W x ⟨hx.1.2, hx.2⟩
  set g_UW := PB.transitionFunction U W sigma_U sigma_W x ⟨hx.1.1, hx.2⟩
  have hUV : g_UV • pU = pV :=
    (PB.fiber_is_torsor pU pV
      (by rw [sigma_U.in_fiber x hx.1.1, sigma_V.in_fiber x hx.1.2])).choose_spec.1
  have hVW : g_VW • pV = pW :=
    (PB.fiber_is_torsor pV pW
      (by rw [sigma_V.in_fiber x hx.1.2, sigma_W.in_fiber x hx.2])).choose_spec.1
  have hUW_unique : ∀ g' : G, g' • pU = pW → g' = g_UW :=
    (PB.fiber_is_torsor pU pW
      (by rw [sigma_U.in_fiber x hx.1.1, sigma_W.in_fiber x hx.2])).choose_spec.2
  exact hUW_unique _ (by rw [mul_smul, hUV, hVW])

end PrincipalBundle

structure PrincipalBundle.Trivialization
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P : Type*} [TopologicalSpace P] [MulAction G P]
    {M : Type*} [TopologicalSpace M]
    (PB : PrincipalBundle G P M) where
  toHomeomorph : Homeomorph P (M × G)
  proj_commutes : ∀ p : P, (toHomeomorph p).1 = PB.proj p
  equivariant : ∀ (g : G) (p : P),
    toHomeomorph (g • p) = ((toHomeomorph p).1, g * (toHomeomorph p).2)

def PrincipalBundle.IsTrivializable
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P : Type*} [TopologicalSpace P] [MulAction G P]
    {M : Type*} [TopologicalSpace M]
    (PB : PrincipalBundle G P M) : Prop :=
  Nonempty (PB.Trivialization)

theorem global_section_iff_trivial
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P : Type*} [TopologicalSpace P] [MulAction G P]
    {M : Type*} [TopologicalSpace M]
    (PB : PrincipalBundle G P M)
    (orbit_isOpenMap : ∀ p : P, IsOpenMap (fun g : G => g • p)) :
    (∃ sigma : C(M, P), ∀ x : M, PB.proj (sigma x) = x) ↔
    PB.IsTrivializable := by
  constructor
  · rintro ⟨sigma, hsigma⟩
    have hfib : ∀ p : P, PB.proj (sigma (PB.proj p)) = PB.proj p := fun p => hsigma _
    refine ⟨⟨⟨⟨fun p => (PB.proj p, PB.division (sigma (PB.proj p), p)),
      fun xg => xg.2 • sigma xg.1, fun p => PB.division_smul (hfib p), ?_⟩, ?_, ?_⟩,
      fun _ => rfl, fun g p => ?_⟩⟩
    · rintro ⟨x, g⟩
      have hx : PB.proj (g • sigma x) = x := by rw [PB.action_preserves_fiber, hsigma]
      refine Prod.ext hx ?_
      change PB.division (sigma (PB.proj (g • sigma x)), g • sigma x) = g
      rw [hx]
      exact (PB.eq_division rfl).symm
    · exact PB.proj_continuous.prodMk (PB.continuousOn_division.comp_continuous
        ((sigma.continuous.comp PB.proj_continuous).prodMk continuous_id) hfib)
    · exact PB.action_continuous.comp
        (continuous_snd.prodMk (sigma.continuous.comp continuous_fst))
    · refine Prod.ext (PB.action_preserves_fiber p g) ?_
      change PB.division (sigma (PB.proj (g • p)), g • p) =
        g * PB.division (sigma (PB.proj p), p)
      rw [PB.action_preserves_fiber]
      exact (PB.eq_division (by rw [mul_smul, PB.division_smul (hfib p)])).symm
  ·
    intro ⟨triv⟩
    refine ⟨⟨fun x => triv.toHomeomorph.symm (x, 1),
      triv.toHomeomorph.symm.continuous.comp (continuous_id.prodMk continuous_const)⟩,
      fun x => ?_⟩
    rw [← triv.proj_commutes]
    simp [triv.toHomeomorph.apply_symm_apply]

theorem PrincipalBundle.discrete_base_of_isOpenMap_orbit
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P : Type*} [TopologicalSpace P] [MulAction G P]
    {M : Type*} [TopologicalSpace M]
    (PB : PrincipalBundle G P M)
    (orbit_isOpenMap : ∀ p : P, IsOpenMap (fun g : G => g • p))
    (hsec : ∃ sigma : C(M, P), ∀ x : M, PB.proj (sigma x) = x) (x : M) :
    IsOpen ({x} : Set M) := by
  obtain ⟨sigma, hsigma⟩ := hsec
  have hx : ({x} : Set M) = sigma ⁻¹' ((fun g : G => g • sigma x) '' Set.univ) := by
    ext y
    constructor
    · rintro rfl
      exact ⟨1, trivial, one_smul _ _⟩
    · rintro ⟨g, -, hg⟩
      have h1 := congrArg PB.proj hg
      simp only [PB.action_preserves_fiber, hsigma] at h1
      exact h1.symm
  rw [hx]
  exact (orbit_isOpenMap (sigma x) Set.univ isOpen_univ).preimage sigma.continuous

abbrev PrincipalBundle.productAction (G M : Type*) [Group G] : MulAction G (M × G) where
  smul g p := (p.1, g * p.2)
  one_smul _ := Prod.ext rfl (one_mul _)
  mul_smul _ _ _ := Prod.ext rfl (mul_assoc _ _ _)

def PrincipalBundle.product (G M : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace M] :
    letI := PrincipalBundle.productAction G M
    PrincipalBundle G (M × G) M :=
  letI := PrincipalBundle.productAction G M
  { proj := Prod.fst
    proj_continuous := continuous_fst
    proj_surjective := fun x => ⟨(x, 1), rfl⟩
    action_continuous := (continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.mul (continuous_snd.comp continuous_snd))
    action_preserves_fiber := fun _ _ => rfl
    action_free := fun p g h => by
      have h1 : g * p.2 = p.2 := congrArg Prod.snd h
      simpa using h1
    action_transitive := fun p q h =>
      ⟨q.2 * p.2⁻¹, Prod.ext h (by change q.2 * p.2⁻¹ * p.2 = q.2; group)⟩
    division_continuous :=
      ⟨fun pq => pq.2.2 * pq.1.2⁻¹,
        ((continuous_snd.comp continuous_snd).mul
          (continuous_snd.comp continuous_fst).inv).continuousOn,
        fun p q h => Prod.ext h (by change q.2 * p.2⁻¹ * p.2 = q.2; group)⟩ }

theorem PrincipalBundle.product_real_section_and_orbit_not_isOpenMap
    (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    letI := PrincipalBundle.productAction G ℝ
    (∃ sigma : C(ℝ, ℝ × G), ∀ x : ℝ, (PrincipalBundle.product G ℝ).proj (sigma x) = x) ∧
      ¬ ∀ p : ℝ × G, IsOpenMap (fun g : G => g • p) := by
  letI := PrincipalBundle.productAction G ℝ
  have hsec : ∃ sigma : C(ℝ, ℝ × G), ∀ x : ℝ,
      (PrincipalBundle.product G ℝ).proj (sigma x) = x :=
    ⟨⟨fun x => (x, 1), continuous_id.prodMk continuous_const⟩, fun _ => rfl⟩
  exact ⟨hsec, fun h => not_isOpen_singleton (0 : ℝ)
    ((PrincipalBundle.product G ℝ).discrete_base_of_isOpenMap_orbit h hsec 0)⟩

structure PrincipalBundleMorphism
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P₁ : Type*} [TopologicalSpace P₁] [MulAction G P₁]
    {M₁ : Type*} [TopologicalSpace M₁]
    {P₂ : Type*} [TopologicalSpace P₂] [MulAction G P₂]
    {M₂ : Type*} [TopologicalSpace M₂]
    (PB₁ : PrincipalBundle G P₁ M₁)
    (PB₂ : PrincipalBundle G P₂ M₂) where
  toFun : P₁ -> P₂
  baseMap : M₁ -> M₂
  continuous_toFun : Continuous toFun
  commutes : ∀ p : P₁, PB₂.proj (toFun p) = baseMap (PB₁.proj p)
  equivariant : ∀ (p : P₁) (g : G),
    toFun (g • p) = g • (toFun p)

structure GaugeTransformation
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P : Type*} [TopologicalSpace P] [MulAction G P]
    {M : Type*} [TopologicalSpace M]
    (PB : PrincipalBundle G P M) where
  toFun : P -> P
  continuous_toFun : Continuous toFun
  covers_id : ∀ p : P, PB.proj (toFun p) = PB.proj p
  equivariant : ∀ (p : P) (g : G),
    toFun (g • p) = g • (toFun p)

namespace GaugeTransformation

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {P : Type*} [TopologicalSpace P] [MulAction G P]
variable {M : Type*} [TopologicalSpace M]
variable {PB : PrincipalBundle G P M}

theorem determined_by_function (f : GaugeTransformation PB) :
    ∃ phi : P -> G, (∀ p : P, f.toFun p = (phi p) • p) ∧
      (∀ (g : G) (p : P), phi (g • p) = g * phi p * g⁻¹) := by
  have hfiber : ∀ p : P, PB.proj p = PB.proj (f.toFun p) :=
    fun p => (f.covers_id p).symm
  set phi : P → G := fun p =>
    (PB.fiber_is_torsor p (f.toFun p) (hfiber p)).choose
  have phi_spec : ∀ p : P, (phi p) • p = f.toFun p :=
    fun p => (PB.fiber_is_torsor p (f.toFun p) (hfiber p)).choose_spec.1
  have phi_unique : ∀ (p : P) (g : G), g • p = f.toFun p → g = phi p :=
    fun p g hg => (PB.fiber_is_torsor p (f.toFun p) (hfiber p)).choose_spec.2 g hg
  refine ⟨phi, fun p => (phi_spec p).symm, fun g p => ?_⟩
  symm; apply phi_unique
  rw [mul_smul, mul_smul, inv_smul_smul, phi_spec, f.equivariant]

end GaugeTransformation

end PhysProof

namespace PhysProof
assert_no_sorry GaugeTransformation.determined_by_function
assert_no_sorry PrincipalBundle.transitionFunction
assert_no_sorry PrincipalBundle.transition_cocycle
assert_no_sorry global_section_iff_trivial
assert_no_sorry PrincipalBundle.discrete_base_of_isOpenMap_orbit
assert_no_sorry PrincipalBundle.product_real_section_and_orbit_not_isOpenMap

section SmokeTests
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {P : Type*} [TopologicalSpace P] [MulAction G P]
variable {M : Type*} [TopologicalSpace M]
variable (PB : PrincipalBundle G P M)

end SmokeTests

example {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    HasContinuousDivision G (fun _ : G => ()) :=
  ⟨fun pq => pq.2 * pq.1⁻¹, (continuous_snd.mul continuous_fst.inv).continuousOn,
    fun p q _ => by simp [smul_eq_mul]⟩
end PhysProof
