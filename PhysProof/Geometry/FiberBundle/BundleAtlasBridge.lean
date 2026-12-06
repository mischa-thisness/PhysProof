import PhysProof.Geometry.FiberBundle.NormedBaseAtlas
import PhysProof.Geometry.FiberBundle.LocalTriviality
import PhysProof.Geometry.FiberBundle.NormedBaseBundle

/-! Bundle-to-atlas bridge: equivariant unique horizontal lifts on a locally trivial bundle — Formalizes `starTrans`, `fibreSmul`, `fourDim_no_single_chart`. -/

noncomputable section
open Set Topology
open scoped ContDiff

namespace PhysProof

namespace LocallyTrivialPrincipalBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [StarRing 𝔸] [StarModule ℝ 𝔸]
  [ContinuousStar 𝔸]
  {P : Type*} [TopologicalSpace P] [MulAction (unitary 𝔸) P] {ι : Type*}
  (LTB : LocallyTrivialPrincipalBundle (unitary 𝔸) P E ι)

def starTrans (i j : ι) (x : E) : 𝔸 :=
  ((star (LTB.transition i j x) : unitary 𝔸) : 𝔸)

def fibreSmul {x : E} (h : unitary 𝔸) (z : {p : P // LTB.proj p = x}) :
    {p : P // LTB.proj p = x} :=
  ⟨h • z.1, (LTB.action_preserves_fiber z.1 h).trans z.2⟩

def starChartEquiv (i : ι) (x : E) (hx : x ∈ LTB.baseSet i) :
    {p : P // LTB.proj p = x} ≃ unitary 𝔸 where
  toFun z := star ((LTB.triv i).coord z.1)
  invFun g := ⟨(LTB.triv i).invFun (x, star g), (LTB.triv i).proj_invFun x hx _⟩
  left_inv z := by
    obtain ⟨p, hp⟩ := z
    apply Subtype.ext
    have hpU : LTB.proj p ∈ LTB.baseSet i := hp ▸ hx
    have h1 : ((LTB.triv i).toFun p).1 = x := ((LTB.triv i).proj_toFun p hpU).trans hp
    change (LTB.triv i).invFun (x, star (star ((LTB.triv i).toFun p).2)) = p
    rw [star_star, ← h1]
    exact (LTB.triv i).left_inv p hpU
  right_inv g := by
    change star ((LTB.triv i).toFun ((LTB.triv i).invFun (x, star g))).2 = g
    rw [(LTB.triv i).right_inv x hx, star_star]

open Classical in
def starCoordEquiv (i : ι) (x : E) : {p : P // LTB.proj p = x} ≃ unitary 𝔸 :=
  if hx : x ∈ LTB.baseSet i then LTB.starChartEquiv i x hx
  else LTB.starChartEquiv (LTB.exists_mem_baseSet x).choose x
    (LTB.exists_mem_baseSet x).choose_spec

omit [NormedSpace ℝ E] [NormedAlgebra ℝ 𝔸] [StarModule ℝ 𝔸] in
theorem starCoordEquiv_of_mem {i : ι} {x : E} (hx : x ∈ LTB.baseSet i)
    (z : {p : P // LTB.proj p = x}) :
    LTB.starCoordEquiv i x z = star ((LTB.triv i).coord z.1) := by
  simp only [starCoordEquiv, hx, ↓reduceDIte]; rfl

omit [NormedSpace ℝ E] [NormedAlgebra ℝ 𝔸] [StarModule ℝ 𝔸] in
theorem star_coord_smul (i : ι) (h : unitary 𝔸) {p : P} (hp : LTB.proj p ∈ LTB.baseSet i) :
    star ((LTB.triv i).coord (h • p)) = star ((LTB.triv i).coord p) * star h := by
  rw [(LTB.triv i).coord_smul h hp, star_mul]

omit [NormedSpace ℝ E] [NormedAlgebra ℝ 𝔸] [StarModule ℝ 𝔸] in
theorem starChartEquiv_smul (i : ι) (x : E) (hx : x ∈ LTB.baseSet i) (h : unitary 𝔸)
    (z : {p : P // LTB.proj p = x}) :
    LTB.starChartEquiv i x hx (LTB.fibreSmul h z) = LTB.starChartEquiv i x hx z * star h :=
  LTB.star_coord_smul i h (z.2.symm ▸ hx)

omit [NormedSpace ℝ E] [NormedAlgebra ℝ 𝔸] [StarModule ℝ 𝔸] in
theorem starCoordEquiv_smul (i : ι) (x : E) (h : unitary 𝔸) (z : {p : P // LTB.proj p = x}) :
    LTB.starCoordEquiv i x (LTB.fibreSmul h z) = LTB.starCoordEquiv i x z * star h := by
  unfold starCoordEquiv
  split_ifs with hx
  · exact LTB.starChartEquiv_smul i x hx h z
  · exact LTB.starChartEquiv_smul _ x _ h z

omit [NormedSpace ℝ E] [NormedAlgebra ℝ 𝔸] [StarModule ℝ 𝔸] in
theorem commute_of_unstarred_left_law {i j : ι} {x : E} (hi : x ∈ LTB.baseSet i)
    (hj : x ∈ LTB.baseSet j) (val : 𝔸)
    (hval : ∀ p : P, LTB.proj p = x →
      ((LTB.triv j).coord p : 𝔸) = val * ((LTB.triv i).coord p : 𝔸))
    (g : unitary 𝔸) : Commute (g : 𝔸) (LTB.transition i j x : 𝔸) := by
  obtain ⟨p1, hp1, hc1⟩ := LTB.exists_mem_fiber_with_coord i hi 1
  obtain ⟨p2, hp2, hc2⟩ := LTB.exists_mem_fiber_with_coord i hi g
  have e1 := hval p1 hp1
  have e2 := hval p2 hp2
  rw [LTB.coord_eq_coord_mul_transition (by rw [hp1]; exact hi) (by rw [hp1]; exact hj),
    hc1, hp1] at e1
  rw [LTB.coord_eq_coord_mul_transition (by rw [hp2]; exact hi) (by rw [hp2]; exact hj),
    hc2, hp2] at e2
  simp only [one_mul, Submonoid.coe_mul, OneMemClass.coe_one, mul_one] at e1 e2
  rw [← e1] at e2
  exact e2

end LocallyTrivialPrincipalBundle

namespace UnitaryBundleLift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [StarRing 𝔸] [StarModule ℝ 𝔸]
  [ContinuousStar 𝔸]
  {P : Type*} [TopologicalSpace P] [MulAction (unitary 𝔸) P] {ι : Type*}

structure BundleConnection (LTB : LocallyTrivialPrincipalBundle (unitary 𝔸) P E ι) where
  conn : ι → OpenBaseConnection E 𝔸
  domain_eq : ∀ i, (conn i).domain = LTB.baseSet i
  trans_smooth : ∀ i j, ContDiffOn ℝ ω (LTB.starTrans i j) (LTB.baseSet i ∩ LTB.baseSet j)
  law : ∀ i j, ∀ x ∈ LTB.baseSet i ∩ LTB.baseSet j, ∀ v,
    (conn j).form x v = (LTB.starTrans i j x * (conn i).form x v
      - fderiv ℝ (LTB.starTrans i j) x v) * star (LTB.starTrans i j x)

namespace BundleConnection

variable {LTB : LocallyTrivialPrincipalBundle (unitary 𝔸) P E ι}

def toAtlas (A : BundleConnection LTB) :
    NormedTransportAtlas E 𝔸 (fun x => {p : P // LTB.proj p = x}) ι where
  connection := A.conn
  coord := LTB.starCoordEquiv
  change := fun i j => {
    val := LTB.starTrans i j
    smooth := by rw [A.domain_eq i, A.domain_eq j]; exact A.trans_smooth i j
    mem_unitary := fun x _ => (star (LTB.transition i j x)).2
    law := fun x hx v => by
      rw [A.domain_eq i, A.domain_eq j] at hx
      exact A.law i j x hx v }
  coord_change := fun i j x hx z => by
    rw [A.domain_eq i, A.domain_eq j] at hx
    obtain ⟨p, hp⟩ := z
    have hi : LTB.proj p ∈ LTB.baseSet i := hp ▸ hx.1
    have hj : LTB.proj p ∈ LTB.baseSet j := hp ▸ hx.2
    rw [LTB.starCoordEquiv_of_mem hx.1, LTB.starCoordEquiv_of_mem hx.2]
    change ((star ((LTB.triv j).coord p) : unitary 𝔸) : 𝔸) =
      LTB.starTrans i j x * ((star ((LTB.triv i).coord p) : unitary 𝔸) : 𝔸)
    rw [LTB.coord_eq_coord_mul_transition hi hj, hp, star_mul]
    rfl

omit [StarModule ℝ 𝔸] in
theorem toAtlas_covers (A : BundleConnection LTB) {a b : ℝ} (γ : BaseIntervalPath E a b) :
    A.toAtlas.Covers γ := by
  intro t _
  obtain ⟨i, hi⟩ := LTB.exists_mem_baseSet (γ.pos t)
  exact ⟨i, by change γ.pos t ∈ (A.conn i).domain; rw [A.domain_eq]; exact hi⟩

def IsHorizontalP (A : BundleConnection LTB) {a b : ℝ} (γ : BaseIntervalPath E a b)
    (l : Icc a b → P) : Prop :=
  ∀ (i : ι) {c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b) (_hcd : c ≤ d),
    (∀ t ∈ Icc c d, γ.pos t ∈ LTB.baseSet i) →
    ∃ g : ℝ → 𝔸, (A.conn i).Horizontal (γ.restrict (Icc_subset_Icc hac hdb)) g ∧
      ∀ t (ht : t ∈ Icc c d),
        ((star ((LTB.triv i).coord (l ⟨t, Icc_subset_Icc hac hdb ht⟩)) : unitary 𝔸) : 𝔸) = g t

omit [StarModule ℝ 𝔸] in
theorem isHorizontalP_iff (A : BundleConnection LTB) {a b : ℝ} (γ : BaseIntervalPath E a b)
    (l : Icc a b → P) (hl : ∀ t, LTB.proj (l t) = γ.pos t) :
    A.IsHorizontalP γ l ↔ A.toAtlas.IsHorizontal γ (fun t => ⟨l t, hl t⟩) := by
  constructor
  · intro h c d p
    have hdom : ∀ t ∈ Icc c d, γ.pos t ∈ LTB.baseSet p.chart := fun t ht => by
      have := p.contains t ht
      change γ.pos t ∈ (A.conn p.chart).domain at this
      rwa [A.domain_eq] at this
    obtain ⟨g, hg, heq⟩ := h p.chart p.lower p.upper p.ordered hdom
    refine ⟨g, hg, fun t ht => ?_⟩
    change (LTB.starCoordEquiv p.chart (γ.pos t) ⟨l _, hl _⟩ : 𝔸) = g t
    rw [LTB.starCoordEquiv_of_mem (hdom t ht)]
    exact heq t ht
  · intro h i c d hac hdb hcd hdom
    let p : A.toAtlas.Piece γ c d := {
      lower := hac, upper := hdb, ordered := hcd, chart := i
      contains := fun t ht => by
        change γ.pos t ∈ (A.conn i).domain; rw [A.domain_eq]; exact hdom t ht }
    obtain ⟨g, hg, heq⟩ := h p
    refine ⟨g, hg, fun t ht => ?_⟩
    have := heq t ht
    change (LTB.starCoordEquiv i (γ.pos t) ⟨l _, hl _⟩ : 𝔸) = g t at this
    rwa [LTB.starCoordEquiv_of_mem (hdom t ht)] at this

theorem existsUnique_horizontalP [CompleteSpace 𝔸] (A : BundleConnection LTB) {a b : ℝ}
    (γ : BaseIntervalPath E a b) (hab : a ≤ b) (p₀ : P) (hp₀ : LTB.proj p₀ = γ.pos a) :
    ∃! l : Icc a b → P, (∀ t, LTB.proj (l t) = γ.pos t) ∧
      A.IsHorizontalP γ l ∧ l ⟨a, le_rfl, hab⟩ = p₀ := by
  obtain ⟨f, ⟨hf, hf0⟩, huniq⟩ :=
    A.toAtlas.existsUnique_horizontal γ hab (A.toAtlas_covers γ) ⟨p₀, hp₀⟩
  have hl : ∀ t, LTB.proj (f t).1 = γ.pos t := fun t => (f t).2
  refine ⟨fun t => (f t).1, ⟨hl, (A.isHorizontalP_iff γ _ hl).2 hf,
    congrArg Subtype.val hf0⟩, ?_⟩
  rintro l' ⟨hl', hh', h0'⟩
  have := huniq (fun t => ⟨l' t, hl' t⟩) ⟨(A.isHorizontalP_iff γ l' hl').1 hh', Subtype.ext h0'⟩
  funext t
  exact congrArg Subtype.val (congrFun this t)

theorem horizontalP_unique [CompleteSpace 𝔸] (A : BundleConnection LTB) {a b : ℝ}
    (γ : BaseIntervalPath E a b) (hab : a ≤ b) {l₁ l₂ : Icc a b → P}
    (hl₁ : ∀ t, LTB.proj (l₁ t) = γ.pos t) (hh₁ : A.IsHorizontalP γ l₁)
    (hl₂ : ∀ t, LTB.proj (l₂ t) = γ.pos t) (hh₂ : A.IsHorizontalP γ l₂)
    (h0 : l₁ ⟨a, le_rfl, hab⟩ = l₂ ⟨a, le_rfl, hab⟩) : l₁ = l₂ :=
  (A.existsUnique_horizontalP γ hab (l₁ ⟨a, le_rfl, hab⟩) (hl₁ _)).unique
    ⟨hl₁, hh₁, rfl⟩ ⟨hl₂, hh₂, h0.symm⟩

omit [StarModule ℝ 𝔸] in
theorem IsHorizontalP.smul (A : BundleConnection LTB) {a b : ℝ} {γ : BaseIntervalPath E a b}
    {l : Icc a b → P} (hl : ∀ t, LTB.proj (l t) = γ.pos t) (hh : A.IsHorizontalP γ l)
    (h : unitary 𝔸) : A.IsHorizontalP γ (fun t => h • l t) := by
  intro i c d hac hdb hcd hdom
  obtain ⟨g, hg, heq⟩ := hh i hac hdb hcd hdom
  refine ⟨fun t => g t * ((star h : unitary 𝔸) : 𝔸), fun t ht => ?_, fun t ht => ?_⟩
  · have hd := (hg t ht).mul_const ((star h : unitary 𝔸) : 𝔸)
    simpa only [neg_mul, mul_assoc] using hd
  · have hmem : LTB.proj (l ⟨t, Icc_subset_Icc hac hdb ht⟩) ∈ LTB.baseSet i := by
      rw [hl]; exact hdom t ht
    change ((star ((LTB.triv i).coord (h • l ⟨t, _⟩)) : unitary 𝔸) : 𝔸) = _
    rw [LTB.star_coord_smul i h hmem, Submonoid.coe_mul, heq t ht]

omit [StarModule ℝ 𝔸] in
theorem IsHorizontalP.continuous (A : BundleConnection LTB) {a b : ℝ}
    {γ : BaseIntervalPath E a b} {l : Icc a b → P} (hl : ∀ t, LTB.proj (l t) = γ.pos t)
    (hh : A.IsHorizontalP γ l) : Continuous l := by
  rw [continuous_iff_continuousAt]
  intro t
  obtain ⟨i, hi⟩ := LTB.exists_mem_baseSet (γ.pos t)
  have hγ : Continuous (fun s : Icc a b => γ.pos s) := γ.continuousOn.domRestrict
  have hS : IsOpen {s : Icc a b | γ.pos s ∈ LTB.baseSet i} := (LTB.open_baseSet i).preimage hγ
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS t hi
  have hac : a ≤ max a ((t : ℝ) - ε / 2) := le_max_left _ _
  have hdb : min b ((t : ℝ) + ε / 2) ≤ b := min_le_left _ _
  have hct : max a ((t : ℝ) - ε / 2) ≤ t := max_le t.2.1 (by linarith)
  have htd : (t : ℝ) ≤ min b ((t : ℝ) + ε / 2) := le_min t.2.2 (by linarith)
  have hdom : ∀ s ∈ Icc (max a ((t : ℝ) - ε / 2)) (min b ((t : ℝ) + ε / 2)),
      γ.pos s ∈ LTB.baseSet i := by
    intro s hs
    have hsab : s ∈ Icc a b := ⟨hac.trans hs.1, hs.2.trans hdb⟩
    have h1 := le_max_right a ((t : ℝ) - ε / 2)
    have h2 := min_le_right b ((t : ℝ) + ε / 2)
    have hd : dist (⟨s, hsab⟩ : Icc a b) t < ε := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.1, hs.2]
    exact hball (Metric.mem_ball.mpr hd)
  obtain ⟨g, hg, heq⟩ := hh i hac hdb (hct.trans htd) hdom
  let W : Set (Icc a b) := {s | (s : ℝ) ∈ Icc (max a ((t : ℝ) - ε / 2)) (min b ((t : ℝ) + ε / 2))}
  have htW : t ∈ W := ⟨hct, htd⟩
  have hWn : W ∈ 𝓝 t := by
    refine Filter.mem_of_superset (Metric.ball_mem_nhds t (half_pos hε)) ?_
    intro s hs
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt] at hs
    exact ⟨max_le s.2.1 (by linarith [hs.1]), le_min s.2.2 (by linarith [hs.2])⟩
  have hgc : ContinuousOn g (Icc (max a ((t : ℝ) - ε / 2)) (min b ((t : ℝ) + ε / 2))) :=
    fun s hs => (hg s hs).continuousWithinAt
  let u : Icc a b → unitary 𝔸 := fun s => (LTB.triv i).coord (l s)
  have hu_eq : ∀ s ∈ W, ((u s : unitary 𝔸) : 𝔸) = star (g s) := by
    intro s hs
    have h := heq (s : ℝ) hs
    have h' : star ((u s : unitary 𝔸) : 𝔸) = g s := by
      rw [← Unitary.coe_star]; exact h
    rw [← h', star_star]
  have hgW : ContinuousWithinAt (fun s : Icc a b => star (g s)) W t :=
    ((hgc _ htW).comp continuous_subtype_val.continuousWithinAt (fun s hs => hs)).star
  have hu𝔸 : ContinuousWithinAt (fun s => ((u s : unitary 𝔸) : 𝔸)) W t :=
    hgW.congr hu_eq (hu_eq t htW)
  have hu : ContinuousWithinAt u W t :=
    (Topology.IsEmbedding.subtypeVal.isInducing.continuousWithinAt_iff).mpr hu𝔸
  have hpair : ContinuousWithinAt (fun s : Icc a b => (γ.pos s, u s)) W t :=
    hγ.continuousWithinAt.prodMk hu
  have hF : ContinuousWithinAt (fun s : Icc a b => (LTB.triv i).invFun (γ.pos s, u s)) W t :=
    ((LTB.triv i).continuousOn_invFun _ ⟨hi, mem_univ _⟩).comp hpair
      (fun s hs => ⟨hdom _ hs, mem_univ _⟩)
  have hrec : ∀ s ∈ W, l s = (LTB.triv i).invFun (γ.pos s, u s) := by
    intro s hs
    have hsU : LTB.proj (l s) ∈ LTB.baseSet i := by rw [hl]; exact hdom _ hs
    have htf : (LTB.triv i).toFun (l s) = (γ.pos s, u s) :=
      Prod.ext (((LTB.triv i).proj_toFun _ hsU).trans (hl s)) rfl
    rw [← htf, (LTB.triv i).left_inv _ hsU]
  exact (hF.congr hrec (hrec t htW)).continuousAt hWn

theorem horizontalLift_existsUnique_bundle [CompleteSpace 𝔸] (A : BundleConnection LTB)
    (γ : BaseIntervalPath E 0 1) (p₀ : P) (hp₀ : LTB.proj p₀ = γ.pos 0) :
    ∃! l : Icc (0 : ℝ) 1 → P, (∀ t, LTB.proj (l t) = γ.pos t) ∧
      A.IsHorizontalP γ l ∧ l ⟨0, le_rfl, zero_le_one⟩ = p₀ :=
  A.existsUnique_horizontalP γ zero_le_one p₀ hp₀

theorem horizontalLift_exists_bundle [CompleteSpace 𝔸] (A : BundleConnection LTB)
    (γ : BaseIntervalPath E 0 1) (p₀ : P) (hp₀ : LTB.proj p₀ = γ.pos 0) :
    ∃ l : Icc (0 : ℝ) 1 → P, (∀ t, LTB.proj (l t) = γ.pos t) ∧
      A.IsHorizontalP γ l ∧ l ⟨0, le_rfl, zero_le_one⟩ = p₀ :=
  (A.horizontalLift_existsUnique_bundle γ p₀ hp₀).exists

theorem horizontalLift_unique_bundle [CompleteSpace 𝔸] (A : BundleConnection LTB)
    (γ : BaseIntervalPath E 0 1) {l₁ l₂ : Icc (0 : ℝ) 1 → P}
    (hl₁ : ∀ t, LTB.proj (l₁ t) = γ.pos t) (hh₁ : A.IsHorizontalP γ l₁)
    (hl₂ : ∀ t, LTB.proj (l₂ t) = γ.pos t) (hh₂ : A.IsHorizontalP γ l₂)
    (h0 : l₁ ⟨0, le_rfl, zero_le_one⟩ = l₂ ⟨0, le_rfl, zero_le_one⟩) : l₁ = l₂ :=
  A.horizontalP_unique γ zero_le_one hl₁ hh₁ hl₂ hh₂ h0

theorem horizontalLift_smul_bundle [CompleteSpace 𝔸] (A : BundleConnection LTB)
    (γ : BaseIntervalPath E 0 1) (h : unitary 𝔸) {l l' : Icc (0 : ℝ) 1 → P}
    (hl : ∀ t, LTB.proj (l t) = γ.pos t) (hh : A.IsHorizontalP γ l)
    (hl' : ∀ t, LTB.proj (l' t) = γ.pos t) (hh' : A.IsHorizontalP γ l')
    (h0 : l' ⟨0, le_rfl, zero_le_one⟩ = h • l ⟨0, le_rfl, zero_le_one⟩) :
    l' = fun t => h • l t :=
  A.horizontalLift_unique_bundle γ hl' hh'
    (fun t => (LTB.action_preserves_fiber (l t) h).trans (hl t)) (IsHorizontalP.smul A hl hh h) h0

end BundleConnection

namespace BundleAtlasWitness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [StarRing 𝔸] [StarModule ℝ 𝔸]
  [ContinuousStar 𝔸]

scoped instance leftAct : MulAction (unitary 𝔸) (E × unitary 𝔸) where
  smul g p := (p.1, g * p.2)
  one_smul p := by
    change ((p.1, 1 * p.2) : E × unitary 𝔸) = p
    simp
  mul_smul g h p := by
    change ((p.1, g * h * p.2) : E × unitary 𝔸) = (p.1, g * (h * p.2))
    simp [mul_assoc]

def trivB : PrincipalBundle (unitary 𝔸) (E × unitary 𝔸) E where
  proj := Prod.fst
  proj_continuous := continuous_fst
  proj_surjective := fun x => ⟨(x, 1), rfl⟩
  action_continuous := by
    change Continuous fun gp : unitary 𝔸 × (E × unitary 𝔸) =>
      ((gp.2.1, gp.1 * gp.2.2) : E × unitary 𝔸)
    exact continuous_snd.fst.prodMk (continuous_fst.mul continuous_snd.snd)
  action_preserves_fiber := fun _ _ => rfl
  action_free := fun p g hg => by
    have h2 : g * p.2 = p.2 := congrArg Prod.snd hg
    have h3 : g * p.2 = 1 * p.2 := by rw [h2, one_mul]
    exact mul_right_cancel h3
  action_transitive := fun p q hpq => ⟨q.2 * p.2⁻¹, by
    have h1 : p.1 = q.1 := hpq
    change ((p.1, q.2 * p.2⁻¹ * p.2) : E × unitary 𝔸) = q
    rw [inv_mul_cancel_right, h1]⟩
  division_continuous := ⟨fun pq => pq.2.2 * pq.1.2⁻¹,
    (continuous_snd.snd.mul continuous_fst.snd.inv).continuousOn, fun p q hpq => by
      have h1 : p.1 = q.1 := hpq
      change ((p.1, q.2 * p.2⁻¹ * p.2) : E × unitary 𝔸) = q
      rw [inv_mul_cancel_right, h1]⟩

def uU (u : BaseUnitaryFrame E 𝔸) (x : E) : unitary 𝔸 := ⟨u.val x, u.mem_unitary x⟩

omit [StarModule ℝ 𝔸] [ContinuousStar 𝔸] in
theorem uU_continuous (u : BaseUnitaryFrame E 𝔸) : Continuous (uU u) :=
  u.smooth.continuous.subtype_mk _

def frameChart (u : BaseUnitaryFrame E 𝔸) (U : Set E) (hU : IsOpen U) :
    (trivB (E := E) (𝔸 := 𝔸)).LocalTrivialization U where
  toFun p := (p.1, p.2 * (uU u p.1)⁻¹)
  invFun q := (q.1, q.2 * uU u q.1)
  open_baseSet := hU
  proj_toFun := fun _ _ => rfl
  proj_invFun := fun _ _ _ => rfl
  left_inv := fun p _ => by simp
  right_inv := fun _ _ _ => by simp
  continuousOn_toFun := (continuous_fst.prodMk
    (continuous_snd.mul ((uU_continuous u).comp continuous_fst).inv)).continuousOn
  continuousOn_invFun := (continuous_fst.prodMk
    (continuous_snd.mul ((uU_continuous u).comp continuous_fst))).continuousOn
  equivariant := fun g p _ => by
    change ((p.1, g * p.2 * (uU u p.1)⁻¹) : E × unitary 𝔸) = (p.1, g * (p.2 * (uU u p.1)⁻¹))
    simp [mul_assoc]

variable {ι : Type*}

def frameLTB (u : ι → BaseUnitaryFrame E 𝔸) (U : ι → Set E) (hU : ∀ i, IsOpen (U i))
    (hcov : ⋃ i, U i = univ) :
    LocallyTrivialPrincipalBundle (unitary 𝔸) (E × unitary 𝔸) E ι where
  toPrincipalBundle := trivB
  baseSet := U
  open_baseSet := hU
  cover := hcov
  triv := fun i => frameChart (u i) (U i) (hU i)

omit [StarModule ℝ 𝔸] in
theorem starTrans_frame (u : ι → BaseUnitaryFrame E 𝔸) (U : ι → Set E)
    (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ) (i j : ι) (x : E) :
    (frameLTB u U hU hcov).starTrans i j x = (u j).val x * star ((u i).val x) := by
  have h : (frameLTB u U hU hcov).transition i j x = uU (u i) x * (uU (u j) x)⁻¹ := by
    change 1 * uU (u i) x * (uU (u j) x)⁻¹ = _
    rw [one_mul]
  rw [LocallyTrivialPrincipalBundle.starTrans, h, ← Unitary.star_eq_inv, star_mul, star_star,
    Submonoid.coe_mul, Unitary.coe_star]
  rfl

def frameConnection (P0 : OpenBaseConnection E 𝔸) (hP : P0.domain = univ)
    (u : ι → BaseUnitaryFrame E 𝔸) (U : ι → Set E) (hU : ∀ i, IsOpen (U i))
    (hcov : ⋃ i, U i = univ) : BundleConnection (frameLTB u U hU hcov) where
  conn := (NormedTransportAtlas.ofFrames P0 hP u U hU).connection
  domain_eq := fun _ => rfl
  trans_smooth := fun i j => by
    have h : (frameLTB u U hU hcov).starTrans i j =
        ((NormedTransportAtlas.ofFrames P0 hP u U hU).change i j).val :=
      funext (starTrans_frame u U hU hcov i j)
    rw [h]; exact ((NormedTransportAtlas.ofFrames P0 hP u U hU).change i j).smooth
  law := fun i j x hx v => by
    have h : (frameLTB u U hU hcov).starTrans i j =
        ((NormedTransportAtlas.ofFrames P0 hP u U hU).change i j).val :=
      funext (starTrans_frame u U hU hcov i j)
    rw [h]; exact ((NormedTransportAtlas.ofFrames P0 hP u U hU).change i j).law x hx v

section FourD
open FourDimAtlasExample

theorem domain_cover :
    ⋃ i, FourDimAtlasExample.domain i = (univ : Set NormedBaseExample.Base) := by
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  by_cases h : x 0 < 3 / 4
  · exact ⟨false, h⟩
  · exact ⟨true, by change 1 / 4 < x 0; linarith [not_lt.mp h]⟩

abbrev fourDimBundle :
    LocallyTrivialPrincipalBundle (unitary (Quaternion ℝ))
      (NormedBaseExample.Base × unitary (Quaternion ℝ)) NormedBaseExample.Base Bool :=
  frameLTB FourDimAtlasExample.frames FourDimAtlasExample.domain domain_open domain_cover

def fourDimConnection : BundleConnection fourDimBundle :=
  frameConnection NormedBaseExample.connection rfl FourDimAtlasExample.frames
    FourDimAtlasExample.domain domain_open domain_cover

theorem fourDim_lift_existsUnique (p₀ : NormedBaseExample.Base × unitary (Quaternion ℝ))
    (hp₀ : p₀.1 = NormedBaseExample.path.pos 0) :
    ∃! l : Icc (0 : ℝ) 1 → NormedBaseExample.Base × unitary (Quaternion ℝ),
      (∀ t, fourDimBundle.proj (l t) = NormedBaseExample.path.pos t) ∧
        fourDimConnection.IsHorizontalP NormedBaseExample.path l ∧
          l ⟨0, le_rfl, zero_le_one⟩ = p₀ :=
  fourDimConnection.horizontalLift_existsUnique_bundle NormedBaseExample.path p₀ hp₀

theorem fourDim_starTrans_eq (x : NormedBaseExample.Base) :
    fourDimBundle.starTrans false true x = (cocycle).trans false true x := by
  rw [starTrans_frame, cocycle, NormedBundleCocycle.ofFrames_trans]

theorem fourDim_starTrans_nonconstant :
    ∃ x y : NormedBaseExample.Base,
      x ∈ fourDimBundle.baseSet false ∩ fourDimBundle.baseSet true ∧
      y ∈ fourDimBundle.baseSet false ∩ fourDimBundle.baseSet true ∧
      fourDimBundle.starTrans false true x ≠ fourDimBundle.starTrans false true y := by
  obtain ⟨x, y, hx, hy, hne⟩ := cocycle_nonconstant_on_overlap
  refine ⟨x, y, hx, hy, ?_⟩
  rwa [fourDim_starTrans_eq, fourDim_starTrans_eq]

theorem fourDim_no_single_chart (i : Bool) :
    ¬ (fourDimConnection.conn i).Contains NormedBaseExample.path :=
  FourDimAtlasExample.no_single_chart i

theorem fourDim_unstarred_no_left_law :
    ¬ ∃ val : NormedBaseExample.Base → Quaternion ℝ,
      ∀ x ∈ fourDimBundle.baseSet false ∩ fourDimBundle.baseSet true,
        ∀ p, fourDimBundle.proj p = x →
          (((fourDimBundle.triv true).coord p : unitary (Quaternion ℝ)) : Quaternion ℝ) =
            val x * ((fourDimBundle.triv false).coord p : Quaternion ℝ) := by
  rintro ⟨val, hval⟩
  have hx : (fun _ => (1 / 2 : ℝ) : NormedBaseExample.Base) ∈
      fourDimBundle.baseSet false ∩ fourDimBundle.baseSet true := by
    refine ⟨?_, ?_⟩
    · change (1 / 2 : ℝ) < 3 / 4; norm_num
    · change (1 / 4 : ℝ) < 1 / 2; norm_num
  have hc := LocallyTrivialPrincipalBundle.commute_of_unstarred_left_law fourDimBundle
    hx.1 hx.2 (val _) (fun p hp => hval _ hx p hp) ⟨quatJ, quatJ_mem_unitary⟩
  have hT : ((fourDimBundle.transition false true (fun _ => (1 / 2 : ℝ)) :
      unitary (Quaternion ℝ)) : Quaternion ℝ) =
        star (QuaternionBase.movingFourFrame.val (fun _ => (1 / 2 : ℝ))) := by
    have h := fourDim_starTrans_eq (fun _ => (1 / 2 : ℝ))
    rw [cocycle_trans_false_true] at h
    have h' : star ((fourDimBundle.transition false true (fun _ => (1 / 2 : ℝ)) :
        unitary (Quaternion ℝ)) : Quaternion ℝ) =
          QuaternionBase.movingFourFrame.val (fun _ => (1 / 2 : ℝ)) := by
      rw [← Unitary.coe_star]; exact h
    rw [← h', star_star]
  rw [hT] at hc
  have hk := congrArg (fun q : Quaternion ℝ => q.imK) hc.eq
  simp [QuaternionBase.movingFourFrame, SmoothUnitaryFrame.rotating, quatI, quatJ] at hk
  have hs : 0 < Real.sin (1 / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  linarith

end FourD

end BundleAtlasWitness

open BundleAtlasWitness in
example : ∃ l : Icc (0 : ℝ) 1 → NormedBaseExample.Base × unitary (Quaternion ℝ),
    (∀ t, fourDimBundle.proj (l t) = NormedBaseExample.path.pos t) ∧
      fourDimConnection.IsHorizontalP NormedBaseExample.path l ∧
        l ⟨0, le_rfl, zero_le_one⟩ = (NormedBaseExample.path.pos 0, 1) :=
  fourDimConnection.horizontalLift_exists_bundle NormedBaseExample.path _ rfl

open BundleAtlasWitness in
example {l : Icc (0 : ℝ) 1 → NormedBaseExample.Base × unitary (Quaternion ℝ)}
    (hl : ∀ t, fourDimBundle.proj (l t) = NormedBaseExample.path.pos t)
    (hh : fourDimConnection.IsHorizontalP NormedBaseExample.path l) : Continuous l :=
  BundleConnection.IsHorizontalP.continuous fourDimConnection hl hh

open BundleAtlasWitness in
open scoped BundleAtlasWitness in
example {l l' : Icc (0 : ℝ) 1 → NormedBaseExample.Base × unitary (Quaternion ℝ)}
    (hl : ∀ t, fourDimBundle.proj (l t) = NormedBaseExample.path.pos t)
    (hh : fourDimConnection.IsHorizontalP NormedBaseExample.path l)
    (hl' : ∀ t, fourDimBundle.proj (l' t) = NormedBaseExample.path.pos t)
    (hh' : fourDimConnection.IsHorizontalP NormedBaseExample.path l')
    (h0 : l' ⟨0, le_rfl, zero_le_one⟩ =
      (⟨quatJ, quatJ_mem_unitary⟩ : unitary (Quaternion ℝ)) • l ⟨0, le_rfl, zero_le_one⟩) :
    l' = fun t => (⟨quatJ, quatJ_mem_unitary⟩ : unitary (Quaternion ℝ)) • l t :=
  fourDimConnection.horizontalLift_smul_bundle NormedBaseExample.path _ hl hh hl' hh' h0

assert_no_sorry LocallyTrivialPrincipalBundle.starTrans
assert_no_sorry LocallyTrivialPrincipalBundle.fibreSmul
assert_no_sorry LocallyTrivialPrincipalBundle.starChartEquiv
assert_no_sorry LocallyTrivialPrincipalBundle.starCoordEquiv
assert_no_sorry LocallyTrivialPrincipalBundle.starCoordEquiv_of_mem
assert_no_sorry LocallyTrivialPrincipalBundle.star_coord_smul
assert_no_sorry LocallyTrivialPrincipalBundle.starChartEquiv_smul
assert_no_sorry LocallyTrivialPrincipalBundle.starCoordEquiv_smul
assert_no_sorry LocallyTrivialPrincipalBundle.commute_of_unstarred_left_law
assert_no_sorry BundleConnection
assert_no_sorry BundleConnection.toAtlas
assert_no_sorry BundleConnection.toAtlas_covers
assert_no_sorry BundleConnection.isHorizontalP_iff
assert_no_sorry BundleConnection.existsUnique_horizontalP
assert_no_sorry BundleConnection.horizontalP_unique
assert_no_sorry BundleConnection.IsHorizontalP.smul
assert_no_sorry BundleConnection.IsHorizontalP.continuous
assert_no_sorry BundleConnection.horizontalLift_existsUnique_bundle
assert_no_sorry BundleConnection.horizontalLift_exists_bundle
assert_no_sorry BundleConnection.horizontalLift_unique_bundle
assert_no_sorry BundleConnection.horizontalLift_smul_bundle
assert_no_sorry BundleConnection.IsHorizontalP
assert_no_sorry BundleAtlasWitness.leftAct
assert_no_sorry BundleAtlasWitness.uU
assert_no_sorry BundleAtlasWitness.uU_continuous
assert_no_sorry BundleAtlasWitness.fourDimBundle
assert_no_sorry BundleAtlasWitness.trivB
assert_no_sorry BundleAtlasWitness.frameChart
assert_no_sorry BundleAtlasWitness.frameLTB
assert_no_sorry BundleAtlasWitness.starTrans_frame
assert_no_sorry BundleAtlasWitness.frameConnection
assert_no_sorry BundleAtlasWitness.domain_cover
assert_no_sorry BundleAtlasWitness.fourDimConnection
assert_no_sorry BundleAtlasWitness.fourDim_lift_existsUnique
assert_no_sorry BundleAtlasWitness.fourDim_starTrans_eq
assert_no_sorry BundleAtlasWitness.fourDim_starTrans_nonconstant
assert_no_sorry BundleAtlasWitness.fourDim_no_single_chart
assert_no_sorry BundleAtlasWitness.fourDim_unstarred_no_left_law

assert_pure_kernel LocallyTrivialPrincipalBundle.starTrans
assert_pure_kernel LocallyTrivialPrincipalBundle.fibreSmul
assert_pure_kernel LocallyTrivialPrincipalBundle.starChartEquiv
assert_pure_kernel LocallyTrivialPrincipalBundle.starCoordEquiv
assert_pure_kernel LocallyTrivialPrincipalBundle.starCoordEquiv_of_mem
assert_pure_kernel LocallyTrivialPrincipalBundle.star_coord_smul
assert_pure_kernel LocallyTrivialPrincipalBundle.starChartEquiv_smul
assert_pure_kernel LocallyTrivialPrincipalBundle.starCoordEquiv_smul
assert_pure_kernel LocallyTrivialPrincipalBundle.commute_of_unstarred_left_law
assert_pure_kernel BundleConnection
assert_pure_kernel BundleConnection.toAtlas
assert_pure_kernel BundleConnection.toAtlas_covers
assert_pure_kernel BundleConnection.isHorizontalP_iff
assert_pure_kernel BundleConnection.existsUnique_horizontalP
assert_pure_kernel BundleConnection.horizontalP_unique
assert_pure_kernel BundleConnection.IsHorizontalP.smul
assert_pure_kernel BundleConnection.IsHorizontalP.continuous
assert_pure_kernel BundleConnection.horizontalLift_existsUnique_bundle
assert_pure_kernel BundleConnection.horizontalLift_exists_bundle
assert_pure_kernel BundleConnection.horizontalLift_unique_bundle
assert_pure_kernel BundleConnection.horizontalLift_smul_bundle
assert_pure_kernel BundleConnection.IsHorizontalP
assert_pure_kernel BundleAtlasWitness.leftAct
assert_pure_kernel BundleAtlasWitness.uU
assert_pure_kernel BundleAtlasWitness.uU_continuous
assert_pure_kernel BundleAtlasWitness.fourDimBundle
assert_pure_kernel BundleAtlasWitness.trivB
assert_pure_kernel BundleAtlasWitness.frameChart
assert_pure_kernel BundleAtlasWitness.frameLTB
assert_pure_kernel BundleAtlasWitness.starTrans_frame
assert_pure_kernel BundleAtlasWitness.frameConnection
assert_pure_kernel BundleAtlasWitness.domain_cover
assert_pure_kernel BundleAtlasWitness.fourDimConnection
assert_pure_kernel BundleAtlasWitness.fourDim_lift_existsUnique
assert_pure_kernel BundleAtlasWitness.fourDim_starTrans_eq
assert_pure_kernel BundleAtlasWitness.fourDim_starTrans_nonconstant
assert_pure_kernel BundleAtlasWitness.fourDim_no_single_chart
assert_pure_kernel BundleAtlasWitness.fourDim_unstarred_no_left_law

end UnitaryBundleLift

end PhysProof
