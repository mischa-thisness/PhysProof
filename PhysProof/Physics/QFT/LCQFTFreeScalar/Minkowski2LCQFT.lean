import PhysProof.Physics.QFT.LCQFTFreeScalar.GreenHyperbolicFunctor
import PhysProof.Physics.QFT.LCQFTFreeScalar.Minkowski2Wave
import PhysProof.ThirdParty.DeepMind.PaperLib.Geometry.Lorentzian.CausalPushUp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.Separation.Regular
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! 1+1D Free Massless Scalar Field as a Locally Covariant C*-QFT — BFV model with time-slice. -/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Manifold Classical

namespace PhysProof.LCQFT.FreeScalar.Minkowski2

section Regions

structure Minkowski2Region where
  carrier : Set (ℝ × ℝ)
  isOpen : IsOpen carrier
  causallyConvex : ∀ x ∈ carrier, ∀ y ∈ carrier, ∀ z : ℝ × ℝ,
    PlanePrecedes x z → PlanePrecedes z y → z ∈ carrier

theorem planePrecedes_refl (x : ℝ × ℝ) : PlanePrecedes x x := by
  rw [planePrecedes_iff_null]
  exact ⟨le_rfl, le_rfl⟩

theorem planePrecedes_trans {x y z : ℝ × ℝ} (hxy : PlanePrecedes x y)
    (hyz : PlanePrecedes y z) : PlanePrecedes x z := by
  rw [planePrecedes_iff_null] at hxy hyz ⊢
  exact ⟨hxy.1.trans hyz.1, hxy.2.trans hyz.2⟩

theorem planePrecedes_antisymm {x y : ℝ × ℝ} (hxy : PlanePrecedes x y)
    (hyx : PlanePrecedes y x) : x = y := by
  rw [planePrecedes_iff_null] at hxy hyx
  apply toNull.injective
  exact Prod.ext (le_antisymm hxy.1 hyx.1) (le_antisymm hxy.2 hyx.2)

@[reducible] def Minkowski2Region.causalOrder (U : Minkowski2Region) :
    HasCausalOrder U.carrier where
  causallyPrecedes x y := PlanePrecedes x.val y.val
  refl x := planePrecedes_refl x.val
  trans hxy hyz := planePrecedes_trans hxy hyz

def Minkowski2Region.toGlobHypSpacetime (U : Minkowski2Region) : GlobHypSpacetime.{0} where
  carrier := U.carrier
  dim := 2
  topology := inferInstance
  order := U.causalOrder
  isGloballyHyperbolic :=
    @IsGloballyHyperbolicOrder.mk U.carrier inferInstance U.causalOrder
      (fun x y hxy hyx => Subtype.ext (planePrecedes_antisymm hxy hyx))
      (fun x y => by
        let D : Set U.carrier := {z | PlanePrecedes x.val z.val ∧ PlanePrecedes z.val y.val}
        have hcomp : IsCompact (planeCausalFuture {x.val} ∩ planeCausalPast {y.val}) :=
          isCompact_planeCausalInter isCompact_singleton isCompact_singleton
        have him : Subtype.val '' D = planeCausalFuture {x.val} ∩ planeCausalPast {y.val} := by
          ext z
          constructor
          · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
            exact ⟨⟨x.val, mem_singleton _, hw1⟩, ⟨y.val, mem_singleton _, hw2⟩⟩
          · rintro ⟨⟨_, rfl, h1⟩, ⟨_, rfl, h2⟩⟩
            exact ⟨⟨z, U.causallyConvex x.val x.property y.val y.property z h1 h2⟩,
              ⟨h1, h2⟩, rfl⟩
        change IsCompact D
        rw [Topology.IsInducing.subtypeVal.isCompact_iff, him]
        exact hcomp)

def fullPlane : Minkowski2Region where
  carrier := Set.univ
  isOpen := isOpen_univ
  causallyConvex _ _ _ _ _ _ _ := trivial

def timeSlab (a b : ℝ) : Minkowski2Region where
  carrier := {p : ℝ × ℝ | a < p.1 ∧ p.1 < b}
  isOpen := (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_fst continuous_const)
  causallyConvex _ hx _ hy _ hxz hzy :=
    ⟨lt_of_lt_of_le hx.1 hxz.1, lt_of_le_of_lt hzy.1 hy.2⟩

def timeSlabUnit : Minkowski2Region := timeSlab (-1) 1

def diamond (p q : ℝ × ℝ) : Minkowski2Region where
  carrier := {z : ℝ × ℝ | PlaneChronological p z ∧ PlaneChronological z q}
  isOpen := by
    have heq : {z : ℝ × ℝ | PlaneChronological p z ∧ PlaneChronological z q} =
        ({z | (toNull p).1 < (toNull z).1} ∩ {z | (toNull p).2 < (toNull z).2}) ∩
        ({z | (toNull z).1 < (toNull q).1} ∩ {z | (toNull z).2 < (toNull q).2}) := by
      ext z
      simp only [mem_ofPred_eq, mem_inter_iff, planeChronological_iff, toNull_apply, and_assoc]
    rw [heq]
    exact ((isOpen_lt continuous_const (continuous_fst.comp toNull.continuous)).inter
      (isOpen_lt continuous_const (continuous_snd.comp toNull.continuous))).inter
      ((isOpen_lt (continuous_fst.comp toNull.continuous) continuous_const).inter
        (isOpen_lt (continuous_snd.comp toNull.continuous) continuous_const))
  causallyConvex x hx y hy z hxz hzy := by
    have hx' := (planeChronological_iff p x).1 hx.1
    have hy' := (planeChronological_iff y q).1 hy.2
    have hxz' := (planePrecedes_iff x z).1 hxz
    have hzy' := (planePrecedes_iff z y).1 hzy
    exact ⟨(planeChronological_iff p z).2 ⟨lt_of_lt_of_le hx'.1 hxz'.1, lt_of_lt_of_le hx'.2 hxz'.2⟩,
      (planeChronological_iff z q).2 ⟨lt_of_le_of_lt hzy'.1 hy'.1, lt_of_le_of_lt hzy'.2 hy'.2⟩⟩

def unitDiamond : Minkowski2Region := diamond (-1, 0) (1, 0)

def rightDiamond : Minkowski2Region := diamond (-1, 3) (1, 3)

def extendZero (U : Minkowski2Region) (φ : U.carrier → ℝ) (p : ℝ × ℝ) : ℝ :=
  if h : p ∈ U.carrier then φ ⟨p, h⟩ else 0

@[simp] theorem extendZero_val (U : Minkowski2Region) (φ : U.carrier → ℝ) (x : U.carrier) :
    extendZero U φ x.val = φ x := by
  simp [extendZero, x.property]

theorem extendZero_notMem (U : Minkowski2Region) (φ : U.carrier → ℝ) {p : ℝ × ℝ}
    (hp : p ∉ U.carrier) : extendZero U φ p = 0 := by
  simp [extendZero, hp]

theorem extendZero_zero (U : Minkowski2Region) : extendZero U 0 = 0 := by
  ext p; by_cases h : p ∈ U.carrier <;> simp [extendZero, h]

theorem extendZero_add (U : Minkowski2Region) (φ ψ : U.carrier → ℝ) :
    extendZero U (φ + ψ) = extendZero U φ + extendZero U ψ := by
  ext p; by_cases h : p ∈ U.carrier <;> simp [extendZero, h]

theorem extendZero_smul (U : Minkowski2Region) (c : ℝ) (φ : U.carrier → ℝ) :
    extendZero U (c • φ) = c • extendZero U φ := by
  ext p; by_cases h : p ∈ U.carrier <;> simp [extendZero, h]

theorem extendZero_mul (U : Minkowski2Region) (φ ψ : U.carrier → ℝ) :
    extendZero U (φ * ψ) = extendZero U φ * extendZero U ψ := by
  ext p; by_cases h : p ∈ U.carrier <;> simp [extendZero, h]

theorem exists_global_smooth_eq_on_nhds {U : Set (ℝ × ℝ)} (hU : IsOpen U) {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ U) {x : ℝ × ℝ} (hx : x ∈ U) :
    ∃ (φ' : ℝ × ℝ → ℝ) (W : Set (ℝ × ℝ)),
      ContDiff ℝ ∞ φ' ∧ IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ ∀ y ∈ W, φ' y = φ y := by
  obtain ⟨ρ, W₀, hρ_sm, -, hρ_ts, hW₀_open, hxW₀, hρW₀⟩ :=
    exists_smooth_cutoff_on_compact_subset_open isCompact_singleton hU (singleton_subset_iff.2 hx)
  let φ' : ℝ × ℝ → ℝ := fun y => ρ y * φ y
  have hφ'_sm : ContDiff ℝ ∞ φ' := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ U
    · exact hρ_sm.contDiffAt.mul (hφ.contDiffAt (hU.mem_nhds hy))
    · have hnot : y ∉ tsupport ρ := fun h => hy (hρ_ts h)
      refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with z hz
      dsimp only [φ']
      rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
  refine ⟨φ', U ∩ W₀, hφ'_sm, hU.inter hW₀_open, ⟨hx, hxW₀ rfl⟩, inter_subset_left, ?_⟩
  intro y hy
  dsimp only [φ']
  rw [hρW₀ y hy.2, one_mul]

theorem contDiffOn_box2 {U : Set (ℝ × ℝ)} (hU : IsOpen U) {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ U) : ContDiffOn ℝ ∞ (box2 φ) U := by
  intro x hx
  obtain ⟨φ', W, hφ'_sm, hW_open, hxW, -, hW_eq⟩ := exists_global_smooth_eq_on_nhds hU hφ hx
  have hbox_eq : box2 φ =ᶠ[𝓝 x] box2 φ' := by
    filter_upwards [hW_open.mem_nhds hxW] with y hy
    exact box2_local hW_open (fun z hz => (hW_eq z hz).symm) y hy
  exact ((contDiff_box2 hφ'_sm).contDiffAt.congr_of_eventuallyEq hbox_eq).contDiffWithinAt

theorem box2_add_on {U : Set (ℝ × ℝ)} (hU : IsOpen U) {φ ψ : ℝ × ℝ → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ U) (hψ : ContDiffOn ℝ ∞ ψ U) {x : ℝ × ℝ} (hx : x ∈ U) :
    box2 (φ + ψ) x = box2 φ x + box2 ψ x := by
  obtain ⟨φ', W₁, hφ', hW₁, hx₁, -, h1⟩ := exists_global_smooth_eq_on_nhds hU hφ hx
  obtain ⟨ψ', W₂, hψ', hW₂, hx₂, -, h2⟩ := exists_global_smooth_eq_on_nhds hU hψ hx
  have hW : IsOpen (W₁ ∩ W₂) := hW₁.inter hW₂
  have hxW : x ∈ W₁ ∩ W₂ := ⟨hx₁, hx₂⟩
  rw [box2_local hW (fun y hy => show (φ + ψ) y = (φ' + ψ') y by
      simp [h1 y hy.1, h2 y hy.2]) x hxW,
    box2_add hφ' hψ', Pi.add_apply,
    box2_local hW₁ (fun y hy => h1 y hy) x hx₁,
    box2_local hW₂ (fun y hy => h2 y hy) x hx₂]

theorem box2_smul_on {U : Set (ℝ × ℝ)} (hU : IsOpen U) (c : ℝ) {φ : ℝ × ℝ → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ U) {x : ℝ × ℝ} (hx : x ∈ U) :
    box2 (c • φ) x = c * box2 φ x := by
  obtain ⟨φ', W, hφ', hW, hxW, -, h1⟩ := exists_global_smooth_eq_on_nhds hU hφ hx
  rw [box2_local hW (fun y hy => show (c • φ) y = (c • φ') y by simp [h1 y hy]) x hxW,
    box2_smul c hφ', Pi.smul_apply, smul_eq_mul,
    box2_local hW (fun y hy => h1 y hy) x hxW]

theorem dFirst_dSecond_eq_dSecond_dFirst_on {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiffOn ℝ ∞ ψ Ω) {q : ℝ × ℝ} (hq : q ∈ Ω) :
    dFirst (dSecond ψ) q = dSecond (dFirst ψ) q := by
  obtain ⟨ψ', W, hψ', hW, hqW, -, h1⟩ := exists_global_smooth_eq_on_nhds hΩ hψ hq
  have hd1 : ∀ r ∈ W, dFirst ψ r = dFirst ψ' r :=
    fderiv_eval_local hW (fun r hr => (h1 r hr).symm) (1, 0)
  have hd2 : ∀ r ∈ W, dSecond ψ r = dSecond ψ' r :=
    fderiv_eval_local hW (fun r hr => (h1 r hr).symm) (0, 1)
  change fderiv ℝ (dSecond ψ) q (1, 0) = fderiv ℝ (dFirst ψ) q (0, 1)
  rw [fderiv_eval_local hW hd2 (1, 0) q hqW, fderiv_eval_local hW hd1 (0, 1) q hqW]
  exact dFirst_dSecond_eq_dSecond_dFirst hψ' q

theorem box2_apply_eq_four_dSecond_dFirst_on {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiffOn ℝ ∞ φ U) {p : ℝ × ℝ} (hp : p ∈ U) :
    box2 φ p = 4 * dSecond (dFirst (φ ∘ fromNull)) (toNull p) := by
  obtain ⟨φ', W, hφ', hW, hpW, -, h1⟩ := exists_global_smooth_eq_on_nhds hU hφ hp
  have hW' : IsOpen (toNull '' W) := toNull.toHomeomorph.isOpenMap W hW
  have hqW' : toNull p ∈ toNull '' W := ⟨p, hpW, rfl⟩
  have hcomp_eq : ∀ r ∈ toNull '' W, (φ ∘ fromNull) r = (φ' ∘ fromNull) r := by
    rintro _ ⟨y, hy, rfl⟩
    change φ (fromNull (toNull y)) = φ' (fromNull (toNull y))
    rw [fromNull_toNull]
    exact (h1 y hy).symm
  have hd1 : ∀ r ∈ toNull '' W, dFirst (φ ∘ fromNull) r = dFirst (φ' ∘ fromNull) r :=
    fderiv_eval_local hW' hcomp_eq (1, 0)
  have hd2 := fderiv_eval_local hW' hd1 (0, 1) (toNull p) hqW'
  rw [box2_local hW (fun y hy => (h1 y hy).symm) p hpW,
    box2_apply_eq_four_dSecond_dFirst hφ' p, dSecond, dSecond, hd2]

abbrev RegionSmoothFn (U : Minkowski2Region) :=
  { φ : U.carrier → ℝ // ContDiffOn ℝ ∞ (extendZero U φ) U.carrier }

def regionSmoothSubmodule (U : Minkowski2Region) : Submodule ℝ (U.carrier → ℝ) where
  carrier := { φ | ContDiffOn ℝ ∞ (extendZero U φ) U.carrier }
  zero_mem' := by rw [mem_ofPred_eq, extendZero_zero]; exact contDiffOn_const
  add_mem' {φ ψ} hφ hψ := by
    rw [mem_ofPred_eq, extendZero_add]
    exact hφ.add hψ
  smul_mem' c {φ} hφ := by
    rw [mem_ofPred_eq, extendZero_smul]
    exact hφ.const_smul c

abbrev RegionTestFn (U : Minkowski2Region) :=
  { f : ℝ × ℝ → ℝ // ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ U.carrier }

def regionTestSubmodule (U : Minkowski2Region) : Submodule ℝ (ℝ × ℝ → ℝ) where
  carrier := { f | ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ U.carrier }
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero, by simp⟩
  add_mem' {f g} hf hg :=
    ⟨hf.1.add hg.1, hf.2.1.add hg.2.1,
      (tsupport_add (f := f) (g := g)).trans (union_subset hf.2.2 hg.2.2)⟩
  smul_mem' c {f} hf :=
    ⟨hf.1.const_smul c, hf.2.1.smul_left,
      (tsupport_smul_subset_right (fun _ : ℝ × ℝ => c) f).trans hf.2.2⟩

theorem smooth_contDiffOn {U : Minkowski2Region} (u : regionSmoothSubmodule U) :
    ContDiffOn ℝ ∞ (extendZero U u.val) U.carrier := u.property

theorem test_contDiff {U : Minkowski2Region} (f : regionTestSubmodule U) :
    ContDiff ℝ ∞ f.val :=
  (show ContDiff ℝ ∞ f.val ∧ HasCompactSupport f.val ∧ tsupport f.val ⊆ U.carrier from f.property).1

theorem test_hasCompactSupport {U : Minkowski2Region} (f : regionTestSubmodule U) :
    HasCompactSupport f.val :=
  (show ContDiff ℝ ∞ f.val ∧ HasCompactSupport f.val ∧ tsupport f.val ⊆ U.carrier from f.property).2.1

theorem test_tsupport {U : Minkowski2Region} (f : regionTestSubmodule U) :
    tsupport f.val ⊆ U.carrier :=
  (show ContDiff ℝ ∞ f.val ∧ HasCompactSupport f.val ∧ tsupport f.val ⊆ U.carrier from f.property).2.2

def mkTest (U : Minkowski2Region) (f : ℝ × ℝ → ℝ) (h1 : ContDiff ℝ ∞ f)
    (h2 : HasCompactSupport f) (h3 : tsupport f ⊆ U.carrier) : regionTestSubmodule U :=
  ⟨f, show ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ U.carrier from ⟨h1, h2, h3⟩⟩

theorem tsupport_restrict_val_eq (U : Minkowski2Region) (f : ℝ × ℝ → ℝ)
    (hsub : tsupport f ⊆ U.carrier) :
    Subtype.val '' tsupport (fun x : U.carrier => f x.val) = tsupport f := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hsup : Subtype.val '' Function.support (fun y : U.carrier => f y.val) ⊆
        Function.support f := by
      rintro _ ⟨y, hy, rfl⟩
      exact hy
    exact closure_mono hsup (image_closure_subset_closure_image continuous_subtypeVal ⟨x, hx, rfl⟩)
  · intro hp
    have hpU : p ∈ U.carrier := hsub hp
    refine ⟨⟨p, hpU⟩, ?_, rfl⟩
    unfold tsupport at hp ⊢
    rw [mem_closure_iff] at hp ⊢
    intro O hO hpO
    obtain ⟨V, hV_open, rfl⟩ := isOpen_induced_iff.1 hO
    obtain ⟨q, hqV, hqf⟩ := hp (V ∩ U.carrier) (hV_open.inter U.isOpen) ⟨hpO, hpU⟩
    exact ⟨⟨q, hqV.2⟩, hqV.1, hqf⟩

private theorem regionGreen_pair_P_symm (U : Minkowski2Region)
    (f g : regionTestSubmodule U) (u : regionSmoothSubmodule U)
    (hg : ∀ x : U.carrier, g.val x.val = box2 (extendZero U (fun y => f.val y.val)) x.val) :
    ∫ p : ℝ × ℝ, f.val p * extendZero U (fun x => box2 (extendZero U u.val) x.val) p =
      ∫ p : ℝ × ℝ, g.val p * extendZero U u.val p := by
  obtain ⟨ρ, W, hρ_sm, -, hρ_ts, hW_open, hfW, hρW⟩ :=
    exists_smooth_cutoff_on_compact_subset_open (test_hasCompactSupport f) U.isOpen (test_tsupport f)
  let u' : ℝ × ℝ → ℝ := fun p => ρ p * extendZero U u.val p
  have hu'_sm : ContDiff ℝ ∞ u' := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : p ∈ U.carrier
    · exact hρ_sm.contDiffAt.mul ((smooth_contDiffOn u).contDiffAt (U.isOpen.mem_nhds hp))
    · have hnot : p ∉ tsupport ρ := fun h => hp (hρ_ts h)
      refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with q hq
      dsimp only [u']
      rw [image_eq_zero_of_notMem_tsupport hq, zero_mul]
  have hL : ∀ p : ℝ × ℝ,
      f.val p * extendZero U (fun x => box2 (extendZero U u.val) x.val) p =
        f.val p * box2 u' p := by
    intro p
    by_cases hp : p ∈ tsupport f.val
    · have hpU : p ∈ U.carrier := test_tsupport f hp
      have hpW : p ∈ W := hfW hp
      rw [extendZero_val U _ ⟨p, hpU⟩]
      congr 1
      exact box2_local hW_open (fun q hq => by dsimp only [u']; rw [hρW q hq, one_mul]) p hpW
    · have hf0 : f.val p = 0 := image_eq_zero_of_notMem_tsupport hp
      rw [hf0, zero_mul, zero_mul]
  have hR : ∀ p : ℝ × ℝ, box2 f.val p * extendZero U u.val p = box2 f.val p * u' p := by
    intro p
    by_cases hp : p ∈ tsupport f.val
    · have hpW : p ∈ W := hfW hp
      dsimp only [u']
      rw [hρW p hpW, one_mul]
    · have hnot : p ∉ tsupport (box2 f.val) := fun h => hp (tsupport_box2_subset f.val h)
      rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul, zero_mul]
  have hgeq : ∀ p : ℝ × ℝ, g.val p = box2 f.val p := by
    intro p
    by_cases hp : p ∈ U.carrier
    · rw [hg ⟨p, hp⟩]
      exact box2_local U.isOpen
        (fun q hq => extendZero_val U (fun x => f.val x.val) ⟨q, hq⟩) p hp
    · have hg0 : g.val p = 0 := image_eq_zero_of_notMem_tsupport fun h => hp (test_tsupport g h)
      have hbf0 : box2 f.val p = 0 := image_eq_zero_of_notMem_tsupport
        fun h => hp (test_tsupport f (tsupport_box2_subset f.val h))
      rw [hg0, hbf0]
  calc
    ∫ p, f.val p * extendZero U (fun x => box2 (extendZero U u.val) x.val) p
        = ∫ p, f.val p * box2 u' p := integral_congr_ae (Eventually.of_forall hL)
    _ = ∫ p, box2 f.val p * u' p :=
          integral_mul_box2 (test_contDiff f) (test_hasCompactSupport f) hu'_sm
    _ = ∫ p, box2 f.val p * extendZero U u.val p :=
          integral_congr_ae (Eventually.of_forall fun p => (hR p).symm)
    _ = ∫ p, g.val p * extendZero U u.val p :=
          integral_congr_ae (Eventually.of_forall fun p => by dsimp only; rw [hgeq p])

private def regionToSmooth (U : Minkowski2Region) :
    regionTestSubmodule U →ₗ[ℝ] regionSmoothSubmodule U where
  toFun f :=
    ⟨fun x => f.val x.val, by
      change ContDiffOn ℝ ∞ (extendZero U (fun x => f.val x.val)) U.carrier
      refine (test_contDiff f).contDiffOn.congr fun p hp => ?_
      exact extendZero_val U (fun x => f.val x.val) ⟨p, hp⟩⟩
  map_add' _ _ := by ext x; rfl
  map_smul' _ _ := by ext x; rfl

private theorem regionToSmooth_choose_eq {U : Minkowski2Region}
    {v : regionSmoothSubmodule U} (h : ∃ a, regionToSmooth U a = v) (x : U.carrier) :
    h.choose.val x.val = v.val x :=
  congrFun (congrArg Subtype.val h.choose_spec) x

def regionGreenSystem (U : Minkowski2Region) :
    GreenHyperbolicSystem U.toGlobHypSpacetime where
  isClosed_causalFuture {K} hK := by
    have hKc : IsCompact (Subtype.val '' K) := hK.image continuous_subtypeVal
    have hcl : IsClosed ((Subtype.val : U.carrier → ℝ × ℝ) ⁻¹'
        planeCausalFuture (Subtype.val '' K)) :=
      (isClosed_planeCausalFuture hKc).preimage continuous_subtypeVal
    have heq : (causalFuture U.toGlobHypSpacetime K : Set U.carrier) =
        (Subtype.val : U.carrier → ℝ × ℝ) ⁻¹' planeCausalFuture (Subtype.val '' K) := by
      ext x
      constructor
      · rintro ⟨y, hy, hyx⟩
        exact ⟨y.val, ⟨y, hy, rfl⟩, hyx⟩
      · rintro ⟨p, ⟨y, hy, rfl⟩, hyx⟩
        exact ⟨y, hy, hyx⟩
    change IsClosed (causalFuture U.toGlobHypSpacetime K : Set U.carrier)
    rw [heq]
    exact hcl
  isClosed_causalPast {K} hK := by
    have hKc : IsCompact (Subtype.val '' K) := hK.image continuous_subtypeVal
    have hcl : IsClosed ((Subtype.val : U.carrier → ℝ × ℝ) ⁻¹'
        planeCausalPast (Subtype.val '' K)) :=
      (isClosed_planeCausalPast hKc).preimage continuous_subtypeVal
    have heq : (causalPast U.toGlobHypSpacetime K : Set U.carrier) =
        (Subtype.val : U.carrier → ℝ × ℝ) ⁻¹' planeCausalPast (Subtype.val '' K) := by
      ext x
      constructor
      · rintro ⟨y, hy, hxy⟩
        exact ⟨y.val, ⟨y, hy, rfl⟩, hxy⟩
      · rintro ⟨p, ⟨y, hy, rfl⟩, hxy⟩
        exact ⟨y, hy, hxy⟩
    change IsClosed (causalPast U.toGlobHypSpacetime K : Set U.carrier)
    rw [heq]
    exact hcl
  isCompact_causalInter {K₁ K₂} hK₁ hK₂ := by
    have hK₁c : IsCompact (Subtype.val '' K₁) := hK₁.image continuous_subtypeVal
    have hK₂c : IsCompact (Subtype.val '' K₂) := hK₂.image continuous_subtypeVal
    have hcomp := isCompact_planeCausalInter hK₁c hK₂c
    have him : (Subtype.val : U.carrier → ℝ × ℝ) '' (causalFuture U.toGlobHypSpacetime K₁ ∩
        causalPast U.toGlobHypSpacetime K₂) =
        planeCausalFuture (Subtype.val '' K₁) ∩ planeCausalPast (Subtype.val '' K₂) := by
      ext z
      constructor
      · rintro ⟨w, ⟨⟨x, hx, hxw⟩, ⟨y, hy, hwy⟩⟩, rfl⟩
        exact ⟨⟨x.val, ⟨x, hx, rfl⟩, hxw⟩, ⟨y.val, ⟨y, hy, rfl⟩, hwy⟩⟩
      · rintro ⟨⟨p, ⟨x, hx, rfl⟩, hxz⟩, ⟨q, ⟨y, hy, rfl⟩, hzy⟩⟩
        exact ⟨⟨z, U.causallyConvex x.val x.property y.val y.property z hxz hzy⟩,
          ⟨⟨x, hx, hxz⟩, ⟨y, hy, hzy⟩⟩, rfl⟩
    have hind : Topology.IsInducing (Subtype.val : U.carrier → ℝ × ℝ) :=
      Topology.IsInducing.subtypeVal
    change IsCompact (causalFuture U.toGlobHypSpacetime K₁ ∩
      causalPast U.toGlobHypSpacetime K₂ : Set U.carrier)
    rw [hind.isCompact_iff, him]
    exact hcomp
  SmoothFn := regionSmoothSubmodule U
  eval := (regionSmoothSubmodule U).subtype
  eval_injective := Subtype.val_injective
  mulSmooth :=
    { toFun := fun u =>
        { toFun := fun v =>
            ⟨u.val * v.val, by
              change ContDiffOn ℝ ∞ (extendZero U (u.val * v.val)) U.carrier
              rw [extendZero_mul]
              exact (smooth_contDiffOn u).mul (smooth_contDiffOn v)⟩
          map_add' := fun v₁ v₂ => by ext x; dsimp; ring
          map_smul' := fun c v => by ext x; dsimp; ring }
      map_add' := fun u₁ u₂ => by ext v x; dsimp; ring
      map_smul' := fun c u => by ext v x; dsimp; ring }
  eval_mulSmooth u v x := rfl
  TestFn := regionTestSubmodule U
  toSmooth := regionToSmooth U
  toSmooth_injective := by
    intro f g hfg
    apply Subtype.ext
    ext p
    by_cases hp : p ∈ U.carrier
    · exact congrFun (congrArg Subtype.val hfg) ⟨p, hp⟩
    · have hf0 : f.val p = 0 := image_eq_zero_of_notMem_tsupport fun h => hp (test_tsupport f h)
      have hg0 : g.val p = 0 := image_eq_zero_of_notMem_tsupport fun h => hp (test_tsupport g h)
      rw [hf0, hg0]
  hasCompactSupport f := by
    change IsCompact (tsupport (fun x : U.carrier => f.val x.val))
    rw [Topology.IsInducing.subtypeVal.isCompact_iff,
      tsupport_restrict_val_eq U f.val (test_tsupport f)]
    exact test_hasCompactSupport f
  ofCompactSupport u hu := by
    let K : Set (ℝ × ℝ) := Subtype.val '' tsupport u.val
    have hKcomp : IsCompact K := hu.image continuous_subtypeVal
    have hKclosed : IsClosed K := hKcomp.isClosed
    have hKU : K ⊆ U.carrier := by rintro _ ⟨x, -, rfl⟩; exact x.property
    have hts : tsupport (extendZero U u.val) ⊆ K := by
      refine closure_minimal (fun p hp => ?_) hKclosed
      by_cases hpU : p ∈ U.carrier
      · refine ⟨⟨p, hpU⟩, subset_tsupport u.val ?_, rfl⟩
        intro h0
        exact hp (by rw [extendZero_val U u.val ⟨p, hpU⟩, h0])
      · exact (hp (extendZero_notMem U u.val hpU)).elim
    have hsm : ContDiff ℝ ∞ (extendZero U u.val) := by
      rw [contDiff_iff_contDiffAt]
      intro p
      by_cases hp : p ∈ U.carrier
      · exact (smooth_contDiffOn u).contDiffAt (U.isOpen.mem_nhds hp)
      · have hpK : p ∉ K := fun h => hp (hKU h)
        refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [hKclosed.isOpen_compl.mem_nhds hpK] with q hq
        exact image_eq_zero_of_notMem_tsupport fun h => hq (hts h)
    refine ⟨mkTest U (extendZero U u.val) hsm (hKcomp.of_isClosed_subset isClosed_closure hts)
      (hts.trans hKU), ?_⟩
    ext x
    exact extendZero_val U u.val x
  exists_cutoff {K} hK := by
    have hKc : IsCompact (Subtype.val '' K) := hK.image continuous_subtypeVal
    have hKU : Subtype.val '' K ⊆ U.carrier := by rintro _ ⟨x, -, rfl⟩; exact x.property
    obtain ⟨ρ, W, hρ_sm, hρ_comp, hρ_ts, hW_open, hKW, hρW⟩ :=
      exists_smooth_cutoff_on_compact_subset_open hKc U.isOpen hKU
    refine ⟨mkTest U ρ hρ_sm hρ_comp hρ_ts, Subtype.val ⁻¹' W,
      hW_open.preimage continuous_subtypeVal,
      fun x hx => hKW ⟨x, hx, rfl⟩, fun x hx => hρW x.val hx⟩
  P :=
    { toFun := fun u =>
        ⟨fun x => box2 (extendZero U u.val) x.val, by
          change ContDiffOn ℝ ∞ (extendZero U (fun x => box2 (extendZero U u.val) x.val)) U.carrier
          refine (contDiffOn_box2 U.isOpen (smooth_contDiffOn u)).congr fun p hp => ?_
          exact extendZero_val U (fun x => box2 (extendZero U u.val) x.val) ⟨p, hp⟩⟩
      map_add' := fun u v => by
        ext x
        change box2 (extendZero U (u.val + v.val)) x.val =
          box2 (extendZero U u.val) x.val + box2 (extendZero U v.val) x.val
        rw [extendZero_add]
        exact box2_add_on U.isOpen (smooth_contDiffOn u) (smooth_contDiffOn v) x.property
      map_smul' := fun c u => by
        ext x
        change box2 (extendZero U (c • u.val)) x.val = c * box2 (extendZero U u.val) x.val
        rw [extendZero_smul]
        exact box2_smul_on U.isOpen c (smooth_contDiffOn u) x.property }
  P_local {u v W} hW heq x hx := by
    have hW' : IsOpen (Subtype.val '' W) :=
      U.isOpen.isOpenMap_subtypeVal W hW
    refine box2_local hW' (fun p hp => ?_) x.val ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hp
    rw [extendZero_val, extendZero_val]
    exact heq y hy
  E_ret :=
    { toFun := fun f =>
        ⟨fun x => E_ret f.val x.val, by
          change ContDiffOn ℝ ∞ (extendZero U (fun x => E_ret f.val x.val)) U.carrier
          refine (contDiff_E_ret (test_contDiff f) (test_hasCompactSupport f)).contDiffOn.congr
            fun p hp => extendZero_val U (fun x => E_ret f.val x.val) ⟨p, hp⟩⟩
      map_add' := fun f g => by
        ext x
        change E_ret (f.val + g.val) x.val = E_ret f.val x.val + E_ret g.val x.val
        rw [E_ret_add ((test_contDiff f).continuous.integrable_of_hasCompactSupport
            (test_hasCompactSupport f))
          ((test_contDiff g).continuous.integrable_of_hasCompactSupport (test_hasCompactSupport g))]
        rfl
      map_smul' := fun c f => by
        ext x
        change E_ret (c • f.val) x.val = c * E_ret f.val x.val
        rw [E_ret_smul]
        rfl }
  E_adv :=
    { toFun := fun f =>
        ⟨fun x => E_adv f.val x.val, by
          change ContDiffOn ℝ ∞ (extendZero U (fun x => E_adv f.val x.val)) U.carrier
          refine (contDiff_E_adv (test_contDiff f) (test_hasCompactSupport f)).contDiffOn.congr
            fun p hp => extendZero_val U (fun x => E_adv f.val x.val) ⟨p, hp⟩⟩
      map_add' := fun f g => by
        ext x
        change E_adv (f.val + g.val) x.val = E_adv f.val x.val + E_adv g.val x.val
        rw [E_adv_add ((test_contDiff f).continuous.integrable_of_hasCompactSupport
            (test_hasCompactSupport f))
          ((test_contDiff g).continuous.integrable_of_hasCompactSupport (test_hasCompactSupport g))]
        rfl
      map_smul' := fun c f => by
        ext x
        change E_adv (c • f.val) x.val = c * E_adv f.val x.val
        rw [E_adv_smul]
        rfl }
  P_E_ret f := by
    ext x
    change box2 (extendZero U (fun y => E_ret f.val y.val)) x.val = f.val x.val
    rw [box2_local U.isOpen (fun p hp => extendZero_val U (fun y => E_ret f.val y.val) ⟨p, hp⟩)
      x.val x.property, box2_E_ret (test_contDiff f) (test_hasCompactSupport f)]
  P_E_adv f := by
    ext x
    change box2 (extendZero U (fun y => E_adv f.val y.val)) x.val = f.val x.val
    rw [box2_local U.isOpen (fun p hp => extendZero_val U (fun y => E_adv f.val y.val) ⟨p, hp⟩)
      x.val x.property, box2_E_adv (test_contDiff f) (test_hasCompactSupport f)]
  tsupport_E_ret f := by
    intro x hx
    have hsup : Subtype.val '' Function.support (fun y : U.carrier => E_ret f.val y.val) ⊆
        Function.support (E_ret f.val) := by
      rintro _ ⟨y, hy, rfl⟩; exact hy
    have hx' : x.val ∈ tsupport (E_ret f.val) :=
      closure_mono hsup (image_closure_subset_closure_image continuous_subtypeVal ⟨x, hx, rfl⟩)
    obtain ⟨q, hq, hqx⟩ := tsupport_E_ret_subset (test_hasCompactSupport f) hx'
    have hqU : q ∈ U.carrier := test_tsupport f hq
    have hq_mem : (⟨q, hqU⟩ : U.carrier) ∈ tsupport (fun y : U.carrier => f.val y.val) := by
      have heq := tsupport_restrict_val_eq U f.val (test_tsupport f)
      rw [← heq] at hq
      obtain ⟨y, hy, hyq⟩ := hq
      have : y = ⟨q, hqU⟩ := Subtype.ext hyq
      rwa [← this]
    exact ⟨⟨q, hqU⟩, hq_mem, hqx⟩
  tsupport_E_adv f := by
    intro x hx
    have hsup : Subtype.val '' Function.support (fun y : U.carrier => E_adv f.val y.val) ⊆
        Function.support (E_adv f.val) := by
      rintro _ ⟨y, hy, rfl⟩; exact hy
    have hx' : x.val ∈ tsupport (E_adv f.val) :=
      closure_mono hsup (image_closure_subset_closure_image continuous_subtypeVal ⟨x, hx, rfl⟩)
    obtain ⟨q, hq, hxq⟩ := tsupport_E_adv_subset (test_hasCompactSupport f) hx'
    have hqU : q ∈ U.carrier := test_tsupport f hq
    have hq_mem : (⟨q, hqU⟩ : U.carrier) ∈ tsupport (fun y : U.carrier => f.val y.val) := by
      have heq := tsupport_restrict_val_eq U f.val (test_tsupport f)
      rw [← heq] at hq
      obtain ⟨y, hy, hyq⟩ := hq
      have : y = ⟨q, hqU⟩ := Subtype.ext hyq
      rwa [← this]
    exact ⟨⟨q, hqU⟩, hq_mem, hxq⟩
  pair :=
    { toFun := fun f =>
        { toFun := fun u => ∫ p : ℝ × ℝ, f.val p * extendZero U u.val p
          map_add' := fun u v => by
            have hint : ∀ w : regionSmoothSubmodule U,
                Integrable (fun p : ℝ × ℝ => f.val p * extendZero U w.val p) volume := by
              intro w
              have hcont : Continuous (fun p => f.val p * extendZero U w.val p) := by
                rw [continuous_iff_continuousAt]
                intro p
                by_cases hp : p ∈ U.carrier
                · exact (test_contDiff f).continuous.continuousAt.mul
                    (((smooth_contDiffOn w).continuousOn p hp).continuousAt (U.isOpen.mem_nhds hp))
                · have hnot : p ∉ tsupport f.val := fun h => hp (test_tsupport f h)
                  refine (continuousAt_const (y := (0 : ℝ))).congr ?_
                  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with q hq
                  rw [image_eq_zero_of_notMem_tsupport hq, zero_mul]
              exact hcont.integrable_of_hasCompactSupport (test_hasCompactSupport f).mul_right
            have hrew : ∀ p : ℝ × ℝ, f.val p * extendZero U (u.val + v.val) p =
                f.val p * extendZero U u.val p + f.val p * extendZero U v.val p := fun p => by
              rw [extendZero_add, Pi.add_apply, mul_add]
            change ∫ p, f.val p * extendZero U (u.val + v.val) p = _
            simp_rw [hrew]
            exact integral_add (hint u) (hint v)
          map_smul' := fun c u => by
            change ∫ p, f.val p * extendZero U (c • u.val) p =
              c * ∫ p, f.val p * extendZero U u.val p
            have hrew : (fun p : ℝ × ℝ => f.val p * extendZero U (c • u.val) p) =
                fun p => c * (f.val p * extendZero U u.val p) := by
              ext p; rw [extendZero_smul, Pi.smul_apply, smul_eq_mul]; ring
            rw [hrew, integral_const_mul] }
      map_add' := fun f g => by
        ext u
        have hint : ∀ h : regionTestSubmodule U,
            Integrable (fun p : ℝ × ℝ => h.val p * extendZero U u.val p) volume := by
          intro h
          have hcont : Continuous (fun p => h.val p * extendZero U u.val p) := by
            rw [continuous_iff_continuousAt]
            intro p
            by_cases hp : p ∈ U.carrier
            · exact (test_contDiff h).continuous.continuousAt.mul
                (((smooth_contDiffOn u).continuousOn p hp).continuousAt (U.isOpen.mem_nhds hp))
            · have hnot : p ∉ tsupport h.val := fun hm => hp (test_tsupport h hm)
              refine (continuousAt_const (y := (0 : ℝ))).congr ?_
              filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with q hq
              rw [image_eq_zero_of_notMem_tsupport hq, zero_mul]
          exact hcont.integrable_of_hasCompactSupport (test_hasCompactSupport h).mul_right
        change ∫ p, (f.val p + g.val p) * extendZero U u.val p =
          (∫ p, f.val p * extendZero U u.val p) + ∫ p, g.val p * extendZero U u.val p
        have hrew : ∀ p : ℝ × ℝ, (f.val p + g.val p) * extendZero U u.val p =
            f.val p * extendZero U u.val p + g.val p * extendZero U u.val p := fun p => by ring
        simp_rw [hrew]
        exact integral_add (hint f) (hint g)
      map_smul' := fun c f => by
        ext u
        change ∫ p, (c * f.val p) * extendZero U u.val p =
          c * ∫ p, f.val p * extendZero U u.val p
        have hrew : (fun p : ℝ × ℝ => (c * f.val p) * extendZero U u.val p) =
            fun p => c * (f.val p * extendZero U u.val p) := by
          ext p; ring
        rw [hrew, integral_const_mul] }
  pair_local f u hzero := by
    change ∫ p : ℝ × ℝ, f.val p * extendZero U u.val p = 0
    have h0 : ∀ p : ℝ × ℝ, f.val p * extendZero U u.val p = 0 := by
      intro p
      by_cases hp : p ∈ U.carrier
      · rw [extendZero_val U u.val ⟨p, hp⟩]
        rcases hzero ⟨p, hp⟩ with hf | hu
        · change f.val p = 0 at hf; rw [hf, zero_mul]
        · change u.val ⟨p, hp⟩ = 0 at hu; rw [hu, mul_zero]
      · rw [extendZero_notMem U u.val hp, mul_zero]
    simp [h0]
  pair_faithful u hu := by
    apply Subtype.ext
    ext x
    have h0 := eq_zero_of_forall_integral_mul_eq_zero U.isOpen (smooth_contDiffOn u).continuousOn
      (fun f hsm hcomp hts => hu (mkTest U f hsm hcomp hts)) x.val x.property
    rwa [extendZero_val U u.val x] at h0
  pair_symm f g := by
    change ∫ p : ℝ × ℝ, f.val p * extendZero U (fun x => g.val x.val) p =
      ∫ p : ℝ × ℝ, g.val p * extendZero U (fun x => f.val x.val) p
    congr 1
    ext p
    by_cases hp : p ∈ U.carrier
    · rw [extendZero_val U _ ⟨p, hp⟩, extendZero_val U _ ⟨p, hp⟩, mul_comm]
    · have hf0 : f.val p = 0 := image_eq_zero_of_notMem_tsupport fun h => hp (test_tsupport f h)
      have hg0 : g.val p = 0 := image_eq_zero_of_notMem_tsupport fun h => hp (test_tsupport g h)
      rw [hf0, hg0, zero_mul, zero_mul]
  pair_P_symm f u := by
    change ∫ p : ℝ × ℝ, f.val p * extendZero U (fun x => box2 (extendZero U u.val) x.val) p = _
    refine regionGreen_pair_P_symm U f _ u fun x => ?_
    exact regionToSmooth_choose_eq _ x

end Regions

section IsometricMorphisms

structure Minkowski2IsoMorphism (U V : Minkowski2Region) where
  map : ℝ × ℝ → ℝ × ℝ
  mapsTo : MapsTo map U.carrier V.carrier
  contDiffOn : ContDiffOn ℝ ∞ map U.carrier
  injOn : InjOn map U.carrier
  isometric : ∀ x ∈ U.carrier, ∀ v w : ℝ × ℝ,
    mink2Inner (fderiv ℝ map x v) (fderiv ℝ map x w) = mink2Inner v w
  orientPreserving : ∀ x ∈ U.carrier, 0 < (fderiv ℝ map x).det
  timeOrientPreserving : ∀ x ∈ U.carrier, 0 < (fderiv ℝ map x (1, 0)).1
  causallyConvex : ∀ x ∈ U.carrier, ∀ y ∈ U.carrier, ∀ z ∈ V.carrier,
    PlanePrecedes (map x) z → PlanePrecedes z (map y) → z ∈ map '' U.carrier
  preservesCausalOrder : ∀ x ∈ U.carrier, ∀ y ∈ U.carrier,
    PlanePrecedes (map x) (map y) ↔ PlanePrecedes x y

theorem det_comp_prod_real (A B : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
    (A.comp B).det = A.det * B.det := by
  change LinearMap.det (A.toLinearMap.comp B.toLinearMap) =
    LinearMap.det A.toLinearMap * LinearMap.det B.toLinearMap
  exact LinearMap.det_comp A.toLinearMap B.toLinearMap

theorem iso_linear_null_diag (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
    (hiso : ∀ v w : ℝ × ℝ, mink2Inner (L v) (L w) = mink2Inner v w)
    (hdet : 0 < L.det) (htime : 0 < (L (1, 0)).1) :
    let M : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
      toNull.toContinuousLinearMap.comp (L.comp fromNull.toContinuousLinearMap)
    (M (1, 0)).2 = 0 ∧ (M (0, 1)).1 = 0 ∧
      0 < (M (1, 0)).1 ∧ 0 < (M (0, 1)).2 ∧
      (M (1, 0)).1 * (M (0, 1)).2 = 1 ∧ L.det = 1 := by
  intro M
  set a := (M (1, 0)).1
  set b := (M (1, 0)).2
  set c := (M (0, 1)).1
  set d := (M (0, 1)).2
  have hM_det : M.det = L.det := by
    rw [det_comp_prod_real, det_comp_prod_real, det_toNull, det_fromNull]
    ring
  have hM_det_val : M.det = a * d - b * c := det_prod_real M
  have hL_from : ∀ q : ℝ × ℝ, L (fromNull q) = fromNull (M q) := fun q => by
    change L (fromNull q) = fromNull (toNull (L (fromNull q)))
    rw [fromNull_toNull]
  have hab : a * b = 0 := by
    have h := hiso (fromNull (1, 0)) (fromNull (1, 0))
    rw [hL_from, mink2Inner_fromNull, mink2Inner_fromNull] at h
    change -((a * b + b * a) / 2) = -((1 * 0 + 0 * 1) / 2) at h
    linarith
  have hcd : c * d = 0 := by
    have h := hiso (fromNull (0, 1)) (fromNull (0, 1))
    rw [hL_from, mink2Inner_fromNull, mink2Inner_fromNull] at h
    change -((c * d + d * c) / 2) = -((0 * 1 + 1 * 0) / 2) at h
    linarith
  have hadbc : a * d + b * c = 1 := by
    have h := hiso (fromNull (1, 0)) (fromNull (0, 1))
    rw [hL_from, hL_from, mink2Inner_fromNull, mink2Inner_fromNull] at h
    change -((a * d + b * c) / 2) = -((1 * 1 + 0 * 0) / 2) at h
    linarith
  have ha_ne : a ≠ 0 := by
    intro ha0
    rw [ha0, zero_mul, zero_add] at hadbc
    rw [ha0, zero_mul, zero_sub, hadbc] at hM_det_val
    linarith
  have hb0 : b = 0 := (mul_eq_zero.1 hab).resolve_left ha_ne
  have had1 : a * d = 1 := by rw [hb0, zero_mul, add_zero] at hadbc; exact hadbc
  have hd_ne : d ≠ 0 := right_ne_zero_of_mul (had1.symm ▸ one_ne_zero)
  have hc0 : c = 0 := (mul_eq_zero.1 hcd).resolve_right hd_ne
  have hLdet1 : L.det = 1 := by rw [← hM_det, hM_det_val, hb0, hc0, mul_zero, sub_zero, had1]
  have h10 : L (1, 0) = fromNull (M (1, 1)) := by
    have h : ((1 : ℝ), (0 : ℝ)) = fromNull (1, 1) := by ext <;> simp
    conv_lhs => rw [h]
    exact hL_from (1, 1)
  have hM11 : M (1, 1) = (a, d) := by
    have h : (1, 1) = ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by ext <;> norm_num
    rw [h, map_add]
    ext
    · change a + c = a; rw [hc0, add_zero]
    · change b + d = d; rw [hb0, zero_add]
  rw [h10, hM11, fromNull_apply] at htime
  have ha_pos : 0 < a := by
    by_contra hle
    push Not at hle
    have ha_neg : a < 0 := lt_of_le_of_ne hle ha_ne
    have hd_neg : d < 0 := by nlinarith
    linarith
  have hd_pos : 0 < d := by nlinarith
  exact ⟨hb0, hc0, ha_pos, hd_pos, had1, hLdet1⟩

def Minkowski2IsoMorphism.fderivEquiv {U V : Minkowski2Region}
    (ψ : Minkowski2IsoMorphism U V) {x : ℝ × ℝ} (hx : x ∈ U.carrier) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  let M : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    toNull.toContinuousLinearMap.comp ((fderiv ℝ ψ.map x).comp fromNull.toContinuousLinearMap)
  let a : ℝ := (M (1, 0)).1
  let d : ℝ := (M (0, 1)).2
  let M_equiv : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    LinearEquiv.toContinuousLinearEquiv
      ({ toFun := fun q => (a * q.1, d * q.2)
         invFun := fun q => (d * q.1, a * q.2)
         map_add' := fun p q => by ext <;> dsimp <;> ring
         map_smul' := fun c p => by ext <;> dsimp <;> ring
         left_inv := fun q => by
           have had := (iso_linear_null_diag (fderiv ℝ ψ.map x) (ψ.isometric x hx)
             (ψ.orientPreserving x hx) (ψ.timeOrientPreserving x hx)).2.2.2.2.1
           ext <;> dsimp
           · rw [← mul_assoc, mul_comm d a, had, one_mul]
           · rw [← mul_assoc, had, one_mul]
         right_inv := fun q => by
           have had := (iso_linear_null_diag (fderiv ℝ ψ.map x) (ψ.isometric x hx)
             (ψ.orientPreserving x hx) (ψ.timeOrientPreserving x hx)).2.2.2.2.1
           ext <;> dsimp
           · rw [← mul_assoc, had, one_mul]
           · rw [← mul_assoc, mul_comm d a, had, one_mul] } : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ))
  (toNull.trans M_equiv).trans fromNull

theorem Minkowski2IsoMorphism.fderivEquiv_toCLM {U V : Minkowski2Region}
    (ψ : Minkowski2IsoMorphism U V) {x : ℝ × ℝ} (hx : x ∈ U.carrier) :
    (ψ.fderivEquiv hx : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = fderiv ℝ ψ.map x := by
  have hdiag := iso_linear_null_diag (fderiv ℝ ψ.map x) (ψ.isometric x hx)
    (ψ.orientPreserving x hx) (ψ.timeOrientPreserving x hx)
  apply ContinuousLinearMap.ext
  intro v
  apply toNull.injective
  have h1 : toNull ((ψ.fderivEquiv hx : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) v) =
      (((toNull.toContinuousLinearMap.comp
          ((fderiv ℝ ψ.map x).comp fromNull.toContinuousLinearMap)) (1, 0)).1 * (toNull v).1,
       ((toNull.toContinuousLinearMap.comp
          ((fderiv ℝ ψ.map x).comp fromNull.toContinuousLinearMap)) (0, 1)).2 * (toNull v).2) := by
    change toNull (fromNull _) = _
    rw [toNull_fromNull]
    rfl
  rw [h1]
  set M := toNull.toContinuousLinearMap.comp
    ((fderiv ℝ ψ.map x).comp fromNull.toContinuousLinearMap)
  have hv : v = fromNull ((toNull v).1 • ((1 : ℝ), (0 : ℝ)) +
      (toNull v).2 • ((0 : ℝ), (1 : ℝ))) := by
    have hq : toNull v = (toNull v).1 • ((1 : ℝ), (0 : ℝ)) +
        (toNull v).2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [← hq, fromNull_toNull]
  have h2 : toNull (fderiv ℝ ψ.map x v) = M (toNull v) := by
    change toNull (fderiv ℝ ψ.map x v) = toNull (fderiv ℝ ψ.map x (fromNull (toNull v)))
    rw [fromNull_toNull]
  rw [h2]
  have hq : toNull v = (toNull v).1 • ((1 : ℝ), (0 : ℝ)) +
      (toNull v).2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_rhs => rw [hq, map_add, map_smul, map_smul]
  ext
  · change (M (1, 0)).1 * (toNull v).1 =
      (toNull v).1 * (M (1, 0)).1 + (toNull v).2 * (M (0, 1)).1
    rw [hdiag.2.1, mul_zero, add_zero, mul_comm]
  · change (M (0, 1)).2 * (toNull v).2 =
      (toNull v).1 * (M (1, 0)).2 + (toNull v).2 * (M (0, 1)).2
    rw [hdiag.1, mul_zero, zero_add, mul_comm]

theorem Minkowski2IsoMorphism.det_eq_one {U V : Minkowski2Region}
    (ψ : Minkowski2IsoMorphism U V) {x : ℝ × ℝ} (hx : x ∈ U.carrier) :
    (fderiv ℝ ψ.map x).det = 1 :=
  (iso_linear_null_diag (fderiv ℝ ψ.map x) (ψ.isometric x hx)
    (ψ.orientPreserving x hx) (ψ.timeOrientPreserving x hx)).2.2.2.2.2

private theorem hasStrictFDerivAt_image_mem_nhds {f : ℝ × ℝ → ℝ × ℝ}
    {f' : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)} {a : ℝ × ℝ} {s : Set (ℝ × ℝ)}
    (hstr : HasStrictFDerivAt f (f' : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) a) (hs : s ∈ 𝓝 a) :
    f '' s ∈ 𝓝 (f a) := by
  filter_upwards [hstr.localInverse_tendsto hs, hstr.eventually_right_inverse] with y hy1 hy2
  exact ⟨hstr.localInverse f f' a y, hy1, hy2⟩

theorem Minkowski2IsoMorphism.isOpen_image {U V : Minkowski2Region}
    (ψ : Minkowski2IsoMorphism U V) : IsOpen (ψ.map '' U.carrier) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  have hcd : ContDiffAt ℝ ∞ ψ.map x := ψ.contDiffOn.contDiffAt (U.isOpen.mem_nhds hx)
  have hf' : HasFDerivAt ψ.map (ψ.fderivEquiv hx : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) x := by
    rw [ψ.fderivEquiv_toCLM hx]
    exact (hcd.differentiableAt (by simp)).hasFDerivAt
  have hstr := hcd.hasStrictFDerivAt hf' (by simp)
  exact hasStrictFDerivAt_image_mem_nhds hstr (U.isOpen.mem_nhds hx)

theorem Minkowski2IsoMorphism.contDiffOn_invFun {U V : Minkowski2Region}
    (ψ : Minkowski2IsoMorphism U V) :
    ContDiffOn ℝ ∞ (Function.invFunOn ψ.map U.carrier) (ψ.map '' U.carrier) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := hy
  have hcd : ContDiffAt ℝ ∞ ψ.map x := ψ.contDiffOn.contDiffAt (U.isOpen.mem_nhds hx)
  have hf' : HasFDerivAt ψ.map (ψ.fderivEquiv hx : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) x := by
    rw [ψ.fderivEquiv_toCLM hx]
    exact (hcd.differentiableAt (by simp)).hasFDerivAt
  have hstr := hcd.hasStrictFDerivAt hf' (by simp)
  have hloc_cd : ContDiffAt ℝ ∞ (hcd.localInverse hf' (by simp)) (ψ.map x) :=
    hcd.to_localInverse hf' (by simp)
  have hev : Function.invFunOn ψ.map U.carrier =ᶠ[𝓝 (ψ.map x)]
      hcd.localInverse hf' (by simp) := by
    refine hstr.localInverse_unique ?_
    filter_upwards [U.isOpen.mem_nhds hx] with z hz
    exact ψ.injOn (Function.invFunOn_mem ⟨z, hz, rfl⟩) hz
      (Function.invFunOn_eq ⟨z, hz, rfl⟩)
  exact (hloc_cd.congr_of_eventuallyEq hev).contDiffWithinAt

def Minkowski2IsoMorphism.toLocMorphism {U V : Minkowski2Region}
    (ψ : Minkowski2IsoMorphism U V) :
    LocMorphism U.toGlobHypSpacetime V.toGlobHypSpacetime where
  map x := ⟨ψ.map x.val, ψ.mapsTo x.property⟩
  isOpenEmbedding := by
    have hcont : Continuous (fun x : U.carrier => (⟨ψ.map x.val, ψ.mapsTo x.property⟩ : V.carrier)) :=
      (ψ.contDiffOn.continuousOn.comp_continuous continuous_subtypeVal fun x => x.property).subtype_mk _
    have hinj : Function.Injective
        (fun x : U.carrier => (⟨ψ.map x.val, ψ.mapsTo x.property⟩ : V.carrier)) :=
      fun x y h => Subtype.ext (ψ.injOn x.property y.property (congrArg Subtype.val h))
    have hopen : IsOpenMap
        (fun x : U.carrier => (⟨ψ.map x.val, ψ.mapsTo x.property⟩ : V.carrier)) := by
      intro O hO
      have hO' : IsOpen (Subtype.val '' O) := U.isOpen.isOpenMap_subtypeVal O hO
      have him_open : IsOpen (ψ.map '' (Subtype.val '' O)) := by
        rw [isOpen_iff_mem_nhds]
        rintro _ ⟨_, ⟨x, hxO, rfl⟩, rfl⟩
        have hcd : ContDiffAt ℝ ∞ ψ.map x.val :=
          ψ.contDiffOn.contDiffAt (U.isOpen.mem_nhds x.property)
        have hf' : HasFDerivAt ψ.map (ψ.fderivEquiv x.property : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) x.val := by
          rw [ψ.fderivEquiv_toCLM x.property]
          exact (hcd.differentiableAt (by simp)).hasFDerivAt
        exact hasStrictFDerivAt_image_mem_nhds (hcd.hasStrictFDerivAt hf' (by simp))
          (hO'.mem_nhds ⟨x, hxO, rfl⟩)
      have heq : (fun x : U.carrier => (⟨ψ.map x.val, ψ.mapsTo x.property⟩ : V.carrier)) '' O =
          Subtype.val ⁻¹' (ψ.map '' (Subtype.val '' O)) := by
        ext y
        constructor
        · rintro ⟨x, hxO, rfl⟩
          exact ⟨x.val, ⟨x, hxO, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨x, hxO, rfl⟩, hy⟩
          exact ⟨x, hxO, Subtype.ext hy⟩
      rw [heq]
      exact him_open.preimage continuous_subtypeVal
    exact Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj hopen
  causallyConvex x y z hxz hzy := by
    obtain ⟨w, hwU, hwz⟩ := ψ.causallyConvex x.val x.property y.val y.property z.val z.property hxz hzy
    exact ⟨⟨w, hwU⟩, Subtype.ext hwz⟩
  preservesCausalOrder x y := ψ.preservesCausalOrder x.val x.property y.val y.property

def Minkowski2IsoMorphism.id (U : Minkowski2Region) : Minkowski2IsoMorphism U U where
  map := _root_.id
  mapsTo _ hx := hx
  contDiffOn := contDiffOn_id
  injOn := injOn_id _
  isometric _ _ _ _ := by simp [fderiv_id]
  orientPreserving _ _ := by
    rw [fderiv_id, det_prod_real]
    norm_num
  timeOrientPreserving _ _ := by simp [fderiv_id]
  causallyConvex _ _ _ _ z hz _ _ := ⟨z, hz, rfl⟩
  preservesCausalOrder _ _ _ _ := Iff.rfl

def Minkowski2IsoMorphism.comp {U V W : Minkowski2Region}
    (ψ₂ : Minkowski2IsoMorphism V W) (ψ₁ : Minkowski2IsoMorphism U V) :
    Minkowski2IsoMorphism U W where
  map := ψ₂.map ∘ ψ₁.map
  mapsTo := ψ₂.mapsTo.comp ψ₁.mapsTo
  contDiffOn := ψ₂.contDiffOn.comp ψ₁.contDiffOn ψ₁.mapsTo
  injOn := ψ₂.injOn.comp ψ₁.injOn ψ₁.mapsTo
  isometric x hx v w := by
    have hd1 : DifferentiableAt ℝ ψ₁.map x :=
      (ψ₁.contDiffOn.contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ ψ₂.map (ψ₁.map x) :=
      (ψ₂.contDiffOn.contDiffAt (V.isOpen.mem_nhds (ψ₁.mapsTo hx))).differentiableAt (by simp)
    rw [fderiv_comp x hd2 hd1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ψ₂.isometric _ (ψ₁.mapsTo hx), ψ₁.isometric x hx]
  orientPreserving x hx := by
    have hd1 : DifferentiableAt ℝ ψ₁.map x :=
      (ψ₁.contDiffOn.contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ ψ₂.map (ψ₁.map x) :=
      (ψ₂.contDiffOn.contDiffAt (V.isOpen.mem_nhds (ψ₁.mapsTo hx))).differentiableAt (by simp)
    rw [fderiv_comp x hd2 hd1, det_comp_prod_real,
      ψ₂.det_eq_one (ψ₁.mapsTo hx), ψ₁.det_eq_one hx, mul_one]
    exact one_pos
  timeOrientPreserving x hx := by
    have hd1 : DifferentiableAt ℝ ψ₁.map x :=
      (ψ₁.contDiffOn.contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ ψ₂.map (ψ₁.map x) :=
      (ψ₂.contDiffOn.contDiffAt (V.isOpen.mem_nhds (ψ₁.mapsTo hx))).differentiableAt (by simp)
    rw [fderiv_comp x hd2 hd1, ContinuousLinearMap.comp_apply]
    have h1 := iso_linear_null_diag (fderiv ℝ ψ₁.map x) (ψ₁.isometric x hx)
      (ψ₁.orientPreserving x hx) (ψ₁.timeOrientPreserving x hx)
    have h2 := iso_linear_null_diag (fderiv ℝ ψ₂.map (ψ₁.map x))
      (ψ₂.isometric _ (ψ₁.mapsTo hx)) (ψ₂.orientPreserving _ (ψ₁.mapsTo hx))
      (ψ₂.timeOrientPreserving _ (ψ₁.mapsTo hx))
    set L₁ := fderiv ℝ ψ₁.map x
    set L₂ := fderiv ℝ ψ₂.map (ψ₁.map x)
    set M₁ := toNull.toContinuousLinearMap.comp (L₁.comp fromNull.toContinuousLinearMap)
    set M₂ := toNull.toContinuousLinearMap.comp (L₂.comp fromNull.toContinuousLinearMap)
    have h10 : (1, 0) = fromNull (1, 1) := by ext <;> simp
    have hM₁ : L₁ (fromNull (1, 1)) = fromNull ((M₁ (1, 0)).1, (M₁ (0, 1)).2) := by
      apply toNull.injective
      rw [toNull_fromNull]
      change M₁ (1, 1) = _
      have hq : ((1 : ℝ), (1 : ℝ)) = ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by ext <;> norm_num
      rw [hq, map_add]
      ext
      · change (M₁ (1, 0)).1 + (M₁ (0, 1)).1 = (M₁ (1, 0)).1; rw [h1.2.1, add_zero]
      · change (M₁ (1, 0)).2 + (M₁ (0, 1)).2 = (M₁ (0, 1)).2; rw [h1.1, zero_add]
    have hM₂ : ∀ a d : ℝ, L₂ (fromNull (a, d)) =
        fromNull ((M₂ (1, 0)).1 * a, (M₂ (0, 1)).2 * d) := fun a d => by
      apply toNull.injective
      rw [toNull_fromNull]
      change M₂ (a, d) = _
      have hq : (a, d) = a • ((1 : ℝ), (0 : ℝ)) + d • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      rw [hq, map_add, map_smul, map_smul]
      ext
      · change a * (M₂ (1, 0)).1 + d * (M₂ (0, 1)).1 = (M₂ (1, 0)).1 * a
        rw [h2.2.1, mul_zero, add_zero, mul_comm]
      · change a * (M₂ (1, 0)).2 + d * (M₂ (0, 1)).2 = (M₂ (0, 1)).2 * d
        rw [h2.1, mul_zero, zero_add, mul_comm]
    rw [h10, hM₁, hM₂, fromNull_apply]
    have hp1 : 0 < (M₂ (1, 0)).1 * (M₁ (1, 0)).1 := mul_pos h2.2.2.1 h1.2.2.1
    have hp2 : 0 < (M₂ (0, 1)).2 * (M₁ (0, 1)).2 := mul_pos h2.2.2.2.1 h1.2.2.2.1
    linarith
  causallyConvex x hx y hy z hz hxz hzy := by
    obtain ⟨w, hwV, hwz⟩ := ψ₂.causallyConvex (ψ₁.map x) (ψ₁.mapsTo hx) (ψ₁.map y) (ψ₁.mapsTo hy)
      z hz hxz hzy
    subst hwz
    obtain ⟨u, huU, huw⟩ := ψ₁.causallyConvex x hx y hy w hwV
      ((ψ₂.preservesCausalOrder _ (ψ₁.mapsTo hx) _ hwV).1 hxz)
      ((ψ₂.preservesCausalOrder _ hwV _ (ψ₁.mapsTo hy)).1 hzy)
    exact ⟨u, huU, by simp [huw]⟩
  preservesCausalOrder x hx y hy :=
    (ψ₂.preservesCausalOrder _ (ψ₁.mapsTo hx) _ (ψ₁.mapsTo hy)).trans
      (ψ₁.preservesCausalOrder x hx y hy)

def regionIncl {U V : Minkowski2Region} (hUV : U.carrier ⊆ V.carrier) :
    Minkowski2IsoMorphism U V where
  map := _root_.id
  mapsTo _ hx := hUV hx
  contDiffOn := contDiffOn_id
  injOn := injOn_id _
  isometric _ _ _ _ := by simp [fderiv_id]
  orientPreserving _ _ := by rw [fderiv_id, det_prod_real]; norm_num
  timeOrientPreserving _ _ := by simp [fderiv_id]
  causallyConvex x hx y hy z _ hxz hzy := ⟨z, U.causallyConvex x hx y hy z hxz hzy, rfl⟩
  preservesCausalOrder _ _ _ _ := Iff.rfl

def translationIso (a : ℝ × ℝ) : Minkowski2IsoMorphism fullPlane fullPlane where
  map x := x + a
  mapsTo _ _ := trivial
  contDiffOn := (contDiff_id.add contDiff_const).contDiffOn
  injOn := (add_left_injective a).injOn
  isometric x _ v w := by
    have h : fderiv ℝ (fun y : ℝ × ℝ => y + a) x = ContinuousLinearMap.id ℝ (ℝ × ℝ) :=
      ((hasFDerivAt_id x).add (hasFDerivAt_const a x)).fderiv.trans (by simp)
    rw [h]; rfl
  orientPreserving x _ := by
    have h : fderiv ℝ (fun y : ℝ × ℝ => y + a) x = ContinuousLinearMap.id ℝ (ℝ × ℝ) :=
      ((hasFDerivAt_id x).add (hasFDerivAt_const a x)).fderiv.trans (by simp)
    rw [h, det_prod_real]; norm_num
  timeOrientPreserving x _ := by
    have h : fderiv ℝ (fun y : ℝ × ℝ => y + a) x = ContinuousLinearMap.id ℝ (ℝ × ℝ) :=
      ((hasFDerivAt_id x).add (hasFDerivAt_const a x)).fderiv.trans (by simp)
    rw [h]; norm_num
  causallyConvex _ _ _ _ z _ _ _ := ⟨z - a, trivial, sub_add_cancel z a⟩
  preservesCausalOrder x _ y _ := by
    rw [planePrecedes_iff_null, planePrecedes_iff_null]
    simp only [toNull_apply, Prod.fst_add, Prod.snd_add]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

def lorentzBoostCLM (η : ℝ) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    ({ toFun := fun p => (Real.cosh η * p.1 + Real.sinh η * p.2,
          Real.sinh η * p.1 + Real.cosh η * p.2)
       invFun := fun p => (Real.cosh η * p.1 - Real.sinh η * p.2,
          -Real.sinh η * p.1 + Real.cosh η * p.2)
       map_add' := fun p q => by ext <;> dsimp <;> ring
       map_smul' := fun c p => by ext <;> dsimp <;> ring
       left_inv := fun p => by
         have h := Real.cosh_sq_sub_sinh_sq η
         ext <;> dsimp
         · linear_combination p.1 * h
         · linear_combination p.2 * h
       right_inv := fun p => by
         have h := Real.cosh_sq_sub_sinh_sq η
         ext <;> dsimp
         · linear_combination p.1 * h
         · linear_combination p.2 * h } : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ))

theorem lorentzBoostCLM_apply (η : ℝ) (p : ℝ × ℝ) :
    lorentzBoostCLM η p = (Real.cosh η * p.1 + Real.sinh η * p.2,
      Real.sinh η * p.1 + Real.cosh η * p.2) := rfl

def lorentzBoostIso (η : ℝ) : Minkowski2IsoMorphism fullPlane fullPlane where
  map := lorentzBoostCLM η
  mapsTo _ _ := trivial
  contDiffOn := (lorentzBoostCLM η).contDiff.contDiffOn
  injOn := (lorentzBoostCLM η).injective.injOn
  isometric x _ v w := by
    rw [ContinuousLinearEquiv.fderiv]
    have h := Real.cosh_sq_sub_sinh_sq η
    change mink2Inner (lorentzBoostCLM η v) (lorentzBoostCLM η w) = mink2Inner v w
    rw [lorentzBoostCLM_apply, lorentzBoostCLM_apply, mink2Inner, mink2Inner]
    dsimp only
    linear_combination -(v.1 * w.1 - v.2 * w.2) * h
  orientPreserving x _ := by
    rw [ContinuousLinearEquiv.fderiv, det_prod_real]
    have h := Real.cosh_sq_sub_sinh_sq η
    have h1 : (lorentzBoostCLM η (1, 0)) = (Real.cosh η, Real.sinh η) := by
      rw [lorentzBoostCLM_apply]; ext <;> simp
    have h2 : (lorentzBoostCLM η (0, 1)) = (Real.sinh η, Real.cosh η) := by
      rw [lorentzBoostCLM_apply]; ext <;> simp
    change (lorentzBoostCLM η (1, 0)).1 * (lorentzBoostCLM η (0, 1)).2 -
      (lorentzBoostCLM η (1, 0)).2 * (lorentzBoostCLM η (0, 1)).1 > 0
    rw [h1, h2]
    dsimp only
    nlinarith
  timeOrientPreserving x _ := by
    rw [ContinuousLinearEquiv.fderiv]
    change 0 < (lorentzBoostCLM η (1, 0)).1
    rw [lorentzBoostCLM_apply]
    dsimp only
    rw [mul_one, mul_zero, add_zero]
    exact Real.cosh_pos η
  causallyConvex _ _ _ _ z _ _ _ :=
    ⟨(lorentzBoostCLM η).symm z, trivial, (lorentzBoostCLM η).apply_symm_apply z⟩
  preservesCausalOrder x _ y _ := by
    rw [planePrecedes_iff_null, planePrecedes_iff_null]
    have hexp_add : Real.cosh η + Real.sinh η = Real.exp η := by
      rw [Real.cosh_eq, Real.sinh_eq]; ring
    have hexp_sub : Real.cosh η - Real.sinh η = Real.exp (-η) := by
      rw [Real.cosh_eq, Real.sinh_eq]; ring
    have h1 : ∀ p : ℝ × ℝ, (toNull (lorentzBoostCLM η p)).1 = Real.exp η * (toNull p).1 := fun p => by
      rw [lorentzBoostCLM_apply, toNull_apply, toNull_apply, ← hexp_add]
      dsimp only; ring
    have h2 : ∀ p : ℝ × ℝ, (toNull (lorentzBoostCLM η p)).2 = Real.exp (-η) * (toNull p).2 := fun p => by
      rw [lorentzBoostCLM_apply, toNull_apply, toNull_apply, ← hexp_sub]
      dsimp only; ring
    rw [h1 x, h1 y, h2 x, h2 y, mul_le_mul_iff_right₀ (Real.exp_pos η),
      mul_le_mul_iff_right₀ (Real.exp_pos (-η))]

theorem box2_comp_of_nullDiag {U V : Set (ℝ × ℝ)} (hU : IsOpen U) (hV : IsOpen V)
    {ψ u : ℝ × ℝ → ℝ} {Ψ : ℝ × ℝ → ℝ × ℝ}
    (hmaps : MapsTo Ψ (toNull '' U) (toNull '' V))
    (hΨ_sm : ContDiffOn ℝ ∞ Ψ (toNull '' U))
    (hdiag : ∀ q ∈ toNull '' U,
      dSecond (fun r => (Ψ r).1) q = 0 ∧ dFirst (fun r => (Ψ r).2) q = 0)
    (hu_sm : ContDiffOn ℝ ∞ u V)
    (hψ_eq : ∀ x ∈ U, ψ x = u (fromNull (Ψ (toNull x))))
    {x : ℝ × ℝ} (hx : x ∈ U) :
    box2 ψ x = (fderiv ℝ Ψ (toNull x)).det * box2 u (fromNull (Ψ (toNull x))) := by
  let Ω := toNull '' U
  have hΩ : IsOpen Ω := toNull.toHomeomorph.isOpenMap U hU
  let q := toNull x
  have hqΩ : q ∈ Ω := ⟨x, hx, rfl⟩
  have hyV : fromNull (Ψ q) ∈ V := by
    obtain ⟨y, hyV, hyq⟩ := hmaps hqΩ
    rwa [← hyq, fromNull_toNull]
  obtain ⟨u', V₀, hu'_sm, hV₀, hyV₀, -, hV₀_eq⟩ := exists_global_smooth_eq_on_nhds hV hu_sm hyV
  let Ω₀ : Set (ℝ × ℝ) := Ω ∩ Ψ ⁻¹' (toNull '' V₀)
  have hΩ₀_open : IsOpen Ω₀ :=
    hΨ_sm.continuousOn.isOpen_inter_preimage hΩ (toNull.toHomeomorph.isOpenMap V₀ hV₀)
  have hqΩ₀ : q ∈ Ω₀ := ⟨hqΩ, ⟨fromNull (Ψ q), hyV₀, toNull_fromNull (Ψ q)⟩⟩
  let F : ℝ × ℝ → ℝ := u' ∘ fromNull
  have hF_sm : ContDiff ℝ ∞ F := hu'_sm.comp fromNull.contDiff
  let A : ℝ × ℝ → ℝ := fun r => (Ψ r).1
  let B : ℝ × ℝ → ℝ := fun r => (Ψ r).2
  have hA_sm : ContDiffOn ℝ ∞ A Ω := contDiffOn_fst.comp hΨ_sm (mapsTo_univ _ _)
  have hB_sm : ContDiffOn ℝ ∞ B Ω := contDiffOn_snd.comp hΨ_sm (mapsTo_univ _ _)
  have hψ_sm : ContDiffOn ℝ ∞ ψ (toNull ⁻¹' Ω₀) := by
    have h1 : ContDiffOn ℝ ∞ (fun y => F (Ψ (toNull y))) (toNull ⁻¹' Ω₀) :=
      hF_sm.contDiffOn.comp (hΨ_sm.mono inter_subset_left |>.comp toNull.contDiff.contDiffOn
        (fun y hy => hy)) (mapsTo_univ _ _)
    refine h1.congr fun y hy => ?_
    have hyU : y ∈ U := by
      obtain ⟨z, hz, hzy⟩ := hy.1
      rwa [toNull.injective hzy] at hz
    have hyV₀' : fromNull (Ψ (toNull y)) ∈ V₀ := by
      obtain ⟨w, hw, hwy⟩ := hy.2
      rwa [← hwy, fromNull_toNull]
    rw [hψ_eq y hyU]
    exact (hV₀_eq _ hyV₀').symm
  have hU₀ : IsOpen (toNull ⁻¹' Ω₀) := hΩ₀_open.preimage toNull.continuous
  have hxU₀ : x ∈ toNull ⁻¹' Ω₀ := hqΩ₀
  rw [box2_apply_eq_four_dSecond_dFirst_on hU₀ hψ_sm hxU₀]
  have hbox_u : box2 u (fromNull (Ψ q)) = 4 * dSecond (dFirst F) (Ψ q) := by
    rw [box2_local hV₀ (fun y hy => (hV₀_eq y hy).symm) _ hyV₀,
      box2_apply_eq_four_dSecond_dFirst hu'_sm, toNull_fromNull]
  rw [hbox_u]
  have hG_eq : ∀ r ∈ Ω₀, (ψ ∘ fromNull) r = F (Ψ r) := by
    intro r hr
    have hrU : fromNull r ∈ U := by
      obtain ⟨z, hz, hzr⟩ := hr.1
      rw [← hzr, fromNull_toNull]
      exact hz
    have hrV₀ : fromNull (Ψ r) ∈ V₀ := by
      obtain ⟨w, hw, hwr⟩ := hr.2
      rwa [← hwr, fromNull_toNull]
    change ψ (fromNull r) = u' (fromNull (Ψ r))
    rw [hψ_eq _ hrU, toNull_fromNull, hV₀_eq _ hrV₀]
  have hΨ_fderiv_1 : ∀ r ∈ Ω, fderiv ℝ Ψ r (1, 0) = (dFirst A r, 0) := by
    intro r hr
    have hd : DifferentiableAt ℝ Ψ r := (hΨ_sm.contDiffAt (hΩ.mem_nhds hr)).differentiableAt (by simp)
    have h1 : fderiv ℝ A r (1, 0) = (fderiv ℝ Ψ r (1, 0)).1 := by
      have hc := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp r hd.hasFDerivAt).fderiv
      change fderiv ℝ ((ContinuousLinearMap.fst ℝ ℝ ℝ) ∘ Ψ) r (1, 0) = _
      rw [hc]; rfl
    have h2 : fderiv ℝ B r (1, 0) = (fderiv ℝ Ψ r (1, 0)).2 := by
      have hc := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp r hd.hasFDerivAt).fderiv
      change fderiv ℝ ((ContinuousLinearMap.snd ℝ ℝ ℝ) ∘ Ψ) r (1, 0) = _
      rw [hc]; rfl
    ext
    · exact h1.symm
    · rw [← h2]; exact (hdiag r hr).2
  have hΨ_fderiv_2 : ∀ r ∈ Ω, fderiv ℝ Ψ r (0, 1) = (0, dSecond B r) := by
    intro r hr
    have hd : DifferentiableAt ℝ Ψ r := (hΨ_sm.contDiffAt (hΩ.mem_nhds hr)).differentiableAt (by simp)
    have h1 : fderiv ℝ A r (0, 1) = (fderiv ℝ Ψ r (0, 1)).1 := by
      have hc := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp r hd.hasFDerivAt).fderiv
      change fderiv ℝ ((ContinuousLinearMap.fst ℝ ℝ ℝ) ∘ Ψ) r (0, 1) = _
      rw [hc]; rfl
    have h2 : fderiv ℝ B r (0, 1) = (fderiv ℝ Ψ r (0, 1)).2 := by
      have hc := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp r hd.hasFDerivAt).fderiv
      change fderiv ℝ ((ContinuousLinearMap.snd ℝ ℝ ℝ) ∘ Ψ) r (0, 1) = _
      rw [hc]; rfl
    ext
    · rw [← h1]; exact (hdiag r hr).1
    · exact h2.symm
  have hdFirst_G : ∀ r ∈ Ω₀, dFirst (ψ ∘ fromNull) r = dFirst F (Ψ r) * dFirst A r := by
    intro r hr
    change fderiv ℝ (ψ ∘ fromNull) r (1, 0) = _
    rw [fderiv_eval_local hΩ₀_open hG_eq (1, 0) r hr]
    have hdΨ : DifferentiableAt ℝ Ψ r :=
      (hΨ_sm.contDiffAt (hΩ.mem_nhds hr.1)).differentiableAt (by simp)
    have hdF : DifferentiableAt ℝ F (Ψ r) := hF_sm.differentiable (by simp) (Ψ r)
    change fderiv ℝ (F ∘ Ψ) r (1, 0) = _
    rw [fderiv_comp r hdF hdΨ, ContinuousLinearMap.comp_apply, hΨ_fderiv_1 r hr.1]
    have hvec : (dFirst A r, (0 : ℝ)) = dFirst A r • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp
    rw [hvec, map_smul, smul_eq_mul, mul_comm]
    rfl
  have hd2_G : dSecond (dFirst (ψ ∘ fromNull)) q =
      dSecond (dFirst F) (Ψ q) * dSecond B q * dFirst A q +
        dFirst F (Ψ q) * dSecond (dFirst A) q := by
    change fderiv ℝ (dFirst (ψ ∘ fromNull)) q (0, 1) = _
    rw [fderiv_eval_local hΩ₀_open hdFirst_G (0, 1) q hqΩ₀]
    have hdΨ : DifferentiableAt ℝ Ψ q :=
      (hΨ_sm.contDiffAt (hΩ.mem_nhds hqΩ)).differentiableAt (by simp)
    have hd1F : DifferentiableAt ℝ (dFirst F) (Ψ q) :=
      (contDiff_dFirst hF_sm).differentiable (by simp) (Ψ q)
    have hd1A : DifferentiableAt ℝ (dFirst A) q := by
      obtain ⟨A', W, hA', hW, hqW, -, h1⟩ := exists_global_smooth_eq_on_nhds hΩ hA_sm hqΩ
      have hev : dFirst A =ᶠ[𝓝 q] dFirst A' := by
        filter_upwards [hW.mem_nhds hqW] with r hr
        exact fderiv_eval_local hW (fun z hz => (h1 z hz).symm) (1, 0) r hr
      exact ((contDiff_dFirst hA').differentiable (by simp) q).congr_of_eventuallyEq hev
    have hcomp_d : HasFDerivAt (fun r => dFirst F (Ψ r))
        ((fderiv ℝ (dFirst F) (Ψ q)).comp (fderiv ℝ Ψ q)) q :=
      hd1F.hasFDerivAt.comp q hdΨ.hasFDerivAt
    have hmul_d := hcomp_d.mul hd1A.hasFDerivAt
    have hfe := hmul_d.fderiv
    change fderiv ℝ ((fun r => dFirst F (Ψ r)) * dFirst A) q (0, 1) = _
    rw [hfe]
    change dFirst F (Ψ q) * (fderiv ℝ (dFirst A) q (0, 1)) +
      dFirst A q * (fderiv ℝ (dFirst F) (Ψ q) (fderiv ℝ Ψ q (0, 1))) = _
    rw [hΨ_fderiv_2 q hqΩ]
    have hvec : ((0 : ℝ), dSecond B q) = dSecond B q • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hvec, map_smul, smul_eq_mul]
    change dFirst F (Ψ q) * dSecond (dFirst A) q +
      dFirst A q * (dSecond B q * dSecond (dFirst F) (Ψ q)) = _
    ring
  have hd2d1A : dSecond (dFirst A) q = 0 := by
    rw [← dFirst_dSecond_eq_dSecond_dFirst_on hΩ hA_sm hqΩ]
    have h0 := fderiv_eval_local hΩ (fun r hr => (hdiag r hr).1) (1, 0) q hqΩ
    simpa [dFirst] using h0
  have hdetΨ : (fderiv ℝ Ψ q).det = dFirst A q * dSecond B q := by
    rw [det_prod_real, hΨ_fderiv_1 q hqΩ, hΨ_fderiv_2 q hqΩ]
    ring
  rw [hd2_G, hd2d1A, mul_zero, add_zero, hdetΨ]
  ring

theorem Minkowski2IsoMorphism.box2_comp {U V : Minkowski2Region}
    (ψ : Minkowski2IsoMorphism U V) {u : ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ ∞ u V.carrier)
    {x : ℝ × ℝ} (hx : x ∈ U.carrier) :
    box2 (u ∘ ψ.map) x = box2 u (ψ.map x) := by
  let Ψ : ℝ × ℝ → ℝ × ℝ := fun q => toNull (ψ.map (fromNull q))
  have hΨ_sm : ContDiffOn ℝ ∞ Ψ (toNull '' U.carrier) :=
    toNull.contDiff.contDiffOn.comp
      (ψ.contDiffOn.comp fromNull.contDiff.contDiffOn (by
        rintro _ ⟨y, hy, rfl⟩; simpa using hy)) (mapsTo_univ _ _)
  have hmaps : MapsTo Ψ (toNull '' U.carrier) (toNull '' V.carrier) := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨ψ.map y, ψ.mapsTo hy, ?_⟩
    change toNull (ψ.map y) = toNull (ψ.map (fromNull (toNull y)))
    rw [fromNull_toNull]
  have hΨ_fderiv : ∀ y ∈ U.carrier, fderiv ℝ Ψ (toNull y) =
      toNull.toContinuousLinearMap.comp
        ((fderiv ℝ ψ.map y).comp fromNull.toContinuousLinearMap) := by
    intro y hy
    have hdψ : DifferentiableAt ℝ ψ.map y :=
      (ψ.contDiffOn.contDiffAt (U.isOpen.mem_nhds hy)).differentiableAt (by simp)
    have h1 : HasFDerivAt Ψ
        (toNull.toContinuousLinearMap.comp
          ((fderiv ℝ ψ.map y).comp fromNull.toContinuousLinearMap)) (toNull y) := by
      have hinner : HasFDerivAt (fun q => ψ.map (fromNull q))
          ((fderiv ℝ ψ.map (fromNull (toNull y))).comp fromNull.toContinuousLinearMap)
          (toNull y) :=
        (by rw [fromNull_toNull]; exact hdψ.hasFDerivAt : HasFDerivAt ψ.map _ _).comp
          (toNull y) fromNull.hasFDerivAt
      rw [fromNull_toNull] at hinner
      exact toNull.hasFDerivAt.comp (toNull y) hinner
    exact h1.fderiv
  have hdiag : ∀ q ∈ toNull '' U.carrier,
      dSecond (fun r => (Ψ r).1) q = 0 ∧ dFirst (fun r => (Ψ r).2) q = 0 := by
    rintro _ ⟨y, hy, rfl⟩
    have hfd := hΨ_fderiv y hy
    have hdΨ : DifferentiableAt ℝ Ψ (toNull y) :=
      (hΨ_sm.contDiffAt ((toNull.toHomeomorph.isOpenMap U.carrier U.isOpen).mem_nhds
        ⟨y, hy, rfl⟩)).differentiableAt (by simp)
    have h1 : dSecond (fun r => (Ψ r).1) (toNull y) = (fderiv ℝ Ψ (toNull y) (0, 1)).1 := by
      have hc := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp (toNull y)
        hdΨ.hasFDerivAt).fderiv
      change fderiv ℝ ((ContinuousLinearMap.fst ℝ ℝ ℝ) ∘ Ψ) (toNull y) (0, 1) = _
      rw [hc]; rfl
    have h2 : dFirst (fun r => (Ψ r).2) (toNull y) = (fderiv ℝ Ψ (toNull y) (1, 0)).2 := by
      have hc := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp (toNull y)
        hdΨ.hasFDerivAt).fderiv
      change fderiv ℝ ((ContinuousLinearMap.snd ℝ ℝ ℝ) ∘ Ψ) (toNull y) (1, 0) = _
      rw [hc]; rfl
    have hiso := iso_linear_null_diag (fderiv ℝ ψ.map y) (ψ.isometric y hy)
      (ψ.orientPreserving y hy) (ψ.timeOrientPreserving y hy)
    rw [h1, h2, hfd]
    exact ⟨hiso.2.1, hiso.1⟩
  have h := box2_comp_of_nullDiag U.isOpen V.isOpen hmaps hΨ_sm hdiag hu
    (fun y _ => by
      change (u ∘ ψ.map) y = u (fromNull (toNull (ψ.map (fromNull (toNull y)))))
      rw [fromNull_toNull, fromNull_toNull]; rfl) hx
  have hdet1 : (fderiv ℝ Ψ (toNull x)).det = 1 := by
    rw [hΨ_fderiv x hx, det_comp_prod_real, det_comp_prod_real, ψ.det_eq_one hx,
      det_toNull, det_fromNull]
    ring
  rw [hdet1, one_mul] at h
  change box2 (u ∘ ψ.map) x = box2 u (fromNull (toNull (ψ.map (fromNull (toNull x))))) at h
  rwa [fromNull_toNull, fromNull_toNull] at h

def Minkowski2IsoMorphism.pushTestFn {U V : Minkowski2Region}
    (ψ : Minkowski2IsoMorphism U V) (f : regionTestSubmodule U) : regionTestSubmodule V := by
  let g : ℝ × ℝ → ℝ := fun y =>
    if y ∈ ψ.map '' U.carrier then f.val (Function.invFunOn ψ.map U.carrier y) else 0
  have hK : IsCompact (ψ.map '' tsupport f.val) :=
    (test_hasCompactSupport f).image_of_continuousOn
      (ψ.contDiffOn.continuousOn.mono (test_tsupport f))
  have hKclosed : IsClosed (ψ.map '' tsupport f.val) := hK.isClosed
  have hKU : ψ.map '' tsupport f.val ⊆ ψ.map '' U.carrier := image_mono (test_tsupport f)
  have hts : tsupport g ⊆ ψ.map '' tsupport f.val := by
    refine closure_minimal (fun y hy => ?_) hKclosed
    by_cases hyim : y ∈ ψ.map '' U.carrier
    · obtain ⟨x, hxU, rfl⟩ := hyim
      have hmem : ψ.map x ∈ ψ.map '' U.carrier := ⟨x, hxU, rfl⟩
      have hinv : Function.invFunOn ψ.map U.carrier (ψ.map x) = x :=
        ψ.injOn (Function.invFunOn_mem hmem) hxU (Function.invFunOn_eq hmem)
      refine ⟨x, subset_tsupport f.val ?_, rfl⟩
      intro hf0
      exact hy (by simp only [g, hmem, ↓reduceIte, hinv, hf0])
    · exact (hy (by simp only [g, hyim, ↓reduceIte])).elim
  have hsm : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hyim : y ∈ ψ.map '' U.carrier
    · have hev : g =ᶠ[𝓝 y] fun z => f.val (Function.invFunOn ψ.map U.carrier z) := by
        filter_upwards [ψ.isOpen_image.mem_nhds hyim] with z hz
        simp only [g, hz, ↓reduceIte]
      exact ((test_contDiff f).contDiffAt.comp y
        (ψ.contDiffOn_invFun.contDiffAt (ψ.isOpen_image.mem_nhds hyim))).congr_of_eventuallyEq hev
    · have hyK : y ∉ ψ.map '' tsupport f.val := fun h => hyim (hKU h)
      refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hKclosed.isOpen_compl.mem_nhds hyK] with z hz
      exact image_eq_zero_of_notMem_tsupport fun h => hz (hts h)
  exact mkTest V g hsm (hK.of_isClosed_subset isClosed_closure hts)
    (hts.trans (hKU.trans (image_subset_iff.2 ψ.mapsTo)))

def Minkowski2IsoMorphism.toGreenMorphism {U V : Minkowski2Region}
    (ψ : Minkowski2IsoMorphism U V) :
    GreenHyperbolicMorphism (regionGreenSystem U) (regionGreenSystem V) where
  loc := ψ.toLocMorphism
  pushTest :=
    { toFun := ψ.pushTestFn
      map_add' := fun f₁ f₂ => by
        apply Subtype.ext; ext y
        change (if y ∈ ψ.map '' U.carrier then (f₁.val + f₂.val) _ else 0) =
          (if y ∈ ψ.map '' U.carrier then f₁.val _ else 0) +
          (if y ∈ ψ.map '' U.carrier then f₂.val _ else 0)
        split_ifs <;> simp
      map_smul' := fun c f => by
        apply Subtype.ext; ext y
        change (if y ∈ ψ.map '' U.carrier then (c • f.val) _ else 0) =
          c * (if y ∈ ψ.map '' U.carrier then f.val _ else 0)
        split_ifs <;> simp }
  pullSmooth :=
    { toFun := fun u =>
        ⟨fun x => u.val ⟨ψ.map x.val, ψ.mapsTo x.property⟩, by
          change ContDiffOn ℝ ∞
            (extendZero U (fun x => u.val ⟨ψ.map x.val, ψ.mapsTo x.property⟩)) U.carrier
          refine ((smooth_contDiffOn u).comp ψ.contDiffOn ψ.mapsTo).congr fun x hx => ?_
          rw [extendZero_val U _ ⟨x, hx⟩, Function.comp_apply,
            extendZero_val V _ ⟨ψ.map x, ψ.mapsTo hx⟩]⟩
      map_add' := fun u v => Subtype.ext (funext fun _ => rfl)
      map_smul' := fun c u => Subtype.ext (funext fun _ => rfl) }
  eval_pullSmooth _ _ := rfl
  eval_pushTest_map f x := by
    change (if ψ.map x.val ∈ ψ.map '' U.carrier
      then f.val (Function.invFunOn ψ.map U.carrier (ψ.map x.val)) else 0) = f.val x.val
    have hmem : ψ.map x.val ∈ ψ.map '' U.carrier := ⟨x.val, x.property, rfl⟩
    have hinv : Function.invFunOn ψ.map U.carrier (ψ.map x.val) = x.val :=
      ψ.injOn (Function.invFunOn_mem hmem) x.property (Function.invFunOn_eq hmem)
    simp only [hmem, ↓reduceIte, hinv]
  eval_pushTest_notMem f {y} hy := by
    change (if y.val ∈ ψ.map '' U.carrier
      then f.val (Function.invFunOn ψ.map U.carrier y.val) else 0) = 0
    have hnot : y.val ∉ ψ.map '' U.carrier := fun ⟨x, hxU, hxy⟩ => hy ⟨⟨x, hxU⟩, Subtype.ext hxy⟩
    simp only [hnot, ↓reduceIte]
  tsupport_pushTest f := by
    intro y hy
    have hsup : Subtype.val '' Function.support (fun z : V.carrier => (ψ.pushTestFn f).val z.val) ⊆
        Function.support (ψ.pushTestFn f).val := by
      rintro _ ⟨z, hz, rfl⟩; exact hz
    have h1 : y.val ∈ tsupport (ψ.pushTestFn f).val :=
      closure_mono hsup (image_closure_subset_closure_image continuous_subtypeVal ⟨y, hy, rfl⟩)
    have hK : IsClosed (ψ.map '' tsupport f.val) :=
      ((test_hasCompactSupport f).image_of_continuousOn
        (ψ.contDiffOn.continuousOn.mono (test_tsupport f))).isClosed
    have hsub : tsupport (ψ.pushTestFn f).val ⊆ ψ.map '' tsupport f.val := by
      refine closure_minimal (fun p hp => ?_) hK
      by_cases hpim : p ∈ ψ.map '' U.carrier
      · obtain ⟨x, hxU, rfl⟩ := hpim
        have hmem : ψ.map x ∈ ψ.map '' U.carrier := ⟨x, hxU, rfl⟩
        have hinv : Function.invFunOn ψ.map U.carrier (ψ.map x) = x :=
          ψ.injOn (Function.invFunOn_mem hmem) hxU (Function.invFunOn_eq hmem)
        refine ⟨x, subset_tsupport f.val fun hf0 => hp ?_, rfl⟩
        change (if ψ.map x ∈ ψ.map '' U.carrier then f.val _ else 0) = 0
        simp only [hmem, ↓reduceIte, hinv, hf0]
      · exact (hp (by
          change (if p ∈ ψ.map '' U.carrier then _ else 0) = 0
          simp only [hpim, ↓reduceIte])).elim
    obtain ⟨x, hx, hxy⟩ := hsub h1
    have hxU : x ∈ U.carrier := test_tsupport f hx
    have hx_mem : (⟨x, hxU⟩ : U.carrier) ∈ tsupport (fun z : U.carrier => f.val z.val) := by
      have heq := tsupport_restrict_val_eq U f.val (test_tsupport f)
      rw [← heq] at hx
      obtain ⟨z, hz, hzx⟩ := hx
      have : z = ⟨x, hxU⟩ := Subtype.ext hzx
      rwa [← this]
    exact ⟨⟨x, hxU⟩, hx_mem, Subtype.ext hxy⟩
  pull_P u := by
    let uR : regionSmoothSubmodule V := u
    apply Subtype.ext
    funext x
    change box2 (extendZero U (fun z => uR.val ⟨ψ.map z.val, ψ.mapsTo z.property⟩)) x.val =
      box2 (extendZero V uR.val) (ψ.map x.val)
    have hloc := box2_local U.isOpen
      (φ := extendZero U (fun z => uR.val ⟨ψ.map z.val, ψ.mapsTo z.property⟩))
      (ψ := extendZero V uR.val ∘ ψ.map) (fun z hz => by
        rw [extendZero_val U _ ⟨z, hz⟩, Function.comp_apply,
          extendZero_val V _ ⟨ψ.map z, ψ.mapsTo hz⟩]) x.val x.property
    rw [hloc]
    exact ψ.box2_comp (smooth_contDiffOn uR) x.property
  pair_push f u := by
    let fR : regionTestSubmodule U := f
    let uR : regionSmoothSubmodule V := u
    have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := volume_prod_real_isAddHaarMeasure
    change ∫ y : ℝ × ℝ, (ψ.pushTestFn fR).val y * extendZero V uR.val y =
      ∫ x : ℝ × ℝ, fR.val x * extendZero U (fun z => uR.val ⟨ψ.map z.val, ψ.mapsTo z.property⟩) x
    have hL : (∫ y : ℝ × ℝ, (ψ.pushTestFn fR).val y * extendZero V uR.val y) =
        ∫ y in ψ.map '' U.carrier, (ψ.pushTestFn fR).val y * extendZero V uR.val y := by
      rw [← setIntegral_univ]
      exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := ψ.map '' U.carrier)
        MeasurableSet.univ (subset_univ _) (fun y hy => by
          change (if y ∈ ψ.map '' U.carrier then _ else 0) * _ = 0
          simp only [hy.2, ↓reduceIte, zero_mul])
    have hR : (∫ x : ℝ × ℝ, fR.val x *
          extendZero U (fun z => uR.val ⟨ψ.map z.val, ψ.mapsTo z.property⟩) x) =
        ∫ x in U.carrier, fR.val x *
          extendZero U (fun z => uR.val ⟨ψ.map z.val, ψ.mapsTo z.property⟩) x := by
      rw [← setIntegral_univ]
      exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := U.carrier)
        MeasurableSet.univ (subset_univ _) (fun x hx => by
          rw [extendZero_notMem U _ hx.2, mul_zero])
    rw [hL, hR]
    rw [integral_image_eq_integral_abs_det_fderiv_smul volume U.isOpen.measurableSet
      (fun x hx => ((ψ.contDiffOn.contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt
        (by simp)).hasFDerivAt.hasFDerivWithinAt) ψ.injOn]
    refine setIntegral_congr_fun U.isOpen.measurableSet fun x hx => ?_
    rw [ψ.det_eq_one hx, abs_one, one_smul]
    have hmem : ψ.map x ∈ ψ.map '' U.carrier := ⟨x, hx, rfl⟩
    have hinv : Function.invFunOn ψ.map U.carrier (ψ.map x) = x :=
      ψ.injOn (Function.invFunOn_mem hmem) hx (Function.invFunOn_eq hmem)
    change (if ψ.map x ∈ ψ.map '' U.carrier then fR.val _ else 0) * extendZero V uR.val (ψ.map x) =
      fR.val x * extendZero U _ x
    simp only [hmem, ↓reduceIte, hinv, extendZero_val V uR.val ⟨ψ.map x, ψ.mapsTo hx⟩,
      extendZero_val U _ ⟨x, hx⟩]

abbrev freeScalarSymp (U : Minkowski2Region) : SymplecticSpace.{0} :=
  (regionGreenSystem U).symplecticSpace

abbrev freeScalarWeylCStar (U : Minkowski2Region) : Type :=
  (regionGreenSystem U).weylCStar

def freeScalarPush {U V : Minkowski2Region} (ψ : Minkowski2IsoMorphism U V) :
    freeScalarWeylCStar U →⋆ₐ[ℂ] freeScalarWeylCStar V :=
  ψ.toGreenMorphism.pushWeylCStar

theorem freeScalarPush_isometry {U V : Minkowski2Region} (ψ : Minkowski2IsoMorphism U V) :
    Isometry (freeScalarPush ψ) :=
  ψ.toGreenMorphism.pushWeylCStar_isometry

theorem freeScalarPush_injective {U V : Minkowski2Region} (ψ : Minkowski2IsoMorphism U V) :
    Function.Injective (freeScalarPush ψ) :=
  ψ.toGreenMorphism.pushWeylCStar_injective

theorem freeScalarPush_id (U : Minkowski2Region) (a : freeScalarWeylCStar U) :
    freeScalarPush (Minkowski2IsoMorphism.id U) a = a := by
  have heq : (Minkowski2IsoMorphism.id U).toGreenMorphism.toSympHom =
      SympHom.id (regionGreenSystem U).symplecticSpace.toPresymplecticSpace := by
    ext x
    induction x using Submodule.Quotient.induction_on with
    | _ f =>
      let fR : regionTestSubmodule U := f
      change (regionGreenSystem U).phaseMk ((Minkowski2IsoMorphism.id U).pushTestFn fR) =
        (regionGreenSystem U).phaseMk fR
      congr 1
      apply Subtype.ext; ext y
      by_cases hy : y ∈ U.carrier
      · have hmem : y ∈ _root_.id '' U.carrier := ⟨y, hy, rfl⟩
        have hinv : Function.invFunOn _root_.id U.carrier y = y :=
          (Minkowski2IsoMorphism.id U).injOn (Function.invFunOn_mem hmem) hy
            (Function.invFunOn_eq hmem)
        change (if y ∈ _root_.id '' U.carrier then
          fR.val (Function.invFunOn _root_.id U.carrier y) else 0) = fR.val y
        simp only [hmem, ↓reduceIte, hinv]
      · have hmem : y ∉ _root_.id '' U.carrier := by rintro ⟨z, hz, rfl⟩; exact hy hz
        change (if y ∈ _root_.id '' U.carrier then fR.val _ else 0) = fR.val y
        simp only [hmem, ↓reduceIte]
        exact (image_eq_zero_of_notMem_tsupport fun h => hy (test_tsupport fR h)).symm
  have h : ∀ (T : SympHom (freeScalarSymp U).toPresymplecticSpace
      (freeScalarSymp U).toPresymplecticSpace) (hT : Function.Injective T.toLinearMap),
      T = SympHom.id _ → WeylCStar.map T hT a = a := by
    rintro _ _ rfl; exact WeylCStar.map_id _ a
  exact h _ _ heq

theorem freeScalarPush_comp {U V W : Minkowski2Region}
    (ψ₂ : Minkowski2IsoMorphism V W) (ψ₁ : Minkowski2IsoMorphism U V)
    (a : freeScalarWeylCStar U) :
    freeScalarPush (ψ₂.comp ψ₁) a = freeScalarPush ψ₂ (freeScalarPush ψ₁ a) := by
  have heq : (ψ₂.comp ψ₁).toGreenMorphism.toSympHom =
      ψ₂.toGreenMorphism.toSympHom.comp ψ₁.toGreenMorphism.toSympHom := by
    ext x
    induction x using Submodule.Quotient.induction_on with
    | _ f =>
      change (regionGreenSystem W).phaseMk ((ψ₂.comp ψ₁).pushTestFn f) =
        (regionGreenSystem W).phaseMk (ψ₂.pushTestFn (ψ₁.pushTestFn f))
      congr 1
      apply Subtype.ext; ext z
      by_cases hz : z ∈ (ψ₂.comp ψ₁).map '' U.carrier
      · obtain ⟨u, huU, rfl⟩ := hz
        have h1 : (ψ₂.comp ψ₁).toGreenMorphism.pushTest f = (ψ₂.comp ψ₁).pushTestFn f := rfl
        have hL := (ψ₂.comp ψ₁).toGreenMorphism.eval_pushTest_map f ⟨u, huU⟩
        have hR1 := ψ₂.toGreenMorphism.eval_pushTest_map (ψ₁.pushTestFn f)
          ⟨ψ₁.map u, ψ₁.mapsTo huU⟩
        have hR2 := ψ₁.toGreenMorphism.eval_pushTest_map f ⟨u, huU⟩
        exact hL.trans (hR2.symm.trans hR1.symm)
      · have hnotL : ((ψ₂.comp ψ₁).pushTestFn f).val z = 0 := by
          change (if z ∈ (ψ₂.comp ψ₁).map '' U.carrier then _ else 0) = 0
          simp only [hz, ↓reduceIte]
        have hnotR : (ψ₂.pushTestFn (ψ₁.pushTestFn f)).val z = 0 := by
          by_cases hz2 : z ∈ ψ₂.map '' V.carrier
          · obtain ⟨v, hvV, rfl⟩ := hz2
            have hR1 := ψ₂.toGreenMorphism.eval_pushTest_map (ψ₁.pushTestFn f) ⟨v, hvV⟩
            change (ψ₂.pushTestFn (ψ₁.pushTestFn f)).val (ψ₂.map v) = (ψ₁.pushTestFn f).val v at hR1
            rw [hR1]
            change (if v ∈ ψ₁.map '' U.carrier then _ else 0) = 0
            have hnot1 : v ∉ ψ₁.map '' U.carrier := fun ⟨u, huU, huv⟩ => hz ⟨u, huU, by
              change ψ₂.map (ψ₁.map u) = ψ₂.map v; rw [huv]⟩
            simp only [hnot1, ↓reduceIte]
          · change (if z ∈ ψ₂.map '' V.carrier then _ else 0) = 0
            simp only [hz2, ↓reduceIte]
        rw [hnotL, hnotR]
  have h : ∀ (T : SympHom (freeScalarSymp U).toPresymplecticSpace
      (freeScalarSymp W).toPresymplecticSpace) (hT : Function.Injective T.toLinearMap),
      T = ψ₂.toGreenMorphism.toSympHom.comp ψ₁.toGreenMorphism.toSympHom →
      WeylCStar.map T hT a = freeScalarPush ψ₂ (freeScalarPush ψ₁ a) := by
    rintro _ _ rfl
    exact WeylCStar.map_comp ψ₂.toGreenMorphism.toSympHom ψ₂.toGreenMorphism.toSympHom_injective
      ψ₁.toGreenMorphism.toSympHom ψ₁.toGreenMorphism.toSympHom_injective a
  exact h _ _ heq

theorem freeScalar_weyl_mul (U : Minkowski2Region)
    (x y : (freeScalarSymp U).carrier) :
    WeylCStar.weylOp (freeScalarSymp U).toPresymplecticSpace x *
      WeylCStar.weylOp (freeScalarSymp U).toPresymplecticSpace y =
    weylPhase (freeScalarSymp U).toPresymplecticSpace x y •
      WeylCStar.weylOp (freeScalarSymp U).toPresymplecticSpace (x + y) :=
  WeylCStar.weylOp_mul _ x y

theorem freeScalar_einsteinCausality {U₁ U₂ V : Minkowski2Region}
    (ψ₁ : Minkowski2IsoMorphism U₁ V) (ψ₂ : Minkowski2IsoMorphism U₂ V)
    (hsep : SpacelikeSeparated U₁.toGlobHypSpacetime U₂.toGlobHypSpacetime
      V.toGlobHypSpacetime ψ₁.toLocMorphism ψ₂.toLocMorphism)
    (a₁ : freeScalarWeylCStar U₁) (a₂ : freeScalarWeylCStar U₂) :
    Commute (freeScalarPush ψ₁ a₁) (freeScalarPush ψ₂ a₂) :=
  GreenHyperbolicMorphism.einsteinCausality ψ₁.toGreenMorphism ψ₂.toGreenMorphism hsep a₁ a₂

theorem freeScalar_noncommutative_of_nonempty (U : Minkowski2Region)
    (hne : U.carrier.Nonempty) :
    ∃ a b : freeScalarWeylCStar U, ¬ Commute a b := by
  obtain ⟨f, g, hf_sm, hf_comp, hf_ts, hg_sm, hg_comp, hg_ts, hpos⟩ :=
    exists_nonzero_causal_pairing U.isOpen hne
  let fT : (regionGreenSystem U).TestFn := mkTest U f hf_sm hf_comp hf_ts
  let gT : (regionGreenSystem U).TestFn := mkTest U g hg_sm hg_comp hg_ts
  have hform : (freeScalarSymp U).form
      ((regionGreenSystem U).phaseMk gT) ((regionGreenSystem U).phaseMk fT) ≠ 0 := by
    change (regionGreenSystem U).phaseForm
      ((regionGreenSystem U).phaseMk gT) ((regionGreenSystem U).phaseMk fT) ≠ 0
    rw [GreenHyperbolicSystem.phaseForm_mk]
    have heq : (regionGreenSystem U).pair gT ((regionGreenSystem U).E fT) =
        ∫ x : ℝ × ℝ, g x * E_causal f x := by
      change ∫ x : ℝ × ℝ, g x *
        extendZero U (fun z => E_ret f z.val - E_adv f z.val) x =
        ∫ x : ℝ × ℝ, g x * (E_ret f x - E_adv f x)
      congr 1; ext x
      by_cases hx : x ∈ U.carrier
      · rw [extendZero_val U _ ⟨x, hx⟩]
      · have hg0 : g x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hg_ts h)
        rw [hg0, zero_mul, zero_mul]
    rw [heq]
    exact hpos.ne'
  obtain ⟨a, b, hab⟩ := WeylCStar.noncommutative_of_form_ne_zero hform
  exact ⟨a, b, fun h => hab h.eq⟩

end IsometricMorphisms

section TimeSlice

private theorem null_le_of_precedes {x y : ℝ × ℝ} (h : PlanePrecedes x y) :
    (toNull x).1 ≤ (toNull y).1 ∧ (toNull x).2 ≤ (toNull y).2 :=
  (planePrecedes_iff_null x y).1 h

private theorem cauchySet_antichain {V : Minkowski2Region} {S : Set V.carrier}
    (hS : @IsCauchySet V.carrier V.causalOrder S) {s₁ s₂ : V.carrier} (hs₁ : s₁ ∈ S) (hs₂ : s₂ ∈ S)
    (hle : PlanePrecedes s₁.val s₂.val) : s₁ = s₂ := by
  have hchain : IsChain (fun a b : V.carrier => PlanePrecedes a.val b.val) ({s₁, s₂} : Set V.carrier) := by
    intro a ha b hb _
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact Or.inl (planePrecedes_refl _)
    · exact Or.inl hle
    · exact Or.inr hle
    · exact Or.inl (planePrecedes_refl _)
  obtain ⟨C, hC, hsub⟩ := hchain.exists_maxChain
  obtain ⟨s, -, huniq⟩ := hS C hC
  have h1 : s₁ = s := huniq s₁ ⟨hsub (mem_insert _ _), hs₁⟩
  have h2 : s₂ = s := huniq s₂ ⟨hsub (mem_insert_of_mem _ (mem_singleton _)), hs₂⟩
  exact h1.trans h2.symm

private theorem isCompact_past_inter_cauchyFuture {V : Minkowski2Region} {S : Set V.carrier}
    (hS : @IsCauchySet V.carrier V.causalOrder S) (z₀ : V.carrier) :
    IsCompact {q : ℝ × ℝ | q ∈ toNull '' V.carrier ∧
      q.1 ≤ (toNull z₀.val).1 ∧ q.2 ≤ (toNull z₀.val).2 ∧
      ∃ s ∈ S, (toNull s.val).1 ≤ q.1 ∧ (toNull s.val).2 ≤ q.2} := by
  let Ω := toNull '' V.carrier
  let S' := toNull '' (Subtype.val '' S)
  let u₀ := (toNull z₀.val).1
  let v₀ := (toNull z₀.val).2
  let A : Set (ℝ × ℝ) := {q | q ∈ Ω ∧ q.1 ≤ u₀ ∧ q.2 ≤ v₀ ∧
    ∃ s ∈ S, (toNull s.val).1 ≤ q.1 ∧ (toNull s.val).2 ≤ q.2}
  have hΩ_conv : ∀ a ∈ Ω, ∀ b ∈ Ω, ∀ r : ℝ × ℝ,
      a.1 ≤ r.1 → a.2 ≤ r.2 → r.1 ≤ b.1 → r.2 ≤ b.2 → r ∈ Ω := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ r h1 h2 h3 h4
    refine ⟨fromNull r, V.causallyConvex x hx y hy (fromNull r) ?_ ?_, toNull_fromNull r⟩
    · rw [planePrecedes_iff_null, toNull_fromNull]; exact ⟨h1, h2⟩
    · rw [planePrecedes_iff_null, toNull_fromNull]; exact ⟨h3, h4⟩
  have hS'_anti : ∀ s₁ ∈ S, ∀ s₂ ∈ S,
      (toNull s₁.val).1 ≤ (toNull s₂.val).1 → (toNull s₁.val).2 ≤ (toNull s₂.val).2 → s₁ = s₂ := by
    intro s₁ hs₁ s₂ hs₂ h1 h2
    exact cauchySet_antichain hS hs₁ hs₂ ((planePrecedes_iff_null _ _).2 ⟨h1, h2⟩)
  have hbdd_u : ∃ L : ℝ, ∀ q ∈ A, L ≤ q.1 := by
    by_contra hnot
    push Not at hnot
    have hex : ∀ m : ℝ, ∃ s ∈ S, (toNull s.val).1 < m ∧ (toNull s.val).2 ≤ v₀ := by
      intro m
      obtain ⟨q, hqA, hqm⟩ := hnot m
      obtain ⟨s, hs, hsq1, hsq2⟩ := hqA.2.2.2
      exact ⟨s, hs, lt_of_le_of_lt hsq1 hqm, hsq2.trans hqA.2.2.1⟩
    have hstep : ∀ s : V.carrier, s ∈ S → (toNull s.val).2 ≤ v₀ →
        ∃ s' ∈ S, (toNull s'.val).1 < min ((toNull s.val).1 - 1) ((toNull s.val).1) ∧
          (toNull s'.val).2 ≤ v₀ := fun s _ _ => hex _
    obtain ⟨s₀, hs₀, -, hs₀v⟩ := hex 0
    have hseq : ∃ t : ℕ → V.carrier,
        (∀ n, t n ∈ S) ∧ (∀ n, (toNull (t n).val).2 ≤ v₀) ∧
        (∀ n, (toNull (t (n + 1)).val).1 < (toNull (t n).val).1 - 1) := by
      choose next hnextS hnext1 hnext2 using fun (p : {s : V.carrier // s ∈ S ∧ (toNull s.val).2 ≤ v₀}) =>
        hex ((toNull p.val.val).1 - 1)
      let f : ℕ → {s : V.carrier // s ∈ S ∧ (toNull s.val).2 ≤ v₀} :=
        Nat.rec ⟨s₀, hs₀, hs₀v⟩ fun _ cur => ⟨next cur, hnextS cur, hnext2 cur⟩
      exact ⟨fun n => (f n).val, fun n => (f n).property.1, fun n => (f n).property.2,
        fun n => hnext1 (f n)⟩
    obtain ⟨t, htS, htv, htu⟩ := hseq
    have htu_bound : ∀ n : ℕ, (toNull (t n).val).1 ≤ (toNull (t 0).val).1 - n := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        have hk := htu k
        push_cast
        linarith
    have htv_inc : StrictMono (fun n => (toNull (t n).val).2) := by
      refine strictMono_nat_of_lt_succ fun n => ?_
      by_contra hle
      push Not at hle
      have hlt : (toNull (t (n + 1)).val).1 < (toNull (t n).val).1 := by linarith [htu n]
      have heq := hS'_anti (t (n + 1)) (htS (n + 1)) (t n) (htS n) hlt.le hle
      rw [heq] at hlt
      exact lt_irrefl _ hlt
    let bstar : ℝ := ⨆ n : ℕ, (toNull (t n).val).2
    have hbdd_b : BddAbove (range (fun n : ℕ => (toNull (t n).val).2)) :=
      ⟨v₀, by rintro _ ⟨n, rfl⟩; exact htv n⟩
    have hb_le_v₀ : bstar ≤ v₀ := ciSup_le htv
    have hb_gt : ∀ n : ℕ, (toNull (t n).val).2 < bstar := fun n =>
      lt_of_lt_of_le (htv_inc (Nat.lt_succ_self n)) (le_ciSup hbdd_b (n + 1))
    have hray_in : ∀ u : ℝ, u ≤ u₀ → (u, bstar) ∈ Ω := by
      intro u hu
      obtain ⟨n, hn⟩ := exists_nat_gt ((toNull (t 0).val).1 - u)
      have htn_u : (toNull (t n).val).1 ≤ u := by linarith [htu_bound n]
      exact hΩ_conv (toNull (t n).val) ⟨(t n).val, (t n).property, rfl⟩
        (toNull z₀.val) ⟨z₀.val, z₀.property, rfl⟩ (u, bstar) htn_u (hb_gt n).le hu hb_le_v₀
    let C₀ : Set V.carrier := {x : V.carrier | (toNull x.val).1 ≤ u₀ ∧ (toNull x.val).2 = bstar}
    have hC₀_chain : IsChain (fun a b : V.carrier => PlanePrecedes a.val b.val) C₀ := by
      intro x hx y hy _
      rcases le_total (toNull x.val).1 (toNull y.val).1 with h1 | h1
      · exact Or.inl ((planePrecedes_iff_null _ _).2 ⟨h1, by rw [hx.2, hy.2]⟩)
      · exact Or.inr ((planePrecedes_iff_null _ _).2 ⟨h1, by rw [hx.2, hy.2]⟩)
    obtain ⟨C, hC, hC₀sub⟩ := hC₀_chain.exists_maxChain
    obtain ⟨s, ⟨hsC, hsS⟩, -⟩ := hS C hC
    have hs_comp : ∀ u : ℝ, u ≤ u₀ →
        ((toNull s.val).1 ≤ u ∧ (toNull s.val).2 ≤ bstar) ∨
        (u ≤ (toNull s.val).1 ∧ bstar ≤ (toNull s.val).2) := by
      intro u hu
      obtain ⟨p, hpV, hpnull⟩ := hray_in u hu
      have hpC : (⟨p, hpV⟩ : V.carrier) ∈ C :=
        hC₀sub ⟨by rw [hpnull]; exact hu, by rw [hpnull]⟩
      by_cases hEq : s = ⟨p, hpV⟩
      · left; rw [hEq, hpnull]; exact ⟨le_rfl, le_rfl⟩
      · rcases hC.1 hsC hpC hEq with h1 | h1
        · left; have h' := null_le_of_precedes h1; rwa [hpnull] at h'
        · right; have h' := null_le_of_precedes h1; rwa [hpnull] at h'
    rcases hs_comp (min ((toNull s.val).1 - 1) u₀) (min_le_right _ _) with ⟨hbad, _⟩ | ⟨_, hge⟩
    · have : (toNull s.val).1 ≤ (toNull s.val).1 - 1 := hbad.trans (min_le_left _ _)
      linarith
    · rcases hs_comp u₀ le_rfl with ⟨hle_u, hle_b⟩ | ⟨hge_u, _⟩
      · have hb_eq : (toNull s.val).2 = bstar := le_antisymm hle_b hge
        obtain ⟨n, hn⟩ := exists_nat_gt ((toNull (t 0).val).1 - (toNull s.val).1)
        have h1 : (toNull (t n).val).1 ≤ (toNull s.val).1 := by linarith [htu_bound n]
        have h2 : (toNull (t n).val).2 < (toNull s.val).2 := by rw [hb_eq]; exact hb_gt n
        have heq := hS'_anti (t n) (htS n) s hsS h1 h2.le
        rw [heq] at h2
        exact lt_irrefl _ h2
      · have h1 : (toNull (t 0).val).1 ≤ (toNull s.val).1 := by
          have : (toNull (t 0).val).1 ≤ u₀ := by
            obtain ⟨q, hqA, -⟩ := hnot 0
            obtain ⟨s', hs', hsq1, -⟩ := hqA.2.2.2
            by_cases h : (toNull (t 0).val).1 ≤ u₀
            · exact h
            · push Not at h
              exfalso
              obtain ⟨n, hn⟩ := exists_nat_gt ((toNull (t 0).val).1 - u₀)
              have : (toNull (t n).val).1 ≤ u₀ := by linarith [htu_bound n]
              have hle := hS'_anti (t n) (htS n) s hsS (this.trans hge_u) ((hb_gt n).le.trans hge)
              have hlt := hb_gt n
              rw [hle] at hlt
              linarith
          exact this.trans hge_u
        have h2 : (toNull (t 0).val).2 < (toNull s.val).2 := lt_of_lt_of_le (hb_gt 0) hge
        have heq := hS'_anti (t 0) (htS 0) s hsS h1 h2.le
        rw [heq] at h2
        exact lt_irrefl _ h2
  have hbdd_v : ∃ L : ℝ, ∀ q ∈ A, L ≤ q.2 := by
    by_contra hnot
    push Not at hnot
    have hex : ∀ m : ℝ, ∃ s ∈ S, (toNull s.val).2 < m ∧ (toNull s.val).1 ≤ u₀ := by
      intro m
      obtain ⟨q, hqA, hqm⟩ := hnot m
      obtain ⟨s, hs, hsq1, hsq2⟩ := hqA.2.2.2
      exact ⟨s, hs, lt_of_le_of_lt hsq2 hqm, hsq1.trans hqA.2.1⟩
    obtain ⟨s₀, hs₀, -, hs₀u⟩ := hex 0
    have hseq : ∃ t : ℕ → V.carrier,
        (∀ n, t n ∈ S) ∧ (∀ n, (toNull (t n).val).1 ≤ u₀) ∧
        (∀ n, (toNull (t (n + 1)).val).2 < (toNull (t n).val).2 - 1) := by
      choose next hnextS hnext2 hnext1 using fun (p : {s : V.carrier // s ∈ S ∧ (toNull s.val).1 ≤ u₀}) =>
        hex ((toNull p.val.val).2 - 1)
      let f2 : ℕ → {s : V.carrier // s ∈ S ∧ (toNull s.val).1 ≤ u₀} :=
        Nat.rec ⟨s₀, hs₀, hs₀u⟩ fun _ cur => ⟨next cur, hnextS cur, hnext1 cur⟩
      exact ⟨fun n => (f2 n).val, fun n => (f2 n).property.1, fun n => (f2 n).property.2,
        fun n => hnext2 (f2 n)⟩
    obtain ⟨t, htS, htu, htv⟩ := hseq
    have htv_bound : ∀ n : ℕ, (toNull (t n).val).2 ≤ (toNull (t 0).val).2 - n := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        have hk := htv k
        push_cast
        linarith
    have htu_inc : StrictMono (fun n => (toNull (t n).val).1) := by
      refine strictMono_nat_of_lt_succ fun n => ?_
      by_contra hle
      push Not at hle
      have hlt : (toNull (t (n + 1)).val).2 < (toNull (t n).val).2 := by linarith [htv n]
      have heq := hS'_anti (t (n + 1)) (htS (n + 1)) (t n) (htS n) hle hlt.le
      rw [heq] at hlt
      exact lt_irrefl _ hlt
    let astar : ℝ := ⨆ n : ℕ, (toNull (t n).val).1
    have hbdd_a : BddAbove (range (fun n : ℕ => (toNull (t n).val).1)) :=
      ⟨u₀, by rintro _ ⟨n, rfl⟩; exact htu n⟩
    have ha_le_u₀ : astar ≤ u₀ := ciSup_le htu
    have ha_gt : ∀ n : ℕ, (toNull (t n).val).1 < astar := fun n =>
      lt_of_lt_of_le (htu_inc (Nat.lt_succ_self n)) (le_ciSup hbdd_a (n + 1))
    have hray_in : ∀ v : ℝ, v ≤ v₀ → (astar, v) ∈ Ω := by
      intro v hv
      obtain ⟨n, hn⟩ := exists_nat_gt ((toNull (t 0).val).2 - v)
      have htn_v : (toNull (t n).val).2 ≤ v := by linarith [htv_bound n]
      exact hΩ_conv (toNull (t n).val) ⟨(t n).val, (t n).property, rfl⟩
        (toNull z₀.val) ⟨z₀.val, z₀.property, rfl⟩ (astar, v) (ha_gt n).le htn_v ha_le_u₀ hv
    let C₀ : Set V.carrier := {x : V.carrier | (toNull x.val).1 = astar ∧ (toNull x.val).2 ≤ v₀}
    have hC₀_chain : IsChain (fun a b : V.carrier => PlanePrecedes a.val b.val) C₀ := by
      intro x hx y hy _
      rcases le_total (toNull x.val).2 (toNull y.val).2 with h2 | h2
      · exact Or.inl ((planePrecedes_iff_null _ _).2 ⟨by rw [hx.1, hy.1], h2⟩)
      · exact Or.inr ((planePrecedes_iff_null _ _).2 ⟨by rw [hx.1, hy.1], h2⟩)
    obtain ⟨C, hC, hC₀sub⟩ := hC₀_chain.exists_maxChain
    obtain ⟨s, ⟨hsC, hsS⟩, -⟩ := hS C hC
    have hs_comp : ∀ v : ℝ, v ≤ v₀ →
        ((toNull s.val).1 ≤ astar ∧ (toNull s.val).2 ≤ v) ∨
        (astar ≤ (toNull s.val).1 ∧ v ≤ (toNull s.val).2) := by
      intro v hv
      obtain ⟨p, hpV, hpnull⟩ := hray_in v hv
      have hpC : (⟨p, hpV⟩ : V.carrier) ∈ C :=
        hC₀sub ⟨by rw [hpnull], by rw [hpnull]; exact hv⟩
      by_cases hEq : s = ⟨p, hpV⟩
      · left; rw [hEq, hpnull]; exact ⟨le_rfl, le_rfl⟩
      · rcases hC.1 hsC hpC hEq with h1 | h1
        · left; have h' := null_le_of_precedes h1; rwa [hpnull] at h'
        · right; have h' := null_le_of_precedes h1; rwa [hpnull] at h'
    rcases hs_comp (min ((toNull s.val).2 - 1) v₀) (min_le_right _ _) with ⟨_, hbad⟩ | ⟨hge, _⟩
    · have : (toNull s.val).2 ≤ (toNull s.val).2 - 1 := hbad.trans (min_le_left _ _)
      linarith
    · rcases hs_comp v₀ le_rfl with ⟨hle_a, hle_v⟩ | ⟨_, hge_v⟩
      · have ha_eq : (toNull s.val).1 = astar := le_antisymm hle_a hge
        obtain ⟨n, hn⟩ := exists_nat_gt ((toNull (t 0).val).2 - (toNull s.val).2)
        have h1 : (toNull (t n).val).1 < (toNull s.val).1 := by rw [ha_eq]; exact ha_gt n
        have h2 : (toNull (t n).val).2 ≤ (toNull s.val).2 := by linarith [htv_bound n]
        have heq := hS'_anti (t n) (htS n) s hsS h1.le h2
        rw [heq] at h1
        exact lt_irrefl _ h1
      · obtain ⟨n, hn⟩ := exists_nat_gt ((toNull (t 0).val).2 - v₀)
        have h2 : (toNull (t n).val).2 ≤ (toNull s.val).2 := by linarith [htv_bound n]
        have h1 : (toNull (t n).val).1 < (toNull s.val).1 := lt_of_lt_of_le (ha_gt n) hge
        have heq := hS'_anti (t n) (htS n) s hsS h1.le h2
        rw [heq] at h1
        exact lt_irrefl _ h1
  obtain ⟨Lu, hLu⟩ := hbdd_u
  obtain ⟨Lv, hLv⟩ := hbdd_v
  have hA_sub : A ⊆ Icc Lu u₀ ×ˢ Icc Lv v₀ := fun q hq =>
    ⟨⟨hLu q hq, hq.2.1⟩, ⟨hLv q hq, hq.2.2.1⟩⟩
  have hA_closed : IsClosed A := by
    rw [← isSeqClosed_iff_isClosed]
    intro qn p hqn hlim
    have hp1 : p.1 ≤ u₀ := le_of_tendsto (continuous_fst.continuousAt.tendsto.comp hlim)
      (Eventually.of_forall fun n => (hqn n).2.1)
    have hp2 : p.2 ≤ v₀ := le_of_tendsto (continuous_snd.continuousAt.tendsto.comp hlim)
      (Eventually.of_forall fun n => (hqn n).2.2.1)
    choose sn hsnS hsn1 hsn2 using fun n => (hqn n).2.2.2
    have hsnA : ∀ n, toNull (sn n).val ∈ A := fun n =>
      ⟨⟨(sn n).val, (sn n).property, rfl⟩, (hsn1 n).trans (hqn n).2.1,
        (hsn2 n).trans (hqn n).2.2.1, sn n, hsnS n, le_rfl, le_rfl⟩
    have hbox_comp : IsCompact (Icc Lu u₀ ×ˢ Icc Lv v₀) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨sstar, -, φ, hφmono, hφlim⟩ := hbox_comp.isSeqCompact fun n => hA_sub (hsnA n)
    have hs1 : sstar.1 ≤ p.1 :=
      le_of_tendsto_of_tendsto (continuous_fst.continuousAt.tendsto.comp hφlim)
        ((continuous_fst.continuousAt.tendsto.comp hlim).comp hφmono.tendsto_atTop)
        (Eventually.of_forall fun k => hsn1 (φ k))
    have hs2 : sstar.2 ≤ p.2 :=
      le_of_tendsto_of_tendsto (continuous_snd.continuousAt.tendsto.comp hφlim)
        ((continuous_snd.continuousAt.tendsto.comp hlim).comp hφmono.tendsto_atTop)
        (Eventually.of_forall fun k => hsn2 (φ k))
    have hex_s : ∃ s ∈ S, (toNull s.val).1 ≤ sstar.1 ∧ (toNull s.val).2 ≤ sstar.2 := by
      by_cases heq : ∃ k, (toNull (sn (φ k)).val).1 = sstar.1 ∧ (toNull (sn (φ k)).val).2 = sstar.2
      · obtain ⟨k, h1, h2⟩ := heq
        exact ⟨sn (φ k), hsnS (φ k), h1.le, h2.le⟩
      · push Not at heq
        have hlt_or_gt : (∀ N, ∃ k ≥ N, (toNull (sn (φ k)).val).1 < sstar.1) ∨
            (∀ N, ∃ k ≥ N, sstar.1 < (toNull (sn (φ k)).val).1) ∨
            (∃ N, ∀ k ≥ N, (toNull (sn (φ k)).val).1 = sstar.1) := by
          by_cases h1 : ∀ N, ∃ k ≥ N, (toNull (sn (φ k)).val).1 < sstar.1
          · exact Or.inl h1
          · by_cases h2 : ∀ N, ∃ k ≥ N, sstar.1 < (toNull (sn (φ k)).val).1
            · exact Or.inr (Or.inl h2)
            · push Not at h1 h2
              obtain ⟨N₁, hN₁⟩ := h1
              obtain ⟨N₂, hN₂⟩ := h2
              exact Or.inr (Or.inr ⟨max N₁ N₂, fun k hk =>
                le_antisymm (hN₂ k (le_trans (le_max_right _ _) hk))
                  (hN₁ k (le_trans (le_max_left _ _) hk))⟩)
        rcases hlt_or_gt with hinf_lt | hinf_gt | ⟨N₀, hN₀⟩
        · have hseg_in : ∀ v, sstar.2 < v → v ≤ v₀ → (sstar.1, v) ∈ Ω := by
            intro v hv1 hv2
            have hv_ev : ∀ᶠ k in atTop, (toNull (sn (φ k)).val).2 < v :=
              (continuous_snd.continuousAt.tendsto.comp hφlim).eventually (isOpen_Iio.mem_nhds hv1)
            rw [eventually_atTop] at hv_ev
            obtain ⟨N, hN⟩ := hv_ev
            obtain ⟨k, hkN, hk1⟩ := hinf_lt N
            exact hΩ_conv (toNull (sn (φ k)).val) ⟨(sn (φ k)).val, (sn (φ k)).property, rfl⟩
              (toNull z₀.val) ⟨z₀.val, z₀.property, rfl⟩ (sstar.1, v)
              hk1.le (hN k hkN).le (hs1.trans hp1) hv2
          have hsub_ne : sstar.2 < v₀ := by
            obtain ⟨k₁, -, hk₁⟩ := hinf_lt 0
            have hk₂_ex : ∃ k₂, (toNull (sn (φ k₁)).val).1 < (toNull (sn (φ k₂)).val).1 ∧
                (toNull (sn (φ k₂)).val).1 < sstar.1 := by
              have hev := (continuous_fst.continuousAt.tendsto.comp hφlim).eventually
                (isOpen_Ioi.mem_nhds hk₁)
              rw [eventually_atTop] at hev
              obtain ⟨N, hN⟩ := hev
              obtain ⟨k, hkN, hklt⟩ := hinf_lt N
              exact ⟨k, hN k hkN, hklt⟩
            obtain ⟨k₂, hk₂⟩ := hk₂_ex
            have hv_gt : (toNull (sn (φ k₂)).val).2 < (toNull (sn (φ k₁)).val).2 := by
              by_contra hle
              push Not at hle
              have heq' := hS'_anti (sn (φ k₁)) (hsnS (φ k₁)) (sn (φ k₂)) (hsnS (φ k₂))
                hk₂.1.le hle
              rw [heq'] at hk₂
              exact lt_irrefl _ hk₂.1
            have : sstar.2 ≤ (toNull (sn (φ k₁)).val).2 := by
              by_contra hgt
              push Not at hgt
              have hev := (continuous_snd.continuousAt.tendsto.comp hφlim).eventually
                (isOpen_Ioi.mem_nhds hgt)
              rw [eventually_atTop] at hev
              obtain ⟨N, hN⟩ := hev
              have hev1 := (continuous_fst.continuousAt.tendsto.comp hφlim).eventually
                (isOpen_Ioi.mem_nhds hk₁)
              rw [eventually_atTop] at hev1
              obtain ⟨N', hN'⟩ := hev1
              obtain ⟨k, hkN, -⟩ := hinf_lt (max N N')
              have heq' := hS'_anti (sn (φ k₁)) (hsnS (φ k₁)) (sn (φ k)) (hsnS (φ k))
                (hN' k (le_trans (le_max_right _ _) hkN)).le
                (hN k (le_trans (le_max_left _ _) hkN)).le
              have := hN' k (le_trans (le_max_right _ _) hkN)
              rw [heq'] at this
              exact lt_irrefl _ this
            have hv_strict : sstar.2 < (toNull (sn (φ k₁)).val).2 := by
              have hle2 : sstar.2 ≤ (toNull (sn (φ k₂)).val).2 := by
                by_contra hgt2
                push Not at hgt2
                have hev := (continuous_snd.continuousAt.tendsto.comp hφlim).eventually
                  (isOpen_Ioi.mem_nhds hgt2)
                rw [eventually_atTop] at hev
                obtain ⟨N, hN⟩ := hev
                have hev1 := (continuous_fst.continuousAt.tendsto.comp hφlim).eventually
                  (isOpen_Ioi.mem_nhds hk₂.2)
                rw [eventually_atTop] at hev1
                obtain ⟨N', hN'⟩ := hev1
                obtain ⟨k, hkN, -⟩ := hinf_lt (max N N')
                have heq' := hS'_anti (sn (φ k₂)) (hsnS (φ k₂)) (sn (φ k)) (hsnS (φ k))
                  (hN' k (le_trans (le_max_right _ _) hkN)).le
                  (hN k (le_trans (le_max_left _ _) hkN)).le
                have := hN' k (le_trans (le_max_right _ _) hkN)
                rw [heq'] at this
                exact lt_irrefl _ this
              exact lt_of_le_of_lt hle2 hv_gt
            exact lt_of_lt_of_le hv_strict ((hsn2 (φ k₁)).trans (hqn (φ k₁)).2.2.1)
          let C₀ : Set V.carrier := {x | (toNull x.val).1 = sstar.1 ∧
            sstar.2 < (toNull x.val).2 ∧ (toNull x.val).2 ≤ v₀}
          have hC₀_chain : IsChain (fun a b : V.carrier => PlanePrecedes a.val b.val) C₀ := by
            intro x hx y hy _
            rcases le_total (toNull x.val).2 (toNull y.val).2 with h2 | h2
            · exact Or.inl ((planePrecedes_iff_null _ _).2 ⟨by rw [hx.1, hy.1], h2⟩)
            · exact Or.inr ((planePrecedes_iff_null _ _).2 ⟨by rw [hx.1, hy.1], h2⟩)
          obtain ⟨C, hC, hC₀sub⟩ := hC₀_chain.exists_maxChain
          obtain ⟨s, ⟨hsC, hsS⟩, -⟩ := hS C hC
          have hs_comp : ∀ v, sstar.2 < v → v ≤ v₀ →
              ((toNull s.val).1 ≤ sstar.1 ∧ (toNull s.val).2 ≤ v) ∨
              (sstar.1 ≤ (toNull s.val).1 ∧ v ≤ (toNull s.val).2) := by
            intro v hv1 hv2
            obtain ⟨p, hpV, hpnull⟩ := hseg_in v hv1 hv2
            have hpC : (⟨p, hpV⟩ : V.carrier) ∈ C :=
              hC₀sub ⟨by rw [hpnull], by rw [hpnull]; exact hv1, by rw [hpnull]; exact hv2⟩
            by_cases hEq : s = ⟨p, hpV⟩
            · left; rw [hEq, hpnull]; exact ⟨le_rfl, le_rfl⟩
            · rcases hC.1 hsC hpC hEq with h1 | h1
              · left; have h' := null_le_of_precedes h1; rwa [hpnull] at h'
              · right; have h' := null_le_of_precedes h1; rwa [hpnull] at h'
          refine ⟨s, hsS, ?_, ?_⟩
          · by_contra hgt
            push Not at hgt
            rcases hs_comp v₀ hsub_ne le_rfl with ⟨hle, _⟩ | ⟨_, hvge⟩
            · linarith
            · obtain ⟨k, -, hk1⟩ := hinf_lt 0
              have heq' := hS'_anti (sn (φ k)) (hsnS (φ k)) s hsS
                (hk1.le.trans hgt.le) (((hsn2 (φ k)).trans (hqn (φ k)).2.2.1).trans hvge)
              rw [heq'] at hk1
              linarith
          · refine le_of_forall_pos_le_add fun ε hε => ?_
            set v := min (sstar.2 + ε) v₀
            have hv1 : sstar.2 < v := lt_min (by linarith) hsub_ne
            rcases hs_comp v hv1 (min_le_right _ _) with ⟨_, hle⟩ | ⟨hge_u, hge_v⟩
            · exact hle.trans (min_le_left _ _)
            · exfalso
              have hv_ev : ∀ᶠ k in atTop, (toNull (sn (φ k)).val).2 < v :=
                (continuous_snd.continuousAt.tendsto.comp hφlim).eventually (isOpen_Iio.mem_nhds hv1)
              rw [eventually_atTop] at hv_ev
              obtain ⟨N, hN⟩ := hv_ev
              obtain ⟨k, hkN, hk1⟩ := hinf_lt N
              have heq' := hS'_anti (sn (φ k)) (hsnS (φ k)) s hsS
                (hk1.le.trans hge_u) ((hN k hkN).le.trans hge_v)
              rw [heq'] at hk1
              linarith
        · have hseg_in : ∀ u, sstar.1 < u → u ≤ u₀ → (u, sstar.2) ∈ Ω := by
            intro u hu1 hu2
            have hu_ev : ∀ᶠ k in atTop, (toNull (sn (φ k)).val).1 < u :=
              (continuous_fst.continuousAt.tendsto.comp hφlim).eventually (isOpen_Iio.mem_nhds hu1)
            rw [eventually_atTop] at hu_ev
            obtain ⟨N, hN⟩ := hu_ev
            obtain ⟨k, hkN, hk1⟩ := hinf_gt N
            have hk2 : (toNull (sn (φ k)).val).2 < sstar.2 := by
              by_contra hge
              push Not at hge
              have hev1 := (continuous_fst.continuousAt.tendsto.comp hφlim).eventually
                (isOpen_Iio.mem_nhds hk1)
              rw [eventually_atTop] at hev1
              obtain ⟨N₁, hN₁⟩ := hev1
              obtain ⟨k', hk'N, hk'1⟩ := hinf_gt N₁
              have hk'2 : (toNull (sn (φ k')).val).2 > (toNull (sn (φ k)).val).2 := by
                by_contra hle
                push Not at hle
                have heq' := hS'_anti (sn (φ k')) (hsnS (φ k')) (sn (φ k)) (hsnS (φ k))
                  (hN₁ k' hk'N).le hle
                have hlt1 : (toNull (sn (φ k')).val).1 < (toNull (sn (φ k)).val).1 := hN₁ k' hk'N
                rw [heq'] at hlt1
                exact lt_irrefl _ hlt1
              have hlt_s : sstar.2 < (toNull (sn (φ k')).val).2 := lt_of_le_of_lt hge hk'2
              have hev3 := (continuous_snd.continuousAt.tendsto.comp hφlim).eventually
                (isOpen_Iio.mem_nhds hlt_s)
              have hev4 := (continuous_fst.continuousAt.tendsto.comp hφlim).eventually
                (isOpen_Iio.mem_nhds hk'1)
              rw [eventually_atTop] at hev3 hev4
              obtain ⟨N₃, hN₃⟩ := hev3
              obtain ⟨N₄, hN₄⟩ := hev4
              obtain ⟨k'', hk''N, -⟩ := hinf_gt (max N₃ N₄)
              have heq' := hS'_anti (sn (φ k'')) (hsnS (φ k'')) (sn (φ k')) (hsnS (φ k'))
                (hN₄ k'' (le_trans (le_max_right _ _) hk''N)).le
                (hN₃ k'' (le_trans (le_max_left _ _) hk''N)).le
              have hlt2 : (toNull (sn (φ k'')).val).1 < (toNull (sn (φ k')).val).1 :=
                hN₄ k'' (le_trans (le_max_right _ _) hk''N)
              rw [heq'] at hlt2
              exact lt_irrefl _ hlt2
            exact hΩ_conv (toNull (sn (φ k)).val) ⟨(sn (φ k)).val, (sn (φ k)).property, rfl⟩
              (toNull z₀.val) ⟨z₀.val, z₀.property, rfl⟩ (u, sstar.2)
              (hN k hkN).le hk2.le hu2 (hs2.trans hp2)
          have hsub_ne : sstar.1 < u₀ := by
            obtain ⟨k, -, hk1⟩ := hinf_gt 0
            exact lt_of_lt_of_le hk1 ((hsn1 (φ k)).trans (hqn (φ k)).2.1)
          let C₀ : Set V.carrier := {x | sstar.1 < (toNull x.val).1 ∧
            (toNull x.val).1 ≤ u₀ ∧ (toNull x.val).2 = sstar.2}
          have hC₀_chain : IsChain (fun a b : V.carrier => PlanePrecedes a.val b.val) C₀ := by
            intro x hx y hy _
            rcases le_total (toNull x.val).1 (toNull y.val).1 with h1 | h1
            · exact Or.inl ((planePrecedes_iff_null _ _).2 ⟨h1, by rw [hx.2.2, hy.2.2]⟩)
            · exact Or.inr ((planePrecedes_iff_null _ _).2 ⟨h1, by rw [hx.2.2, hy.2.2]⟩)
          obtain ⟨C, hC, hC₀sub⟩ := hC₀_chain.exists_maxChain
          obtain ⟨s, ⟨hsC, hsS⟩, -⟩ := hS C hC
          have hs_comp : ∀ u, sstar.1 < u → u ≤ u₀ →
              ((toNull s.val).1 ≤ u ∧ (toNull s.val).2 ≤ sstar.2) ∨
              (u ≤ (toNull s.val).1 ∧ sstar.2 ≤ (toNull s.val).2) := by
            intro u hu1 hu2
            obtain ⟨p, hpV, hpnull⟩ := hseg_in u hu1 hu2
            have hpC : (⟨p, hpV⟩ : V.carrier) ∈ C :=
              hC₀sub ⟨by rw [hpnull]; exact hu1, by rw [hpnull]; exact hu2, by rw [hpnull]⟩
            by_cases hEq : s = ⟨p, hpV⟩
            · left; rw [hEq, hpnull]; exact ⟨le_rfl, le_rfl⟩
            · rcases hC.1 hsC hpC hEq with h1 | h1
              · left; have h' := null_le_of_precedes h1; rwa [hpnull] at h'
              · right; have h' := null_le_of_precedes h1; rwa [hpnull] at h'
          refine ⟨s, hsS, ?_, ?_⟩
          · refine le_of_forall_pos_le_add fun ε hε => ?_
            set u := min (sstar.1 + ε) u₀
            have hu1 : sstar.1 < u := lt_min (by linarith) hsub_ne
            rcases hs_comp u hu1 (min_le_right _ _) with ⟨hle, _⟩ | ⟨hge_u, hge_v⟩
            · exact hle.trans (min_le_left _ _)
            · exfalso
              have hu_ev : ∀ᶠ k in atTop, (toNull (sn (φ k)).val).1 < u :=
                (continuous_fst.continuousAt.tendsto.comp hφlim).eventually (isOpen_Iio.mem_nhds hu1)
              rw [eventually_atTop] at hu_ev
              obtain ⟨N, hN⟩ := hu_ev
              obtain ⟨k, hkN, hk1⟩ := hinf_gt N
              have hk2 : (toNull (sn (φ k)).val).2 ≤ sstar.2 := by
                by_contra hgt2
                push Not at hgt2
                have hev1 := (continuous_fst.continuousAt.tendsto.comp hφlim).eventually
                  (isOpen_Iio.mem_nhds hk1)
                have hev2 := (continuous_snd.continuousAt.tendsto.comp hφlim).eventually
                  (isOpen_Iio.mem_nhds hgt2)
                rw [eventually_atTop] at hev1 hev2
                obtain ⟨N₁, hN₁⟩ := hev1
                obtain ⟨N₂, hN₂⟩ := hev2
                obtain ⟨k', hk'N, -⟩ := hinf_gt (max N₁ N₂)
                have heq' := hS'_anti (sn (φ k')) (hsnS (φ k')) (sn (φ k)) (hsnS (φ k))
                  (hN₁ k' (le_trans (le_max_left _ _) hk'N)).le
                  (hN₂ k' (le_trans (le_max_right _ _) hk'N)).le
                have hlt : (toNull (sn (φ k')).val).1 < (toNull (sn (φ k)).val).1 :=
                  hN₁ k' (le_trans (le_max_left _ _) hk'N)
                rw [heq'] at hlt
                exact lt_irrefl _ hlt
              have heq' := hS'_anti (sn (φ k)) (hsnS (φ k)) s hsS
                ((hN k hkN).le.trans hge_u) (hk2.trans hge_v)
              have hlt : (toNull (sn (φ k)).val).1 < u := hN k hkN
              rw [heq'] at hlt
              linarith
          · by_contra hgt
            push Not at hgt
            rcases hs_comp u₀ hsub_ne le_rfl with ⟨_, hle⟩ | ⟨huge, _⟩
            · linarith
            · obtain ⟨k, -, hk1⟩ := hinf_gt 0
              have hk2 : (toNull (sn (φ k)).val).2 ≤ sstar.2 := by
                by_contra hgt2
                push Not at hgt2
                have hev1 := (continuous_fst.continuousAt.tendsto.comp hφlim).eventually
                  (isOpen_Iio.mem_nhds hk1)
                have hev2 := (continuous_snd.continuousAt.tendsto.comp hφlim).eventually
                  (isOpen_Iio.mem_nhds hgt2)
                rw [eventually_atTop] at hev1 hev2
                obtain ⟨N₁, hN₁⟩ := hev1
                obtain ⟨N₂, hN₂⟩ := hev2
                obtain ⟨k', hk'N, -⟩ := hinf_gt (max N₁ N₂)
                have heq' := hS'_anti (sn (φ k')) (hsnS (φ k')) (sn (φ k)) (hsnS (φ k))
                  (hN₁ k' (le_trans (le_max_left _ _) hk'N)).le
                  (hN₂ k' (le_trans (le_max_right _ _) hk'N)).le
                have hlt : (toNull (sn (φ k')).val).1 < (toNull (sn (φ k)).val).1 :=
                  hN₁ k' (le_trans (le_max_left _ _) hk'N)
                rw [heq'] at hlt
                exact lt_irrefl _ hlt
              have heq' := hS'_anti (sn (φ k)) (hsnS (φ k)) s hsS
                (((hsn1 (φ k)).trans (hqn (φ k)).2.1).trans huge) (hk2.trans hgt.le)
              rw [heq'] at hk2
              linarith
        · have hconst : ∀ k ≥ N₀, sn (φ k) = sn (φ N₀) := by
            intro k hk
            have hu_eq : (toNull (sn (φ k)).val).1 = (toNull (sn (φ N₀)).val).1 :=
              (hN₀ k hk).trans (hN₀ N₀ le_rfl).symm
            rcases le_total (toNull (sn (φ k)).val).2 (toNull (sn (φ N₀)).val).2 with h2 | h2
            · exact hS'_anti _ (hsnS (φ k)) _ (hsnS (φ N₀)) hu_eq.le h2
            · exact (hS'_anti _ (hsnS (φ N₀)) _ (hsnS (φ k)) hu_eq.ge h2).symm
          have hlim_eq : toNull (sn (φ N₀)).val = sstar := by
            have hev : (fun k => toNull (sn (φ k)).val) =ᶠ[atTop]
                fun _ => toNull (sn (φ N₀)).val := by
              rw [EventuallyEq, eventually_atTop]
              exact ⟨N₀, fun k hk => by rw [hconst k hk]⟩
            exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) hφlim
          exact ⟨sn (φ N₀), hsnS (φ N₀), (congrArg Prod.fst hlim_eq).le,
            (congrArg Prod.snd hlim_eq).le⟩
    obtain ⟨s, hsS, hs1', hs2'⟩ := hex_s
    have hpΩ : p ∈ Ω := hΩ_conv (toNull s.val) ⟨s.val, s.property, rfl⟩
      (toNull z₀.val) ⟨z₀.val, z₀.property, rfl⟩ p
      (hs1'.trans hs1) (hs2'.trans hs2) hp1 hp2
    exact ⟨hpΩ, hp1, hp2, s, hsS, hs1'.trans hs1, hs2'.trans hs2⟩
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hA_closed hA_sub

private def flipRegion (V : Minkowski2Region) : Minkowski2Region where
  carrier := (fun p : ℝ × ℝ => -p) '' V.carrier
  isOpen := (Homeomorph.neg (ℝ × ℝ)).isOpenMap V.carrier V.isOpen
  causallyConvex := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ z hxz hzy
    refine ⟨-z, V.causallyConvex y hy x hx (-z) ?_ ?_, neg_neg z⟩
    · rw [planePrecedes_iff_null] at hzy ⊢
      have h1 : toNull (-z) = -(toNull z) := map_neg toNull z
      have h2 : toNull (-y) = -(toNull y) := map_neg toNull y
      rw [h1]
      rw [h2] at hzy
      simp only [Prod.fst_neg, Prod.snd_neg] at hzy ⊢
      exact ⟨by linarith [hzy.1], by linarith [hzy.2]⟩
    · rw [planePrecedes_iff_null] at hxz ⊢
      have h1 : toNull (-z) = -(toNull z) := map_neg toNull z
      have h2 : toNull (-x) = -(toNull x) := map_neg toNull x
      rw [h1]
      rw [h2] at hxz
      simp only [Prod.fst_neg, Prod.snd_neg] at hxz ⊢
      exact ⟨by linarith [hxz.1], by linarith [hxz.2]⟩

private theorem isCompact_future_inter_cauchyPast {V : Minkowski2Region} {S : Set V.carrier}
    (hS : @IsCauchySet V.carrier V.causalOrder S) (z₀ : V.carrier) :
    IsCompact {q : ℝ × ℝ | q ∈ toNull '' V.carrier ∧
      (toNull z₀.val).1 ≤ q.1 ∧ (toNull z₀.val).2 ≤ q.2 ∧
      ∃ s ∈ S, q.1 ≤ (toNull s.val).1 ∧ q.2 ≤ (toNull s.val).2} := by
  let V' := flipRegion V
  let flipPt : V.carrier → V'.carrier := fun x => ⟨-x.val, ⟨x.val, x.property, rfl⟩⟩
  let unflipPt : V'.carrier → V.carrier := fun y =>
    ⟨-y.val, by obtain ⟨x, hx, hxy⟩ := y.property; rwa [← hxy, neg_neg]⟩
  have hflip_prec : ∀ x y : V.carrier,
      PlanePrecedes (flipPt x).val (flipPt y).val ↔ PlanePrecedes y.val x.val := by
    intro x y
    rw [planePrecedes_iff_null, planePrecedes_iff_null]
    have hx : toNull (flipPt x).val = -(toNull x.val) := map_neg toNull x.val
    have hy : toNull (flipPt y).val = -(toNull y.val) := map_neg toNull y.val
    rw [hx, hy]
    simp only [Prod.fst_neg, Prod.snd_neg]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  let S' : Set V'.carrier := flipPt '' S
  have hS' : @IsCauchySet V'.carrier V'.causalOrder S' := by
    intro C' hC'
    let C : Set V.carrier := unflipPt '' C'
    have hC_max : IsMaxChain (fun a b : V.carrier => PlanePrecedes a.val b.val) C := by
      refine ⟨?_, ?_⟩
      · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
        have hab : a ≠ b := fun h => hne (by rw [h])
        rcases hC'.1 ha hb hab with h | h
        · right
          change PlanePrecedes a.val b.val at h
          exact (hflip_prec (unflipPt a) (unflipPt b)).1 (by
            change PlanePrecedes (-(-a.val)) (-(-b.val))
            rw [neg_neg, neg_neg]; exact h)
        · left
          change PlanePrecedes b.val a.val at h
          exact (hflip_prec (unflipPt b) (unflipPt a)).1 (by
            change PlanePrecedes (-(-b.val)) (-(-a.val))
            rw [neg_neg, neg_neg]; exact h)
      · intro D hD hCD
        let D' : Set V'.carrier := flipPt '' D
        have hD'_chain : IsChain (fun a b : V'.carrier => PlanePrecedes a.val b.val) D' := by
          rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
          have hab : a ≠ b := fun h => hne (by rw [h])
          rcases hD ha hb hab with h | h
          · exact Or.inr ((hflip_prec b a).2 h)
          · exact Or.inl ((hflip_prec a b).2 h)
        have hC'D' : C' ⊆ D' := by
          intro y hy
          refine ⟨unflipPt y, hCD ⟨y, hy, rfl⟩, ?_⟩
          apply Subtype.ext; simp [flipPt, unflipPt]
        have hEq' : C' = D' := hC'.2 hD'_chain hC'D'
        ext x
        constructor
        · exact fun hx => hCD hx
        · intro hx
          have : flipPt x ∈ C' := hEq' ▸ ⟨x, hx, rfl⟩
          refine ⟨flipPt x, this, ?_⟩
          apply Subtype.ext; simp [flipPt, unflipPt]
    obtain ⟨s, ⟨hsC, hsS⟩, huniq⟩ := hS C hC_max
    refine ⟨flipPt s, ⟨?_, ⟨s, hsS, rfl⟩⟩, ?_⟩
    · obtain ⟨y, hyC', hys⟩ := hsC
      have : flipPt s = y := by
        apply Subtype.ext
        have := congrArg Subtype.val hys
        change -y.val = s.val at this
        change -s.val = y.val
        rw [← this, neg_neg]
      rwa [this]
    · rintro y ⟨hyC', ⟨s₁, hs₁S, rfl⟩⟩
      have hs₁C : s₁ ∈ C := ⟨flipPt s₁, hyC', by apply Subtype.ext; simp [flipPt, unflipPt]⟩
      rw [huniq s₁ ⟨hs₁C, hs₁S⟩]
  have hcomp := isCompact_past_inter_cauchyFuture (V := V') hS' (flipPt z₀)
  have him : (fun q : ℝ × ℝ => -q) ''
      {q : ℝ × ℝ | q ∈ toNull '' V'.carrier ∧
        q.1 ≤ (toNull (flipPt z₀).val).1 ∧ q.2 ≤ (toNull (flipPt z₀).val).2 ∧
        ∃ s ∈ S', (toNull s.val).1 ≤ q.1 ∧ (toNull s.val).2 ≤ q.2} =
      {q : ℝ × ℝ | q ∈ toNull '' V.carrier ∧
        (toNull z₀.val).1 ≤ q.1 ∧ (toNull z₀.val).2 ≤ q.2 ∧
        ∃ s ∈ S, q.1 ≤ (toNull s.val).1 ∧ q.2 ≤ (toNull s.val).2} := by
    ext q
    constructor
    · rintro ⟨r, ⟨⟨_, ⟨x, hx, rfl⟩, hr⟩, h1, h2, ⟨_, ⟨s, hsS, rfl⟩, hs1, hs2⟩⟩, rfl⟩
      have hrx : -r = toNull x := by rw [← hr, map_neg, neg_neg]
      simp only [flipPt, map_neg, Prod.fst_neg, Prod.snd_neg] at h1 h2 hs1 hs2
      refine ⟨⟨x, hx, hrx.symm⟩, ?_, ?_, s, hsS, ?_, ?_⟩ <;>
        simp only [Prod.fst_neg, Prod.snd_neg] <;> linarith
    · rintro ⟨⟨x, hx, hqx⟩, h1, h2, s, hsS, hs1, hs2⟩
      refine ⟨-q, ⟨⟨-x, ⟨x, hx, rfl⟩, by rw [map_neg, hqx]⟩, ?_, ?_, flipPt s,
        ⟨s, hsS, rfl⟩, ?_, ?_⟩, neg_neg q⟩
      · simp only [flipPt, map_neg, Prod.fst_neg, neg_le_neg_iff]; exact h1
      · simp only [flipPt, map_neg, Prod.snd_neg, neg_le_neg_iff]; exact h2
      · simp only [flipPt, map_neg, Prod.fst_neg, neg_le_neg_iff]; exact hs1
      · simp only [flipPt, map_neg, Prod.snd_neg, neg_le_neg_iff]; exact hs2
  rw [← him]
  exact hcomp.image continuous_neg

theorem freeScalar_timeSlice {U V : Minkowski2Region}
    (ψ : Minkowski2IsoMorphism U V)
    (hCauchy : IsCauchyMorphism U.toGlobHypSpacetime V.toGlobHypSpacetime ψ.toLocMorphism) :
    Function.Surjective (freeScalarPush ψ) := by
  obtain ⟨S, hSrange, hS⟩ := hCauchy
  refine GreenHyperbolicMorphism.timeSlice_of_cutoffs ψ.toGreenMorphism fun f => ?_
  let fR : regionTestSubmodule V := f
  let K : Set V.toGlobHypSpacetime.carrier := tsupport (fun x : V.carrier => fR.val x.val)
  have hK : IsCompact K := (regionGreenSystem V).hasCompactSupport fR
  let Vplus : Set V.carrier := {x | ∃ s ∈ S, PlanePrecedes s.val x.val}
  let Vminus : Set V.carrier := {x | ∃ s ∈ S, PlanePrecedes x.val s.val}
  have hV_union : Vplus ∪ Vminus = Set.univ := by
    ext x
    simp only [mem_union, mem_univ, iff_true]
    obtain ⟨s, hs, h | h⟩ := hS.exists_comparable x
    · exact Or.inl ⟨s, hs, h⟩
    · exact Or.inr ⟨s, hs, h⟩
  have hV_inter : Vplus ∩ Vminus = S := by
    ext x
    constructor
    · rintro ⟨⟨s₁, hs₁, h1⟩, ⟨s₂, hs₂, h2⟩⟩
      have hsEq := cauchySet_antichain hS hs₁ hs₂ (planePrecedes_trans h1 h2)
      subst hsEq
      have hxEq : x = s₁ := Subtype.ext (planePrecedes_antisymm h2 h1)
      rwa [hxEq]
    · intro hx
      exact ⟨⟨x, hx, planePrecedes_refl _⟩, ⟨x, hx, planePrecedes_refl _⟩⟩
  have hVplus_closed : IsClosed Vplus := by
    rw [← isSeqClosed_iff_isClosed]
    intro xn x hxn hlim
    have hΩ : IsOpen (toNull '' V.carrier) := toNull.toHomeomorph.isOpenMap V.carrier V.isOpen
    rw [Metric.isOpen_iff] at hΩ
    obtain ⟨ε, hε, hball⟩ := hΩ (toNull x.val) ⟨x.val, x.property, rfl⟩
    let q₀ : ℝ × ℝ := ((toNull x.val).1 + ε / 2, (toNull x.val).2 + ε / 2)
    have hq₀ : q₀ ∈ toNull '' V.carrier := by
      refine hball ?_
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      dsimp only [q₀]
      constructor <;> rw [add_sub_cancel_left, abs_of_pos (half_pos hε)] <;> linarith
    obtain ⟨p₀, hp₀V, hp₀eq⟩ := hq₀
    let z₀ : V.carrier := ⟨p₀, hp₀V⟩
    have hcomp := isCompact_past_inter_cauchyFuture hS z₀
    have hev : ∀ᶠ n in atTop, (toNull (xn n).val).1 ≤ (toNull z₀.val).1 ∧
        (toNull (xn n).val).2 ≤ (toNull z₀.val).2 := by
      have ht1 : Tendsto (fun n => (toNull (xn n).val).1) atTop (𝓝 (toNull x.val).1) :=
        (continuous_fst.comp (toNull.continuous.comp continuous_subtypeVal)).continuousAt.tendsto.comp hlim
      have ht2 : Tendsto (fun n => (toNull (xn n).val).2) atTop (𝓝 (toNull x.val).2) :=
        (continuous_snd.comp (toNull.continuous.comp continuous_subtypeVal)).continuousAt.tendsto.comp hlim
      have hlt1 : (toNull x.val).1 < (toNull z₀.val).1 := by
        change (toNull x.val).1 < (toNull p₀).1; rw [hp₀eq]; dsimp [q₀]; linarith
      have hlt2 : (toNull x.val).2 < (toNull z₀.val).2 := by
        change (toNull x.val).2 < (toNull p₀).2; rw [hp₀eq]; dsimp [q₀]; linarith
      filter_upwards [ht1.eventually (isOpen_Iio.mem_nhds hlt1),
        ht2.eventually (isOpen_Iio.mem_nhds hlt2)] with n h1 h2
      exact ⟨h1.le, h2.le⟩
    rw [eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    have hmem : ∀ n, toNull (xn (n + N)).val ∈
        {q : ℝ × ℝ | q ∈ toNull '' V.carrier ∧
          q.1 ≤ (toNull z₀.val).1 ∧ q.2 ≤ (toNull z₀.val).2 ∧
          ∃ s ∈ S, (toNull s.val).1 ≤ q.1 ∧ (toNull s.val).2 ≤ q.2} := by
      intro n
      obtain ⟨s, hs, hsx⟩ := hxn (n + N)
      have hle := hN (n + N) (Nat.le_add_left N n)
      exact ⟨⟨(xn (n + N)).val, (xn (n + N)).property, rfl⟩, hle.1, hle.2,
        s, hs, (null_le_of_precedes hsx).1, (null_le_of_precedes hsx).2⟩
    have hlim' : Tendsto (fun n => toNull (xn (n + N)).val) atTop (𝓝 (toNull x.val)) :=
      ((toNull.continuous.comp continuous_subtypeVal).continuousAt.tendsto.comp hlim).comp
        (tendsto_add_atTop_nat N)
    have hxmem := hcomp.isClosed.mem_of_tendsto hlim' (Eventually.of_forall hmem)
    obtain ⟨s, hs, h1, h2⟩ := hxmem.2.2.2
    exact ⟨s, hs, (planePrecedes_iff_null _ _).2 ⟨h1, h2⟩⟩
  have hVminus_closed : IsClosed Vminus := by
    rw [← isSeqClosed_iff_isClosed]
    intro xn x hxn hlim
    have hΩ : IsOpen (toNull '' V.carrier) := toNull.toHomeomorph.isOpenMap V.carrier V.isOpen
    rw [Metric.isOpen_iff] at hΩ
    obtain ⟨ε, hε, hball⟩ := hΩ (toNull x.val) ⟨x.val, x.property, rfl⟩
    let q₀ : ℝ × ℝ := ((toNull x.val).1 - ε / 2, (toNull x.val).2 - ε / 2)
    have hq₀ : q₀ ∈ toNull '' V.carrier := by
      refine hball ?_
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      dsimp only [q₀]
      constructor <;> rw [sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hε)] <;> linarith
    obtain ⟨p₀, hp₀V, hp₀eq⟩ := hq₀
    let z₀ : V.carrier := ⟨p₀, hp₀V⟩
    have hcomp := isCompact_future_inter_cauchyPast hS z₀
    have hev : ∀ᶠ n in atTop, (toNull z₀.val).1 ≤ (toNull (xn n).val).1 ∧
        (toNull z₀.val).2 ≤ (toNull (xn n).val).2 := by
      have ht1 : Tendsto (fun n => (toNull (xn n).val).1) atTop (𝓝 (toNull x.val).1) :=
        (continuous_fst.comp (toNull.continuous.comp continuous_subtypeVal)).continuousAt.tendsto.comp hlim
      have ht2 : Tendsto (fun n => (toNull (xn n).val).2) atTop (𝓝 (toNull x.val).2) :=
        (continuous_snd.comp (toNull.continuous.comp continuous_subtypeVal)).continuousAt.tendsto.comp hlim
      have hlt1 : (toNull z₀.val).1 < (toNull x.val).1 := by
        change (toNull p₀).1 < (toNull x.val).1; rw [hp₀eq]; dsimp [q₀]; linarith
      have hlt2 : (toNull z₀.val).2 < (toNull x.val).2 := by
        change (toNull p₀).2 < (toNull x.val).2; rw [hp₀eq]; dsimp [q₀]; linarith
      filter_upwards [ht1.eventually (isOpen_Ioi.mem_nhds hlt1),
        ht2.eventually (isOpen_Ioi.mem_nhds hlt2)] with n h1 h2
      exact ⟨h1.le, h2.le⟩
    rw [eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    have hmem : ∀ n, toNull (xn (n + N)).val ∈
        {q : ℝ × ℝ | q ∈ toNull '' V.carrier ∧
          (toNull z₀.val).1 ≤ q.1 ∧ (toNull z₀.val).2 ≤ q.2 ∧
          ∃ s ∈ S, q.1 ≤ (toNull s.val).1 ∧ q.2 ≤ (toNull s.val).2} := by
      intro n
      obtain ⟨s, hs, hxs⟩ := hxn (n + N)
      have hle := hN (n + N) (Nat.le_add_left N n)
      exact ⟨⟨(xn (n + N)).val, (xn (n + N)).property, rfl⟩, hle.1, hle.2,
        s, hs, (null_le_of_precedes hxs).1, (null_le_of_precedes hxs).2⟩
    have hlim' : Tendsto (fun n => toNull (xn (n + N)).val) atTop (𝓝 (toNull x.val)) :=
      ((toNull.continuous.comp continuous_subtypeVal).continuousAt.tendsto.comp hlim).comp
        (tendsto_add_atTop_nat N)
    have hxmem := hcomp.isClosed.mem_of_tendsto hlim' (Eventually.of_forall hmem)
    obtain ⟨s, hs, h1, h2⟩ := hxmem.2.2.2
    exact ⟨s, hs, (planePrecedes_iff_null _ _).2 ⟨h1, h2⟩⟩
  have hK_past_plus : IsCompact (causalPast V.toGlobHypSpacetime K ∩ Vplus) := by
    have hcov : ∀ x ∈ K, ∃ (z : V.carrier) (O : Set V.carrier),
        IsOpen O ∧ x ∈ O ∧ ∀ y ∈ O, PlanePrecedes y.val z.val := by
      intro x _
      have hΩ : IsOpen (toNull '' V.carrier) := toNull.toHomeomorph.isOpenMap V.carrier V.isOpen
      rw [Metric.isOpen_iff] at hΩ
      obtain ⟨ε, hε, hball⟩ := hΩ (toNull x.val) ⟨x.val, x.property, rfl⟩
      let q₀ : ℝ × ℝ := ((toNull x.val).1 + ε / 2, (toNull x.val).2 + ε / 2)
      have hq₀ : q₀ ∈ toNull '' V.carrier := by
        refine hball ?_
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
        dsimp only [q₀]
        constructor <;> rw [add_sub_cancel_left, abs_of_pos (half_pos hε)] <;> linarith
      obtain ⟨p₀, hp₀V, hp₀eq⟩ := hq₀
      let O : Set V.carrier := {y | (toNull y.val).1 < q₀.1 ∧ (toNull y.val).2 < q₀.2}
      refine ⟨⟨p₀, hp₀V⟩, O,
        (isOpen_lt (continuous_fst.comp (toNull.continuous.comp continuous_subtypeVal))
          continuous_const).inter
        (isOpen_lt (continuous_snd.comp (toNull.continuous.comp continuous_subtypeVal))
          continuous_const),
        ⟨by dsimp [q₀]; linarith, by dsimp [q₀]; linarith⟩,
        fun y hy => (planePrecedes_iff_null _ _).2 ⟨by rw [hp₀eq]; exact hy.1.le,
          by rw [hp₀eq]; exact hy.2.le⟩⟩
    choose z O hO_open hxO hO_le using hcov
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K => O x.val x.property)
      (fun x => hO_open x.val x.property) fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hxO x hx⟩
    have hfin_comp : IsCompact (⋃ x ∈ t, (fun p => fromNull p) ''
        {q : ℝ × ℝ | q ∈ toNull '' V.carrier ∧
          q.1 ≤ (toNull (z x.val x.property).val).1 ∧ q.2 ≤ (toNull (z x.val x.property).val).2 ∧
          ∃ s ∈ S, (toNull s.val).1 ≤ q.1 ∧ (toNull s.val).2 ≤ q.2}) :=
      t.isCompact_biUnion fun x _ =>
        (isCompact_past_inter_cauchyFuture hS (z x.val x.property)).image fromNull.continuous
    let pastK : Set V.carrier := causalPast V.toGlobHypSpacetime K
    have hcl : IsClosed (pastK ∩ Vplus) :=
      ((regionGreenSystem V).isClosed_causalPast hK).inter hVplus_closed
    have hind : Topology.IsInducing (Subtype.val : V.carrier → ℝ × ℝ) :=
      Topology.IsInducing.subtypeVal
    change IsCompact (pastK ∩ Vplus)
    rw [hind.isCompact_iff]
    refine hfin_comp.of_isClosed_subset ?_ ?_
    · have hsub_cl : IsClosed (Subtype.val '' (causalPast V.toGlobHypSpacetime K ∩ Vplus)) := by
        have hsub : Subtype.val '' (causalPast V.toGlobHypSpacetime K ∩ Vplus) ⊆
            ⋃ x ∈ t, (fun p => fromNull p) ''
              {q : ℝ × ℝ | q ∈ toNull '' V.carrier ∧
                q.1 ≤ (toNull (z x.val x.property).val).1 ∧
                q.2 ≤ (toNull (z x.val x.property).val).2 ∧
                ∃ s ∈ S, (toNull s.val).1 ≤ q.1 ∧ (toNull s.val).2 ≤ q.2} := by
          rintro _ ⟨w, ⟨⟨y, hyK, hwy⟩, ⟨s, hsS, hsw⟩⟩, rfl⟩
          obtain ⟨x, hxt, hyO⟩ := mem_iUnion₂.1 (ht hyK)
          have hwz := planePrecedes_trans hwy (hO_le x.val x.property y hyO)
          refine mem_iUnion₂.2 ⟨x, hxt, toNull w.val, ⟨⟨w.val, w.property, rfl⟩,
            (null_le_of_precedes hwz).1, (null_le_of_precedes hwz).2,
            s, hsS, (null_le_of_precedes hsw).1, (null_le_of_precedes hsw).2⟩, fromNull_toNull w.val⟩
        rw [← isSeqClosed_iff_isClosed]
        intro pn p hpn hlim
        have hp_in : p ∈ ⋃ x ∈ t, (fun q => fromNull q) ''
            {q : ℝ × ℝ | q ∈ toNull '' V.carrier ∧
              q.1 ≤ (toNull (z x.val x.property).val).1 ∧
              q.2 ≤ (toNull (z x.val x.property).val).2 ∧
              ∃ s ∈ S, (toNull s.val).1 ≤ q.1 ∧ (toNull s.val).2 ≤ q.2} :=
          hfin_comp.isClosed.mem_of_tendsto hlim (Eventually.of_forall fun n => hsub (hpn n))
        obtain ⟨x, -, q, ⟨⟨p', hp'V, hqp'⟩, -⟩, rfl⟩ := mem_iUnion₂.1 hp_in
        have hpV : fromNull q ∈ V.carrier := by rw [← hqp', fromNull_toNull]; exact hp'V
        choose wn hwn hwn_val using hpn
        have hlim_sub : Tendsto wn atTop (𝓝 (⟨fromNull q, hpV⟩ : V.carrier)) := by
          rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
          have hwn_eq : Subtype.val ∘ wn = pn := funext hwn_val
          rwa [hwn_eq]
        exact ⟨⟨fromNull q, hpV⟩, hcl.mem_of_tendsto hlim_sub (Eventually.of_forall hwn), rfl⟩
      exact hsub_cl
    · rintro _ ⟨w, ⟨⟨y, hyK, hwy⟩, ⟨s, hsS, hsw⟩⟩, rfl⟩
      obtain ⟨x, hxt, hyO⟩ := mem_iUnion₂.1 (ht hyK)
      have hwz := planePrecedes_trans hwy (hO_le x.val x.property y hyO)
      exact mem_iUnion₂.2 ⟨x, hxt, toNull w.val, ⟨⟨w.val, w.property, rfl⟩,
        (null_le_of_precedes hwz).1, (null_le_of_precedes hwz).2,
        s, hsS, (null_le_of_precedes hsw).1, (null_le_of_precedes hsw).2⟩, fromNull_toNull w.val⟩
  have hK_fut_minus : IsCompact (causalFuture V.toGlobHypSpacetime K ∩ Vminus) := by
    have hcov : ∀ x ∈ K, ∃ (z : V.carrier) (O : Set V.carrier),
        IsOpen O ∧ x ∈ O ∧ ∀ y ∈ O, PlanePrecedes z.val y.val := by
      intro x _
      have hΩ : IsOpen (toNull '' V.carrier) := toNull.toHomeomorph.isOpenMap V.carrier V.isOpen
      rw [Metric.isOpen_iff] at hΩ
      obtain ⟨ε, hε, hball⟩ := hΩ (toNull x.val) ⟨x.val, x.property, rfl⟩
      let q₀ : ℝ × ℝ := ((toNull x.val).1 - ε / 2, (toNull x.val).2 - ε / 2)
      have hq₀ : q₀ ∈ toNull '' V.carrier := by
        refine hball ?_
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
        dsimp only [q₀]
        constructor <;> rw [sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hε)] <;> linarith
      obtain ⟨p₀, hp₀V, hp₀eq⟩ := hq₀
      let O : Set V.carrier := {y | q₀.1 < (toNull y.val).1 ∧ q₀.2 < (toNull y.val).2}
      refine ⟨⟨p₀, hp₀V⟩, O,
        (isOpen_lt continuous_const
          (continuous_fst.comp (toNull.continuous.comp continuous_subtypeVal))).inter
        (isOpen_lt continuous_const
          (continuous_snd.comp (toNull.continuous.comp continuous_subtypeVal))),
        ⟨by dsimp [q₀]; linarith, by dsimp [q₀]; linarith⟩,
        fun y hy => (planePrecedes_iff_null _ _).2 ⟨by rw [hp₀eq]; exact hy.1.le,
          by rw [hp₀eq]; exact hy.2.le⟩⟩
    choose z O hO_open hxO hO_le using hcov
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K => O x.val x.property)
      (fun x => hO_open x.val x.property) fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hxO x hx⟩
    have hfin_comp : IsCompact (⋃ x ∈ t, (fun p => fromNull p) ''
        {q : ℝ × ℝ | q ∈ toNull '' V.carrier ∧
          (toNull (z x.val x.property).val).1 ≤ q.1 ∧ (toNull (z x.val x.property).val).2 ≤ q.2 ∧
          ∃ s ∈ S, q.1 ≤ (toNull s.val).1 ∧ q.2 ≤ (toNull s.val).2}) :=
      t.isCompact_biUnion fun x _ =>
        (isCompact_future_inter_cauchyPast hS (z x.val x.property)).image fromNull.continuous
    let futK : Set V.carrier := causalFuture V.toGlobHypSpacetime K
    have hcl : IsClosed (futK ∩ Vminus) :=
      ((regionGreenSystem V).isClosed_causalFuture hK).inter hVminus_closed
    have hind : Topology.IsInducing (Subtype.val : V.carrier → ℝ × ℝ) :=
      Topology.IsInducing.subtypeVal
    change IsCompact (futK ∩ Vminus)
    rw [hind.isCompact_iff]
    refine hfin_comp.of_isClosed_subset ?_ ?_
    · have hsub : Subtype.val '' (causalFuture V.toGlobHypSpacetime K ∩ Vminus) ⊆
          ⋃ x ∈ t, (fun p => fromNull p) ''
            {q : ℝ × ℝ | q ∈ toNull '' V.carrier ∧
              (toNull (z x.val x.property).val).1 ≤ q.1 ∧
              (toNull (z x.val x.property).val).2 ≤ q.2 ∧
              ∃ s ∈ S, q.1 ≤ (toNull s.val).1 ∧ q.2 ≤ (toNull s.val).2} := by
        rintro _ ⟨w, ⟨⟨y, hyK, hyw⟩, ⟨s, hsS, hws⟩⟩, rfl⟩
        obtain ⟨x, hxt, hyO⟩ := mem_iUnion₂.1 (ht hyK)
        have hzw := planePrecedes_trans (hO_le x.val x.property y hyO) hyw
        exact mem_iUnion₂.2 ⟨x, hxt, toNull w.val, ⟨⟨w.val, w.property, rfl⟩,
          (null_le_of_precedes hzw).1, (null_le_of_precedes hzw).2,
          s, hsS, (null_le_of_precedes hws).1, (null_le_of_precedes hws).2⟩, fromNull_toNull w.val⟩
      rw [← isSeqClosed_iff_isClosed]
      intro pn p hpn hlim
      have hp_in := hfin_comp.isClosed.mem_of_tendsto hlim (Eventually.of_forall fun n => hsub (hpn n))
      obtain ⟨x, -, q, ⟨⟨p', hp'V, hqp'⟩, -⟩, rfl⟩ := mem_iUnion₂.1 hp_in
      have hpV : fromNull q ∈ V.carrier := by rw [← hqp', fromNull_toNull]; exact hp'V
      choose wn hwn hwn_val using hpn
      have hlim_sub : Tendsto wn atTop (𝓝 (⟨fromNull q, hpV⟩ : V.carrier)) := by
        rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
        have hwn_eq : Subtype.val ∘ wn = pn := funext hwn_val
        rwa [hwn_eq]
      exact ⟨⟨fromNull q, hpV⟩, hcl.mem_of_tendsto hlim_sub (Eventually.of_forall hwn), rfl⟩
    · rintro _ ⟨w, ⟨⟨y, hyK, hyw⟩, ⟨s, hsS, hws⟩⟩, rfl⟩
      obtain ⟨x, hxt, hyO⟩ := mem_iUnion₂.1 (ht hyK)
      have hzw := planePrecedes_trans (hO_le x.val x.property y hyO) hyw
      exact mem_iUnion₂.2 ⟨x, hxt, toNull w.val, ⟨⟨w.val, w.property, rfl⟩,
        (null_le_of_precedes hzw).1, (null_le_of_precedes hzw).2,
        s, hsS, (null_le_of_precedes hws).1, (null_le_of_precedes hws).2⟩, fromNull_toNull w.val⟩
  let J_K : Set V.carrier := causalFuture V.toGlobHypSpacetime K ∪ causalPast V.toGlobHypSpacetime K
  have hJK_closed : IsClosed J_K :=
    ((regionGreenSystem V).isClosed_causalFuture hK).union
      ((regionGreenSystem V).isClosed_causalPast hK)
  let SK : Set V.carrier := J_K ∩ S
  have hSK_comp : IsCompact SK := by
    have hsub : SK ⊆ (causalFuture V.toGlobHypSpacetime K ∩ Vminus) ∪
        (causalPast V.toGlobHypSpacetime K ∩ Vplus) := by
      rintro x ⟨hxJ, hxS⟩
      have hxpm : x ∈ Vplus ∩ Vminus := hV_inter.symm ▸ hxS
      rcases hxJ with hxF | hxP
      · exact Or.inl ⟨hxF, hxpm.2⟩
      · exact Or.inr ⟨hxP, hxpm.1⟩
    have hSK_cl : IsClosed SK := by
      have hScl : IsClosed S := hV_inter ▸ hVplus_closed.inter hVminus_closed
      exact hJK_closed.inter hScl
    exact (hK_fut_minus.union hK_past_plus).of_isClosed_subset hSK_cl hsub
  have hSK_sub_im : Subtype.val '' SK ⊆ ψ.map '' U.carrier := by
    rintro _ ⟨x, hxSK, rfl⟩
    obtain ⟨u, hu⟩ := hSrange hxSK.2
    exact ⟨u.val, u.property, congrArg Subtype.val hu⟩
  obtain ⟨ρ₀, W₁_amb, -, hρ₀_comp, hρ₀_ts, hW₁_amb_open, hSK_W₁, hρ₀_one⟩ :=
    exists_smooth_cutoff_on_compact_subset_open (hSK_comp.image continuous_subtypeVal)
      ψ.isOpen_image hSK_sub_im
  let W₁ : Set V.carrier := Subtype.val ⁻¹' W₁_amb
  have hW₁_open : IsOpen W₁ := hW₁_amb_open.preimage continuous_subtypeVal
  have hSK_W₁' : SK ⊆ W₁ := fun x hx => hSK_W₁ ⟨x, hx, rfl⟩
  have hclW₁_sub_amb : closure W₁_amb ⊆ tsupport ρ₀ := by
    refine closure_minimal (fun p hp => subset_tsupport ρ₀ ?_) isClosed_closure
    rw [Function.mem_support, hρ₀_one p hp]; exact one_ne_zero
  have hclW₁_comp : IsCompact (closure W₁_amb) :=
    hρ₀_comp.of_isClosed_subset isClosed_closure hclW₁_sub_amb
  have hclW₁_im : closure W₁_amb ⊆ ψ.map '' U.carrier := hclW₁_sub_amb.trans hρ₀_ts
  let Cplus : Set V.carrier := (J_K ∩ Vplus) \ W₁
  let Cminus : Set V.carrier := (J_K ∩ Vminus) \ W₁
  have hCp_cl : IsClosed Cplus := (hJK_closed.inter hVplus_closed).sdiff hW₁_open
  have hCm_cl : IsClosed Cminus := (hJK_closed.inter hVminus_closed).sdiff hW₁_open
  have hC_disj : Disjoint Cplus Cminus := by
    rw [Set.disjoint_left]
    rintro x ⟨⟨hxJ, hxp⟩, hxnot⟩ ⟨⟨-, hxm⟩, -⟩
    exact hxnot (hSK_W₁' ⟨hxJ, hV_inter ▸ ⟨hxp, hxm⟩⟩)
  obtain ⟨Gp, Gm, hGp_open, hGm_open, hCp_Gp, hCm_Gm, hG_disj⟩ :=
    normal_separation hCp_cl hCm_cl hC_disj
  obtain ⟨U₁, H₁, hU₁_open, hH₁_open, hCp_U₁, hGpc_H₁, hU₁H₁_disj⟩ :=
    normal_separation hCp_cl hGp_open.isClosed_compl
      (Set.disjoint_compl_right_iff_subset.2 hCp_Gp)
  obtain ⟨U₀, H₀, hU₀_open, hH₀_open, hCm_U₀, hGmc_H₀, hU₀H₀_disj⟩ :=
    normal_separation hCm_cl hGm_open.isClosed_compl
      (Set.disjoint_compl_right_iff_subset.2 hCm_Gm)
  have hclU₁_Gp : closure U₁ ⊆ Gp := by
    have hsub : U₁ ⊆ H₁ᶜ := Set.disjoint_left.1 hU₁H₁_disj
    have hcl : closure U₁ ⊆ H₁ᶜ := closure_minimal hsub hH₁_open.isClosed_compl
    exact hcl.trans fun x hx => by
      by_contra hnot; exact hx (hGpc_H₁ hnot)
  have hclU₀_Gm : closure U₀ ⊆ Gm := by
    have hsub : U₀ ⊆ H₀ᶜ := Set.disjoint_left.1 hU₀H₀_disj
    have hcl : closure U₀ ⊆ H₀ᶜ := closure_minimal hsub hH₀_open.isClosed_compl
    exact hcl.trans fun x hx => by
      by_contra hnot; exact hx (hGmc_H₀ hnot)
  let O₁ : Set (ℝ × ℝ) := Subtype.val '' (closure U₀)ᶜ
  let O₀ : Set (ℝ × ℝ) := Subtype.val '' (closure U₁)ᶜ
  have hO₁_open : IsOpen O₁ := V.isOpen.isOpenMap_subtypeVal _ isClosed_closure.isOpen_compl
  have hO₀_open : IsOpen O₀ := V.isOpen.isOpenMap_subtypeVal _ isClosed_closure.isOpen_compl
  obtain ⟨h₁, hh₁_supp, hh₁_sm, hh₁_ran⟩ := hO₁_open.exists_contDiff_support_eq (n := (⊤ : ℕ∞))
  obtain ⟨h₀, hh₀_supp, hh₀_sm, hh₀_ran⟩ := hO₀_open.exists_contDiff_support_eq (n := (⊤ : ℕ∞))
  have hsum_pos : ∀ x : V.carrier, 0 < h₁ x.val + h₀ x.val := by
    intro x
    have h1nn : 0 ≤ h₁ x.val := (hh₁_ran ⟨x.val, rfl⟩).1
    have h0nn : 0 ≤ h₀ x.val := (hh₀_ran ⟨x.val, rfl⟩).1
    by_cases hx : x ∈ closure U₀
    · have hxNot : x ∉ closure U₁ := fun h1 =>
        Set.disjoint_left.1 hG_disj (hclU₁_Gp h1) (hclU₀_Gm hx)
      have h0ne : h₀ x.val ≠ 0 := by
        rw [← Function.mem_support, hh₀_supp]
        exact ⟨x, hxNot, rfl⟩
      linarith [lt_of_le_of_ne h0nn h0ne.symm]
    · have h1ne : h₁ x.val ≠ 0 := by
        rw [← Function.mem_support, hh₁_supp]
        exact ⟨x, hx, rfl⟩
      linarith [lt_of_le_of_ne h1nn h1ne.symm]
  let χfn : V.carrier → ℝ := fun x => h₁ x.val / (h₁ x.val + h₀ x.val)
  let oneMinusχfn : V.carrier → ℝ := fun x => h₀ x.val / (h₁ x.val + h₀ x.val)
  have hχ_sm : ContDiffOn ℝ ∞ (extendZero V χfn) V.carrier := by
    have hdiv : ContDiffOn ℝ ∞ (fun p => h₁ p / (h₁ p + h₀ p)) V.carrier :=
      (hh₁_sm.contDiffOn).div (hh₁_sm.contDiffOn.add hh₀_sm.contDiffOn) fun p hp =>
        (hsum_pos ⟨p, hp⟩).ne'
    exact hdiv.congr fun p hp => extendZero_val V χfn ⟨p, hp⟩
  have hone_sm : ContDiffOn ℝ ∞ (extendZero V oneMinusχfn) V.carrier := by
    have hdiv : ContDiffOn ℝ ∞ (fun p => h₀ p / (h₁ p + h₀ p)) V.carrier :=
      (hh₀_sm.contDiffOn).div (hh₁_sm.contDiffOn.add hh₀_sm.contDiffOn) fun p hp =>
        (hsum_pos ⟨p, hp⟩).ne'
    exact hdiv.congr fun p hp => extendZero_val V oneMinusχfn ⟨p, hp⟩
  let χ : (regionGreenSystem V).SmoothFn := ⟨χfn, hχ_sm⟩
  let oneMinusχ : (regionGreenSystem V).SmoothFn := ⟨oneMinusχfn, hone_sm⟩
  have hsum1 : ∀ x : V.carrier, χ.val x + oneMinusχ.val x = 1 := fun x => by
    change h₁ x.val / (h₁ x.val + h₀ x.val) + h₀ x.val / (h₁ x.val + h₀ x.val) = 1
    rw [← add_div, div_self (hsum_pos x).ne']
  have hχ₁ : ∀ x ∈ U₁, χ.val x = 1 := by
    intro x hx
    change h₁ x.val / (h₁ x.val + h₀ x.val) = 1
    have h0 : h₀ x.val = 0 := by
      by_contra hne
      have hmem : x.val ∈ O₀ := hh₀_supp ▸ hne
      obtain ⟨y, hy, hyx⟩ := hmem
      have : y = x := Subtype.ext hyx
      exact hy (this ▸ subset_closure hx)
    have h1pos : 0 < h₁ x.val := by linarith [hsum_pos x]
    rw [h0, add_zero, div_self h1pos.ne']
  have hχ₀ : ∀ x ∈ U₀, χ.val x = 0 := by
    intro x hx
    change h₁ x.val / (h₁ x.val + h₀ x.val) = 0
    have h1 : h₁ x.val = 0 := by
      by_contra hne
      have hmem : x.val ∈ O₁ := hh₁_supp ▸ hne
      obtain ⟨y, hy, hyx⟩ := hmem
      have : y = x := Subtype.ext hyx
      exact hy (this ▸ subset_closure hx)
    rw [h1, zero_div]
  have hW₁_cl_sub : IsCompact (Subtype.val ⁻¹' closure W₁_amb : Set V.carrier) := by
    rw [Topology.IsInducing.subtypeVal.isCompact_iff]
    have him : Subtype.val '' (Subtype.val ⁻¹' closure W₁_amb : Set V.carrier) = closure W₁_amb := by
      ext p
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro hp
        have hpV : p ∈ V.carrier := by
          obtain ⟨u, hu, rfl⟩ := hclW₁_im hp
          exact ψ.mapsTo hu
        exact ⟨⟨p, hpV⟩, hp, rfl⟩
    rw [him]
    exact hclW₁_comp
  have hcomp_φ : HasCompactSupport ((regionGreenSystem V).eval
      ((regionGreenSystem V).mulSmooth χ ((regionGreenSystem V).E_adv f) +
        (regionGreenSystem V).mulSmooth oneMinusχ ((regionGreenSystem V).E_ret f))) := by
    let BigK : Set V.carrier :=
      (causalPast V.toGlobHypSpacetime K ∩ Vplus) ∪
      (causalFuture V.toGlobHypSpacetime K ∩ Vminus) ∪
      (Subtype.val ⁻¹' closure W₁_amb)
    have hBigK : IsCompact BigK := (hK_past_plus.union hK_fut_minus).union hW₁_cl_sub
    refine hBigK.of_isClosed_subset isClosed_closure ?_
    refine closure_minimal (fun x hx => ?_) hBigK.isClosed
    change χ.val x * E_adv f.val x.val + oneMinusχ.val x * E_ret f.val x.val ≠ 0 at hx
    by_cases h1 : χ.val x * E_adv f.val x.val ≠ 0
    · have hχne : χ.val x ≠ 0 := left_ne_zero_of_mul h1
      have hEne : E_adv f.val x.val ≠ 0 := right_ne_zero_of_mul h1
      have hxP : x ∈ causalPast V.toGlobHypSpacetime K :=
        (regionGreenSystem V).tsupport_E_adv f (subset_tsupport _ hEne)
      have hxnotU₀ : x ∉ U₀ := fun hx₀ => hχne (hχ₀ x hx₀)
      have hxpm : x ∈ Vplus ∪ Vminus := hV_union ▸ mem_univ x
      rcases hxpm with hxp | hxm
      · exact Or.inl (Or.inl ⟨hxP, hxp⟩)
      · by_cases hxW₁ : x ∈ W₁
        · exact Or.inr (subset_closure hxW₁)
        · exact (hxnotU₀ (hCm_U₀ ⟨⟨Or.inr hxP, hxm⟩, hxW₁⟩)).elim
    · push Not at h1
      have h2 : oneMinusχ.val x * E_ret f.val x.val ≠ 0 := fun h => hx (by rw [h1, h, add_zero])
      have hone_ne : oneMinusχ.val x ≠ 0 := left_ne_zero_of_mul h2
      have hEne : E_ret f.val x.val ≠ 0 := right_ne_zero_of_mul h2
      have hxF : x ∈ causalFuture V.toGlobHypSpacetime K :=
        (regionGreenSystem V).tsupport_E_ret f (subset_tsupport _ hEne)
      have hxnotU₁ : x ∉ U₁ := fun hx₁ => hone_ne (by linarith [hsum1 x, hχ₁ x hx₁])
      have hxpm : x ∈ Vplus ∪ Vminus := hV_union ▸ mem_univ x
      rcases hxpm with hxp | hxm
      · by_cases hxW₁ : x ∈ W₁
        · exact Or.inr (subset_closure hxW₁)
        · exact (hxnotU₁ (hCp_U₁ ⟨⟨Or.inl hxF, hxp⟩, hxW₁⟩)).elim
      · exact Or.inl (Or.inr ⟨hxF, hxm⟩)
  refine GreenHyperbolicMorphism.TemporalCutoffWitness.ofSmoothCutoff ψ.toGreenMorphism f
    χ oneMinusχ hsum1 hcomp_φ U₁ U₀ hU₁_open hU₀_open hχ₁ hχ₀ ?_
  intro h hzero
  have hts_h : tsupport h.val ⊆ closure W₁_amb := by
    refine closure_minimal (fun p hp => ?_) isClosed_closure
    have hpV : p ∈ V.carrier := test_tsupport h (subset_tsupport _ hp)
    let x : V.carrier := ⟨p, hpV⟩
    have hxnot1 : x ∉ U₁ := fun hx1 => hp (hzero x (Or.inl hx1))
    have hxnot0 : x ∉ U₀ := fun hx0 => hp (hzero x (Or.inr (Or.inl hx0)))
    have hxJ : x ∈ J_K := by
      by_contra hnotJ
      exact hp (hzero x (Or.inr (Or.inr hnotJ)))
    have hxW₁ : x ∈ W₁ := by
      rcases (hV_union ▸ mem_univ x : x ∈ Vplus ∪ Vminus) with hxp | hxm
      · by_contra hnot; exact hxnot1 (hCp_U₁ ⟨⟨hxJ, hxp⟩, hnot⟩)
      · by_contra hnot; exact hxnot0 (hCm_U₀ ⟨⟨hxJ, hxm⟩, hnot⟩)
    exact subset_closure hxW₁
  let gfun : ℝ × ℝ → ℝ := fun u => if u ∈ U.carrier then h.val (ψ.map u) else 0
  have hK_g : IsCompact (Function.invFunOn ψ.map U.carrier '' tsupport h.val) :=
    (test_hasCompactSupport h).image_of_continuousOn
      (ψ.contDiffOn_invFun.continuousOn.mono (hts_h.trans hclW₁_im))
  have hK_gU : Function.invFunOn ψ.map U.carrier '' tsupport h.val ⊆ U.carrier := by
    rintro _ ⟨y, hy, rfl⟩
    exact Function.invFunOn_mem (hclW₁_im (hts_h hy))
  have hts_g : tsupport gfun ⊆ Function.invFunOn ψ.map U.carrier '' tsupport h.val := by
    refine closure_minimal (fun u hu => ?_) hK_g.isClosed
    by_cases huU : u ∈ U.carrier
    · have hne : h.val (ψ.map u) ≠ 0 := by simpa [gfun, huU] using hu
      have hmem : ψ.map u ∈ ψ.map '' U.carrier := ⟨u, huU, rfl⟩
      have hinv : Function.invFunOn ψ.map U.carrier (ψ.map u) = u :=
        ψ.injOn (Function.invFunOn_mem hmem) huU (Function.invFunOn_eq hmem)
      exact ⟨ψ.map u, subset_tsupport _ hne, hinv⟩
    · exact (hu (by simp [gfun, huU])).elim
  have hg_sm : ContDiff ℝ ∞ gfun := by
    rw [contDiff_iff_contDiffAt]
    intro u
    by_cases huU : u ∈ U.carrier
    · have hev : gfun =ᶠ[𝓝 u] fun z => h.val (ψ.map z) := by
        filter_upwards [U.isOpen.mem_nhds huU] with z hz
        simp [gfun, hz]
      exact ((test_contDiff h).contDiffAt.comp u
        (ψ.contDiffOn.contDiffAt (U.isOpen.mem_nhds huU))).congr_of_eventuallyEq hev
    · have huK : u ∉ Function.invFunOn ψ.map U.carrier '' tsupport h.val :=
        fun hm => huU (hK_gU hm)
      refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hK_g.isClosed.isOpen_compl.mem_nhds huK] with z hz
      exact image_eq_zero_of_notMem_tsupport fun hm => hz (hts_g hm)
  refine ⟨mkTest U gfun hg_sm (hK_g.of_isClosed_subset isClosed_closure hts_g)
    (hts_g.trans hK_gU), ?_⟩
  apply Subtype.ext; ext y
  by_cases hy : y ∈ ψ.map '' U.carrier
  · obtain ⟨u, huU, rfl⟩ := hy
    have hmem : ψ.map u ∈ ψ.map '' U.carrier := ⟨u, huU, rfl⟩
    have hinv : Function.invFunOn ψ.map U.carrier (ψ.map u) = u :=
      ψ.injOn (Function.invFunOn_mem hmem) huU (Function.invFunOn_eq hmem)
    change (if ψ.map u ∈ ψ.map '' U.carrier then gfun _ else 0) = h.val (ψ.map u)
    simp only [hmem, ↓reduceIte, hinv, gfun, huU]
  · change (if y ∈ ψ.map '' U.carrier then _ else 0) = h.val y
    simp only [hy, ↓reduceIte]
    exact (image_eq_zero_of_notMem_tsupport fun hm => hy (hclW₁_im (hts_h hm))).symm

def freeScalarTimeSliceEquiv {U V : Minkowski2Region}
    (ψ : Minkowski2IsoMorphism U V)
    (hCauchy : IsCauchyMorphism U.toGlobHypSpacetime V.toGlobHypSpacetime ψ.toLocMorphism) :
    freeScalarWeylCStar U ≃⋆ₐ[ℂ] freeScalarWeylCStar V :=
  StarAlgEquiv.ofBijective (freeScalarPush ψ)
    ⟨freeScalarPush_injective ψ, freeScalar_timeSlice ψ hCauchy⟩

end TimeSlice

section SharpnessAndSymmetries

theorem timeSlice_zero_isCauchySet :
    @IsCauchySet fullPlane.carrier fullPlane.causalOrder {p | p.val.1 = 0} := by
  intro C hC
  have hne_le : ∃ p ∈ C, p.val.1 ≤ 0 := by
    by_contra hnot
    push Not at hnot
    have hpos : ∀ p ∈ C, 0 < p.val.1 := hnot
    rcases C.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
    · have hchain : IsChain (fun a b : fullPlane.carrier => PlanePrecedes a.val b.val)
          ({⟨(0, 0), trivial⟩} : Set fullPlane.carrier) :=
        Set.subsingleton_singleton.isChain
      have hEq : (∅ : Set fullPlane.carrier) = {⟨(0, 0), trivial⟩} :=
        hC.2 hchain (empty_subset _)
      have : (⟨(0, 0), trivial⟩ : fullPlane.carrier) ∈ (∅ : Set fullPlane.carrier) :=
        hEq ▸ mem_singleton _
      exact this
    · let q : fullPlane.carrier := ⟨(-p₀.val.1 - 1, p₀.val.2), trivial⟩
      have hq_prec : ∀ p ∈ C, PlanePrecedes q.val p.val := by
        intro p hp
        rcases eq_or_ne p p₀ with rfl | hne
        · rw [planePrecedes_iff]
          constructor <;> dsimp [q] <;> linarith [hpos p hp]
        · rcases hC.1 hp₀ hp hne.symm with h0p | hp0
          · refine planePrecedes_trans ?_ h0p
            rw [planePrecedes_iff]
            constructor <;> dsimp [q] <;> linarith [hpos p₀ hp₀]
          · have hdiff := (planePrecedes_iff p.val p₀.val).1 hp0
            rw [planePrecedes_iff]
            dsimp [q]
            have h1 := hpos p hp
            constructor <;> linarith [hdiff.1, hdiff.2]
      have hqC : q ∈ C := by
        have hchain : IsChain (fun a b : fullPlane.carrier => PlanePrecedes a.val b.val)
            (insert q C) := by
          intro a ha b hb hab
          rcases ha with rfl | ha <;> rcases hb with rfl | hb
          · exact (hab rfl).elim
          · exact Or.inl (hq_prec b hb)
          · exact Or.inr (hq_prec a ha)
          · exact hC.1 ha hb hab
        rw [hC.2 hchain (subset_insert q C)]
        exact mem_insert q C
      have := hpos q hqC
      dsimp [q] at this
      linarith [hpos p₀ hp₀]
  have hne_ge : ∃ p ∈ C, 0 ≤ p.val.1 := by
    by_contra hnot
    push Not at hnot
    have hneg : ∀ p ∈ C, p.val.1 < 0 := hnot
    obtain ⟨p₀, hp₀, -⟩ := hne_le
    let q : fullPlane.carrier := ⟨(-p₀.val.1 + 1, p₀.val.2), trivial⟩
    have hq_prec : ∀ p ∈ C, PlanePrecedes p.val q.val := by
      intro p hp
      rcases eq_or_ne p p₀ with rfl | hne
      · rw [planePrecedes_iff]
        constructor <;> dsimp [q] <;> linarith [hneg p hp]
      · rcases hC.1 hp hp₀ hne with hp0 | h0p
        · refine planePrecedes_trans hp0 ?_
          rw [planePrecedes_iff]
          constructor <;> dsimp [q] <;> linarith [hneg p₀ hp₀]
        · have hdiff := (planePrecedes_iff p₀.val p.val).1 h0p
          rw [planePrecedes_iff]
          dsimp [q]
          have h1 := hneg p hp
          constructor <;> linarith [hdiff.1, hdiff.2]
    have hqC : q ∈ C := by
      have hchain : IsChain (fun a b : fullPlane.carrier => PlanePrecedes a.val b.val)
          (insert q C) := by
        intro a ha b hb hab
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact (hab rfl).elim
        · exact Or.inr (hq_prec b hb)
        · exact Or.inl (hq_prec a ha)
        · exact hC.1 ha hb hab
      rw [hC.2 hchain (subset_insert q C)]
      exact mem_insert q C
    have := hneg q hqC
    dsimp [q] at this
    linarith [hneg p₀ hp₀]
  by_cases hex0 : ∃ p ∈ C, p.val.1 = 0
  · obtain ⟨qstar, hqC, hqt0⟩ := hex0
    refine ⟨qstar, ⟨hqC, hqt0⟩, ?_⟩
    rintro p ⟨hpC, hpt0⟩
    by_contra hne
    rcases hC.1 hpC hqC hne with h1 | h1
    · have hsq := h1.2
      rw [hpt0, hqt0, sub_self] at hsq
      have hxeq : qstar.val.2 = p.val.2 :=
        sub_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm (by nlinarith) (sq_nonneg _)))
      exact hne (Subtype.ext (Prod.ext (hpt0.trans hqt0.symm) hxeq.symm))
    · have hsq := h1.2
      rw [hpt0, hqt0, sub_self] at hsq
      have hxeq : p.val.2 = qstar.val.2 :=
        sub_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm (by nlinarith) (sq_nonneg _)))
      exact hne (Subtype.ext (Prod.ext (hpt0.trans hqt0.symm) hxeq))
  · push Not at hex0
    obtain ⟨pL, hpLC, hpLt⟩ := hne_le
    obtain ⟨pR, hpRC, hpRt⟩ := hne_ge
    have hpRpos : 0 < pR.val.1 := lt_of_le_of_ne hpRt (Ne.symm (hex0 pR hpRC))
    let U : Set ℝ := {u | ∃ p ∈ C, p.val.1 ≤ 0 ∧ (toNull p.val).1 = u}
    let Vset : Set ℝ := {v | ∃ p ∈ C, p.val.1 ≤ 0 ∧ (toNull p.val).2 = v}
    let Uhi : Set ℝ := {u | ∃ p ∈ C, 0 < p.val.1 ∧ (toNull p.val).1 = u}
    let Vhi : Set ℝ := {v | ∃ p ∈ C, 0 < p.val.1 ∧ (toNull p.val).2 = v}
    have hU_ne : U.Nonempty := ⟨(toNull pL.val).1, pL, hpLC, hpLt, rfl⟩
    have hV_ne : Vset.Nonempty := ⟨(toNull pL.val).2, pL, hpLC, hpLt, rfl⟩
    have hUhi_ne : Uhi.Nonempty := ⟨(toNull pR.val).1, pR, hpRC, hpRpos, rfl⟩
    have hVhi_ne : Vhi.Nonempty := ⟨(toNull pR.val).2, pR, hpRC, hpRpos, rfl⟩
    have hle_cross : ∀ p ∈ C, p.val.1 ≤ 0 → ∀ q ∈ C, 0 < q.val.1 → PlanePrecedes p.val q.val := by
      intro p hp hpt q hq hqt
      have hne : p ≠ q := fun h => by rw [h] at hpt; linarith
      rcases hC.1 hp hq hne with h1 | h1
      · exact h1
      · linarith [h1.1]
    have hU_bdd : BddAbove U := ⟨(toNull pR.val).1, by
      rintro _ ⟨p, hp, hpt, rfl⟩; exact (null_le_of_precedes (hle_cross p hp hpt pR hpRC hpRpos)).1⟩
    have hV_bdd : BddAbove Vset := ⟨(toNull pR.val).2, by
      rintro _ ⟨p, hp, hpt, rfl⟩; exact (null_le_of_precedes (hle_cross p hp hpt pR hpRC hpRpos)).2⟩
    have hUhi_bdd : BddBelow Uhi := ⟨(toNull pL.val).1, by
      rintro _ ⟨q, hq, hqt, rfl⟩; exact (null_le_of_precedes (hle_cross pL hpLC hpLt q hq hqt)).1⟩
    have hVhi_bdd : BddBelow Vhi := ⟨(toNull pL.val).2, by
      rintro _ ⟨q, hq, hqt, rfl⟩; exact (null_le_of_precedes (hle_cross pL hpLC hpLt q hq hqt)).2⟩
    let ustar := sSup U
    let vstar := sSup Vset
    let uinf := sInf Uhi
    let vinf := sInf Vhi
    have hsum_le : ustar + vstar ≤ 0 := by
      by_contra hgt
      push Not at hgt
      set δ := (ustar + vstar) / 4
      have hδeq : δ = (ustar + vstar) / 4 := rfl
      have hδ : 0 < δ := by linarith
      obtain ⟨_, ⟨p₁, hp₁C, hp₁t, rfl⟩, hu₁⟩ :=
        exists_lt_of_lt_csSup hU_ne (show ustar - δ < ustar by linarith)
      obtain ⟨_, ⟨p₂, hp₂C, hp₂t, rfl⟩, hv₂⟩ :=
        exists_lt_of_lt_csSup hV_ne (show vstar - δ < vstar by linarith)
      have hcomp : PlanePrecedes p₁.val p₂.val ∨ PlanePrecedes p₂.val p₁.val := by
        rcases eq_or_ne p₁ p₂ with rfl | hne
        · exact Or.inl (planePrecedes_refl _)
        · exact hC.1 hp₁C hp₂C hne
      rcases hcomp with h12 | h21
      · have h1 := (null_le_of_precedes h12).1
        have hs : (toNull p₂.val).1 + (toNull p₂.val).2 = 2 * p₂.val.1 := by simp; ring
        linarith
      · have h2 := (null_le_of_precedes h21).2
        have hs : (toNull p₁.val).1 + (toNull p₁.val).2 = 2 * p₁.val.1 := by simp; ring
        linarith
    have hsum_ge : 0 ≤ uinf + vinf := by
      by_contra hlt
      push Not at hlt
      set δ := -(uinf + vinf) / 4
      have hδeq : δ = -(uinf + vinf) / 4 := rfl
      have hδ : 0 < δ := by linarith
      obtain ⟨_, ⟨p₁, hp₁C, hp₁t, rfl⟩, hu₁⟩ :=
        exists_lt_of_csInf_lt hUhi_ne (show uinf < uinf + δ by linarith)
      obtain ⟨_, ⟨p₂, hp₂C, hp₂t, rfl⟩, hv₂⟩ :=
        exists_lt_of_csInf_lt hVhi_ne (show vinf < vinf + δ by linarith)
      have hcomp : PlanePrecedes p₁.val p₂.val ∨ PlanePrecedes p₂.val p₁.val := by
        rcases eq_or_ne p₁ p₂ with rfl | hne
        · exact Or.inl (planePrecedes_refl _)
        · exact hC.1 hp₁C hp₂C hne
      rcases hcomp with h12 | h21
      · have h2 := (null_le_of_precedes h12).2
        have hs : (toNull p₁.val).1 + (toNull p₁.val).2 = 2 * p₁.val.1 := by simp; ring
        linarith
      · have h1 := (null_le_of_precedes h21).1
        have hs : (toNull p₂.val).1 + (toNull p₂.val).2 = 2 * p₂.val.1 := by simp; ring
        linarith
    have hu_le_uinf : ustar ≤ uinf := by
      refine csSup_le hU_ne ?_
      rintro _ ⟨p, hp, hpt, rfl⟩
      refine le_csInf hUhi_ne ?_
      rintro _ ⟨q, hq, hqt, rfl⟩
      exact (null_le_of_precedes (hle_cross p hp hpt q hq hqt)).1
    have hv_le_vinf : vstar ≤ vinf := by
      refine csSup_le hV_ne ?_
      rintro _ ⟨p, hp, hpt, rfl⟩
      refine le_csInf hVhi_ne ?_
      rintro _ ⟨q, hq, hqt, rfl⟩
      exact (null_le_of_precedes (hle_cross p hp hpt q hq hqt)).2
    let xstar : ℝ := max ustar (-vinf)
    let qstar : fullPlane.carrier := ⟨(0, xstar), trivial⟩
    have hqstar_null : toNull qstar.val = (xstar, -xstar) := by
      simp [qstar, toNull_apply]
    have hq_comp : ∀ p ∈ C, PlanePrecedes p.val qstar.val ∨ PlanePrecedes qstar.val p.val := by
      intro p hp
      by_cases hpt : p.val.1 ≤ 0
      · left
        rw [planePrecedes_iff_null, hqstar_null]
        have h1 : (toNull p.val).1 ≤ ustar := le_csSup hU_bdd ⟨p, hp, hpt, rfl⟩
        have h2 : (toNull p.val).2 ≤ vstar := le_csSup hV_bdd ⟨p, hp, hpt, rfl⟩
        have hx1 : ustar ≤ xstar := le_max_left _ _
        have hx2 : xstar ≤ -vstar := max_le (by linarith) (by linarith)
        exact ⟨h1.trans hx1, by linarith⟩
      · push Not at hpt
        right
        rw [planePrecedes_iff_null, hqstar_null]
        have h1 : uinf ≤ (toNull p.val).1 := csInf_le hUhi_bdd ⟨p, hp, hpt, rfl⟩
        have h2 : vinf ≤ (toNull p.val).2 := csInf_le hVhi_bdd ⟨p, hp, hpt, rfl⟩
        have hx1 : xstar ≤ uinf := max_le hu_le_uinf (by linarith)
        have hx2 : -vinf ≤ xstar := le_max_right _ _
        exact ⟨hx1.trans h1, by linarith⟩
    have hqC : qstar ∈ C := by
      have hchain : IsChain (fun a b : fullPlane.carrier => PlanePrecedes a.val b.val)
          (insert qstar C) := by
        intro a ha b hb hab
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact (hab rfl).elim
        · exact (hq_comp b hb).symm
        · exact hq_comp a ha
        · exact hC.1 ha hb hab
      rw [hC.2 hchain (subset_insert qstar C)]
      exact mem_insert qstar C
    exact (hex0 qstar hqC rfl).elim

theorem timeSlabUnit_isCauchy :
    IsCauchyMorphism timeSlabUnit.toGlobHypSpacetime fullPlane.toGlobHypSpacetime
      (regionIncl (U := timeSlabUnit) (V := fullPlane) (subset_univ _)).toLocMorphism := by
  refine ⟨{p : fullPlane.carrier | p.val.1 = 0}, ?_, timeSlice_zero_isCauchySet⟩
  intro p hp
  refine ⟨⟨p.val, ⟨by rw [hp]; norm_num, by rw [hp]; norm_num⟩⟩, Subtype.ext rfl⟩

theorem timeSlabUnit_surjective :
    Function.Surjective
      (freeScalarPush (regionIncl (U := timeSlabUnit) (V := fullPlane) (subset_univ _))) :=
  freeScalar_timeSlice _ timeSlabUnit_isCauchy

theorem spacelikeDiamonds_separated :
    SpacelikeSeparated unitDiamond.toGlobHypSpacetime rightDiamond.toGlobHypSpacetime
      fullPlane.toGlobHypSpacetime
      (regionIncl (U := unitDiamond) (V := fullPlane) (subset_univ _)).toLocMorphism
      (regionIncl (U := rightDiamond) (V := fullPlane) (subset_univ _)).toLocMorphism := by
  rintro x ⟨u, rfl⟩ y ⟨v, rfl⟩
  have hu1 := (planeChronological_iff (-1, 0) u.val).1 u.property.1
  have hu2 := (planeChronological_iff u.val (1, 0)).1 u.property.2
  have hv1 := (planeChronological_iff (-1, 3) v.val).1 v.property.1
  have hv2 := (planeChronological_iff v.val (1, 3)).1 v.property.2
  change ¬ PlanePrecedes u.val v.val ∧ ¬ PlanePrecedes v.val u.val
  rw [planePrecedes_iff, planePrecedes_iff]
  constructor
  · rintro ⟨_, h2⟩; linarith [hu1.2, hv2.2]
  · rintro ⟨h1, _⟩; linarith [hu2.1, hv1.1]

theorem spacelikeDiamonds_commute (a₁ : freeScalarWeylCStar unitDiamond)
    (a₂ : freeScalarWeylCStar rightDiamond) :
    Commute
      (freeScalarPush (regionIncl (U := unitDiamond) (V := fullPlane) (subset_univ _)) a₁)
      (freeScalarPush (regionIncl (U := rightDiamond) (V := fullPlane) (subset_univ _)) a₂) :=
  freeScalar_einsteinCausality _ _ spacelikeDiamonds_separated a₁ a₂

theorem unitDiamond_not_surjective :
    ¬ Function.Surjective
      (freeScalarPush (regionIncl (U := unitDiamond) (V := fullPlane) (subset_univ _))) := by
  intro hsurj
  have hne : rightDiamond.carrier.Nonempty := by
    refine ⟨(0, 3), (planeChronological_iff (-1, 3) (0, 3)).2 ?_,
      (planeChronological_iff (0, 3) (1, 3)).2 ?_⟩ <;> constructor <;> norm_num
  obtain ⟨a, b, hnc⟩ := freeScalar_noncommutative_of_nonempty rightDiamond hne
  let ιU := regionIncl (U := unitDiamond) (V := fullPlane) (subset_univ _)
  let ιV := regionIncl (U := rightDiamond) (V := fullPlane) (subset_univ _)
  obtain ⟨c, hc⟩ := hsurj (freeScalarPush ιV a)
  have hcomm : Commute (freeScalarPush ιV a) (freeScalarPush ιV b) := by
    rw [← hc]
    exact spacelikeDiamonds_commute c b
  apply hnc
  exact freeScalarPush_injective ιV (by
    rw [map_mul, map_mul]
    exact hcomm.eq)

theorem unitDiamond_not_cauchy :
    ¬ IsCauchyMorphism unitDiamond.toGlobHypSpacetime fullPlane.toGlobHypSpacetime
      (regionIncl (U := unitDiamond) (V := fullPlane) (subset_univ _)).toLocMorphism :=
  fun h => unitDiamond_not_surjective (freeScalar_timeSlice _ h)

structure Minkowski2ConformalEquiv where
  α : ℝ → ℝ
  β : ℝ → ℝ
  α_smooth : ContDiff ℝ ∞ α
  β_smooth : ContDiff ℝ ∞ β
  α_deriv_pos : ∀ u, 0 < deriv α u
  β_deriv_pos : ∀ v, 0 < deriv β v
  α_surj : Function.Surjective α
  β_surj : Function.Surjective β

namespace Minkowski2ConformalEquiv

def mapNull (C : Minkowski2ConformalEquiv) (q : ℝ × ℝ) : ℝ × ℝ := (C.α q.1, C.β q.2)

def map (C : Minkowski2ConformalEquiv) (p : ℝ × ℝ) : ℝ × ℝ := fromNull (C.mapNull (toNull p))

def jac (C : Minkowski2ConformalEquiv) (p : ℝ × ℝ) : ℝ :=
  deriv C.α (toNull p).1 * deriv C.β (toNull p).2

theorem α_strictMono (C : Minkowski2ConformalEquiv) : StrictMono C.α :=
  strictMono_of_deriv_pos C.α_deriv_pos

theorem β_strictMono (C : Minkowski2ConformalEquiv) : StrictMono C.β :=
  strictMono_of_deriv_pos C.β_deriv_pos

theorem jac_pos (C : Minkowski2ConformalEquiv) (p : ℝ × ℝ) : 0 < C.jac p :=
  mul_pos (C.α_deriv_pos _) (C.β_deriv_pos _)

theorem map_smooth (C : Minkowski2ConformalEquiv) : ContDiff ℝ ∞ C.map :=
  fromNull.contDiff.comp
    ((C.α_smooth.comp (contDiff_fst.comp toNull.contDiff)).prodMk
      (C.β_smooth.comp (contDiff_snd.comp toNull.contDiff)))

theorem map_bijective (C : Minkowski2ConformalEquiv) : Function.Bijective C.map := by
  have hN : Function.Bijective C.mapNull :=
    ⟨fun q₁ q₂ h => Prod.ext (C.α_strictMono.injective (congrArg Prod.fst h))
      (C.β_strictMono.injective (congrArg Prod.snd h)),
     fun q => by
       obtain ⟨u, hu⟩ := C.α_surj q.1
       obtain ⟨v, hv⟩ := C.β_surj q.2
       exact ⟨(u, v), Prod.ext hu hv⟩⟩
  exact fromNull.bijective.comp (hN.comp toNull.bijective)

theorem preservesCausalOrder (C : Minkowski2ConformalEquiv) (x y : ℝ × ℝ) :
    PlanePrecedes (C.map x) (C.map y) ↔ PlanePrecedes x y := by
  rw [planePrecedes_iff_null, planePrecedes_iff_null]
  simp only [map, toNull_fromNull, mapNull, C.α_strictMono.le_iff_le, C.β_strictMono.le_iff_le]

theorem det_fderiv_map (C : Minkowski2ConformalEquiv) (p : ℝ × ℝ) :
    (fderiv ℝ C.map p).det = C.jac p := by
  have h1 : HasFDerivAt C.mapNull
      ((ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) (deriv C.α (toNull p).1)).prod
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) (deriv C.β (toNull p).2)))
      (toNull p) := by
    have hα : HasFDerivAt (fun q : ℝ × ℝ => C.α q.1)
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) (deriv C.α (toNull p).1))
        (toNull p) := by
      have hd := (C.α_smooth.differentiable (by simp) (toNull p).1).hasDerivAt.hasFDerivAt
      have heq : (ContinuousLinearMap.toSpanSingleton ℝ (deriv C.α (toNull p).1)).comp
          (ContinuousLinearMap.fst ℝ ℝ ℝ) =
          ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) (deriv C.α (toNull p).1) := by
        ext <;> simp
      rw [← heq]
      exact hd.comp (toNull p) (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    have hβ : HasFDerivAt (fun q : ℝ × ℝ => C.β q.2)
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) (deriv C.β (toNull p).2))
        (toNull p) := by
      have hd := (C.β_smooth.differentiable (by simp) (toNull p).2).hasDerivAt.hasFDerivAt
      have heq : (ContinuousLinearMap.toSpanSingleton ℝ (deriv C.β (toNull p).2)).comp
          (ContinuousLinearMap.snd ℝ ℝ ℝ) =
          ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) (deriv C.β (toNull p).2) := by
        ext <;> simp
      rw [← heq]
      exact hd.comp (toNull p) (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    exact hα.prodMk hβ
  have hcomp : HasFDerivAt C.map
      (fromNull.toContinuousLinearMap.comp
        (((ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) (deriv C.α (toNull p).1)).prod
          (ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) (deriv C.β (toNull p).2))).comp
          toNull.toContinuousLinearMap)) p :=
    fromNull.hasFDerivAt.comp p (h1.comp p toNull.hasFDerivAt)
  rw [hcomp.fderiv, det_comp_prod_real, det_comp_prod_real, det_fromNull, det_toNull, det_prod_real]
  simp [jac]
  ring

theorem box2_comp (C : Minkowski2ConformalEquiv) {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ ∞ u)
    (p : ℝ × ℝ) : box2 (u ∘ C.map) p = C.jac p * box2 u (C.map p) := by
  have hΨ_sm : ContDiff ℝ ∞ C.mapNull :=
    (C.α_smooth.comp contDiff_fst).prodMk (C.β_smooth.comp contDiff_snd)
  have hdiag : ∀ q ∈ toNull '' (Set.univ : Set (ℝ × ℝ)),
      dSecond (fun r => (C.mapNull r).1) q = 0 ∧ dFirst (fun r => (C.mapNull r).2) q = 0 := by
    intro q _
    constructor
    · change dSecond (C.α ∘ Prod.fst) (q.1, q.2) = 0
      rw [dSecond_eq_deriv ((C.α_smooth.comp contDiff_fst).differentiable (by simp) (q.1, q.2))]
      simp
    · change dFirst (C.β ∘ Prod.snd) (q.1, q.2) = 0
      rw [dFirst_eq_deriv ((C.β_smooth.comp contDiff_snd).differentiable (by simp) (q.1, q.2))]
      simp
  have h := box2_comp_of_nullDiag isOpen_univ isOpen_univ
    (fun _ _ => ⟨fromNull _, trivial, toNull_fromNull _⟩)
    hΨ_sm.contDiffOn hdiag hu.contDiffOn (fun _ _ => rfl) (mem_univ p)
  have hdetN : (fderiv ℝ C.mapNull (toNull p)).det = C.jac p := by
    have h1 : HasFDerivAt C.mapNull
        ((ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) (deriv C.α (toNull p).1)).prod
          (ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) (deriv C.β (toNull p).2)))
        (toNull p) := by
      have hα : HasFDerivAt (fun q : ℝ × ℝ => C.α q.1)
          (ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) (deriv C.α (toNull p).1))
          (toNull p) := by
        have hd := (C.α_smooth.differentiable (by simp) (toNull p).1).hasDerivAt.hasFDerivAt
        have heq : (ContinuousLinearMap.toSpanSingleton ℝ (deriv C.α (toNull p).1)).comp
            (ContinuousLinearMap.fst ℝ ℝ ℝ) =
            ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) (deriv C.α (toNull p).1) := by
          ext <;> simp
        rw [← heq]
        exact hd.comp (toNull p) (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
      have hβ : HasFDerivAt (fun q : ℝ × ℝ => C.β q.2)
          (ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) (deriv C.β (toNull p).2))
          (toNull p) := by
        have hd := (C.β_smooth.differentiable (by simp) (toNull p).2).hasDerivAt.hasFDerivAt
        have heq : (ContinuousLinearMap.toSpanSingleton ℝ (deriv C.β (toNull p).2)).comp
            (ContinuousLinearMap.snd ℝ ℝ ℝ) =
            ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) (deriv C.β (toNull p).2) := by
          ext <;> simp
        rw [← heq]
        exact hd.comp (toNull p) (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
      exact hα.prodMk hβ
    rw [h1.fderiv, det_prod_real]
    simp [jac]
  rw [hdetN] at h
  exact h

def symm (C : Minkowski2ConformalEquiv) : Minkowski2ConformalEquiv where
  α := Function.surjInv C.α_surj
  β := Function.surjInv C.β_surj
  α_smooth := by
    rw [contDiff_iff_contDiffAt]
    intro y
    obtain ⟨x, rfl⟩ := C.α_surj y
    have hcd := C.α_smooth.contDiffAt (x := x)
    have hd := (hcd.differentiableAt (by simp)).hasDerivAt
    let f' : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ
      (Units.mk0 (deriv C.α x) (C.α_deriv_pos x).ne')
    have hf' : HasFDerivAt C.α (f' : ℝ →L[ℝ] ℝ) x := by
      convert hd.hasFDerivAt using 1
      ext; simp [f', ContinuousLinearEquiv.unitsEquivAut]
    have hstr := hcd.hasStrictFDerivAt hf' (by simp)
    have hev : Function.surjInv C.α_surj =ᶠ[𝓝 (C.α x)] hcd.localInverse hf' (by simp) :=
      hstr.localInverse_unique (Eventually.of_forall fun z =>
        C.α_strictMono.injective (Function.surjInv_eq C.α_surj (C.α z)))
    exact (hcd.to_localInverse hf' (by simp)).congr_of_eventuallyEq hev
  β_smooth := by
    rw [contDiff_iff_contDiffAt]
    intro y
    obtain ⟨x, rfl⟩ := C.β_surj y
    have hcd := C.β_smooth.contDiffAt (x := x)
    have hd := (hcd.differentiableAt (by simp)).hasDerivAt
    let f' : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ
      (Units.mk0 (deriv C.β x) (C.β_deriv_pos x).ne')
    have hf' : HasFDerivAt C.β (f' : ℝ →L[ℝ] ℝ) x := by
      convert hd.hasFDerivAt using 1
      ext; simp [f', ContinuousLinearEquiv.unitsEquivAut]
    have hstr := hcd.hasStrictFDerivAt hf' (by simp)
    have hev : Function.surjInv C.β_surj =ᶠ[𝓝 (C.β x)] hcd.localInverse hf' (by simp) :=
      hstr.localInverse_unique (Eventually.of_forall fun z =>
        C.β_strictMono.injective (Function.surjInv_eq C.β_surj (C.β z)))
    exact (hcd.to_localInverse hf' (by simp)).congr_of_eventuallyEq hev
  α_deriv_pos y := by
    obtain ⟨x, rfl⟩ := C.α_surj y
    have hinv_sm : ContDiff ℝ ∞ (Function.surjInv C.α_surj) := by
      rw [contDiff_iff_contDiffAt]
      intro z
      obtain ⟨w, rfl⟩ := C.α_surj z
      have hcd := C.α_smooth.contDiffAt (x := w)
      have hd := (hcd.differentiableAt (by simp)).hasDerivAt
      let f' : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ
        (Units.mk0 (deriv C.α w) (C.α_deriv_pos w).ne')
      have hf' : HasFDerivAt C.α (f' : ℝ →L[ℝ] ℝ) w := by
        convert hd.hasFDerivAt using 1
        ext; simp [f', ContinuousLinearEquiv.unitsEquivAut]
      have hstr := hcd.hasStrictFDerivAt hf' (by simp)
      have hev : Function.surjInv C.α_surj =ᶠ[𝓝 (C.α w)] hcd.localInverse hf' (by simp) :=
        hstr.localInverse_unique (Eventually.of_forall fun r =>
          C.α_strictMono.injective (Function.surjInv_eq C.α_surj (C.α r)))
      exact (hcd.to_localInverse hf' (by simp)).congr_of_eventuallyEq hev
    have hcomp : (Function.surjInv C.α_surj) ∘ C.α = _root_.id :=
      funext fun z => C.α_strictMono.injective (Function.surjInv_eq C.α_surj (C.α z))
    have hd := HasDerivAt.comp x (hinv_sm.differentiable (by simp) (C.α x)).hasDerivAt
      (C.α_smooth.differentiable (by simp) x).hasDerivAt
    rw [hcomp] at hd
    have hmul : deriv (Function.surjInv C.α_surj) (C.α x) * deriv C.α x = 1 :=
      hd.unique (hasDerivAt_id x)
    nlinarith [C.α_deriv_pos x]
  β_deriv_pos y := by
    obtain ⟨x, rfl⟩ := C.β_surj y
    have hinv_sm : ContDiff ℝ ∞ (Function.surjInv C.β_surj) := by
      rw [contDiff_iff_contDiffAt]
      intro z
      obtain ⟨w, rfl⟩ := C.β_surj z
      have hcd := C.β_smooth.contDiffAt (x := w)
      have hd := (hcd.differentiableAt (by simp)).hasDerivAt
      let f' : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ
        (Units.mk0 (deriv C.β w) (C.β_deriv_pos w).ne')
      have hf' : HasFDerivAt C.β (f' : ℝ →L[ℝ] ℝ) w := by
        convert hd.hasFDerivAt using 1
        ext; simp [f', ContinuousLinearEquiv.unitsEquivAut]
      have hstr := hcd.hasStrictFDerivAt hf' (by simp)
      have hev : Function.surjInv C.β_surj =ᶠ[𝓝 (C.β w)] hcd.localInverse hf' (by simp) :=
        hstr.localInverse_unique (Eventually.of_forall fun r =>
          C.β_strictMono.injective (Function.surjInv_eq C.β_surj (C.β r)))
      exact (hcd.to_localInverse hf' (by simp)).congr_of_eventuallyEq hev
    have hcomp : (Function.surjInv C.β_surj) ∘ C.β = _root_.id :=
      funext fun z => C.β_strictMono.injective (Function.surjInv_eq C.β_surj (C.β z))
    have hd := HasDerivAt.comp x (hinv_sm.differentiable (by simp) (C.β x)).hasDerivAt
      (C.β_smooth.differentiable (by simp) x).hasDerivAt
    rw [hcomp] at hd
    have hmul : deriv (Function.surjInv C.β_surj) (C.β x) * deriv C.β x = 1 :=
      hd.unique (hasDerivAt_id x)
    nlinarith [C.β_deriv_pos x]
  α_surj x := ⟨C.α x, C.α_strictMono.injective (Function.surjInv_eq C.α_surj (C.α x))⟩
  β_surj x := ⟨C.β x, C.β_strictMono.injective (Function.surjInv_eq C.β_surj (C.β x))⟩

theorem symm_map_map (C : Minkowski2ConformalEquiv) (p : ℝ × ℝ) : C.symm.map (C.map p) = p := by
  simp only [map, mapNull, toNull_fromNull, symm]
  have h1 : Function.surjInv C.α_surj (C.α (toNull p).1) = (toNull p).1 :=
    C.α_strictMono.injective (Function.surjInv_eq C.α_surj _)
  have h2 : Function.surjInv C.β_surj (C.β (toNull p).2) = (toNull p).2 :=
    C.β_strictMono.injective (Function.surjInv_eq C.β_surj _)
  rw [h1, h2, Prod.mk.eta, fromNull_toNull]

theorem map_symm_map (C : Minkowski2ConformalEquiv) (p : ℝ × ℝ) : C.map (C.symm.map p) = p := by
  simp only [map, mapNull, toNull_fromNull, symm, Function.surjInv_eq, Prod.mk.eta, fromNull_toNull]

theorem symm_symm_map (C : Minkowski2ConformalEquiv) (p : ℝ × ℝ) :
    C.symm.symm.map p = C.map p :=
  C.symm.map_bijective.1 ((C.symm.map_symm_map p).trans (C.symm_map_map p).symm)

theorem symm_symm_jac (C : Minkowski2ConformalEquiv) (p : ℝ × ℝ) :
    C.symm.symm.jac p = C.jac p := by
  have heq : C.symm.symm.map = C.map := funext C.symm_symm_map
  rw [← C.symm.symm.det_fderiv_map p, ← C.det_fderiv_map p, heq]

def pushTest (C : Minkowski2ConformalEquiv) :
    regionTestSubmodule fullPlane →ₗ[ℝ] regionTestSubmodule fullPlane where
  toFun f :=
    mkTest fullPlane (fun y => f.val (C.symm.map y) * C.symm.jac y)
      (((test_contDiff f).comp C.symm.map_smooth).mul
        (((contDiff_infty_iff_deriv.1 C.symm.α_smooth).2.comp
            (contDiff_fst.comp toNull.contDiff)).mul
          ((contDiff_infty_iff_deriv.1 C.symm.β_smooth).2.comp
            (contDiff_snd.comp toNull.contDiff))))
      (by
        have hcomp : IsCompact (C.map '' tsupport f.val) :=
          (test_hasCompactSupport f).image C.map_smooth.continuous
        refine hcomp.of_isClosed_subset isClosed_closure ?_
        refine closure_minimal (fun y hy => ?_) hcomp.isClosed
        refine ⟨C.symm.map y, subset_tsupport _ (left_ne_zero_of_mul hy), C.map_symm_map y⟩)
      (subset_univ _)
  map_add' f g := by apply Subtype.ext; ext y; simp [mkTest, add_mul]
  map_smul' c f := by apply Subtype.ext; ext y; simp [mkTest]; ring

theorem pushTest_E_ret (C : Minkowski2ConformalEquiv) (f : regionTestSubmodule fullPlane)
    (x : ℝ × ℝ) : E_ret (C.pushTest f).val (C.map x) = E_ret f.val x := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := volume_prod_real_isAddHaarMeasure
  rw [E_ret, E_ret]
  congr 1
  have him : C.map '' {q : ℝ × ℝ | PlanePrecedes q x} = {r : ℝ × ℝ | PlanePrecedes r (C.map x)} := by
    ext r
    constructor
    · rintro ⟨q, hqx, rfl⟩; exact (C.preservesCausalOrder q x).2 hqx
    · intro hr
      refine ⟨C.symm.map r, ?_, C.map_symm_map r⟩
      change PlanePrecedes (C.symm.map r) x
      rw [← C.preservesCausalOrder, C.map_symm_map]
      exact hr
  rw [← him, integral_image_eq_integral_abs_det_fderiv_smul volume (measurableSet_pastCone x)
    (fun q _ => (C.map_smooth.differentiable (by simp) q).hasFDerivAt.hasFDerivWithinAt)
    C.map_bijective.1.injOn]
  refine setIntegral_congr_fun (measurableSet_pastCone x) fun q _ => ?_
  rw [C.det_fderiv_map q, abs_of_pos (C.jac_pos q), smul_eq_mul]
  change C.jac q * (f.val (C.symm.map (C.map q)) * C.symm.jac (C.map q)) = f.val q
  have hjac_inv : C.jac q * C.symm.jac (C.map q) = 1 := by
    have hcomp : C.symm.map ∘ C.map = _root_.id := funext C.symm_map_map
    have hd := HasFDerivAt.comp q
      (C.symm.map_smooth.differentiable (by simp) (C.map q)).hasFDerivAt
      (C.map_smooth.differentiable (by simp) q).hasFDerivAt
    rw [hcomp] at hd
    have hfe := hd.unique (hasFDerivAt_id q)
    have hdet := congrArg ContinuousLinearMap.det hfe
    rw [det_comp_prod_real, C.symm.det_fderiv_map, C.det_fderiv_map, det_prod_real] at hdet
    dsimp at hdet
    linarith
  rw [C.symm_map_map q]
  calc
    C.jac q * (f.val q * C.symm.jac (C.map q))
        = (C.jac q * C.symm.jac (C.map q)) * f.val q := by ring
    _ = f.val q := by rw [hjac_inv, one_mul]

theorem pushTest_E_adv (C : Minkowski2ConformalEquiv) (f : regionTestSubmodule fullPlane)
    (x : ℝ × ℝ) : E_adv (C.pushTest f).val (C.map x) = E_adv f.val x := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := volume_prod_real_isAddHaarMeasure
  rw [E_adv, E_adv]
  congr 1
  have him : C.map '' {q : ℝ × ℝ | PlanePrecedes x q} = {r : ℝ × ℝ | PlanePrecedes (C.map x) r} := by
    ext r
    constructor
    · rintro ⟨q, hxq, rfl⟩; exact (C.preservesCausalOrder x q).2 hxq
    · intro hr
      refine ⟨C.symm.map r, ?_, C.map_symm_map r⟩
      change PlanePrecedes x (C.symm.map r)
      rw [← C.preservesCausalOrder, C.map_symm_map]
      exact hr
  rw [← him, integral_image_eq_integral_abs_det_fderiv_smul volume (measurableSet_futureCone x)
    (fun q _ => (C.map_smooth.differentiable (by simp) q).hasFDerivAt.hasFDerivWithinAt)
    C.map_bijective.1.injOn]
  refine setIntegral_congr_fun (measurableSet_futureCone x) fun q _ => ?_
  rw [C.det_fderiv_map q, abs_of_pos (C.jac_pos q), smul_eq_mul]
  change C.jac q * (f.val (C.symm.map (C.map q)) * C.symm.jac (C.map q)) = f.val q
  have hjac_inv : C.jac q * C.symm.jac (C.map q) = 1 := by
    have hcomp : C.symm.map ∘ C.map = _root_.id := funext C.symm_map_map
    have hd := HasFDerivAt.comp q
      (C.symm.map_smooth.differentiable (by simp) (C.map q)).hasFDerivAt
      (C.map_smooth.differentiable (by simp) q).hasFDerivAt
    rw [hcomp] at hd
    have hfe := hd.unique (hasFDerivAt_id q)
    have hdet := congrArg ContinuousLinearMap.det hfe
    rw [det_comp_prod_real, C.symm.det_fderiv_map, C.det_fderiv_map, det_prod_real] at hdet
    dsimp at hdet
    linarith
  rw [C.symm_map_map q]
  calc
    C.jac q * (f.val q * C.symm.jac (C.map q))
        = (C.jac q * C.symm.jac (C.map q)) * f.val q := by ring
    _ = f.val q := by rw [hjac_inv, one_mul]

theorem pushTest_box2 (C : Minkowski2ConformalEquiv) (f : regionTestSubmodule fullPlane) :
    C.pushTest ((regionGreenSystem fullPlane).PTest f) =
      (regionGreenSystem fullPlane).PTest
        (mkTest fullPlane (f.val ∘ C.symm.map) ((test_contDiff f).comp C.symm.map_smooth)
          (by
            have hcomp : IsCompact (C.map '' tsupport f.val) :=
              (test_hasCompactSupport f).image C.map_smooth.continuous
            refine hcomp.of_isClosed_subset isClosed_closure ?_
            refine closure_minimal (fun y hy => ?_) hcomp.isClosed
            exact ⟨C.symm.map y, subset_tsupport _ hy, C.map_symm_map y⟩)
          (subset_univ _)) := by
  apply Subtype.ext; ext y
  have hP1 : ((regionGreenSystem fullPlane).PTest f).val = box2 f.val := by
    ext p
    have h := congrFun (congrArg Subtype.val ((regionGreenSystem fullPlane).toSmooth_PTest f))
      ⟨p, trivial⟩
    change ((regionGreenSystem fullPlane).PTest f).val p =
      box2 (extendZero fullPlane (fun x => f.val x.val)) p at h
    rw [h]
    exact box2_local isOpen_univ (fun q _ => extendZero_val fullPlane _ ⟨q, trivial⟩) p trivial
  have hP2 : ∀ g : regionTestSubmodule fullPlane,
      ((regionGreenSystem fullPlane).PTest g).val = box2 g.val := by
    intro g; ext p
    have h := congrFun (congrArg Subtype.val ((regionGreenSystem fullPlane).toSmooth_PTest g))
      ⟨p, trivial⟩
    change ((regionGreenSystem fullPlane).PTest g).val p =
      box2 (extendZero fullPlane (fun x => g.val x.val)) p at h
    rw [h]
    exact box2_local isOpen_univ (fun q _ => extendZero_val fullPlane _ ⟨q, trivial⟩) p trivial
  change ((regionGreenSystem fullPlane).PTest f).val (C.symm.map y) * C.symm.jac y = _
  rw [hP1, hP2]
  have hbox := C.symm.box2_comp (test_contDiff f) y
  simpa [mkTest, mul_comm] using hbox.symm

def toSympHom (C : Minkowski2ConformalEquiv) :
    SympHom (freeScalarSymp fullPlane).toPresymplecticSpace
      (freeScalarSymp fullPlane).toPresymplecticSpace where
  toLinearMap :=
    let pushT : (regionGreenSystem fullPlane).TestFn →ₗ[ℝ]
        (regionGreenSystem fullPlane).TestFn := C.pushTest
    Submodule.liftQ (LinearMap.range (regionGreenSystem fullPlane).PTest)
      ((regionGreenSystem fullPlane).phaseMk.comp pushT) (by
        rintro _ ⟨φ, rfl⟩
        change (regionGreenSystem fullPlane).phaseMk
          (pushT ((regionGreenSystem fullPlane).PTest φ)) = 0
        have hbox : pushT ((regionGreenSystem fullPlane).PTest φ) =
            (regionGreenSystem fullPlane).PTest
              (mkTest fullPlane ((φ : regionTestSubmodule fullPlane).val ∘ C.symm.map)
                ((test_contDiff (φ : regionTestSubmodule fullPlane)).comp C.symm.map_smooth)
                (by
                  have hcomp : IsCompact (C.map '' tsupport (φ : regionTestSubmodule fullPlane).val) :=
                    (test_hasCompactSupport (φ : regionTestSubmodule fullPlane)).image
                      C.map_smooth.continuous
                  refine hcomp.of_isClosed_subset isClosed_closure ?_
                  refine closure_minimal (fun y hy => ?_) hcomp.isClosed
                  exact ⟨C.symm.map y, subset_tsupport _ hy, C.map_symm_map y⟩)
                (subset_univ _)) := C.pushTest_box2 φ
        rw [hbox, GreenHyperbolicSystem.phaseMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact ⟨_, rfl⟩)
  map_form x y := by
    let pushT : (regionGreenSystem fullPlane).TestFn →ₗ[ℝ]
        (regionGreenSystem fullPlane).TestFn := C.pushTest
    induction x using Submodule.Quotient.induction_on with
    | _ f =>
      induction y using Submodule.Quotient.induction_on with
      | _ g =>
        change (regionGreenSystem fullPlane).phaseForm
            ((regionGreenSystem fullPlane).phaseMk (pushT f))
            ((regionGreenSystem fullPlane).phaseMk (pushT g)) =
          (regionGreenSystem fullPlane).phaseForm
            ((regionGreenSystem fullPlane).phaseMk f)
            ((regionGreenSystem fullPlane).phaseMk g)
        rw [GreenHyperbolicSystem.phaseForm_mk, GreenHyperbolicSystem.phaseForm_mk]
        have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := volume_prod_real_isAddHaarMeasure
        let fR : regionTestSubmodule fullPlane := f
        let gR : regionTestSubmodule fullPlane := g
        have hLHS : (regionGreenSystem fullPlane).pair (pushT f)
            ((regionGreenSystem fullPlane).E (pushT g)) =
            ∫ y : ℝ × ℝ, (C.pushTest fR).val y *
              (E_ret (C.pushTest gR).val y - E_adv (C.pushTest gR).val y) := by
          change ∫ y, (C.pushTest fR).val y *
            extendZero fullPlane (fun z => E_ret (C.pushTest gR).val z.val -
              E_adv (C.pushTest gR).val z.val) y = _
          congr 1; ext y; rw [extendZero_val fullPlane _ ⟨y, trivial⟩]
        have hRHS : (regionGreenSystem fullPlane).pair f
            ((regionGreenSystem fullPlane).E g) =
            ∫ x : ℝ × ℝ, fR.val x * (E_ret gR.val x - E_adv gR.val x) := by
          change ∫ x, fR.val x *
            extendZero fullPlane (fun z => E_ret gR.val z.val - E_adv gR.val z.val) x = _
          congr 1; ext x; rw [extendZero_val fullPlane _ ⟨x, trivial⟩]
        rw [hLHS, hRHS]
        have him : C.map '' (Set.univ : Set (ℝ × ℝ)) = Set.univ := by
          ext r; exact ⟨fun _ => trivial, fun _ => ⟨C.symm.map r, trivial, C.map_symm_map r⟩⟩
        rw [← setIntegral_univ (f := fun y => (C.pushTest fR).val y *
              (E_ret (C.pushTest gR).val y - E_adv (C.pushTest gR).val y)),
            ← setIntegral_univ (f := fun x => fR.val x * (E_ret gR.val x - E_adv gR.val x))]
        conv_lhs => rw [← him]
        rw [integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
          (fun q _ => (C.map_smooth.differentiable (by simp) q).hasFDerivAt.hasFDerivWithinAt)
          C.map_bijective.1.injOn]
        refine setIntegral_congr_fun MeasurableSet.univ fun x _ => ?_
        rw [C.det_fderiv_map x, abs_of_pos (C.jac_pos x), smul_eq_mul,
          C.pushTest_E_ret gR x, C.pushTest_E_adv gR x]
        change C.jac x * ((fR.val (C.symm.map (C.map x)) * C.symm.jac (C.map x)) *
          (E_ret gR.val x - E_adv gR.val x)) = fR.val x * (E_ret gR.val x - E_adv gR.val x)
        have hjac_inv : C.jac x * C.symm.jac (C.map x) = 1 := by
          have hcomp : C.symm.map ∘ C.map = _root_.id := funext C.symm_map_map
          have hd := HasFDerivAt.comp x
            (C.symm.map_smooth.differentiable (by simp) (C.map x)).hasFDerivAt
            (C.map_smooth.differentiable (by simp) x).hasFDerivAt
          rw [hcomp] at hd
          have hdet := congrArg ContinuousLinearMap.det (hd.unique (hasFDerivAt_id x))
          rw [det_comp_prod_real, C.symm.det_fderiv_map, C.det_fderiv_map, det_prod_real] at hdet
          dsimp at hdet; linarith
        rw [C.symm_map_map x]
        calc
          C.jac x * (fR.val x * C.symm.jac (C.map x) * (E_ret gR.val x - E_adv gR.val x))
              = (C.jac x * C.symm.jac (C.map x)) * (fR.val x * (E_ret gR.val x - E_adv gR.val x)) := by
                ring
          _ = fR.val x * (E_ret gR.val x - E_adv gR.val x) := by rw [hjac_inv, one_mul]

def toSympEquiv (C : Minkowski2ConformalEquiv) :
    SympEquiv (freeScalarSymp fullPlane).toPresymplecticSpace
      (freeScalarSymp fullPlane).toPresymplecticSpace := by
  refine SympEquiv.ofSurjective C.toSympHom ?_
  intro y
  induction y using Submodule.Quotient.induction_on with
  | _ f =>
    let fR : regionTestSubmodule fullPlane := f
    refine ⟨(regionGreenSystem fullPlane).phaseMk (C.symm.pushTest fR), ?_⟩
    change (regionGreenSystem fullPlane).phaseMk (C.pushTest (C.symm.pushTest fR)) =
      (regionGreenSystem fullPlane).phaseMk fR
    congr 1
    apply Subtype.ext; ext x
    change (fR.val (C.symm.symm.map (C.symm.map x)) * C.symm.symm.jac (C.symm.map x)) *
      C.symm.jac x = fR.val x
    rw [C.symm_symm_map, C.symm_symm_jac]
    have hjac_inv : C.jac (C.symm.map x) * C.symm.jac x = 1 := by
      have hcomp : C.map ∘ C.symm.map = _root_.id := funext C.map_symm_map
      have hd := HasFDerivAt.comp x
        (C.map_smooth.differentiable (by simp) (C.symm.map x)).hasFDerivAt
        (C.symm.map_smooth.differentiable (by simp) x).hasFDerivAt
      rw [hcomp] at hd
      have hdet := congrArg ContinuousLinearMap.det (hd.unique (hasFDerivAt_id x))
      rw [det_comp_prod_real, C.det_fderiv_map, C.symm.det_fderiv_map, det_prod_real] at hdet
      dsimp at hdet; linarith
    rw [C.map_symm_map x, mul_assoc, hjac_inv, mul_one]

def toCStarAut (C : Minkowski2ConformalEquiv) :
    freeScalarWeylCStar fullPlane ≃⋆ₐ[ℂ] freeScalarWeylCStar fullPlane :=
  WeylCStar.equiv C.toSympEquiv

end Minkowski2ConformalEquiv

def sinhConformalEquiv : Minkowski2ConformalEquiv where
  α := Real.sinh
  β := _root_.id
  α_smooth := Real.contDiff_sinh
  β_smooth := contDiff_id
  α_deriv_pos u := by rw [Real.deriv_sinh]; exact Real.cosh_pos u
  β_deriv_pos _ := by rw [deriv_id']; exact one_pos
  α_surj := Real.sinh_surjective
  β_surj := Function.surjective_id

theorem sinhConformalEquiv_eq_lightConeEquiv (p : ℝ × ℝ) :
    sinhConformalEquiv.map p = lightConeEquiv Real.sinhOrderIso p := rfl

def sinhConformalAut :
    freeScalarWeylCStar fullPlane ≃⋆ₐ[ℂ] freeScalarWeylCStar fullPlane :=
  sinhConformalEquiv.toCStarAut

end SharpnessAndSymmetries

section SmoothBridgeAndObstruction

private def euc2ToProdSwap : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (ℝ × ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    ({ toFun := fun v => (v 1, v 0)
       invFun := fun p => (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![p.2, p.1]
       map_add' := fun v w => by ext <;> rfl
       map_smul' := fun c v => by ext <;> rfl
       left_inv := fun v => by
         ext i; fin_cases i <;> rfl
       right_inv := fun p => by
         ext <;> rfl } : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] (ℝ × ℝ))

private theorem euc2ToProdSwap_apply (v : EuclideanSpace ℝ (Fin 2)) :
    euc2ToProdSwap v = (v 1, v 0) := rfl

private def euc2ToProdSwapDiffeo :
    EuclideanSpace ℝ (Fin 2) ≃ₘ^∞⟮𝓡 2, 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ) where
  toEquiv := euc2ToProdSwap.toEquiv
  contMDiff_toFun := euc2ToProdSwap.contDiff.contMDiff
  contMDiff_invFun := euc2ToProdSwap.symm.contDiff.contMDiff

private theorem minkowskiMetric2_causalLe_iff (x y : ℝ × ℝ) :
    TauCeti.Manifold.CausalLe TauCeti.Manifold.minkowskiTimeOrientation2 x y ↔
      PlanePrecedes (x.2, x.1) (y.2, y.1) := by
  constructor
  · intro hxy
    have hcone : |y.1 - x.1| ≤ y.2 - x.2 := by
      rcases (TauCeti.Manifold.causalLe_iff _ x y).1 hxy with rfl | ⟨γ, a, b, hγ, rfl, rfl⟩
      · simp
      · refine hγ.induction_on (P := fun u v => |(γ v).1 - (γ u).1| ≤ (γ v).2 - (γ u).2) ?_
          fun u v w _ _ ih₁ ih₂ => (abs_sub_le (γ w).1 (γ v).1 (γ u).1).trans (by linarith)
        intro u v huv hsm hvel
        have hcd : ContDiffOn ℝ ∞ γ (Icc u v) := contMDiffOn_iff_contDiffOn.1 hsm
        have hd1 : ∀ s ∈ Ioo u v, HasDerivAt (fun r => (γ r).1)
            (derivWithin γ (Icc u v) s).1 s := fun s hs => by
          have hd := ((hcd.differentiableOn (by simp) s (Ioo_subset_Icc_self hs)).differentiableAt
            (Icc_mem_nhds hs.1 hs.2)).hasDerivAt
          have hdf := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hd
          rwa [derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)]
        have hd2 : ∀ s ∈ Ioo u v, HasDerivAt (fun r => (γ r).2)
            (derivWithin γ (Icc u v) s).2 s := fun s hs => by
          have hd := ((hcd.differentiableOn (by simp) s (Ioo_subset_Icc_self hs)).differentiableAt
            (Icc_mem_nhds hs.1 hs.2)).hasDerivAt
          have hdf := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hd
          rwa [derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)]
        have hvel_cone : ∀ s ∈ Ioo u v,
            |(derivWithin γ (Icc u v) s).1| ≤ (derivWithin γ (Icc u v) s).2 := fun s hs => by
          obtain ⟨h1, h2⟩ := (TauCeti.Manifold.isFutureCausalVector_iff _ _ _).1
            (hvel s (Ioo_subset_Icc_self hs))
          rw [TauCeti.Manifold.minkowskiMetric2_apply,
            TauCeti.Manifold.curveVelocityWithin_eq_derivWithin] at h1
          rw [TauCeti.Manifold.minkowskiMetric2_apply,
            TauCeti.Manifold.minkowskiTimeOrientation2_apply,
            TauCeti.Manifold.curveVelocityWithin_eq_derivWithin] at h2
          dsimp only at h2
          exact (abs_le_of_sq_le_sq' (by rw [sq_abs]; nlinarith) (by linarith)).2
        have hmono_plus : MonotoneOn (fun r => (γ r).2 - (γ r).1) (Icc u v) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc u v) (hcd.snd.sub hcd.fst).continuousOn ?_ ?_
          · intro s hs; rw [interior_Icc] at hs
            exact ((hd2 s hs).sub (hd1 s hs)).differentiableAt.differentiableWithinAt
          · intro s hs; rw [interior_Icc] at hs
            have hdsub : HasDerivAt (fun r => (γ r).2 - (γ r).1)
                ((derivWithin γ (Icc u v) s).2 - (derivWithin γ (Icc u v) s).1) s :=
              (hd2 s hs).sub (hd1 s hs)
            rw [hdsub.deriv]
            linarith [(abs_le.1 (hvel_cone s hs)).2]
        have hmono_minus : MonotoneOn (fun r => (γ r).2 + (γ r).1) (Icc u v) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc u v) (hcd.snd.add hcd.fst).continuousOn ?_ ?_
          · intro s hs; rw [interior_Icc] at hs
            exact ((hd2 s hs).add (hd1 s hs)).differentiableAt.differentiableWithinAt
          · intro s hs; rw [interior_Icc] at hs
            have hdadd : HasDerivAt (fun r => (γ r).2 + (γ r).1)
                ((derivWithin γ (Icc u v) s).2 + (derivWithin γ (Icc u v) s).1) s :=
              (hd2 s hs).add (hd1 s hs)
            rw [hdadd.deriv]
            linarith [(abs_le.1 (hvel_cone s hs)).1]
        have hm1 := hmono_plus (left_mem_Icc.2 huv.le) (right_mem_Icc.2 huv.le) huv.le
        have hm2 := hmono_minus (left_mem_Icc.2 huv.le) (right_mem_Icc.2 huv.le) huv.le
        dsimp only at hm1 hm2
        exact abs_le.2 ⟨by linarith, by linarith⟩
    rw [planePrecedes_iff]
    have ha := abs_le.1 hcone
    exact ⟨by linarith, by linarith⟩
  · intro hprec
    have hcone : |y.1 - x.1| ≤ y.2 - x.2 := by
      have hp := (planePrecedes_iff (x.2, x.1) (y.2, y.1)).1 hprec
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have ht_nn : 0 ≤ y.2 - x.2 := (abs_nonneg _).trans hcone
    rcases ht_nn.eq_or_lt with hEq | ht_pos
    · have hx_eq : y.1 = x.1 :=
        sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm (by linarith) (abs_nonneg _)))
      have hy_eq : y = x := Prod.ext hx_eq (by linarith)
      rw [hy_eq]; exact .refl _ _
    · refine (TauCeti.Manifold.causalLe_iff _ x y).2 (Or.inr ⟨fun s => x + s • (y - x), 0, 1,
        .of_contMDiffOn zero_lt_one
          (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff.contMDiffOn
          fun s hs => ?_, by simp, by simp⟩)
      have hd : HasDerivWithinAt (fun r : ℝ => x + r • (y - x)) (y - x) (Icc 0 1) s := by
        simpa only [one_smul, id_eq] using
          (((hasDerivAt_id s).smul_const (y - x)).const_add x).hasDerivWithinAt
      rw [TauCeti.Manifold.isFutureCausalVector_iff, TauCeti.Manifold.minkowskiMetric2_apply,
        TauCeti.Manifold.minkowskiMetric2_apply, TauCeti.Manifold.minkowskiTimeOrientation2_apply,
        TauCeti.Manifold.curveVelocityWithin_eq_derivWithin,
        hd.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)]
      have hsq : (y.1 - x.1) ^ 2 ≤ (y.2 - x.2) ^ 2 := by
        have h1 := pow_le_pow_left₀ (abs_nonneg (y.1 - x.1)) hcone 2
        rwa [sq_abs] at h1
      exact ⟨by dsimp only [Prod.fst_sub, Prod.snd_sub]; nlinarith,
        by dsimp only [Prod.fst_sub, Prod.snd_sub]; linarith⟩

private theorem minkowskiMetric2_isGloballyHyperbolic :
    TauCeti.Manifold.IsGloballyHyperbolic 1
      (TauCeti.Manifold.minkowskiMetric2 :
        TauCeti.Manifold.ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ)) (M := ℝ × ℝ))
      TauCeti.Manifold.minkowskiTimeOrientation2 := by
  have hlip := Lorentzian.minkowski2_isLipGloballyHyperbolic
  have hlor : TauCeti.Manifold.IsLorentzianMetric 1 TauCeti.Manifold.minkowskiMetric2 := hlip.1
  have hcaus : TauCeti.Manifold.IsCausalSpacetime TauCeti.Manifold.minkowskiTimeOrientation2 :=
    hlip.2.1.isCausalSpacetime
  refine (TauCeti.Manifold.isGloballyHyperbolic_iff 1
    TauCeti.Manifold.minkowskiMetric2 TauCeti.Manifold.minkowskiTimeOrientation2).2
    ⟨hlor, hcaus, fun p q => ?_⟩
  have hseg_eq : TauCeti.Manifold.causalSegment TauCeti.Manifold.minkowskiTimeOrientation2 p q =
      Prod.swap '' (planeCausalFuture {(p.2, p.1)} ∩ planeCausalPast {(q.2, q.1)}) := by
    ext z
    rw [TauCeti.Manifold.mem_causalSegment_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(z.2, z.1), ⟨⟨(p.2, p.1), mem_singleton _, (minkowskiMetric2_causalLe_iff p z).1 h1⟩,
        ⟨(q.2, q.1), mem_singleton _, (minkowskiMetric2_causalLe_iff z q).1 h2⟩⟩, rfl⟩
    · rintro ⟨w, ⟨⟨_, rfl, h1⟩, ⟨_, rfl, h2⟩⟩, rfl⟩
      exact ⟨(minkowskiMetric2_causalLe_iff p (w.2, w.1)).2 h1,
        (minkowskiMetric2_causalLe_iff (w.2, w.1) q).2 h2⟩
  rw [hseg_eq]
  exact (isCompact_planeCausalInter isCompact_singleton isCompact_singleton).image continuous_swap

def minkowski2SmoothSpacetime : SmoothGlobHypSpacetime.{0} 1 where
  carrier := EuclideanSpace ℝ (Fin 2)
  metric := TauCeti.Manifold.minkowskiMetric2.pullbackDiffeomorph euc2ToProdSwapDiffeo
  timeOrientation := TauCeti.Manifold.minkowskiTimeOrientation2.pullbackDiffeomorph
    euc2ToProdSwapDiffeo
  isGloballyHyperbolic := TauCeti.Manifold.isGloballyHyperbolic_pullbackDiffeomorph
    minkowskiMetric2_isGloballyHyperbolic euc2ToProdSwapDiffeo

theorem minkowski2SmoothSpacetime_metric_apply (x : EuclideanSpace ℝ (Fin 2))
    (v w : TangentSpace (𝓡 2) x) :
    minkowski2SmoothSpacetime.metric x v w =
      mink2Inner ((NormedSpace.fromTangentSpace x v) 0, (NormedSpace.fromTangentSpace x v) 1)
        ((NormedSpace.fromTangentSpace x w) 0, (NormedSpace.fromTangentSpace x w) 1) := by
  change (TauCeti.Manifold.minkowskiMetric2.pullbackDiffeomorph euc2ToProdSwapDiffeo) x v w = _
  rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.pullbackDiffeomorph_apply,
    TauCeti.Manifold.minkowskiMetric2_apply]
  have hmf : ∀ u : TangentSpace (𝓡 2) x,
      (mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ) euc2ToProdSwapDiffeo x u : ℝ × ℝ) =
        euc2ToProdSwap (NormedSpace.fromTangentSpace x u) := fun u => by
    change (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ × ℝ) euc2ToProdSwap x u : ℝ × ℝ) = _
    rw [mfderiv_eq_fderiv, euc2ToProdSwap.fderiv]
    rfl
  rw [hmf v, hmf w, euc2ToProdSwap_apply, euc2ToProdSwap_apply, mink2Inner]
  ring

theorem minkowski2SmoothSpacetime_causalLe_iff (x y : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.Manifold.CausalLe minkowski2SmoothSpacetime.timeOrientation x y ↔
      PlanePrecedes (x 0, x 1) (y 0, y 1) := by
  change TauCeti.Manifold.CausalLe
    (TauCeti.Manifold.minkowskiTimeOrientation2.pullbackDiffeomorph euc2ToProdSwapDiffeo) x y ↔ _
  rw [TauCeti.Manifold.causalLe_pullbackDiffeomorph_iff, minkowskiMetric2_causalLe_iff]
  rfl

theorem exists_nonisometric_plane_locMorphism :
    ∃ f : LocMorphism fullPlane.toGlobHypSpacetime fullPlane.toGlobHypSpacetime,
      ∃ x y : ℝ × ℝ,
        mink2Inner ((f.map ⟨x, trivial⟩).val - (f.map ⟨y, trivial⟩).val)
          ((f.map ⟨x, trivial⟩).val - (f.map ⟨y, trivial⟩).val) ≠
        mink2Inner (x - y) (x - y) := by
  let C := sinhConformalEquiv
  let f : LocMorphism fullPlane.toGlobHypSpacetime fullPlane.toGlobHypSpacetime :=
    { map := fun p => ⟨C.map p.val, trivial⟩
      isOpenEmbedding := by
        have hcont : Continuous (fun p : fullPlane.carrier =>
            (⟨C.map p.val, trivial⟩ : fullPlane.carrier)) :=
          (C.map_smooth.continuous.comp continuous_subtypeVal).subtype_mk _
        have hinv_cont : Continuous (fun p : fullPlane.carrier =>
            (⟨C.symm.map p.val, trivial⟩ : fullPlane.carrier)) :=
          (C.symm.map_smooth.continuous.comp continuous_subtypeVal).subtype_mk _
        let hhomeo : fullPlane.carrier ≃ₜ fullPlane.carrier :=
          { toFun := fun p => ⟨C.map p.val, trivial⟩
            invFun := fun p => ⟨C.symm.map p.val, trivial⟩
            left_inv := fun p => Subtype.ext (C.symm_map_map p.val)
            right_inv := fun p => Subtype.ext (C.map_symm_map p.val)
            continuous_toFun := hcont
            continuous_invFun := hinv_cont }
        exact hhomeo.isOpenEmbedding
      causallyConvex := fun _ _ z _ _ => ⟨⟨C.symm.map z.val, trivial⟩,
        Subtype.ext (C.map_symm_map z.val)⟩
      preservesCausalOrder := fun x y => C.preservesCausalOrder x.val y.val }
  refine ⟨f, (1, 0), (0, 0), ?_⟩
  change mink2Inner (C.map (1, 0) - C.map (0, 0)) (C.map (1, 0) - C.map (0, 0)) ≠
    mink2Inner ((1, 0) - (0, 0)) ((1, 0) - (0, 0))
  have hmap0 : C.map (0, 0) = (0, 0) := by
    simp [C, sinhConformalEquiv, Minkowski2ConformalEquiv.map, Minkowski2ConformalEquiv.mapNull]
  have hmap1 : C.map (1, 0) = ((Real.sinh 1 + 1) / 2, (Real.sinh 1 - 1) / 2) := by
    simp [C, sinhConformalEquiv, Minkowski2ConformalEquiv.map, Minkowski2ConformalEquiv.mapNull]
  rw [hmap0, hmap1]
  simp only [Prod.mk_sub_mk, sub_zero, mink2Inner]
  have hgt : (1 : ℝ) < Real.sinh 1 := by
    have h1 := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
    have h2 : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hexp_gt : (2.5 : ℝ) < Real.exp 1 := by
      have ht := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 4
      simp [Finset.sum_range_succ, Nat.factorial] at ht
      linarith
    have hexp_neg_lt : Real.exp (-1) < 0.5 := by
      have hpos : 0 < Real.exp 1 := Real.exp_pos 1
      nlinarith
    rw [Real.sinh_eq]
    linarith
  nlinarith

end SmoothBridgeAndObstruction

end PhysProof.LCQFT.FreeScalar.Minkowski2

assert_no_sorry PhysProof.LCQFT.FreeScalar.Minkowski2.regionGreenSystem
assert_no_sorry PhysProof.LCQFT.FreeScalar.Minkowski2.Minkowski2IsoMorphism.toGreenMorphism
assert_no_sorry PhysProof.LCQFT.FreeScalar.Minkowski2.freeScalarPush_id
assert_no_sorry PhysProof.LCQFT.FreeScalar.Minkowski2.freeScalarPush_comp
assert_no_sorry PhysProof.LCQFT.FreeScalar.Minkowski2.freeScalar_einsteinCausality
assert_no_sorry PhysProof.LCQFT.FreeScalar.Minkowski2.freeScalar_noncommutative_of_nonempty
assert_no_sorry PhysProof.LCQFT.FreeScalar.Minkowski2.freeScalar_timeSlice
assert_no_sorry PhysProof.LCQFT.FreeScalar.Minkowski2.timeSlabUnit_surjective
assert_no_sorry PhysProof.LCQFT.FreeScalar.Minkowski2.unitDiamond_not_surjective
assert_no_sorry PhysProof.LCQFT.FreeScalar.Minkowski2.sinhConformalAut
assert_no_sorry PhysProof.LCQFT.FreeScalar.Minkowski2.minkowski2SmoothSpacetime
assert_no_sorry PhysProof.LCQFT.FreeScalar.Minkowski2.minkowski2SmoothSpacetime_causalLe_iff
assert_no_sorry PhysProof.LCQFT.FreeScalar.Minkowski2.exists_nonisometric_plane_locMorphism
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.regionGreenSystem
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.Minkowski2IsoMorphism.toGreenMorphism
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.freeScalarPush_id
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.freeScalarPush_comp
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.freeScalarPush_isometry
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.freeScalarPush_injective
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.freeScalar_weyl_mul
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.freeScalar_einsteinCausality
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.freeScalar_noncommutative_of_nonempty
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.freeScalar_timeSlice
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.freeScalarTimeSliceEquiv
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.timeSlabUnit_isCauchy
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.timeSlabUnit_surjective
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.spacelikeDiamonds_separated
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.spacelikeDiamonds_commute
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.unitDiamond_not_surjective
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.unitDiamond_not_cauchy
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.sinhConformalAut
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.minkowski2SmoothSpacetime
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.minkowski2SmoothSpacetime_metric_apply
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.minkowski2SmoothSpacetime_causalLe_iff
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.exists_nonisometric_plane_locMorphism
