import PhysProof.Physics.QFT.LCQFTFreeScalar.ConformalRegion
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Green operators of `□ + V` on open causally convex regions of the flat plane, `V` smooth on the region only. Solvability for globally smooth potentials on the plane is an explicit hypothesis of every result. -/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace PhysProof.LCQFT.FreeScalar.Minkowski2

set_option genSizeOfSpec false in
set_option genInjectivity false in
structure SolveSide where
  J : Set (ℝ × ℝ) → Set (ℝ × ℝ)
  J' : Set (ℝ × ℝ) → Set (ℝ × ℝ)
  D : ℝ × ℝ → Set (ℝ × ℝ)
  compact_inter : ∀ {K₁ K₂ : Set (ℝ × ℝ)}, IsCompact K₁ → IsCompact K₂ → IsCompact (J K₁ ∩ J' K₂)
  closed_J : ∀ {K : Set (ℝ × ℝ)}, IsCompact K → IsClosed (J K)
  mono_J : ∀ {K₁ K₂ : Set (ℝ × ℝ)}, K₁ ⊆ K₂ → J K₁ ⊆ J K₂
  D_open : ∀ q, IsOpen (D q)
  D_sub : ∀ q, D q ⊆ J' {q}
  D_past : ∀ {K : Set (ℝ × ℝ)} {q : ℝ × ℝ}, K ⊆ D q → J' K ⊆ D q
  inter_sub : ∀ (U : Minkowski2Region) {K : Set (ℝ × ℝ)} {q : ℝ × ℝ},
    K ⊆ U.carrier → q ∈ U.carrier → J K ∩ J' {q} ⊆ U.carrier
  D_shrink : ∀ {O : Set (ℝ × ℝ)} {x : ℝ × ℝ}, IsOpen O → x ∈ O → ∃ q ∈ O, x ∈ D q
  D_trans : ∀ {q q₀ : ℝ × ℝ}, q ∈ D q₀ → D q ⊆ D q₀
  solve : ∀ V f : ℝ × ℝ → ℝ, ContDiff ℝ ∞ V → ContDiff ℝ ∞ f → HasCompactSupport f →
    ∃ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ p, box2 φ p + V p * φ p = f p) ∧
      tsupport φ ⊆ J (tsupport f)
  solve' : ∀ V f : ℝ × ℝ → ℝ, ContDiff ℝ ∞ V → ContDiff ℝ ∞ f → HasCompactSupport f →
    ∃ φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ p, box2 φ p + V p * φ p = f p) ∧
      tsupport φ ⊆ J' (tsupport f)

theorem isOpen_chronologicalPast (q : ℝ × ℝ) : IsOpen {x : ℝ × ℝ | PlaneChronological x q} := by
  simp only [planeChronological_iff]
  exact (isOpen_lt (continuous_fst.add continuous_snd) continuous_const).inter
    (isOpen_lt (continuous_fst.sub continuous_snd) continuous_const)

theorem isOpen_chronologicalFuture (q : ℝ × ℝ) : IsOpen {x : ℝ × ℝ | PlaneChronological q x} := by
  simp only [planeChronological_iff]
  exact (isOpen_lt continuous_const (continuous_fst.add continuous_snd)).inter
    (isOpen_lt continuous_const (continuous_fst.sub continuous_snd))

theorem exists_time_shift_mem {O : Set (ℝ × ℝ)} {x : ℝ × ℝ} (hO : IsOpen O) (hx : x ∈ O) :
    ∃ ε : ℝ, 0 < ε ∧ (x.1 + ε, x.2) ∈ O ∧ (x.1 - ε, x.2) ∈ O := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO x hx
  have hr2 : |r / 2| < r := by rw [abs_of_pos (half_pos hr)]; exact half_lt_self hr
  refine ⟨r / 2, half_pos hr, hball ?_, hball ?_⟩
  · rw [Metric.mem_ball, Prod.dist_eq]
    refine max_lt ?_ (by rw [dist_self]; exact hr)
    rw [Real.dist_eq, show x.1 + r / 2 - x.1 = r / 2 by ring]
    exact hr2
  · rw [Metric.mem_ball, Prod.dist_eq]
    refine max_lt ?_ (by rw [dist_self]; exact hr)
    rw [Real.dist_eq, show x.1 - r / 2 - x.1 = -(r / 2) by ring, abs_neg]
    exact hr2

def retardedSide (hret : PotentialSolvableRet) (hadv : PotentialSolvableAdv) : SolveSide where
  J := planeCausalFuture
  J' := planeCausalPast
  D q := {x | PlaneChronological x q}
  compact_inter h₁ h₂ := isCompact_planeCausalInter h₁ h₂
  closed_J h := isClosed_planeCausalFuture h
  mono_J h _ := fun ⟨x, hx, hxz⟩ => ⟨x, h hx, hxz⟩
  D_open := isOpen_chronologicalPast
  D_sub q x hx := by
    have hx' := (planeChronological_iff x q).1 hx
    exact ⟨q, rfl, (planePrecedes_iff x q).2 ⟨hx'.1.le, hx'.2.le⟩⟩
  D_past := by
    rintro K q hK z ⟨y, hy, hzy⟩
    have hy' := (planeChronological_iff y q).1 (hK hy)
    have hzy' := (planePrecedes_iff z y).1 hzy
    exact (planeChronological_iff z q).2 ⟨hzy'.1.trans_lt hy'.1, hzy'.2.trans_lt hy'.2⟩
  inter_sub := by
    rintro U K q hK hq z ⟨⟨x, hx, hxz⟩, ⟨y, rfl, hzy⟩⟩
    exact U.causallyConvex x (hK hx) y hq z hxz hzy
  D_shrink := by
    intro O x hO hx
    obtain ⟨ε, hε, h1, -⟩ := exists_time_shift_mem hO hx
    refine ⟨_, h1, (planeChronological_iff _ _).2 ⟨?_, ?_⟩⟩ <;> dsimp only <;> linarith
  D_trans := by
    intro q q₀ hq x hx
    have hq' := (planeChronological_iff q q₀).1 hq
    have hx' := (planeChronological_iff x q).1 hx
    exact (planeChronological_iff x q₀).2 ⟨hx'.1.trans hq'.1, hx'.2.trans hq'.2⟩
  solve := hret
  solve' := hadv

def advancedSide (hret : PotentialSolvableRet) (hadv : PotentialSolvableAdv) : SolveSide where
  J := planeCausalPast
  J' := planeCausalFuture
  D q := {x | PlaneChronological q x}
  compact_inter h₁ h₂ := by
    rw [inter_comm]
    exact isCompact_planeCausalInter h₂ h₁
  closed_J h := isClosed_planeCausalPast h
  mono_J h _ := fun ⟨x, hx, hxz⟩ => ⟨x, h hx, hxz⟩
  D_open := isOpen_chronologicalFuture
  D_sub q x hx := by
    have hx' := (planeChronological_iff q x).1 hx
    exact ⟨q, rfl, (planePrecedes_iff q x).2 ⟨hx'.1.le, hx'.2.le⟩⟩
  D_past := by
    rintro K q hK z ⟨y, hy, hyz⟩
    have hy' := (planeChronological_iff q y).1 (hK hy)
    have hyz' := (planePrecedes_iff y z).1 hyz
    exact (planeChronological_iff q z).2 ⟨hy'.1.trans_le hyz'.1, hy'.2.trans_le hyz'.2⟩
  inter_sub := by
    rintro U K q hK hq z ⟨⟨x, hx, hzx⟩, ⟨y, rfl, hyz⟩⟩
    exact U.causallyConvex y hq x (hK hx) z hyz hzx
  D_shrink := by
    intro O x hO hx
    obtain ⟨ε, hε, -, h1⟩ := exists_time_shift_mem hO hx
    refine ⟨_, h1, (planeChronological_iff _ _).2 ⟨?_, ?_⟩⟩ <;> dsimp only <;> linarith
  D_trans := by
    intro q q₀ hq x hx
    have hq' := (planeChronological_iff q₀ q).1 hq
    have hx' := (planeChronological_iff q x).1 hx
    exact (planeChronological_iff q₀ x).2 ⟨hq'.1.trans hx'.1, hq'.2.trans hx'.2⟩
  solve := hadv
  solve' := hret

theorem exists_global_potential {U L : Set (ℝ × ℝ)} (hU : IsOpen U) (hL : IsCompact L)
    (hLU : L ⊆ U) {V : ℝ × ℝ → ℝ} (hV : ContDiffOn ℝ ∞ V U) :
    ∃ V₁ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ V₁ ∧ ∀ x ∈ L, V₁ x = V x := by
  obtain ⟨ρ, W, hρ, -, hρU, -, hLW, hρW⟩ :=
    exists_smooth_cutoff_on_compact_subset_open hL hU hLU
  refine ⟨fun y => ρ y * V y, ?_, fun x hx => by dsimp only; rw [hρW x (hLW hx), one_mul]⟩
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ U
  · exact hρ.contDiffAt.mul (hV.contDiffAt (hU.mem_nhds hy))
  · have hnot : y ∉ tsupport ρ := fun h => hy (hρU h)
    refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with z hz
    rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]

theorem SolveSide.eq_zero_on (S : SolveSide) (U : Minkowski2Region) {V : ℝ × ℝ → ℝ}
    (hV : ContDiffOn ℝ ∞ V U.carrier) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hKU : K ⊆ U.carrier) {q : ℝ × ℝ} (hq : q ∈ U.carrier) {u : ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ ∞ u) (hs : ∀ x, u x ≠ 0 → x ∈ S.J K)
    (heq : ∀ x ∈ S.D q, box2 u x + V x * u x = 0) : ∀ x ∈ S.D q, u x = 0 := by
  obtain ⟨V₁, hV₁, hVL⟩ := exists_global_potential U.isOpen
    (S.compact_inter hK isCompact_singleton) (S.inter_sub U hKU hq) hV
  refine eq_zero_of_forall_integral_mul_eq_zero (S.D_open q) hu.continuous.continuousOn ?_
  intro h hh hhc hhD
  obtain ⟨ψ, hψ, hψeq, hψs⟩ := S.solve' V₁ h hV₁ hh hhc
  have hpast : S.J' (tsupport h) ⊆ S.D q := S.D_past hhD
  obtain ⟨ρ, W, hρ, hρc, -, hW, hLW, hρW⟩ := exists_smooth_cutoff_on_compact_subset_open
    (S.compact_inter hK hhc) (S.D_open q) (inter_subset_right.trans hpast)
  let w : ℝ × ℝ → ℝ := fun x => ρ x * u x
  have hw : ContDiff ℝ ∞ w := hρ.mul hu
  have hwc : HasCompactSupport w := hρc.mul_right
  have hwW : ∀ x ∈ W, w x = u x := fun x hx => by
    change ρ x * u x = u x
    rw [hρW x hx, one_mul]
  have hw0 : ∀ x ∈ (S.J K)ᶜ, w x = (0 : ℝ × ℝ → ℝ) x := fun x hx => by
    have hux : u x = 0 := by_contra fun h0 => hx (hs x h0)
    change ρ x * u x = 0
    rw [hux, mul_zero]
  have h1 : ∀ x, h x * u x = w x * box2 ψ x + V₁ x * ψ x * w x := by
    intro x
    by_cases hxW : x ∈ W
    · rw [hwW x hxW, ← hψeq x]
      ring
    · by_cases hux : u x = 0
      · have hwx : w x = 0 := by change ρ x * u x = 0; rw [hux, mul_zero]
        rw [hux, hwx]
        ring
      · have hxψ : x ∉ tsupport ψ := fun hmem => hxW (hLW ⟨hs x hux, hψs hmem⟩)
        have h0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport hxψ
        have hb : box2 ψ x = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm => hxψ (tsupport_box2_subset ψ hm)
        rw [← hψeq x, h0, hb]
        ring
  have h3 : ∀ x, box2 w x * ψ x + V₁ x * ψ x * w x = 0 := by
    intro x
    by_cases h0 : ψ x = 0
    · rw [h0]
      ring
    · have hxP : x ∈ S.J' (tsupport h) := hψs (subset_tsupport ψ h0)
      have hxD : x ∈ S.D q := hpast hxP
      by_cases hxJ : x ∈ S.J K
      · have hxW : x ∈ W := hLW ⟨hxJ, hxP⟩
        have hE := heq x hxD
        rw [box2_local hW hwW x hxW, hwW x hxW, hVL x ⟨hxJ, S.D_sub q hxD⟩]
        linear_combination ψ x * hE
      · have hopen : IsOpen (S.J K)ᶜ := (S.closed_J hK).isOpen_compl
        have hwx : w x = 0 := hw0 x hxJ
        rw [box2_local hopen hw0 x hxJ, box2_zero, hwx]
        simp
  have hi1 : Integrable (fun x => w x * box2 ψ x) volume :=
    (hw.continuous.mul (contDiff_box2 hψ).continuous).integrable_of_hasCompactSupport
      hwc.mul_right
  have hi2 : Integrable (fun x => V₁ x * ψ x * w x) volume :=
    ((hV₁.continuous.mul hψ.continuous).mul hw.continuous).integrable_of_hasCompactSupport
      hwc.mul_left
  have hi3 : Integrable (fun x => box2 w x * ψ x) volume := by
    refine ((contDiff_box2 hw).continuous.mul hψ.continuous).integrable_of_hasCompactSupport ?_
    exact HasCompactSupport.mul_right
      (IsCompact.of_isClosed_subset hwc isClosed_closure (tsupport_box2_subset w))
  calc ∫ x, h x * u x = ∫ x, (w x * box2 ψ x + V₁ x * ψ x * w x) :=
        integral_congr_ae (Eventually.of_forall h1)
    _ = (∫ x, w x * box2 ψ x) + ∫ x, V₁ x * ψ x * w x := integral_add hi1 hi2
    _ = (∫ x, box2 w x * ψ x) + ∫ x, V₁ x * ψ x * w x := by rw [integral_mul_box2 hw hwc hψ]
    _ = ∫ x, (box2 w x * ψ x + V₁ x * ψ x * w x) := (integral_add hi3 hi2).symm
    _ = 0 := by simp only [h3, integral_zero]

def SolveSide.IsLocalSol (S : SolveSide) (V f : ℝ × ℝ → ℝ) (K : Set (ℝ × ℝ)) (q : ℝ × ℝ)
    (φ : ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ (∀ x, φ x ≠ 0 → x ∈ S.J K) ∧ ∀ x ∈ S.D q, box2 φ x + V x * φ x = f x

theorem SolveSide.exists_localSol (S : SolveSide) (U : Minkowski2Region) {V : ℝ × ℝ → ℝ}
    (hV : ContDiffOn ℝ ∞ V U.carrier) (f : regionTestSubmodule U) {q : ℝ × ℝ}
    (hq : q ∈ U.carrier) : ∃ φ, S.IsLocalSol V f.val (tsupport f.val) q φ := by
  obtain ⟨V₁, hV₁, hVL⟩ := exists_global_potential U.isOpen
    (S.compact_inter (test_hasCompactSupport f) isCompact_singleton)
    (S.inter_sub U (test_tsupport f) hq) hV
  obtain ⟨φ, hφ, hφeq, hφs⟩ := S.solve V₁ f.val hV₁ (test_contDiff f) (test_hasCompactSupport f)
  refine ⟨φ, hφ, fun x hx => hφs (subset_tsupport φ hx), fun x hx => ?_⟩
  by_cases h0 : φ x = 0
  · rw [← hφeq x, h0, mul_zero, mul_zero]
  · rw [← hφeq x, hVL x ⟨hφs (subset_tsupport φ h0), S.D_sub q hx⟩]

theorem SolveSide.localSol_eq (S : SolveSide) (U : Minkowski2Region) {V f : ℝ × ℝ → ℝ}
    (hV : ContDiffOn ℝ ∞ V U.carrier) {K₁ K₂ : Set (ℝ × ℝ)} (hK₁ : IsCompact K₁)
    (hK₂ : IsCompact K₂) (hU₁ : K₁ ⊆ U.carrier) (hU₂ : K₂ ⊆ U.carrier) {q₁ q₂ : ℝ × ℝ}
    {φ₁ φ₂ : ℝ × ℝ → ℝ} (h₁ : S.IsLocalSol V f K₁ q₁ φ₁) (h₂ : S.IsLocalSol V f K₂ q₂ φ₂)
    {x : ℝ × ℝ} (hxU : x ∈ U.carrier) (hx₁ : x ∈ S.D q₁) (hx₂ : x ∈ S.D q₂) :
    φ₁ x = φ₂ x := by
  obtain ⟨q, ⟨⟨hqU, hq₁⟩, hq₂⟩, hxq⟩ := S.D_shrink
    ((U.isOpen.inter (S.D_open q₁)).inter (S.D_open q₂)) ⟨⟨hxU, hx₁⟩, hx₂⟩
  have hsm : ContDiff ℝ ∞ ((-1 : ℝ) • φ₂) := h₂.1.const_smul (-1 : ℝ)
  have hbox : box2 (φ₁ + (-1 : ℝ) • φ₂) = box2 φ₁ + (-1 : ℝ) • box2 φ₂ := by
    rw [box2_add h₁.1 hsm, box2_smul (-1) h₂.1]
  have hz := S.eq_zero_on U hV (hK₁.union hK₂) (union_subset hU₁ hU₂) hqU
    (u := φ₁ + (-1 : ℝ) • φ₂) (h₁.1.add hsm)
    (fun y hy => by
      by_cases h0 : φ₁ y = 0
      · refine S.mono_J subset_union_right (h₂.2.1 y fun h0' => hy ?_)
        simp [h0, h0']
      · exact S.mono_J subset_union_left (h₁.2.1 y h0))
    (fun y hy => by
      have e₁ := h₁.2.2 y (S.D_trans hq₁ hy)
      have e₂ := h₂.2.2 y (S.D_trans hq₂ hy)
      rw [hbox]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination e₁ - e₂) x hxq
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hz
  linarith

section SideGreen

variable (S : SolveSide) (U : Minkowski2Region) {V : ℝ × ℝ → ℝ}
  (hV : ContDiffOn ℝ ∞ V U.carrier)

def SolveSide.tip (x : U.carrier) : ℝ × ℝ := (S.D_shrink U.isOpen x.property).choose

theorem SolveSide.tip_mem (x : U.carrier) : S.tip U x ∈ U.carrier :=
  (S.D_shrink U.isOpen x.property).choose_spec.1

theorem SolveSide.mem_tip (x : U.carrier) : x.val ∈ S.D (S.tip U x) :=
  (S.D_shrink U.isOpen x.property).choose_spec.2

def SolveSide.val (f : regionTestSubmodule U) (x : U.carrier) : ℝ :=
  (S.exists_localSol U hV f (S.tip_mem U x)).choose x.val

theorem SolveSide.val_eq (f : regionTestSubmodule U) (x : U.carrier) {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hKU : K ⊆ U.carrier) {q : ℝ × ℝ} {φ : ℝ × ℝ → ℝ}
    (hφ : S.IsLocalSol V f.val K q φ) (hx : x.val ∈ S.D q) : S.val U hV f x = φ x.val :=
  S.localSol_eq U hV (test_hasCompactSupport f) hK (test_tsupport f) hKU
    (S.exists_localSol U hV f (S.tip_mem U x)).choose_spec hφ x.property (S.mem_tip U x) hx

theorem SolveSide.val_local (f : regionTestSubmodule U) (x : U.carrier) :
    ∃ (q : ℝ × ℝ) (φ : ℝ × ℝ → ℝ), x.val ∈ S.D q ∧
      S.IsLocalSol V f.val (tsupport f.val) q φ ∧
      ∀ y ∈ U.carrier ∩ S.D q, extendZero U (S.val U hV f) y = φ y := by
  obtain ⟨φ, hφ⟩ := S.exists_localSol U hV f (S.tip_mem U x)
  refine ⟨S.tip U x, φ, S.mem_tip U x, hφ, fun y hy => ?_⟩
  rw [extendZero_val U (S.val U hV f) ⟨y, hy.1⟩]
  exact S.val_eq U hV f ⟨y, hy.1⟩ (test_hasCompactSupport f) (test_tsupport f) hφ hy.2

theorem SolveSide.val_contDiffOn (f : regionTestSubmodule U) :
    ContDiffOn ℝ ∞ (extendZero U (S.val U hV f)) U.carrier := by
  intro p hp
  obtain ⟨q, φ, hpq, hφ, heq⟩ := S.val_local U hV f ⟨p, hp⟩
  refine (hφ.1.contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [(U.isOpen.inter (S.D_open q)).mem_nhds ⟨hp, hpq⟩] with y hy
  exact heq y hy

theorem SolveSide.val_equation (f : regionTestSubmodule U) (x : U.carrier) :
    box2 (extendZero U (S.val U hV f)) x.val + V x.val * S.val U hV f x = f.val x.val := by
  obtain ⟨q, φ, hxq, hφ, heq⟩ := S.val_local U hV f x
  have h1 := heq x.val ⟨x.property, hxq⟩
  rw [extendZero_val] at h1
  rw [box2_local (U.isOpen.inter (S.D_open q)) heq x.val ⟨x.property, hxq⟩, h1]
  exact hφ.2.2 x.val hxq

theorem SolveSide.val_support (f : regionTestSubmodule U) (x : U.carrier)
    (hx : S.val U hV f x ≠ 0) : x.val ∈ S.J (tsupport f.val) :=
  (S.exists_localSol U hV f (S.tip_mem U x)).choose_spec.2.1 x.val hx

def SolveSide.green : regionTestSubmodule U →ₗ[ℝ] regionSmoothSubmodule U where
  toFun f := ⟨S.val U hV f, S.val_contDiffOn U hV f⟩
  map_add' f g := by
    ext x
    change S.val U hV (f + g) x = S.val U hV f x + S.val U hV g x
    obtain ⟨φ, hφ⟩ := S.exists_localSol U hV f (S.tip_mem U x)
    obtain ⟨ψ, hψ⟩ := S.exists_localSol U hV g (S.tip_mem U x)
    rw [S.val_eq U hV f x (test_hasCompactSupport f) (test_tsupport f) hφ (S.mem_tip U x),
      S.val_eq U hV g x (test_hasCompactSupport g) (test_tsupport g) hψ (S.mem_tip U x)]
    refine S.val_eq U hV (f + g) x (φ := φ + ψ)
      ((test_hasCompactSupport f).union (test_hasCompactSupport g))
      (union_subset (test_tsupport f) (test_tsupport g))
      ⟨hφ.1.add hψ.1, fun y hy => ?_, fun y hy => ?_⟩ (S.mem_tip U x)
    · by_cases h0 : φ y = 0
      · refine S.mono_J subset_union_right (hψ.2.1 y fun h0' => hy ?_)
        rw [Pi.add_apply, h0, h0', add_zero]
      · exact S.mono_J subset_union_left (hφ.2.1 y h0)
    · have e₁ := hφ.2.2 y hy
      have e₂ := hψ.2.2 y hy
      change box2 (φ + ψ) y + V y * (φ y + ψ y) = f.val y + g.val y
      rw [box2_add hφ.1 hψ.1, Pi.add_apply]
      linear_combination e₁ + e₂
  map_smul' c f := by
    ext x
    change S.val U hV (c • f) x = c * S.val U hV f x
    obtain ⟨φ, hφ⟩ := S.exists_localSol U hV f (S.tip_mem U x)
    rw [S.val_eq U hV f x (test_hasCompactSupport f) (test_tsupport f) hφ (S.mem_tip U x)]
    refine S.val_eq U hV (c • f) x (φ := c • φ) (test_hasCompactSupport f) (test_tsupport f)
      ⟨hφ.1.const_smul c, fun y hy => hφ.2.1 y fun h0 => hy ?_, fun y hy => ?_⟩ (S.mem_tip U x)
    · rw [Pi.smul_apply, h0, smul_zero]
    · have e₁ := hφ.2.2 y hy
      change box2 (c • φ) y + V y * (c * φ y) = c * f.val y
      rw [box2_smul c hφ.1, Pi.smul_apply, smul_eq_mul]
      linear_combination c * e₁

theorem SolveSide.green_apply (f : regionTestSubmodule U) (x : U.carrier) :
    (S.green U hV f).val x = S.val U hV f x := rfl

end SideGreen

section System

variable (U : Minkowski2Region) (V : ℝ × ℝ → ℝ) (hV : ContDiffOn ℝ ∞ V U.carrier)

def potentialFn : regionSmoothSubmodule U :=
  ⟨fun x => V x.val, by
    change ContDiffOn ℝ ∞ (extendZero U (fun x => V x.val)) U.carrier
    exact hV.congr fun p hp => extendZero_val U (fun x => V x.val) ⟨p, hp⟩⟩

def regionPotentialP : regionSmoothSubmodule U →ₗ[ℝ] regionSmoothSubmodule U :=
  (regionGreenSystem U).P + (regionGreenSystem U).mulSmooth (potentialFn U V hV)

theorem regionPotentialP_apply (u : regionSmoothSubmodule U) (x : U.carrier) :
    (regionPotentialP U V hV u).val x =
      box2 (extendZero U u.val) x.val + V x.val * u.val x := rfl

theorem mem_tsupport_test (f : regionTestSubmodule U) {p : ℝ × ℝ} (hp : p ∈ tsupport f.val) :
    ∃ y : U.carrier, y.val = p ∧ y ∈ tsupport (fun z : U.carrier => f.val z.val) := by
  rw [← tsupport_restrict_val_eq U f.val (test_tsupport f)] at hp
  obtain ⟨y, hy, hyp⟩ := hp
  exact ⟨y, hyp, hy⟩

theorem greenSystem_pair_potential_symm {M : GlobHypSpacetime.{0}} (G : GreenHyperbolicSystem M)
    (q u : G.SmoothFn) (f g : G.TestFn)
    (hg : G.toSmooth g = G.P (G.toSmooth f) + G.mulSmooth q (G.toSmooth f))
    (hm : G.pair (G.mulTestSmooth f q) u = G.pair f (G.mulSmooth q u)) :
    G.pair f (G.P u + G.mulSmooth q u) = G.pair g u := by
  have hgm : g = G.PTest f + G.mulTestSmooth f q := by
    apply G.toSmooth_injective
    rw [hg, map_add, G.toSmooth_PTest, G.toSmooth_mulTestSmooth]
    congr 1
    apply G.eval_injective
    ext x
    rw [G.eval_mulSmooth, G.eval_mulSmooth, mul_comm]
  rw [hgm, map_add, map_add, LinearMap.add_apply, G.pair_PTest, hm]

theorem regionPotential_pair_symm (f g : regionTestSubmodule U) (u : regionSmoothSubmodule U)
    (hg : (regionGreenSystem U).toSmooth g =
      regionPotentialP U V hV ((regionGreenSystem U).toSmooth f)) :
    (regionGreenSystem U).pair f (regionPotentialP U V hV u) =
      (regionGreenSystem U).pair g u := by
  let G := regionGreenSystem U
  let q : regionSmoothSubmodule U := potentialFn U V hV
  let m : G.TestFn := G.mulTestSmooth f q
  have hm : G.pair m u = G.pair f (G.mulSmooth q u) := by
    have hmv : ∀ x : U.carrier, (show regionTestSubmodule U from m).val x.val =
        f.val x.val * V x.val := fun x =>
      congrFun (congrArg Subtype.val (G.toSmooth_mulTestSmooth f q)) x
    change ∫ p : ℝ × ℝ, (show regionTestSubmodule U from m).val p * extendZero U u.val p =
      ∫ p : ℝ × ℝ, f.val p * extendZero U (fun x => V x.val * u.val x) p
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    dsimp only
    by_cases hp : p ∈ U.carrier
    · rw [hmv ⟨p, hp⟩, extendZero_val U u.val ⟨p, hp⟩,
        extendZero_val U (fun x => V x.val * u.val x) ⟨p, hp⟩, mul_assoc]
    · rw [extendZero_notMem U _ hp, extendZero_notMem U _ hp, mul_zero, mul_zero]
  exact greenSystem_pair_potential_symm G q u f g hg hm

theorem regionPotential_pair_choose (f : regionTestSubmodule U) (u : regionSmoothSubmodule U)
    (h : ∃ g : (regionGreenSystem U).TestFn, (regionGreenSystem U).toSmooth g =
      regionPotentialP U V hV ((regionGreenSystem U).toSmooth f)) :
    (regionGreenSystem U).pair f (regionPotentialP U V hV u) =
      (regionGreenSystem U).pair h.choose u :=
  regionPotential_pair_symm U V hV f h.choose u h.choose_spec

variable (hret : PotentialSolvableRet) (hadv : PotentialSolvableAdv)

def regionPotentialGreenSystem : GreenHyperbolicSystem U.toGlobHypSpacetime :=
  { regionGreenSystem U with
    P := regionPotentialP U V hV
    P_local := by
      intro u v W hW heq x hx
      have h1 := (regionGreenSystem U).P_local hW heq x hx
      have h2 := heq x hx
      change (regionGreenSystem U).eval ((regionGreenSystem U).P u) x +
          V x.val * (regionGreenSystem U).eval u x =
        (regionGreenSystem U).eval ((regionGreenSystem U).P v) x +
          V x.val * (regionGreenSystem U).eval v x
      exact congrArg₂ (· + ·) h1 (congrArg (V x.val * ·) h2)
    E_ret := (retardedSide hret hadv).green U hV
    E_adv := (advancedSide hret hadv).green U hV
    P_E_ret := by
      intro f
      apply Subtype.ext
      funext x
      exact (retardedSide hret hadv).val_equation U hV f x
    P_E_adv := by
      intro f
      apply Subtype.ext
      funext x
      exact (advancedSide hret hadv).val_equation U hV f x
    tsupport_E_ret := by
      intro f
      refine closure_minimal (fun x hx => ?_)
        ((regionGreenSystem U).isClosed_causalFuture ((regionGreenSystem U).hasCompactSupport f))
      obtain ⟨p, hp, hpx⟩ := (retardedSide hret hadv).val_support U hV f x hx
      obtain ⟨y, rfl, hy⟩ := mem_tsupport_test U f hp
      exact ⟨y, hy, hpx⟩
    tsupport_E_adv := by
      intro f
      refine closure_minimal (fun x hx => ?_)
        ((regionGreenSystem U).isClosed_causalPast ((regionGreenSystem U).hasCompactSupport f))
      obtain ⟨p, hp, hpx⟩ := (advancedSide hret hadv).val_support U hV f x hx
      obtain ⟨y, rfl, hy⟩ := mem_tsupport_test U f hp
      exact ⟨y, hy, hpx⟩
    pair_P_symm := by
      intro f u
      exact regionPotential_pair_choose U V hV f u _ }

theorem regionPotentialGreenSystem_P_apply (u : regionSmoothSubmodule U) (x : U.carrier) :
    ((regionPotentialGreenSystem U V hV hret hadv).P u : regionSmoothSubmodule U).val x =
      box2 (extendZero U u.val) x.val + V x.val * u.val x := rfl

theorem regionPotentialGreenSystem_pair_apply (f : regionTestSubmodule U)
    (u : regionSmoothSubmodule U) :
    (regionPotentialGreenSystem U V hV hret hadv).pair f u =
      ∫ p : ℝ × ℝ, f.val p * extendZero U u.val p := rfl

def kleinGordonFlatSystem (m : ℝ) : GreenHyperbolicSystem U.toGlobHypSpacetime :=
  regionPotentialGreenSystem U (fun _ => m ^ 2) contDiffOn_const hret hadv

theorem kleinGordonFlatSystem_P_apply (m : ℝ) (u : regionSmoothSubmodule U) (x : U.carrier) :
    ((kleinGordonFlatSystem U hret hadv m).P u : regionSmoothSubmodule U).val x =
      box2 (extendZero U u.val) x.val + m ^ 2 * u.val x := rfl

end System

end PhysProof.LCQFT.FreeScalar.Minkowski2

assert_no_sorry PhysProof.LCQFT.FreeScalar.Minkowski2.SolveSide.eq_zero_on
assert_no_sorry PhysProof.LCQFT.FreeScalar.Minkowski2.regionPotentialGreenSystem
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.regionPotentialGreenSystem
assert_pure_kernel PhysProof.LCQFT.FreeScalar.Minkowski2.kleinGordonFlatSystem
