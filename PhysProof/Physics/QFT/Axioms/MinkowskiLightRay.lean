import PhysProof.Physics.QFT.Axioms.PoincareGroup
import PhysProof.Physics.QFT.Axioms.MinkowskiCausal
import PhysProof.Util.AssertPureKernel

/-! Light Rays of Minkowski Space from the Causal Order — Two points are lightlike related exactly when the points between them form a chain. So the causal order alone fixes the light rays, and each order isomorphism is a homeomorphism. -/

namespace PhysProof

def IsNullPair {X : Type*} [HasCausalOrder X] (x y : X) : Prop :=
  causallyPrecedes x y ∧ x ≠ y ∧ ∀ z w, causallyPrecedes x z → causallyPrecedes z y →
    causallyPrecedes x w → causallyPrecedes w y → causallyPrecedes z w ∨ causallyPrecedes w z

namespace LCQFT

theorem minkowskiPrecedes_antisymm {x y : MinkowskiSpace} (hxy : MinkowskiPrecedes x y)
    (hyx : MinkowskiPrecedes y x) : x = y := by
  have h0 : x 0 = y 0 := le_antisymm hxy.1 hyx.1
  have h := hxy.2
  rw [lorentzInner_apply] at h
  simp only [Pi.sub_apply, h0, sub_self, mul_zero, neg_zero, zero_add] at h
  have h1 : y 1 - x 1 = 0 := by
    nlinarith [sq_nonneg (y 1 - x 1), sq_nonneg (y 2 - x 2), sq_nonneg (y 3 - x 3)]
  have h2 : y 2 - x 2 = 0 := by
    nlinarith [sq_nonneg (y 1 - x 1), sq_nonneg (y 2 - x 2), sq_nonneg (y 3 - x 3)]
  have h3 : y 3 - x 3 = 0 := by
    nlinarith [sq_nonneg (y 1 - x 1), sq_nonneg (y 2 - x 2), sq_nonneg (y 3 - x 3)]
  funext i
  fin_cases i
  · exact h0
  · exact (sub_eq_zero.1 h1).symm
  · exact (sub_eq_zero.1 h2).symm
  · exact (sub_eq_zero.1 h3).symm

theorem abs_sub_le_of_minkowskiPrecedes {x z : MinkowskiSpace} (h : MinkowskiPrecedes x z)
    (i : Fin 4) : |z i - x i| ≤ z 0 - x 0 := by
  obtain ⟨h0, h1⟩ := h
  rw [lorentzInner_apply] at h1
  simp only [Pi.sub_apply] at h1
  refine abs_le_of_sq_le_sq ?_ (by linarith)
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    nlinarith [sq_nonneg (z 1 - x 1), sq_nonneg (z 2 - x 2), sq_nonneg (z 3 - x 3)]

theorem lt_of_minkowskiPrecedes_of_ne {x y : MinkowskiSpace} (h : MinkowskiPrecedes x y)
    (hne : x ≠ y) : x 0 < y 0 := by
  refine lt_of_le_of_ne h.1 fun h0 => hne (funext fun i => ?_)
  have h1 := abs_sub_le_of_minkowskiPrecedes h i
  rw [h0, sub_self] at h1
  exact (sub_eq_zero.1 (abs_nonpos_iff.1 h1)).symm

theorem null_collinear {x y z : MinkowskiSpace} (hxz : MinkowskiPrecedes x z)
    (hzy : MinkowskiPrecedes z y) (h0 : lorentzInner (y - x) (y - x) = 0) (i : Fin 4) :
    (z 0 - x 0) * (y i - z i) = (y 0 - z 0) * (z i - x i) := by
  obtain ⟨ha0, ha⟩ := hxz
  obtain ⟨hb0, hb⟩ := hzy
  rw [lorentzInner_apply] at ha hb h0
  simp only [Pi.sub_apply] at ha hb h0
  obtain ⟨a0, ea0⟩ : ∃ a, a = z 0 - x 0 := ⟨_, rfl⟩
  obtain ⟨a1, ea1⟩ : ∃ a, a = z 1 - x 1 := ⟨_, rfl⟩
  obtain ⟨a2, ea2⟩ : ∃ a, a = z 2 - x 2 := ⟨_, rfl⟩
  obtain ⟨a3, ea3⟩ : ∃ a, a = z 3 - x 3 := ⟨_, rfl⟩
  obtain ⟨b0, eb0⟩ : ∃ a, a = y 0 - z 0 := ⟨_, rfl⟩
  obtain ⟨b1, eb1⟩ : ∃ a, a = y 1 - z 1 := ⟨_, rfl⟩
  obtain ⟨b2, eb2⟩ : ∃ a, a = y 2 - z 2 := ⟨_, rfl⟩
  obtain ⟨b3, eb3⟩ : ∃ a, a = y 3 - z 3 := ⟨_, rfl⟩
  have e0 : y 0 - x 0 = a0 + b0 := by rw [ea0, eb0]; ring
  have e1 : y 1 - x 1 = a1 + b1 := by rw [ea1, eb1]; ring
  have e2 : y 2 - x 2 = a2 + b2 := by rw [ea2, eb2]; ring
  have e3 : y 3 - x 3 = a3 + b3 := by rw [ea3, eb3]; ring
  rw [e0, e1, e2, e3] at h0
  rw [← ea0, ← ea1, ← ea2, ← ea3] at ha
  rw [← eb0, ← eb1, ← eb2, ← eb3] at hb
  have hA : 0 ≤ a0 := by linarith
  have hB : 0 ≤ b0 := by linarith
  have hdot : a0 * b0 ≤ a1 * b1 + a2 * b2 + a3 * b3 := by nlinarith
  have hsum : (a0 * b1 - b0 * a1) ^ 2 + (a0 * b2 - b0 * a2) ^ 2 + (a0 * b3 - b0 * a3) ^ 2 ≤ 0 := by
    nlinarith [mul_nonneg (sq_nonneg a0) (sub_nonneg.2 hb), mul_nonneg (sq_nonneg b0)
      (sub_nonneg.2 ha), mul_nonneg (mul_nonneg hA hB) (sub_nonneg.2 hdot)]
  have k1 : a0 * b1 - b0 * a1 = 0 := by
    refine pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _))
    linarith [sq_nonneg (a0 * b2 - b0 * a2), sq_nonneg (a0 * b3 - b0 * a3)]
  have k2 : a0 * b2 - b0 * a2 = 0 := by
    refine pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _))
    linarith [sq_nonneg (a0 * b1 - b0 * a1), sq_nonneg (a0 * b3 - b0 * a3)]
  have k3 : a0 * b3 - b0 * a3 = 0 := by
    refine pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _))
    linarith [sq_nonneg (a0 * b1 - b0 * a1), sq_nonneg (a0 * b2 - b0 * a2)]
  fin_cases i
  · change (z 0 - x 0) * (y 0 - z 0) = (y 0 - z 0) * (z 0 - x 0)
    ring
  · change (z 0 - x 0) * (y 1 - z 1) = (y 0 - z 0) * (z 1 - x 1)
    rw [← ea0, ← ea1, ← eb0, ← eb1]; linarith
  · change (z 0 - x 0) * (y 2 - z 2) = (y 0 - z 0) * (z 2 - x 2)
    rw [← ea0, ← ea2, ← eb0, ← eb2]; linarith
  · change (z 0 - x 0) * (y 3 - z 3) = (y 0 - z 0) * (z 3 - x 3)
    rw [← ea0, ← ea3, ← eb0, ← eb3]; linarith

def rayPoint (x y : MinkowskiSpace) (t : ℝ) : MinkowskiSpace := fun i => x i + t * (y i - x i)

theorem rayPoint_zero (x y : MinkowskiSpace) : rayPoint x y 0 = x :=
  funext fun i => by simp [rayPoint]

theorem rayPoint_one (x y : MinkowskiSpace) : rayPoint x y 1 = y :=
  funext fun i => by simp [rayPoint]

theorem continuous_rayPoint (x y : MinkowskiSpace) : Continuous (rayPoint x y) := by
  unfold rayPoint
  fun_prop

theorem lorentzInner_rayPoint (x y : MinkowskiSpace) (s t : ℝ) :
    lorentzInner (rayPoint x y t - rayPoint x y s) (rayPoint x y t - rayPoint x y s) =
      (t - s) ^ 2 * lorentzInner (y - x) (y - x) := by
  rw [lorentzInner_apply, lorentzInner_apply]
  simp only [Pi.sub_apply, rayPoint]
  ring

theorem rayPoint_precedes {x y : MinkowskiSpace} (h : MinkowskiPrecedes x y) {s t : ℝ}
    (hst : s ≤ t) : MinkowskiPrecedes (rayPoint x y s) (rayPoint x y t) := by
  refine ⟨?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right hst (sub_nonneg.2 h.1)
    simp only [rayPoint]
    linarith
  · rw [lorentzInner_rayPoint]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h.2

theorem rayPoint_injective {x y : MinkowskiSpace} (h : MinkowskiPrecedes x y) (hne : x ≠ y) :
    Function.Injective (rayPoint x y) := by
  intro s t hst
  have h0 := lt_of_minkowskiPrecedes_of_ne h hne
  have h1 := congrFun hst 0
  simp only [rayPoint, add_right_inj] at h1
  exact mul_right_cancel₀ (sub_pos.2 h0).ne' h1

theorem exists_rayPoint_of_between {x y z : MinkowskiSpace} (hxz : MinkowskiPrecedes x z)
    (hzy : MinkowskiPrecedes z y) (hne : x ≠ y) (h0 : lorentzInner (y - x) (y - x) = 0) :
    ∃ t, z = rayPoint x y t := by
  have hd := lt_of_minkowskiPrecedes_of_ne (minkowskiPrecedes_trans hxz hzy) hne
  refine ⟨(z 0 - x 0) / (y 0 - x 0), funext fun i => ?_⟩
  have h := null_collinear hxz hzy h0 i
  have hd' : y 0 - x 0 ≠ 0 := (sub_pos.2 hd).ne'
  simp only [rayPoint]
  field_simp
  linarith

theorem isNullPair_of_lorentzInner_eq_zero {x y : MinkowskiSpace} (h : MinkowskiPrecedes x y)
    (hne : x ≠ y) (h0 : lorentzInner (y - x) (y - x) = 0) : IsNullPair x y := by
  refine ⟨h, hne, fun z w hxz hzy hxw hwy => ?_⟩
  obtain ⟨s, rfl⟩ := exists_rayPoint_of_between hxz hzy hne h0
  obtain ⟨t, rfl⟩ := exists_rayPoint_of_between hxw hwy hne h0
  exact (le_total s t).imp (rayPoint_precedes h) (rayPoint_precedes h)

theorem lorentzInner_eq_zero_of_isNullPair {x y : MinkowskiSpace} (h : IsNullPair x y) :
    lorentzInner (y - x) (y - x) = 0 := by
  obtain ⟨hxy, hne, hchain⟩ := h
  have hxy' : MinkowskiPrecedes x y := hxy
  by_contra hI
  have hneg := lt_of_le_of_ne hxy'.2 hI
  have hd := sub_pos.2 (lt_of_minkowskiPrecedes_of_ne hxy' hne)
  have h1 := abs_le.1 (abs_sub_le_of_minkowskiPrecedes hxy' 1)
  rw [lorentzInner_apply] at hneg
  simp only [Pi.sub_apply] at hneg
  obtain ⟨d0, e0⟩ : ∃ a, a = y 0 - x 0 := ⟨_, rfl⟩
  obtain ⟨d1, e1⟩ : ∃ a, a = y 1 - x 1 := ⟨_, rfl⟩
  obtain ⟨d2, e2⟩ : ∃ a, a = y 2 - x 2 := ⟨_, rfl⟩
  obtain ⟨d3, e3⟩ : ∃ a, a = y 3 - x 3 := ⟨_, rfl⟩
  rw [← e0, ← e1, ← e2, ← e3] at hneg
  rw [← e0, ← e1] at h1
  rw [← e0] at hd
  obtain ⟨ε, hε, hε1, hε2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * d0 + ε ^ 2 ≤
      (d0 * d0 - d1 * d1 - d2 * d2 - d3 * d3) / 4 ∧ ε ≤ d0 := by
    refine ⟨(d0 * d0 - d1 * d1 - d2 * d2 - d3 * d3) / (8 * d0), by
      apply div_pos <;> linarith, ?_, ?_⟩
    · have hk : (d0 * d0 - d1 * d1 - d2 * d2 - d3 * d3) / (8 * d0) * d0 =
          (d0 * d0 - d1 * d1 - d2 * d2 - d3 * d3) / 8 := by field_simp
      have hle : (d0 * d0 - d1 * d1 - d2 * d2 - d3 * d3) / (8 * d0) ≤ d0 := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [mul_self_nonneg d1, mul_self_nonneg d2, mul_self_nonneg d3]
      have hpos : 0 < (d0 * d0 - d1 * d1 - d2 * d2 - d3 * d3) / (8 * d0) := by
        apply div_pos <;> linarith
      nlinarith [mul_le_mul_of_nonneg_left hle hpos.le]
    · rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_self_nonneg d1, mul_self_nonneg d2, mul_self_nonneg d3]
  let p : ℝ → MinkowskiSpace := fun s i => (x i + y i) / 2 + if i = 1 then s else 0
  have hp0 : ∀ s, p s 0 = (x 0 + y 0) / 2 := fun s => by simp [p]
  have hp1 : ∀ s, p s 1 = (x 1 + y 1) / 2 + s := fun s => by simp [p]
  have hp2 : ∀ s, p s 2 = (x 2 + y 2) / 2 := fun s => by simp [p]
  have hp3 : ∀ s, p s 3 = (x 3 + y 3) / 2 := fun s => by simp [p]
  have key : ∀ s, |s| = ε → MinkowskiPrecedes x (p s) ∧ MinkowskiPrecedes (p s) y := by
    intro s hs
    have hs2 : s ^ 2 = ε ^ 2 := by rw [← hs, sq_abs]
    have hsd : |s * d1| ≤ ε * d0 := by
      rw [abs_mul, hs]
      exact mul_le_mul_of_nonneg_left (abs_le.2 h1) hε.le
    have hsd' := abs_le.1 hsd
    refine ⟨⟨by rw [hp0]; linarith, ?_⟩, ⟨by rw [hp0]; linarith, ?_⟩⟩
    · rw [lorentzInner_apply]
      simp only [Pi.sub_apply, hp0, hp1, hp2, hp3]
      have : -(((x 0 + y 0) / 2 - x 0) * ((x 0 + y 0) / 2 - x 0)) +
          ((x 1 + y 1) / 2 + s - x 1) * ((x 1 + y 1) / 2 + s - x 1) +
          ((x 2 + y 2) / 2 - x 2) * ((x 2 + y 2) / 2 - x 2) +
          ((x 3 + y 3) / 2 - x 3) * ((x 3 + y 3) / 2 - x 3) =
          -(d0 * d0 - d1 * d1 - d2 * d2 - d3 * d3) / 4 + s * d1 + s ^ 2 := by
        rw [e0, e1, e2, e3]; ring
      rw [this, hs2]
      linarith
    · rw [lorentzInner_apply]
      simp only [Pi.sub_apply, hp0, hp1, hp2, hp3]
      have : -((y 0 - (x 0 + y 0) / 2) * (y 0 - (x 0 + y 0) / 2)) +
          (y 1 - ((x 1 + y 1) / 2 + s)) * (y 1 - ((x 1 + y 1) / 2 + s)) +
          (y 2 - (x 2 + y 2) / 2) * (y 2 - (x 2 + y 2) / 2) +
          (y 3 - (x 3 + y 3) / 2) * (y 3 - (x 3 + y 3) / 2) =
          -(d0 * d0 - d1 * d1 - d2 * d2 - d3 * d3) / 4 - s * d1 + s ^ 2 := by
        rw [e0, e1, e2, e3]; ring
      rw [this, hs2]
      linarith
  obtain ⟨a1, a2⟩ := key ε (abs_of_pos hε)
  obtain ⟨b1, b2⟩ := key (-ε) (by rw [abs_neg, abs_of_pos hε])
  have hcmp : MinkowskiPrecedes (p ε) (p (-ε)) ∨ MinkowskiPrecedes (p (-ε)) (p ε) :=
    hchain _ _ a1 a2 b1 b2
  rcases hcmp with h | h
  · have := abs_sub_le_of_minkowskiPrecedes h 1
    rw [hp0, hp0, hp1, hp1, sub_self] at this
    have := abs_nonpos_iff.1 this
    linarith
  · have := abs_sub_le_of_minkowskiPrecedes h 1
    rw [hp0, hp0, hp1, hp1, sub_self] at this
    have := abs_nonpos_iff.1 this
    linarith

theorem isNullPair_iff {x y : MinkowskiSpace} : IsNullPair x y ↔
    MinkowskiPrecedes x y ∧ x ≠ y ∧ lorentzInner (y - x) (y - x) = 0 :=
  ⟨fun h => ⟨h.1, h.2.1, lorentzInner_eq_zero_of_isNullPair h⟩,
    fun h => isNullPair_of_lorentzInner_eq_zero h.1 h.2.1 h.2.2⟩

theorem isNullPair_rayPoint {x y : MinkowskiSpace} (h : IsNullPair x y) {s t : ℝ} (hst : s < t) :
    IsNullPair (rayPoint x y s) (rayPoint x y t) := by
  obtain ⟨h1, h2, h3⟩ := isNullPair_iff.1 h
  refine isNullPair_iff.2 ⟨rayPoint_precedes h1 hst.le,
    fun he => hst.ne (rayPoint_injective h1 h2 he), ?_⟩
  rw [lorentzInner_rayPoint, h3, mul_zero]

def MinkowskiChronological (x y : MinkowskiSpace) : Prop :=
  x 0 < y 0 ∧ lorentzInner (y - x) (y - x) < 0

theorem minkowskiChronological_iff {x y : MinkowskiSpace} :
    MinkowskiChronological x y ↔ MinkowskiPrecedes x y ∧ x ≠ y ∧ ¬ IsNullPair x y := by
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨⟨h0.le, h1.le⟩, fun h => ?_, fun h => ?_⟩
    · rw [h] at h0
      exact lt_irrefl _ h0
    · rw [(isNullPair_iff.1 h).2.2] at h1
      exact lt_irrefl _ h1
  · rintro ⟨h, hne, hnull⟩
    exact ⟨lt_of_minkowskiPrecedes_of_ne h hne,
      lt_of_le_of_ne h.2 fun h0 => hnull (isNullPair_iff.2 ⟨h, hne, h0⟩)⟩

theorem isOpen_chronological_future (x : MinkowskiSpace) :
    IsOpen {z | MinkowskiChronological x z} := by
  have h1 : IsOpen {z : MinkowskiSpace | x 0 < z 0} := isOpen_lt (by fun_prop) (by fun_prop)
  have h2 : IsOpen {z : MinkowskiSpace | lorentzInner (z - x) (z - x) < 0} := by
    simp only [lorentzInner_apply, Pi.sub_apply]
    exact isOpen_lt (by fun_prop) (by fun_prop)
  exact h1.inter h2

theorem isOpen_chronological_past (y : MinkowskiSpace) :
    IsOpen {z | MinkowskiChronological z y} := by
  have h1 : IsOpen {z : MinkowskiSpace | z 0 < y 0} := isOpen_lt (by fun_prop) (by fun_prop)
  have h2 : IsOpen {z : MinkowskiSpace | lorentzInner (y - z) (y - z) < 0} := by
    simp only [lorentzInner_apply, Pi.sub_apply]
    exact isOpen_lt (by fun_prop) (by fun_prop)
  exact h1.inter h2

theorem continuous_of_order_iso {g g' : MinkowskiSpace → MinkowskiSpace}
    (hg : ∀ x y, MinkowskiPrecedes x y → MinkowskiPrecedes (g x) (g y))
    (hg' : ∀ x y, MinkowskiPrecedes x y → MinkowskiPrecedes (g' x) (g' y))
    (hl : Function.LeftInverse g' g) (hr : Function.RightInverse g' g) : Continuous g := by
  have hnull : ∀ x y, IsNullPair (g' x) (g' y) → IsNullPair x y := by
    rintro x y ⟨h1, h2, h3⟩
    have hback : ∀ z w, causallyPrecedes (g' z) (g' w) → causallyPrecedes z w := fun z w h => by
      have h' := hg _ _ h
      rw [hr z, hr w] at h'
      exact h'
    refine ⟨hback _ _ h1, fun h => h2 (congrArg g' h), ?_⟩
    intro z w a b c d
    exact (h3 (g' z) (g' w) (hg' _ _ a) (hg' _ _ b) (hg' _ _ c) (hg' _ _ d)).imp
      (hback _ _) (hback _ _)
  have hchr : ∀ x y, MinkowskiChronological x y → MinkowskiChronological (g' x) (g' y) := by
    intro x y h
    obtain ⟨h1, h2, h3⟩ := minkowskiChronological_iff.1 h
    exact minkowskiChronological_iff.2 ⟨hg' _ _ h1, fun h => h2 (hr.injective h),
      fun h => h3 (hnull _ _ h)⟩
  rw [continuous_iff_continuousAt]
  intro p
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hvert : ∀ s : ℝ, 0 < s →
      MinkowskiChronological (g p) (fun i => g p i + if i = 0 then s else 0) ∧
      MinkowskiChronological (fun i => g p i - if i = 0 then s else 0) (g p) := by
    intro s hs
    refine ⟨⟨by simpa using hs, ?_⟩, ⟨by simpa using hs, ?_⟩⟩ <;>
    · rw [lorentzInner_apply]
      simp
      exact hs.ne'
  obtain ⟨h1, h2⟩ := hvert (ε / 4) (by linarith)
  have hmem : p ∈ {z | MinkowskiChronological (g' fun i => g p i - if i = 0 then ε / 4 else 0) z ∧
      MinkowskiChronological z (g' fun i => g p i + if i = 0 then ε / 4 else 0)} := by
    have a := hchr _ _ h2
    have b := hchr _ _ h1
    rw [hl p] at a b
    exact ⟨a, b⟩
  filter_upwards [((isOpen_chronological_future _).inter (isOpen_chronological_past _)).mem_nhds hmem] with z hz
  have a := hg _ _ (minkowskiChronological_iff.1 hz.1).1
  have b := hg _ _ (minkowskiChronological_iff.1 hz.2).1
  rw [hr] at a b
  have ha0 := a.1
  have hb0 := b.1
  simp only [ite_true] at ha0 hb0
  rw [dist_pi_lt_iff hε]
  intro i
  have hi := abs_le.1 (abs_sub_le_of_minkowskiPrecedes a i)
  have hj := abs_le.1 (abs_sub_le_of_minkowskiPrecedes b i)
  simp only [ite_true] at hi hj
  rw [Real.dist_eq, abs_lt]
  by_cases h : i = 0
  · subst h
    constructor <;> linarith
  · simp only [h, ite_false, sub_zero, add_zero] at hi hj
    constructor <;> linarith [hi.1, hi.2, hj.1, hj.2]

end LCQFT

end PhysProof

assert_pure_kernel PhysProof.LCQFT.isNullPair_iff
assert_pure_kernel PhysProof.LCQFT.minkowskiChronological_iff
assert_pure_kernel PhysProof.LCQFT.continuous_of_order_iso
