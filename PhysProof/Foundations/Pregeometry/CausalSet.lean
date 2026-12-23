import PhysProof.Linter
import PhysProof.Util.AssertPureKernel
import PhysProof.Foundations.Pregeometry.CausalSetBipartiteCount
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Hom.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-! Causal Set Theory — Locally finite partial orders as discrete Lorentzian spacetimes. -/

namespace PhysProof.Pregeometry

class CausalSet (C : Type*) extends PartialOrder C, LocallyFiniteOrder C where
  [countable : Countable C]

attribute [instance] CausalSet.countable

def causalInterval {C : Type*} [CausalSet C] (x y : C) : Finset C :=
  Finset.Icc x y

def causalVolume {C : Type*} [CausalSet C] (x y : C) : ℕ :=
  (causalInterval x y).card

def IsLink {C : Type*} [CausalSet C] (x y : C) : Prop :=
  x < y ∧ (causalInterval x y).card = 2

def IsChain {C : Type*} [CausalSet C] (S : Finset C) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≤ y ∨ y ≤ x

def IsAntichain {C : Type*} [CausalSet C] (S : Finset C) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬(x ≤ y) ∧ ¬(y ≤ x)

def causalPast {C : Type*} [CausalSet C] [Fintype C] [DecidableLE C] (x : C) : Finset C :=
  Finset.univ.filter (· ≤ x)

def causalFuture {C : Type*} [CausalSet C] [Fintype C] [DecidableLE C] (x : C) : Finset C :=
  Finset.univ.filter (x ≤ ·)

theorem isChain_empty {C : Type*} [CausalSet C] : IsChain (∅ : Finset C) := by
  intro x hx; exact absurd hx (Finset.notMem_empty x)

theorem isAntichain_empty {C : Type*} [CausalSet C] : IsAntichain (∅ : Finset C) := by
  intro x hx; exact absurd hx (Finset.notMem_empty x)

theorem isChain_singleton {C : Type*} [CausalSet C] (x : C) :
    IsChain ({x} : Finset C) := by
  intro a ha b hb
  rw [Finset.mem_singleton] at ha hb
  left; rw [ha, hb]

theorem isAntichain_singleton {C : Type*} [CausalSet C] (x : C) :
    IsAntichain ({x} : Finset C) := by
  intro a ha b hb hab
  rw [Finset.mem_singleton] at ha hb
  exact absurd (ha.trans hb.symm) hab

theorem isLink_interval_card {C : Type*} [CausalSet C] {x y : C}
    (h : IsLink x y) : (causalInterval x y).card = 2 :=
  h.2

theorem causalVolume_mono {C : Type*} [CausalSet C] {x x' y y' : C}
    (hx : x' ≤ x) (hy : y ≤ y') :
    causalVolume x y ≤ causalVolume x' y' := by
  unfold causalVolume causalInterval
  apply Finset.card_le_card
  intro z hz
  rw [Finset.mem_Icc] at hz ⊢
  exact ⟨le_trans hx hz.1, le_trans hz.2 hy⟩

theorem causalVolume_self {C : Type*} [CausalSet C] (x : C) :
    causalVolume x x = 1 := by
  unfold causalVolume causalInterval
  rw [Finset.Icc_self]
  simp

theorem mem_causalPast_self {C : Type*} [CausalSet C] [Fintype C] [DecidableLE C] (x : C) :
    x ∈ causalPast x := by
  simp [causalPast]

theorem mem_causalFuture_self {C : Type*} [CausalSet C] [Fintype C] [DecidableLE C] (x : C) :
    x ∈ causalFuture x := by
  simp [causalFuture]

theorem IsLink.lt {C : Type*} [CausalSet C] {x y : C}
    (h : IsLink x y) : x < y :=
  h.1

theorem mem_causalInterval_left {C : Type*} [CausalSet C] {x y : C}
    (h : x ≤ y) : x ∈ causalInterval x y := by
  simp [causalInterval, Finset.mem_Icc, h]

theorem mem_causalInterval_right {C : Type*} [CausalSet C] {x y : C}
    (h : x ≤ y) : y ∈ causalInterval x y := by
  simp [causalInterval, Finset.mem_Icc, h]

theorem causalVolume_pos_of_le {C : Type*} [CausalSet C] {x y : C}
    (h : x ≤ y) : 0 < causalVolume x y := by
  unfold causalVolume
  apply Finset.card_pos.mpr
  exact ⟨x, mem_causalInterval_left h⟩

theorem causalPast_mono {C : Type*} [CausalSet C] [Fintype C] [DecidableLE C]
    {x y : C} (h : x ≤ y) : causalPast x ⊆ causalPast y := by
  intro z hz
  simp only [causalPast, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
  exact le_trans hz h

theorem causalFuture_mono {C : Type*} [CausalSet C] [Fintype C] [DecidableLE C]
    {x y : C} (h : x ≤ y) : causalFuture y ⊆ causalFuture x := by
  intro z hz
  simp only [causalFuture, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
  exact le_trans h hz

def minkowskiCausal2D (p q : ℝ × ℝ) : Prop :=
  p.1 ≤ q.1 ∧ p.2 ≤ q.2

def minkowskiIntervalSq2D (p q : ℝ × ℝ) : ℝ :=
  (q.1 - p.1) * (q.2 - p.2)

def alexandrovDiamond2D (p q : ℝ × ℝ) : Set (ℝ × ℝ) :=
  { r | minkowskiCausal2D p r ∧ minkowskiCausal2D r q }

theorem volume_alexandrovDiamond2D {p q : ℝ × ℝ} (hpq : minkowskiCausal2D p q) :
    MeasureTheory.volume (alexandrovDiamond2D p q) =
      ENNReal.ofReal ((q.1 - p.1) * (q.2 - p.2)) := by
  have hset : alexandrovDiamond2D p q = Set.Icc p.1 q.1 ×ˢ Set.Icc p.2 q.2 := by
    ext ⟨u, v⟩
    simp only [alexandrovDiamond2D, minkowskiCausal2D, Set.mem_ofPred_eq, Set.mem_prod,
      Set.mem_Icc]
    tauto
  rw [hset, MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
    Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (sub_nonneg.mpr hpq.1)]

def CausalSetDeterminesGeometry : Prop :=
  ∀ φ : (ℝ × ℝ) ≃ (ℝ × ℝ),
    (∀ p q, minkowskiCausal2D p q ↔ minkowskiCausal2D (φ p) (φ q)) →
    (∀ p q, minkowskiCausal2D p q →
      MeasureTheory.volume (alexandrovDiamond2D (φ p) (φ q)) =
        MeasureTheory.volume (alexandrovDiamond2D p q)) →
    ∀ p q : ℝ × ℝ, minkowskiIntervalSq2D (φ p) (φ q) = minkowskiIntervalSq2D p q

private def alexandrovVolume2D (p q : ℝ × ℝ) : ℝ :=
  (q.1 - p.1) * (q.2 - p.2)

private theorem minkowskiCausal2D_rect_corners
    (φ : (ℝ × ℝ) ≃ (ℝ × ℝ))
    (hord : ∀ p q, minkowskiCausal2D p q ↔ minkowskiCausal2D (φ p) (φ q))
    (hvol : ∀ p q, minkowskiCausal2D p q → alexandrovVolume2D (φ p) (φ q) = alexandrovVolume2D p q)
    {u₁ u₂ v₁ v₂ : ℝ} (hu : u₁ < u₂) (hv : v₁ < v₂) :
    ((φ (u₂, v₁)).1 = (φ (u₂, v₂)).1 ∧ (φ (u₂, v₁)).2 = (φ (u₁, v₁)).2 ∧
     (φ (u₁, v₂)).1 = (φ (u₁, v₁)).1 ∧ (φ (u₁, v₂)).2 = (φ (u₂, v₂)).2) ∨
    ((φ (u₂, v₁)).1 = (φ (u₁, v₁)).1 ∧ (φ (u₂, v₁)).2 = (φ (u₂, v₂)).2 ∧
     (φ (u₁, v₂)).1 = (φ (u₂, v₂)).1 ∧ (φ (u₁, v₂)).2 = (φ (u₁, v₁)).2) := by
  have hAB : minkowskiCausal2D (u₁, v₁) (u₂, v₁) := ⟨le_of_lt hu, le_refl _⟩
  have hBD : minkowskiCausal2D (u₂, v₁) (u₂, v₂) := ⟨le_refl _, le_of_lt hv⟩
  have hAC : minkowskiCausal2D (u₁, v₁) (u₁, v₂) := ⟨le_refl _, le_of_lt hv⟩
  have hCD : minkowskiCausal2D (u₁, v₂) (u₂, v₂) := ⟨le_of_lt hu, le_refl _⟩
  have hAD : minkowskiCausal2D (u₁, v₁) (u₂, v₂) := ⟨le_of_lt hu, le_of_lt hv⟩
  have hAB' := (hord _ _).mp hAB
  have hBD' := (hord _ _).mp hBD
  have hAC' := (hord _ _).mp hAC
  have hCD' := (hord _ _).mp hCD
  have hAD' := (hord _ _).mp hAD
  have hvAD : 0 < alexandrovVolume2D (φ (u₁, v₁)) (φ (u₂, v₂)) := by
    rw [hvol _ _ hAD]
    exact mul_pos (sub_pos.mpr hu) (sub_pos.mpr hv)
  have hAD1 : (φ (u₁, v₁)).1 < (φ (u₂, v₂)).1 := by
    by_contra h
    have hle : (φ (u₂, v₂)).1 ≤ (φ (u₁, v₁)).1 := not_lt.mp h
    have heq : (φ (u₂, v₂)).1 = (φ (u₁, v₁)).1 := le_antisymm hle hAD'.1
    simp [alexandrovVolume2D, heq] at hvAD
  have hAD2 : (φ (u₁, v₁)).2 < (φ (u₂, v₂)).2 := by
    by_contra h
    have hle : (φ (u₂, v₂)).2 ≤ (φ (u₁, v₁)).2 := not_lt.mp h
    have heq : (φ (u₂, v₂)).2 = (φ (u₁, v₁)).2 := le_antisymm hle hAD'.2
    simp [alexandrovVolume2D, heq] at hvAD
  have hvAB : alexandrovVolume2D (φ (u₁, v₁)) (φ (u₂, v₁)) = 0 := by
    rw [hvol _ _ hAB]; simp [alexandrovVolume2D]
  have hvBD : alexandrovVolume2D (φ (u₂, v₁)) (φ (u₂, v₂)) = 0 := by
    rw [hvol _ _ hBD]; simp [alexandrovVolume2D]
  have hvAC : alexandrovVolume2D (φ (u₁, v₁)) (φ (u₁, v₂)) = 0 := by
    rw [hvol _ _ hAC]; simp [alexandrovVolume2D]
  have hvCD : alexandrovVolume2D (φ (u₁, v₂)) (φ (u₂, v₂)) = 0 := by
    rw [hvol _ _ hCD]; simp [alexandrovVolume2D]
  have hB_or : ((φ (u₂, v₁)).1 = (φ (u₂, v₂)).1 ∧ (φ (u₂, v₁)).2 = (φ (u₁, v₁)).2) ∨
      ((φ (u₂, v₁)).1 = (φ (u₁, v₁)).1 ∧ (φ (u₂, v₁)).2 = (φ (u₂, v₂)).2) := by
    rcases mul_eq_zero.mp hvAB with h1 | h2 <;> rcases mul_eq_zero.mp hvBD with h3 | h4
    · linarith
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith⟩
    · linarith
  have hC_or : ((φ (u₁, v₂)).1 = (φ (u₂, v₂)).1 ∧ (φ (u₁, v₂)).2 = (φ (u₁, v₁)).2) ∨
      ((φ (u₁, v₂)).1 = (φ (u₁, v₁)).1 ∧ (φ (u₁, v₂)).2 = (φ (u₂, v₂)).2) := by
    rcases mul_eq_zero.mp hvAC with h1 | h2 <;> rcases mul_eq_zero.mp hvCD with h3 | h4
    · linarith
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith⟩
    · linarith
  have hBC_ne : φ (u₂, v₁) ≠ φ (u₁, v₂) := by
    intro heq
    have hpair := φ.injective heq
    have : u₂ = u₁ := congrArg Prod.fst hpair
    linarith
  rcases hB_or with ⟨hB1, hB2⟩ | ⟨hB1, hB2⟩ <;> rcases hC_or with ⟨hC1, hC2⟩ | ⟨hC1, hC2⟩
  · exfalso; exact hBC_ne (Prod.ext (hB1.trans hC1.symm) (hB2.trans hC2.symm))
  · exact Or.inl ⟨hB1, hB2, hC1, hC2⟩
  · exact Or.inr ⟨hB1, hB2, hC1, hC2⟩
  · exfalso; exact hBC_ne (Prod.ext (hB1.trans hC1.symm) (hB2.trans hC2.symm))

private theorem minkowskiCausal2D_interval_of_aligned
    (φ : (ℝ × ℝ) ≃ (ℝ × ℝ))
    (hord : ∀ p q, minkowskiCausal2D p q ↔ minkowskiCausal2D (φ p) (φ q))
    (hvol : ∀ p q, minkowskiCausal2D p q → alexandrovVolume2D (φ p) (φ q) = alexandrovVolume2D p q)
    (halign : (φ (1, 0)).2 = (φ (0, 0)).2 ∧ (φ (0, 1)).1 = (φ (0, 0)).1) :
    ∀ p q : ℝ × ℝ, minkowskiIntervalSq2D (φ p) (φ q) = minkowskiIntervalSq2D p q := by
  have h01_lt : (φ (0, 0)).2 < (φ (0, 1)).2 := by
    have hle := (hord (0, 0) (0, 1)).mp ⟨le_refl 0, by norm_num⟩
    have hne : φ (0, 0) ≠ φ (0, 1) := by
      intro heq
      have h2 := congrArg Prod.snd (φ.injective heq)
      norm_num at h2
    rcases lt_or_eq_of_le hle.2 with hlt | heq
    · exact hlt
    · exfalso; exact hne (Prod.ext halign.2.symm heq)
  have h10_lt : (φ (0, 0)).1 < (φ (1, 0)).1 := by
    have hle := (hord (0, 0) (1, 0)).mp ⟨by norm_num, le_refl 0⟩
    have hne : φ (0, 0) ≠ φ (1, 0) := by
      intro heq
      have h1 := congrArg Prod.fst (φ.injective heq)
      norm_num at h1
    rcases lt_or_eq_of_le hle.1 with hlt | heq
    · exact hlt
    · exfalso; exact hne (Prod.ext heq halign.1.symm)
  have hu0 : ∀ u : ℝ, (φ (u, 0)).2 = (φ (0, 0)).2 := by
    intro u
    rcases lt_trichotomy u 0 with hneg | rfl | hpos
    · rcases minkowskiCausal2D_rect_corners φ hord hvol hneg (by norm_num : (0 : ℝ) < 1) with
          ⟨_, h2, _, _⟩ | ⟨_, h2, _, _⟩
      · exact h2.symm
      · linarith
    · rfl
    · rcases minkowskiCausal2D_rect_corners φ hord hvol hpos (by norm_num : (0 : ℝ) < 1) with
          ⟨_, h2, _, _⟩ | ⟨_, _, _, h4⟩
      · exact h2
      · linarith
  have h0v : ∀ v : ℝ, (φ (0, v)).1 = (φ (0, 0)).1 := by
    intro v
    rcases lt_trichotomy v 0 with hneg | rfl | hpos
    · rcases minkowskiCausal2D_rect_corners φ hord hvol (by norm_num : (0 : ℝ) < 1) hneg with
          ⟨_, _, h3, _⟩ | ⟨_, _, h3, _⟩
      · exact h3.symm
      · linarith
    · rfl
    · rcases minkowskiCausal2D_rect_corners φ hord hvol (by norm_num : (0 : ℝ) < 1) hpos with
          ⟨_, _, h3, _⟩ | ⟨h1, _, _, _⟩
      · exact h3
      · linarith
  have hsplit : ∀ u v : ℝ, φ (u, v) = ((φ (u, 0)).1, (φ (0, v)).2) := by
    intro u v
    rcases lt_trichotomy u 0 with huneg | rfl | hupos
    · rcases lt_trichotomy v 0 with hvneg | rfl | hvpos
      · have hu_lt : (φ (u, 0)).1 < (φ (0, 0)).1 := by
          have hle := (hord (u, 0) (0, 0)).mp ⟨le_of_lt huneg, le_refl 0⟩
          have hne : φ (u, 0) ≠ φ (0, 0) :=
            fun h => ne_of_lt huneg (congrArg Prod.fst (φ.injective h))
          rcases lt_or_eq_of_le hle.1 with hlt | heq
          · exact hlt
          · exfalso; exact hne (Prod.ext heq (hu0 u))
        rcases minkowskiCausal2D_rect_corners φ hord hvol huneg hvneg with
            ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
        · exact Prod.ext h3.symm h2.symm
        · exfalso
          have := h0v v
          linarith
      · exact Prod.ext rfl (hu0 u)
      · have hu_lt : (φ (u, 0)).1 < (φ (0, 0)).1 := by
          have hle := (hord (u, 0) (0, 0)).mp ⟨le_of_lt huneg, le_refl 0⟩
          have hne : φ (u, 0) ≠ φ (0, 0) :=
            fun h => ne_of_lt huneg (congrArg Prod.fst (φ.injective h))
          rcases lt_or_eq_of_le hle.1 with hlt | heq
          · exact hlt
          · exfalso; exact hne (Prod.ext heq (hu0 u))
        rcases minkowskiCausal2D_rect_corners φ hord hvol huneg hvpos with
            ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
        · exact Prod.ext h3 h4
        · exfalso
          have := h0v v
          linarith
    · exact Prod.ext (h0v v) rfl
    · rcases lt_trichotomy v 0 with hvneg | rfl | hvpos
      · have hv_lt : (φ (0, v)).2 < (φ (0, 0)).2 := by
          have hle := (hord (0, v) (0, 0)).mp ⟨le_refl 0, le_of_lt hvneg⟩
          have hne : φ (0, v) ≠ φ (0, 0) :=
            fun h => ne_of_lt hvneg (congrArg Prod.snd (φ.injective h))
          rcases lt_or_eq_of_le hle.2 with hlt | heq
          · exact hlt
          · exfalso; exact hne (Prod.ext (h0v v) heq)
        rcases minkowskiCausal2D_rect_corners φ hord hvol hupos hvneg with
            ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
        · exact Prod.ext h1 h2
        · exfalso
          have := hu0 u
          linarith
      · exact Prod.ext rfl (hu0 u)
      · have hv_gt : (φ (0, 0)).2 < (φ (0, v)).2 := by
          have hle := (hord (0, 0) (0, v)).mp ⟨le_refl 0, le_of_lt hvpos⟩
          have hne : φ (0, 0) ≠ φ (0, v) :=
            fun h => ne_of_lt hvpos (congrArg Prod.snd (φ.injective h))
          rcases lt_or_eq_of_le hle.2 with hlt | heq
          · exact hlt
          · exfalso; exact hne (Prod.ext (h0v v).symm heq)
        rcases minkowskiCausal2D_rect_corners φ hord hvol hupos hvpos with
            ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
        · exact Prod.ext h1.symm h4.symm
        · exfalso
          have := hu0 u
          linarith
  let f : ℝ → ℝ := fun u => (φ (u, 0)).1
  let g : ℝ → ℝ := fun v => (φ (0, v)).2
  have hprod : ∀ u₁ u₂ v₁ v₂ : ℝ, u₁ ≤ u₂ → v₁ ≤ v₂ →
      (f u₂ - f u₁) * (g v₂ - g v₁) = (u₂ - u₁) * (v₂ - v₁) := by
    intro u₁ u₂ v₁ v₂ hu hv
    have hv_eq := hvol (u₁, v₁) (u₂, v₂) ⟨hu, hv⟩
    unfold alexandrovVolume2D at hv_eq
    rw [hsplit u₁ v₁, hsplit u₂ v₂] at hv_eq
    exact hv_eq
  have hf_all : ∀ u₁ u₂ : ℝ, (f u₂ - f u₁) * (g 1 - g 0) = u₂ - u₁ := by
    intro u₁ u₂
    rcases le_total u₁ u₂ with hle | hle
    · simpa using hprod u₁ u₂ 0 1 hle (by norm_num)
    · have h := hprod u₂ u₁ 0 1 hle (by norm_num)
      linarith
  have hg_all : ∀ v₁ v₂ : ℝ, (f 1 - f 0) * (g v₂ - g v₁) = v₂ - v₁ := by
    intro v₁ v₂
    rcases le_total v₁ v₂ with hle | hle
    · simpa using hprod 0 1 v₁ v₂ (by norm_num) hle
    · have h := hprod 0 1 v₂ v₁ (by norm_num) hle
      linarith
  have hunit : (f 1 - f 0) * (g 1 - g 0) = 1 := by
    simpa using hf_all 0 1
  intro p q
  rcases p with ⟨u₁, v₁⟩
  rcases q with ⟨u₂, v₂⟩
  unfold minkowskiIntervalSq2D
  rw [hsplit u₁ v₁, hsplit u₂ v₂]
  have hmul : ((f u₂ - f u₁) * (g 1 - g 0)) * ((f 1 - f 0) * (g v₂ - g v₁)) =
      (u₂ - u₁) * (v₂ - v₁) := by
    rw [hf_all u₁ u₂, hg_all v₁ v₂]
  have hrearr : ((f u₂ - f u₁) * (g 1 - g 0)) * ((f 1 - f 0) * (g v₂ - g v₁)) =
      ((f u₂ - f u₁) * (g v₂ - g v₁)) * ((f 1 - f 0) * (g 1 - g 0)) := by ring
  rw [hrearr, hunit, mul_one] at hmul
  exact hmul

theorem order_plus_number_eq_geometry : CausalSetDeterminesGeometry := by
  intro φ hord hvol_meas
  have hvol : ∀ p q, minkowskiCausal2D p q →
      alexandrovVolume2D (φ p) (φ q) = alexandrovVolume2D p q := by
    intro p q hpq
    have hpq' := (hord p q).mp hpq
    have hm := hvol_meas p q hpq
    rw [volume_alexandrovDiamond2D hpq', volume_alexandrovDiamond2D hpq] at hm
    have hnn1 : 0 ≤ ((φ q).1 - (φ p).1) * ((φ q).2 - (φ p).2) :=
      mul_nonneg (sub_nonneg.mpr hpq'.1) (sub_nonneg.mpr hpq'.2)
    have hnn2 : 0 ≤ (q.1 - p.1) * (q.2 - p.2) :=
      mul_nonneg (sub_nonneg.mpr hpq.1) (sub_nonneg.mpr hpq.2)
    exact (ENNReal.ofReal_eq_ofReal_iff hnn1 hnn2).mp hm
  rcases minkowskiCausal2D_rect_corners φ hord hvol (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < 1) with ⟨_, h2, h3, _⟩ | ⟨h1, _, _, h4⟩
  · exact minkowskiCausal2D_interval_of_aligned φ hord hvol ⟨h2, h3⟩
  · let ψ : (ℝ × ℝ) ≃ (ℝ × ℝ) := φ.trans (Equiv.prodComm ℝ ℝ)
    have hord' : ∀ p q, minkowskiCausal2D p q ↔ minkowskiCausal2D (ψ p) (ψ q) := by
      intro p q
      rw [hord p q]
      simp only [ψ, Equiv.trans_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
        minkowskiCausal2D]
      exact and_comm
    have hvol' : ∀ p q, minkowskiCausal2D p q →
        alexandrovVolume2D (ψ p) (ψ q) = alexandrovVolume2D p q := by
      intro p q hpq
      have h := hvol p q hpq
      simp only [ψ, Equiv.trans_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
        alexandrovVolume2D] at h ⊢
      linarith [mul_comm ((φ q).1 - (φ p).1) ((φ q).2 - (φ p).2)]
    have halign' : (ψ (1, 0)).2 = (ψ (0, 0)).2 ∧ (ψ (0, 1)).1 = (ψ (0, 0)).1 :=
      ⟨h1, h4⟩
    intro p q
    have hψ := minkowskiCausal2D_interval_of_aligned ψ hord' hvol' halign' p q
    simp only [ψ, Equiv.trans_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
      minkowskiIntervalSq2D] at hψ ⊢
    linarith [mul_comm ((φ q).1 - (φ p).1) ((φ q).2 - (φ p).2)]

theorem lorentzBoost2D_preserves_order_and_volume (a : ℝ) (ha : 0 < a) :
    ∃ φ : (ℝ × ℝ) ≃ (ℝ × ℝ),
      (∀ p, φ p = (a * p.1, a⁻¹ * p.2)) ∧
      (∀ p q, minkowskiCausal2D p q ↔ minkowskiCausal2D (φ p) (φ q)) ∧
      (∀ p q, minkowskiCausal2D p q →
        MeasureTheory.volume (alexandrovDiamond2D (φ p) (φ q)) =
          MeasureTheory.volume (alexandrovDiamond2D p q)) ∧
      (∀ p q, minkowskiIntervalSq2D (φ p) (φ q) = minkowskiIntervalSq2D p q) := by
  have hne : a ≠ 0 := ne_of_gt ha
  have hinv_pos : 0 < a⁻¹ := inv_pos.mpr ha
  let φ : (ℝ × ℝ) ≃ (ℝ × ℝ) :=
    { toFun := fun p => (a * p.1, a⁻¹ * p.2)
      invFun := fun p => (a⁻¹ * p.1, a * p.2)
      left_inv := fun ⟨u, v⟩ => Prod.ext (by field_simp [hne]) (by field_simp [hne])
      right_inv := fun ⟨u, v⟩ => Prod.ext (by field_simp [hne]) (by field_simp [hne]) }
  have hord : ∀ p q, minkowskiCausal2D p q ↔ minkowskiCausal2D (φ p) (φ q) := by
    intro p q
    simp only [φ, Equiv.coe_fn_mk, minkowskiCausal2D,
      mul_le_mul_iff_right₀ ha, mul_le_mul_iff_right₀ hinv_pos]
  refine ⟨φ, fun _ => rfl, hord, ?_, ?_⟩
  · intro p q hpq
    rw [volume_alexandrovDiamond2D ((hord p q).mp hpq), volume_alexandrovDiamond2D hpq]
    congr 1
    simp only [φ, Equiv.coe_fn_mk]
    field_simp [hne]
  · intro p q
    simp only [φ, Equiv.coe_fn_mk, minkowskiIntervalSq2D]
    field_simp [hne]

theorem conformalDilation2D_preserves_order_violates_volume_and_metric :
    let φ : (ℝ × ℝ) → (ℝ × ℝ) := fun p => (2 * p.1, 2 * p.2)
    (∀ p q, minkowskiCausal2D p q ↔ minkowskiCausal2D (φ p) (φ q)) ∧
    MeasureTheory.volume (alexandrovDiamond2D (φ (0, 0)) (φ (1, 1))) ≠
      MeasureTheory.volume (alexandrovDiamond2D (0, 0) (1, 1)) ∧
    minkowskiIntervalSq2D (φ (0, 0)) (φ (1, 1)) ≠ minkowskiIntervalSq2D (0, 0) (1, 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p q
    simp only [minkowskiCausal2D]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  · rw [volume_alexandrovDiamond2D (by norm_num [minkowskiCausal2D]),
      volume_alexandrovDiamond2D (by norm_num [minkowskiCausal2D])]
    intro h
    have hreal : ((2 * 1 - 2 * 0) * (2 * 1 - 2 * 0) : ℝ) = (1 - 0) * (1 - 0) :=
      (ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)).mp h
    norm_num at hreal
  · norm_num [minkowskiIntervalSq2D]

theorem reflection2D_preserves_diamond_volume_violates_order_and_metric :
    let φ : (ℝ × ℝ) → (ℝ × ℝ) := fun p => (p.1, -p.2)
    (∀ p q, minkowskiCausal2D p q →
      MeasureTheory.volume (φ '' alexandrovDiamond2D p q) =
        MeasureTheory.volume (alexandrovDiamond2D p q)) ∧
    ¬ (∀ p q, minkowskiCausal2D p q ↔ minkowskiCausal2D (φ p) (φ q)) ∧
    minkowskiIntervalSq2D (φ (0, 0)) (φ (1, 1)) ≠ minkowskiIntervalSq2D (0, 0) (1, 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p q hpq
    have himg : (fun r : ℝ × ℝ => (r.1, -r.2)) '' alexandrovDiamond2D p q =
        Set.Icc p.1 q.1 ×ˢ Set.Icc (-q.2) (-p.2) := by
      ext ⟨u, v⟩
      simp only [Set.mem_image, alexandrovDiamond2D, minkowskiCausal2D, Set.mem_ofPred_eq,
        Set.mem_prod, Set.mem_Icc]
      constructor
      · rintro ⟨⟨x, y⟩, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, heq⟩
        have hx : x = u := congrArg Prod.fst heq
        have hy : -y = v := congrArg Prod.snd heq
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
        exact ⟨(u, -v), ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩, Prod.ext rfl (neg_neg v)⟩
    rw [himg, volume_alexandrovDiamond2D hpq, MeasureTheory.Measure.volume_eq_prod,
      MeasureTheory.Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
      ← ENNReal.ofReal_mul (sub_nonneg.mpr hpq.1)]
    congr 1
    ring
  · intro h
    have h01 := (h (0, 0) (0, 1)).mp ⟨le_refl 0, by norm_num⟩
    norm_num [minkowskiCausal2D] at h01
  · norm_num [minkowskiIntervalSq2D]

set_option warn.classDefReducibility false in
def bipartitePartialOrder (a b : ℕ) (idx : Fin (2 ^ (a * b))) : PartialOrder (Fin (a + b)) where
  le i j :=
    PhysProof.Pregeometry.BipartiteCount.bipartiteRel a b
      (PhysProof.Pregeometry.BipartiteCount.finToBipartiteMatrix a b idx) i j
  lt i j :=
    PhysProof.Pregeometry.BipartiteCount.bipartiteRel a b
      (PhysProof.Pregeometry.BipartiteCount.finToBipartiteMatrix a b idx) i j ∧
    ¬ PhysProof.Pregeometry.BipartiteCount.bipartiteRel a b
      (PhysProof.Pregeometry.BipartiteCount.finToBipartiteMatrix a b idx) j i
  le_refl i := PhysProof.Pregeometry.BipartiteCount.bipartiteRel_refl a b _ i
  le_trans _ _ _ hij hjk := PhysProof.Pregeometry.BipartiteCount.bipartiteRel_trans a b _ hij hjk
  le_antisymm _ _ hij hji :=
    PhysProof.Pregeometry.BipartiteCount.bipartiteRel_antisymm a b _ hij hji
  lt_iff_le_not_ge _ _ := Iff.rfl

theorem bipartitePartialOrder_injective (a b : ℕ) :
    Function.Injective (bipartitePartialOrder a b) := by
  intro x y hxy
  apply PhysProof.Pregeometry.BipartiteCount.bipartite_causet_family_injective a b
  intro p q
  have hle : (bipartitePartialOrder a b x).le p q ↔ (bipartitePartialOrder a b y).le p q := by
    rw [hxy]
  exact hle

def BekensteinConstrainsCausetSize : Prop :=
  ∀ (R E hbar c : ℝ), 0 < R → 0 < E → 0 < hbar → 0 < c →
    ∃ Nmax : ℕ, ∀ (a b : ℕ),
      a ≤ b + 1 → b ≤ a + 1 →
      ∃ (F : Finset (PartialOrder (Fin (a + b)))),
        F.card = 2 ^ (a * b) ∧
        (0 < (F.card : ℝ) →
          Real.log (F.card : ℝ) * (hbar * c) ≤ 2 * Real.pi * R * E →
          a + b ≤ Nmax)

theorem bekenstein_constrains_causet_size : BekensteinConstrainsCausetSize := by
  classical
  intro R E hbar c hR hE hhbar hc
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hden : (0 : ℝ) < Real.log 2 * (hbar * c) := mul_pos hlog2 (mul_pos hhbar hc)
  let M : ℕ := Nat.ceil ((2 * Real.pi * R * E) / (Real.log 2 * (hbar * c)))
  refine ⟨2 * (M + 1), ?_⟩
  intro a b hab hba
  let F : Finset (PartialOrder (Fin (a + b))) := Finset.univ.image (bipartitePartialOrder a b)
  have hcard : F.card = 2 ^ (a * b) := by
    rw [Finset.card_image_of_injective _ (bipartitePartialOrder_injective a b),
      Finset.card_univ, Fintype.card_fin]
  refine ⟨F, hcard, ?_⟩
  intro _ hbek
  have hlog_card : Real.log (F.card : ℝ) = ((a * b : ℕ) : ℝ) * Real.log 2 := by
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  rw [hlog_card] at hbek
  have hab_real : ((a * b : ℕ) : ℝ) ≤ (M : ℝ) := by
    have hdiv : ((a * b : ℕ) : ℝ) ≤ (2 * Real.pi * R * E) / (Real.log 2 * (hbar * c)) :=
      (le_div_iff₀ hden).mpr (by linarith)
    exact le_trans hdiv (Nat.le_ceil _)
  have hab_nat : a * b ≤ M := by exact_mod_cast hab_real
  by_contra hgt
  have hsum : 2 * (M + 1) < a + b := Nat.lt_of_not_ge hgt
  have ha : M + 1 ≤ a := by omega
  have hb : M + 1 ≤ b := by omega
  have hmul : (M + 1) * (M + 1) ≤ a * b := Nat.mul_le_mul ha hb
  have hlt : M < (M + 1) * (M + 1) := by nlinarith
  omega

theorem bekenstein_allows_parametric_bipartite_causet (k : ℕ) :
    ∃ R : ℝ, 0 < R ∧
      ∃ F : Finset (PartialOrder (Fin (k + k))),
        F.card = 2 ^ (k * k) ∧
        0 < (F.card : ℝ) ∧
        Real.log (F.card : ℝ) * ((1 : ℝ) * 1) ≤ 2 * Real.pi * R * 1 := by
  classical
  let F : Finset (PartialOrder (Fin (k + k))) := Finset.univ.image (bipartitePartialOrder k k)
  have hcard : F.card = 2 ^ (k * k) := by
    rw [Finset.card_image_of_injective _ (bipartitePartialOrder_injective k k),
      Finset.card_univ, Fintype.card_fin]
  have hpos : (0 : ℝ) < (F.card : ℝ) := by
    rw [hcard]; positivity
  refine ⟨((k * k : ℕ) : ℝ) + 1, by positivity, F, hcard, hpos, ?_⟩
  have hlog : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog_card : Real.log (F.card : ℝ) = ((k * k : ℕ) : ℝ) * Real.log 2 := by
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hk_nn : (0 : ℝ) ≤ ((k * k : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [hlog_card]
  nlinarith

theorem bekenstein_forbids_unbounded_bipartite_causet
    (R E hbar c : ℝ) (hR : 0 < R) (hE : 0 < E) (hhbar : 0 < hbar) (hc : 0 < c) :
    ∃ k : ℕ, ∃ F : Finset (PartialOrder (Fin (k + k))),
      F.card = 2 ^ (k * k) ∧
      0 < (F.card : ℝ) ∧
      ¬ (Real.log (F.card : ℝ) * (hbar * c) ≤ 2 * Real.pi * R * E) := by
  rcases bekenstein_constrains_causet_size R E hbar c hR hE hhbar hc with ⟨Nmax, hbound⟩
  rcases hbound (Nmax + 1) (Nmax + 1) (by omega) (by omega) with ⟨F, hcard, hce⟩
  have hpos : (0 : ℝ) < (F.card : ℝ) := by
    rw [hcard]; positivity
  refine ⟨Nmax + 1, F, hcard, hpos, fun hle => ?_⟩
  have hle' := hce hpos hle
  omega

assert_pure_kernel volume_alexandrovDiamond2D
assert_pure_kernel order_plus_number_eq_geometry
assert_pure_kernel lorentzBoost2D_preserves_order_and_volume
assert_pure_kernel conformalDilation2D_preserves_order_violates_volume_and_metric
assert_pure_kernel reflection2D_preserves_diamond_volume_violates_order_and_metric
assert_pure_kernel bipartitePartialOrder
assert_pure_kernel bipartitePartialOrder_injective
assert_pure_kernel bekenstein_constrains_causet_size
assert_pure_kernel bekenstein_allows_parametric_bipartite_causet
assert_pure_kernel bekenstein_forbids_unbounded_bipartite_causet

end PhysProof.Pregeometry
