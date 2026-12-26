import PhysProof.Linter
import PhysProof.Util.AssertPureKernel
import PhysProof.Foundations.Pregeometry.CausalSetBipartiteCount
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Hom.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fintype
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

def OrderIsoRel (n : ℕ) (P Q : PartialOrder (Fin n)) : Prop :=
  Nonempty (@OrderIso (Fin n) (Fin n) P.toLE Q.toLE)

def orderIsoSetoid (n : ℕ) : Setoid (PartialOrder (Fin n)) where
  r := OrderIsoRel n
  iseqv :=
    { refl := fun P => ⟨@OrderIso.refl (Fin n) P.toLE⟩
      symm := fun {P Q} ⟨e⟩ => ⟨@OrderIso.symm (Fin n) (Fin n) P.toLE Q.toLE e⟩
      trans := fun {P Q R} ⟨e₁⟩ ⟨e₂⟩ =>
        ⟨@OrderIso.trans (Fin n) (Fin n) (Fin n) P.toLE Q.toLE R.toLE e₁ e₂⟩ }

def UnlabeledCauset (n : ℕ) : Type :=
  Quotient (orderIsoSetoid n)

noncomputable def unlabeledBipartiteCausets (a b : ℕ) : Finset (UnlabeledCauset (a + b)) := by
  classical
  exact Finset.univ.image
    (fun idx => Quotient.mk (orderIsoSetoid (a + b)) (bipartitePartialOrder a b idx))

private theorem bipartiteRel_low_high {a b : ℕ} (E : Fin a → Fin b → Bool) (u : Fin a) (v : Fin b) :
    BipartiteCount.bipartiteRel a b E (Fin.castAdd b u) (Fin.natAdd a v) ↔ E u v = true := by
  have hne : Fin.castAdd b u ≠ Fin.natAdd a v := fun h => by
    have hv : u.val = a + v.val := congrArg Fin.val h
    omega
  simp [BipartiteCount.bipartiteRel, hne]

private theorem exists_edge_of_bipartiteRel {a b : ℕ} {E : Fin a → Fin b → Bool}
    {i j : Fin (a + b)} (h : BipartiteCount.bipartiteRel a b E i j) (hne : i ≠ j) :
    ∃ u v, Fin.castAdd b u = i ∧ Fin.natAdd a v = j ∧ E u v = true := by
  rcases h with h | ⟨hi, hj, hE⟩
  · exact absurd h hne
  · exact ⟨⟨i.val, hi⟩, ⟨j.val - a, by omega⟩, Fin.ext rfl,
      Fin.ext (by simp only [Fin.val_natAdd]; omega), hE⟩

private theorem exists_perm_of_partial_match {α X : Type*} [Finite α] (ι : α → X)
    (hι : Function.Injective ι) (e : X ≃ X) (P' P : α → Prop)
    (h1 : ∀ u, P' u → ∃ w, P w ∧ ι w = e (ι u))
    (h2 : ∀ w, P w → ∃ u, P' u ∧ ι w = e (ι u)) :
    ∃ σ : Equiv.Perm α, (∀ u, P' u → ι (σ u) = e (ι u)) ∧ ∀ u, ¬ P' u → ¬ P (σ u) := by
  classical
  choose f hfP hf using h1
  let F : {u // P' u} → {w // P w} := fun u => ⟨f u.val u.property, hfP u.val u.property⟩
  have hF : Function.Bijective F := by
    constructor
    · intro x y hxy
      have h : f x.val x.property = f y.val y.property := congrArg Subtype.val hxy
      exact Subtype.ext (hι (e.injective (by
        rw [← hf x.val x.property, ← hf y.val y.property, h])))
    · rintro ⟨w, hw⟩
      obtain ⟨u, hu, huw⟩ := h2 w hw
      exact ⟨⟨u, hu⟩, Subtype.ext (hι ((hf u hu).trans huw.symm))⟩
  refine ⟨(Equiv.ofBijective F hF).extendSubtype, fun u hu => ?_, fun u hu => ?_⟩
  · rw [Equiv.extendSubtype_apply_of_mem _ u hu]
    exact hf u hu
  · exact Equiv.extendSubtype_not_mem _ u hu

theorem orderIsoRel_bipartitePartialOrder_iff (a b : ℕ) (x y : Fin (2 ^ (a * b))) :
    OrderIsoRel (a + b) (bipartitePartialOrder a b x) (bipartitePartialOrder a b y) ↔
      ∃ (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b)), ∀ u v,
        BipartiteCount.finToBipartiteMatrix a b x u v =
          BipartiteCount.finToBipartiteMatrix a b y (σ u) (τ v) := by
  generalize hEx : BipartiteCount.finToBipartiteMatrix a b x = E'
  generalize hEy : BipartiteCount.finToBipartiteMatrix a b y = E
  constructor
  · rintro ⟨e⟩
    have he : ∀ i j, BipartiteCount.bipartiteRel a b E (e.toEquiv i) (e.toEquiv j) ↔
        BipartiteCount.bipartiteRel a b E' i j := by
      intro i j
      rw [← hEx, ← hEy]
      exact e.map_rel_iff
    generalize e.toEquiv = f at he
    have hlow : ∀ u v, Fin.castAdd b u ≠ Fin.natAdd a v := fun u v h => by
      have hv : u.val = a + v.val := congrArg Fin.val h
      omega
    have fwd : ∀ u v, E' u v = true → ∃ u₁ v₁, Fin.castAdd b u₁ = f (Fin.castAdd b u) ∧
        Fin.natAdd a v₁ = f (Fin.natAdd a v) ∧ E u₁ v₁ = true := fun u v h =>
      exists_edge_of_bipartiteRel ((he _ _).mpr ((bipartiteRel_low_high E' u v).mpr h))
        (fun hh => hlow u v (f.injective hh))
    have bwd : ∀ u₁ v₁, E u₁ v₁ = true → ∃ u v, Fin.castAdd b u₁ = f (Fin.castAdd b u) ∧
        Fin.natAdd a v₁ = f (Fin.natAdd a v) ∧ E' u v = true := by
      intro u₁ v₁ h
      have hrel : BipartiteCount.bipartiteRel a b E' (f.symm (Fin.castAdd b u₁))
          (f.symm (Fin.natAdd a v₁)) := by
        rw [← he, f.apply_symm_apply, f.apply_symm_apply]
        exact (bipartiteRel_low_high E u₁ v₁).mpr h
      obtain ⟨u, v, hu, hv, hE⟩ := exists_edge_of_bipartiteRel hrel
        (fun hh => hlow u₁ v₁ (f.symm.injective hh))
      exact ⟨u, v, by rw [hu, f.apply_symm_apply], by rw [hv, f.apply_symm_apply], hE⟩
    obtain ⟨σ, hσ, hσ'⟩ := exists_perm_of_partial_match (Fin.castAdd b)
      (Fin.castAdd_injective a b) f (fun u => ∃ v, E' u v = true) (fun u => ∃ v, E u v = true)
      (fun u ⟨v, h⟩ => let ⟨u₁, v₁, h1, _, h3⟩ := fwd u v h; ⟨u₁, ⟨v₁, h3⟩, h1⟩)
      (fun u₁ ⟨v₁, h⟩ => let ⟨u, v, h1, _, h3⟩ := bwd u₁ v₁ h; ⟨u, ⟨v, h3⟩, h1⟩)
    obtain ⟨τ, hτ, hτ'⟩ := exists_perm_of_partial_match (Fin.natAdd a)
      (Fin.natAdd_injective b a) f (fun v => ∃ u, E' u v = true) (fun v => ∃ u, E u v = true)
      (fun v ⟨u, h⟩ => let ⟨u₁, v₁, _, h2, h3⟩ := fwd u v h; ⟨v₁, ⟨u₁, h3⟩, h2⟩)
      (fun v₁ ⟨u₁, h⟩ => let ⟨u, v, _, h2, h3⟩ := bwd u₁ v₁ h; ⟨v, ⟨u, h3⟩, h2⟩)
    refine ⟨σ, τ, fun u v => Bool.eq_iff_iff.mpr ?_⟩
    by_cases hu : ∃ v, E' u v = true
    · by_cases hv : ∃ u, E' u v = true
      · rw [← bipartiteRel_low_high E', ← he, ← hσ u hu, ← hτ v hv, bipartiteRel_low_high]
      · exact ⟨fun h => absurd ⟨u, h⟩ hv, fun h => absurd ⟨σ u, h⟩ (hτ' v hv)⟩
    · exact ⟨fun h => absurd ⟨v, h⟩ hu, fun h => absurd ⟨τ v, h⟩ (hσ' u hu)⟩
  · rintro ⟨σ, τ, h⟩
    let f : Equiv.Perm (Fin (a + b)) :=
      finSumFinEquiv.symm.trans ((Equiv.sumCongr σ τ).trans finSumFinEquiv)
    have hfl : ∀ u, f (Fin.castAdd b u) = Fin.castAdd b (σ u) := fun u => by simp [f]
    have hfr : ∀ v, f (Fin.natAdd a v) = Fin.natAdd a (τ v) := fun v => by simp [f]
    refine ⟨(⟨f, ?_⟩ : @OrderIso _ _ (bipartitePartialOrder a b x).toLE
      (bipartitePartialOrder a b y).toLE)⟩
    intro i j
    change BipartiteCount.bipartiteRel a b (BipartiteCount.finToBipartiteMatrix a b y) (f i) (f j) ↔
      BipartiteCount.bipartiteRel a b (BipartiteCount.finToBipartiteMatrix a b x) i j
    rw [hEx, hEy]
    by_cases hij : i = j
    · subst hij
      exact ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl⟩
    constructor
    · intro hr
      obtain ⟨u, v, hu, hv, hE⟩ := exists_edge_of_bipartiteRel hr (fun hh => hij (f.injective hh))
      have hi : i = Fin.castAdd b (σ.symm u) := f.injective (by rw [hfl, σ.apply_symm_apply, hu])
      have hj : j = Fin.natAdd a (τ.symm v) := f.injective (by rw [hfr, τ.apply_symm_apply, hv])
      rw [hi, hj, bipartiteRel_low_high, h, σ.apply_symm_apply, τ.apply_symm_apply]
      exact hE
    · intro hr
      obtain ⟨u, v, rfl, rfl, hE⟩ := exists_edge_of_bipartiteRel hr hij
      rw [hfl, hfr, bipartiteRel_low_high, ← h]
      exact hE

theorem mem_unlabeledBipartiteCausets_iff (a b : ℕ) (c : UnlabeledCauset (a + b)) :
    c ∈ unlabeledBipartiteCausets a b ↔
      ∃ P : PartialOrder (Fin (a + b)), Quotient.mk (orderIsoSetoid (a + b)) P = c ∧
        ∀ i j, P.lt i j → i.val < a ∧ a ≤ j.val := by
  classical
  have hmem : c ∈ unlabeledBipartiteCausets a b ↔ ∃ x,
      Quotient.mk (orderIsoSetoid (a + b)) (bipartitePartialOrder a b x) = c :=
    Finset.mem_image.trans
      ⟨fun ⟨x, _, h⟩ => ⟨x, h⟩, fun ⟨x, h⟩ => ⟨x, Finset.mem_univ _, h⟩⟩
  rw [hmem]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨_, rfl, fun i j hlt => ?_⟩
    rcases hlt with ⟨h | ⟨hi, hj, _⟩, hn⟩
    · exact absurd (Or.inl h.symm) hn
    · exact ⟨hi, hj⟩
  · rintro ⟨P, rfl, hP⟩
    have hbij : Function.Bijective (BipartiteCount.finToBipartiteMatrix a b) :=
      (Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun _ _ h => BipartiteCount.finToBipartiteMatrix_injective a b h, by
          simp [← pow_mul, Nat.mul_comm]⟩
    obtain ⟨x, hx⟩ := hbij.2 fun u v => decide (P.le (Fin.castAdd b u) (Fin.natAdd a v))
    refine ⟨x, congrArg _ (PartialOrder.ext fun i j => ?_)⟩
    change BipartiteCount.bipartiteRel a b (BipartiteCount.finToBipartiteMatrix a b x) i j ↔
      P.le i j
    rw [hx]
    by_cases hij : i = j
    · subst hij
      exact ⟨fun _ => P.le_refl i, fun _ => Or.inl rfl⟩
    constructor
    · intro hr
      obtain ⟨u, v, rfl, rfl, hE⟩ := exists_edge_of_bipartiteRel hr hij
      exact of_decide_eq_true hE
    · intro hle
      have hlt : P.lt i j :=
        (P.lt_iff_le_not_ge i j).mpr ⟨hle, fun hge => hij (P.le_antisymm i j hle hge)⟩
      obtain ⟨hi, hj⟩ := hP i j hlt
      refine Or.inr ⟨hi, hj, decide_eq_true ?_⟩
      have hj' : Fin.natAdd a (⟨j.val - a, by omega⟩ : Fin b) = j :=
        Fin.ext (by simp only [Fin.val_natAdd]; omega)
      rw [hj']
      exact hle

theorem unlabeled_bipartite_causet_card_mul_factorials_ge (a b : ℕ) :
    2 ^ (a * b) ≤ (unlabeledBipartiteCausets a b).card * (a.factorial * b.factorial) := by
  classical
  have h := Finset.card_le_mul_card_image (β := UnlabeledCauset (a + b))
    (f := fun idx => Quotient.mk (orderIsoSetoid (a + b)) (bipartitePartialOrder a b idx))
    (Finset.univ : Finset (Fin (2 ^ (a * b)))) (a.factorial * b.factorial) ?_
  · have hcard : (Finset.univ : Finset (Fin (2 ^ (a * b)))).card = 2 ^ (a * b) := by
      rw [Finset.card_univ, Fintype.card_fin]
    rw [Nat.mul_comm (unlabeledBipartiteCausets a b).card]
    exact hcard.symm.trans_le h
  · intro c hc
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hc
    let M := BipartiteCount.finToBipartiteMatrix a b
    have hM : Function.Injective M := fun _ _ h =>
      BipartiteCount.finToBipartiteMatrix_injective a b h
    let G : Equiv.Perm (Fin a) × Equiv.Perm (Fin b) → Fin a → Fin b → Bool :=
      fun p u v => M y (p.1 u) (p.2 v)
    rw [← Finset.card_image_of_injective _ hM]
    calc
      _ ≤ (Finset.univ.image G).card := by
        refine Finset.card_le_card fun N hN => ?_
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hN
        obtain ⟨σ, τ, h⟩ := (orderIsoRel_bipartitePartialOrder_iff a b x y).mp
          (Quotient.exact (Finset.mem_filter.mp hx).2)
        exact Finset.mem_image.mpr ⟨(σ, τ), Finset.mem_univ _, by
          funext u v; exact (h u v).symm⟩
      _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin a) × Equiv.Perm (Fin b))).card :=
        Finset.card_image_le
      _ = a.factorial * b.factorial := by
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_perm,
          Fintype.card_fin, Fintype.card_fin]

theorem unlabeled_bipartite_causet_card_ge_div_factorials (a b : ℕ) :
    ((2 : ℝ) ^ (a * b)) / ((a.factorial : ℝ) * (b.factorial : ℝ)) ≤
      ((unlabeledBipartiteCausets a b).card : ℝ) := by
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast unlabeled_bipartite_causet_card_mul_factorials_ge a b

theorem unlabeled_bipartite_causet_card_mul_factorial_ge (a b : ℕ) :
    2 ^ (a * b) ≤ (unlabeledBipartiteCausets a b).card * (a + b).factorial :=
  (unlabeled_bipartite_causet_card_mul_factorials_ge a b).trans
    (Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.factorial_pos _)
      (Nat.factorial_mul_factorial_dvd_factorial_add a b)))

theorem unlabeled_bipartite_causet_card_lower_bound (a b : ℕ) :
    ((2 : ℝ) ^ (a * b)) / ((a + b).factorial : ℝ) ≤
      ((unlabeledBipartiteCausets a b).card : ℝ) := by
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast unlabeled_bipartite_causet_card_mul_factorial_ge a b

theorem unlabeled_bipartite_causet_card_pos (a b : ℕ) :
    0 < (unlabeledBipartiteCausets a b).card :=
  Nat.pos_of_mul_pos_right
    (lt_of_lt_of_le (by positivity) (unlabeled_bipartite_causet_card_mul_factorial_ge a b))

theorem unlabeled_bipartite_causet_card_le_labeled (a b : ℕ) :
    (unlabeledBipartiteCausets a b).card ≤ 2 ^ (a * b) := by
  classical
  exact Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])

theorem unlabeled_bipartite_causet_strictly_fewer_1_2 :
    (unlabeledBipartiteCausets 1 2).card < 2 ^ (1 * 2) := by
  classical
  have hiso : OrderIsoRel (1 + 2) (bipartitePartialOrder 1 2 ⟨1, by decide⟩)
      (bipartitePartialOrder 1 2 ⟨2, by decide⟩) :=
    (orderIsoRel_bipartitePartialOrder_iff 1 2 _ _).mpr
      ⟨Equiv.refl _, Equiv.swap 0 1, by decide⟩
  refine lt_of_le_of_ne (unlabeled_bipartite_causet_card_le_labeled 1 2) fun hcard => ?_
  have hinj := Finset.card_image_iff.mp
    (hcard.trans (Finset.card_univ.trans (Fintype.card_fin (2 ^ (1 * 2)))).symm)
  have h12 := hinj (Finset.mem_coe.mpr (Finset.mem_univ _))
    (Finset.mem_coe.mpr (Finset.mem_univ _)) (Quotient.sound hiso)
  exact absurd (congrArg Fin.val h12) (by decide)

theorem unlabeled_bipartite_causet_card_zero_left (b : ℕ) :
    (unlabeledBipartiteCausets 0 b).card = 1 := by
  have h1 := unlabeled_bipartite_causet_card_le_labeled 0 b
  have h2 := unlabeled_bipartite_causet_card_pos 0 b
  rw [Nat.zero_mul, pow_zero] at h1
  omega

private theorem half_le_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
  rw [Real.log_inv] at h
  linarith

private theorem log_factorial_le_quad (n : ℕ) (hn : 1 ≤ n) :
    Real.log (n.factorial : ℝ) ≤ ((n : ℝ) ^ 2) / 32 + 5 * (n : ℝ) := by
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpow : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by
    exact_mod_cast Nat.factorial_le_pow n
  have hlog1 : Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) :=
    (Real.log_le_log hfac_pos hpow).trans_eq (Real.log_pow (n : ℝ) n)
  have hsplit : Real.log (n : ℝ) = Real.log ((n : ℝ) / 32) + Real.log 32 := by
    rw [← Real.log_mul (by positivity) (by norm_num)]
    congr 1
    ring
  have hstep : Real.log ((n : ℝ) / 32) ≤ (n : ℝ) / 32 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hlog2_le : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog32 : Real.log 32 ≤ 5 := by
    have h32 : (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) := by norm_num
    rw [h32, Real.log_pow]
    push_cast
    linarith
  have hlogn : Real.log (n : ℝ) ≤ (n : ℝ) / 32 + 5 := by linarith
  nlinarith

theorem bekenstein_constrains_unlabeled_causet_size
    (R E hbar c : ℝ) (hhbar : 0 < hbar) (hc : 0 < c) :
    ∃ Nmax : ℕ, ∀ a b : ℕ, a ≤ b + 1 → b ≤ a + 1 →
      ∀ _hentropy : Real.log ((unlabeledBipartiteCausets a b).card : ℝ) * (hbar * c) ≤
        2 * Real.pi * R * E,
      a + b ≤ Nmax := by
  have hhc : (0 : ℝ) < hbar * c := mul_pos hhbar hc
  let B : ℝ := (2 * Real.pi * R * E) / (hbar * c)
  refine ⟨max 64 (Nat.ceil B + 1), ?_⟩
  intro a b hab hba hbek
  by_contra hgt
  have hn_gt : max 64 (Nat.ceil B + 1) < a + b := Nat.lt_of_not_ge hgt
  have hn64 : 64 ≤ a + b := le_trans (le_max_left _ _) (Nat.le_of_lt hn_gt)
  have hlog_le_B : Real.log ((unlabeledBipartiteCausets a b).card : ℝ) ≤ B :=
    (le_div_iff₀ hhc).mpr hbek
  have hfac_pos : (0 : ℝ) < ((a + b).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (a + b))
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (a * b) := by positivity
  have hlog_lb :
      ((a * b : ℕ) : ℝ) * Real.log 2 - Real.log ((a + b).factorial : ℝ) ≤
        Real.log ((unlabeledBipartiteCausets a b).card : ℝ) := by
    have h1 := Real.log_le_log (div_pos hpow_pos hfac_pos)
      (unlabeled_bipartite_causet_card_lower_bound a b)
    rwa [Real.log_div (ne_of_gt hpow_pos) (ne_of_gt hfac_pos), Real.log_pow] at h1
  have hfac_ub := log_factorial_le_quad (a + b) (by omega)
  have hab_sq : (((a + b : ℕ) : ℝ) ^ 2 - 1) ≤ 4 * ((a * b : ℕ) : ℝ) := by
    have h1 : (a : ℝ) ≤ (b : ℝ) + 1 := by exact_mod_cast hab
    have h2 : (b : ℝ) ≤ (a : ℝ) + 1 := by exact_mod_cast hba
    push_cast
    nlinarith
  have hlog2 := half_le_log_two
  have hab_nn : (0 : ℝ) ≤ ((a * b : ℕ) : ℝ) := Nat.cast_nonneg _
  have hprod_lb : (((a + b : ℕ) : ℝ) ^ 2 - 1) / 8 ≤ ((a * b : ℕ) : ℝ) * Real.log 2 := by
    nlinarith
  have hn_real64 : (64 : ℝ) ≤ ((a + b : ℕ) : ℝ) := by exact_mod_cast hn64
  have hceil_lt : B + 1 < ((a + b : ℕ) : ℝ) := by
    have hnat : Nat.ceil B + 1 < a + b := lt_of_le_of_lt (le_max_right _ _) hn_gt
    have hnat_r : ((Nat.ceil B : ℕ) : ℝ) + 1 < ((a + b : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith [Nat.le_ceil B]
  nlinarith

assert_pure_kernel orderIsoRel_bipartitePartialOrder_iff
assert_pure_kernel mem_unlabeledBipartiteCausets_iff
assert_pure_kernel unlabeled_bipartite_causet_card_mul_factorials_ge
assert_pure_kernel unlabeled_bipartite_causet_card_ge_div_factorials
assert_pure_kernel unlabeled_bipartite_causet_card_mul_factorial_ge
assert_pure_kernel unlabeled_bipartite_causet_card_lower_bound
assert_pure_kernel unlabeled_bipartite_causet_card_pos
assert_pure_kernel unlabeled_bipartite_causet_card_le_labeled
assert_pure_kernel unlabeled_bipartite_causet_strictly_fewer_1_2
assert_pure_kernel unlabeled_bipartite_causet_card_zero_left
assert_pure_kernel bekenstein_constrains_unlabeled_causet_size

end PhysProof.Pregeometry
