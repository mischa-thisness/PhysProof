import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.VectorMeasure.Basic
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Hahn
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.JordanSub
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Ordered
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Algebra.Order.Module.PositiveLinearMap
import Mathlib.Util.AssertNoSorry

/-! Signed Riesz — This file is the in-house build named in `PhysProof/Axioms/MathLibDebt.lean` as the retirement path for multivariate_continuous_to_shallow_relu_uat_axiom. -/

namespace PhysProof.SignedRiesz

open MeasureTheory

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  [MeasurableSpace K] [BorelSpace K]

example : ContinuousMap K ℝ = C(K, ℝ) := rfl

def bddPosPartSet (φ : C(K, ℝ) →L[ℝ] ℝ) (f : C(K, ℝ)) : Set ℝ :=
  { y | ∃ g : C(K, ℝ), (∀ x, 0 ≤ g x) ∧ (∀ x, g x ≤ f x) ∧ φ g = y }

lemma bddPosPartSet_zero_mem (φ : C(K, ℝ) →L[ℝ] ℝ) (f : C(K, ℝ))
    (hf : ∀ x, 0 ≤ f x) :
    (0 : ℝ) ∈ bddPosPartSet φ f := by
  refine ⟨0, ?_, ?_, ?_⟩
  · intro x; simp
  · intro x; simpa using hf x
  · exact map_zero φ

lemma bddPosPartSet_nonempty (φ : C(K, ℝ) →L[ℝ] ℝ) (f : C(K, ℝ))
    (hf : ∀ x, 0 ≤ f x) :
    (bddPosPartSet φ f).Nonempty :=
  ⟨0, bddPosPartSet_zero_mem φ f hf⟩

lemma bddPosPartSet_bddAbove (φ : C(K, ℝ) →L[ℝ] ℝ) (f : C(K, ℝ))
    (hf : ∀ x, 0 ≤ f x) :
    BddAbove (bddPosPartSet φ f) := by
  refine ⟨‖φ‖ * ‖f‖, ?_⟩
  rintro y ⟨g, hg_nn, hg_le, rfl⟩
  have h_norm_le : ‖g‖ ≤ ‖f‖ := by
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr ?_
    intro x
    have h_abs_g : |g x| = g x := abs_of_nonneg (hg_nn x)
    have h_abs_f : |f x| = f x := abs_of_nonneg (hf x)
    have h_le_f_norm : f x ≤ ‖f‖ := by
      have := f.norm_coe_le_norm x
      rw [Real.norm_eq_abs, h_abs_f] at this
      exact this
    have h_abs_g_le : |g x| ≤ ‖f‖ := by
      rw [h_abs_g]; exact (hg_le x).trans h_le_f_norm
    simpa [Real.norm_eq_abs] using h_abs_g_le
  calc φ g ≤ |φ g|        := le_abs_self _
    _ ≤ ‖φ‖ * ‖g‖         := by simpa [Real.norm_eq_abs] using φ.le_opNorm g
    _ ≤ ‖φ‖ * ‖f‖         := mul_le_mul_of_nonneg_left h_norm_le (norm_nonneg _)

noncomputable def bddPosPart (φ : C(K, ℝ) →L[ℝ] ℝ) (f : C(K, ℝ)) : ℝ :=
  sSup (bddPosPartSet φ f)

lemma bddPosPart_nonneg (φ : C(K, ℝ) →L[ℝ] ℝ) (f : C(K, ℝ))
    (hf : ∀ x, 0 ≤ f x) :
    0 ≤ bddPosPart φ f :=
  le_csSup (bddPosPartSet_bddAbove φ f hf) (bddPosPartSet_zero_mem φ f hf)

lemma bddPosPart_le_opNorm_mul_norm (φ : C(K, ℝ) →L[ℝ] ℝ) (f : C(K, ℝ))
    (hf : ∀ x, 0 ≤ f x) :
    bddPosPart φ f ≤ ‖φ‖ * ‖f‖ := by
  refine csSup_le (bddPosPartSet_nonempty φ f hf) ?_
  rintro y ⟨g, hg_nn, hg_le, rfl⟩
  have h_norm_le : ‖g‖ ≤ ‖f‖ := by
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr ?_
    intro x
    have h_abs_g : |g x| = g x := abs_of_nonneg (hg_nn x)
    have h_abs_f : |f x| = f x := abs_of_nonneg (hf x)
    have h_le_f_norm : f x ≤ ‖f‖ := by
      have := f.norm_coe_le_norm x
      rw [Real.norm_eq_abs, h_abs_f] at this
      exact this
    have h_abs_g_le : |g x| ≤ ‖f‖ := by
      rw [h_abs_g]; exact (hg_le x).trans h_le_f_norm
    simpa [Real.norm_eq_abs] using h_abs_g_le
  calc φ g ≤ |φ g|        := le_abs_self _
    _ ≤ ‖φ‖ * ‖g‖         := by simpa [Real.norm_eq_abs] using φ.le_opNorm g
    _ ≤ ‖φ‖ * ‖f‖         := mul_le_mul_of_nonneg_left h_norm_le (norm_nonneg _)

lemma bddPosPart_mono (φ : C(K, ℝ) →L[ℝ] ℝ) {f g : C(K, ℝ)}
    (hf : ∀ x, 0 ≤ f x) (hfg : ∀ x, f x ≤ g x) :
    bddPosPart φ f ≤ bddPosPart φ g := by
  have hg : ∀ x, 0 ≤ g x := fun x => (hf x).trans (hfg x)
  refine csSup_le_csSup (bddPosPartSet_bddAbove φ g hg)
    (bddPosPartSet_nonempty φ f hf) ?_
  rintro y ⟨h, hh_nn, hh_le, rfl⟩
  exact ⟨h, hh_nn, fun x => (hh_le x).trans (hfg x), rfl⟩

lemma bddPosPart_smul_nonneg (φ : C(K, ℝ) →L[ℝ] ℝ) (f : C(K, ℝ))
    {c : ℝ} (hc : 0 ≤ c) (hf : ∀ x, 0 ≤ f x) :
    bddPosPart φ (c • f) = c * bddPosPart φ f := by
  have h_cf_nn : ∀ x, 0 ≤ (c • f) x := fun x => by
    change 0 ≤ c * f x
    exact mul_nonneg hc (hf x)
  apply le_antisymm
  ·
    refine csSup_le (bddPosPartSet_nonempty φ (c • f) h_cf_nn) ?_
    rintro y ⟨g, hg_nn, hg_le, rfl⟩
    rcases hc.eq_or_lt with hc_eq | hc_pos
    ·
      have hc0 : c = 0 := hc_eq.symm
      have hg_eq_zero : g = 0 := by
        ext x
        have h_le_zero : g x ≤ 0 :=
          calc g x ≤ (c • f) x := hg_le x
            _ = c * f x := rfl
            _ = 0 := by rw [hc0]; ring
        exact le_antisymm h_le_zero (hg_nn x)
      rw [hg_eq_zero, map_zero, hc0, zero_mul]
    ·
      have hc_ne : c ≠ 0 := ne_of_gt hc_pos
      have hc_inv_nn : 0 ≤ c⁻¹ := (inv_pos.mpr hc_pos).le
      let h := c⁻¹ • g
      have h_nn : ∀ x, 0 ≤ h x := fun x => by
        change 0 ≤ c⁻¹ * g x
        exact mul_nonneg hc_inv_nn (hg_nn x)
      have h_le_f : ∀ x, h x ≤ f x := fun x => by
        have hgle : g x ≤ c * f x := hg_le x
        change c⁻¹ * g x ≤ f x
        calc c⁻¹ * g x
            ≤ c⁻¹ * (c * f x) := mul_le_mul_of_nonneg_left hgle hc_inv_nn
          _ = f x := by field_simp
      have h_phi_le : φ h ≤ bddPosPart φ f :=
        le_csSup (bddPosPartSet_bddAbove φ f hf) ⟨h, h_nn, h_le_f, rfl⟩
      have h_g_eq : g = c • h := by
        ext x
        change g x = c * (c⁻¹ * g x)
        rw [← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul]
      have h_phi_eq : φ g = c * φ h := by
        rw [h_g_eq, map_smul]; rfl
      rw [h_phi_eq]
      exact mul_le_mul_of_nonneg_left h_phi_le hc
  ·
    rcases hc.eq_or_lt with hc_eq | hc_pos
    · have hc0 : c = 0 := hc_eq.symm
      subst hc0
      rw [zero_mul]
      exact bddPosPart_nonneg φ (0 • f) h_cf_nn
    · have h_div : bddPosPart φ f ≤ bddPosPart φ (c • f) / c := by
        refine csSup_le (bddPosPartSet_nonempty φ f hf) ?_
        rintro y ⟨h, hh_nn, hh_le, rfl⟩
        rw [le_div_iff₀ hc_pos]
        refine le_csSup (bddPosPartSet_bddAbove φ (c • f) h_cf_nn) ?_
        refine ⟨c • h, ?_, ?_, ?_⟩
        · intro x; change 0 ≤ c * h x; exact mul_nonneg hc (hh_nn x)
        · intro x; change c * h x ≤ c * f x
          exact mul_le_mul_of_nonneg_left (hh_le x) hc
        · rw [map_smul, smul_eq_mul, mul_comm]
      calc c * bddPosPart φ f
          ≤ c * (bddPosPart φ (c • f) / c) :=
            mul_le_mul_of_nonneg_left h_div hc
        _ = bddPosPart φ (c • f) := by field_simp

lemma bddPosPart_superadditive (φ : C(K, ℝ) →L[ℝ] ℝ) {f g : C(K, ℝ)}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    bddPosPart φ f + bddPosPart φ g ≤ bddPosPart φ (f + g) := by
  have h_fg_nn : ∀ x, 0 ≤ (f + g) x := fun x => by
    change 0 ≤ f x + g x
    exact add_nonneg (hf x) (hg x)
  have h_le : bddPosPart φ f ≤ bddPosPart φ (f + g) - bddPosPart φ g := by
    refine csSup_le (bddPosPartSet_nonempty φ f hf) ?_
    rintro y₁ ⟨h₁, hh₁_nn, hh₁_le, rfl⟩
    rw [le_sub_iff_add_le]
    have h_g_le : bddPosPart φ g ≤ bddPosPart φ (f + g) - φ h₁ := by
      refine csSup_le (bddPosPartSet_nonempty φ g hg) ?_
      rintro y₂ ⟨h₂, hh₂_nn, hh₂_le, rfl⟩
      rw [le_sub_iff_add_le']
      refine le_csSup (bddPosPartSet_bddAbove φ (f + g) h_fg_nn) ?_
      refine ⟨h₁ + h₂, ?_, ?_, ?_⟩
      · intro x
        change 0 ≤ h₁ x + h₂ x
        exact add_nonneg (hh₁_nn x) (hh₂_nn x)
      · intro x
        change h₁ x + h₂ x ≤ f x + g x
        exact add_le_add (hh₁_le x) (hh₂_le x)
      · rw [map_add]
    linarith
  linarith

lemma bddPosPart_subadditive (φ : C(K, ℝ) →L[ℝ] ℝ) {f g : C(K, ℝ)}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    bddPosPart φ (f + g) ≤ bddPosPart φ f + bddPosPart φ g := by
  have h_fg_nn : ∀ x, 0 ≤ (f + g) x := fun x => by
    change 0 ≤ f x + g x
    exact add_nonneg (hf x) (hg x)
  refine csSup_le (bddPosPartSet_nonempty φ (f + g) h_fg_nn) ?_
  rintro y ⟨h, hh_nn, hh_le, rfl⟩
  let h₁ : C(K, ℝ) := h ⊓ f
  let h₂ : C(K, ℝ) := h - h₁
  have hh₁_nn : ∀ x, 0 ≤ h₁ x := fun x => by
    change 0 ≤ h x ⊓ f x
    exact le_min (hh_nn x) (hf x)
  have hh₁_le : ∀ x, h₁ x ≤ f x := fun x => by
    change h x ⊓ f x ≤ f x
    exact min_le_right _ _
  have hh₁_le_h : ∀ x, h₁ x ≤ h x := fun x => by
    change h x ⊓ f x ≤ h x
    exact min_le_left _ _
  have hh₂_nn : ∀ x, 0 ≤ h₂ x := fun x => by
    change 0 ≤ h x - h₁ x
    linarith [hh₁_le_h x]
  have hh₂_le : ∀ x, h₂ x ≤ g x := fun x => by
    change h x - h₁ x ≤ g x
    have hh_le_x : h x ≤ f x + g x := hh_le x
    rcases le_total (h x) (f x) with h_lo | h_hi
    ·
      have h₁_eq : h₁ x = h x := by
        change h x ⊓ f x = h x; exact min_eq_left h_lo
      rw [h₁_eq]; linarith [hg x]
    ·
      have h₁_eq : h₁ x = f x := by
        change h x ⊓ f x = f x; exact min_eq_right h_hi
      rw [h₁_eq]; linarith
  have h_split : h = h₁ + h₂ := by
    ext x
    change h x = h₁ x + (h x - h₁ x)
    ring
  have h_phi_eq : φ h = φ h₁ + φ h₂ := by
    conv_lhs => rw [h_split]
    rw [map_add]
  have h_phi₁_le : φ h₁ ≤ bddPosPart φ f :=
    le_csSup (bddPosPartSet_bddAbove φ f hf) ⟨h₁, hh₁_nn, hh₁_le, rfl⟩
  have h_phi₂_le : φ h₂ ≤ bddPosPart φ g :=
    le_csSup (bddPosPartSet_bddAbove φ g hg) ⟨h₂, hh₂_nn, hh₂_le, rfl⟩
  rw [h_phi_eq]
  linarith

lemma bddPosPart_add (φ : C(K, ℝ) →L[ℝ] ℝ) {f g : C(K, ℝ)}
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    bddPosPart φ (f + g) = bddPosPart φ f + bddPosPart φ g :=
  le_antisymm (bddPosPart_subadditive φ hf hg) (bddPosPart_superadditive φ hf hg)

lemma bddPosPart_decomp_well_defined (φ : C(K, ℝ) →L[ℝ] ℝ)
    {f₁ f₂ g₁ g₂ : C(K, ℝ)}
    (hf₁ : ∀ x, 0 ≤ f₁ x) (hf₂ : ∀ x, 0 ≤ f₂ x)
    (hg₁ : ∀ x, 0 ≤ g₁ x) (hg₂ : ∀ x, 0 ≤ g₂ x)
    (hfg : f₁ - f₂ = g₁ - g₂) :
    bddPosPart φ f₁ - bddPosPart φ f₂ = bddPosPart φ g₁ - bddPosPart φ g₂ := by
  have h_add_eq : f₁ + g₂ = g₁ + f₂ := by
    have := hfg
    linear_combination this
  have h₁ : bddPosPart φ (f₁ + g₂) = bddPosPart φ f₁ + bddPosPart φ g₂ :=
    bddPosPart_add φ hf₁ hg₂
  have h₂ : bddPosPart φ (g₁ + f₂) = bddPosPart φ g₁ + bddPosPart φ f₂ :=
    bddPosPart_add φ hg₁ hf₂
  have : bddPosPart φ f₁ + bddPosPart φ g₂ = bddPosPart φ g₁ + bddPosPart φ f₂ := by
    rw [← h₁, ← h₂, h_add_eq]
  linarith

noncomputable def posPart (f : C(K, ℝ)) : C(K, ℝ) := f ⊔ 0

noncomputable def negPart (f : C(K, ℝ)) : C(K, ℝ) := (-f) ⊔ 0

lemma posPart_apply (f : C(K, ℝ)) (x : K) : (posPart f) x = f x ⊔ 0 := rfl

lemma negPart_apply (f : C(K, ℝ)) (x : K) : (negPart f) x = (-f x) ⊔ 0 := rfl

lemma posPart_nonneg (f : C(K, ℝ)) (x : K) : 0 ≤ (posPart f) x := by
  rw [posPart_apply]
  exact le_sup_right

lemma negPart_nonneg (f : C(K, ℝ)) (x : K) : 0 ≤ (negPart f) x := by
  rw [negPart_apply]
  exact le_sup_right

lemma posPart_sub_negPart (f : C(K, ℝ)) : posPart f - negPart f = f := by
  ext x
  change (posPart f) x - (negPart f) x = f x
  rw [posPart_apply, negPart_apply]
  by_cases h : 0 ≤ f x
  ·
    have h_neg : -f x ≤ 0 := neg_nonpos.mpr h
    rw [sup_eq_left.mpr h, sup_eq_right.mpr h_neg, sub_zero]
  ·
    have h_lt : f x < 0 := lt_of_not_ge h
    have h_neg_nn : 0 ≤ -f x := neg_nonneg.mpr h_lt.le
    rw [sup_eq_right.mpr h_lt.le, sup_eq_left.mpr h_neg_nn]
    ring

lemma posPart_neg (f : C(K, ℝ)) : posPart (-f) = negPart f := rfl

lemma negPart_neg (f : C(K, ℝ)) : negPart (-f) = posPart f := by
  ext x
  change (- (-f)) x ⊔ 0 = f x ⊔ 0
  rw [neg_neg]

private lemma mul_sup_zero_of_nonneg {c : ℝ} (hc : 0 ≤ c) (a : ℝ) :
    c * (a ⊔ 0) = (c * a) ⊔ 0 := by
  by_cases ha : 0 ≤ a
  · rw [sup_eq_left.mpr ha, sup_eq_left.mpr (mul_nonneg hc ha)]
  · have ha_lt : a < 0 := lt_of_not_ge ha
    have h_ca_nonpos : c * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc ha_lt.le
    rw [sup_eq_right.mpr ha_lt.le, sup_eq_right.mpr h_ca_nonpos, mul_zero]

lemma posPart_smul_nonneg {c : ℝ} (hc : 0 ≤ c) (f : C(K, ℝ)) :
    posPart (c • f) = c • posPart f := by
  ext x
  change (c * f x) ⊔ 0 = c * (f x ⊔ 0)
  rw [mul_sup_zero_of_nonneg hc]

lemma negPart_smul_nonneg {c : ℝ} (hc : 0 ≤ c) (f : C(K, ℝ)) :
    negPart (c • f) = c • negPart f := by
  ext x
  change (-(c * f x)) ⊔ 0 = c * ((-f x) ⊔ 0)
  rw [mul_sup_zero_of_nonneg hc, mul_neg]

noncomputable def bddPosPartExt (φ : C(K, ℝ) →L[ℝ] ℝ)
    (f : C(K, ℝ)) : ℝ :=
  bddPosPart φ (posPart f) - bddPosPart φ (negPart f)

lemma bddPosPartExt_add (φ : C(K, ℝ) →L[ℝ] ℝ) (f g : C(K, ℝ)) :
    bddPosPartExt φ (f + g) = bddPosPartExt φ f + bddPosPartExt φ g := by
  have h_decomp : posPart (f + g) - negPart (f + g)
                = (posPart f + posPart g) - (negPart f + negPart g) := by
    have hfg : posPart (f + g) - negPart (f + g) = f + g :=
      posPart_sub_negPart (f + g)
    have hf : posPart f - negPart f = f := posPart_sub_negPart f
    have hg : posPart g - negPart g = g := posPart_sub_negPart g
    linear_combination hfg - hf - hg
  have h_pos_g_nn : ∀ x, 0 ≤ (posPart f + posPart g) x := fun x => by
    change 0 ≤ (posPart f) x + (posPart g) x
    exact add_nonneg (posPart_nonneg f x) (posPart_nonneg g x)
  have h_neg_g_nn : ∀ x, 0 ≤ (negPart f + negPart g) x := fun x => by
    change 0 ≤ (negPart f) x + (negPart g) x
    exact add_nonneg (negPart_nonneg f x) (negPart_nonneg g x)
  have h_well : bddPosPart φ (posPart (f + g))
                  - bddPosPart φ (negPart (f + g))
              = bddPosPart φ (posPart f + posPart g)
                  - bddPosPart φ (negPart f + negPart g) :=
    bddPosPart_decomp_well_defined φ
      (posPart_nonneg (f + g)) (negPart_nonneg (f + g))
      h_pos_g_nn h_neg_g_nn h_decomp
  rw [bddPosPart_add φ (posPart_nonneg f) (posPart_nonneg g),
      bddPosPart_add φ (negPart_nonneg f) (negPart_nonneg g)] at h_well
  unfold bddPosPartExt
  linarith

lemma bddPosPartExt_smul (φ : C(K, ℝ) →L[ℝ] ℝ) (c : ℝ) (f : C(K, ℝ)) :
    bddPosPartExt φ (c • f) = c * bddPosPartExt φ f := by
  rcases lt_or_ge c 0 with hc_neg | hc_nn
  ·
    set d : ℝ := -c with hd_def
    have hd_pos : 0 < d := neg_pos.mpr hc_neg
    have hd_nn : 0 ≤ d := hd_pos.le
    have hcd : c = -d := by simp [hd_def]
    have h_smul_neg : c • f = -(d • f) := by
      rw [hcd, neg_smul]
    have h_pos_cf : posPart (c • f) = d • negPart f := by
      rw [h_smul_neg, posPart_neg, negPart_smul_nonneg hd_nn]
    have h_neg_cf : negPart (c • f) = d • posPart f := by
      rw [h_smul_neg, negPart_neg, posPart_smul_nonneg hd_nn]
    unfold bddPosPartExt
    rw [h_pos_cf, h_neg_cf,
        bddPosPart_smul_nonneg φ (negPart f) hd_nn (negPart_nonneg f),
        bddPosPart_smul_nonneg φ (posPart f) hd_nn (posPart_nonneg f),
        hcd]
    ring
  ·
    have h_pos_cf : posPart (c • f) = c • posPart f :=
      posPart_smul_nonneg hc_nn f
    have h_neg_cf : negPart (c • f) = c • negPart f :=
      negPart_smul_nonneg hc_nn f
    unfold bddPosPartExt
    rw [h_pos_cf, h_neg_cf,
        bddPosPart_smul_nonneg φ (posPart f) hc_nn (posPart_nonneg f),
        bddPosPart_smul_nonneg φ (negPart f) hc_nn (negPart_nonneg f)]
    ring

lemma posPart_norm_le (f : C(K, ℝ)) : ‖posPart f‖ ≤ ‖f‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr ?_
  intro x
  have h_le_abs : (posPart f) x ≤ |f x| := by
    rw [posPart_apply]
    by_cases hfx : 0 ≤ f x
    · rw [sup_eq_left.mpr hfx, abs_of_nonneg hfx]
    · have hfx_neg : f x < 0 := lt_of_not_ge hfx
      rw [sup_eq_right.mpr hfx_neg.le, abs_of_neg hfx_neg]
      exact neg_nonneg.mpr hfx_neg.le
  have h_abs_le_norm : |f x| ≤ ‖f‖ := by
    have := f.norm_coe_le_norm x
    rw [Real.norm_eq_abs] at this
    exact this
  have h_pos_nn : 0 ≤ (posPart f) x := posPart_nonneg f x
  rw [Real.norm_eq_abs, abs_of_nonneg h_pos_nn]
  exact le_trans h_le_abs h_abs_le_norm

lemma negPart_norm_le (f : C(K, ℝ)) : ‖negPart f‖ ≤ ‖f‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr ?_
  intro x
  have h_le_abs : (negPart f) x ≤ |f x| := by
    rw [negPart_apply]
    by_cases hfx : 0 ≤ -f x
    ·
      rw [sup_eq_left.mpr hfx]
      have : f x ≤ 0 := neg_nonneg.mp hfx
      rw [abs_of_nonpos this]
    · have h_lt : -f x < 0 := lt_of_not_ge hfx
      have h_fx_nn : 0 ≤ f x := neg_nonpos.mp h_lt.le
      rw [sup_eq_right.mpr h_lt.le, abs_of_nonneg h_fx_nn]
      exact h_fx_nn
  have h_abs_le_norm : |f x| ≤ ‖f‖ := by
    have := f.norm_coe_le_norm x
    rw [Real.norm_eq_abs] at this
    exact this
  have h_neg_nn : 0 ≤ (negPart f) x := negPart_nonneg f x
  rw [Real.norm_eq_abs, abs_of_nonneg h_neg_nn]
  exact le_trans h_le_abs h_abs_le_norm

lemma bddPosPartExt_abs_le (φ : C(K, ℝ) →L[ℝ] ℝ) (f : C(K, ℝ)) :
    |bddPosPartExt φ f| ≤ 2 * ‖φ‖ * ‖f‖ := by
  have h_pos : 0 ≤ bddPosPart φ (posPart f) :=
    bddPosPart_nonneg φ (posPart f) (posPart_nonneg f)
  have h_neg : 0 ≤ bddPosPart φ (negPart f) :=
    bddPosPart_nonneg φ (negPart f) (negPart_nonneg f)
  have h_pos_le : bddPosPart φ (posPart f) ≤ ‖φ‖ * ‖f‖ :=
    le_trans (bddPosPart_le_opNorm_mul_norm φ (posPart f) (posPart_nonneg f))
             (mul_le_mul_of_nonneg_left (posPart_norm_le f) (norm_nonneg _))
  have h_neg_le : bddPosPart φ (negPart f) ≤ ‖φ‖ * ‖f‖ :=
    le_trans (bddPosPart_le_opNorm_mul_norm φ (negPart f) (negPart_nonneg f))
             (mul_le_mul_of_nonneg_left (negPart_norm_le f) (norm_nonneg _))
  have h_diff : -(2 * ‖φ‖ * ‖f‖) ≤ bddPosPartExt φ f ∧
                bddPosPartExt φ f ≤ 2 * ‖φ‖ * ‖f‖ := by
    unfold bddPosPartExt
    refine ⟨?_, ?_⟩ <;> linarith
  exact abs_le.mpr h_diff

noncomputable def bddPosPartExtL (φ : C(K, ℝ) →L[ℝ] ℝ) :
    C(K, ℝ) →ₗ[ℝ] ℝ where
  toFun := bddPosPartExt φ
  map_add' := bddPosPartExt_add φ
  map_smul' c f := by
    change bddPosPartExt φ (c • f) = c • bddPosPartExt φ f
    rw [bddPosPartExt_smul]
    rfl

noncomputable def bddPosPartExtCLM (φ : C(K, ℝ) →L[ℝ] ℝ) :
    C(K, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous (bddPosPartExtL φ) (2 * ‖φ‖) (by
    intro f
    change ‖bddPosPartExt φ f‖ ≤ 2 * ‖φ‖ * ‖f‖
    rw [Real.norm_eq_abs]
    exact bddPosPartExt_abs_le φ f)

@[simp] lemma bddPosPartExtCLM_apply (φ : C(K, ℝ) →L[ℝ] ℝ)
    (f : C(K, ℝ)) :
    (bddPosPartExtCLM φ) f = bddPosPartExt φ f := rfl

lemma posPart_of_nonneg {f : C(K, ℝ)} (hf : ∀ x, 0 ≤ f x) :
    posPart f = f := by
  ext x
  rw [posPart_apply, sup_eq_left.mpr (hf x)]

lemma negPart_of_nonneg {f : C(K, ℝ)} (hf : ∀ x, 0 ≤ f x) :
    negPart f = 0 := by
  ext x
  rw [negPart_apply]
  have : -f x ≤ 0 := neg_nonpos.mpr (hf x)
  rw [sup_eq_right.mpr this]
  rfl

lemma bddPosPart_zero (φ : C(K, ℝ) →L[ℝ] ℝ) :
    bddPosPart φ (0 : C(K, ℝ)) = 0 := by
  have h_zero_nn : ∀ x, 0 ≤ (0 : C(K, ℝ)) x := fun x => le_refl 0
  apply le_antisymm
  · refine csSup_le (bddPosPartSet_nonempty φ 0 h_zero_nn) ?_
    rintro y ⟨g, hg_nn, hg_le, rfl⟩
    have hg_eq : g = 0 := by
      ext x
      have h_le : g x ≤ 0 := by
        have := hg_le x
        change g x ≤ 0
        simpa using this
      exact le_antisymm h_le (hg_nn x)
    rw [hg_eq, map_zero]
  · exact bddPosPart_nonneg φ 0 h_zero_nn

lemma bddPosPartExtCLM_nonneg (φ : C(K, ℝ) →L[ℝ] ℝ) {f : C(K, ℝ)}
    (hf : ∀ x, 0 ≤ f x) :
    0 ≤ bddPosPartExtCLM φ f := by
  rw [bddPosPartExtCLM_apply]
  unfold bddPosPartExt
  rw [posPart_of_nonneg hf, negPart_of_nonneg hf, bddPosPart_zero, sub_zero]
  exact bddPosPart_nonneg φ f hf

lemma bddPosPartExtCLM_mono (φ : C(K, ℝ) →L[ℝ] ℝ) {f g : C(K, ℝ)}
    (hfg : ∀ x, f x ≤ g x) :
    bddPosPartExtCLM φ f ≤ bddPosPartExtCLM φ g := by
  have h_diff_nn : ∀ x, 0 ≤ (g - f) x := fun x => by
    change 0 ≤ g x - f x
    linarith [hfg x]
  have h_diff_pos : 0 ≤ bddPosPartExtCLM φ (g - f) :=
    bddPosPartExtCLM_nonneg φ h_diff_nn
  have h_map_sub : bddPosPartExtCLM φ (g - f) =
                   bddPosPartExtCLM φ g - bddPosPartExtCLM φ f := by
    rw [map_sub]
  linarith [h_diff_pos, h_map_sub]

lemma phi_mem_bddPosPartSet (φ : C(K, ℝ) →L[ℝ] ℝ) {f : C(K, ℝ)}
    (hf : ∀ x, 0 ≤ f x) :
    φ f ∈ bddPosPartSet φ f :=
  ⟨f, hf, fun x => le_refl (f x), rfl⟩

lemma phi_le_bddPosPart (φ : C(K, ℝ) →L[ℝ] ℝ) {f : C(K, ℝ)}
    (hf : ∀ x, 0 ≤ f x) :
    φ f ≤ bddPosPart φ f :=
  le_csSup (bddPosPartSet_bddAbove φ f hf) (phi_mem_bddPosPartSet φ hf)

noncomputable def bddNegPartExtCLM (φ : C(K, ℝ) →L[ℝ] ℝ) :
    C(K, ℝ) →L[ℝ] ℝ :=
  bddPosPartExtCLM φ - φ

lemma phi_eq_bddPosPartExtCLM_sub_bddNegPartExtCLM
    (φ : C(K, ℝ) →L[ℝ] ℝ) :
    φ = bddPosPartExtCLM φ - bddNegPartExtCLM φ := by
  unfold bddNegPartExtCLM
  rw [sub_sub_cancel]

lemma bddNegPartExtCLM_nonneg (φ : C(K, ℝ) →L[ℝ] ℝ) {f : C(K, ℝ)}
    (hf : ∀ x, 0 ≤ f x) :
    0 ≤ bddNegPartExtCLM φ f := by
  unfold bddNegPartExtCLM
  rw [ContinuousLinearMap.sub_apply, bddPosPartExtCLM_apply]
  unfold bddPosPartExt
  rw [posPart_of_nonneg hf, negPart_of_nonneg hf, bddPosPart_zero, sub_zero]
  linarith [phi_le_bddPosPart φ hf]

private lemma zero_le_iff_pointwise (f : C(K, ℝ)) :
    0 ≤ f ↔ ∀ x, 0 ≤ f x := by
  rw [ContinuousMap.le_def]
  simp

noncomputable def bddPosPartExtPLM (φ : C(K, ℝ) →L[ℝ] ℝ) :
    C(K, ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk (bddPosPartExtL φ) (by
    intro f g hfg
    rw [ContinuousMap.le_def] at hfg
    exact bddPosPartExtCLM_mono φ hfg)

@[simp] lemma bddPosPartExtPLM_apply (φ : C(K, ℝ) →L[ℝ] ℝ)
    (f : C(K, ℝ)) :
    (bddPosPartExtPLM φ) f = bddPosPartExt φ f := rfl

lemma bddNegPartExtCLM_mono (φ : C(K, ℝ) →L[ℝ] ℝ) {f g : C(K, ℝ)}
    (hfg : ∀ x, f x ≤ g x) :
    bddNegPartExtCLM φ f ≤ bddNegPartExtCLM φ g := by
  have h_diff_nn : ∀ x, 0 ≤ (g - f) x := fun x => by
    change 0 ≤ g x - f x
    linarith [hfg x]
  have h_diff_pos : 0 ≤ bddNegPartExtCLM φ (g - f) :=
    bddNegPartExtCLM_nonneg φ h_diff_nn
  have h_map_sub : bddNegPartExtCLM φ (g - f) =
                   bddNegPartExtCLM φ g - bddNegPartExtCLM φ f := by
    rw [map_sub]
  linarith

noncomputable def bddNegPartExtPLM (φ : C(K, ℝ) →L[ℝ] ℝ) :
    C(K, ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk (bddNegPartExtCLM φ).toLinearMap (by
    intro f g hfg
    rw [ContinuousMap.le_def] at hfg
    exact bddNegPartExtCLM_mono φ hfg)

open scoped CompactlySupported

noncomputable def bddPosPartExtPLMcs (φ : C(K, ℝ) →L[ℝ] ℝ) :
    C_c(K, ℝ) →ₚ[ℝ] ℝ where
  toFun f := bddPosPartExt φ f.toContinuousMap
  map_add' f g := by
    change bddPosPartExt φ (f + g).toContinuousMap =
           bddPosPartExt φ f.toContinuousMap +
             bddPosPartExt φ g.toContinuousMap
    have h_add : (f + g).toContinuousMap =
                 f.toContinuousMap + g.toContinuousMap := by
      ext x; rfl
    rw [h_add, bddPosPartExt_add φ]
  map_smul' c f := by
    change bddPosPartExt φ (c • f).toContinuousMap =
           c • bddPosPartExt φ f.toContinuousMap
    have h_smul : (c • f).toContinuousMap = c • f.toContinuousMap := by
      ext x; rfl
    rw [h_smul, bddPosPartExt_smul]
    rfl
  monotone' f g hfg := by
    apply bddPosPartExtCLM_mono φ
    intro x
    exact hfg x

noncomputable def bddNegPartExtPLMcs (φ : C(K, ℝ) →L[ℝ] ℝ) :
    C_c(K, ℝ) →ₚ[ℝ] ℝ where
  toFun f := bddNegPartExtCLM φ f.toContinuousMap
  map_add' f g := by
    change bddNegPartExtCLM φ (f + g).toContinuousMap =
           bddNegPartExtCLM φ f.toContinuousMap +
             bddNegPartExtCLM φ g.toContinuousMap
    have h_add : (f + g).toContinuousMap =
                 f.toContinuousMap + g.toContinuousMap := by
      ext x; rfl
    rw [h_add, map_add]
  map_smul' c f := by
    change bddNegPartExtCLM φ (c • f).toContinuousMap =
           c • bddNegPartExtCLM φ f.toContinuousMap
    have h_smul : (c • f).toContinuousMap = c • f.toContinuousMap := by
      ext x; rfl
    rw [h_smul, map_smul]
  monotone' f g hfg := by
    apply bddNegPartExtCLM_mono φ
    intro x
    exact hfg x

variable [LocallyCompactSpace K]

noncomputable def signedRieszPosMeasure
    (φ : C(K, ℝ) →L[ℝ] ℝ) : MeasureTheory.Measure K :=
  RealRMK.rieszMeasure (bddPosPartExtPLMcs φ)

noncomputable def signedRieszNegMeasure
    (φ : C(K, ℝ) →L[ℝ] ℝ) : MeasureTheory.Measure K :=
  RealRMK.rieszMeasure (bddNegPartExtPLMcs φ)

instance signedRieszPosMeasure_isFiniteMeasure
    (φ : C(K, ℝ) →L[ℝ] ℝ) :
    IsFiniteMeasure (signedRieszPosMeasure φ) := by
  unfold signedRieszPosMeasure
  infer_instance

instance signedRieszNegMeasure_isFiniteMeasure
    (φ : C(K, ℝ) →L[ℝ] ℝ) :
    IsFiniteMeasure (signedRieszNegMeasure φ) := by
  unfold signedRieszNegMeasure
  infer_instance

noncomputable def signedRieszMeasure
    (φ : C(K, ℝ) →L[ℝ] ℝ) : SignedMeasure K :=
  (signedRieszPosMeasure φ).toSignedMeasure
    - (signedRieszNegMeasure φ).toSignedMeasure

lemma signedRieszPosMeasure_integral
    (φ : C(K, ℝ) →L[ℝ] ℝ) (f : C(K, ℝ)) :
    ∫ x, f x ∂(signedRieszPosMeasure φ) = bddPosPartExt φ f := by
  unfold signedRieszPosMeasure
  convert RealRMK.integral_rieszMeasure
            (bddPosPartExtPLMcs φ)
            (CompactlySupportedContinuousMap.continuousMapEquiv f) using 2 <;> rfl

lemma signedRieszNegMeasure_integral
    (φ : C(K, ℝ) →L[ℝ] ℝ) (f : C(K, ℝ)) :
    ∫ x, f x ∂(signedRieszNegMeasure φ) = bddNegPartExtCLM φ f := by
  unfold signedRieszNegMeasure
  convert RealRMK.integral_rieszMeasure
            (bddNegPartExtPLMcs φ)
            (CompactlySupportedContinuousMap.continuousMapEquiv f) using 2 <;> rfl

private lemma integral_sub_measure_swap {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : α → ℝ} (hμ : Integrable f μ) (hν : Integrable f ν) :
    ∫ x, f x ∂(μ - ν) - ∫ x, f x ∂(ν - μ) = ∫ x, f x ∂μ - ∫ x, f x ∂ν := by
  have h_meas_id : (μ - ν) + ν = μ + (ν - μ) := by
    rw [← Measure.toSignedMeasure_eq_toSignedMeasure_iff]
    rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add]
    exact ((sub_eq_sub_iff_add_eq_add).mp
      Measure.sub_toSignedMeasure_eq_toSignedMeasure_sub).symm
  have hμ_sub : Integrable f (μ - ν) := hμ.mono_measure Measure.sub_le
  have hν_sub : Integrable f (ν - μ) := hν.mono_measure Measure.sub_le
  have h_int_id : ∫ x, f x ∂((μ - ν) + ν) = ∫ x, f x ∂(μ + (ν - μ)) := by
    rw [h_meas_id]
  rw [MeasureTheory.integral_add_measure hμ_sub hν,
      MeasureTheory.integral_add_measure hμ hν_sub] at h_int_id
  linarith

theorem signed_riesz_representation_exists
    (φ : C(K, ℝ) →L[ℝ] ℝ) (f : C(K, ℝ)) :
    φ f = ∫ x, f x ∂((signedRieszMeasure φ).toJordanDecomposition.posPart)
            - ∫ x, f x ∂((signedRieszMeasure φ).toJordanDecomposition.negPart) := by
  have h_phi_decomp : φ f = bddPosPartExtCLM φ f - bddNegPartExtCLM φ f := by
    conv_lhs => rw [phi_eq_bddPosPartExtCLM_sub_bddNegPartExtCLM φ]
    rfl
  rw [h_phi_decomp, bddPosPartExtCLM_apply,
      ← signedRieszPosMeasure_integral φ f, ← signedRieszNegMeasure_integral φ f]
  have h_int_pos : Integrable (fun x => f x) (signedRieszPosMeasure φ) :=
    BoundedContinuousFunction.integrable _ (BoundedContinuousFunction.mkOfCompact f)
  have h_int_neg : Integrable (fun x => f x) (signedRieszNegMeasure φ) :=
    BoundedContinuousFunction.integrable _ (BoundedContinuousFunction.mkOfCompact f)
  unfold signedRieszMeasure
  rw [Measure.toJordanDecomposition_toSignedMeasure_sub,
      Measure.jordanDecompositionOfToSignedMeasureSub_posPart,
      Measure.jordanDecompositionOfToSignedMeasureSub_negPart]
  exact (integral_sub_measure_swap h_int_pos h_int_neg).symm

theorem signed_riesz_representation
    [TopologicalSpace.PseudoMetrizableSpace K]
    (φ : C(K, ℝ) →L[ℝ] ℝ) :
    ∃! μ : SignedMeasure K, ∀ f : C(K, ℝ),
      φ f = ∫ x, f x ∂(μ.toJordanDecomposition.posPart)
              - ∫ x, f x ∂(μ.toJordanDecomposition.negPart) := by
  refine ⟨signedRieszMeasure φ, fun f => signed_riesz_representation_exists φ f, ?_⟩
  intro μ' hμ'
  have h_int_eq : ∀ f : C(K, ℝ),
      ∫ x, f x ∂(μ'.toJordanDecomposition.posPart)
        - ∫ x, f x ∂(μ'.toJordanDecomposition.negPart)
      = ∫ x, f x ∂((signedRieszMeasure φ).toJordanDecomposition.posPart)
        - ∫ x, f x ∂((signedRieszMeasure φ).toJordanDecomposition.negPart) := by
    intro f
    rw [← hμ' f, ← signed_riesz_representation_exists φ f]
  have h_int_add : ∀ f : C(K, ℝ),
      ∫ x, f x ∂(μ'.toJordanDecomposition.posPart
                  + (signedRieszMeasure φ).toJordanDecomposition.negPart)
      = ∫ x, f x ∂(μ'.toJordanDecomposition.negPart
                    + (signedRieszMeasure φ).toJordanDecomposition.posPart) := by
    intro f
    have hf := h_int_eq f
    have h_int_mp : Integrable (fun x => f x) (μ'.toJordanDecomposition.posPart) :=
      BoundedContinuousFunction.integrable _ (BoundedContinuousFunction.mkOfCompact f)
    have h_int_mn : Integrable (fun x => f x) (μ'.toJordanDecomposition.negPart) :=
      BoundedContinuousFunction.integrable _ (BoundedContinuousFunction.mkOfCompact f)
    have h_int_sp : Integrable (fun x => f x)
        ((signedRieszMeasure φ).toJordanDecomposition.posPart) :=
      BoundedContinuousFunction.integrable _ (BoundedContinuousFunction.mkOfCompact f)
    have h_int_sn : Integrable (fun x => f x)
        ((signedRieszMeasure φ).toJordanDecomposition.negPart) :=
      BoundedContinuousFunction.integrable _ (BoundedContinuousFunction.mkOfCompact f)
    rw [MeasureTheory.integral_add_measure h_int_mp h_int_sn,
        MeasureTheory.integral_add_measure h_int_mn h_int_sp]
    linarith
  have h_meas_eq :
      μ'.toJordanDecomposition.posPart
        + (signedRieszMeasure φ).toJordanDecomposition.negPart
      = μ'.toJordanDecomposition.negPart
        + (signedRieszMeasure φ).toJordanDecomposition.posPart := by
    apply MeasureTheory.Measure.ext_of_integral_eq_on_compactlySupported
    intro fc
    have h := h_int_add (CompactlySupportedContinuousMap.continuousMapEquiv.symm fc)
    convert h using 2 <;> rfl
  have h_signed :
      μ'.toJordanDecomposition.toSignedMeasure
      = (signedRieszMeasure φ).toJordanDecomposition.toSignedMeasure := by
    change μ'.toJordanDecomposition.posPart.toSignedMeasure
            - μ'.toJordanDecomposition.negPart.toSignedMeasure
          = (signedRieszMeasure φ).toJordanDecomposition.posPart.toSignedMeasure
            - (signedRieszMeasure φ).toJordanDecomposition.negPart.toSignedMeasure
    rw [sub_eq_sub_iff_add_eq_add]
    rw [← Measure.toSignedMeasure_add, ← Measure.toSignedMeasure_add]
    exact Measure.toSignedMeasure_congr (h_meas_eq.trans (add_comm _ _))
  calc μ' = μ'.toJordanDecomposition.toSignedMeasure :=
        (MeasureTheory.SignedMeasure.toSignedMeasure_toJordanDecomposition μ').symm
    _ = (signedRieszMeasure φ).toJordanDecomposition.toSignedMeasure := h_signed
    _ = signedRieszMeasure φ :=
        MeasureTheory.SignedMeasure.toSignedMeasure_toJordanDecomposition _

theorem signed_riesz_nonzero_measure
    (φ : C(K, ℝ) →L[ℝ] ℝ) (hφ : φ ≠ 0) :
    ∃ μ : SignedMeasure K, μ ≠ 0 ∧
      ∀ f : C(K, ℝ),
        φ f = ∫ x, f x ∂(μ.toJordanDecomposition.posPart)
                - ∫ x, f x ∂(μ.toJordanDecomposition.negPart) := by
  refine ⟨signedRieszMeasure φ, ?_, fun f => signed_riesz_representation_exists φ f⟩
  intro h_zero
  apply hφ
  ext f
  have hf := signed_riesz_representation_exists φ f
  rw [h_zero] at hf
  simp [MeasureTheory.SignedMeasure.toJordanDecomposition_zero] at hf
  exact hf.trans (ContinuousLinearMap.zero_apply f).symm

end PhysProof.SignedRiesz

namespace PhysProof.SignedRiesz
assert_no_sorry signed_riesz_nonzero_measure
assert_no_sorry signed_riesz_representation
end PhysProof.SignedRiesz
