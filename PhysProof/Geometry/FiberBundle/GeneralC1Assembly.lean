import PhysProof.Geometry.FiberBundle.PlaquetteModel
import PhysProof.Geometry.FiberBundle.DerivativeExtraction
import PhysProof.Geometry.FiberBundle.CubicRateRefuted
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! The general C1 identification, — road-002 U6b-general-c1 — the road's target claim, closed. -/

namespace PhysProof
namespace UnitaryBundleLift

open Set Identification SecondOrder

namespace SecondOrder

def cubicCoeff (ρA μA κA ρB μB κB : ℝ) : ℝ :=
  ρB + ρA + μA * κB + κA * μB + μA * ρB + κA * ρB + ρA * μB
    + ρA * κB + κA * κB + ρA * ρB

theorem cubicCoeff_nonneg {ρA μA κA ρB μB κB : ℝ}
    (hρA : 0 ≤ ρA) (hμA : 0 ≤ μA) (hκA : 0 ≤ κA)
    (hρB : 0 ≤ ρB) (hμB : 0 ≤ μB) (hκB : 0 ≤ κB) :
    0 ≤ cubicCoeff ρA μA κA ρB μB κB := by
  rw [cubicCoeff]; positivity

theorem prodErr2_mono {rA mA qA rB mB qB rA' mA' qA' rB' mB' qB' : ℝ}
    (h0rA : 0 ≤ rA) (h0mA : 0 ≤ mA) (h0qA : 0 ≤ qA)
    (h0rB : 0 ≤ rB) (h0mB : 0 ≤ mB) (h0qB : 0 ≤ qB)
    (hrA : rA ≤ rA') (hmA : mA ≤ mA') (hqA : qA ≤ qA')
    (hrB : rB ≤ rB') (hmB : mB ≤ mB') (hqB : qB ≤ qB') :
    prodErr2 rA mA qA rB mB qB ≤ prodErr2 rA' mA' qA' rB' mB' qB' := by
  have h0rA' : 0 ≤ rA' := h0rA.trans hrA
  have h0mA' : 0 ≤ mA' := h0mA.trans hmA
  have h0qA' : 0 ≤ qA' := h0qA.trans hqA
  have h0rB' : 0 ≤ rB' := h0rB.trans hrB
  have h0mB' : 0 ≤ mB' := h0mB.trans hmB
  have h0qB' : 0 ≤ qB' := h0qB.trans hqB
  rw [prodErr2, prodErr2]
  gcongr <;> assumption

theorem prodErr2_nonneg {rA mA qA rB mB qB : ℝ}
    (h0rA : 0 ≤ rA) (h0mA : 0 ≤ mA) (h0qA : 0 ≤ qA)
    (h0rB : 0 ≤ rB) (h0mB : 0 ≤ mB) (h0qB : 0 ≤ qB) :
    0 ≤ prodErr2 rA mA qA rB mB qB := by
  rw [prodErr2]; positivity

theorem prodErr2_le_cubic {ρA μA κA ρB μB κB ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hρA : 0 ≤ ρA) (hμA : 0 ≤ μA) (hκA : 0 ≤ κA)
    (hρB : 0 ≤ ρB) (hμB : 0 ≤ μB) (hκB : 0 ≤ κB) :
    prodErr2 (ρA * ε ^ 3) (μA * ε) (κA * ε ^ 2)
        (ρB * ε ^ 3) (μB * ε) (κB * ε ^ 2)
      ≤ cubicCoeff ρA μA κA ρB μB κB * ε ^ 3 := by
  have h4 : ε ^ 4 ≤ ε ^ 3 := pow_le_pow_of_le_one hε0 hε1 (by norm_num)
  have h5 : ε ^ 5 ≤ ε ^ 3 := pow_le_pow_of_le_one hε0 hε1 (by norm_num)
  have h6 : ε ^ 6 ≤ ε ^ 3 := pow_le_pow_of_le_one hε0 hε1 (by norm_num)
  calc prodErr2 (ρA * ε ^ 3) (μA * ε) (κA * ε ^ 2)
          (ρB * ε ^ 3) (μB * ε) (κB * ε ^ 2)
      = ρB * ε ^ 3 + ρA * ε ^ 3 + (μA * κB) * ε ^ 3 + (κA * μB) * ε ^ 3
        + (μA * ρB) * ε ^ 4 + (κA * ρB) * ε ^ 5 + (ρA * μB) * ε ^ 4
        + (ρA * κB) * ε ^ 5 + (κA * κB) * ε ^ 4 + (ρA * ρB) * ε ^ 6 := by
        rw [prodErr2]; ring
    _ ≤ ρB * ε ^ 3 + ρA * ε ^ 3 + (μA * κB) * ε ^ 3 + (κA * μB) * ε ^ 3
        + (μA * ρB) * ε ^ 3 + (κA * ρB) * ε ^ 3 + (ρA * μB) * ε ^ 3
        + (ρA * κB) * ε ^ 3 + (κA * κB) * ε ^ 3 + (ρA * ρB) * ε ^ 3 := by
        gcongr
    _ = cubicCoeff ρA μA κA ρB μB κB * ε ^ 3 := by rw [cubicCoeff]; ring

end SecondOrder

namespace PlanarConnection

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
  [StarRing 𝔸] [StarModule ℝ 𝔸] [ContinuousStar 𝔸]

theorem exists_plaquetteErr_bound (N b : ℝ) (hN : 0 ≤ N) (hb : 0 ≤ b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
      plaquetteErr N b ε ≤ K * ε ^ 3 := by
  set ρ : ℝ := b ^ 3 * (N * Real.exp b) with hρdef
  have hρ : 0 ≤ ρ := by rw [hρdef]; positivity
  have hb2 : (0 : ℝ) ≤ b ^ 2 := by positivity
  set C₁ : ℝ := SecondOrder.cubicCoeff ρ b (b ^ 2) ρ b (b ^ 2) with hC₁def
  have hC₁ : 0 ≤ C₁ := by
    rw [hC₁def]; exact SecondOrder.cubicCoeff_nonneg hρ hb hb2 hρ hb hb2
  set C₂ : ℝ := SecondOrder.cubicCoeff C₁ (2 * b) (3 * b ^ 2) ρ b (b ^ 2)
    with hC₂def
  have hC₂ : 0 ≤ C₂ := by
    rw [hC₂def]
    exact SecondOrder.cubicCoeff_nonneg hC₁ (by linarith) (by positivity)
      hρ hb hb2
  set C₃ : ℝ := SecondOrder.cubicCoeff C₂ (3 * b) (6 * b ^ 2) ρ b (b ^ 2)
    with hC₃def
  have hC₃ : 0 ≤ C₃ := by
    rw [hC₃def]
    exact SecondOrder.cubicCoeff_nonneg hC₂ (by linarith) (by positivity)
      hρ hb hb2
  refine ⟨C₃, hC₃, fun ε hε0 hε1 => ?_⟩
  have hε3 : (0 : ℝ) ≤ ε ^ 3 := by positivity
  have hε2 : (0 : ℝ) ≤ ε ^ 2 := by positivity
  have hr₀ : b ^ 3 * (N * Real.exp (b * ε)) * ε ^ 3 ≤ ρ * ε ^ 3 := by
    rw [hρdef]
    have hexp : Real.exp (b * ε) ≤ Real.exp b :=
      Real.exp_le_exp.mpr (by nlinarith)
    have : b ^ 3 * (N * Real.exp (b * ε)) ≤ b ^ 3 * (N * Real.exp b) := by
      have h3 : (0 : ℝ) ≤ b ^ 3 := by positivity
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hexp hN) h3
    exact mul_le_mul_of_nonneg_right this hε3
  have hr₀nn : (0 : ℝ) ≤ b ^ 3 * (N * Real.exp (b * ε)) * ε ^ 3 := by positivity
  have hm₀nn : (0 : ℝ) ≤ b * ε := by positivity
  have hq₀nn : (0 : ℝ) ≤ b ^ 2 * ε ^ 2 := by positivity
  have hlev1 :
      prodErr2 (b ^ 3 * (N * Real.exp (b * ε)) * ε ^ 3) (b * ε) (b ^ 2 * ε ^ 2)
          (b ^ 3 * (N * Real.exp (b * ε)) * ε ^ 3) (b * ε) (b ^ 2 * ε ^ 2)
        ≤ C₁ * ε ^ 3 := by
    refine le_trans (SecondOrder.prodErr2_mono hr₀nn hm₀nn hq₀nn hr₀nn hm₀nn
      hq₀nn hr₀ le_rfl le_rfl hr₀ le_rfl le_rfl) ?_
    rw [hC₁def]
    exact SecondOrder.prodErr2_le_cubic hε0 hε1 hρ hb hb2 hρ hb hb2
  have hlev1nn :
      (0 : ℝ) ≤ prodErr2 (b ^ 3 * (N * Real.exp (b * ε)) * ε ^ 3) (b * ε)
        (b ^ 2 * ε ^ 2) (b ^ 3 * (N * Real.exp (b * ε)) * ε ^ 3) (b * ε)
        (b ^ 2 * ε ^ 2) :=
    SecondOrder.prodErr2_nonneg hr₀nn hm₀nn hq₀nn hr₀nn hm₀nn hq₀nn
  have hm₁ : b * ε + b * ε ≤ (2 * b) * ε := le_of_eq (by ring)
  have hq₁ : b ^ 2 * ε ^ 2 + b ^ 2 * ε ^ 2 + b * ε * (b * ε)
      ≤ (3 * b ^ 2) * ε ^ 2 := le_of_eq (by ring)
  have hm₁nn : (0 : ℝ) ≤ b * ε + b * ε := by positivity
  have hq₁nn : (0 : ℝ) ≤ b ^ 2 * ε ^ 2 + b ^ 2 * ε ^ 2 + b * ε * (b * ε) := by
    positivity
  have hlev2 :
      prodErr2
          (prodErr2 (b ^ 3 * (N * Real.exp (b * ε)) * ε ^ 3) (b * ε)
            (b ^ 2 * ε ^ 2) (b ^ 3 * (N * Real.exp (b * ε)) * ε ^ 3) (b * ε)
            (b ^ 2 * ε ^ 2))
          (b * ε + b * ε)
          (b ^ 2 * ε ^ 2 + b ^ 2 * ε ^ 2 + b * ε * (b * ε))
          (b ^ 3 * (N * Real.exp (b * ε)) * ε ^ 3) (b * ε) (b ^ 2 * ε ^ 2)
        ≤ C₂ * ε ^ 3 := by
    refine le_trans (SecondOrder.prodErr2_mono hlev1nn hm₁nn hq₁nn hr₀nn hm₀nn
      hq₀nn hlev1 hm₁ hq₁ hr₀ le_rfl le_rfl) ?_
    rw [hC₂def]
    exact SecondOrder.prodErr2_le_cubic hε0 hε1 hC₁ (by linarith)
      (by positivity) hρ hb hb2
  have hlev2nn := SecondOrder.prodErr2_nonneg hlev1nn hm₁nn hq₁nn hr₀nn hm₀nn
    hq₀nn
  have hm₂ : b * ε + b * ε + b * ε ≤ (3 * b) * ε := le_of_eq (by ring)
  have hq₂ : b ^ 2 * ε ^ 2 + b ^ 2 * ε ^ 2 + b * ε * (b * ε) + b ^ 2 * ε ^ 2
      + (b * ε + b * ε) * (b * ε) ≤ (6 * b ^ 2) * ε ^ 2 := le_of_eq (by ring)
  have hm₂nn : (0 : ℝ) ≤ b * ε + b * ε + b * ε := by positivity
  have hq₂nn : (0 : ℝ) ≤ b ^ 2 * ε ^ 2 + b ^ 2 * ε ^ 2 + b * ε * (b * ε)
      + b ^ 2 * ε ^ 2 + (b * ε + b * ε) * (b * ε) := by positivity
  rw [plaquetteErr]
  refine le_trans (SecondOrder.prodErr2_mono hlev2nn hm₂nn hq₂nn hr₀nn hm₀nn
    hq₀nn hlev2 hm₂ hq₂ hr₀ le_rfl le_rfl) ?_
  rw [hC₃def]
  exact SecondOrder.prodErr2_le_cubic hε0 hε1 hC₂ (by linarith)
    (by positivity) hρ hb hb2

end PlanarConnection

section Helpers

variable {𝔸 : Type*} [NormedRing 𝔸]

theorem norm_mul_le_of {p q : 𝔸} {mp mq : ℝ} (hp : ‖p‖ ≤ mp) (hq : ‖q‖ ≤ mq) :
    ‖p * q‖ ≤ mp * mq :=
  (norm_mul_le p q).trans
    (mul_le_mul hp hq (norm_nonneg q) ((norm_nonneg p).trans hp))

theorem norm_lie_le_of {p q : 𝔸} {mp mq : ℝ} (hp : ‖p‖ ≤ mp) (hq : ‖q‖ ≤ mq) :
    ‖⁅p, q⁆‖ ≤ 2 * (mp * mq) := by
  rw [Ring.lie_def]
  calc ‖p * q - q * p‖ ≤ ‖p * q‖ + ‖q * p‖ := norm_sub_le _ _
    _ ≤ mp * mq + mq * mp :=
        add_le_add (norm_mul_le_of hp hq) (norm_mul_le_of hq hp)
    _ = 2 * (mp * mq) := by ring

end Helpers

namespace PlanarConnectionC1

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
  [StarRing 𝔸] [StarModule ℝ 𝔸] [ContinuousStar 𝔸] [NormedStarGroup 𝔸]

theorem generalC1_identification (P : PlanarConnectionC1 𝔸) :
    Identification.GeneralC1Identification P := by
  classical
  intro η hη
  set P₀ : PlanarConnection 𝔸 := P.toPlanarConnection with hP₀
  set b : ℝ := (P₀.bd : ℝ) with hbdef
  have hbnn : 0 ≤ b := by rw [hbdef]; exact P₀.bd.coe_nonneg
  have hbd₁ : ∀ s t, ‖P₀.A₁ s t‖ ≤ b := by
    intro s t; rw [hbdef, ← coe_nnnorm, NNReal.coe_le_coe]; exact P₀.bd₁ s t
  have hbd₂ : ∀ s t, ‖P₀.A₂ s t‖ ≤ b := by
    intro s t; rw [hbdef, ← coe_nnnorm, NNReal.coe_le_coe]; exact P₀.bd₂ s t
  obtain ⟨K, hKnn, hK⟩ :=
    PlanarConnection.exists_plaquetteErr_bound ‖(1 : 𝔸)‖ b (norm_nonneg _) hbnn
  set θ : ℝ := min 1 (η / (5 * (8 * b + 3))) with hθdef
  have hθpos : 0 < θ := by
    rw [hθdef]; exact lt_min one_pos (by positivity)
  have hθ1 : θ ≤ 1 := min_le_left _ _
  have hθb : θ * (8 * b + 3) ≤ η / 5 := by
    have h : θ ≤ η / (5 * (8 * b + 3)) := by rw [hθdef]; exact min_le_right _ _
    have hpos : (0 : ℝ) < 8 * b + 3 := by linarith
    have hid : (η / (5 * (8 * b + 3))) * (8 * b + 3) = η / 5 := by
      field_simp
    exact (mul_le_mul_of_nonneg_right h (by linarith)).trans (le_of_eq hid)
  set θ' : ℝ := η / (5 * (4 * b + 1)) with hθ'def
  have hθ'pos : 0 < θ' := by rw [hθ'def]; positivity
  have hθ'b : 4 * b * θ' ≤ η / 5 := by
    have hpos : (0 : ℝ) < 4 * b + 1 := by linarith
    have hcnn : (0 : ℝ) ≤ η / (5 * (4 * b + 1)) :=
      le_of_lt (div_pos hη (by positivity))
    have hid : (4 * b + 1) * (η / (5 * (4 * b + 1))) = η / 5 := by
      field_simp
    calc 4 * b * θ' = 4 * b * (η / (5 * (4 * b + 1))) := by rw [hθ'def]
      _ ≤ (4 * b + 1) * (η / (5 * (4 * b + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) hcnn
      _ = η / 5 := hid
  obtain ⟨δ₁, hδ₁, hLR⟩ := P₀.sqLR_small hθpos
  obtain ⟨δ₂, hδ₂, hUB⟩ := P₀.sqUB_small hθpos
  obtain ⟨δ₃, hδ₃, hbr⟩ :=
    P₀.bracket_extraction (div_pos hη (by norm_num : (0 : ℝ) < 5))
  obtain ⟨δ₄, hδ₄, hfo⟩ :=
    P.firstOrderTerm_extraction (div_pos hη (by norm_num : (0 : ℝ) < 5))
  obtain ⟨δ₅, hδ₅, hm₂⟩ :=
    PlanarConnection.corner_modulus (g := P₀.A₂) P₀.cont₂ (half_pos hθ'pos)
  obtain ⟨δ₆, hδ₆, hm₁⟩ :=
    PlanarConnection.corner_modulus (g := P₀.A₁) P₀.cont₁ (half_pos hθ'pos)
  set δ : ℝ := min (min (min δ₁ δ₂) (min δ₃ δ₄)) (min (min δ₅ δ₆)
    (min 1 (η / (5 * (K + 1))))) with hδdef
  have hδpos : 0 < δ := by
    rw [hδdef]
    exact lt_min (lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hδ₄))
      (lt_min (lt_min hδ₅ hδ₆) (lt_min one_pos (by positivity)))
  refine ⟨δ, hδpos, ?_⟩
  intro ε hε0 hεδ gb gr gt gl hgb hgr hgt hgl
  have hd₁ : ε ≤ δ₁ := hεδ.trans (le_trans (min_le_left _ _)
    (le_trans (min_le_left _ _) (min_le_left _ _)))
  have hd₂ : ε ≤ δ₂ := hεδ.trans (le_trans (min_le_left _ _)
    (le_trans (min_le_left _ _) (min_le_right _ _)))
  have hd₃ : ε ≤ δ₃ := hεδ.trans (le_trans (min_le_left _ _)
    (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hd₄ : ε ≤ δ₄ := hεδ.trans (le_trans (min_le_left _ _)
    (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hd₅ : ε ≤ δ₅ := hεδ.trans (le_trans (min_le_right _ _)
    (le_trans (min_le_left _ _) (min_le_left _ _)))
  have hd₆ : ε ≤ δ₆ := hεδ.trans (le_trans (min_le_right _ _)
    (le_trans (min_le_left _ _) (min_le_right _ _)))
  have hε1 : ε ≤ 1 := hεδ.trans (le_trans (min_le_right _ _)
    (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hεK : ε ≤ η / (5 * (K + 1)) := hεδ.trans (le_trans (min_le_right _ _)
    (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hε2 : (0 : ℝ) ≤ ε ^ 2 := by positivity
  obtain ⟨hbB, hbC, hbA⟩ := P₀.bottom_admissible
  obtain ⟨hrB, hrC, hrA⟩ := P₀.right_admissible ε
  obtain ⟨htB, htC, htA⟩ := P₀.top_admissible ε
  obtain ⟨hlB, hlC, hlA⟩ := P₀.left_admissible
  have coe : ∀ {f : ℝ → 𝔸}, (∀ u, ‖f u‖₊ ≤ P₀.bd) → ∀ u, ‖f u‖ ≤ b := by
    intro f h u
    rw [hbdef, ← coe_nnnorm, NNReal.coe_le_coe]
    exact h u
  have hbN := coe hbB
  have hrN := coe hrB
  have htN := coe htB
  have hlN := coe hlB
  have hbεnn : (0 : ℝ) ≤ b * ε := by positivity
  have hθεnn : (0 : ℝ) ≤ θ * ε := by positivity
  have hLb : ‖P₀.sqL ε‖ ≤ b * ε := by
    rw [PlanarConnection.sqL, hbdef]; exact P₀.norm_edge_le_bd hlN hε0
  have hUb : ‖P₀.sqU ε‖ ≤ b * ε := by
    rw [PlanarConnection.sqU, hbdef]; exact P₀.norm_edge_le_bd htN hε0
  have hRb : ‖P₀.sqR ε‖ ≤ b * ε := by
    rw [PlanarConnection.sqR, norm_neg, hbdef]; exact P₀.norm_edge_le_bd hrN hε0
  have hBb : ‖P₀.sqB ε‖ ≤ b * ε := by
    rw [PlanarConnection.sqB, norm_neg, hbdef]; exact P₀.norm_edge_le_bd hbN hε0
  have hlam : ‖P₀.sqL ε + P₀.sqR ε‖ ≤ θ * ε := hLR ε hε0 hd₁
  have hmu : ‖P₀.sqU ε + P₀.sqB ε‖ ≤ θ * ε := hUB ε hε0 hd₂
  have hbudget : PlanarConnection.plaquetteErr ‖(1 : 𝔸)‖ b ε ≤ η / 5 * ε ^ 2 := by
    refine (hK ε hε0 hε1).trans ?_
    have hcnn : (0 : ℝ) ≤ η / (5 * (K + 1)) := le_of_lt (div_pos hη (by positivity))
    have hid : (K + 1) * (η / (5 * (K + 1))) = η / 5 := by field_simp
    have hKε : K * ε ≤ η / 5 :=
      (mul_le_mul_of_nonneg_left hεK hKnn).trans
        ((mul_le_mul_of_nonneg_right (by linarith : K ≤ K + 1) hcnn).trans
          (le_of_eq hid))
    calc K * ε ^ 3 = K * ε * ε ^ 2 := by ring
      _ ≤ η / 5 * ε ^ 2 := mul_le_mul_of_nonneg_right hKε hε2
  have hPiece1 : ‖star (gl ε) * star (gt ε) * gr ε * gb ε
      - (1 + (P₀.sqL ε + P₀.sqU ε + P₀.sqR ε + P₀.sqB ε)
        + ((P₀.sqQL ε + P₀.sqQU ε + P₀.sqQR ε + P₀.sqQB ε)
          + (P₀.sqL ε * P₀.sqU ε + P₀.sqL ε * P₀.sqR ε + P₀.sqL ε * P₀.sqB ε
            + P₀.sqU ε * P₀.sqR ε + P₀.sqU ε * P₀.sqB ε
            + P₀.sqR ε * P₀.sqB ε)))‖ ≤ η / 5 * ε ^ 2 :=
    (P₀.norm_plaquette_sub_model_le hε0 hgb hgr hgt hgl).trans hbudget
  have hPiece2 : ‖(P₀.sqL ε + P₀.sqU ε + P₀.sqR ε + P₀.sqB ε)
      - ε ^ 2 • (P.d₂A₁ 0 0 - P.d₁A₂ 0 0)‖ ≤ η / 5 * ε ^ 2 := by
    have h := hfo ε ε hε0 hd₄ hε0 hd₄
    rw [P₀.sq_firstOrder_sum ε]
    have hsq : ε * ε = ε ^ 2 := by ring
    rw [hsq] at h
    exact h
  have hD₂ : ∀ t ∈ Icc (0 : ℝ) ε, ‖P₀.left t - P₀.right ε t‖ ≤ θ' := by
    intro t ht
    have ht' : |t| ≤ δ₅ := by
      rw [abs_of_nonneg ht.1]; exact ht.2.trans hd₅
    have h0 : ‖P₀.A₂ 0 t - P₀.A₂ 0 0‖ ≤ θ' / 2 :=
      hm₂ 0 t (by simpa using hδ₅.le) ht'
    have h1 : ‖P₀.A₂ ε t - P₀.A₂ 0 0‖ ≤ θ' / 2 :=
      hm₂ ε t (by rw [abs_of_nonneg hε0]; exact hd₅) ht'
    have hsplit : P₀.left t - P₀.right ε t
        = (P₀.A₂ 0 t - P₀.A₂ 0 0) - (P₀.A₂ ε t - P₀.A₂ 0 0) := by
      simp only [PlanarConnection.left, PlanarConnection.right]; abel
    rw [hsplit]
    refine (norm_sub_le _ _).trans ?_
    linarith
  have hD₁ : ∀ t ∈ Icc (0 : ℝ) ε, ‖P₀.top ε t - P₀.bottom t‖ ≤ θ' := by
    intro t ht
    have ht' : |t| ≤ δ₆ := by
      rw [abs_of_nonneg ht.1]; exact ht.2.trans hd₆
    have h0 : ‖P₀.A₁ t ε - P₀.A₁ 0 0‖ ≤ θ' / 2 :=
      hm₁ t ε ht' (by rw [abs_of_nonneg hε0]; exact hd₆)
    have h1 : ‖P₀.A₁ t 0 - P₀.A₁ 0 0‖ ≤ θ' / 2 :=
      hm₁ t 0 ht' (by simpa using hδ₆.le)
    have hsplit : P₀.top ε t - P₀.bottom t
        = (P₀.A₁ t ε - P₀.A₁ 0 0) - (P₀.A₁ t 0 - P₀.A₁ 0 0) := by
      simp only [PlanarConnection.top, PlanarConnection.bottom]; abel
    rw [hsplit]
    refine (norm_sub_le _ _).trans ?_
    linarith
  have hpairL : ‖P₀.sqQL ε + P₀.sqQR ε - P₀.sqL ε * P₀.sqL ε‖
      ≤ (b + b) * θ' * ε ^ 2 := by
    rw [PlanarConnection.sqQL, PlanarConnection.sqQR, PlanarConnection.sqL]
    exact norm_dysonPair_sub_sq_le hε0 hlC hrC hlN hrN hD₂
  have hpairU : ‖P₀.sqQU ε + P₀.sqQB ε - P₀.sqU ε * P₀.sqU ε‖
      ≤ (b + b) * θ' * ε ^ 2 := by
    rw [PlanarConnection.sqQU, PlanarConnection.sqQB, PlanarConnection.sqU]
    exact norm_dysonPair_sub_sq_le hε0 htC hbC htN hbN hD₁
  have hPiece3 : ‖(P₀.sqQL ε + P₀.sqQU ε + P₀.sqQR ε + P₀.sqQB ε)
      - (P₀.sqL ε * P₀.sqL ε + P₀.sqU ε * P₀.sqU ε)‖ ≤ η / 5 * ε ^ 2 := by
    have hsplit : (P₀.sqQL ε + P₀.sqQU ε + P₀.sqQR ε + P₀.sqQB ε)
        - (P₀.sqL ε * P₀.sqL ε + P₀.sqU ε * P₀.sqU ε)
        = (P₀.sqQL ε + P₀.sqQR ε - P₀.sqL ε * P₀.sqL ε)
          + (P₀.sqQU ε + P₀.sqQB ε - P₀.sqU ε * P₀.sqU ε) := by abel
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add hpairL hpairU).trans ?_
    have hcollect : (b + b) * θ' * ε ^ 2 + (b + b) * θ' * ε ^ 2
        = (4 * b * θ') * ε ^ 2 := by ring
    rw [hcollect]
    exact mul_le_mul_of_nonneg_right hθ'b hε2
  have hPiece4 : ‖⁅P₀.sqR ε, P₀.sqB ε⁆
      - ε ^ 2 • ⁅P₀.A₂ 0 0, P₀.A₁ 0 0⁆‖ ≤ η / 5 * ε ^ 2 := by
    have h := hbr ε ε hε0 hd₃ hε0 hd₃
    have hsq : ε * ε = ε ^ 2 := by ring
    rw [hsq] at h
    have hRB : ⁅P₀.sqR ε, P₀.sqB ε⁆
        = ⁅∫ τ in (0 : ℝ)..ε, P₀.A₂ ε τ, ∫ σ in (0 : ℝ)..ε, P₀.A₁ σ 0⁆ := by
      rw [PlanarConnection.sqR, PlanarConnection.sqB]
      simp only [PlanarConnection.right, PlanarConnection.bottom,
        Ring.lie_def]
      noncomm_ring
    rw [hRB]
    exact h
  have hPiece5 : ‖(⁅P₀.sqU ε + P₀.sqB ε, P₀.sqR ε⁆
        + (P₀.sqL ε + P₀.sqR ε) * (P₀.sqU ε + P₀.sqB ε)
        + (P₀.sqL ε + P₀.sqR ε) * P₀.sqR ε
        + (P₀.sqU ε + P₀.sqB ε) * P₀.sqB ε)
      + (((P₀.sqL ε + P₀.sqR ε) * P₀.sqL ε
            + P₀.sqL ε * (P₀.sqL ε + P₀.sqR ε)
            - (P₀.sqL ε + P₀.sqR ε) * (P₀.sqL ε + P₀.sqR ε))
          + ((P₀.sqU ε + P₀.sqB ε) * P₀.sqU ε
            + P₀.sqU ε * (P₀.sqU ε + P₀.sqB ε)
            - (P₀.sqU ε + P₀.sqB ε) * (P₀.sqU ε + P₀.sqB ε)))‖
      ≤ η / 5 * ε ^ 2 := by
    have hbnd : ‖(⁅P₀.sqU ε + P₀.sqB ε, P₀.sqR ε⁆
          + (P₀.sqL ε + P₀.sqR ε) * (P₀.sqU ε + P₀.sqB ε)
          + (P₀.sqL ε + P₀.sqR ε) * P₀.sqR ε
          + (P₀.sqU ε + P₀.sqB ε) * P₀.sqB ε)
        + (((P₀.sqL ε + P₀.sqR ε) * P₀.sqL ε
              + P₀.sqL ε * (P₀.sqL ε + P₀.sqR ε)
              - (P₀.sqL ε + P₀.sqR ε) * (P₀.sqL ε + P₀.sqR ε))
            + ((P₀.sqU ε + P₀.sqB ε) * P₀.sqU ε
              + P₀.sqU ε * (P₀.sqU ε + P₀.sqB ε)
              - (P₀.sqU ε + P₀.sqB ε) * (P₀.sqU ε + P₀.sqB ε)))‖
        ≤ (2 * ((θ * ε) * (b * ε)) + (θ * ε) * (θ * ε)
            + (θ * ε) * (b * ε) + (θ * ε) * (b * ε))
          + (((θ * ε) * (b * ε) + (b * ε) * (θ * ε) + (θ * ε) * (θ * ε))
            + ((θ * ε) * (b * ε) + (b * ε) * (θ * ε) + (θ * ε) * (θ * ε))) := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (norm_add_le _ _).trans (add_le_add ?_ (norm_mul_le_of hmu hBb))
        refine (norm_add_le _ _).trans (add_le_add ?_ (norm_mul_le_of hlam hRb))
        exact (norm_add_le _ _).trans
          (add_le_add (norm_lie_le_of hmu hRb) (norm_mul_le_of hlam hmu))
      · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · refine (norm_sub_le _ _).trans (add_le_add ?_ (norm_mul_le_of hlam hlam))
          exact (norm_add_le _ _).trans
            (add_le_add (norm_mul_le_of hlam hLb) (norm_mul_le_of hLb hlam))
        · refine (norm_sub_le _ _).trans (add_le_add ?_ (norm_mul_le_of hmu hmu))
          exact (norm_add_le _ _).trans
            (add_le_add (norm_mul_le_of hmu hUb) (norm_mul_le_of hUb hmu))
    refine hbnd.trans ?_
    have hcollect : (2 * ((θ * ε) * (b * ε)) + (θ * ε) * (θ * ε)
          + (θ * ε) * (b * ε) + (θ * ε) * (b * ε))
        + (((θ * ε) * (b * ε) + (b * ε) * (θ * ε) + (θ * ε) * (θ * ε))
          + ((θ * ε) * (b * ε) + (b * ε) * (θ * ε) + (θ * ε) * (θ * ε)))
        = (8 * θ * b + 3 * θ ^ 2) * ε ^ 2 := by ring
    rw [hcollect]
    refine mul_le_mul_of_nonneg_right ?_ hε2
    have hsq : 3 * θ ^ 2 ≤ 3 * θ := by nlinarith [hθpos.le, hθ1]
    calc 8 * θ * b + 3 * θ ^ 2 ≤ 8 * θ * b + 3 * θ := by linarith
      _ = θ * (8 * b + 3) := by ring
      _ ≤ η / 5 := hθb
  have hinner : ⁅P₀.A₂ 0 0, P₀.A₁ 0 0⁆
      + (P.d₂A₁ 0 0 - P.d₁A₂ 0 0) + P.F 0 0 = 0 := by
    have hF : P.F 0 0 = P.d₁A₂ 0 0 - P.d₂A₁ 0 0
        + (P₀.A₁ 0 0 * P₀.A₂ 0 0 - P₀.A₂ 0 0 * P₀.A₁ 0 0) := rfl
    rw [hF, Ring.lie_def]
    abel
  have hF0 : ε ^ 2 • ⁅P₀.A₂ 0 0, P₀.A₁ 0 0⁆
      + ε ^ 2 • (P.d₂A₁ 0 0 - P.d₁A₂ 0 0) + ε ^ 2 • P.F 0 0 = 0 := by
    rw [← smul_add, ← smul_add, hinner, smul_zero]
  have hcol := secondOrder_model_collapses_star (P₀.sqL ε) (P₀.sqU ε)
    (P₀.sqR ε) (P₀.sqB ε)
  have hcol' : ⁅P₀.sqR ε, P₀.sqB ε⁆
      + ((⁅P₀.sqU ε + P₀.sqB ε, P₀.sqR ε⁆
          + (P₀.sqL ε + P₀.sqR ε) * (P₀.sqU ε + P₀.sqB ε)
          + (P₀.sqL ε + P₀.sqR ε) * P₀.sqR ε
          + (P₀.sqU ε + P₀.sqB ε) * P₀.sqB ε)
        + (((P₀.sqL ε + P₀.sqR ε) * P₀.sqL ε
              + P₀.sqL ε * (P₀.sqL ε + P₀.sqR ε)
              - (P₀.sqL ε + P₀.sqR ε) * (P₀.sqL ε + P₀.sqR ε))
            + ((P₀.sqU ε + P₀.sqB ε) * P₀.sqU ε
              + P₀.sqU ε * (P₀.sqU ε + P₀.sqB ε)
              - (P₀.sqU ε + P₀.sqB ε) * (P₀.sqU ε + P₀.sqB ε))))
      = (P₀.sqL ε * P₀.sqL ε + P₀.sqU ε * P₀.sqU ε)
        + (P₀.sqL ε * P₀.sqU ε + P₀.sqL ε * P₀.sqR ε + P₀.sqL ε * P₀.sqB ε
          + P₀.sqU ε * P₀.sqR ε + P₀.sqU ε * P₀.sqB ε
          + P₀.sqR ε * P₀.sqB ε) := by
    linear_combination (norm := abel) -hcol
  have hkey : star (gl ε) * star (gt ε) * gr ε * gb ε - (1 - ε ^ 2 • P.F 0 0)
      = (star (gl ε) * star (gt ε) * gr ε * gb ε
          - (1 + (P₀.sqL ε + P₀.sqU ε + P₀.sqR ε + P₀.sqB ε)
            + ((P₀.sqQL ε + P₀.sqQU ε + P₀.sqQR ε + P₀.sqQB ε)
              + (P₀.sqL ε * P₀.sqU ε + P₀.sqL ε * P₀.sqR ε
                + P₀.sqL ε * P₀.sqB ε + P₀.sqU ε * P₀.sqR ε
                + P₀.sqU ε * P₀.sqB ε + P₀.sqR ε * P₀.sqB ε))))
        + ((P₀.sqL ε + P₀.sqU ε + P₀.sqR ε + P₀.sqB ε)
            - ε ^ 2 • (P.d₂A₁ 0 0 - P.d₁A₂ 0 0))
        + ((P₀.sqQL ε + P₀.sqQU ε + P₀.sqQR ε + P₀.sqQB ε)
            - (P₀.sqL ε * P₀.sqL ε + P₀.sqU ε * P₀.sqU ε))
        + (⁅P₀.sqR ε, P₀.sqB ε⁆ - ε ^ 2 • ⁅P₀.A₂ 0 0, P₀.A₁ 0 0⁆)
        + ((⁅P₀.sqU ε + P₀.sqB ε, P₀.sqR ε⁆
              + (P₀.sqL ε + P₀.sqR ε) * (P₀.sqU ε + P₀.sqB ε)
              + (P₀.sqL ε + P₀.sqR ε) * P₀.sqR ε
              + (P₀.sqU ε + P₀.sqB ε) * P₀.sqB ε)
            + (((P₀.sqL ε + P₀.sqR ε) * P₀.sqL ε
                  + P₀.sqL ε * (P₀.sqL ε + P₀.sqR ε)
                  - (P₀.sqL ε + P₀.sqR ε) * (P₀.sqL ε + P₀.sqR ε))
                + ((P₀.sqU ε + P₀.sqB ε) * P₀.sqU ε
                  + P₀.sqU ε * (P₀.sqU ε + P₀.sqB ε)
                  - (P₀.sqU ε + P₀.sqB ε) * (P₀.sqU ε + P₀.sqB ε)))) := by
    linear_combination (norm := abel) hF0 - hcol'
  rw [hkey]
  have hsum : η / 5 * ε ^ 2 + η / 5 * ε ^ 2 + η / 5 * ε ^ 2 + η / 5 * ε ^ 2
      + η / 5 * ε ^ 2 = η * ε ^ 2 := by ring
  refine le_trans ?_ (le_of_eq hsum)
  refine (norm_add_le _ _).trans (add_le_add ?_ hPiece5)
  refine (norm_add_le _ _).trans (add_le_add ?_ hPiece4)
  refine (norm_add_le _ _).trans (add_le_add ?_ hPiece3)
  exact (norm_add_le _ _).trans (add_le_add hPiece1 hPiece2)

end PlanarConnectionC1

section Instances

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
  [StarRing 𝔸] [StarModule ℝ 𝔸] [ContinuousStar 𝔸] [NormedStarGroup 𝔸]

theorem constPlanarC1_identification_via_general (a c : 𝔸)
    (ha : star a = -a) (hc : star c = -c) :
    Identification.GeneralC1Identification (constPlanarC1 a c ha hc) :=
  PlanarConnectionC1.generalC1_identification _

end Instances

theorem sqrtShear_identification_via_general :
    Identification.GeneralC1Identification Identification.sqrtShear :=
  PlanarConnectionC1.generalC1_identification _

example (a c : Quaternion ℝ) (ha : star a = -a) (hc : star c = -c) :
    (constPlanarC1 a c ha hc).F 0 0 = a * c - c * a :=
  constPlanarC1_F a c ha hc 0 0

end UnitaryBundleLift
end PhysProof

namespace PhysProof.UnitaryBundleLift
assert_no_sorry SecondOrder.prodErr2_le_cubic
assert_no_sorry PlanarConnection.exists_plaquetteErr_bound
assert_no_sorry PlanarConnectionC1.generalC1_identification
assert_no_sorry constPlanarC1_identification_via_general
assert_no_sorry sqrtShear_identification_via_general
end PhysProof.UnitaryBundleLift

namespace PhysProof.UnitaryBundleLift
assert_pure_kernel SecondOrder.prodErr2_le_cubic
assert_pure_kernel PlanarConnection.exists_plaquetteErr_bound
assert_pure_kernel PlanarConnectionC1.generalC1_identification
assert_pure_kernel constPlanarC1_identification_via_general
assert_pure_kernel sqrtShear_identification_via_general
end PhysProof.UnitaryBundleLift
