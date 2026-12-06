import PhysProof.Geometry.FiberBundle.BracketExtraction
import PhysProof.Geometry.FiberBundle.SecondOrderProduct
import PhysProof.Geometry.FiberBundle.HolonomyIdentification
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! The four-edge second-order model, assembled — road-002 U6b-vii — the first half of the general-C1 assembly. -/

namespace PhysProof
namespace UnitaryBundleLift
namespace PlanarConnection

open Set Identification SecondOrder

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
  [StarRing 𝔸] [StarModule ℝ 𝔸] [ContinuousStar 𝔸] [NormedStarGroup 𝔸]

variable (P : PlanarConnection 𝔸)

noncomputable def sqL (ε : ℝ) : 𝔸 := ∫ τ in (0 : ℝ)..ε, P.left τ

noncomputable def sqU (ε : ℝ) : 𝔸 := ∫ σ in (0 : ℝ)..ε, P.top ε σ

noncomputable def sqR (ε : ℝ) : 𝔸 := -∫ τ in (0 : ℝ)..ε, P.right ε τ

noncomputable def sqB (ε : ℝ) : 𝔸 := -∫ σ in (0 : ℝ)..ε, P.bottom σ

noncomputable def sqQL (ε : ℝ) : 𝔸 := dysonSecondRev P.left ε

noncomputable def sqQU (ε : ℝ) : 𝔸 := dysonSecondRev (P.top ε) ε

noncomputable def sqQR (ε : ℝ) : 𝔸 := dysonSecond (P.right ε) ε

noncomputable def sqQB (ε : ℝ) : 𝔸 := dysonSecond P.bottom ε

noncomputable def plaquetteErr (N b ε : ℝ) : ℝ :=
  prodErr2
    (prodErr2
      (prodErr2 (b ^ 3 * (N * Real.exp (b * ε)) * ε ^ 3) (b * ε) (b ^ 2 * ε ^ 2)
        (b ^ 3 * (N * Real.exp (b * ε)) * ε ^ 3) (b * ε) (b ^ 2 * ε ^ 2))
      (b * ε + b * ε) (b ^ 2 * ε ^ 2 + b ^ 2 * ε ^ 2 + b * ε * (b * ε))
      (b ^ 3 * (N * Real.exp (b * ε)) * ε ^ 3) (b * ε) (b ^ 2 * ε ^ 2))
    (b * ε + b * ε + b * ε)
    (b ^ 2 * ε ^ 2 + b ^ 2 * ε ^ 2 + b * ε * (b * ε) + b ^ 2 * ε ^ 2
      + (b * ε + b * ε) * (b * ε))
    (b ^ 3 * (N * Real.exp (b * ε)) * ε ^ 3) (b * ε) (b ^ 2 * ε ^ 2)

theorem norm_plaquette_sub_model_le {ε : ℝ} (hε : 0 ≤ ε)
    {gb gr gt gl : ℝ → 𝔸}
    (hgb : IsEdgeTransport P.bottom ε gb)
    (hgr : IsEdgeTransport (P.right ε) ε gr)
    (hgt : IsEdgeTransport (P.top ε) ε gt)
    (hgl : IsEdgeTransport P.left ε gl) :
    ‖star (gl ε) * star (gt ε) * gr ε * gb ε
        - (1 + (P.sqL ε + P.sqU ε + P.sqR ε + P.sqB ε)
          + ((P.sqQL ε + P.sqQU ε + P.sqQR ε + P.sqQB ε)
            + (P.sqL ε * P.sqU ε + P.sqL ε * P.sqR ε + P.sqL ε * P.sqB ε
              + P.sqU ε * P.sqR ε + P.sqU ε * P.sqB ε + P.sqR ε * P.sqB ε)))‖
      ≤ plaquetteErr ‖(1 : 𝔸)‖ (P.bd : ℝ) ε := by
  set b : ℝ := (P.bd : ℝ) with hbdef
  have hbnn : 0 ≤ b := by rw [hbdef]; exact P.bd.coe_nonneg
  obtain ⟨hbB, hbC, hbA⟩ := P.bottom_admissible
  obtain ⟨hrB, hrC, hrA⟩ := P.right_admissible ε
  obtain ⟨htB, htC, htA⟩ := P.top_admissible ε
  obtain ⟨hlB, hlC, hlA⟩ := P.left_admissible
  have coe : ∀ {f : ℝ → 𝔸}, (∀ u, ‖f u‖₊ ≤ P.bd) → ∀ u, ‖f u‖ ≤ b := by
    intro f h u
    rw [hbdef, ← coe_nnnorm, NNReal.coe_le_coe]
    exact h u
  have hbN := coe hbB
  have hrN := coe hrB
  have htN := coe htB
  have hlN := coe hlB
  have h₀ : ‖star (gl ε) - (1 + P.sqL ε + P.sqQL ε)‖
      ≤ b ^ 3 * (‖(1 : 𝔸)‖ * Real.exp (b * ε)) * ε ^ 3 :=
    norm_star_transport_sub_second_order_le hε hbnn hlC (fun t _ => hlN t) hlA
      hgl.1 hgl.2
  have h₁ : ‖star (gt ε) - (1 + P.sqU ε + P.sqQU ε)‖
      ≤ b ^ 3 * (‖(1 : 𝔸)‖ * Real.exp (b * ε)) * ε ^ 3 :=
    norm_star_transport_sub_second_order_le hε hbnn htC (fun t _ => htN t) htA
      hgt.1 hgt.2
  have h₂ : ‖gr ε - (1 + P.sqR ε + P.sqQR ε)‖
      ≤ b ^ 3 * (‖(1 : 𝔸)‖ * Real.exp (b * ε)) * ε ^ 3 := by
    have h := norm_transport_sub_second_order_le (A := P.right ε) (g := gr) hε hbnn
      hrC (fun t _ => hrN t) hgr.1 hgr.2
    have hshape : (1 : 𝔸) - (∫ t in (0 : ℝ)..ε, P.right ε t)
        + dysonSecond (P.right ε) ε = 1 + P.sqR ε + P.sqQR ε := by
      rw [sqR, sqQR, sub_eq_add_neg]
    rwa [hshape] at h
  have h₃ : ‖gb ε - (1 + P.sqB ε + P.sqQB ε)‖
      ≤ b ^ 3 * (‖(1 : 𝔸)‖ * Real.exp (b * ε)) * ε ^ 3 := by
    have h := norm_transport_sub_second_order_le (A := P.bottom) (g := gb) hε hbnn
      hbC (fun t _ => hbN t) hgb.1 hgb.2
    have hshape : (1 : 𝔸) - (∫ t in (0 : ℝ)..ε, P.bottom t)
        + dysonSecond P.bottom ε = 1 + P.sqB ε + P.sqQB ε := by
      rw [sqB, sqQB, sub_eq_add_neg]
    rwa [hshape] at h
  have hmL : ‖P.sqL ε‖ ≤ b * ε := by rw [sqL, hbdef]; exact P.norm_edge_le_bd hlN hε
  have hmU : ‖P.sqU ε‖ ≤ b * ε := by rw [sqU, hbdef]; exact P.norm_edge_le_bd htN hε
  have hmR : ‖P.sqR ε‖ ≤ b * ε := by
    rw [sqR, norm_neg, hbdef]; exact P.norm_edge_le_bd hrN hε
  have hmB : ‖P.sqB ε‖ ≤ b * ε := by
    rw [sqB, norm_neg, hbdef]; exact P.norm_edge_le_bd hbN hε
  have hqL : ‖P.sqQL ε‖ ≤ b ^ 2 * ε ^ 2 :=
    norm_dysonSecondRev_le hε hbnn hlC hlN
  have hqU : ‖P.sqQU ε‖ ≤ b ^ 2 * ε ^ 2 :=
    norm_dysonSecondRev_le hε hbnn htC htN
  have hqR : ‖P.sqQR ε‖ ≤ b ^ 2 * ε ^ 2 :=
    norm_dysonSecond_le hε hbnn hrC hrN
  have hqB : ‖P.sqQB ε‖ ≤ b ^ 2 * ε ^ 2 :=
    norm_dysonSecond_le hε hbnn hbC hbN
  exact norm_mul4_sub_second_order_le h₀ h₁ h₂ h₃ hmL hmU hmR hmB hqL hqU hqR hqB

theorem sqLR_small {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ ε : ℝ, 0 ≤ ε → ε ≤ δ → ‖P.sqL ε + P.sqR ε‖ ≤ η * ε := by
  obtain ⟨δ, hδ, hcon⟩ := edge_concentrates (g := P.A₂) P.cont₂ (half_pos hη)
  refine ⟨δ, hδ, fun ε hε0 hεδ => ?_⟩
  have h0 := hcon 0 ε (by simpa using hδ.le) hε0 hεδ
  have h1 := hcon ε ε (by rwa [abs_of_nonneg hε0]) hε0 hεδ
  have hkey : P.sqL ε + P.sqR ε
      = ((∫ τ in (0 : ℝ)..ε, P.A₂ 0 τ) - ε • P.A₂ 0 0)
        - ((∫ τ in (0 : ℝ)..ε, P.A₂ ε τ) - ε • P.A₂ 0 0) := by
    rw [sqL, sqR]; simp only [PlanarConnection.left, PlanarConnection.right]; abel
  rw [hkey]
  refine (norm_sub_le _ _).trans ?_
  linarith

theorem sqUB_small {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ ε : ℝ, 0 ≤ ε → ε ≤ δ → ‖P.sqU ε + P.sqB ε‖ ≤ η * ε := by
  have hcont : Continuous (Function.uncurry (fun a t => P.A₁ t a)) := by
    have h := P.cont₁.comp continuous_swap
    convert h using 1 <;> rfl
  obtain ⟨δ, hδ, hcon⟩ :=
    edge_concentrates (g := fun a t => P.A₁ t a) hcont (half_pos hη)
  refine ⟨δ, hδ, fun ε hε0 hεδ => ?_⟩
  have h0 := hcon ε ε (by rwa [abs_of_nonneg hε0]) hε0 hεδ
  have h1 := hcon 0 ε (by simpa using hδ.le) hε0 hεδ
  have hkey : P.sqU ε + P.sqB ε
      = ((∫ σ in (0 : ℝ)..ε, P.A₁ σ ε) - ε • P.A₁ 0 0)
        - ((∫ σ in (0 : ℝ)..ε, P.A₁ σ 0) - ε • P.A₁ 0 0) := by
    rw [sqU, sqB]; simp only [PlanarConnection.top, PlanarConnection.bottom]; abel
  rw [hkey]
  refine (norm_sub_le _ _).trans ?_
  linarith

theorem sq_firstOrder_sum (ε : ℝ) :
    P.sqL ε + P.sqU ε + P.sqR ε + P.sqB ε = P.firstOrderTerm ε ε := by
  have c1 : Continuous fun σ : ℝ => P.A₁ σ ε := by
    have h := P.cont₁.comp
      (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ => ε))
    convert h using 1 <;> rfl
  have c2 : Continuous fun σ : ℝ => P.A₁ σ 0 := by
    have h := P.cont₁.comp
      (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ => (0 : ℝ)))
    convert h using 1 <;> rfl
  have c3 : Continuous fun τ : ℝ => P.A₂ ε τ := by
    have h := P.cont₂.comp
      ((continuous_const : Continuous fun _ : ℝ => ε).prodMk continuous_id)
    convert h using 1 <;> rfl
  have c4 : Continuous fun τ : ℝ => P.A₂ 0 τ := by
    have h := P.cont₂.comp
      ((continuous_const : Continuous fun _ : ℝ => (0 : ℝ)).prodMk continuous_id)
    convert h using 1 <;> rfl
  rw [PlanarConnection.firstOrderTerm,
    intervalIntegral.integral_sub (c1.intervalIntegrable 0 ε)
      (c2.intervalIntegrable 0 ε),
    intervalIntegral.integral_sub (c3.intervalIntegrable 0 ε)
      (c4.intervalIntegrable 0 ε),
    sqL, sqU, sqR, sqB]
  simp only [PlanarConnection.left, PlanarConnection.top,
    PlanarConnection.right, PlanarConnection.bottom]
  abel

end PlanarConnection
end UnitaryBundleLift
end PhysProof

namespace PhysProof.UnitaryBundleLift.PlanarConnection
assert_no_sorry norm_plaquette_sub_model_le
assert_no_sorry sqLR_small
assert_no_sorry sqUB_small
assert_no_sorry sq_firstOrder_sum
end PhysProof.UnitaryBundleLift.PlanarConnection

namespace PhysProof.UnitaryBundleLift.PlanarConnection
assert_pure_kernel norm_plaquette_sub_model_le
assert_pure_kernel sqLR_small
assert_pure_kernel sqUB_small
assert_pure_kernel sq_firstOrder_sum
end PhysProof.UnitaryBundleLift.PlanarConnection
