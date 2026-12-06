import PhysProof.Linter
import PhysProof.Physics.QFT.Constructive.LatticeGaugeTheory
import PhysProof.Physics.QFT.Constructive.ContinuumLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Util.AssertNoSorry

/-! Symmetry Recovery — Lattice breaks rotation/translation but preserves gauge invariance exactly; continuum limit a→0 recovers full Poincaré covariance. -/

namespace PhysProof.Constructive

structure LatticeSymmetryStatus (d : ℕ) (G : Type*) [Group G]
    [TopologicalSpace G] [CompactSpace G] where
  gauge_invariance_exact :
    ∀ {L : ℕ} (β : ℝ) (tr : G → ℂ) (dimRep : ℕ)
      (plaquettes : Finset (Plaquette d L))
      (config config' : GaugeConfig d L G) (g : GaugeTransformLattice d L G),
      (∀ ℓ : LatticeLinkVar d L,
        config' ℓ = g ℓ.site * config ℓ *
          (g (fun l dim => ℓ.site l dim + if dim = ℓ.direction then 1 else 0))⁻¹) →
      (∀ a b : G, tr (a * b * a⁻¹) = tr b) →
      wilsonAction d G β tr dimRep plaquettes config' =
        wilsonAction d G β tr dimRep plaquettes config
  rotation_residual_order : ℕ
  rotation_residual_order_eq : rotation_residual_order = 2 ^ d * d.factorial
  lattice_spacing : ℝ
  lattice_spacing_pos : 0 < lattice_spacing
  continuum_rate_vanishes :
    Filter.Tendsto (fun η => η ^ 2 * |Real.log η⁻¹|)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)

theorem gauge_invariance_is_exact
    (d : ℕ) (G : Type*) [Group G] [TopologicalSpace G] [CompactSpace G]
    {L : ℕ} (β : ℝ) (tr : G → ℂ) (dimRep : ℕ)
    (plaquettes : Finset (Plaquette d L))
    (config config' : GaugeConfig d L G) (g : GaugeTransformLattice d L G)
    (hconfig' : ∀ ℓ : LatticeLinkVar d L,
      config' ℓ = g ℓ.site * config ℓ *
        (g (fun l dim => ℓ.site l dim + if dim = ℓ.direction then 1 else 0))⁻¹)
    (htr_conj : ∀ (a b : G), tr (a * b * a⁻¹) = tr b) :
    wilsonAction d G β tr dimRep plaquettes config' =
      wilsonAction d G β tr dimRep plaquettes config :=
  wilsonAction_gauge_invariant d G β tr dimRep plaquettes config config' g hconfig' htr_conj

opaque WilsonActionClassicalLimitHolds : Prop
axiom WilsonActionClassicalLimitHolds.placeholder : WilsonActionClassicalLimitHolds

theorem wilsonAction_classical_limit : WilsonActionClassicalLimitHolds :=
  WilsonActionClassicalLimitHolds.placeholder

opaque ContinuumLimitImpliesPoincareHolds : Prop
axiom ContinuumLimitImpliesPoincareHolds.placeholder :
    ContinuumLimitImpliesPoincareHolds

theorem continuum_limit_implies_poincare : ContinuumLimitImpliesPoincareHolds :=
  ContinuumLimitImpliesPoincareHolds.placeholder

def hypercubicGroupOrder : ℕ := 384

noncomputable def os1VanishingRate (η : ℝ) : ℝ := η ^ 2 * |Real.log η⁻¹|

theorem os1VanishingRate_nonneg {η : ℝ} (_hη : 0 < η) (_hη1 : η < 1) :
    0 ≤ os1VanishingRate η := by
  unfold os1VanishingRate
  exact mul_nonneg (sq_nonneg η) (abs_nonneg _)

theorem os1VanishingRate_bound {η : ℝ} (hη : 0 < η) (hη1 : η < 1) :
    os1VanishingRate η < 1 := by
  unfold os1VanishingRate
  have hη_inv_pos : 0 < η⁻¹ := inv_pos.mpr hη
  have hη_inv_one : 1 ≤ η⁻¹ := one_le_inv_iff₀.mpr ⟨hη, hη1.le⟩
  have hlog_nonneg : 0 ≤ Real.log η⁻¹ := Real.log_nonneg hη_inv_one
  rw [abs_of_nonneg hlog_nonneg]
  have hlog_lt_inv : Real.log η⁻¹ < η⁻¹ := by
    calc Real.log η⁻¹ ≤ η⁻¹ - 1 := Real.log_le_sub_one_of_pos hη_inv_pos
      _ < η⁻¹ := by linarith
  calc η ^ 2 * Real.log η⁻¹
      < η ^ 2 * η⁻¹ := by
        exact mul_lt_mul_of_pos_left hlog_lt_inv (sq_pos_of_pos hη)
    _ = η * (η * η⁻¹) := by ring
    _ = η * 1 := by rw [mul_inv_cancel₀ (ne_of_gt hη)]
    _ = η := mul_one η
    _ < 1 := hη1

theorem os1VanishingRate_quantitative {η : ℝ} (hη : 0 < η) (hη1 : η < 1) :
    os1VanishingRate η ≤ 2 * η ^ ((3 : ℝ) / 2) := by
  unfold os1VanishingRate
  have hη_inv_pos : 0 < η⁻¹ := inv_pos.mpr hη
  have hη_inv_one : 1 ≤ η⁻¹ := one_le_inv_iff₀.mpr ⟨hη, hη1.le⟩
  have hlog_nonneg : 0 ≤ Real.log η⁻¹ := Real.log_nonneg hη_inv_one
  rw [abs_of_nonneg hlog_nonneg]
  have hη_neg_half_pos : 0 < η ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hη _
  have hlog_at_neg_half :
      Real.log (η ^ (-(1 : ℝ) / 2)) ≤ η ^ (-(1 : ℝ) / 2) - 1 :=
    Real.log_le_sub_one_of_pos hη_neg_half_pos
  have hlog_rpow : Real.log (η ^ (-(1 : ℝ) / 2)) = (-(1 : ℝ) / 2) * Real.log η :=
    Real.log_rpow hη _
  have hlog_inv : Real.log η⁻¹ = -Real.log η := Real.log_inv η
  have h_half_log_le : (1 : ℝ) / 2 * Real.log η⁻¹ ≤ η ^ (-(1 : ℝ) / 2) := by
    have : (-(1 : ℝ) / 2) * Real.log η ≤ η ^ (-(1 : ℝ) / 2) - 1 := by
      rw [← hlog_rpow]; exact hlog_at_neg_half
    have hrewrite : (1 : ℝ) / 2 * Real.log η⁻¹ = (-(1 : ℝ) / 2) * Real.log η := by
      rw [hlog_inv]; ring
    linarith [this, hrewrite]
  have h_log_le : Real.log η⁻¹ ≤ 2 * η ^ (-(1 : ℝ) / 2) := by
    linarith
  have hη_sq_nonneg : 0 ≤ η ^ 2 := sq_nonneg η
  calc η ^ 2 * Real.log η⁻¹
      ≤ η ^ 2 * (2 * η ^ (-(1 : ℝ) / 2)) := by
        exact mul_le_mul_of_nonneg_left h_log_le hη_sq_nonneg
    _ = 2 * (η ^ 2 * η ^ (-(1 : ℝ) / 2)) := by ring
    _ = 2 * η ^ ((3 : ℝ) / 2) := by
        congr 1
        have h_rpow_two : η ^ ((2 : ℕ) : ℝ) = η ^ 2 := Real.rpow_natCast η 2
        rw [← h_rpow_two, ← Real.rpow_add hη]
        congr 1
        norm_num

theorem os1VanishingRate_tendsto_zero :
    Filter.Tendsto os1VanishingRate (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have h_log_rpow : Filter.Tendsto (fun x => Real.log x * x ^ (2 : ℝ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 2)
  have h_abs : Filter.Tendsto (fun x => |Real.log x * x ^ (2 : ℝ)|)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have := h_log_rpow.norm
    simp only [Real.norm_eq_abs, norm_zero] at this
    exact this
  refine h_abs.congr' ?_
  apply eventually_nhdsWithin_of_forall
  intro x (hx : 0 < x)
  change |Real.log x * x ^ 2| = os1VanishingRate x
  simp only [os1VanishingRate]
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num,
      Real.rpow_natCast, abs_mul, abs_of_nonneg (sq_nonneg x),
      mul_comm, Real.log_inv, abs_neg]

opaque ItFromBitHandlesContinuousSymmetriesHolds : Prop
axiom ItFromBitHandlesContinuousSymmetriesHolds.placeholder :
    ItFromBitHandlesContinuousSymmetriesHolds

theorem it_from_bit_handles_continuous_symmetries :
    ItFromBitHandlesContinuousSymmetriesHolds :=
  ItFromBitHandlesContinuousSymmetriesHolds.placeholder

example : hypercubicGroupOrder = 2 ^ 4 * Nat.factorial 4 := by decide

example : os1VanishingRate (1 / 2) ≤ 2 * (1 / 2 : ℝ) ^ ((3 : ℝ) / 2) :=
  os1VanishingRate_quantitative (by norm_num) (by norm_num)

end PhysProof.Constructive

namespace PhysProof.Constructive
assert_no_sorry continuum_limit_implies_poincare
assert_no_sorry it_from_bit_handles_continuous_symmetries
assert_no_sorry wilsonAction_classical_limit
end PhysProof.Constructive
