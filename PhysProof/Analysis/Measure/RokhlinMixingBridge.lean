import OAI.Dynamics.MultipleMixing.Main
import PhysProof.Util.AssertPureKernel

/-! Rokhlin Multiple Mixing Bridge — Strong mixing on a probability space forces measure preservation and implies mixing of every finite order. -/

namespace PhysProof.Analysis.Measure.RokhlinMixing

noncomputable section

open MeasureTheory Filter Topology

theorem measurePreserving_of_isMixing {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω ≃ᵐ Ω) (h_mix : OAI.Rokhlin.IsMixing μ T) : MeasurePreserving T μ μ := by
  refine ⟨T.measurable, Measure.ext fun B hB => ?_⟩
  rw [Measure.map_apply T.measurable hB]
  have h1 := h_mix Set.univ B MeasurableSet.univ hB
  have h2 := h_mix Set.univ (T ⁻¹' B) MeasurableSet.univ (T.measurable hB)
  simp only [Set.univ_inter, measure_univ, one_mul] at h1 h2
  have h3 : ∀ n : ℤ, OAI.Rokhlin.timeMap T n ⁻¹' (T ⁻¹' B) =
      OAI.Rokhlin.timeMap T (1 + n) ⁻¹' B := by
    intro n
    ext x
    simp only [OAI.Rokhlin.timeMap, Set.mem_preimage, zpow_one_add, Equiv.Perm.mul_apply]
    exact Iff.rfl
  have hshift : Tendsto (fun n : ℤ => 1 + n) (comap Int.natAbs atTop) (comap Int.natAbs atTop) := by
    rw [tendsto_comap_iff]
    refine tendsto_atTop_mono (f := fun n : ℤ => n.natAbs - 1) (fun n => ?_)
      ((tendsto_sub_atTop_nat 1).comp tendsto_comap)
    simp only [Function.comp_apply]
    omega
  have hne : (comap Int.natAbs atTop).NeBot := atTop_neBot.comap_of_surj Int.natAbs_surjective
  simp only [h3] at h2
  exact tendsto_nhds_unique h2 (h1.comp hshift)

theorem mixingOfOrder_of_lt_three {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω ≃ᵐ Ω) (h_mix : OAI.Rokhlin.IsMixing μ T) {k : ℕ} (hk : k < 3) :
    OAI.Rokhlin.MixingOfOrder μ T k := by
  interval_cases k
  · intro A _
    simp
  · intro A _
    have h1 : (⋂ i : Fin 1, A i) = A 0 := by
      ext x
      simp [Fin.forall_fin_one]
    simp [OAI.Rokhlin.layoutTime, OAI.Rokhlin.timeMap, h1]
  · intro A hA
    have hg : Tendsto (fun g : Fin (2 - 1) → ℕ+ => ((g 0 : ℕ) : ℤ)) atTop
        (comap Int.natAbs atTop) := by
      rw [tendsto_comap_iff, tendsto_atTop_atTop]
      intro b
      refine ⟨fun _ => ⟨b + 1, Nat.succ_pos b⟩, fun g hg => ?_⟩
      have h1 : b + 1 ≤ (g 0 : ℕ) := hg 0
      simp only [Function.comp_apply, Int.natAbs_natCast]
      omega
    have h1 := (h_mix (A 0) (A 1) (hA 0) (hA 1)).comp hg
    rw [Fin.prod_univ_two]
    refine h1.congr fun g => ?_
    simp only [Function.comp_apply]
    congr 1
    ext x
    simp [Fin.forall_fin_two, OAI.Rokhlin.layoutTime, OAI.Rokhlin.timeMap]

theorem mixing_all_finite_orders {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω ≃ᵐ Ω) (h_mix : OAI.Rokhlin.IsMixing μ T) :
    ∀ k : ℕ, OAI.Rokhlin.MixingOfOrder μ T k := by
  intro k
  rcases Nat.lt_or_ge k 3 with hk | hk
  · exact mixingOfOrder_of_lt_three μ T h_mix hk
  · exact OAI.Rokhlin.mixing_all_finite_orders μ T (measurePreserving_of_isMixing μ T h_mix)
      h_mix k hk

assert_pure_kernel measurePreserving_of_isMixing
assert_pure_kernel mixingOfOrder_of_lt_three
assert_pure_kernel mixing_all_finite_orders

end

end PhysProof.Analysis.Measure.RokhlinMixing
