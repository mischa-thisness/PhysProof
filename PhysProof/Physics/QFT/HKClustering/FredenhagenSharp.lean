import PhysProof.Physics.QFT.HKClustering.FredenhagenFreeNet
import PhysProof.Physics.QFT.HKClustering.CollarRate

/-! Fredenhagen Sharp — Uses the review's compiled `HKCollarClustering.not_hasCollarClustering_above_mass` (evidence/rate/L3_Rate.lean, recompiled here into this directory; nothing in it was changed). -/

noncomputable section
open Set

namespace PhysProof.FredenhagenSharp
open BoseFockSpace Fredenhagen FredenhagenFreeNet HKCollarClustering
open FreeScalarVacuumAlgebraNet FreeScalarLocalityBoundaryMatching
open FreeScalarInvariantDistanceClustering FreeScalarLorentzFrameClustering
open FreeScalarSubregionClustering FreeScalarTimeWidthClustering

set_option allowUnsafeReducibility true in
attribute [local reducible] BoseFockSpace ScalarFockSpace

variable (m : ℝ) (hm : 0 < m)

theorem collar_of_bound {M : ℝ} (hM : 0 < M)
    (hb : ∀ (O V : Set MinkowskiSpace) (r : ℝ), 0 < r →
      (∀ t : ℝ, |t| < r → poincareActOnRegion (timeElement t) V ⊆ causalComplement O) →
      ∀ (A : regionAlgebra m hm O) (B : regionAlgebra m hm V),
        ‖localCovariance m hm O V A B‖ ≤
          ‖(A : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)‖ *
          ‖(B : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)‖ * Real.exp (-M * r)) :
    HasCollarClustering (theory m hm) M := by
  refine ⟨hM, 1, one_pos, ?_⟩
  intro g O V a b r hr hc
  have hlab := lab_collar_of_frame_collar g O V hc
  obtain ⟨a₀, rfl⟩ := transform_surjective m hm g O a
  obtain ⟨b₀, rfl⟩ := transform_surjective m hm g V b
  have hbase := hb O V r hr hlab a₀ b₀
  have hcov := localCovariance_transform m hm g O V a₀ b₀
  have hna := norm_transform m hm g O a₀
  have hnb := norm_transform m hm g V b₀
  have hgoal : ‖localCovariance m hm (poincareActOnRegion g O) (poincareActOnRegion g V)
      (transform m hm g O a₀) (transform m hm g V b₀)‖ ≤
      ‖((transform m hm g O a₀ : regionAlgebra m hm _) :
        ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)‖ *
      ‖((transform m hm g V b₀ : regionAlgebra m hm _) :
        ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)‖ *
        Real.exp (-M * r) := by
    rw [hcov, hna, hnb]
    exact hbase
  rw [one_mul]
  exact hgoal

theorem norm_localCovariance_eq (O V : Set MinkowskiSpace)
    (A : regionAlgebra m hm O) (B : regionAlgebra m hm V) :
    ‖localCovariance m hm O V A B‖ = ‖covariance (vacuum (OneParticleSpace m hm))
      (A : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
      (B : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)‖ := by
  have hA := embed_coe m hm O A
  have hB := embed_coe m hm V B
  change ‖covariance (vacuum (OneParticleSpace m hm))
    (embed m hm O A : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
    (embed m hm V B : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)‖ = _
  rw [hA, hB]

theorem bound_of_gappedVacuum {M : ℝ}
    (h : GappedVacuum (energyPVM m hm) M (vacuum (OneParticleSpace m hm)))
    (O V : Set MinkowskiSpace) (r : ℝ) (hr : 0 < r)
    (hc : ∀ t : ℝ, |t| < r → poincareActOnRegion (timeElement t) V ⊆ causalComplement O)
    (A : regionAlgebra m hm O) (B : regionAlgebra m hm V) :
    ‖localCovariance m hm O V A B‖ ≤
      ‖(A : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)‖ *
      ‖(B : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)‖ * Real.exp (-M * r) := by
  have := fredenhagen_norms h hr (commutesOnCollar m hm O V r hc A B)
  simp only [embed_coe] at this
  rw [norm_localCovariance_eq]
  exact this

theorem free_not_gappedVacuum_above {M : ℝ} (hM : 2 * Real.pi * m < M) :
    ¬ GappedVacuum (energyPVM m hm) M (vacuum (OneParticleSpace m hm)) := fun h =>
  not_hasCollarClustering_above_mass m hm hM
    (collar_of_bound m hm h.mass_pos (bound_of_gappedVacuum m hm h))

theorem support_load_bearing {M : ℝ} (hM : 2 * Real.pi * m < M) :
    ¬ ∀ (O V : Set MinkowskiSpace) (r : ℝ), 0 < r →
      (∀ t : ℝ, |t| < r → poincareActOnRegion (timeElement t) V ⊆ causalComplement O) →
      ∀ (A : regionAlgebra m hm O) (B : regionAlgebra m hm V),
        ‖covariance (vacuum (OneParticleSpace m hm))
            (A : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
            (B : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)‖ ≤
          Real.exp (-M * r) * Real.sqrt
            (‖(A : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm).adjoint
                (vacuum (OneParticleSpace m hm))‖ *
              ‖(B : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
                (vacuum (OneParticleSpace m hm))‖ *
              ‖(A : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
                (vacuum (OneParticleSpace m hm))‖ *
              ‖(B : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm).adjoint
                (vacuum (OneParticleSpace m hm))‖) := by
  intro hb
  have hpos : 0 < M := lt_trans (by positivity) hM
  apply not_hasCollarClustering_above_mass m hm hM
  apply collar_of_bound m hm hpos
  intro O V r hr hc A B
  have h1 := hb O V r hr hc A B
  have h2 := sqrt_legs_le_norms (H := BoseFockSpace (OneParticleSpace m hm))
    (Ω := vacuum (OneParticleSpace m hm)) (vacuum_norm _)
    (A : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
    (B : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
  rw [norm_localCovariance_eq]
  refine h1.trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le

theorem GappedVacuum.mono {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {E : BorelPVM H} {m₁ m₂ : ℝ} {Ω : H} (h : GappedVacuum E m₂ Ω)
    (h₁ : 0 < m₁) (h₁₂ : m₁ ≤ m₂) : GappedVacuum E m₁ Ω := by
  refine ⟨h₁, ?_, h.unit, h.zero_eq⟩
  apply BorelPVM.proj_subset_zero E (measurableSet_offSpectrum m₁) (measurableSet_offSpectrum m₂)
    _ h.support
  intro x hx hmem
  apply hx
  rcases hmem with h0 | hm
  · exact Or.inl h0
  · exact Or.inr (le_trans h₁₂ hm)

theorem free_gappedVacuum_iff {M : ℝ} :
    GappedVacuum (energyPVM m hm) M (vacuum (OneParticleSpace m hm)) ↔
      0 < M ∧ M ≤ 2 * Real.pi * m := by
  constructor
  · intro h
    exact ⟨h.mass_pos, not_lt.mp fun hlt => free_not_gappedVacuum_above m hm hlt h⟩
  · rintro ⟨h0, hle⟩
    exact GappedVacuum.mono (free_gappedVacuum m hm) h0 hle

end PhysProof.FredenhagenSharp
