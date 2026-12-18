import PhysProof.Physics.QFT.HKClustering.Relations

/-! Separation — `HasCommutationClustering` and `HKTheory.hasMassGap` are logically independent. -/

noncomputable section
open Set Filter
open scoped Topology
namespace PhysProof.Commutation
open FreeScalarLocalityBoundaryMatching FreeScalarLorentzFrameClustering

def scalarNet : LocalAlgebraNet.{0, 0} where
  algebra := fun _ => ℂ
  algebraInst := fun _ => inferInstance
  inclusion := fun _ _ _ => StarAlgHom.id ℂ ℂ
  globalAlgebra := Two
  globalInst := inferInstance
  embed := fun _ => StarAlgHom.ofId ℂ Two
  embed_compatible := fun _ _ _ _ => rfl

def scalarHK : HKTheory.{0, 0} where
  net := scalarNet
  locality := fun _ _ _ _ _ => @Commute.all Two _ _ _
  poincareAction := fun _ => StarAlgHom.id ℂ Two
  action_compatible := fun _ _ a => ⟨a, rfl⟩
  vacuum := avg
  vacuum_positive := avg_star_mul_nonneg
  vacuum_normalized := avg_one
  vacuum_invariant := fun _ _ => rfl
  spectralCondition := fun _ _ => rfl

theorem avg_algebraMap (c : ℂ) : avg (algebraMap ℂ Two c) = c := by
  rw [avg_apply]
  simp only [Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  ring

theorem avg_scalars (c₁ c₂ : ℂ) :
    avg (algebraMap ℂ Two c₁ * algebraMap ℂ Two c₂) -
      avg (algebraMap ℂ Two c₁) * avg (algebraMap ℂ Two c₂) = 0 := by
  rw [← (algebraMap ℂ Two).map_mul, avg_algebraMap, avg_algebraMap, avg_algebraMap]
  exact sub_self _

theorem scalar_truncated_zero (O₁ O₂ : Set MinkowskiSpace)
    (a₁ : scalarHK.net.algebra O₁) (a₂ : scalarHK.net.algebra O₂) :
    scalarHK.vacuum (scalarHK.net.embed O₁ a₁ * scalarHK.net.embed O₂ a₂) -
      scalarHK.vacuum (scalarHK.net.embed O₁ a₁) * scalarHK.vacuum (scalarHK.net.embed O₂ a₂) = 0 := by
  exact avg_scalars a₁ a₂

theorem scalar_hasMassGap {Δ : ℝ} (hΔ : 0 < Δ) : scalarHK.hasMassGap Δ := by
  refine ⟨hΔ, 1, one_pos, fun O₁ O₂ a₁ a₂ _ d _ _ => ?_⟩
  rw [scalar_truncated_zero, norm_zero]
  positivity

theorem scalar_not_clustering (Δ : ℝ) : ¬ HasCommutationClustering scalarHK Δ :=
  not_clustering_of_commuting_variance scalarHK sgn sgn_norm_le sgn_variance
    (fun _ => @Commute.all Two _ _ _) Δ

theorem hasMassGap_not_imp_clustering {Δ : ℝ} (hΔ : 0 < Δ) :
    ¬ ∀ hk : HKTheory.{0, 0}, hk.hasMassGap Δ → HasCommutationClustering hk Δ :=
  fun h => scalar_not_clustering Δ (h _ (scalar_hasMassGap hΔ))

theorem complete_not_imp_clustering {Δ : ℝ} (hΔ : 0 < Δ) :
    ¬ ∀ hk : HKTheory.{0, 0}, hk.hasCausallyCompleteMassGap Δ → HasCommutationClustering hk Δ :=
  fun h => scalar_not_clustering Δ
    (h _ (HKTheory.hasCausallyCompleteMassGap_of_hasMassGap _ (scalar_hasMassGap hΔ)))

theorem old_transfer_model_fails_new :
    ∃ net : (∀ {FI : Type} [Fintype FI] [DecidableEq FI]
        {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
        WightmanTheory FI H → HKTheory.{0, 0}),
      (∀ {FI : Type} [Fintype FI] [DecidableEq FI]
        {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (qft : WightmanTheory FI H) (Δ : ℝ), qft.hasMassGap Δ → (net qft).hasMassGap Δ) ∧
      (∀ {FI : Type} [Fintype FI] [DecidableEq FI]
        {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (qft : WightmanTheory FI H) (Δ : ℝ), ¬ HasCommutationClustering (net qft) Δ) :=
  ⟨fun _ => scalarHK, fun _ _ hgap => scalar_hasMassGap hgap.1, fun _ Δ => scalar_not_clustering Δ⟩

theorem causalCompletion_subset_causalComplement {O₁ O₂ : Set MinkowskiSpace}
    (h : O₂ ⊆ causalComplement O₁) :
    causalCompletion O₂ ⊆ causalComplement (causalCompletion O₁) := by
  rw [causalComplement_causalCompletion]
  have h1 := causalCompletion_mono h
  have h2 : causalCompletion (causalComplement O₁) = causalComplement O₁ :=
    causalComplement_causalCompletion O₁
  rwa [h2] at h1

theorem region_completion_subset (g : PoincareCover) (O : Set MinkowskiSpace) :
    poincareActOnRegion g (causalCompletion O) ⊆ causalCompletion (poincareActOnRegion g O) := by
  rw [region_eq_image, region_eq_image]
  rintro _ ⟨y, hy, rfl⟩ z hz
  have hinv : pointAction g (pointAction g⁻¹ z) = z :=
    HKCollarClustering.pointAction_inv_cancel g z
  generalize pointAction g⁻¹ z = w at hinv
  have hw : w ∈ causalComplement O := by
    intro x hx
    have hzx : lorentzInner (z - pointAction g x) (z - pointAction g x) > 0 :=
      hz (pointAction g x) ⟨x, hx, rfl⟩
    change lorentzInner (w - x) (w - x) > 0
    rw [← pointAction_square g w x, hinv]
    exact hzx
  have hyw : lorentzInner (y - w) (y - w) > 0 := hy w hw
  change lorentzInner (pointAction g y - z) (pointAction g y - z) > 0
  rw [← pointAction_square g y w, hinv] at hyw
  exact hyw

def completion (hk : HKTheory) : HKTheory where
  net :=
    { algebra := fun O => hk.net.algebra (causalCompletion O)
      algebraInst := fun _ => hk.net.algebraInst _
      inclusion := fun _ _ h => hk.net.inclusion _ _ (causalCompletion_mono h)
      globalAlgebra := hk.net.globalAlgebra
      globalInst := hk.net.globalInst
      embed := fun O => hk.net.embed (causalCompletion O)
      embed_compatible := fun _ _ _ a => hk.net.embed_compatible _ _ _ a }
  locality := fun _ _ h a₁ a₂ => hk.locality _ _ (causalCompletion_subset_causalComplement h) a₁ a₂
  poincareAction := hk.poincareAction
  action_compatible := fun g O a => by
    obtain ⟨b, hb⟩ := hk.action_compatible g (causalCompletion O) a
    refine ⟨hk.net.inclusion _ _ (region_completion_subset g O) b, ?_⟩
    rw [hb]
    exact (hk.net.embed_compatible _ _ _ b).symm
  vacuum := hk.vacuum
  vacuum_positive := hk.vacuum_positive
  vacuum_normalized := hk.vacuum_normalized
  vacuum_invariant := hk.vacuum_invariant
  spectralCondition := hk.spectralCondition

theorem completion_clustering_iff (hk : HKTheory) (Δ : ℝ) :
    HasCommutationClustering (completion hk) Δ ↔ HasCommutationClustering hk Δ := Iff.rfl

theorem hasMassGap_of_completion (hk : HKTheory) {Δ : ℝ} (h : (completion hk).hasMassGap Δ) :
    hk.hasMassGap Δ := by
  obtain ⟨hΔ, C, hC, hb⟩ := h
  refine ⟨hΔ, C, hC, fun O₁ O₂ a₁ a₂ hl d hd hs => ?_⟩
  have := hb O₁ O₂ (hk.net.inclusion _ _ (subset_causalCompletion O₁) a₁)
    (hk.net.inclusion _ _ (subset_causalCompletion O₂) a₂) hl d hd hs
  change ‖hk.vacuum (hk.net.embed _ (hk.net.inclusion _ _ _ a₁) *
      hk.net.embed _ (hk.net.inclusion _ _ _ a₂)) -
    hk.vacuum (hk.net.embed _ (hk.net.inclusion _ _ _ a₁)) *
      hk.vacuum (hk.net.embed _ (hk.net.inclusion _ _ _ a₂))‖ ≤
    C * ‖hk.net.embed _ (hk.net.inclusion _ _ _ a₁)‖ *
      ‖hk.net.embed _ (hk.net.inclusion _ _ _ a₂)‖ * Real.exp (-Δ * d) at this
  simpa only [hk.net.embed_compatible] using this

theorem completion_complete_iff (hk : HKTheory) (Δ : ℝ) :
    (completion hk).hasCausallyCompleteMassGap Δ ↔ hk.hasCausallyCompleteMassGap Δ := by
  constructor
  · rintro ⟨hΔ, C, hC, hb⟩
    refine ⟨hΔ, C, hC, fun O₁ O₂ a₁ a₂ hl d hd hs => ?_⟩
    have := hb O₁ O₂ (hk.net.inclusion _ _ (subset_causalCompletion O₁) a₁)
      (hk.net.inclusion _ _ (subset_causalCompletion O₂) a₂) hl d hd hs
    change ‖hk.vacuum (hk.net.embed _ (hk.net.inclusion _ _ _ a₁) *
        hk.net.embed _ (hk.net.inclusion _ _ _ a₂)) -
      hk.vacuum (hk.net.embed _ (hk.net.inclusion _ _ _ a₁)) *
        hk.vacuum (hk.net.embed _ (hk.net.inclusion _ _ _ a₂))‖ ≤
      C * ‖hk.net.embed _ (hk.net.inclusion _ _ _ a₁)‖ *
        ‖hk.net.embed _ (hk.net.inclusion _ _ _ a₂)‖ * Real.exp (-Δ * d) at this
    simpa only [hk.net.embed_compatible] using this
  · rintro ⟨hΔ, C, hC, hb⟩
    refine ⟨hΔ, C, hC, fun O₁ O₂ a₁ a₂ hl d hd hs => ?_⟩
    refine hb (causalCompletion O₁) (causalCompletion O₂) a₁ a₂
      (causalCompletion_subset_causalComplement hl) d hd ?_
    rw [causalCompletion_idempotent, causalCompletion_idempotent]
    exact hs

section Free
open FreeScalarVacuumAlgebraNet FreeScalarCompactLocalMode FreeScalarSubregionClustering
open FreeScalarFiniteTubeGeometry FreeScalarFiniteTubeCovarianceReduction
open FreeScalarSeparatedCovarianceNonzero

variable (m : ℝ) (hm : 0 < m)

theorem completion_clustering_exact {Δ : ℝ} :
    HasCommutationClustering (completion (theory m hm)) Δ ↔ 0 < Δ ∧ Δ ≤ 2 * Real.pi * m :=
  hasCommutationClustering_iff m hm

theorem completion_not_hasMassGap (Δ : ℝ) : ¬ (completion (theory m hm)).hasMassGap Δ := by
  rintro ⟨hΔ, C, hC, hb⟩
  obtain ⟨X, _, _, _, _, _, D, _, _, hne⟩ := separated_box_nonzero_control m hm
  have hbound : ∀ n : ℕ,
      ‖localCovariance m hm box separatedBox (star X) D‖ ≤
        C * ‖embed m hm box (star X)‖ * ‖embed m hm separatedBox D‖ *
          Real.exp (-Δ * separation n) := by
    intro n
    have hn : 8 ≤ (n : ℝ) + 8 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
    have hsub : separatedBox ⊆ causalCompletion (tubeSequence n) :=
      separatedBox_subset_causalCompletion_tube hn
    have := hb box (tubeSequence n)
      ((theory m hm).net.inclusion box (causalCompletion box) (subset_causalCompletion box)
        (star X))
      ((theory m hm).net.inclusion separatedBox (causalCompletion (tubeSequence n)) hsub D)
      (tube_locality hn) (separation n) (separation_pos n) (sequence_separation n)
    change ‖(theory m hm).vacuum ((theory m hm).net.embed _ ((theory m hm).net.inclusion _ _ _ (star X)) *
        (theory m hm).net.embed _ ((theory m hm).net.inclusion _ _ _ D)) -
      (theory m hm).vacuum ((theory m hm).net.embed _ ((theory m hm).net.inclusion _ _ _ (star X))) *
        (theory m hm).vacuum ((theory m hm).net.embed _ ((theory m hm).net.inclusion _ _ _ D))‖ ≤
      C * ‖(theory m hm).net.embed _ ((theory m hm).net.inclusion _ _ _ (star X))‖ *
        ‖(theory m hm).net.embed _ ((theory m hm).net.inclusion _ _ _ D)‖ *
          Real.exp (-Δ * separation n) at this
    simp only [(theory m hm).net.embed_compatible] at this
    exact this
  have hzero : Tendsto (fun n : ℕ =>
      C * ‖embed m hm box (star X)‖ * ‖embed m hm separatedBox D‖ *
        Real.exp (-Δ * separation n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (rate_tendsto_zero hΔ).const_mul
      (C * ‖embed m hm box (star X)‖ * ‖embed m hm separatedBox D‖)
  have hle : ‖localCovariance m hm box separatedBox (star X) D‖ ≤ 0 :=
    ge_of_tendsto' hzero hbound
  exact hne (norm_le_zero_iff.1 hle)

theorem clustering_not_imp_hasMassGap {Δ : ℝ} (hΔ : 0 < Δ) (hle : Δ ≤ 2 * Real.pi * m) :
    HasCommutationClustering (completion (theory m hm)) Δ ∧
      ¬ (completion (theory m hm)).hasMassGap Δ :=
  ⟨(completion_clustering_exact m hm).2 ⟨hΔ, hle⟩, completion_not_hasMassGap m hm Δ⟩

theorem clustering_hasMassGap_independent {Δ : ℝ} (hΔ : 0 < Δ) :
    (∃ hk : HKTheory.{0, 0}, hk.hasMassGap Δ ∧ ¬ HasCommutationClustering hk Δ) ∧
    (∃ hk : HKTheory.{0, 0}, HasCommutationClustering hk Δ ∧ ¬ hk.hasMassGap Δ) := by
  refine ⟨⟨scalarHK, scalar_hasMassGap hΔ, scalar_not_clustering Δ⟩, ?_⟩
  have hm' : 0 < Δ / (2 * Real.pi) := by positivity
  refine ⟨completion (theory _ hm'), ?_⟩
  refine clustering_not_imp_hasMassGap _ hm' hΔ ?_
  have := Real.pi_pos
  rw [mul_div_cancel₀]
  positivity

end Free

end PhysProof.Commutation
