import PhysProof.Targets.Grid.GridThreeBoxClusterRegionDephasing

/-! An exact Bell witness for regional entanglement loss — For the actual cluster encoding, the output of the normalized logical Bell state is separable across the retained region. -/

noncomputable section
open scoped BigOperators ComplexOrder Matrix Kronecker
namespace PhysProof.GridAreaLaw
open GridQuantumState

private theorem local_product {a b R : Type*}
    [Fintype a] [Fintype b] [Fintype R]
    [DecidableEq a] [DecidableEq b] [DecidableEq R]
    (D : CPTPMap a b) (σ : MState a) (τ : MState R) :
    (D.prod (CPTPMap.id (dIn := R))) (σ.prod τ) = (D σ).prod τ := by
  apply MState.ext_m
  change (D.map.kron (CPTPMap.id (dIn := R)).map) (σ.m ⊗ₖ τ.m) = _
  rw [MatrixMap.kron_map_of_kron_state]
  rfl

private theorem pure_product_of_local_decode {a b R : Type*}
    [Fintype a] [Fintype b] [Fintype R]
    [DecidableEq a] [DecidableEq b] [DecidableEq R]
    (D : CPTPMap a b) (ρ : MState (a × R)) (ψ : Ket (b × R))
    (hρ : ρ.IsSeparable)
    (hdec : (D.prod (CPTPMap.id (dIn := R))) ρ = MState.pure ψ) : ψ.IsProd := by
  classical
  obtain ⟨S, w, hsum⟩ := hρ
  let states : S → MState (b × R) := fun s => (D s.val.1).prod s.val.2
  have hout : (MState.pure ψ).M = ∑ s, (w s : ℝ) • (states s).M := by
    rw [← hdec]
    change (D.prod (CPTPMap.id (dIn := R))).toHPMap ρ.M = _
    rw [hsum, map_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [map_smul]
    change (w s : ℝ) •
      ((D.prod (CPTPMap.id (dIn := R))) (s.val.1.prod s.val.2)).M = _
    rw [local_product]
  have hpos : ∃ s : S, 0 < (w s : ℝ) := by
    have hp : 0 < ∑ s, (w s : ℝ) := by rw [w.normalized]; norm_num
    obtain ⟨s, _, hs⟩ :=
      (Finset.sum_pos_iff_of_nonneg (fun s _ => (w s).2.1)).mp hp
    exact ⟨s, hs⟩
  obtain ⟨s, hs⟩ := hpos
  have hpure : (MState.pure ψ).purity = 1 :=
    (MState.pure_iff_purity_one _).mp ⟨ψ, rfl⟩
  have he : states s = MState.pure ψ :=
    MState.eq_of_sum_eq_pure (s := Finset.univ)
      (p := fun s : S => (w s : ℝ)) (ρs := states) hpure
      (by simpa using hout) (fun i _ => (w i).2.1)
      (by simpa using w.normalized) s (Finset.mem_univ _) hs
  apply (MState.pure_separable_iff_IsProd ψ).mp
  rw [← he]
  exact MState.IsSeparable_prod _ _

private theorem product_compose {a b c R : Type*}
    [Fintype a] [Fintype b] [Fintype c] [Fintype R]
    [DecidableEq a] [DecidableEq b] [DecidableEq R]
    (T : CPTPMap b c) (U : CPTPMap a b) :
    (T.prod (CPTPMap.id (dIn := R))) ∘ₘ (U.prod (CPTPMap.id (dIn := R))) =
      (T ∘ₘ U).prod (CPTPMap.id (dIn := R)) := by
  classical
  apply CPTPMap.ext
  dsimp only [CPTPMap.compose, CPTPMap.prod, CPTPMap.id, HPMap.map]
  rw [← MatrixMap.kron_comp_distrib]
  rfl

private theorem decode_noise_reference (A : Finset (Vertex 3))
    (hA : (1, 2) ∈ A ∧ (1, 1) ∈ A ∧ ((0, 1) ∈ A ∨ (0, 0) ∈ A))
    {R : Type*} [Fintype R] [DecidableEq R] (ω : MState (Fin 2 × R)) :
    ((threeBoxClusterRegionDecoder A hA).prod (CPTPMap.id (dIn := R)))
      (((threeBoxClusterRegionNoise A).prod (CPTPMap.id (dIn := R))) ω) = ω := by
  change (((threeBoxClusterRegionDecoder A hA).prod (CPTPMap.id (dIn := R))) ∘ₘ
    ((threeBoxClusterRegionNoise A).prod (CPTPMap.id (dIn := R)))) ω = ω
  rw [product_compose]
  have hd : threeBoxClusterRegionDecoder A hA ∘ₘ threeBoxClusterRegionNoise A =
      CPTPMap.id := threeBoxClusterRegionDecoder_channel_identity A hA
  rw [hd]
  have hid : (CPTPMap.id (dIn := Fin 2)).prod (CPTPMap.id (dIn := R)) = CPTPMap.id := by
    apply CPTPMap.ext
    exact MatrixMap.kron_id_id
  rw [hid, CPTPMap.id_MState]

theorem threeBoxClusterRegionNoise_mes_separable_iff (A : Finset (Vertex 3)) :
    (((threeBoxClusterRegionNoise A).prod (CPTPMap.id (dIn := Fin 2)))
      (MState.pure (Ket.MES (Fin 2)))).IsSeparable ↔
      ¬ ((1, 2) ∈ A ∧ (1, 1) ∈ A ∧ ((0, 1) ∈ A ∨ (0, 0) ∈ A)) := by
  constructor
  · intro hs hA
    have hp := pure_product_of_local_decode (threeBoxClusterRegionDecoder A hA)
      _ (Ket.MES (Fin 2)) hs (decode_noise_reference A hA _)
    exact Ket.MES_isEntangled hp
  · intro hn
    exact threeBoxClusterRegionNoise_reference_separable A hn _

example :
    ¬ (((threeBoxClusterRegionNoise ({(1, 2), (1, 1), (0, 1)} : Finset (Vertex 3))).prod
      (CPTPMap.id (dIn := Fin 2))) (MState.pure (Ket.MES (Fin 2)))).IsSeparable ∧
    ¬ (((threeBoxClusterRegionNoise ({(1, 2), (1, 1), (0, 0)} : Finset (Vertex 3))).prod
      (CPTPMap.id (dIn := Fin 2))) (MState.pure (Ket.MES (Fin 2)))).IsSeparable := by
  constructor <;> intro hs <;>
    exact (threeBoxClusterRegionNoise_mes_separable_iff _).mp hs (by decide)

example : (({(1, 2)}ᶜ : Finset (Vertex 3)).card = 8) ∧
    (((threeBoxClusterRegionNoise ({(1, 2)}ᶜ : Finset (Vertex 3))).prod
      (CPTPMap.id (dIn := Fin 2))) (MState.pure (Ket.MES (Fin 2)))).IsSeparable := by
  exact ⟨by decide, (threeBoxClusterRegionNoise_mes_separable_iff _).mpr (by decide)⟩

example :
    (((threeBoxClusterRegionNoise ∅).prod (CPTPMap.id (dIn := Fin 2)))
      (MState.pure (Ket.MES (Fin 2)))).IsSeparable ∧
    ¬ (((threeBoxClusterRegionNoise Finset.univ).prod (CPTPMap.id (dIn := Fin 2)))
      (MState.pure (Ket.MES (Fin 2)))).IsSeparable := by
  constructor
  · exact (threeBoxClusterRegionNoise_mes_separable_iff _).mpr (by decide)
  · intro hs
    exact (threeBoxClusterRegionNoise_mes_separable_iff _).mp hs (by decide)

example {R : Type*} [Fintype R] [DecidableEq R] (τ : MState R) :
    let N := threeBoxClusterRegionNoise ({(1, 2), (1, 1), (0, 1)} : Finset (Vertex 3))
    let ρ : MState (Fin 2) := MState.ofClassical (ProbDistribution.constant 0)
    (N.prod (CPTPMap.id (dIn := R))) (ρ.prod τ) = (N ρ).prod τ ∧
      ((N.prod (CPTPMap.id (dIn := R))) (ρ.prod τ)).IsSeparable := by
  dsimp only
  rw [local_product]
  exact ⟨rfl, MState.IsSeparable_prod _ _⟩

assert_pure_kernel threeBoxClusterRegionNoise_mes_separable_iff
end PhysProof.GridAreaLaw
