import PhysProof.Physics.Gravity.SurfaceFactorSize

/-! How Large the Surface Factor Can Be — If a cell of size ε holds at most S₀ for observers at every speed, entropy per area is at most S₀/ε². Every value up to S₀/(36ε²) occurs, so even a known cell sets only a ceiling. -/

open Set Filter Topology Asymptotics PhysProof.Gravity.CellEntropyBound
  PhysProof.Gravity.CellEntropyLimitedFrames PhysProof.Gravity.BoxEntropy
  PhysProof.Gravity.LargeBoxEntropy PhysProof.Gravity.OneSurfaceFactor
  PhysProof.Gravity.SurfaceFactorExample PhysProof.Gravity.ZeroFactorExamples
  PhysProof.Gravity.SurfaceFactorSize PhysProof.Gravity.BoxEntropyExamples
open scoped ENNReal NNReal

noncomputable section

namespace PhysProof.Gravity.SurfaceFactorRange

section

variable {S : Set (Fin 4 → ℝ) → ℝ≥0∞} {ε σ : ℝ} {S₀ : ℝ≥0∞} {η : ℝ → ℝ} {L : Fin 3 → ℝ}

theorem closure_box_bounds {z : Space} (hz : z ∈ closure (box L)) (j : Fin 3) :
    0 ≤ z j ∧ z j ≤ L j := by
  have h1 : IsClosed {x : Space | 0 ≤ x j ∧ x j ≤ L j} := by
    have h0 : Continuous fun x : Space => x j := by fun_prop
    exact (isClosed_le continuous_const h0).inter (isClosed_le h0 continuous_const)
  have h2 : box L ⊆ {x : Space | 0 ≤ x j ∧ x j ≤ L j} := fun x hx => ⟨(hx j).1, (hx j).2.le⟩
  exact closure_minimal h2 h1 hz

theorem wallDistance_frontier_box (z : Space) (hz : z ∈ frontier (box L)) :
    wallDistance L z = 0 := by
  have hsub : room L ⊆ box L := fun x hx j => ⟨(hx j).1.le, (hx j).2⟩
  refine le_antisymm (not_lt.mp fun h => hz.2 ?_) ?_
  · exact interior_maximal hsub (isOpen_room L) (wallDistance_pos_iff.mp h)
  · obtain ⟨j, hj⟩ := exists_wallDistance_eq L z
    obtain ⟨h1, h2⟩ := closure_box_bounds hz.1 j
    rw [hj]
    exact le_min h1 (sub_nonneg.mpr h2)

theorem entropy_box_le_wallCount (hS : ∀ Γ, IsCellEntropyUpTo S ε S₀ Γ) (hε : 0 < ε)
    (hL : ∀ j, 0 < L j) : S (slice 0 (box L)) ≤ wallCount L ε * S₀ := by
  set w := L 0 / 2 with hw
  have hw0 : 0 < w := half_pos (hL 0)
  set η := Real.arcosh (1 + w / ε) with hη
  have hcosh : Real.cosh η = 1 + w / ε :=
    Real.cosh_arcosh (le_add_of_nonneg_right (by positivity))
  have hwη : w < ε * Real.cosh η := by
    rw [hcosh, mul_add, mul_div_cancel₀ _ hε.ne']
    linarith
  have hη0 : 0 ≤ η := Real.arcosh_nonneg (le_add_of_nonneg_right (by positivity))
  have hv0 : 0 ≤ Real.tanh η := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr hη0) (Real.cosh_pos η).le
  have hv1 : Real.tanh η < 1 := Real.tanh_lt_one η
  have hτ := slowerThanLight_wallDistance L hv0
  rw [← (hS 1).bending (box L) _ _ hv1 hτ fun z hz => by simp [wallDistance_frontier_box z hz]]
  set τ : Space → ℝ := fun x => Real.tanh η * wallDistance L x with hτdef
  let s : Finset (Σ _ : Fin 3 × Bool, Fin 3 → ℕ) :=
    (Finset.univ : Finset (Fin 3 × Bool)).sigma fun p => wallCells L ε p.1
  let P : (Σ _ : Fin 3 × Bool, Fin 3 → ℕ) → Set (Fin 4 → ℝ) := fun p =>
    if p.1.2 then tile (Real.tanh η) 0 0 w ε p.1.1 p.2
    else tile (Real.tanh (-η)) (L p.1.1) (L p.1.1 - w) w ε p.1.1 p.2
  have hcard : s.card = wallCount L ε := by
    simp only [s, Finset.card_sigma, wallCells, Fintype.card_piFinset, wallCount,
      Fintype.sum_prod_type, Fin.sum_univ_three, Fin.prod_univ_three, Fintype.sum_bool]
    simp
    ring
  have hmem (x : Space) (hx : x ∈ box L) (i : Fin 3) :
      (fun j => if j = i then 0 else ⌊x j / ε⌋₊) ∈ wallCells L ε i := by
    rw [wallCells, Fintype.mem_piFinset]
    intro j
    by_cases h : j = i
    · simp [h]
    · simp only [h, ite_false, Finset.mem_range]
      refine (Nat.floor_lt (div_nonneg (hx j).1 hε.le)).mpr ?_
      exact (div_lt_div_of_pos_right (hx j).2 hε).trans_le (Nat.le_ceil _)
  have hzero : (0 : Space) ∈ box L := fun j => ⟨le_rfl, hL j⟩
  have hne : s.Nonempty :=
    ⟨⟨(0, true), _⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hmem 0 hzero 0⟩⟩
  rw [← hcard]
  refine le_card_mul_of_covered (hS 1).subadditive hne (P := P) ?_ ?_ ?_
  · rintro ⟨⟨i, _ | _⟩, k⟩ -
    · simpa [P] using entropy_tile_le (hS (Real.cosh η)) (η := -η) (Real.cosh_neg η).le
        (by rwa [Real.cosh_neg]) (L i) (L i - w) i k
    · simpa [P] using entropy_tile_le (hS (Real.cosh η)) le_rfl hwη 0 0 i k
  · rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ hne
    have hxy : x ≠ y := fun h => hne (by rw [h])
    rw [spacelike_event_iff]
    exact (hτ x y).trans_lt
      (mul_lt_of_lt_one_left (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) hv1)
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := exists_wallDistance_eq L x
    have hdepth : wallDistance L x ≤ w := by
      have h1 := wallDistance_le L x 0
      have h2 := min_le_left (x 0) (L 0 - x 0)
      have h3 := min_le_right (x 0) (L 0 - x 0)
      linarith
    have hcells : ∀ j ≠ i, ((if j = i then 0 else ⌊x j / ε⌋₊ : ℕ) : ℝ) * ε ≤ x j ∧
        x j < ((if j = i then 0 else ⌊x j / ε⌋₊ : ℕ) + 1) * ε := fun j hj => by
      simp only [hj, ite_false]
      exact ⟨(le_div_iff₀ hε).mp (Nat.floor_le (div_nonneg (hx j).1 hε.le)),
        (div_lt_iff₀ hε).mp (Nat.lt_floor_add_one _)⟩
    simp only [mem_iUnion, exists_prop]
    rcases min_choice (x i) (L i - x i) with h | h
    · refine ⟨⟨(i, true), _⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hmem x hx i⟩, ?_⟩
      have h1 := hi.trans h
      refine ⟨by simp [hτdef, h1, event_zero, event_succ], (hx i).1, ?_, hcells⟩
      rw [event_succ]
      linarith
    · refine ⟨⟨(i, false), _⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hmem x hx i⟩, ?_⟩
      have h1 := hi.trans h
      refine ⟨?_, ?_, ?_, hcells⟩
      · simp only [event_zero, event_succ, hτdef, h1, Real.tanh_neg]
        ring
      · rw [event_succ]
        linarith
      · rw [event_succ]
        linarith [(hx i).2]

theorem tendsto_wallCount (hε : 0 < ε) (hL : ∀ j, 0 < L j) :
    Tendsto (fun t : ℝ => (wallCount (t • L) ε : ℝ) / t ^ 2) atTop (𝓝 (wallArea L / ε ^ 2)) := by
  have h1 (j : Fin 3) : Tendsto (fun t : ℝ => (⌈(t • L) j / ε⌉₊ : ℝ) / t) atTop
      (𝓝 (L j / ε)) := by
    have h2 := tendsto_nat_ceil_mul_div_atTop (R := ℝ) (a := L j / ε) (div_pos (hL j) hε).le
    refine h2.congr fun t => ?_
    rw [Pi.smul_apply, smul_eq_mul, mul_div_assoc, mul_comm]
  have h3 := (((h1 1).mul (h1 2)).add (((h1 0).mul (h1 2)).add ((h1 0).mul (h1 1)))).const_mul 2
  have h4 : 2 * (L 1 / ε * (L 2 / ε) + (L 0 / ε * (L 2 / ε) + L 0 / ε * (L 1 / ε))) =
      wallArea L / ε ^ 2 := by
    rw [wallArea]
    field_simp
    ring
  rw [h4] at h3
  refine h3.congr fun t => ?_
  rw [wallCount]
  push_cast
  ring

theorem factor_le_one_cell_per_patch (hε : 0 < ε) (hS₀ : S₀ ≠ ⊤)
    (hS : ∀ Γ, IsCellEntropyUpTo S ε S₀ Γ) (h : HasSurfaceFactor (atRest S) σ) :
    σ ≤ S₀.toReal / ε ^ 2 := by
  have h1 : ∀ j, (0 : ℝ) < (1 : Fin 3 → ℝ) j := fun j => one_pos
  have h2 := (tendsto_wallCount hε h1).mul_const S₀.toReal
  have h3 := (h 1 h1).tendsto_div_nhds_zero
  have h4 : wallArea (1 : Fin 3 → ℝ) = 6 := by norm_num [wallArea]
  have h5 : Tendsto (fun t : ℝ => (wallCount (t • (1 : Fin 3 → ℝ)) ε : ℝ) / t ^ 2 * S₀.toReal -
      (atRest S (box (t • 1)) - σ * wallArea (t • 1)) / t ^ 2) atTop
        (𝓝 (wallArea 1 / ε ^ 2 * S₀.toReal - 0)) := h2.sub h3
  have h6 : σ * 6 ≤ wallArea 1 / ε ^ 2 * S₀.toReal - 0 := by
    refine ge_of_tendsto h5 ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have h7 : ∀ j, 0 < (t • (1 : Fin 3 → ℝ)) j := fun j => by simpa using ht
    have h8 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hS₀)
      (entropy_box_le_wallCount hS hε h7)
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h8
    have h9 : atRest S (box (t • 1)) ≤ wallCount (t • (1 : Fin 3 → ℝ)) ε * S₀.toReal := h8
    rw [wallArea_smul, h4, div_mul_eq_mul_div, ← sub_div, le_div_iff₀ (by positivity)]
    linarith
  rw [h4, sub_zero] at h6
  rw [show 6 / ε ^ 2 * S₀.toReal = S₀.toReal / ε ^ 2 * 6 by ring] at h6
  linarith

theorem isCellEntropyUpTo_mono {S₁ : ℝ≥0∞} (h : S₀ ≤ S₁) {Γ : ℝ}
    (hS : IsCellEntropyUpTo S ε S₀ Γ) : IsCellEntropyUpTo S ε S₁ Γ where
  subadditive := hS.subadditive
  bending := hS.bending
  cell_le i η hη a A hA := (hS.cell_le i η hη a A hA).trans h

theorem scale (h : SurfaceRules S ε S₀ η σ) {a : ℝ} (ha : 0 ≤ a) :
    SurfaceRules (zoomed a.toNNReal 1 S) ε (ENNReal.ofReal a * S₀) (fun x => a * η x) (a * σ) := by
  have h1 := h.zoom a.toNNReal one_pos
  simp only [div_one, one_pow, mul_one, one_mul, Real.coe_toNNReal a ha] at h1
  exact h1

def Possible (ε : ℝ) (S₀ : ℝ≥0∞) : Set ℝ := {σ | ∃ S η, SurfaceRules S ε S₀ η σ}

theorem possible_of_le {τ : ℝ} (h : σ ∈ Possible ε S₀) (h0 : 0 ≤ τ) (hτ : τ ≤ σ) :
    τ ∈ Possible ε S₀ := by
  obtain ⟨S, η, hS⟩ := h
  rcases (h0.trans hτ).eq_or_lt with h1 | h1
  · obtain rfl : τ = σ := le_antisymm hτ (h1 ▸ h0)
    exact ⟨S, η, hS⟩
  · have h2 := scale hS (div_nonneg h0 h1.le)
    rw [div_mul_cancel₀ _ h1.ne'] at h2
    refine ⟨_, _, { h2 with cell := fun Γ => isCellEntropyUpTo_mono ?_ (h2.cell Γ) }⟩
    refine mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.mpr ?_)
    exact (div_le_one h1).mpr hτ

end

theorem surfaceRules_repairedPairs {ε : ℝ} (hε : 0 < ε) :
    SurfaceRules (repairedPairs ε) ε (ENNReal.ofReal (36 * ε ^ 3)) 0 ε := by
  have h {X : Set Space} (hX : X ∈ blocks) := atRest_repairedPairs hε hX
  have hb (L : Fin 3 → ℝ) : box L ∈ blocks := cuboid_mem_blocks 0 L
  have hE := neighbourPairs_isBlockEntropy ε
  refine ⟨isCellEntropyUpTo_repairedPairs hε, ⟨fun X hX => ?_, fun X hX Y hY => ?_,
    fun X hX Y hY hXY => ?_, fun a X hX => ?_⟩, fun L i u v u' v' hL h1 h2 h3 => ?_,
    tendsto_const_nhds, fun L τ => ?_, fun L hL => ?_⟩
  · rw [h hX]
    exact hE.nonneg X hX
  · rw [h hX, h hY, h (union_mem_blocks hX hY), h (inter_mem_blocks hX hY)]
    exact hE.strongSubadditive X hX Y hY
  · rw [h hX, h hY, h (union_mem_blocks hX hY)]
    exact hE.triangle X hX Y hY hXY
  · rw [h hX, h (shift_mem_blocks a hX)]
    exact hE.shift a X hX
  · have hs := slab_mem_blocks L i
    have h4 := neighbourPairs_shareFadesAcross hε L i u v u' v' hL h1 h2 h3
    rw [shared, slab_union] at h4 ⊢
    rwa [h (hs u v), h (hs u' v'), h (union_mem_blocks (hs u v) (hs u' v'))]
  · rw [h (hb _), h (hb _)]
    exact neighbourPairs_sameInAllDirections hε L τ
  · refine (Asymptotics.isLittleO_zero _ _).congr' ?_ .rfl
    filter_upwards [eventually_le_smul hL ε] with t ht
    rw [h (hb _)]
    exact (sub_eq_zero.mpr (neighbourPairs_box hε ht)).symm

theorem range_of_factor {ε : ℝ} (hε : 0 < ε) {S₀ : ℝ≥0∞} (hS₀ : S₀ ≠ ⊤) :
    Icc 0 (S₀.toReal / (36 * ε ^ 2)) ⊆ Possible ε S₀ ∧
      Possible ε S₀ ⊆ Icc 0 (S₀.toReal / ε ^ 2) ∧ (Possible ε S₀).OrdConnected := by
  have hsub : Possible ε S₀ ⊆ Icc 0 (S₀.toReal / ε ^ 2) := by
    rintro σ ⟨S, η, h⟩
    obtain ⟨τ, h1, -, h2⟩ := entropy_has_factor hε hS₀ h.cell h.quantum h.share h.fades h.turn
    exact ⟨factor_unique h.quantum (wallBounded_atRest h.cell hε hS₀) h2 h.factor ▸ h1,
      factor_le_one_cell_per_patch hε hS₀ h.cell h.factor⟩
  have htop : S₀.toReal / (36 * ε ^ 2) ∈ Possible ε S₀ := by
    have h0 : 0 ≤ S₀.toReal / (36 * ε ^ 3) := by positivity
    have h1 := scale (surfaceRules_repairedPairs hε) h0
    rw [← ENNReal.ofReal_mul h0, div_mul_cancel₀ _ (by positivity), ENNReal.ofReal_toReal hS₀,
      show S₀.toReal / (36 * ε ^ 3) * ε = S₀.toReal / (36 * ε ^ 2) by field_simp] at h1
    exact ⟨_, _, h1⟩
  exact ⟨fun τ hτ => possible_of_le htop hτ.1 hτ.2, hsub,
    ⟨fun x hx y hy z hz => possible_of_le hy ((hsub hx).1.trans hz.1) hz.2⟩⟩

assert_no_sorry range_of_factor
assert_pure_kernel entropy_box_le_wallCount
assert_pure_kernel factor_le_one_cell_per_patch
assert_pure_kernel range_of_factor

end PhysProof.Gravity.SurfaceFactorRange
