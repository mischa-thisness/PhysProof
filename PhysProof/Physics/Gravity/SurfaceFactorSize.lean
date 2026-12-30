import PhysProof.Physics.Gravity.PositiveSurfaceFactor
import PhysProof.Physics.Gravity.ZeroFactorExamples

/-! No Rule Without a Length Fixes the Surface Factor — Zooming by c keeps the rules, for cells 1/c as wide, and multiplies the factor by c². So a rule blind to scale that allows one positive size allows all. Factors of a sum add up. -/

open Set Filter Topology Asymptotics PhysProof.Gravity.CellEntropyBound
  PhysProof.Gravity.CellEntropyLimitedFrames PhysProof.Gravity.BoxEntropy
  PhysProof.Gravity.LargeBoxEntropy PhysProof.Gravity.OneSurfaceFactor
  PhysProof.Gravity.ZeroFactorExamples PhysProof.Gravity.BoxEntropyExamples
open scoped ENNReal NNReal

noncomputable section

namespace PhysProof.Gravity.SurfaceFactorSize

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure SurfaceRules (S : Set (Fin 4 → ℝ) → ℝ≥0∞) (ε : ℝ) (S₀ : ℝ≥0∞) (η : ℝ → ℝ) (σ : ℝ) :
    Prop where
  cell : ∀ Γ, IsCellEntropyUpTo S ε S₀ Γ
  quantum : IsBlockEntropy (atRest S)
  share : ShareFadesAcross (atRest S) ε η
  fades : Tendsto η atTop (𝓝 0)
  turn : SameInAllDirections (atRest S)
  factor : HasSurfaceFactor (atRest S) σ

def zoomed (a : ℝ≥0) (c : ℝ) (S : Set (Fin 4 → ℝ) → ℝ≥0∞) (A : Set (Fin 4 → ℝ)) : ℝ≥0∞ :=
  a * S ((c • ·) '' A)

section

variable {S : Set (Fin 4 → ℝ) → ℝ≥0∞} {ε σ : ℝ} {S₀ : ℝ≥0∞} {η : ℝ → ℝ}

theorem smul_event (c t : ℝ) (x : Space) : c • event t x = event (c * t) (c • x) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j <;> simp [event_zero, event_succ]

theorem image_smul_slice {c : ℝ} (hc : c ≠ 0) (τ : Space → ℝ) (X : Set Space) :
    (c • ·) '' slice τ X = slice (fun x => c * τ (c⁻¹ • x)) (grown c X) := by
  simp only [slice, grown, image_image]
  refine image_congr fun x _ => ?_
  rw [smul_event, inv_smul_smul₀ hc]

theorem atRest_zoomed (a : ℝ≥0) {c : ℝ} (hc : c ≠ 0) (X : Set Space) :
    atRest (zoomed a c S) X = a * atRest S (grown c X) := by
  have h : (fun x : Space => c * (0 : Space → ℝ) (c⁻¹ • x)) = 0 := by
    funext x
    simp
  rw [atRest, zoomed, image_smul_slice hc, h, ENNReal.toReal_mul, ENNReal.coe_toReal, atRest]

theorem frontier_grown {c : ℝ} (hc : c ≠ 0) (X : Set Space) :
    frontier (grown c X) = grown c (frontier X) :=
  ((Homeomorph.smulOfNeZero c hc).image_frontier X).symm

theorem spacelike_smul {c : ℝ} (hc : c ≠ 0) {a b : Fin 4 → ℝ} (h : Spacelike a b) :
    Spacelike (c • a) (c • b) := by
  unfold Spacelike at h ⊢
  rw [← smul_sub, lorentzInner, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, ← mul_assoc]
  exact mul_pos (mul_self_pos.mpr hc) h

theorem smul_boostAlong (c : ℝ) (i : Fin 3) (η : ℝ) (e : Fin 4 → ℝ) :
    c • boostAlong i η e = boostAlong i η (c • e) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [Pi.smul_apply, smul_eq_mul, boostAlong_zero]
    ring
  · by_cases hj : j = i
    · subst hj
      simp only [Pi.smul_apply, smul_eq_mul, boostAlong_self]
      ring
    · simp only [Pi.smul_apply, boostAlong_other hj]

theorem isCellEntropyUpTo_zoomed (a : ℝ≥0) {c Γ : ℝ} (hc : 0 < c)
    (hS : IsCellEntropyUpTo S ε S₀ Γ) :
    IsCellEntropyUpTo (zoomed a c S) (ε / c) (a * S₀) Γ where
  subadditive A B h := by
    rw [zoomed, zoomed, zoomed, image_union, ← mul_add]
    refine mul_le_mul_right (hS.subadditive _ _ ?_) _
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact spacelike_smul hc.ne' (h x hx y hy)
  bending X τ v hv hτ hX := by
    have h0 : (fun x : Space => c * (0 : Space → ℝ) (c⁻¹ • x)) = 0 := by
      funext x
      simp
    rw [zoomed, zoomed, image_smul_slice hc.ne', image_smul_slice hc.ne', h0]
    refine congrArg _ (hS.bending _ _ v hv (fun x y => ?_) fun z hz => ?_)
    · have h1 := mul_le_mul_of_nonneg_left (hτ (c⁻¹ • x) (c⁻¹ • y)) hc.le
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc)] at h1
      rw [← mul_sub, abs_mul, abs_of_pos hc]
      refine h1.trans_eq ?_
      field_simp
    · rw [frontier_grown hc.ne'] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      simp only
      rw [inv_smul_smul₀ hc.ne', hX y hy, mul_zero]
  cell_le i η hη b A hA := by
    have h1 : (c • ·) '' ((· + b) '' (boostAlong i η '' A)) =
        (· + c • b) '' (boostAlong i η '' ((c • ·) '' A)) := by
      simp only [image_image, smul_add, smul_boostAlong]
    rw [zoomed, h1]
    refine mul_le_mul_right (hS.cell_le i η hη _ _ ?_) _
    rintro _ ⟨e, he, rfl⟩
    obtain ⟨h2, h3⟩ := mem_slice_zero.mp (hA he)
    refine mem_slice_zero.mpr ⟨by simp [h2], fun j => ⟨mul_nonneg hc.le (h3 j).1, ?_⟩⟩
    have h4 := (lt_div_iff₀ hc).mp (h3 j).2
    simpa [mul_comm] using h4

theorem shared_zoomed (a : ℝ≥0) {c : ℝ} (hc : 0 < c) (L : Fin 3 → ℝ) (i : Fin 3)
    (u v u' v' : ℝ) : shared (atRest (zoomed a c S)) L i u v u' v' =
      a * shared (atRest S) (c • L) i (c * u) (c * v) (c * u') (c * v') := by
  simp only [shared, slab_union, atRest_zoomed a hc.ne', grown_union, grown_slab hc]
  ring

theorem SurfaceRules.zoom (h : SurfaceRules S ε S₀ η σ) (a : ℝ≥0) {c : ℝ} (hc : 0 < c) :
    SurfaceRules (zoomed a c S) (ε / c) (a * S₀) (fun x => a * c ^ 2 * η (c * x))
      (a * c ^ 2 * σ) where
  cell Γ := isCellEntropyUpTo_zoomed a hc (h.cell Γ)
  quantum :=
    { nonneg := fun X hX => by
        rw [atRest_zoomed a hc.ne']
        exact mul_nonneg a.coe_nonneg (h.quantum.nonneg _ (grown_mem_blocks hc hX))
      strongSubadditive := fun X hX Y hY => by
        simp only [atRest_zoomed a hc.ne', grown_union, grown_inter hc, ← mul_add]
        exact mul_le_mul_of_nonneg_left (h.quantum.strongSubadditive _ (grown_mem_blocks hc hX) _
          (grown_mem_blocks hc hY)) a.coe_nonneg
      triangle := fun X hX Y hY hd => by
        simp only [atRest_zoomed a hc.ne', grown_union, ← mul_add]
        refine mul_le_mul_of_nonneg_left (h.quantum.triangle _ (grown_mem_blocks hc hX) _
          (grown_mem_blocks hc hY) ?_) a.coe_nonneg
        rw [disjoint_iff_inter_eq_empty, ← grown_inter hc, disjoint_iff_inter_eq_empty.mp hd,
          grown, image_empty]
      shift := fun b X hX => by
        rw [atRest_zoomed a hc.ne', atRest_zoomed a hc.ne', grown_shift,
          h.quantum.shift _ _ (grown_mem_blocks hc hX)] }
  share L i u v u' v' hL h1 h2 h3 := by
    have h4 (x : ℝ) (hx : ε / c ≤ x) : ε ≤ c * x := by
      rw [mul_comm]
      exact (div_le_iff₀ hc).mp hx
    have h5 := h.share (c • L) i (c * u) (c * v) (c * u') (c * v') (fun j hj => h4 _ (hL j hj))
      (by rw [← mul_sub]; exact h4 _ h1) (by rw [← mul_sub]; exact h4 _ h2)
      (by rw [← mul_sub]; exact h4 _ h3)
    rw [shared_zoomed a hc]
    refine (mul_le_mul_of_nonneg_left h5 a.coe_nonneg).trans_eq ?_
    simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, ← mul_sub]
    ring
  fades := by
    have h1 := (h.fades.comp (tendsto_id.const_mul_atTop hc)).const_mul (a * c ^ 2 : ℝ)
    simpa using h1
  turn L τ := by
    simp only [atRest_zoomed a hc.ne', grown_box hc]
    rw [show c • (L ∘ τ) = (c • L) ∘ τ from rfl, h.turn]
  factor L hL := by
    have h1 : ∀ j, 0 < (c • L) j := fun j => mul_pos hc (hL j)
    refine ((h.factor _ h1).const_mul_left (a : ℝ)).congr_left fun t => ?_
    rw [atRest_zoomed a hc.ne', grown_box hc, smul_comm t c L, wallArea_smul c]
    ring

theorem isBounded_of_mem_blocks {X : Set Space} (hX : X ∈ blocks) : Bornology.IsBounded X := by
  obtain ⟨F, rfl⟩ := hX
  refine (Bornology.isBounded_biUnion F.finite_toSet).mpr fun p _ => ?_
  have h1 : Bornology.IsBounded (WithLp.ofLp ⁻¹' Icc p.1 p.2 : Set Space) :=
    (PiLp.antilipschitzWith_ofLp 2 fun _ : Fin 3 => ℝ).isBounded_preimage
      (Metric.isBounded_Icc p.1 p.2)
  exact h1.subset fun x hx => ⟨fun j => (hx j).1, fun j => (hx j).2.le⟩

theorem SurfaceRules.add {S₁ S₂ : Set (Fin 4 → ℝ) → ℝ≥0∞} {s₁ s₂ : ℝ≥0∞} {η₁ η₂ : ℝ → ℝ}
    {σ₁ σ₂ : ℝ} (hε : 0 < ε) (h1 : s₁ ≠ ⊤) (h2 : s₂ ≠ ⊤) (hS₁ : SurfaceRules S₁ ε s₁ η₁ σ₁)
    (hS₂ : SurfaceRules S₂ ε s₂ η₂ σ₂) :
    SurfaceRules (fun A => S₁ A + S₂ A) ε (s₁ + s₂) (fun x => η₁ x + η₂ x) (σ₁ + σ₂) := by
  have hb (X : Set Space) (hX : X ∈ blocks) :
      atRest (fun A => S₁ A + S₂ A) X = atRest S₁ X + atRest S₂ X :=
    ENNReal.toReal_add (entropy_ne_top_of_isBounded hS₁.cell hε h1 (isBounded_of_mem_blocks hX))
      (entropy_ne_top_of_isBounded hS₂.cell hε h2 (isBounded_of_mem_blocks hX))
  have hbox (L : Fin 3 → ℝ) := hb (box L) (cuboid_mem_blocks 0 L)
  refine ⟨fun Γ => ⟨fun A B h => ?_, fun X τ v hv hτ hX => ?_, fun i η hη a A hA => ?_⟩,
    ⟨fun X hX => ?_, fun X hX Y hY => ?_, fun X hX Y hY hd => ?_, fun a X hX => ?_⟩,
    fun L i u v u' v' hL h3 h4 h5 => ?_, ?_, fun L τ => ?_, fun L hL => ?_⟩
  · refine (add_le_add ((hS₁.cell Γ).subadditive A B h)
      ((hS₂.cell Γ).subadditive A B h)).trans_eq ?_
    ring
  · simp only [(hS₁.cell Γ).bending X τ v hv hτ hX, (hS₂.cell Γ).bending X τ v hv hτ hX]
  · exact add_le_add ((hS₁.cell Γ).cell_le i η hη a A hA) ((hS₂.cell Γ).cell_le i η hη a A hA)
  · rw [hb X hX]
    exact add_nonneg (hS₁.quantum.nonneg X hX) (hS₂.quantum.nonneg X hX)
  · rw [hb _ hX, hb _ hY, hb _ (union_mem_blocks hX hY), hb _ (inter_mem_blocks hX hY)]
    linarith [hS₁.quantum.strongSubadditive X hX Y hY, hS₂.quantum.strongSubadditive X hX Y hY]
  · rw [hb _ hX, hb _ hY, hb _ (union_mem_blocks hX hY)]
    linarith [hS₁.quantum.triangle X hX Y hY hd, hS₂.quantum.triangle X hX Y hY hd]
  · rw [hb _ hX, hb _ (shift_mem_blocks a hX), hS₁.quantum.shift a X hX,
      hS₂.quantum.shift a X hX]
  · have h6 := hS₁.share L i u v u' v' hL h3 h4 h5
    have h7 := hS₂.share L i u v u' v' hL h3 h4 h5
    have h8 := slab_mem_blocks L i
    rw [shared, slab_union] at h6 h7 ⊢
    rw [hb _ (h8 u v), hb _ (h8 u' v'), hb _ (union_mem_blocks (h8 u v) (h8 u' v'))]
    linarith
  · simpa using hS₁.fades.add hS₂.fades
  · rw [hbox, hbox, hS₁.turn, hS₂.turn]
  · refine ((hS₁.factor L hL).add (hS₂.factor L hL)).congr_left fun t => ?_
    rw [hbox]
    ring

theorem rule_without_length_allows_every_size {P : (Set (Fin 4 → ℝ) → ℝ≥0∞) → ℝ≥0∞ → Prop}
    (hP : ∀ S S₀, P S S₀ → ∀ c : ℝ, 0 < c → P (zoomed 1 c S) S₀) (h : SurfaceRules S ε S₀ η σ)
    (hS : P S S₀) (hσ : 0 < σ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ c > 0, P (zoomed 1 c S) S₀ ∧
      SurfaceRules (zoomed 1 c S) (ε / c) S₀ (fun x => c ^ 2 * η (c * x)) τ := by
  obtain ⟨c, hc, h2⟩ : ∃ c > 0, c ^ 2 * σ = τ :=
    ⟨√(τ / σ), Real.sqrt_pos.mpr (div_pos hτ hσ), by
      rw [Real.sq_sqrt (div_pos hτ hσ).le, div_mul_cancel₀ _ hσ.ne']⟩
  have h1 := h.zoom 1 hc
  simp only [ENNReal.coe_one, NNReal.coe_one, one_mul, h2] at h1
  exact ⟨c, hc, hP S S₀ hS c hc, h1⟩

theorem no_rule_without_length_fixes_factor {P : (Set (Fin 4 → ℝ) → ℝ≥0∞) → ℝ≥0∞ → Prop}
    (hP : ∀ S S₀, P S S₀ → ∀ c : ℝ, 0 < c → P (zoomed 1 c S) S₀) (h : SurfaceRules S ε S₀ η σ)
    (hS : P S S₀) (hε : 0 < ε) (hS₀ : S₀ ≠ ⊤)
    (hfix : ∀ S' ε' S₀' η' σ', 0 < ε' → S₀' ≠ ⊤ → P S' S₀' → SurfaceRules S' ε' S₀' η' σ' →
      σ' = σ) : σ = 0 := by
  have h1 := h.zoom 1 two_pos
  rw [ENNReal.coe_one, one_mul] at h1
  have h2 := hfix _ _ _ _ _ (div_pos hε two_pos) hS₀ (hP S S₀ hS 2 two_pos) h1
  push_cast at h2
  linarith

end

assert_no_sorry no_rule_without_length_fixes_factor
assert_pure_kernel SurfaceRules.zoom
assert_pure_kernel SurfaceRules.add
assert_pure_kernel rule_without_length_allows_every_size
assert_pure_kernel no_rule_without_length_fixes_factor

end PhysProof.Gravity.SurfaceFactorSize
