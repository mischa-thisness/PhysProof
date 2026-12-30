import PhysProof.Physics.Gravity.SurfaceFactorRange
import PhysProof.Physics.Gravity.StrengthOfGravityFromEntropy

/-! What Two Sides of a Flat Horizon Share — Two large boxes that touch along a flat face share twice the surface factor per area. If the heat rule holds with this factor, cells of size ε holding S₀ give G ≥ ε²/(4ħS₀). -/

open Set Filter Topology Asymptotics PhysProof.Gravity.CellEntropyBound
  PhysProof.Gravity.CellEntropyLimitedFrames PhysProof.Gravity.BoxEntropy
  PhysProof.Gravity.LargeBoxEntropy PhysProof.Gravity.OneSurfaceFactor
  PhysProof.Gravity.SurfaceFactorSize PhysProof.Gravity.SurfaceFactorRange
  PhysProof.Gravity.StrengthOfGravityFromEntropy PhysProof.CoordinateCurvature
  PhysProof.EinsteinFromClausius
open scoped ENNReal Matrix

noncomputable section

namespace PhysProof.Gravity.EntropyAcrossFlatHorizon

def faceArea (L : Fin 3 → ℝ) (i : Fin 3) : ℝ := ∏ j ∈ Finset.univ.erase i, L j

section

variable {s : Set Space → ℝ} {σ : ℝ}

theorem wallArea_update (L : Fin 3 → ℝ) (i : Fin 3) (a b : ℝ) :
    wallArea (Function.update L i a) + wallArea (Function.update L i b) -
      wallArea (Function.update L i (a + b)) = 2 * faceArea L i := by
  have h0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  have h1 : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
  have h2 : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
  fin_cases i <;> simp [wallArea, faceArea, h0, h1, h2] <;> ring

theorem faceArea_pos {L : Fin 3 → ℝ} (hL : ∀ j, 0 < L j) (i : Fin 3) : 0 < faceArea L i :=
  Finset.prod_pos fun j _ => hL j

theorem shared_across_face (hs : IsBlockEntropy s) (h : HasSurfaceFactor s σ) {L : Fin 3 → ℝ}
    (hL : ∀ j, 0 < L j) (i : Fin 3) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun t : ℝ => shared s (t • L) i 0 (t * a) (t * a) (t * (a + b)) /
      (t ^ 2 * faceArea L i)) atTop (𝓝 (2 * σ)) := by
  have hF := faceArea_pos hL i
  have hpos {c : ℝ} (hc : 0 < c) : ∀ j, 0 < Function.update L i c j := fun j => by
    by_cases hj : j = i
    · simp [hj, hc]
    · simp [hj, hL j]
  have h1 {c : ℝ} (hc : 0 < c) := (h _ (hpos hc)).tendsto_div_nhds_zero
  have h2 := (((h1 ha).add (h1 hb)).sub (h1 (add_pos ha hb))).div_const (faceArea L i)
  have h3 := h2.add_const (2 * σ)
  simp only [add_zero, sub_zero, zero_div, zero_add] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hu (c : ℝ) : Function.update (t • L) i (t * c) = t • Function.update L i c := by
    ext j
    by_cases hj : j = i <;> simp [hj]
  have hI : Ico 0 (t * a) ∪ Ico (t * a) (t * (a + b)) = Ico 0 (t * (a + b)) :=
    Ico_union_Ico_eq_Ico (by positivity) (by nlinarith)
  rw [shared, hI, entropy_slab_eq hs (t • L) i (t * a), ← mul_sub, add_sub_cancel_left,
    slab_eq_box, slab_eq_box, slab_eq_box, hu, hu, hu]
  simp only [wallArea_smul]
  have h4 := wallArea_update L i a b
  field_simp
  linear_combination (-σ * t ^ 2) * h4

end

theorem gravity_has_floor {S : Set (Fin 4 → ℝ) → ℝ≥0∞} {ε σ : ℝ} {S₀ : ℝ≥0∞} {φ : ℝ → ℝ}
    (hε : 0 < ε) (hS₀ : S₀ ≠ ⊤) (hrules : SurfaceRules S ε S₀ φ σ) (hσ : 0 < σ)
    {g T : Coordinates → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Coordinates}
    {K : Coordinates → Coordinates} {ρ : Coordinates → ℝ} (hg : IsMetricOn g U)
    (hconn : IsPreconnected U) (hsig : ∀ x ∈ U, IsLorentzianAt g x) (hT : Smooth U T)
    (hTsymm : ∀ x ∈ U, (T x)ᵀ = T x) (hcons : ∀ x ∈ U, ∀ e, divergence g T e x = 0) {ħ : ℝ}
    (hħ : 0 < ħ) (hheat : ClausiusOnLocalHorizons g T U ħ σ) (hd : IsFallingDust g T K ρ U)
    {G r : ℝ} (hr : 0 < r) {x y : Coordinates} (hx : x ∈ U) (hy : y ∈ U) (hρ : ρ x ≠ ρ y)
    (hfall : attraction g K x - attraction g K y =
      newtonAttraction 3 G (ρ x) r - newtonAttraction 3 G (ρ y) r) :
    G = 1 / (4 * ħ * σ) ∧ ε ^ 2 ≤ 4 * ħ * G * S₀.toReal := by
  have h1 := (weighing_fixes_entropy_per_area hg hconn hsig hT hTsymm hcons hħ hσ hheat hd hr hx
    hy hρ).mp hfall
  have hG : G ≠ 0 := by
    rintro rfl
    rw [mul_zero, zero_mul, div_zero] at h1
    exact hσ.ne' h1
  have h2 : G = 1 / (4 * ħ * σ) := by
    rw [h1]
    field_simp
  have h3 := factor_le_one_cell_per_patch hε hS₀ hrules.cell hrules.factor
  refine ⟨h2, ?_⟩
  rw [le_div_iff₀ (by positivity)] at h3
  have h4 : 4 * ħ * G * S₀.toReal = S₀.toReal / σ := by
    rw [h2]
    field_simp
  rw [h4, le_div_iff₀ hσ]
  linarith

assert_no_sorry gravity_has_floor
assert_pure_kernel shared_across_face
assert_pure_kernel gravity_has_floor

end PhysProof.Gravity.EntropyAcrossFlatHorizon
