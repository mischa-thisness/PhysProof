import PhysProof.Physics.Gravity.SurfaceFactorRange
import PhysProof.Physics.Gravity.MatterUniverseExample

/-! What Two Touching Boxes Share — Large boxes with a common flat face share 2σ per area, σ the surface factor. If the heat rule holds with σ and dust is weighed, cells of width ε with at most S₀ give G ≥ ε²/(4ħS₀). -/

open Set Filter Topology Asymptotics PhysProof.Gravity.CellEntropyBound
  PhysProof.Gravity.CellEntropyLimitedFrames PhysProof.Gravity.BoxEntropy
  PhysProof.Gravity.LargeBoxEntropy PhysProof.Gravity.OneSurfaceFactor
  PhysProof.Gravity.SurfaceFactorSize PhysProof.Gravity.SurfaceFactorRange
  PhysProof.Gravity.StrengthOfGravityFromEntropy PhysProof.CoordinateCurvature
  PhysProof.EinsteinFromClausius PhysProof.Gravity.SteadyEntropyExample
  PhysProof.Gravity.MatterUniverseExample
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
    (fun t : ℝ => shared s (t • L) i 0 (t * a) (t * a) (t * (a + b)) -
      2 * σ * faceArea L i * t ^ 2) =o[atTop] fun t => t ^ 2 := by
  have hpos {c : ℝ} (hc : 0 < c) : ∀ j, 0 < Function.update L i c j := fun j => by
    by_cases hj : j = i
    · simp [hj, hc]
    · simp [hj, hL j]
  have h1 {c : ℝ} (hc : 0 < c) := h _ (hpos hc)
  refine (((h1 ha).add (h1 hb)).sub (h1 (add_pos ha hb))).congr' ?_ .rfl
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
  linear_combination (-σ * t ^ 2) * h4

end

theorem newton_constant_ge_of_cell_bound {S : Set (Fin 4 → ℝ) → ℝ≥0∞} {ε σ : ℝ} {S₀ : ℝ≥0∞}
    (hε : 0 < ε) (hS₀ : S₀ ≠ ⊤) (hcell : ∀ Γ, IsCellEntropyUpTo S ε S₀ Γ)
    (hfactor : HasSurfaceFactor (atRest S) σ) (hσ : 0 < σ)
    {g T : Coordinates → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Coordinates}
    {K : Coordinates → Coordinates} {ρ : Coordinates → ℝ} (hg : IsMetricOn g U)
    (hconn : IsPreconnected U) (hsig : ∀ x ∈ U, IsLorentzianAt g x) (hT : Smooth U T)
    (hcons : ∀ x ∈ U, ∀ e, divergence g T e x = 0) {ħ : ℝ}
    (hħ : 0 < ħ) (hheat : ClausiusOnLocalHorizons g T U ħ σ) (hd : IsFallingDust g T K ρ U)
    {G r : ℝ} (hr : 0 < r) {x y : Coordinates} (hx : x ∈ U) (hy : y ∈ U) (hρ : ρ x ≠ ρ y)
    (hfall : attraction g K x - attraction g K y =
      newtonAttraction 3 G (ρ x) r - newtonAttraction 3 G (ρ y) r) :
    G = 1 / (4 * ħ * σ) ∧ ε ^ 2 ≤ 4 * ħ * G * S₀.toReal := by
  obtain ⟨hG, h1⟩ := (weighing_fixes_entropy_per_area hg hconn hsig hT hcons hħ hσ hheat hd
    hr hx hy hρ).mp hfall
  have h2 : G = 1 / (4 * ħ * σ) := by
    rw [h1]
    field_simp
  have h3 := factor_le_one_cell_per_patch hε hS₀ hcell hfactor
  refine ⟨h2, ?_⟩
  rw [le_div_iff₀ (by positivity)] at h3
  have h4 : 4 * ħ * G * S₀.toReal = S₀.toReal / σ := by
    rw [h2]
    field_simp
  rw [h4, le_div_iff₀ hσ]
  linarith

theorem one_factor_can_serve_both {ħ ε : ℝ} (hħ : 0 < ħ) (hε : 0 < ε) :
    ∃ S S₀ φ σ, S₀ ≠ ⊤ ∧ Steady S ∧ SurfaceRules S ε S₀ φ σ ∧ 0 < σ ∧
      ClausiusOnLocalHorizons cosmos (dustSource ħ σ) later ħ σ :=
  ⟨steadyPairs ε, _, 0, ε, ENNReal.ofReal_ne_top, steadyPairs_shift ε,
    surfaceRules_steadyPairs hε, hε, heatRule_cosmos hħ hε⟩

assert_no_sorry newton_constant_ge_of_cell_bound
assert_pure_kernel one_factor_can_serve_both
assert_pure_kernel shared_across_face
assert_pure_kernel newton_constant_ge_of_cell_bound

end PhysProof.Gravity.EntropyAcrossFlatHorizon
