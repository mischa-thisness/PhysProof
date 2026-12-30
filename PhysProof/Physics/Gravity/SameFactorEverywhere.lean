import PhysProof.Physics.Gravity.SameFactorForMatter

/-! Can Area per Entropy Vary — If the heat rule holds with an area per entropy that varies from place to place, energy conservation forces its change, weighted by the matter there, to be a gradient. Uneven dust at rest forbids a drift. -/

open Set PhysProof.CoordinateCurvature PhysProof.EinsteinFromClausius
  PhysProof.Gravity.SameFactorForMatter
open scoped Matrix ContDiff

noncomputable section

namespace PhysProof.Gravity.SameFactorEverywhere

variable {g T : Coordinates → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Coordinates}
  {a : Coordinates → ℝ}

def HeatRuleVarying (g T : Coordinates → Matrix (Fin 4) (Fin 4) ℝ) (a : Coordinates → ℝ)
    (U : Set Coordinates) (ħ : ℝ) : Prop :=
  ClausiusOnLocalHorizons g (fun x => a x • T x) U ħ 1

def flow (g T : Coordinates → Matrix (Fin 4) (Fin 4) ℝ) (a : Coordinates → ℝ) (e : Fin 4)
    (x : Coordinates) : ℝ := ∑ d, pd d a x * raise g T x d e

theorem divergence_fun_smul (hg : IsMetricOn g U) (hT : Smooth U T) (ha : ContDiffOn ℝ ∞ a U)
    {x : Coordinates} (hx : x ∈ U) (e : Fin 4) :
    divergence g (fun y => a y • T y) e x = a x * divergence g T e x + flow g T a e x := by
  have hr : ∀ y, raise g (fun y => a y • T y) y = a y • raise g T y := fun y => by
    rw [raise, raise, Matrix.mul_smul]
  have hTr : Smooth U (raise g T) := hg.smooth_inv.mul hT
  have hd : ∀ d, pd d (fun y => a y * raise g T y d e) x =
      pd d a x * raise g T x d e + a x * pd d (fun y => raise g T y d e) x := fun d =>
    pd_mul (differentiableAt_of_smoothOn hg.isOpen ha hx)
      (Smooth.apply_differentiableAt hg.isOpen hTr hx d e) d
  unfold divergence
  simp only [hr, Matrix.smul_apply, smul_eq_mul]
  simp only [hd, Finset.sum_add_distrib, flow, mul_add, mul_sub, Finset.mul_sum]
  simp only [mul_left_comm (a x)]
  ring

theorem flow_eq_gradient (hg : IsMetricOn g U) (hsig : ∀ x ∈ U, IsLorentzianAt g x)
    (hT : Smooth U T) (hs : ∀ x ∈ U, (T x)ᵀ = T x) (ha : ContDiffOn ℝ ∞ a U)
    (hcons : ∀ x ∈ U, ∀ e, divergence g T e x = 0) {ħ : ℝ} (hħ : 0 < ħ)
    (hheat : HeatRuleVarying g T a U ħ) :
    ∃ φ : Coordinates → ℝ, ContDiffOn ℝ ∞ φ U ∧ ∀ x ∈ U, ∀ e, flow g T a e x = pd e φ x := by
  obtain ⟨φ, hφ, h⟩ := divergence_eq_gradient hg hsig (T := fun y => a y • T y)
    (fun b c => ha.mul (hT b c)) (fun y hy => by rw [Matrix.transpose_smul, hs y hy]) hħ one_pos
    hheat
  refine ⟨φ, hφ, fun x hx e => ?_⟩
  rw [← h x hx e, divergence_fun_smul hg hT ha hx, hcons x hx, mul_zero, zero_add]

theorem flow_curl_eq_zero (hg : IsMetricOn g U) (hsig : ∀ x ∈ U, IsLorentzianAt g x)
    (hT : Smooth U T) (hs : ∀ x ∈ U, (T x)ᵀ = T x) (ha : ContDiffOn ℝ ∞ a U)
    (hcons : ∀ x ∈ U, ∀ e, divergence g T e x = 0) {ħ : ℝ} (hħ : 0 < ħ)
    (hheat : HeatRuleVarying g T a U ħ) {x : Coordinates} (hx : x ∈ U) (b c : Fin 4) :
    pd b (flow g T a c) x = pd c (flow g T a b) x := by
  obtain ⟨φ, hφ, h⟩ := flow_eq_gradient hg hsig hT hs ha hcons hħ hheat
  rw [pd_congr hg.isOpen (fun y hy => h y hy c) hx b, pd_congr hg.isOpen (fun y hy => h y hy b) hx c,
    pd_comm hg.isOpen hφ hx]

def IsDustAtRest (g T : Coordinates → Matrix (Fin 4) (Fin 4) ℝ) (ρ : Coordinates → ℝ)
    (U : Set Coordinates) : Prop :=
  ∀ x ∈ U, ∀ d e, raise g T x d e = if d = 0 ∧ e = 0 then -ρ x else 0

theorem uniform_of_drift (hg : IsMetricOn g U) (hsig : ∀ x ∈ U, IsLorentzianAt g x)
    (hT : Smooth U T) (hs : ∀ x ∈ U, (T x)ᵀ = T x) (ha : ContDiffOn ℝ ∞ a U)
    (hcons : ∀ x ∈ U, ∀ e, divergence g T e x = 0) {ħ : ℝ} (hħ : 0 < ħ)
    (hheat : HeatRuleVarying g T a U ħ) {ρ : Coordinates → ℝ} (hρ : ContDiffOn ℝ ∞ ρ U)
    (hdust : IsDustAtRest g T ρ U) (htime : ∀ x ∈ U, ∀ j ≠ 0, pd j a x = 0)
    {x : Coordinates} (hx : x ∈ U) (hdrift : pd 0 a x ≠ 0) {j : Fin 4} (hj : j ≠ 0) :
    pd j ρ x = 0 := by
  have h := flow_curl_eq_zero hg hsig hT hs ha hcons hħ hheat hx j 0
  have h0 : ∀ y ∈ U, flow g T a 0 y = -(ρ y * pd 0 a y) := fun y hy => by
    rw [flow, Finset.sum_eq_single 0]
    · rw [hdust y hy]
      simp
      ring
    · intro d _ hd
      rw [hdust y hy]
      simp [hd]
    · simp
  have h1 : ∀ y ∈ U, flow g T a j y = 0 := fun y hy => by
    rw [flow]
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [hdust y hy]
    simp [hj]
  have hdρ := differentiableAt_of_smoothOn hg.isOpen hρ hx
  have hda := differentiableAt_of_smoothOn hg.isOpen (smooth_pd hg.isOpen ha 0) hx
  have h2 : pd j (pd 0 a) x = 0 := by
    rw [pd_comm hg.isOpen ha hx, pd_congr hg.isOpen (fun y hy => htime y hy j hj) hx 0, pd_const]
  have h3 : pd j (fun y => -(ρ y * pd 0 a y)) x = -(pd j ρ x * pd 0 a x) := by
    have h4 : pd j (fun y => (-1 : ℝ) * (ρ y * pd 0 a y)) x = -1 * pd j (fun y => ρ y * pd 0 a y) x :=
      pd_const_mul _ (hdρ.mul hda) j
    rw [pd_mul hdρ hda, h2, mul_zero, add_zero, neg_one_mul] at h4
    rw [← h4]
    simp only [neg_one_mul]
  rw [pd_congr hg.isOpen h0 hx j, pd_congr hg.isOpen h1 hx 0, pd_const, h3, neg_eq_zero] at h
  exact (mul_eq_zero.mp h).resolve_right hdrift

theorem vacuum_energy_allows_any_factor (a : Coordinates → ℝ) (ha : ContDiff ℝ ∞ a) (c : ℝ) {ħ : ℝ}
    (hħ : 0 < ħ) : HeatRuleVarying (fun _ => eta) (fun _ => c • eta) a univ ħ := by
  intro x hx k hk
  have hsm : Smooth univ fun x => a x • c • eta := fun b d => (ha.mul contDiff_const).contDiffOn
  obtain ⟨H⟩ := exists_localHorizon isMetricOn_eta hsm hx k
  refine ⟨1, one_pos, H, (H.generator.clausius_iff hħ one_pos one_pos).mpr ?_⟩
  have h1 : ricciMatrix (fun _ => eta) (H.path 0) = 0 := by
    ext b d
    exact ricci_eta b d _
  have h2 : quad (a (H.path 0) • c • eta) (H.velocity 0) (H.velocity 0) = 0 := by
    rw [H.direction]
    have h3 : quad (a (H.path 0) • c • eta) k k = a (H.path 0) * (c * quad eta k k) := by
      simp [quad, Matrix.smul_mulVec, dotProduct_smul]
    rw [h3, hk]
    ring
  simp only [h1, h2]
  simp [quad]

assert_no_sorry flow_eq_gradient
assert_pure_kernel flow_eq_gradient
assert_pure_kernel flow_curl_eq_zero
assert_pure_kernel uniform_of_drift
assert_pure_kernel vacuum_energy_allows_any_factor

end PhysProof.Gravity.SameFactorEverywhere
