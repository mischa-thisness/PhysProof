import PhysProof.Physics.Gravity.SameFactorForMatter

/-! Can Area per Entropy Vary — If heat buys area at a varying rate, energy conservation makes its drift, weighted by matter, a gradient. A rate varying only in time needs even dust. If entropy is density times area, it is constant. -/

open Set Filter Topology Asymptotics PhysProof.CoordinateCurvature PhysProof.ClausiusHorizon
  PhysProof.EinsteinFromClausius PhysProof.Gravity.SameFactorForMatter
open scoped Matrix ContDiff

noncomputable section

namespace PhysProof.Gravity.SameFactorEverywhere

variable {g T : Coordinates → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Coordinates}
  {x : Coordinates} {a : Coordinates → ℝ}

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
    (hheat : HeatRuleVarying g T a U ħ) {ρ : Coordinates → ℝ}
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
  have hdρ : DifferentiableAt ℝ ρ x := by
    have h1 := (Smooth.apply_differentiableAt hg.isOpen (hg.smooth_inv.mul hT) hx 0 0).neg
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hg.isOpen.mem_nhds hx] with y hy
    have h2 := hdust y hy 0 0
    rw [raise] at h2
    simp only [Pi.neg_apply, h2, and_self, ite_true, neg_neg]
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

theorem vacuum_energy_allows_any_factor (hg : IsMetricOn g U) (ha : ContDiffOn ℝ ∞ a U) (c : ℝ)
    {ħ : ℝ} (hħ : 0 < ħ) : HeatRuleVarying g (fun x => c • g x) a U ħ ↔
      ∀ x ∈ U, ∀ k : Coordinates, quad (g x) k k = 0 → quad (ricciMatrix g x) k k = 0 := by
  have h : (fun x => a x • c • g x) = fun x => (a x * c) • g x := by
    funext x
    rw [smul_smul]
  rw [HeatRuleVarying, h]
  exact heatRule_of_proportional_metric hg (ha.mul contDiffOn_const) hħ

def HeatRuleWithDensity (g T : Coordinates → Matrix (Fin 4) (Fin 4) ℝ) (η : Coordinates → ℝ)
    (U : Set Coordinates) (ħ : ℝ) : Prop :=
  ∀ x ∈ U, ∀ k : Coordinates, quad (g x) k k = 0 → ∃ κ > 0, ∃ H : LocalHorizon g T x k,
    (fun ε => heatFlux κ (fun l => quad (T (H.path l)) (H.velocity l) (H.velocity l)) ε -
      unruhTemperature ħ κ * (η (H.path 0) * H.generator.area 0 -
        η (H.path (-ε)) * H.generator.area (-ε))) =o[𝓝[>] 0] fun ε => ε ^ 2

theorem density_deriv_eq_zero {r t : ℝ → ℝ} {δ : ℝ} (H : Generator r t δ) {ħ κ : ℝ}
    (hħ : 0 < ħ) (hκ : 0 < κ) {η : ℝ → ℝ} {d : ℝ} (hη : HasDerivAt η d 0)
    (h : (fun ε => heatFlux κ t ε - unruhTemperature ħ κ *
      (η 0 * H.area 0 - η (-ε) * H.area (-ε))) =o[𝓝[>] 0] fun ε => ε ^ 2) : d = 0 := by
  have hu : unruhTemperature ħ κ ≠ 0 := by
    have := Real.pi_pos
    unfold unruhTemperature
    positivity
  have hsq : (fun ε : ℝ => ε ^ 2) =o[𝓝[>] 0] fun ε => ε := by
    have : (fun ε : ℝ => ε ^ 2) =o[𝓝 0] fun ε => ε := by
      simpa using isLittleO_pow_pow (𝕜 := ℝ) (m := 1) (n := 2) (by norm_num)
    exact this.mono nhdsWithin_le_nhds
  have hF : (fun ε => heatFlux κ t ε) =o[𝓝[>] 0] fun ε => ε :=
    (((H.heatFlux_isLittleO κ).trans hsq).add (hsq.const_mul_left (κ * t 0 / 2))).congr_left
      fun ε => by ring
  have h3 : (fun ε => η 0 * H.area 0 - η (-ε) * H.area (-ε)) =o[𝓝[>] 0] fun ε => ε := by
    refine ((hF.sub (h.trans hsq)).const_mul_left (unruhTemperature ħ κ)⁻¹).congr_left
      fun ε => ?_
    field_simp
    ring
  have hA := H.area_deriv 0 ⟨neg_lt_zero.mpr H.pos, H.pos⟩
  rw [H.expansion_zero, zero_mul] at hA
  have hP : HasDerivAt (fun l => η l * H.area l) (d * H.area 0 + η 0 * 0) 0 := hη.mul hA
  have hP' : HasDerivAt (fun ε => η (-ε) * H.area (-ε)) (-d) 0 := by
    have hn : HasDerivAt (fun ε : ℝ => -ε) (-1) 0 := hasDerivAt_neg 0
    have := HasDerivAt.comp (0 : ℝ) (h₂ := fun l => η l * H.area l) (h := fun ε : ℝ => -ε)
      (by simpa using hP) hn
    simpa [H.area_zero, Function.comp_def] using this
  have h5 := hP'.isLittleO.mono (nhdsWithin_le_nhds (s := Ioi 0))
  have h6 : (fun ε : ℝ => d * ε) =o[𝓝[>] 0] fun ε => ε := by
    refine (h3.add (h5.congr_right (g₂ := fun ε => ε) fun ε => by simp)).congr_left fun ε => ?_
    simp
    ring
  have h8 : Tendsto (fun ε : ℝ => d * ε / ε) (𝓝[>] 0) (𝓝 d) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (mul_div_cancel_right₀ d (ne_of_gt hε)).symm
  exact tendsto_nhds_unique h8 h6.tendsto_div_nhds_zero

theorem eq_zero_of_null (hsig : IsLorentzianAt g x) (φ : Coordinates →L[ℝ] ℝ)
    (h : ∀ k : Coordinates, quad (g x) k k = 0 → φ k = 0) : φ = 0 := by
  obtain ⟨P, hP, hPg⟩ := hsig
  have h1 (k : Coordinates) (hk : quad eta k k = 0) : φ (P *ᵥ k) = 0 := by
    refine h _ ?_
    rw [← quad_congr, hPg]
    exact hk
  have h2 (j : Fin 4) (hj : j ≠ 0) (s : ℝ) (hs : s ^ 2 = 1) :
      φ (P *ᵥ Pi.single 0 1) + s * φ (P *ᵥ Pi.single j 1) = 0 := by
    have h3 := h1 (Pi.single 0 1 + s • Pi.single j 1) (by
      simp only [quad, eta, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_four, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      fin_cases j <;> simp at hj ⊢ <;> linear_combination hs)
    rwa [Matrix.mulVec_add, Matrix.mulVec_smul, map_add, map_smul, smul_eq_mul] at h3
  have h4 (j : Fin 4) : φ (P *ᵥ Pi.single j 1) = 0 := by
    have h5 := h2 1 one_ne_zero 1 (by norm_num)
    have h6 := h2 1 one_ne_zero (-1) (by norm_num)
    by_cases hj : j = 0
    · subst hj
      linarith
    · have h7 := h2 j hj 1 (by norm_num)
      linarith
  have h5 : φ.toLinearMap ∘ₗ P.mulVecLin = 0 :=
    LinearMap.pi_ext' fun j => LinearMap.ext_ring (by simpa using h4 j)
  ext1 k
  have h6 := LinearMap.congr_fun h5 (P⁻¹ *ᵥ k)
  simpa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hP)] using h6

theorem density_constant (hg : IsMetricOn g U) (hsig : ∀ x ∈ U, IsLorentzianAt g x)
    (hconn : IsPreconnected U) {η : Coordinates → ℝ} (hη : DifferentiableOn ℝ η U) {ħ : ℝ}
    (hħ : 0 < ħ) (hheat : HeatRuleWithDensity g T η U ħ) :
    ∀ x ∈ U, ∀ y ∈ U, η x = η y := by
  have h0 : EqOn (fderiv ℝ η) 0 U := fun x hx => by
    refine eq_zero_of_null (hsig x hx) _ fun k hk => ?_
    obtain ⟨κ, hκ, H, hH⟩ := hheat x hx k hk
    have h1 := H.path_deriv 0 ⟨neg_lt_zero.mpr H.generator.pos, H.generator.pos⟩
    have h2 : HasFDerivAt η (fderiv ℝ η x) (H.path 0) := by
      rw [H.start]
      exact ((hη x hx).differentiableAt (hg.isOpen.mem_nhds hx)).hasFDerivAt
    have h3 := h2.comp_hasDerivAt 0 h1
    rw [H.direction] at h3
    exact density_deriv_eq_zero H.generator hħ hκ h3 hH
  exact fun x hx y hy => hg.isOpen.is_const_of_fderiv_eq_zero hconn hη h0 hx hy

assert_no_sorry flow_eq_gradient
assert_pure_kernel flow_eq_gradient
assert_pure_kernel flow_curl_eq_zero
assert_pure_kernel uniform_of_drift
assert_pure_kernel vacuum_energy_allows_any_factor
assert_pure_kernel density_constant

end PhysProof.Gravity.SameFactorEverywhere
