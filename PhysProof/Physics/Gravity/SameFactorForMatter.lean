import PhysProof.Physics.Gravity.ClausiusEinsteinEquivalence

/-! One Entropy Factor for Two Kinds of Matter — If only their total is conserved and they swap energy in a way that is no gradient, the heat rule on every local horizon, assumed, forces one constant factor. Other kinds may have two. -/

noncomputable section

open Set Matrix
open scoped ContDiff

namespace PhysProof.Gravity.SameFactorForMatter

open CoordinateCurvature ClausiusHorizon EinsteinFromClausius

variable {g T T₁ T₂ : Coordinates → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Coordinates}

def HeatRuleTwoKinds (g T₁ T₂ : Coordinates → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Coordinates)
    (ħ η₁ η₂ : ℝ) : Prop :=
  η₁ ≠ 0 ∧ η₂ ≠ 0 ∧ ClausiusOnLocalHorizons g (fun x => η₁⁻¹ • T₁ x + η₂⁻¹ • T₂ x) U ħ 1

theorem ricci_eq_of_clausius (hg : IsMetricOn g U) (hsig : ∀ x ∈ U, IsLorentzianAt g x)
    (hT : Smooth U T) (hTsymm : ∀ x ∈ U, (T x)ᵀ = T x) {ħ η : ℝ} (hħ : 0 < ħ) (hη : 0 < η)
    (hC : ClausiusOnLocalHorizons g T U ħ η) :
    ∃ f : Coordinates → ℝ, ContDiffOn ℝ ∞ f U ∧
      ∀ x ∈ U, ricciMatrix g x = (2 * Real.pi / (ħ * η)) • T x + f x • g x := by
  set c := 2 * Real.pi / (ħ * η) with hc
  refine ⟨fun x => (scalarCurvature g x - c * ∑ d, raise g T x d d) / 4, ?_, fun x hx => ?_⟩
  · have htr : ContDiffOn ℝ ∞ (fun x => ∑ d, raise g T x d d) U :=
      ContDiffOn.sum fun d _ => (hg.smooth_inv.mul hT) d d
    exact (hg.smooth_scalarCurvature.sub (contDiffOn_const.mul htr)).div_const 4
  · obtain ⟨P, hP, hPg⟩ := hsig x hx
    have hRsymm : (ricciMatrix g x)ᵀ = ricciMatrix g x := by
      ext b d
      exact hg.ricci_symm hx d b
    obtain ⟨f₀, h₀⟩ : ∃ f : ℝ, ricciMatrix g x - c • T x = f • g x := by
      refine null_quadratic_form_proportional ?_ hP hPg fun k hk => ?_
      · rw [Matrix.transpose_sub, Matrix.transpose_smul, hRsymm, hTsymm x hx]
      · have h := null_equation_of_clausius hħ hη hC hx hk
        have hsub : quad (ricciMatrix g x - c • T x) k k =
            quad (ricciMatrix g x) k k - c * quad (T x) k k := by
          simp [quad, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul]
        rw [hsub, h, sub_self]
    have h1 : ricciMatrix g x = c • T x + f₀ • g x := by rw [← h₀]; abel
    have h2 : scalarCurvature g x = c * ∑ d, raise g T x d d + 4 * f₀ := by
      rw [scalarCurvature_eq hg hx, ← raise_trace_metric hg hx f₀, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [raise, h1, Matrix.mul_add, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, raise]
    have h3 : (scalarCurvature g x - c * ∑ d, raise g T x d d) / 4 = f₀ := by rw [h2]; ring
    simp only [h3, h1]

theorem divergence_eq_gradient (hg : IsMetricOn g U) (hsig : ∀ x ∈ U, IsLorentzianAt g x)
    (hT : Smooth U T) (hTsymm : ∀ x ∈ U, (T x)ᵀ = T x) {ħ η : ℝ} (hħ : 0 < ħ) (hη : 0 < η)
    (hC : ClausiusOnLocalHorizons g T U ħ η) :
    ∃ φ : Coordinates → ℝ, ContDiffOn ℝ ∞ φ U ∧
      ∀ x ∈ U, ∀ e, divergence g T e x = pd e φ x := by
  obtain ⟨f, hfs, hric⟩ := ricci_eq_of_clausius hg hsig hT hTsymm hħ hη hC
  set c := 2 * Real.pi / (ħ * η) with hc
  have hc0 : c ≠ 0 := by positivity
  have hfg : Smooth U fun y => f y • g y := fun a b => hfs.mul (hg.smooth a b)
  refine ⟨fun x => c⁻¹ * (1 / 2 * scalarCurvature g x - f x),
    contDiffOn_const.mul ((contDiffOn_const.mul hg.smooth_scalarCurvature).sub hfs),
    fun x hx e => ?_⟩
  have h1 := contracted_bianchi hg hx e
  rw [divergence_congr hg.isOpen hric hx e, divergence_smul_add hg hT hfg c hx e,
    divergence_smul_metric hg hx (f := f) e] at h1
  have hdR := differentiableAt_of_smoothOn hg.isOpen hg.smooth_scalarCurvature hx
  have hdf := differentiableAt_of_smoothOn hg.isOpen hfs hx
  have hdR' : DifferentiableAt ℝ (fun y => 1 / 2 * scalarCurvature g y) x := hdR.const_mul _
  have h2 : pd e (fun y => c⁻¹ * (1 / 2 * scalarCurvature g y - f y)) x =
      c⁻¹ * pd e (fun y => 1 / 2 * scalarCurvature g y - f y) x :=
    pd_const_mul (f := fun y => 1 / 2 * scalarCurvature g y - f y) _ (hdR'.sub hdf) e
  have h3 : pd e (fun y => 1 / 2 * scalarCurvature g y - f y) x =
      pd e (fun y => 1 / 2 * scalarCurvature g y) x - pd e f x := pd_sub hdR' hdf e
  rw [h2, h3, pd_const_mul _ hdR, ← h1, add_sub_cancel_right, inv_mul_cancel_left₀ hc0]

theorem Smooth.const_smul (c : ℝ) (hT : Smooth U T) : Smooth U fun y => c • T y :=
  fun a b => contDiffOn_const.mul (hT a b)

theorem divergence_smul (hg : IsMetricOn g U) (hT : Smooth U T) (c : ℝ) {x : Coordinates}
    (hx : x ∈ U) (e : Fin 4) :
    divergence g (fun y => c • T y) e x = c * divergence g T e x := by
  have hz : ∀ y : Coordinates, (0 : ℝ) • g y = 0 := fun y => zero_smul _ _
  have h := divergence_smul_add hg hT (B := fun y => (0 : ℝ) • g y)
    (Smooth.const_smul 0 hg.smooth) c hx e
  rw [divergence_smul_metric hg hx (f := fun _ => 0) e, pd_const, add_zero] at h
  simpa only [hz, add_zero] using h

theorem same_factor_of_exchange (hg : IsMetricOn g U) (hsig : ∀ x ∈ U, IsLorentzianAt g x)
    (hT₁ : Smooth U T₁) (hT₂ : Smooth U T₂) (hs₁ : ∀ x ∈ U, (T₁ x)ᵀ = T₁ x)
    (hs₂ : ∀ x ∈ U, (T₂ x)ᵀ = T₂ x)
    (hcons : ∀ x ∈ U, ∀ e, divergence g T₁ e x + divergence g T₂ e x = 0)
    {ħ η₁ η₂ : ℝ} (hħ : 0 < ħ) (hheat : HeatRuleTwoKinds g T₁ T₂ U ħ η₁ η₂)
    {x : Coordinates} (hx : x ∈ U) {a b : Fin 4}
    (hswap : pd a (divergence g T₁ b) x ≠ pd b (divergence g T₁ a) x) : η₁ = η₂ := by
  obtain ⟨φ, hφ, hgrad⟩ := divergence_eq_gradient hg hsig
    ((Smooth.const_smul η₁⁻¹ hT₁).add (Smooth.const_smul η₂⁻¹ hT₂))
    (fun y hy => by
      rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul, hs₁ y hy, hs₂ y hy])
    hħ one_pos hheat.2.2
  have hdiv : ∀ y ∈ U, ∀ e, (η₁⁻¹ - η₂⁻¹) * divergence g T₁ e y = pd e φ y := by
    intro y hy e
    rw [← hgrad y hy e, divergence_smul_add hg hT₁ (Smooth.const_smul η₂⁻¹ hT₂) η₁⁻¹ hy e,
      divergence_smul hg hT₂ η₂⁻¹ hy e]
    linear_combination (-η₂⁻¹) * hcons y hy e
  by_contra hne
  have hc : η₁⁻¹ - η₂⁻¹ ≠ 0 := sub_ne_zero.mpr fun h => hne (inv_injective h)
  have hJ : ∀ e, ∀ y ∈ U, divergence g T₁ e y = (η₁⁻¹ - η₂⁻¹)⁻¹ * pd e φ y := fun e y hy => by
    rw [← hdiv y hy e, inv_mul_cancel_left₀ hc]
  have hd : ∀ e, DifferentiableAt ℝ (pd e φ) x := fun e =>
    differentiableAt_of_smoothOn hg.isOpen (smooth_pd hg.isOpen hφ e) hx
  refine hswap ?_
  rw [pd_congr hg.isOpen (hJ b) hx a, pd_congr hg.isOpen (hJ a) hx b, pd_const_mul _ (hd b),
    pd_const_mul _ (hd a), pd_comm hg.isOpen hφ hx]

def totalSource (g : Coordinates → Matrix (Fin 4) (Fin 4) ℝ) (ħ : ℝ) :
    Coordinates → Matrix (Fin 4) (Fin 4) ℝ := einsteinSource g (1 / (4 * ħ))

def partner (g T₁ : Coordinates → Matrix (Fin 4) (Fin 4) ℝ) (ħ η₁ η₂ : ℝ) :
    Coordinates → Matrix (Fin 4) (Fin 4) ℝ :=
  fun x => (-(η₂ / η₁)) • T₁ x + η₂ • totalSource g ħ x

theorem clausius_totalSource (hg : IsMetricOn g U) {ħ : ℝ} (hħ : 0 < ħ) :
    ClausiusOnLocalHorizons g (totalSource g ħ) U ħ 1 := by
  have h1 : (1 : ℝ) / (4 * (1 / (4 * ħ)) * ħ) = 1 := by field_simp
  have h := clausius_of_einstein_source hg hħ (G := 1 / (4 * ħ)) (by positivity)
  rwa [h1] at h

theorem divergence_totalSource (hg : IsMetricOn g U) {ħ : ℝ} (hħ : 0 < ħ) :
    ∀ x ∈ U, ∀ e, divergence g (totalSource g ħ) e x = 0 :=
  conservation_of_einstein_equation (c := 8 * Real.pi * (1 / (4 * ħ))) (Λ := 0) hg
    (by positivity) fun y _ => by
      rw [totalSource, einsteinSource, smul_smul, mul_one_div_cancel (by positivity), one_smul,
        zero_smul, add_zero]

theorem partner_obeys_heat_rule (hg : IsMetricOn g U) (hT₁ : Smooth U T₁) {ħ η₁ η₂ : ℝ}
    (hħ : 0 < ħ) (hη₁ : η₁ ≠ 0) (hη₂ : η₂ ≠ 0) :
    Smooth U (partner g T₁ ħ η₁ η₂) ∧ HeatRuleTwoKinds g T₁ (partner g T₁ ħ η₁ η₂) U ħ η₁ η₂ ∧
      ∀ x ∈ U, ∀ e,
        divergence g (partner g T₁ ħ η₁ η₂) e x = -(η₂ / η₁) * divergence g T₁ e x := by
  have hS : Smooth U (totalSource g ħ) := IsMetricOn.smooth_einsteinSource hg _
  refine ⟨(Smooth.const_smul _ hT₁).add (Smooth.const_smul _ hS), ⟨hη₁, hη₂, ?_⟩,
    fun x hx e => ?_⟩
  · have hsum : (fun x => η₁⁻¹ • T₁ x + η₂⁻¹ • partner g T₁ ħ η₁ η₂ x) = totalSource g ħ := by
      funext x
      ext a b
      simp only [partner, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      field_simp
      ring
    rw [hsum]
    exact clausius_totalSource hg hħ
  · unfold partner
    rw [divergence_smul_add hg hT₁ (Smooth.const_smul _ hS) _ hx, divergence_smul hg hS _ hx,
      divergence_totalSource hg hħ x hx, mul_zero, add_zero]

theorem unequal_factors_without_exchange (hg : IsMetricOn g U) (hT₁ : Smooth U T₁)
    (hcons : ∀ x ∈ U, ∀ e, divergence g T₁ e x = 0) {ħ η₁ η₂ : ℝ} (hħ : 0 < ħ)
    (hη₁ : η₁ ≠ 0) (hη₂ : η₂ ≠ 0) :
    ∃ T₂, Smooth U T₂ ∧ HeatRuleTwoKinds g T₁ T₂ U ħ η₁ η₂ ∧
      ∀ x ∈ U, ∀ e, divergence g T₂ e x = 0 := by
  obtain ⟨h1, h2, h3⟩ := partner_obeys_heat_rule hg hT₁ hħ hη₁ hη₂
  exact ⟨_, h1, h2, fun x hx e => by rw [h3 x hx e, hcons x hx e, mul_zero]⟩

theorem unequal_factors_if_total_not_conserved (hg : IsMetricOn g U) (hT₁ : Smooth U T₁)
    {ħ η₁ η₂ : ℝ} (hħ : 0 < ħ) (hη₁ : η₁ ≠ 0) (hη₂ : η₂ ≠ 0) :
    ∃ T₂, Smooth U T₂ ∧ HeatRuleTwoKinds g T₁ T₂ U ħ η₁ η₂ ∧ ∀ x ∈ U, ∀ e,
      divergence g T₁ e x + divergence g T₂ e x = (1 - η₂ / η₁) * divergence g T₁ e x := by
  obtain ⟨h1, h2, h3⟩ := partner_obeys_heat_rule hg hT₁ hħ hη₁ hη₂
  exact ⟨_, h1, h2, fun x hx e => by rw [h3 x hx e]; ring⟩

theorem isMetricOn_eta : IsMetricOn (fun _ => eta) univ where
  isOpen := isOpen_univ
  smooth a b := contDiffOn_const
  symm x _ := by simp [eta]
  det_ne_zero x _ := by simp [eta, Matrix.det_diagonal, Fin.prod_univ_four]

theorem heatRule_of_proportional_metric (hg : IsMetricOn g U) {f : Coordinates → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) {ħ : ℝ} (hħ : 0 < ħ) :
    ClausiusOnLocalHorizons g (fun x => f x • g x) U ħ 1 ↔
      ∀ x ∈ U, ∀ k : Coordinates, quad (g x) k k = 0 → quad (ricciMatrix g x) k k = 0 := by
  have hsm : Smooth U fun x => f x • g x := fun b d => hf.mul (hg.smooth b d)
  rw [← clausius_on_every_localHorizon_iff_on_one hg hsm hħ one_pos,
    clausius_on_every_localHorizon_iff_null_equation hg hsm hħ one_pos]
  refine forall₂_congr fun x hx => forall₂_congr fun k hk => ?_
  have h : quad (f x • g x) k k = f x * quad (g x) k k := by
    simp only [quad, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [h, hk, mul_zero, mul_zero]

theorem unequal_factors_with_gradient_exchange {η₁ η₂ : ℝ} (h1 : η₁ ≠ 0) (h2 : η₂ ≠ 0) :
    HeatRuleTwoKinds (fun _ => eta) (fun x => x 1 • eta) (fun x => (-1 : ℝ) • (x 1 • eta))
      univ 1 η₁ η₂ ∧
    (∀ x e, divergence (fun _ => eta) (fun x => x 1 • eta) e x +
      divergence (fun _ => eta) (fun x => (-1 : ℝ) • (x 1 • eta)) e x = 0) ∧
    ∀ x, divergence (fun _ => eta) (fun x => x 1 • eta) 1 x ≠ 0 := by
  have hx1 : ContDiff ℝ ∞ fun x : Coordinates => x 1 := by fun_prop
  have hs : Smooth univ fun x : Coordinates => x 1 • eta :=
    fun a b => hx1.contDiffOn.mul contDiffOn_const
  refine ⟨⟨h1, h2, ?_⟩, fun x e => ?_, fun x => ?_⟩
  · have h := (heatRule_of_proportional_metric isMetricOn_eta
      (f := fun x => (η₁⁻¹ - η₂⁻¹) * x 1) (contDiff_const.mul hx1).contDiffOn one_pos).mpr
        fun x _ k _ => by
          have h3 : ricciMatrix (fun _ => eta) x = 0 := by
            ext b d
            exact ricci_eta b d x
          rw [h3]
          simp [quad]
    convert h using 2 with x
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · rw [divergence_smul isMetricOn_eta hs _ (mem_univ x)]
    ring
  · rw [divergence_smul_metric isMetricOn_eta (mem_univ x) (f := fun x => x 1) 1]
    have h3 : HasFDerivAt (fun y : Coordinates => y 1)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).hasFDerivAt
    rw [pd, h3.fderiv]
    simp

assert_no_sorry same_factor_of_exchange
assert_pure_kernel divergence_eq_gradient
assert_pure_kernel same_factor_of_exchange
assert_pure_kernel unequal_factors_without_exchange
assert_pure_kernel unequal_factors_if_total_not_conserved
assert_pure_kernel heatRule_of_proportional_metric
assert_pure_kernel unequal_factors_with_gradient_exchange

end PhysProof.Gravity.SameFactorForMatter
