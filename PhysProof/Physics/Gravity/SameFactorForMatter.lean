import PhysProof.Physics.Gravity.ClausiusEinsteinEquivalence

/-! One Entropy Factor for All Matter — If two kinds of matter swap energy and momentum in a way that is no gradient, the heat rule on every local horizon forces the same entropy per area on both. Kinds that never swap may differ. -/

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

def shareOfMatter (g : Coordinates → Matrix (Fin 4) (Fin 4) ℝ) (ħ η : ℝ) :
    Coordinates → Matrix (Fin 4) (Fin 4) ℝ :=
  einsteinSource g (1 / (2 * ħ * η))

theorem unequal_factors_without_exchange (hg : IsMetricOn g U) {ħ η₁ η₂ : ℝ} (hħ : 0 < ħ)
    (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) :
    HeatRuleTwoKinds g (shareOfMatter g ħ η₁) (shareOfMatter g ħ η₂) U ħ η₁ η₂ ∧
      ∀ x ∈ U, ∀ e, divergence g (shareOfMatter g ħ η₁) e x = 0 ∧
        divergence g (shareOfMatter g ħ η₂) e x = 0 := by
  have hdiv : ∀ G : ℝ, 0 < G → ∀ x ∈ U, ∀ e, divergence g (einsteinSource g G) e x = 0 :=
    fun G hG => conservation_of_einstein_equation (c := 8 * Real.pi * G) (Λ := 0) hg
      (by positivity) fun y _ => by
        rw [einsteinSource, smul_smul, mul_one_div_cancel (by positivity), one_smul, zero_smul,
          add_zero]
  refine ⟨?_, fun x hx e => ⟨hdiv _ (by positivity) x hx e, hdiv _ (by positivity) x hx e⟩⟩
  have hsum : (fun x => η₁⁻¹ • shareOfMatter g ħ η₁ x + η₂⁻¹ • shareOfMatter g ħ η₂ x) =
      einsteinSource g (1 / (4 * ħ)) := by
    funext x
    simp only [shareOfMatter, einsteinSource, smul_smul, ← add_smul]
    congr 1
    field_simp
    ring
  have h1 : (1 : ℝ) / (4 * (1 / (4 * ħ)) * ħ) = 1 := by field_simp
  have h := clausius_of_einstein_source hg hħ (G := 1 / (4 * ħ)) (by positivity)
  rw [h1] at h
  refine ⟨hη₁.ne', hη₂.ne', ?_⟩
  rwa [hsum]

def swirl (x : Coordinates) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b => if a = 1 ∧ b = 2 ∨ a = 2 ∧ b = 1 then x 1 ^ 2 / 2 else 0

theorem raise_swirl (x : Coordinates) : raise (fun _ => eta) swirl x = swirl x := by
  have h : eta⁻¹ = eta := Matrix.inv_eq_right_inv (by
    rw [eta, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i <;> simp)
  rw [raise, h]
  ext a b
  rw [eta, Matrix.diagonal_mul]
  fin_cases a <;> simp [swirl]

theorem pd_half_sq (d : Fin 4) (x : Coordinates) :
    pd d (fun y : Coordinates => y 1 ^ 2 / 2) x = if d = 1 then x 1 else 0 := by
  have h : HasFDerivAt (fun y : Coordinates => y 1 ^ 2 / 2)
      (x 1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1) x := by
    have h1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).hasFDerivAt
      (x := x)).pow 2
    have h2 := h1.const_mul (1 / 2)
    refine (h2.congr_of_eventuallyEq (.of_forall fun y => ?_)).congr_fderiv ?_
    · simp
      ring
    · ext v
      simp
      ring
  rw [pd, h.fderiv]
  by_cases hd : d = 1
  · simp [hd]
  · simp [hd, Ne.symm hd]

theorem divergence_swirl (e : Fin 4) (x : Coordinates) :
    divergence (fun _ => eta) swirl e x = if e = 2 then x 1 else 0 := by
  have h : ∀ i j k, christoffel (fun _ : Coordinates => eta) i j k x = 0 := fun i j k => by
    simp [christoffel, pd_const]
  simp only [divergence, h, zero_mul, Finset.sum_const_zero, add_zero, sub_zero, raise_swirl]
  rw [Fin.sum_univ_four]
  fin_cases e <;> simp [swirl, pd_const, pd_half_sq]

theorem isMetricOn_eta : IsMetricOn (fun _ => eta) univ where
  isOpen := isOpen_univ
  smooth a b := contDiffOn_const
  symm x _ := by simp [eta]
  det_ne_zero x _ := by simp [eta, Matrix.det_diagonal, Fin.prod_univ_four]

theorem smooth_swirl : Smooth univ swirl := fun a b => by
  by_cases h : a = 1 ∧ b = 2 ∨ a = 2 ∧ b = 1
  · simp only [swirl, Matrix.of_apply, h, ite_true]
    have h1 : ContDiff ℝ ∞ fun x : Coordinates => x 1 := by fun_prop
    exact ((h1.pow 2).div_const 2).contDiffOn
  · simp only [swirl, Matrix.of_apply, h, ite_false]
    exact contDiffOn_const

theorem transpose_swirl (x : Coordinates) : (swirl x)ᵀ = swirl x := by
  ext a b
  simp only [swirl, Matrix.transpose_apply, Matrix.of_apply]
  congr 1
  exact propext (by tauto)

theorem exchange_example :
    (∀ x ∈ univ, IsLorentzianAt (fun _ => eta) x) ∧ Smooth univ (fun x => -swirl x) ∧
    HeatRuleTwoKinds (fun _ => eta) swirl (fun x => -swirl x) univ 1 1 1 ∧
      (∀ x e, divergence (fun _ => eta) swirl e x +
        divergence (fun _ => eta) (fun x => -swirl x) e x = 0) ∧
      pd 1 (divergence (fun _ => eta) swirl 2) 0 ≠ pd 2 (divergence (fun _ => eta) swirl 1) 0 := by
  have hneg : (fun x => -swirl x) = fun x => (-1 : ℝ) • swirl x := by
    funext x
    simp
  refine ⟨fun x _ => ⟨1, by simp, by simp⟩, hneg ▸ Smooth.const_smul (-1) smooth_swirl, ?_,
    fun x e => ?_, ?_⟩
  · have h : (fun x => (1 : ℝ)⁻¹ • swirl x + (1 : ℝ)⁻¹ • -swirl x) = fun _ => 0 := by
      funext x
      simp
    refine ⟨one_ne_zero, one_ne_zero, ?_⟩
    rw [h]
    exact flat_vacuum_satisfies_clausius
  · rw [hneg, divergence_smul isMetricOn_eta smooth_swirl (-1) (mem_univ x) e]
    ring
  · have h1 : divergence (fun _ => eta) swirl 2 = fun x => x 1 := by
      funext x
      simp [divergence_swirl]
    have h2 : divergence (fun _ => eta) swirl 1 = fun _ => 0 := by
      funext x
      simp [divergence_swirl]
    rw [h1, h2, pd_const]
    have h3 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).hasFDerivAt
      (x := (0 : Coordinates))).fderiv
    have h4 : pd 1 (fun x : Coordinates => x 1) 0 = 1 := by
      rw [pd]
      change fderiv ℝ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1) 0 _ = 1
      rw [h3]
      simp
    rw [h4]
    exact one_ne_zero

assert_no_sorry same_factor_of_exchange
assert_pure_kernel divergence_eq_gradient
assert_pure_kernel same_factor_of_exchange
assert_pure_kernel unequal_factors_without_exchange
assert_pure_kernel exchange_example

end PhysProof.Gravity.SameFactorForMatter
