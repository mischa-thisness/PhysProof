import PhysProof.Physics.Gravity.SpacetimePointDictionary
import PhysProof.Physics.Gravity.NullConeConformalField
import PhysProof.Foundations.Pregeometry.PoissonSprinklingGeometryRecovery

/-! Metric Field Atlas — Unified 4D smooth Lorentzian OpenMetricField bridging MinkowskiSpace, conformally flat regions, NullCone fields, and lossy pointwise JacobsonData; single 4D C^∞ chart only, no manifold atlas. -/

noncomputable section

open Set Filter Topology Matrix
open PhysProof
open PhysProof.CoordinateCurvature
open PhysProof.EinsteinFromClausius
open PhysProof.SpacetimePointDictionary
open PhysProof.Pregeometry
open scoped ContDiff

namespace PhysProof.MetricFieldAtlas

section StructuresAndMaps

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure OpenMetricField where
  domain : Set Coordinates
  metric : Coordinates → Matrix (Fin 4) (Fin 4) ℝ
  isMetric : IsMetricOn metric domain
  lorentzian : ∀ x ∈ domain, IsLorentzianAt metric x

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure ConformallyFlatRegion4D where
  domain : Set Coordinates
  isOpen : IsOpen domain
  factor : Coordinates → ℝ
  factor_smooth : ContDiffOn ℝ ∞ factor domain
  factor_pos : ∀ x ∈ domain, 0 < factor x

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure NullConeField4D where
  domain : Set Coordinates
  isOpen : IsOpen domain
  form : Coordinates → Coordinates →L[ℝ] Coordinates →L[ℝ] ℝ
  smooth : ContDiffOn ℝ ∞ form domain
  isLorentz : ∀ x ∈ domain, NullCone.IsLorentz (form x)

def matrixToBilinCLM (B : Matrix (Fin 4) (Fin 4) ℝ) :
    Coordinates →L[ℝ] Coordinates →L[ℝ] ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4,
    B i j •
      ((ContinuousLinearMap.mul ℝ ℝ).bilinearComp
        (ContinuousLinearMap.proj (R := ℝ) i)
        (ContinuousLinearMap.proj (R := ℝ) j))

def bilinCLMToMatrix (g : Coordinates →L[ℝ] Coordinates →L[ℝ] ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => g (Pi.single i 1) (Pi.single j 1)

def minkowskiOpenMetricFieldOn (U : Set MinkowskiSpace) (hU : IsOpen U) : OpenMetricField where
  domain := U
  metric := fun _ => eta
  isMetric :=
    ⟨hU, fun _ _ => contDiffOn_const, fun x _ => eta_isMetricOn.symm x (mem_univ x),
      fun x _ => eta_isMetricOn.det_ne_zero x (mem_univ x)⟩
  lorentzian := fun _ _ => ⟨1, by simp, by simp⟩

def minkowskiOpenMetricField : OpenMetricField :=
  minkowskiOpenMetricFieldOn Set.univ isOpen_univ

def ConformallyFlatRegion4D.toOpenMetricField (C : ConformallyFlatRegion4D) : OpenMetricField where
  domain := C.domain
  metric := fun x => C.factor x • eta
  isMetric :=
    ⟨C.isOpen,
      fun a b => (C.factor_smooth.mul contDiffOn_const),
      fun x _ => by
        rw [Matrix.transpose_smul, eta_isMetricOn.symm x (mem_univ x)],
      fun x hx => by
        rw [Matrix.det_smul, Fintype.card_fin]
        exact mul_ne_zero (pow_ne_zero 4 (C.factor_pos x hx).ne')
          (eta_isMetricOn.det_ne_zero x (mem_univ x))⟩
  lorentzian := fun x hx => by
    have hpos : 0 < C.factor x := C.factor_pos x hx
    have hsq_pos : 0 < Real.sqrt (C.factor x) := Real.sqrt_pos.2 hpos
    refine ⟨(Real.sqrt (C.factor x))⁻¹ • (1 : Matrix (Fin 4) (Fin 4) ℝ), ?_, ?_⟩
    · rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
      exact pow_ne_zero 4 (inv_ne_zero hsq_pos.ne')
    · rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, smul_smul, smul_smul]
      have hmul : (Real.sqrt (C.factor x))⁻¹ * (Real.sqrt (C.factor x))⁻¹ * C.factor x = 1 := by
        have hsq : Real.sqrt (C.factor x) * Real.sqrt (C.factor x) = C.factor x :=
          Real.mul_self_sqrt hpos.le
        field_simp [hsq_pos.ne']
        linarith
      rw [hmul, one_smul]

def OpenMetricField.toNullConeField4D (M : OpenMetricField) : NullConeField4D where
  domain := M.domain
  isOpen := M.isMetric.isOpen
  form := fun x => matrixToBilinCLM (M.metric x)
  smooth := by
    refine ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_
    exact (M.isMetric.smooth i j).smul contDiffOn_const
  isLorentz := fun x hx => by
    obtain ⟨P, hP, hPg⟩ := M.lorentzian x hx
    have happly : ∀ u v : Coordinates,
        matrixToBilinCLM (M.metric x) u v = quad (M.metric x) u v := by
      intro u v
      simp only [matrixToBilinCLM, quad, dotProduct, Matrix.mulVec]
      simp [Finset.mul_sum, mul_comm, mul_assoc]
    refine NullCone.isLorentz_iff.2 ⟨fun u v => ?_, P *ᵥ Pi.single 0 1, ?_, fun v hv hv0 => ?_⟩
    · rw [happly, happly]
      exact (EinsteinFromClausius.bilinForm (M.metric x) (M.isMetric.symm x hx)).symm u v
    · rw [happly, ← quad_congr, hPg, quad_single]
      simp [eta]
    · let w : Coordinates := P⁻¹ *ᵥ v
      have hPw : P *ᵥ w = v := by
        simp [w, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.2 hP)]
      have hw0 : w ≠ 0 := fun h => hv0 (by rw [← hPw, h, Matrix.mulVec_zero])
      have h0 : w 0 = 0 := by
        rw [happly, ← hPw, ← quad_congr, hPg, quad_eta_eq_lorentzInner, lorentzInner_apply] at hv
        simp only [Pi.single_apply, Fin.isValue, ite_true, Fin.reduceEq, ite_false,
          one_mul, zero_mul, add_zero, neg_eq_zero] at hv
        exact hv
      rw [happly, ← hPw, ← quad_congr, hPg, quad_eta_eq_lorentzInner, lorentzInner_apply, h0]
      simp only [mul_zero, neg_zero, zero_add]
      have hex : w 1 ≠ 0 ∨ w 2 ≠ 0 ∨ w 3 ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hw0
        funext i
        fin_cases i
        · exact h0
        · exact hall.1
        · exact hall.2.1
        · exact hall.2.2
      rcases hex with h1 | h2 | h3
      · nlinarith [mul_self_pos.2 h1, mul_self_nonneg (w 2), mul_self_nonneg (w 3)]
      · nlinarith [mul_self_nonneg (w 1), mul_self_pos.2 h2, mul_self_nonneg (w 3)]
      · nlinarith [mul_self_nonneg (w 1), mul_self_nonneg (w 2), mul_self_pos.2 h3]

def NullConeField4D.toOpenMetricField (N : NullConeField4D) : OpenMetricField where
  domain := N.domain
  metric := fun x => bilinCLMToMatrix (N.form x)
  isMetric := by
    have hL : ∀ x ∈ N.domain, IsLorentzianAt (fun y => bilinCLMToMatrix (N.form y)) x := by
      intro x hx
      have hsig : CurvedNullToTensor.HasLorentzianSignature (N.form x).toLinearMap₁₂ :=
        CurvedNullToTensor.hasLorentzianSignature_iff_isLorentzForm.2
          ⟨N.isLorentz x hx, by simp⟩
      obtain ⟨-, d, _, _, ⟨ob⟩⟩ := hsig
      have hd4 : d = 4 := by
        have h1 := ob.finrank_eq
        simp at h1
        exact h1.symm
      subst hd4
      let std : Module.Basis (Fin 4) ℝ Coordinates := Pi.basisFun ℝ (Fin 4)
      let P : Matrix (Fin 4) (Fin 4) ℝ := std.toMatrix ob.basis
      have hP : P.det ≠ 0 := by
        have hmul : P * ob.basis.toMatrix std = 1 :=
          Module.Basis.toMatrix_mul_toMatrix_flip std ob.basis
        have hdet := congrArg Matrix.det hmul
        rw [Matrix.det_mul, Matrix.det_one] at hdet
        exact left_ne_zero_of_mul_eq_one hdet
      refine ⟨P, hP, ?_⟩
      have hgram : CurvedVolumeMetricRecovery.basisGram std (N.form x).toLinearMap₁₂ =
          bilinCLMToMatrix (N.form x) := by
        ext i j
        simp [CurvedVolumeMetricRecovery.basisGram, bilinCLMToMatrix, std, Pi.basisFun_apply]
      have hob : CurvedVolumeMetricRecovery.basisGram ob.basis (N.form x).toLinearMap₁₂ = eta := by
        ext i j
        rw [← minkowskiMat_eq_eta]
        simp [CurvedVolumeMetricRecovery.basisGram, ob.orthonormal, CurvedNullToTensor.minkowskiMat]
      dsimp only
      rw [← hgram,
        ← CurvedVolumeMetricRecovery.basisGram_congr std ob.basis (N.form x).toLinearMap₁₂,
        hob]
    refine ⟨N.isOpen,
      fun i j => (N.smooth.clm_apply contDiffOn_const).clm_apply contDiffOn_const,
      fun x hx => by
        ext i j
        exact (NullCone.isLorentz_iff.1 (N.isLorentz x hx)).1 (Pi.single j 1) (Pi.single i 1),
      fun x hx => by
        obtain ⟨P, _, hPg⟩ := hL x hx
        have hdet := congrArg Matrix.det hPg
        rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hdet
        intro h0
        rw [h0, mul_zero, zero_mul] at hdet
        exact eta_isMetricOn.det_ne_zero x (mem_univ x) hdet.symm⟩
  lorentzian := fun x hx => by
    have hsig : CurvedNullToTensor.HasLorentzianSignature (N.form x).toLinearMap₁₂ :=
      CurvedNullToTensor.hasLorentzianSignature_iff_isLorentzForm.2
        ⟨N.isLorentz x hx, by simp⟩
    obtain ⟨-, d, _, _, ⟨ob⟩⟩ := hsig
    have hd4 : d = 4 := by
      have h1 := ob.finrank_eq
      simp at h1
      exact h1.symm
    subst hd4
    let std : Module.Basis (Fin 4) ℝ Coordinates := Pi.basisFun ℝ (Fin 4)
    let P : Matrix (Fin 4) (Fin 4) ℝ := std.toMatrix ob.basis
    have hP : P.det ≠ 0 := by
      have hmul : P * ob.basis.toMatrix std = 1 :=
        Module.Basis.toMatrix_mul_toMatrix_flip std ob.basis
      have hdet := congrArg Matrix.det hmul
      rw [Matrix.det_mul, Matrix.det_one] at hdet
      exact left_ne_zero_of_mul_eq_one hdet
    refine ⟨P, hP, ?_⟩
    have hgram : CurvedVolumeMetricRecovery.basisGram std (N.form x).toLinearMap₁₂ =
        bilinCLMToMatrix (N.form x) := by
      ext i j
      simp [CurvedVolumeMetricRecovery.basisGram, bilinCLMToMatrix, std, Pi.basisFun_apply]
    have hob : CurvedVolumeMetricRecovery.basisGram ob.basis (N.form x).toLinearMap₁₂ = eta := by
      ext i j
      rw [← minkowskiMat_eq_eta]
      simp [CurvedVolumeMetricRecovery.basisGram, ob.orthonormal, CurvedNullToTensor.minkowskiMat]
    dsimp only
    rw [← hgram, ← CurvedVolumeMetricRecovery.basisGram_congr std ob.basis (N.form x).toLinearMap₁₂,
      hob]

def OpenMetricField.toJacobsonData (M : OpenMetricField)
    (T : Coordinates → Matrix (Fin 4) (Fin 4) ℝ)
    (x : Coordinates) (hx : x ∈ M.domain) (P : Matrix (Fin 4) (Fin 4) ℝ)
    (hTsym : (T x)ᵀ = T x) (G : ℝ) (hG : 0 < G) : Jacobson.JacobsonData where
  ricci :=
    EinsteinFromClausius.bilinForm (Pᵀ * ricciMatrix M.metric x * P) (by
      have hR : (ricciMatrix M.metric x)ᵀ = ricciMatrix M.metric x := by
        ext a b
        exact M.isMetric.ricci_symm hx b a
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hR, Matrix.mul_assoc])
  stressEnergy :=
    EinsteinFromClausius.bilinForm (Pᵀ * T x * P) (by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hTsym, Matrix.mul_assoc])
  G_newton := G
  G_pos := hG

end StructuresAndMaps

section Statements

theorem minkowskiOpenMetricField_flat_and_alexandrov_zeeman :
    (∀ x : Coordinates, ∀ a b : Fin 4,
      ricci minkowskiOpenMetricField.metric a b x = 0 ∧
      scalarCurvature minkowskiOpenMetricField.metric x = 0) ∧
    (∀ (Λ : RestrictedLorentzGroup) (x u v : MinkowskiSpace),
      quad (minkowskiOpenMetricField.metric x) (lorentzAction Λ u) (lorentzAction Λ v) =
        lorentzInner u v) ∧
    (∀ x y : MinkowskiSpace,
      SpacetimePointDictionary.coordinatesCausal x y ↔ MinkowskiPrecedes x y) ∧
    ClausiusOnLocalHorizons minkowskiOpenMetricField.metric (fun _ => 0)
      minkowskiOpenMetricField.domain 1 1 ∧
    (∀ f : MinkowskiSpace → MinkowskiSpace,
      (Function.Bijective f ∧
        ∀ x y, AlexandrovZeeman.Chronological x y ↔ AlexandrovZeeman.Chronological (f x) (f y)) ↔
      ∃ lam : ℝ, 0 < lam ∧ ∃ Λ : MinkowskiSpace ≃ₗ[ℝ] MinkowskiSpace,
        AlexandrovZeeman.IsOrthochronousLorentz Λ.toLinearMap ∧
        ∃ a : MinkowskiSpace,
          (∀ x, f x = lam • Λ x + a) ∧
          ∀ x u v,
            quad (minkowskiOpenMetricField.metric (f x)) (fderiv ℝ f x u) (fderiv ℝ f x v) =
              lam ^ 2 * quad (minkowskiOpenMetricField.metric x) u v) := by
  sorry

theorem conformallyFlatRegion_toOpenMetricField_poisson_and_chronology
    {C₁ C₂ : ConformallyFlatRegion4D}
    (hdom₁ : C₁.domain = Set.univ) (hdom₂ : C₂.domain = Set.univ)
    (hfin₁ : CurvedVolumeMetricRecovery.lorentzianVolume C₁.toOpenMetricField.metric Set.univ < ⊤)
    (hfin₂ : CurvedVolumeMetricRecovery.lorentzianVolume C₂.toOpenMetricField.metric Set.univ < ⊤)
    {ρ : ℝ} (hρ : 0 < ρ) :
    (∀ x : Coordinates, -(C₁.toOpenMetricField.metric x 0 0) = C₁.factor x) ∧
    (∀ x : Coordinates,
      CurvedVolumeMetricRecovery.volDensity C₁.toOpenMetricField.metric x = C₁.factor x ^ 2) ∧
    (∀ x y : Coordinates,
      AlexandrovZeeman.CurvedChronological
          (fun z u v => quad (C₁.toOpenMetricField.metric z) u v) x y ↔
        AlexandrovZeeman.Chronological x y) ∧
    (PoissonSprinklingGeometryRecovery.unlabelledConformallyFlatPoissonLaw ρ C₁.factor =
        PoissonSprinklingGeometryRecovery.unlabelledConformallyFlatPoissonLaw ρ C₂.factor ↔
      ∃ f : Coordinates → Coordinates,
        Function.Bijective f ∧ ContDiff ℝ ∞ f ∧ IsHomeomorph f ∧
        (∀ x, 0 < fderiv ℝ f x (Pi.single 0 1) 0) ∧
        ∀ x u v,
          quad (C₂.toOpenMetricField.metric (f x)) (fderiv ℝ f x u) (fderiv ℝ f x v) =
            quad (C₁.toOpenMetricField.metric x) u v) := by
  sorry

theorem openMetricField_nullCone_equiv_and_conformal_factor
    {M₁ M₂ : OpenMetricField} {N : NullConeField4D} {f : Coordinates → Coordinates}
    (hmaps : MapsTo f M₁.domain M₂.domain)
    (hf : ContDiffOn ℝ ∞ f M₁.domain)
    (hnull : ∀ x ∈ M₁.domain, ∀ v : Coordinates,
      quad (M₁.metric x) v v = 0 →
        quad (M₂.metric (f x)) (fderiv ℝ f x v) (fderiv ℝ f x v) = 0) :
    M₁.toNullConeField4D.toOpenMetricField = M₁ ∧
    N.toOpenMetricField.toNullConeField4D = N ∧
    ∃ Ω : Coordinates → ℝ,
      ContDiffOn ℝ ∞ Ω M₁.domain ∧
      (∀ x ∈ M₁.domain, ∀ v w : Coordinates,
        quad (M₂.metric (f x)) (fderiv ℝ f x v) (fderiv ℝ f x w) = Ω x * quad (M₁.metric x) v w) ∧
      (∀ x ∈ M₁.domain, ∀ t : Coordinates,
        quad (M₁.metric x) t t < 0 →
          (quad (M₂.metric (f x)) (fderiv ℝ f x t) (fderiv ℝ f x t) < 0 ↔ 0 < Ω x)) ∧
      (∀ Ω' : Coordinates → ℝ,
        (∀ x ∈ M₁.domain, ∀ v w : Coordinates,
          quad (M₂.metric (f x)) (fderiv ℝ f x v) (fderiv ℝ f x w) =
            Ω' x * quad (M₁.metric x) v w) →
        EqOn Ω' Ω M₁.domain) ∧
      (∀ x ∈ M₁.domain, LinearMap.det (fderiv ℝ f x).toLinearMap ≠ 0 → 0 < Ω x) := by
  sorry

theorem openMetricField_toJacobsonData_einstein_and_lossiness
    {M : OpenMetricField} {T : Coordinates → Matrix (Fin 4) (Fin 4) ℝ}
    {x : Coordinates} (hx : x ∈ M.domain)
    {P : Matrix (Fin 4) (Fin 4) ℝ} (hP : P.det ≠ 0) (hPg : Pᵀ * M.metric x * P = eta)
    (hTsym : (T x)ᵀ = T x) {G : ℝ} (hG : 0 < G) :
    (Jacobson.ClausiusOnAllHorizons (M.toJacobsonData T x hx P hTsym G hG) ↔
      ∀ k : Coordinates, quad (M.metric x) k k = 0 →
        quad (ricciMatrix M.metric x) k k = 8 * Real.pi * G * quad (T x) k k) ∧
    (Jacobson.ClausiusOnAllHorizons (M.toJacobsonData T x hx P hTsym G hG) →
      ∃ f : ℝ, ricciMatrix M.metric x = (8 * Real.pi * G) • T x + f • M.metric x) ∧
    (∃ (M₁ M₂ : OpenMetricField) (h₁ : (0 : Coordinates) ∈ M₁.domain)
        (h₂ : (0 : Coordinates) ∈ M₂.domain),
      M₁.metric 0 = eta ∧ M₂.metric 0 = eta ∧
      M₁.toJacobsonData (fun _ => 0) 0 h₁ 1 (by simp) G hG =
        M₂.toJacobsonData (fun _ => 0) 0 h₂ 1 (by simp) G hG ∧
      M₁.metric ≠ M₂.metric ∧
      scalarCurvature M₁.metric ![1, 0, 0, 0] ≠ scalarCurvature M₂.metric ![1, 0, 0, 0]) := by
  sorry

end Statements

end PhysProof.MetricFieldAtlas
