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

def cubicExpConformallyFlatRegion4D : ConformallyFlatRegion4D where
  domain := Set.univ
  isOpen := isOpen_univ
  factor := fun y => Real.exp (2 * (y 0) ^ 3)
  factor_smooth := by
    have h0 : ContDiff ℝ ∞ (fun y : Coordinates => y 0) :=
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4) : Coordinates →L[ℝ] ℝ).contDiff
    exact (Real.contDiff_exp.comp (contDiff_const.mul (h0.pow 3))).contDiffOn
  factor_pos := fun _ _ => Real.exp_pos _

def cubicExpOpenMetricField : OpenMetricField :=
  cubicExpConformallyFlatRegion4D.toOpenMetricField

def cubicExpNullConeField4D : NullConeField4D :=
  cubicExpOpenMetricField.toNullConeField4D

end StructuresAndMaps

section Statements

private theorem matrixToBilinCLM_apply (B : Matrix (Fin 4) (Fin 4) ℝ) (u v : Coordinates) :
    matrixToBilinCLM B u v = quad B u v := by
  simp only [matrixToBilinCLM, quad, dotProduct, Matrix.mulVec, sum_apply, smul_apply,
    ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.mul_apply', smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem bilinCLMToMatrix_matrixToBilinCLM (B : Matrix (Fin 4) (Fin 4) ℝ) :
    bilinCLMToMatrix (matrixToBilinCLM B) = B := by
  ext i j
  simp only [bilinCLMToMatrix, Matrix.of_apply, matrixToBilinCLM_apply, quad_single]

private theorem matrixToBilinCLM_bilinCLMToMatrix
    (g : Coordinates →L[ℝ] Coordinates →L[ℝ] ℝ) :
    matrixToBilinCLM (bilinCLMToMatrix g) = g := by
  ext u v
  have hu : u = ∑ i : Fin 4, u i • (Pi.single i 1 : Coordinates) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  have hv : v = ∑ j : Fin 4, v j • (Pi.single j 1 : Coordinates) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  rw [matrixToBilinCLM_apply]
  conv_rhs => rw [hu, hv, map_sum]
  simp only [map_smul, map_sum, sum_apply, smul_apply, smul_eq_mul, quad, dotProduct,
    Matrix.mulVec, bilinCLMToMatrix, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem pd_cubicExp (e : Fin 4) (x : Coordinates) :
    pd e (fun y : Coordinates => Real.exp (2 * (y 0) ^ 3)) x =
      if e = 0 then 6 * (x 0) ^ 2 * Real.exp (2 * (x 0) ^ 3) else 0 := by
  have hp0 : HasFDerivAt (fun y : Coordinates => y 0)
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4) : Coordinates →L[ℝ] ℝ) x :=
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4) : Coordinates →L[ℝ] ℝ).hasFDerivAt
  have hpow : HasFDerivAt (fun y : Coordinates => (y 0) ^ 3)
      (((3 : ℕ) * (x 0) ^ 2) •
        (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4) : Coordinates →L[ℝ] ℝ)) x := by
    simpa [Nat.cast_ofNat] using hp0.pow 3
  have hmul : HasFDerivAt (fun y : Coordinates => 2 * (y 0) ^ 3)
      ((2 : ℝ) • (((3 : ℕ) * (x 0) ^ 2) •
        (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4) : Coordinates →L[ℝ] ℝ))) x :=
    hpow.const_mul 2
  have hexp : HasFDerivAt (fun y : Coordinates => Real.exp (2 * (y 0) ^ 3))
      (Real.exp (2 * (x 0) ^ 3) •
        ((2 : ℝ) • (((3 : ℕ) * (x 0) ^ 2) •
          (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4) : Coordinates →L[ℝ] ℝ)))) x :=
    hmul.exp
  rw [pd, hexp.fderiv]
  change Real.exp (2 * (x 0) ^ 3) * (2 * ((3 : ℕ) * (x 0) ^ 2 *
    ((Pi.single e (1 : ℝ) : Coordinates) 0))) = _
  by_cases h : e = 0
  · subst h
    simp only [Pi.single_eq_same, ↓reduceIte, Nat.cast_ofNat]
    ring
  · simp [h]

private theorem christoffel_cubicExp (a b c : Fin 4) (x : Coordinates) :
    christoffel (fun y : Coordinates => Real.exp (2 * (y 0) ^ 3) • eta) a b c x =
      3 * (x 0) ^ 2 * CurvedNullToTensor.expFLRWChristoffel 1 a b c := by
  have hinv : (Real.exp (2 * (x 0) ^ 3) • eta)⁻¹ = Real.exp (-(2 * (x 0) ^ 3)) • eta := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, one_smul, ← minkowskiMat_eq_eta, CurvedNullToTensor.minkowskiMat_mul_self]
  have hdiff : DifferentiableAt ℝ (fun y : Coordinates => Real.exp (2 * (y 0) ^ 3)) x := by
    have h0 : ContDiff ℝ ∞ (fun y : Coordinates => y 0) :=
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4) : Coordinates →L[ℝ] ℝ).contDiff
    exact (Real.contDiff_exp.comp (contDiff_const.mul (h0.pow 3))).differentiable (by simp) x
  have hpd_g : ∀ (e i j : Fin 4),
      pd e (fun y : Coordinates => Real.exp (2 * (y 0) ^ 3) * eta i j) x =
        (if e = 0 then 6 * (x 0) ^ 2 * Real.exp (2 * (x 0) ^ 3) else 0) *
          CurvedNullToTensor.minkowskiDiag i j := by
    intro e i j
    have heta : eta i j = CurvedNullToTensor.minkowskiDiag i j := by
      rw [← minkowskiMat_eq_eta]
      rfl
    rw [pd_mul hdiff (differentiableAt_const _), pd_const, mul_zero, add_zero, pd_cubicExp, heta]
  unfold christoffel
  rw [hinv]
  simp only [Matrix.smul_apply, smul_eq_mul, hpd_g]
  rw [Finset.sum_eq_single a]
  · have heta_a : eta a a = CurvedNullToTensor.minkowskiDiag a a := by
      rw [← minkowskiMat_eq_eta]
      rfl
    rw [heta_a]
    have hexp : Real.exp (-(2 * (x 0) ^ 3)) * Real.exp (2 * (x 0) ^ 3) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hite : ∀ (p : Prop) [Decidable p],
        (if p then 6 * (x 0) ^ 2 * Real.exp (2 * (x 0) ^ 3) else 0) =
          (if p then (1 : ℝ) else 0) * (6 * (x 0) ^ 2 * Real.exp (2 * (x 0) ^ 3)) := fun p _ => by
      split_ifs <;> ring
    have hfactor : ∀ c1 c2 c3 u v w : ℝ,
        1 / 2 * (Real.exp (-(2 * (x 0) ^ 3)) * CurvedNullToTensor.minkowskiDiag a a *
          (c1 * (6 * (x 0) ^ 2 * Real.exp (2 * (x 0) ^ 3)) * u +
           c2 * (6 * (x 0) ^ 2 * Real.exp (2 * (x 0) ^ 3)) * v -
           c3 * (6 * (x 0) ^ 2 * Real.exp (2 * (x 0) ^ 3)) * w)) =
        3 * (x 0) ^ 2 * CurvedNullToTensor.minkowskiDiag a a * (c1 * u + c2 * v - c3 * w) :=
      fun c1 c2 c3 u v w => by
        linear_combination 3 * (x 0) ^ 2 * CurvedNullToTensor.minkowskiDiag a a *
          (c1 * u + c2 * v - c3 * w) * hexp
    rw [hite (b = 0), hite (c = 0), hite (a = 0), hfactor]
    unfold CurvedNullToTensor.expFLRWChristoffel CurvedNullToTensor.minkowskiDiag
    by_cases ha : a = 0
    · subst ha
      by_cases hb : b = 0
      · subst hb
        by_cases hc : c = 0
        · subst hc; simp
        · simp [hc, Ne.symm hc]
      · by_cases hc : c = 0
        · subst hc; simp [hb, Ne.symm hb]
        · by_cases hbc : b = c
          · subst hbc; simp [hb]
          · simp [hb, hc, hbc]
    · by_cases hb : b = 0
      · subst hb
        by_cases hc : c = 0
        · subst hc; simp [ha, Ne.symm ha]
        · by_cases hac : a = c
          · subst hac; simp [ha]
          · simp [ha, hc, hac, Ne.symm hac]
      · by_cases hc : c = 0
        · subst hc
          by_cases hab : a = b
          · subst hab; simp [ha]
          · simp [ha, hab, Ne.symm ha, Ne.symm hab]
        · simp [ha, hb, hc]
  · intro d _ hda
    have h0 : eta a d = 0 := by simp [eta, Ne.symm hda]
    simp [h0]
  · simp

private theorem pd_christoffel_cubicExp (e a b c : Fin 4) (x : Coordinates) :
    pd e (christoffel (fun y : Coordinates => Real.exp (2 * (y 0) ^ 3) • eta) a b c) x =
      (if e = 0 then 6 * x 0 else 0) * CurvedNullToTensor.expFLRWChristoffel 1 a b c := by
  have hfun : christoffel (fun y : Coordinates => Real.exp (2 * (y 0) ^ 3) • eta) a b c =
      fun y => 3 * (y 0) ^ 2 * CurvedNullToTensor.expFLRWChristoffel 1 a b c :=
    funext fun y => christoffel_cubicExp a b c y
  rw [hfun]
  have hp0 : HasFDerivAt (fun y : Coordinates => y 0)
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4) : Coordinates →L[ℝ] ℝ) x :=
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4) : Coordinates →L[ℝ] ℝ).hasFDerivAt
  have hsq : HasFDerivAt (fun y : Coordinates => (y 0) ^ 2)
      (((2 : ℕ) * (x 0) ^ 1) •
        (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4) : Coordinates →L[ℝ] ℝ)) x := by
    simpa [Nat.cast_ofNat] using hp0.pow 2
  have hmul : HasFDerivAt
      (fun y : Coordinates => 3 * (y 0) ^ 2 * CurvedNullToTensor.expFLRWChristoffel 1 a b c)
      ((CurvedNullToTensor.expFLRWChristoffel 1 a b c) •
        ((3 : ℝ) • (((2 : ℕ) * (x 0) ^ 1) •
          (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4) : Coordinates →L[ℝ] ℝ)))) x := by
    have h1 := (hsq.const_mul 3).const_mul (CurvedNullToTensor.expFLRWChristoffel 1 a b c)
    have heq : (fun y : Coordinates => CurvedNullToTensor.expFLRWChristoffel 1 a b c *
        (3 * (y 0) ^ 2)) =
        (fun y : Coordinates => 3 * (y 0) ^ 2 * CurvedNullToTensor.expFLRWChristoffel 1 a b c) :=
      funext fun y => by ring
    rwa [heq] at h1
  rw [pd, hmul.fderiv]
  change CurvedNullToTensor.expFLRWChristoffel 1 a b c *
    (3 * ((2 : ℕ) * (x 0) ^ 1 * ((Pi.single e (1 : ℝ) : Coordinates) 0))) = _
  by_cases h : e = 0
  · subst h
    simp only [Pi.single_eq_same, ↓reduceIte, Nat.cast_ofNat, pow_one]
    ring
  · simp [h]

private theorem ricciMatrix_cubicExp_zero :
    ricciMatrix (fun y : Coordinates => Real.exp (2 * (y 0) ^ 3) • eta) 0 = 0 := by
  ext b d
  simp only [ricciMatrix, Matrix.of_apply, Matrix.zero_apply, ricci, riemann,
    pd_christoffel_cubicExp, christoffel_cubicExp, Pi.zero_apply]
  simp

private theorem scalarCurvature_cubicExp_unit :
    scalarCurvature (fun y : Coordinates => Real.exp (2 * (y 0) ^ 3) • eta) ![1, 0, 0, 0] =
      90 * Real.exp (-2) := by
  set x₁ : Coordinates := ![1, 0, 0, 0]
  have hx₁0 : x₁ 0 = 1 := rfl
  have hinv : (Real.exp (2 * (x₁ 0) ^ 3) • eta)⁻¹ = Real.exp (-2) • eta := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hx₁0]
    have h2 : 2 * (1 : ℝ) ^ 3 = 2 := by norm_num
    rw [h2, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, one_smul, ← minkowskiMat_eq_eta, CurvedNullToTensor.minkowskiMat_mul_self]
  have hdiag : ∀ b : Fin 4,
      ∑ d : Fin 4, (Real.exp (-2) • eta) b d *
          ricci (fun y : Coordinates => Real.exp (2 * (y 0) ^ 3) • eta) b d x₁ =
        Real.exp (-2) * eta b b *
          ricci (fun y : Coordinates => Real.exp (2 * (y 0) ^ 3) • eta) b b x₁ := by
    intro b
    rw [Finset.sum_eq_single b]
    · simp
    · intro d _ hdb
      simp [eta, Ne.symm hdb]
    · simp
  unfold scalarCurvature
  rw [hinv]
  simp_rw [hdiag]
  simp only [ricci, riemann, pd_christoffel_cubicExp, christoffel_cubicExp, hx₁0]
  simp only [Fin.sum_univ_four, eta, Matrix.diagonal_apply, CurvedNullToTensor.expFLRWChristoffel,
    CurvedNullToTensor.minkowskiDiag]
  norm_num
  ring

theorem minkowskiOpenMetricField_flat_and_alexandrov_zeeman :
    (∀ x : Coordinates,
      (∀ a b c d : Fin 4, riemann minkowskiOpenMetricField.metric a b c d x = 0) ∧
      (∀ a b : Fin 4, ricci minkowskiOpenMetricField.metric a b x = 0) ∧
      scalarCurvature minkowskiOpenMetricField.metric x = 0) ∧
    (∀ (Λ : RestrictedLorentzGroup) (x u v : MinkowskiSpace),
      quad (minkowskiOpenMetricField.metric x) (lorentzAction Λ u) (lorentzAction Λ v) =
        lorentzInner u v) ∧
    (∀ x y : MinkowskiSpace,
      (x 0 ≤ y 0 ∧ quad (minkowskiOpenMetricField.metric x) (y - x) (y - x) ≤ 0) ↔
        MinkowskiPrecedes x y) ∧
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
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    refine ⟨fun a b c d => ?_, fun a b => ricci_eta a b x, ?_⟩
    · change riemann (fun _ => eta) a b c d x = 0
      have hΓ : ∀ i j k, christoffel (fun _ : Coordinates => eta) i j k = fun _ => 0 := by
        intro i j k
        ext y
        simp [christoffel, pd_const]
      simp [riemann, hΓ, pd_const]
    · change scalarCurvature (fun _ => eta) x = 0
      unfold scalarCurvature
      simp [ricci_eta]
  · intro Λ x u v
    change quad eta (lorentzAction Λ u) (lorentzAction Λ v) = lorentzInner u v
    rw [quad_eta_eq_lorentzInner]
    unfold lorentzInner lorentzAction
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Λ.prop.1]
  · intro x y
    exact coordinatesCausal_iff_minkowskiPrecedes x y
  · exact flat_vacuum_satisfies_clausius
  · intro f
    constructor
    · intro h
      obtain ⟨lam, hlam, Λ, hΛ, a, hf⟩ := (AlexandrovZeeman.alexandrov_zeeman_4d f).1 h
      let A : MinkowskiSpace →L[ℝ] MinkowskiSpace := (lam • Λ.toLinearMap).toContinuousLinearMap
      have hfeq : f = fun x => A x + a := funext hf
      have hfd : ∀ x, fderiv ℝ f x = A := fun x => by
        rw [hfeq]
        exact (A.hasFDerivAt.add_const a).fderiv
      refine ⟨lam, hlam, Λ, hΛ, a, hf, fun x u v => ?_⟩
      change quad eta (fderiv ℝ f x u) (fderiv ℝ f x v) = lam ^ 2 * quad eta u v
      rw [hfd x, quad_eta_eq_lorentzInner, quad_eta_eq_lorentzInner,
        ← alexandrov_minkowskiInner_eq_lorentzInner, ← alexandrov_minkowskiInner_eq_lorentzInner]
      change AlexandrovZeeman.minkowskiInner (lam • Λ.toLinearMap u) (lam • Λ.toLinearMap v) = _
      rw [AlexandrovZeeman.minkowskiInner_smul_left, AlexandrovZeeman.minkowskiInner_smul_right,
        hΛ.1 u v]
      ring
    · rintro ⟨lam, hlam, Λ, hΛ, a, hf, -⟩
      exact (AlexandrovZeeman.alexandrov_zeeman_4d f).2 ⟨lam, hlam, Λ, hΛ, a, hf⟩

theorem conformallyFlatRegion_toOpenMetricField_poisson_and_chronology
    {C₁ C₂ : ConformallyFlatRegion4D}
    (hdom₁ : C₁.domain = Set.univ) (hdom₂ : C₂.domain = Set.univ)
    (hfin₁ : CurvedVolumeMetricRecovery.lorentzianVolume C₁.toOpenMetricField.metric Set.univ < ⊤)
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
  have hpos₁ : ∀ x : Coordinates, 0 < C₁.factor x := fun x => C₁.factor_pos x (hdom₁ ▸ mem_univ x)
  have hpos₂ : ∀ x : Coordinates, 0 < C₂.factor x := fun x => C₂.factor_pos x (hdom₂ ▸ mem_univ x)
  have hcont₁ : Continuous C₁.factor :=
    continuousOn_univ.1 (hdom₁ ▸ C₁.factor_smooth.continuousOn)
  have hcont₂ : Continuous C₂.factor :=
    continuousOn_univ.1 (hdom₂ ▸ C₂.factor_smooth.continuousOn)
  have hmet_eq : ∀ C : ConformallyFlatRegion4D,
      C.toOpenMetricField.metric = fun x => C.factor x • CurvedNullToTensor.minkowskiMat := by
    intro C
    funext x
    simp [ConformallyFlatRegion4D.toOpenMetricField, minkowskiMat_eq_eta]
  have hquad_eq : ∀ (C : ConformallyFlatRegion4D) (z u v : Coordinates),
      quad (C.toOpenMetricField.metric z) u v =
        C.factor z * AlexandrovZeeman.minkowskiInner u v := by
    intro C z u v
    change u ⬝ᵥ ((C.factor z • eta) *ᵥ v) = _
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← quad, quad_eta_eq_lorentzInner,
      ← alexandrov_minkowskiInner_eq_lorentzInner]
  have hvol₁ : ∀ x : Coordinates,
      CurvedVolumeMetricRecovery.volDensity C₁.toOpenMetricField.metric x = C₁.factor x ^ 2 := by
    intro x
    unfold CurvedVolumeMetricRecovery.volDensity
    change Real.sqrt |(C₁.factor x • eta).det| = C₁.factor x ^ 2
    rw [← minkowskiMat_eq_eta, Matrix.det_smul, Fintype.card_fin,
      CurvedVolumeMetricRecovery.minkowskiMat_det, mul_neg, mul_one, abs_neg,
      abs_of_pos (pow_pos (hpos₁ x) 4)]
    have hpow : C₁.factor x ^ 4 = (C₁.factor x ^ 2) ^ 2 := by ring
    rw [hpow, Real.sqrt_sq (sq_nonneg _)]
  refine ⟨?_, hvol₁, ?_, ?_⟩
  · intro x
    simp [ConformallyFlatRegion4D.toOpenMetricField, eta]
  · intro x y
    have hfn : (fun z u v => quad (C₁.toOpenMetricField.metric z) u v) =
        (fun z u v => C₁.factor z * AlexandrovZeeman.minkowskiInner u v) :=
      funext fun z => funext fun u => funext fun v => hquad_eq C₁ z u v
    rw [hfn]
    exact AlexandrovZeeman.curvedChronological_conformallyFlat_iff hpos₁ x y
  · have hfin₁' : CurvedVolumeMetricRecovery.lorentzianVolume
        (fun x => C₁.factor x • CurvedNullToTensor.minkowskiMat) Set.univ < ⊤ := by
      rwa [← hmet_eq C₁]
    have hV₁_pos : 0 < CurvedVolumeMetricRecovery.lorentzianVolume
        (fun x => C₁.factor x • CurvedNullToTensor.minkowskiMat) Set.univ := by
      unfold CurvedVolumeMetricRecovery.lorentzianVolume
      have hdens : (fun x => ENNReal.ofReal
          (CurvedVolumeMetricRecovery.volDensity
            (fun z => C₁.factor z • CurvedNullToTensor.minkowskiMat) x)) =
          fun x => ENNReal.ofReal (C₁.factor x ^ 2) :=
        funext fun x => by rw [← hmet_eq C₁, hvol₁ x]
      rw [hdens, pos_iff_ne_zero]
      intro h0
      have hmeas : Measurable (fun x => ENNReal.ofReal (C₁.factor x ^ 2)) :=
        ENNReal.measurable_ofReal.comp (hcont₁.pow 2).measurable
      rw [MeasureTheory.lintegral_eq_zero_iff hmeas] at h0
      have hae : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.univ : Set Coordinates)), False :=
        h0.mono fun x hx => (ENNReal.ofReal_pos.2 (sq_pos_of_pos (hpos₁ x))).ne' hx
      simp [MeasureTheory.ae_iff] at hae
    have hprob0 : ∀ Ω : MinkowskiSpace → ℝ,
        MeasureTheory.IsProbabilityMeasure
          (RandomOrderGeometryRecovery.conformallyFlatOrderTableLaw Ω 0) := by
      intro Ω
      have hpi : MeasureTheory.IsProbabilityMeasure
          (MeasureTheory.Measure.pi fun _ : Fin 0 =>
            RandomOrderGeometryRecovery.normalizedLorentzianMeasure Ω) := by
        constructor
        have h : (Set.univ : Set (Fin 0 → MinkowskiSpace)) = Set.univ.pi (fun _ => Set.univ) := by
          ext
          simp
        rw [h, @MeasureTheory.Measure.pi_pi (Fin 0) (fun _ => MinkowskiSpace) _ _
          (fun _ => RandomOrderGeometryRecovery.normalizedLorentzianMeasure Ω)
          (fun i => Fin.elim0 i) _]
        simp
      have hmeas : Measurable
          (RandomOrderGeometryRecovery.curvedChronologicalOrderTable Ω (k := 0)) := by
        intro s _
        by_cases h : RandomOrderGeometryRecovery.curvedChronologicalOrderTable Ω Fin.elim0 ∈ s
        · have heq : RandomOrderGeometryRecovery.curvedChronologicalOrderTable Ω (k := 0) ⁻¹' s =
              Set.univ := by
            ext x
            simp [Subsingleton.elim x Fin.elim0, h]
          rw [heq]
          exact MeasurableSet.univ
        · have heq : RandomOrderGeometryRecovery.curvedChronologicalOrderTable Ω (k := 0) ⁻¹' s =
              ∅ := by
            ext x
            simp [Subsingleton.elim x Fin.elim0, h]
          rw [heq]
          exact MeasurableSet.empty
      exact ⟨by
        unfold RandomOrderGeometryRecovery.conformallyFlatOrderTableLaw
        rw [MeasureTheory.Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ,
          MeasureTheory.measure_univ]⟩
    constructor
    · intro heq
      have htoReal :=
        PoissonSprinklingGeometryRecovery.volume_eq_of_unlabelledPoissonOrderTableLaw_eq hρ
          (hprob0 C₁.factor) (hprob0 C₂.factor) heq
      have hV₁_real_pos : 0 < (CurvedVolumeMetricRecovery.lorentzianVolume
          (fun x => C₁.factor x • CurvedNullToTensor.minkowskiMat) Set.univ).toReal :=
        ENNReal.toReal_pos hV₁_pos.ne' hfin₁'.ne
      have hfin₂ : CurvedVolumeMetricRecovery.lorentzianVolume
          (fun y => C₂.factor y • CurvedNullToTensor.minkowskiMat) Set.univ < ⊤ := by
        refine lt_top_iff_ne_top.2 fun htop => ?_
        rw [htop, ENNReal.toReal_top] at htoReal
        exact hV₁_real_pos.ne' htoReal
      obtain ⟨f, hbij, hsmooth, hhomeo, hfut, hiso⟩ :=
        (PoissonSprinklingGeometryRecovery.conformallyFlat_unlabelled_poissonSprinkling_iff_isometry
          hρ hcont₁ hcont₂ hpos₁ hpos₂ hfin₁' hfin₂).1 heq
      refine ⟨f, hbij, hsmooth, hhomeo, hfut, fun x u v => ?_⟩
      rw [hquad_eq C₂, hquad_eq C₁]
      exact hiso x u v
    · rintro ⟨f, hbij, hsmooth, hhomeo, hfut, hiso⟩
      let g₁ : Coordinates → Matrix (Fin 4) (Fin 4) ℝ :=
        fun x => C₁.factor x • CurvedNullToTensor.minkowskiMat
      let g₂ : Coordinates → Matrix (Fin 4) (Fin 4) ℝ :=
        fun y => C₂.factor y • CurvedNullToTensor.minkowskiMat
      have hpb_eq : ∀ x : Coordinates,
          CurvedVolumeMetricRecovery.pullbackMatrix (fderiv ℝ f x).toLinearMap (g₂ (f x)) =
            g₁ x := by
        intro x
        ext i j
        have hij := hiso x (Pi.single i 1) (Pi.single j 1)
        rw [hmet_eq C₂, hmet_eq C₁] at hij
        have hpb := CurvedVolumeMetricRecovery.pullbackMatrix_apply
          (fderiv ℝ f x).toLinearMap (g₂ (f x)) (Pi.single i 1) (Pi.single j 1)
        change (Pi.single i (1 : ℝ) : Coordinates) ⬝ᵥ
            (CurvedVolumeMetricRecovery.pullbackMatrix (fderiv ℝ f x).toLinearMap (g₂ (f x)) *ᵥ
              Pi.single j 1) =
            (fderiv ℝ f x (Pi.single i 1)) ⬝ᵥ (g₂ (f x) *ᵥ (fderiv ℝ f x (Pi.single j 1))) at hpb
        unfold quad at hij
        rw [← hpb] at hij
        simpa only [CurvedNullToTensor.single_dot_mulVec_single] using hij
      have hden : ∀ x ∈ (Set.univ : Set Coordinates),
          |LinearMap.det (fderiv ℝ f x).toLinearMap| *
            CurvedVolumeMetricRecovery.volDensity g₂ (f x) =
            CurvedVolumeMetricRecovery.volDensity g₁ x := by
        intro x _
        unfold CurvedVolumeMetricRecovery.volDensity
        rw [← CurvedVolumeMetricRecovery.sqrt_abs_pullbackMatrix_det, hpb_eq x]
      have hvol_eq : CurvedVolumeMetricRecovery.lorentzianVolume g₂ (f '' Set.univ) =
          CurvedVolumeMetricRecovery.lorentzianVolume g₁ Set.univ :=
        (CurvedVolumeMetricRecovery.lorentzianVolume_preserved_iff_volDensity
          isOpen_univ (mapsTo_univ f Set.univ) hbij.1.injOn
          (hsmooth.of_le (by simp)).contDiffOn
          (hcont₁.smul continuous_const).continuousOn
          (hcont₂.smul continuous_const).continuousOn).2 hden Set.univ (subset_univ _)
          MeasurableSet.univ
      have hfin₂ : CurvedVolumeMetricRecovery.lorentzianVolume g₂ Set.univ < ⊤ := by
        rw [← hbij.2.range_eq, ← Set.image_univ, hvol_eq]
        exact hfin₁'
      refine
        (PoissonSprinklingGeometryRecovery.conformallyFlat_unlabelled_poissonSprinkling_iff_isometry
          hρ hcont₁ hcont₂ hpos₁ hpos₂ hfin₁' hfin₂).2
        ⟨f, hbij, hsmooth, hhomeo, hfut, fun x u v => ?_⟩
      rw [← hquad_eq C₂, ← hquad_eq C₁]
      exact hiso x u v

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
  refine ⟨?_, ?_, ?_⟩
  · cases M₁ with
    | mk dom met hm hl =>
      simp only [OpenMetricField.toNullConeField4D, NullConeField4D.toOpenMetricField,
        bilinCLMToMatrix_matrixToBilinCLM]
  · cases N with
    | mk dom ho form hs hl =>
      simp only [NullConeField4D.toOpenMetricField, OpenMetricField.toNullConeField4D,
        matrixToBilinCLM_bilinCLMToMatrix]
  · let N₁ := M₁.toNullConeField4D
    let N₂ := M₂.toNullConeField4D
    have hf' : ContDiffOn ℝ ((∞ : WithTop ℕ∞) + 1) f M₁.domain := by
      simpa using hf
    have hs₂ : ∀ y ∈ M₂.domain, ∀ v w : Coordinates, N₂.form y v w = N₂.form y w v :=
      fun y hy => (NullCone.isLorentz_iff.1 (N₂.isLorentz y hy)).1
    have hnull' : ∀ x ∈ M₁.domain, ∀ v : Coordinates,
        N₁.form x v v = 0 → N₂.form (f x) (fderiv ℝ f x v) (fderiv ℝ f x v) = 0 := by
      intro x hx v hv
      change matrixToBilinCLM (M₂.metric (f x)) (fderiv ℝ f x v) (fderiv ℝ f x v) = 0
      rw [matrixToBilinCLM_apply]
      apply hnull x hx v
      rw [← matrixToBilinCLM_apply]
      exact hv
    obtain ⟨Ω, hΩ_smooth, hΩ_eq, hΩ_neg, hΩ_uniq⟩ :=
      NullCone.exists_conformal_factor M₁.isMetric.isOpen hmaps hf' N₁.smooth N₂.smooth
        N₁.isLorentz hs₂ hnull'
    have hΩ_quad : ∀ x ∈ M₁.domain, ∀ v w : Coordinates,
        quad (M₂.metric (f x)) (fderiv ℝ f x v) (fderiv ℝ f x w) =
          Ω x * quad (M₁.metric x) v w := by
      intro x hx v w
      rw [← matrixToBilinCLM_apply, ← matrixToBilinCLM_apply]
      exact hΩ_eq x hx v w
    refine ⟨Ω, hΩ_smooth, hΩ_quad, ?_, ?_, ?_⟩
    · intro x hx t ht
      rw [← matrixToBilinCLM_apply] at ht ⊢
      exact hΩ_neg x hx t ht
    · intro Ω' hΩ'
      refine hΩ_uniq Ω' fun x hx v w => ?_
      change matrixToBilinCLM (M₂.metric (f x)) (fderiv ℝ f x v) (fderiv ℝ f x w) =
        Ω' x * matrixToBilinCLM (M₁.metric x) v w
      rw [matrixToBilinCLM_apply, matrixToBilinCLM_apply]
      exact hΩ' x hx v w
    · intro x hx hdet
      let std : Module.Basis (Fin 4) ℝ Coordinates := Pi.basisFun ℝ (Fin 4)
      let M := LinearMap.toMatrix std std (fderiv ℝ f x).toLinearMap
      have hMdet : M.det ≠ 0 := by
        rwa [LinearMap.det_toMatrix std]
      have hMinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.2 hMdet)
      have hinj : Function.Injective (fderiv ℝ f x).toLinearMap := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro v hv
        have hMv : M *ᵥ v = 0 := by
          simp [std, M, LinearMap.mem_ker.1 hv]
        have h1 := congrArg (M⁻¹ *ᵥ ·) hMv
        rw [Matrix.mulVec_mulVec, hMinv, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
        exact h1
      let e : Coordinates ≃ₗ[ℝ] Coordinates :=
        LinearEquiv.ofBijective (fderiv ℝ f x).toLinearMap
          ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
      let A : Coordinates ≃L[ℝ] Coordinates := e.toContinuousLinearEquiv
      exact NullCone.conformal_factor_pos_of_finrank (by simp)
        (N₁.isLorentz x hx) (N₂.isLorentz (f x) (hmaps hx)) A (fun v w => hΩ_eq x hx v w)

theorem openMetricField_toJacobsonData_pointwise_proportional_and_lossiness
    {M : OpenMetricField} {T : Coordinates → Matrix (Fin 4) (Fin 4) ℝ}
    {x : Coordinates} (hx : x ∈ M.domain)
    {P : Matrix (Fin 4) (Fin 4) ℝ} (hPg : Pᵀ * M.metric x * P = eta)
    (hTsym : (T x)ᵀ = T x) {G : ℝ} (hG : 0 < G) :
    (Jacobson.ClausiusOnAllHorizons (M.toJacobsonData T x hx P hTsym G hG) ↔
      ∀ k : Coordinates, quad (M.metric x) k k = 0 →
        quad (ricciMatrix M.metric x) k k = 8 * Real.pi * G * quad (T x) k k) ∧
    (Jacobson.ClausiusOnAllHorizons (M.toJacobsonData T x hx P hTsym G hG) →
      ∃ f : ℝ, ricciMatrix M.metric x = (8 * Real.pi * G) • T x + f • M.metric x) ∧
    (∃ (M₁ M₂ : OpenMetricField) (h₁ : (0 : Coordinates) ∈ M₁.domain)
        (h₂ : (0 : Coordinates) ∈ M₂.domain),
      M₁.domain = Set.univ ∧ M₂.domain = Set.univ ∧
      M₁.metric 0 = eta ∧ M₂.metric 0 = eta ∧
      M₁.toJacobsonData (fun _ => 0) 0 h₁ 1 (by simp) G hG =
        M₂.toJacobsonData (fun _ => 0) 0 h₂ 1 (by simp) G hG ∧
      M₁.metric ≠ M₂.metric ∧
      scalarCurvature M₁.metric ![1, 0, 0, 0] ≠ scalarCurvature M₂.metric ![1, 0, 0, 0]) := by
  have hP : P.det ≠ 0 := by
    intro h0
    have hdet := congrArg Matrix.det hPg
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, mul_zero] at hdet
    exact eta_isMetricOn.det_ne_zero 0 (mem_univ 0) hdet.symm
  have hiff : Jacobson.ClausiusOnAllHorizons (M.toJacobsonData T x hx P hTsym G hG) ↔
      ∀ k : Coordinates, quad (M.metric x) k k = 0 →
        quad (ricciMatrix M.metric x) k k = 8 * Real.pi * G * quad (T x) k k := by
    constructor
    · intro hC k hk
      let u : Coordinates := P⁻¹ *ᵥ k
      have hPu : P *ᵥ u = k := by
        simp [u, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.2 hP)]
      have hu_null : Jacobson.isNull u := by
        unfold Jacobson.isNull Jacobson.SymBilinForm.eval
        rw [← quad_eta, ← hPg, quad_congr, hPu]
        exact hk
      have h := hC u hu_null
      change quad (Pᵀ * ricciMatrix M.metric x * P) u u =
        8 * Real.pi * G * quad (Pᵀ * T x * P) u u at h
      rwa [quad_congr, quad_congr, hPu] at h
    · intro hnull u hu
      have hk : quad (M.metric x) (P *ᵥ u) (P *ᵥ u) = 0 := by
        rw [← quad_congr, hPg, quad_eta]
        exact hu
      change quad (Pᵀ * ricciMatrix M.metric x * P) u u =
        8 * Real.pi * G * quad (Pᵀ * T x * P) u u
      rw [quad_congr, quad_congr]
      exact hnull (P *ᵥ u) hk
  refine ⟨hiff, ?_, ?_⟩
  · intro hC
    have hnull := hiff.1 hC
    have hRsym : (ricciMatrix M.metric x)ᵀ = ricciMatrix M.metric x := by
      ext a b
      exact M.isMetric.ricci_symm hx b a
    obtain ⟨f, hf⟩ := null_quadratic_form_proportional
      (G := M.metric x) (B := ricciMatrix M.metric x - (8 * Real.pi * G) • T x)
      (by rw [Matrix.transpose_sub, Matrix.transpose_smul, hRsym, hTsym]) hP hPg
      fun k hk => by
        have hsub : quad (ricciMatrix M.metric x - (8 * Real.pi * G) • T x) k k =
            quad (ricciMatrix M.metric x) k k - 8 * Real.pi * G * quad (T x) k k := by
          simp [quad, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul]
        rw [hsub, hnull k hk, sub_self]
    refine ⟨f, ?_⟩
    rw [← hf]
    abel
  · let M₁ : OpenMetricField := minkowskiOpenMetricField
    let M₂ : OpenMetricField := cubicExpOpenMetricField
    refine ⟨M₁, M₂, mem_univ 0, mem_univ 0, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · simp [M₂, cubicExpOpenMetricField, cubicExpConformallyFlatRegion4D,
        ConformallyFlatRegion4D.toOpenMetricField]
    · have hR1 : ricciMatrix M₁.metric 0 = 0 := by
        ext a b
        exact ricci_eta a b 0
      have hR2 : ricciMatrix M₂.metric 0 = 0 := ricciMatrix_cubicExp_zero
      simp only [OpenMetricField.toJacobsonData, hR1, hR2]
    · intro hmet
      have h11 := congrFun (congrFun (congrFun hmet ![1, 0, 0, 0]) 1) 1
      change eta 1 1 = (Real.exp (2 * ((![1, 0, 0, 0] : Coordinates) 0) ^ 3) • eta) 1 1 at h11
      simp only [eta, Matrix.diagonal_apply, ↓reduceIte, Matrix.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, one_pow, mul_one] at h11
      norm_num at h11
      have hgt : (1 : ℝ) < Real.exp 2 := Real.one_lt_exp_iff.2 (by norm_num)
      linarith
    · have hS1 : scalarCurvature M₁.metric ![1, 0, 0, 0] = 0 := by
        change scalarCurvature (fun _ => eta) ![1, 0, 0, 0] = 0
        unfold scalarCurvature
        simp [ricci_eta]
      have hS2 : scalarCurvature M₂.metric ![1, 0, 0, 0] = 90 * Real.exp (-2) :=
        scalarCurvature_cubicExp_unit
      rw [hS1, hS2]
      exact (mul_pos (by norm_num) (Real.exp_pos (-2))).ne

end Statements

assert_pure_kernel OpenMetricField
assert_pure_kernel ConformallyFlatRegion4D
assert_pure_kernel NullConeField4D
assert_pure_kernel matrixToBilinCLM
assert_pure_kernel bilinCLMToMatrix
assert_pure_kernel minkowskiOpenMetricFieldOn
assert_pure_kernel minkowskiOpenMetricField
assert_pure_kernel ConformallyFlatRegion4D.toOpenMetricField
assert_pure_kernel OpenMetricField.toNullConeField4D
assert_pure_kernel NullConeField4D.toOpenMetricField
assert_pure_kernel OpenMetricField.toJacobsonData
assert_pure_kernel cubicExpConformallyFlatRegion4D
assert_pure_kernel cubicExpOpenMetricField
assert_pure_kernel cubicExpNullConeField4D

assert_no_sorry minkowskiOpenMetricField_flat_and_alexandrov_zeeman
assert_no_sorry conformallyFlatRegion_toOpenMetricField_poisson_and_chronology
assert_no_sorry openMetricField_nullCone_equiv_and_conformal_factor
assert_no_sorry openMetricField_toJacobsonData_pointwise_proportional_and_lossiness

assert_pure_kernel minkowskiOpenMetricField_flat_and_alexandrov_zeeman
assert_pure_kernel conformallyFlatRegion_toOpenMetricField_poisson_and_chronology
assert_pure_kernel openMetricField_nullCone_equiv_and_conformal_factor
assert_pure_kernel openMetricField_toJacobsonData_pointwise_proportional_and_lossiness

assert_statement_coupled minkowskiOpenMetricField_flat_and_alexandrov_zeeman
  [minkowskiOpenMetricField, CoordinateCurvature.riemann, CoordinateCurvature.ricci,
    CoordinateCurvature.scalarCurvature, EinsteinFromClausius.quad,
    EinsteinFromClausius.ClausiusOnLocalHorizons, Pregeometry.AlexandrovZeeman.Chronological,
    Pregeometry.AlexandrovZeeman.IsOrthochronousLorentz]
assert_statement_coupled conformallyFlatRegion_toOpenMetricField_poisson_and_chronology
  [ConformallyFlatRegion4D.toOpenMetricField, CurvedVolumeMetricRecovery.volDensity,
    Pregeometry.AlexandrovZeeman.CurvedChronological,
    PoissonSprinklingGeometryRecovery.unlabelledConformallyFlatPoissonLaw,
    EinsteinFromClausius.quad]
assert_statement_coupled openMetricField_nullCone_equiv_and_conformal_factor
  [OpenMetricField.toNullConeField4D, NullConeField4D.toOpenMetricField,
    EinsteinFromClausius.quad]
assert_statement_coupled openMetricField_toJacobsonData_pointwise_proportional_and_lossiness
  [OpenMetricField.toJacobsonData, Jacobson.ClausiusOnAllHorizons,
    CoordinateCurvature.ricciMatrix, CoordinateCurvature.scalarCurvature,
    EinsteinFromClausius.quad]

end PhysProof.MetricFieldAtlas
