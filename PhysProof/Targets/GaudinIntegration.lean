import PhysProof.Linter
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import PhysProof.Targets.CircularEnsemblePairCorrelation

/-! Gaudin Integration for the Circular Ensemble — Integrating angles out of Dyson's β = 2 density (a definition here, not derived from U(N)) gives determinants and the limit 1 − (sin πu/πu)². Montgomery's conjecture stays open. -/

namespace PhysProof.RiemannHypothesis.CircularEnsemble

open Finset Filter Topology MeasureTheory

theorem det_bordered_of_det_ne_zero {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin n) (Fin 1) R) (C : Matrix (Fin 1) (Fin n) R)
    (D : Matrix (Fin 1) (Fin 1) R) (h : A.det ≠ 0) :
    (Matrix.fromBlocks A B C D).det = A.det * D 0 0 - (C * A.adjugate * B) 0 0 := by
  have hm : Matrix.fromBlocks A B C D *
      Matrix.fromBlocks 1 (-(A.adjugate * B)) 0 (A.det • (1 : Matrix (Fin 1) (Fin 1) R)) =
      Matrix.fromBlocks A 0 C (A.det • D - C * A.adjugate * B) := by
    have h12 : A * -(A.adjugate * B) + B * (A.det • (1 : Matrix (Fin 1) (Fin 1) R)) = 0 := by
      rw [Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_smul, Matrix.mul_one, neg_add_cancel]
    have h22 : C * -(A.adjugate * B) + D * (A.det • (1 : Matrix (Fin 1) (Fin 1) R)) =
        A.det • D - C * A.adjugate * B := by
      rw [Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_smul, Matrix.mul_one, neg_add_eq_sub]
    rw [Matrix.fromBlocks_multiply, h12, h22, Matrix.mul_one, Matrix.mul_one, Matrix.mul_zero,
      Matrix.mul_zero, add_zero, add_zero]
  have hd := congrArg Matrix.det hm
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one,
    one_mul, Matrix.det_fin_one, Matrix.det_fin_one, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    mul_comm (Matrix.fromBlocks A B C D).det] at hd
  exact mul_left_cancel₀ h hd

theorem det_bordered {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin n) (Fin 1) ℂ)
    (C : Matrix (Fin 1) (Fin n) ℂ) (D : Matrix (Fin 1) (Fin 1) ℂ) :
    (Matrix.fromBlocks A B C D).det = A.det * D 0 0 - (C * A.adjugate * B) 0 0 := by
  let ev : Polynomial ℂ →+* ℂ := Polynomial.evalRingHom 0
  let P : Matrix (Fin n) (Fin n) (Polynomial ℂ) := (-A).charmatrix
  have hP : P.det ≠ 0 := (Matrix.charpoly_monic (-A)).ne_zero
  have hA : P.map ev = A := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [P, ev, Matrix.charmatrix_apply]
    · simp [P, ev, Matrix.charmatrix_apply, hij]
  have hB : (B.map Polynomial.C).map ev = B := by
    ext i j
    simp [ev]
  have hC : (C.map Polynomial.C).map ev = C := by
    ext i j
    simp [ev]
  have hD : (D.map Polynomial.C).map ev = D := by
    ext i j
    simp [ev]
  have h := congrArg ev (det_bordered_of_det_ne_zero P (B.map Polynomial.C) (C.map Polynomial.C)
    (D.map Polynomial.C) hP)
  have h1 : ev (P.det) = A.det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hA]
  have h2 : ev ((D.map Polynomial.C) 0 0) = D 0 0 := by simp [ev]
  have h3 : ev ((C.map Polynomial.C * P.adjugate * B.map Polynomial.C) 0 0) =
      (C * A.adjugate * B) 0 0 := by
    have hadj : P.adjugate.map ev = A.adjugate := by
      rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate, RingHom.mapMatrix_apply, hA]
    have hmap : (C.map Polynomial.C * P.adjugate * B.map Polynomial.C).map ev =
        C * A.adjugate * B := by
      rw [Matrix.map_mul, Matrix.map_mul, hadj, hB, hC]
    rw [← hmap, Matrix.map_apply]
  rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.fromBlocks_map, hA, hB, hC, hD, map_sub,
    map_mul, h1, h2, h3] at h
  exact h

section Gaudin

variable {X : Type*} [MeasurableSpace X]

structure IsGaudinKernel (μ : Measure X) (K : X → X → ℂ) (c : ℂ) : Prop where
  measurable : Measurable fun p : X × X => K p.1 p.2
  bounded : ∃ M : ℝ, ∀ x y, ‖K x y‖ ≤ M
  trace : ∫ x, K x x ∂μ = c
  reproducing : ∀ x z, ∫ y, K x y * K y z ∂μ = K x z

noncomputable def detK (K : X → X → ℂ) {n : ℕ} (x : Fin n → X) : ℂ :=
  (Matrix.of fun i j => K (x i) (x j)).det

theorem detK_snoc (K : X → X → ℂ) {n : ℕ} (x : Fin n → X) (y : X) :
    detK K (Fin.snoc x y : Fin (n + 1) → X) =
      detK K x * K y y - ∑ j, ∑ i,
        (Matrix.of fun i j => K (x i) (x j)).adjugate i j * (K (x j) y * K y (x i)) := by
  have hl : ∀ i : Fin n, (Fin.snoc x y : Fin (n + 1) → X) (finSumFinEquiv (Sum.inl i)) = x i := by
    intro i
    rw [finSumFinEquiv_apply_left]
    exact Fin.snoc_castSucc (α := fun _ => X) y x i
  have hr : ∀ i : Fin 1, (Fin.snoc x y : Fin (n + 1) → X) (finSumFinEquiv (Sum.inr i)) = y := by
    intro i
    have hi : Fin.natAdd n i = Fin.last n := by
      apply Fin.ext
      have := i.isLt
      simp only [Fin.val_natAdd, Fin.val_last]
      omega
    rw [finSumFinEquiv_apply_right, hi]
    exact Fin.snoc_last (α := fun _ => X) y x
  have hblock : (Matrix.of fun i j => K ((Fin.snoc x y : Fin (n + 1) → X) i)
        ((Fin.snoc x y : Fin (n + 1) → X) j)).submatrix
          (finSumFinEquiv : Fin n ⊕ Fin 1 ≃ Fin (n + 1))
          (finSumFinEquiv : Fin n ⊕ Fin 1 ≃ Fin (n + 1)) =
      Matrix.fromBlocks (Matrix.of fun i j => K (x i) (x j)) (Matrix.of fun i _ => K (x i) y)
        (Matrix.of fun _ j => K y (x j)) (Matrix.of fun _ _ => K y y) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [Matrix.submatrix_apply, Matrix.of_apply, hl, hr, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
  rw [detK, ← Matrix.det_submatrix_equiv_self (finSumFinEquiv : Fin n ⊕ Fin 1 ≃ Fin (n + 1)),
    hblock, det_bordered, detK]
  simp only [Matrix.of_apply]
  congr 1
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.of_apply]
  ring

theorem measurable_detK {K : X → X → ℂ} (hK : Measurable fun p : X × X => K p.1 p.2) (n : ℕ) :
    Measurable fun x : Fin n → X => detK K x := by
  have he : ∀ i j : Fin n, Measurable fun x : Fin n → X => K (x i) (x j) := by
    intro i j
    have hp : Measurable fun x : Fin n → X => (x i, x j) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    exact hK.comp hp
  simp only [detK, Matrix.det_apply', Matrix.of_apply]
  exact Finset.measurable_fun_sum _ fun σ _ =>
    (Finset.measurable_fun_prod _ fun i _ => he (σ i) i).const_mul _

theorem norm_detK_le {K : X → X → ℂ} {M : ℝ} (hM : ∀ x y, ‖K x y‖ ≤ M) {n : ℕ}
    (x : Fin n → X) : ‖detK K x‖ ≤ (Nat.factorial n : ℝ) * M ^ n := by
  rw [detK, Matrix.det_apply']
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
      ‖((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∏ i, (Matrix.of fun i j => K (x i) (x j)) (σ i) i‖ ≤ M ^ n := by
    intro σ _
    have hs : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [norm_mul, hs, one_mul, norm_prod]
    calc ∏ i, ‖(Matrix.of fun i j => K (x i) (x j)) (σ i) i‖
        ≤ ∏ _i : Fin n, M :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => hM (x (σ i)) (x i)
      _ = M ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

variable {μ : Measure X} [IsFiniteMeasure μ] {K : X → X → ℂ} {c : ℂ}

theorem gaudin_step (hK : IsGaudinKernel μ K c) {n : ℕ} (x : Fin n → X) :
    ∫ y, detK K (Fin.snoc x y : Fin (n + 1) → X) ∂μ = (c - n) * detK K x := by
  obtain ⟨M, hM⟩ := hK.bounded
  have hdiag : Integrable (fun y => K y y) μ :=
    Integrable.of_bound
      (hK.measurable.comp (measurable_id.prodMk measurable_id)).aestronglyMeasurable M
      (Eventually.of_forall fun y => hM y y)
  have hoff : ∀ i j : Fin n, Integrable (fun y => K (x j) y * K y (x i)) μ := by
    intro i j
    have m1 : Measurable fun y => K (x j) y :=
      hK.measurable.comp (measurable_const.prodMk measurable_id)
    have m2 : Measurable fun y => K y (x i) :=
      hK.measurable.comp (measurable_id.prodMk measurable_const)
    refine Integrable.of_bound (m1.mul m2).aestronglyMeasurable (M * M)
      (Eventually.of_forall fun y => ?_)
    rw [norm_mul]
    exact mul_le_mul (hM _ _) (hM _ _) (norm_nonneg _) ((norm_nonneg _).trans (hM y y))
  have h1 : Integrable (fun y => detK K x * K y y) μ := hdiag.const_mul _
  have h2 : ∀ i j : Fin n, Integrable (fun y =>
      (Matrix.of fun i j => K (x i) (x j)).adjugate i j * (K (x j) y * K y (x i))) μ :=
    fun i j => (hoff i j).const_mul _
  have h3 : ∀ j : Fin n, Integrable (fun y => ∑ i,
      (Matrix.of fun i j => K (x i) (x j)).adjugate i j * (K (x j) y * K y (x i))) μ :=
    fun j => integrable_finsetSum _ fun i _ => h2 i j
  have h4 : Integrable (fun y => ∑ j, ∑ i,
      (Matrix.of fun i j => K (x i) (x j)).adjugate i j * (K (x j) y * K y (x i))) μ :=
    integrable_finsetSum _ fun j _ => h3 j
  simp only [detK_snoc]
  rw [integral_sub h1 h4, integral_const_mul, hK.trace, integral_finsetSum _ fun j _ => h3 j]
  have hsum : ∀ j : Fin n, (∫ y, ∑ i, (Matrix.of fun i j => K (x i) (x j)).adjugate i j *
      (K (x j) y * K y (x i)) ∂μ) = detK K x := by
    intro j
    rw [integral_finsetSum _ fun i _ => h2 i j]
    simp only [integral_const_mul, hK.reproducing]
    rw [detK, Matrix.det_eq_sum_mul_adjugate_row (Matrix.of fun i j => K (x i) (x j)) j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.of_apply, mul_comm]
  simp only [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem integral_pi_snoc {m : ℕ} (F : (Fin (m + 1) → X) → ℂ)
    (hF : Integrable F (Measure.pi fun _ : Fin (m + 1) => μ)) :
    ∫ y, F y ∂(Measure.pi fun _ : Fin (m + 1) => μ) =
      ∫ y, ∫ t, F (Fin.snoc y t : Fin (m + 1) → X) ∂μ ∂(Measure.pi fun _ : Fin m => μ) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => X) (Fin.last m)).symm
  have he : MeasurePreserving e (μ.prod (Measure.pi fun _ : Fin m => μ))
      (Measure.pi fun _ : Fin (m + 1) => μ) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) (Fin.last m)).symm _
  have hsnoc : ∀ (t : X) (y : Fin m → X), e (t, y) = (Fin.snoc y t : Fin (m + 1) → X) :=
    fun t y => Fin.insertNth_last' t y
  have hi : Integrable (fun p : X × (Fin m → X) => F (e p))
      (μ.prod (Measure.pi fun _ : Fin m => μ)) :=
    (he.integrable_comp_emb e.measurableEmbedding).2 hF
  rw [← he.integral_comp' F, integral_prod_symm _ hi]
  simp only [hsnoc]

theorem integrable_detK_append (hK : IsGaudinKernel μ K c) {n : ℕ} (x : Fin n → X) (m : ℕ) :
    Integrable (fun y : Fin m → X => detK K (Fin.append x y))
      (Measure.pi fun _ : Fin m => μ) := by
  obtain ⟨M, hM⟩ := hK.bounded
  have happ : Measurable fun y : Fin m → X => Fin.append x y := by
    refine measurable_pi_iff.mpr fun i => ?_
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left]
      exact measurable_const
    · simp only [Fin.append_right]
      exact measurable_pi_apply i
  exact Integrable.of_bound ((measurable_detK hK.measurable (n + m)).comp happ).aestronglyMeasurable
    ((Nat.factorial (n + m) : ℝ) * M ^ (n + m)) (Eventually.of_forall fun y => norm_detK_le hM _)

theorem gaudin_integration (hK : IsGaudinKernel μ K c) {n : ℕ} (x : Fin n → X) (m : ℕ) :
    ∫ y : Fin m → X, detK K (Fin.append x y) ∂(Measure.pi fun _ : Fin m => μ) =
      (∏ j ∈ range m, (c - ((n + j : ℕ) : ℂ))) * detK K x := by
  induction m with
  | zero =>
    have h : ∀ y : Fin 0 → X, detK K (Fin.append x y) = detK K x := by
      intro y
      exact congrArg (fun z : Fin n → X => detK K z) ((Fin.append_right_nil x y rfl).trans rfl)
    simp only [h, Finset.range_zero, Finset.prod_empty, one_mul]
    rw [Measure.pi_of_empty (fun _ : Fin 0 => μ) Fin.elim0, integral_const]
    simp
  | succ m ih =>
    have hs : ∀ (y : Fin m → X) (t : X),
        detK K (Fin.append x (Fin.snoc y t : Fin (m + 1) → X)) =
          detK K (Fin.snoc (Fin.append x y) t : Fin (n + m + 1) → X) := fun y t =>
      congrArg (fun z : Fin (n + m + 1) → X => detK K z) (Fin.append_snoc x y t)
    rw [integral_pi_snoc _ (integrable_detK_append hK x (m + 1))]
    simp only [hs, gaudin_step hK]
    rw [integral_const_mul, ih, Finset.prod_range_succ]
    ring

theorem gaudin_total (hK : IsGaudinKernel μ K c) (m : ℕ) :
    ∫ y : Fin m → X, detK K y ∂(Measure.pi fun _ : Fin m => μ) =
      ∏ j ∈ range m, (c - (j : ℂ)) := by
  obtain ⟨M, hM⟩ := hK.bounded
  induction m with
  | zero =>
    have h : ∀ y : Fin 0 → X, detK K y = 1 := fun y => Matrix.det_fin_zero
    simp only [h, Finset.range_zero, Finset.prod_empty]
    rw [Measure.pi_of_empty (fun _ : Fin 0 => μ) Fin.elim0, integral_const]
    simp
  | succ m ih =>
    have hint : Integrable (fun y : Fin (m + 1) → X => detK K y)
        (Measure.pi fun _ : Fin (m + 1) => μ) :=
      Integrable.of_bound (measurable_detK hK.measurable (m + 1)).aestronglyMeasurable
        ((Nat.factorial (m + 1) : ℝ) * M ^ (m + 1))
        (Eventually.of_forall fun y => norm_detK_le hM y)
    rw [integral_pi_snoc _ hint]
    simp only [gaudin_step hK]
    rw [integral_const_mul, ih, Finset.prod_range_succ, mul_comm]

end Gaudin

noncomputable def angleMeasure : Measure ℝ :=
  (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Ioc 0 (2 * Real.pi))

scoped instance isProbabilityMeasure_angleMeasure : IsProbabilityMeasure angleMeasure := by
  refine ⟨?_⟩
  have h0 : ENNReal.ofReal (2 * Real.pi) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  rw [angleMeasure, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
    smul_eq_mul]
  exact ENNReal.inv_mul_cancel h0 ENNReal.ofReal_ne_top

theorem integral_angleMeasure (f : ℝ → ℂ) :
    ∫ y, f y ∂angleMeasure =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ y in (0 : ℝ)..(2 * Real.pi), f y := by
  have hpos : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  rw [angleMeasure, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hpos,
    intervalIntegral.integral_of_le hpos, Complex.real_smul, Complex.ofReal_inv]

theorem dysonKernel_isGaudinKernel (N : ℕ) :
    IsGaudinKernel angleMeasure (dysonKernel N) (N : ℂ) where
  measurable := (continuous_dysonKernel N).measurable
  bounded := ⟨N, norm_dysonKernel_le N⟩
  trace := by
    simp only [dysonKernel_self]
    rw [integral_const, probReal_univ, one_smul]
  reproducing x z := by
    rw [integral_angleMeasure, dysonKernel_reproducing]

noncomputable def cueDensity (N : ℕ) (θ : Fin N → ℝ) : ℝ :=
  dysonWeight N θ / (Nat.factorial N : ℝ)

theorem cueDensity_nonneg (N : ℕ) (θ : Fin N → ℝ) : 0 ≤ cueDensity N θ :=
  div_nonneg (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => sq_nonneg _)
    (Nat.cast_nonneg _)

theorem cueDensity_eq_detK (N : ℕ) (θ : Fin N → ℝ) :
    ((cueDensity N θ : ℝ) : ℂ) = (Nat.factorial N : ℂ)⁻¹ * detK (dysonKernel N) θ := by
  rw [cueDensity, Complex.ofReal_div, dysonWeight_eq_det_kernelMatrix, Complex.ofReal_natCast,
    div_eq_inv_mul]
  rfl

theorem prod_range_cast_sub (m : ℕ) :
    ∏ j ∈ range m, ((m : ℂ) - (j : ℂ)) = (Nat.factorial m : ℂ) := by
  rw [Finset.prod_range_natCast_sub, ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_self]

theorem integral_cueDensity (N : ℕ) :
    ∫ θ, cueDensity N θ ∂(Measure.pi fun _ : Fin N => angleMeasure) = 1 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp only [cueDensity_eq_detK]
  rw [integral_const_mul, gaudin_total (dysonKernel_isGaudinKernel N) N, prod_range_cast_sub,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)), Complex.ofReal_one]

noncomputable def cueCorrelation (n m : ℕ) (x : Fin n → ℝ) : ℝ :=
  (Nat.factorial (n + m) : ℝ) / (Nat.factorial m : ℝ) *
    ∫ y, cueDensity (n + m) (Fin.append x y) ∂(Measure.pi fun _ : Fin m => angleMeasure)

theorem cueCorrelation_eq_det (n m : ℕ) (x : Fin n → ℝ) :
    ((cueCorrelation n m x : ℝ) : ℂ) = (kernelMatrix (n + m) x).det := by
  have hprod : ∏ j ∈ range m, (((n + m : ℕ) : ℂ) - ((n + j : ℕ) : ℂ)) =
      (Nat.factorial m : ℂ) := by
    rw [← prod_range_cast_sub m]
    refine Finset.prod_congr rfl fun j _ => ?_
    push_cast
    ring
  have hf1 : (Nat.factorial (n + m) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : (Nat.factorial m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [cueCorrelation, Complex.ofReal_mul, ← integral_complex_ofReal]
  simp only [cueDensity_eq_detK]
  rw [integral_const_mul, gaudin_integration (dysonKernel_isGaudinKernel (n + m)) x m, hprod,
    Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast]
  change _ = detK (dysonKernel (n + m)) x
  field_simp

theorem cueCorrelation_two (m : ℕ) (x y : ℝ) :
    cueCorrelation 2 m ![x, y] = determinantalTwoPoint (2 + m) x y := by
  have h := congrArg Complex.re (cueCorrelation_eq_det 2 m ![x, y])
  rw [Complex.ofReal_re] at h
  exact h

theorem cueCorrelation_two_eq_sin (m : ℕ) (x y : ℝ) (h : Real.sin ((x - y) / 2) ≠ 0) :
    cueCorrelation 2 m ![x, y] =
      ((2 + m : ℕ) : ℝ) ^ 2 -
        (Real.sin (((2 + m : ℕ) : ℝ) * (x - y) / 2) / Real.sin ((x - y) / 2)) ^ 2 := by
  rw [cueCorrelation_two, determinantalTwoPoint_eq_sin _ _ _ h]

theorem cue_pairCorrelation_limit (x u : ℝ) (hu : u ≠ 0) :
    Tendsto (fun m : ℕ =>
        cueCorrelation 2 m ![x + 2 * Real.pi * u / ((2 + m : ℕ) : ℝ), x] /
          ((2 + m : ℕ) : ℝ) ^ 2)
      atTop (𝓝 (1 - (Real.sin (Real.pi * u) / (Real.pi * u)) ^ 2)) := by
  simp only [cueCorrelation_two]
  have hshift : Tendsto (fun m : ℕ => 2 + m) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_add_left m 2) tendsto_id
  exact (circularEnsemble_pairCorrelation_limit x u hu).comp hshift

theorem cueCorrelation_two_coincident (m : ℕ) (x : ℝ) : cueCorrelation 2 m ![x, x] = 0 := by
  rw [cueCorrelation_two, determinantalTwoPoint_self]

assert_no_sorry gaudin_step
assert_no_sorry gaudin_integration
assert_no_sorry gaudin_total
assert_no_sorry integral_cueDensity
assert_no_sorry cueCorrelation_eq_det
assert_no_sorry cueCorrelation_two_eq_sin
assert_no_sorry cue_pairCorrelation_limit
assert_pure_kernel gaudin_step
assert_pure_kernel gaudin_integration
assert_pure_kernel gaudin_total
assert_pure_kernel integral_cueDensity
assert_pure_kernel cueCorrelation_eq_det
assert_pure_kernel cueCorrelation_two_eq_sin
assert_pure_kernel cue_pairCorrelation_limit

end PhysProof.RiemannHypothesis.CircularEnsemble
