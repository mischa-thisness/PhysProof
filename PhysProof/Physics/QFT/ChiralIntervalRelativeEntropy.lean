import PhysProof.Physics.QFT.ChiralCurrentHalfLine
import PhysProof.Physics.QFT.FreeField.RelativeEntropyContinuity
import PhysProof.Physics.QFT.FreeField.RelativeEntropyMonotonicity
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! Chiral Interval Araki Relative Entropy — Exact 2π ∫ ((R²-x²)/(2R)) T(x) dx formula on bounded intervals via Cayley transport; restricted to 1D chiral massless free U(1) coherent waves, not general normal states. -/

namespace PhysProof.Physics.QFT.ChiralIntervalRelativeEntropy

open Filter MeasureTheory Set Topology FourierTransform ProbabilityTheory
open PhysProof.BoseFockSpace PhysProof.FockAntiunitary
open PhysProof.ModularTheory.BoundedRecovery
open PhysProof.Analysis.ModularTheory.ArakiRelativeEntropy
open PhysProof.Analysis.ModularTheory.BorelSpectralBridge
open PhysProof.Physics.QFT.FreeField.CoherentStatesWeyl
open PhysProof.Physics.QFT.FreeField.RelativeEntropyContinuity
open PhysProof.Physics.QFT.Axioms.ModularRelativeEntropy
open PhysProof.Physics.QFT.ChiralCurrentHalfLine
open scoped BigOperators Matrix ComplexConjugate NNReal ENNReal

noncomputable section

section IntervalGeometryAndRelativeData

def cayleySL2R (R : ℝ) (hR : 0 < R) : SL2R :=
  ⟨!![Real.sqrt (R / 2), -Real.sqrt (R / 2);
      1 / Real.sqrt (2 * R), 1 / Real.sqrt (2 * R)], by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hsq : Real.sqrt (2 * R) = 2 * Real.sqrt (R / 2) := by
      have h1 : 2 * R = 4 * (R / 2) := by ring
      rw [h1, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num
    have hspos : 0 < Real.sqrt (R / 2) := Real.sqrt_pos.mpr (by positivity)
    rw [hsq]
    field_simp [hspos.ne']
    ring⟩

def intervalModularSL2R (R : ℝ) (hR : 0 < R) (s : ℝ) : SL2R :=
  ⟨!![Real.cosh (s / 2), R * Real.sinh (s / 2);
      R⁻¹ * Real.sinh (s / 2), Real.cosh (s / 2)], by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hmul : R * Real.sinh (s / 2) * (R⁻¹ * Real.sinh (s / 2)) = Real.sinh (s / 2) ^ 2 := by
      field_simp [hR.ne']
    rw [hmul, ← sq, Real.cosh_sq_sub_sinh_sq]⟩

def intervalCayleyFockEquiv (R : ℝ) (hR : 0 < R) :
    ChiralFockSpace ≃ₗᵢ[ℂ] ChiralFockSpace :=
  chiralMobiusFockEquiv (cayleySL2R R hR)

def intervalModularEnergy (R : ℝ) (f : ChiralTestFn) : ℝ :=
  2 * Real.pi * ∫ x in Ioo (-R) R, ((R ^ 2 - x ^ 2) / (2 * R)) * chiralEnergyDensity f x

def boundedIntervalModularEnergy (a b : ℝ) (f : ChiralTestFn) : ℝ :=
  2 * Real.pi * ∫ x in Ioo a b, ((b - x) * (x - a) / (b - a)) * chiralEnergyDensity f x

def intervalCutRelativeData (R : ℝ) (hR : 0 < R) (f : ChiralTestFn) :
    RelativeCyclicSeparatingData ChiralFockSpace :=
  chiralRegionVacuumRelativeData (Ioo (-R) R) isOpen_Ioo ⟨0, show -R < 0 by linarith, hR⟩
    ⟨Ioi R, isOpen_Ioi, ⟨R + 1, show R < R + 1 by linarith⟩,
      Set.disjoint_left.mpr fun _ ⟨_, hlt⟩ hgt => lt_asymm hlt hgt⟩ f

def intervalPairRelativeData (R : ℝ) (hR : 0 < R) (f g : ChiralTestFn) :
    RelativeCyclicSeparatingData ChiralFockSpace :=
  chiralRegionPairRelativeData (Ioo (-R) R) isOpen_Ioo ⟨0, show -R < 0 by linarith, hR⟩
    ⟨Ioi R, isOpen_Ioi, ⟨R + 1, show R < R + 1 by linarith⟩,
      Set.disjoint_left.mpr fun _ ⟨_, hlt⟩ hgt => lt_asymm hlt hgt⟩ f g

def boundedIntervalCutRelativeData (a b : ℝ) (hab : a < b) (f : ChiralTestFn) :
    RelativeCyclicSeparatingData ChiralFockSpace :=
  chiralRegionVacuumRelativeData (Ioo a b) isOpen_Ioo
    ⟨(a + b) / 2, show a < (a + b) / 2 by linarith, show (a + b) / 2 < b by linarith⟩
    ⟨Ioi b, isOpen_Ioi, ⟨b + 1, show b < b + 1 by linarith⟩,
      Set.disjoint_left.mpr fun _ ⟨_, hlt⟩ hgt => lt_asymm hlt hgt⟩ f

end IntervalGeometryAndRelativeData

section PrivateIntervalHelpers

private theorem cayley_denom_ne_zero (R : ℝ) (hR : 0 < R) {y : ℝ} (hy : y ≠ -1) :
    (cayleySL2R R hR).val 1 0 * y + (cayleySL2R R hR).val 1 1 ≠ 0 := by
  change (1 / Real.sqrt (2 * R)) * y + (1 / Real.sqrt (2 * R)) ≠ 0
  have hsq : Real.sqrt (2 * R) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hy1 : y + 1 ≠ 0 := by intro h; exact hy (by linarith)
  have heq : (1 / Real.sqrt (2 * R)) * y + (1 / Real.sqrt (2 * R)) =
      (y + 1) / Real.sqrt (2 * R) := by ring
  rw [heq]
  exact div_ne_zero hy1 hsq

private theorem mobiusReal_cayleySL2R (R : ℝ) (hR : 0 < R) {y : ℝ} (hy : y + 1 ≠ 0) :
    mobiusReal (cayleySL2R R hR) y = R * (y - 1) / (y + 1) := by
  unfold mobiusReal cayleySL2R
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hsqrt2 : Real.sqrt (2 * R) = 2 * Real.sqrt (R / 2) := by
    have h1 : 2 * R = 4 * (R / 2) := by ring
    rw [h1, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
  rw [hsqrt2]
  have hspos : 0 < Real.sqrt (R / 2) := Real.sqrt_pos.mpr (by positivity)
  have hsq : Real.sqrt (R / 2) ^ 2 = R / 2 := Real.sq_sqrt (by positivity)
  field_simp [hspos.ne', hy]
  rw [hsq]; ring

private theorem cayley_maps_Iio_diff_neg_one (R : ℝ) (hR : 0 < R) :
    mobiusReal (cayleySL2R R hR) '' (Iio (0 : ℝ) \ {-1}) = Iio (-R) ∪ Ioi R := by
  ext x
  simp only [Set.mem_image, Set.mem_diff, Set.mem_Iio, Set.mem_singleton_iff,
    Set.mem_union, Set.mem_Ioi]
  constructor
  · rintro ⟨y, ⟨hy0, hy1⟩, rfl⟩
    rw [mobiusReal_cayleySL2R R hR (by intro h; exact hy1 (by linarith))]
    rcases lt_or_gt_of_ne hy1 with hlt | hgt
    · right
      have hden : y + 1 < 0 := by linarith
      rw [lt_div_iff_of_neg hden]
      nlinarith
    · left
      have hden : 0 < y + 1 := by linarith
      rw [div_lt_iff₀ hden]
      nlinarith
  · intro hx
    have hRx : R - x ≠ 0 := by
      rcases hx with hlt | hgt <;> linarith
    refine ⟨(R + x) / (R - x), ⟨?_, ?_⟩, ?_⟩
    · rcases hx with hlt | hgt
      · exact div_neg_of_neg_of_pos (by linarith) (by linarith)
      · exact div_neg_of_pos_of_neg (by linarith) (by linarith)
    · intro heq
      have h1 : R + x = -(R - x) := by
        have := (div_eq_iff hRx).mp heq; linarith
      linarith
    · have hy1 : (R + x) / (R - x) + 1 ≠ 0 := by
        intro heq
        have h1 : R + x = -(R - x) := by
          have h2 : (R + x) / (R - x) = -1 := by linarith
          have := (div_eq_iff hRx).mp h2; linarith
        linarith
      rw [mobiusReal_cayleySL2R R hR hy1]
      have hsum : (R + x) / (R - x) + 1 = 2 * R / (R - x) := by field_simp [hRx]; ring
      have hsub : (R + x) / (R - x) - 1 = 2 * x / (R - x) := by field_simp [hRx]; ring
      rw [hsum, hsub]
      field_simp [hRx, hR.ne']

private theorem dense_span_expVec_chiral :
    Dense ((Submodule.span ℂ (Set.range (expVec (h := ChiralOneParticleSpace))) :
      Submodule ℂ ChiralFockSpace) : Set ChiralFockSpace) := by
  let C : Submodule ℂ ChiralFockSpace :=
    (Submodule.span ℂ (Set.range (expVec (h := ChiralOneParticleSpace)))).topologicalClosure
  let InvAlg : StarSubalgebra ℂ (ChiralFockSpace →L[ℂ] ChiralFockSpace) :=
    { carrier := {A | (∀ x ∈ C, A x ∈ C) ∧ (∀ x ∈ C, (star A) x ∈ C)}
      mul_mem' := fun {a b} ha hb =>
        ⟨fun x hx => ha.1 _ (hb.1 x hx), fun x hx => by
          rw [star_mul]; exact hb.2 _ (ha.2 x hx)⟩
      one_mem' := ⟨fun _ hx => hx, fun _ hx => by rw [star_one]; exact hx⟩
      add_mem' := fun {a b} ha hb =>
        ⟨fun x hx => C.add_mem (ha.1 x hx) (hb.1 x hx),
         fun x hx => by rw [star_add]; exact C.add_mem (ha.2 x hx) (hb.2 x hx)⟩
      zero_mem' := ⟨fun _ _ => C.zero_mem, fun _ _ => by rw [star_zero]; exact C.zero_mem⟩
      algebraMap_mem' := fun c =>
        ⟨fun x hx => C.smul_mem c hx, fun x hx => by
          rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one]
          exact C.smul_mem (star c) hx⟩
      star_mem' := fun {a} ha => ⟨ha.2, by simpa only [star_star] using ha.1⟩ }
  have hInv_cl : IsClosed (InvAlg : Set (ChiralFockSpace →L[ℂ] ChiralFockSpace)) := by
    have h1 : IsClosed {A : ChiralFockSpace →L[ℂ] ChiralFockSpace | ∀ x ∈ C, A x ∈ C} := by
      have heq : {A : ChiralFockSpace →L[ℂ] ChiralFockSpace | ∀ x ∈ C, A x ∈ C} =
          ⋂ x : C, {A : ChiralFockSpace →L[ℂ] ChiralFockSpace | A x.val ∈ (C : Set _)} := by
        ext A; simp
      rw [heq]
      refine isClosed_iInter fun x => isClosed_closure.preimage
        (ContinuousLinearMap.apply ℂ ChiralFockSpace x.val).continuous
    exact h1.inter (h1.preimage continuous_star)
  have hgen_inv (f : ChiralOneParticleSpace) (t : ℝ) (x : ChiralFockSpace) (hx : x ∈ C) :
      ((segalUnitaryGroup f).U t).toClm x ∈ C := by
    have hcl : IsClosed {z : ChiralFockSpace | ((segalUnitaryGroup f).U t).toClm z ∈ (C : Set _)} :=
      isClosed_closure.preimage ((segalUnitaryGroup f).U t).toClm.continuous
    refine closure_minimal ?_ hcl hx
    intro z hz
    induction hz using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, rfl⟩ := hy
      change ((segalUnitaryGroup f).U t).toClm (expVec w) ∈ C
      rw [segalUnitaryGroup_expVec]
      exact C.smul_mem _ (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_, rfl⟩))
    | zero => change ((segalUnitaryGroup f).U t).toClm 0 ∈ C; rw [map_zero]; exact C.zero_mem
    | add a b _ _ iha ihb =>
      change ((segalUnitaryGroup f).U t).toClm (a + b) ∈ C; rw [map_add]; exact C.add_mem iha ihb
    | smul c a _ ih =>
      change ((segalUnitaryGroup f).U t).toClm (c • a) ∈ C; rw [map_smul]; exact C.smul_mem c ih
  have hsub : segalLocalAlgebra (Set.univ : Set ChiralOneParticleSpace) ≤ InvAlg := by
    refine StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le ?_) hInv_cl
    rintro _ ⟨f, _, t, rfl⟩
    refine ⟨hgen_inv f t, fun x hx => ?_⟩
    rw [segalUnitaryGroup_star]
    exact hgen_inv f (-t) x hx
  have hd := segalLocalAlgebra_denseRange_vacuum (Set.univ : Set ChiralOneParticleSpace) (by simp)
  have horb : PhysProof.VacuumAlgebraCyclicity.closedOrbit
      (segalLocalAlgebra (Set.univ : Set ChiralOneParticleSpace))
      (vacuum ChiralOneParticleSpace) ≤ C := by
    refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _)
    rintro _ ⟨A, rfl⟩
    exact (hsub A.property).1 (vacuum ChiralOneParticleSpace)
      (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨0, expVec_zero⟩))
  rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff]
  intro x _
  exact horb (hd x)

private theorem secondQuantizationEquiv_mul_generic {h : Type*} [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] [CompleteSpace h]
    (hdense : Dense ((Submodule.span ℂ (Set.range (expVec (h := h))) :
      Submodule ℂ (BoseFockSpace h)) : Set (BoseFockSpace h)))
    (T₁ T₂ T₁₂ : h ≃ₗᵢ[ℂ] h) (hT : ∀ v : h, T₁₂ v = T₁ (T₂ v)) (Ψ : BoseFockSpace h) :
    secondQuantizationEquiv T₁₂ Ψ = secondQuantizationEquiv T₁ (secondQuantizationEquiv T₂ Ψ) := by
  refine hdense.induction ?_
    (isClosed_eq (secondQuantizationEquiv T₁₂).continuous
      ((secondQuantizationEquiv T₁).continuous.comp (secondQuantizationEquiv T₂).continuous)) Ψ
  intro z hz
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, rfl⟩ := hy
    rw [secondQuantizationEquiv_apply, secondQuantizationEquiv_apply,
      secondQuantizationEquiv_apply, secondQuantization_expVec, secondQuantization_expVec,
      secondQuantization_expVec]
    exact congrArg expVec (hT w)
  | zero => simp
  | add a b _ _ iha ihb => rw [map_add, map_add, map_add, iha, ihb]
  | smul c a _ ih => rw [map_smul, map_smul, map_smul, ih]

private theorem chiralMobiusFockEquiv_mul (M₁ M₂ : SL2R) (x : ChiralFockSpace) :
    chiralMobiusFockEquiv (M₁ * M₂) x =
      chiralMobiusFockEquiv M₁ (chiralMobiusFockEquiv M₂ x) :=
  secondQuantizationEquiv_mul_generic dense_span_expVec_chiral
    (chiralMobiusOneParticle M₁) (chiralMobiusOneParticle M₂) (chiralMobiusOneParticle (M₁ * M₂))
    (chiralMobiusOneParticle_mul M₁ M₂) x

private theorem chiralMobiusFockEquiv_one (x : ChiralFockSpace) :
    chiralMobiusFockEquiv (1 : SL2R) x = x := by
  refine dense_span_expVec_chiral.induction ?_
    (isClosed_eq (chiralMobiusFockEquiv (1 : SL2R)).continuous continuous_id) x
  intro z hz
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, rfl⟩ := hy
    unfold chiralMobiusFockEquiv
    change secondQuantization ChiralOneParticleSpace
        (chiralMobiusOneParticle (1 : SL2R)).toLinearIsometry (expVec w) = expVec w
    rw [secondQuantization_expVec]
    congr 1
    exact chiralMobiusOneParticle_one w
  | zero => simp
  | add a b _ _ iha ihb => rw [map_add, iha, ihb]
  | smul c a _ ih => rw [map_smul, ih]

private theorem chiralMobiusFockEquiv_symm_eq_inv (M : SL2R) (x : ChiralFockSpace) :
    (chiralMobiusFockEquiv M).symm x = chiralMobiusFockEquiv M⁻¹ x := by
  apply (chiralMobiusFockEquiv M).injective
  rw [(chiralMobiusFockEquiv M).apply_symm_apply, ← chiralMobiusFockEquiv_mul, mul_inv_cancel,
    chiralMobiusFockEquiv_one]

private def conjRealSpectralCalculus {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (V : H ≃ₗᵢ[ℂ] H) (D : RealSpectralCalculus H) : RealSpectralCalculus H where
  calculus := V.conjStarAlgEquiv.toStarAlgHom.comp D.calculus
  nondegenerate := by
    have hset : {h : H | ∃ f : BoundedContinuousFunction ℝ ℂ,
        HasCompactSupport (f : ℝ → ℂ) ∧ ∃ k : H,
          (V.conjStarAlgEquiv.toStarAlgHom.comp D.calculus) f k = h} =
        V '' {h : H | ∃ f : BoundedContinuousFunction ℝ ℂ,
          HasCompactSupport (f : ℝ → ℂ) ∧ ∃ k : H, D.calculus f k = h} := by
      ext h
      constructor
      · rintro ⟨f, hf, k, rfl⟩
        refine ⟨D.calculus f (V.symm k), ⟨f, hf, V.symm k, rfl⟩, ?_⟩
        rfl
      · rintro ⟨h', ⟨f, hf, k, rfl⟩, rfl⟩
        refine ⟨f, hf, V k, ?_⟩
        change V (D.calculus f (V.symm (V k))) = V (D.calculus f k)
        rw [V.symm_apply_apply]
    intro x
    rw [hset]
    change x ∈ closure (V.toHomeomorph '' _)
    rw [← V.toHomeomorph.image_closure, D.nondegenerate.closure_eq]
    exact ⟨V.symm x, Set.mem_univ _, V.apply_symm_apply x⟩

private def conjAntiunitaryEquiv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (V : H ≃ₗᵢ[ℂ] H) (J : H ≃ₗᵢ⋆[ℂ] H) : H ≃ₗᵢ⋆[ℂ] H where
  toFun x := V (J (V.symm x))
  invFun x := V (J.symm (V.symm x))
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by simp
  map_smul' c x := by rw [map_smul, map_smulₛₗ, map_smul]
  norm_map' x := by simp

private def conjStandardModularData {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (V : H ≃ₗᵢ[ℂ] H) (S : StandardModularData H) : StandardModularData H where
  M := conjVonNeumannAlgebra V S.M
  xi := V S.xi
  norm_xi := by rw [V.norm_map, S.norm_xi]
  cyclic := by
    have hset : {h : H | ∃ a : H →L[ℂ] H, a ∈ conjVonNeumannAlgebra V S.M ∧ a (V S.xi) = h} =
        V '' {h : H | ∃ a : H →L[ℂ] H, a ∈ S.M ∧ a S.xi = h} := by
      ext h
      constructor
      · rintro ⟨a, ha, rfl⟩
        rw [mem_conjVonNeumannAlgebra_iff] at ha
        refine ⟨V.conjStarAlgEquiv.symm a S.xi, ⟨V.conjStarAlgEquiv.symm a, ha, rfl⟩, ?_⟩
        change V (V.symm (a (V S.xi))) = a (V S.xi)
        exact V.apply_symm_apply _
      · rintro ⟨h', ⟨a, ha, rfl⟩, rfl⟩
        refine ⟨V.conjStarAlgEquiv a, ?_, ?_⟩
        · rw [mem_conjVonNeumannAlgebra_iff, V.conjStarAlgEquiv.symm_apply_apply]; exact ha
        · change V (a (V.symm (V S.xi))) = V (a S.xi)
          rw [V.symm_apply_apply]
    intro x
    rw [hset]
    change x ∈ closure (V.toHomeomorph '' _)
    rw [← V.toHomeomorph.image_closure, S.cyclic.closure_eq]
    exact ⟨V.symm x, Set.mem_univ _, V.apply_symm_apply x⟩
  separating a ha h0 := by
    rw [mem_conjVonNeumannAlgebra_iff] at ha
    have hb0 : V.conjStarAlgEquiv.symm a S.xi = 0 := by
      change V.symm (a (V S.xi)) = 0
      rw [h0, map_zero]
    have hb : V.conjStarAlgEquiv.symm a = 0 := S.separating _ ha hb0
    rw [← V.conjStarAlgEquiv.apply_symm_apply a, hb, map_zero]
  D := conjRealSpectralCalculus V S.D
  J := conjAntiunitaryEquiv V S.J
  conjugation x := by
    change V (S.J (V.symm (V (S.J (V.symm x))))) = x
    rw [V.symm_apply_apply, S.conjugation, V.apply_symm_apply]
  tomita_graph := by
    let T : H × H ≃ₜ H × H := V.toHomeomorph.prodCongr V.toHomeomorph
    have hcore : {p : H × H | ∃ a : H →L[ℂ] H,
          a ∈ conjVonNeumannAlgebra V S.M ∧ p = (a (V S.xi), (star a) (V S.xi))} =
        T '' {p : H × H | ∃ a : H →L[ℂ] H, a ∈ S.M ∧ p = (a S.xi, (star a) S.xi)} := by
      ext ⟨x, y⟩
      constructor
      · rintro ⟨a, ha, hxy⟩
        rw [mem_conjVonNeumannAlgebra_iff] at ha
        let b := V.conjStarAlgEquiv.symm a
        refine ⟨(b S.xi, (star b) S.xi), ⟨b, ha, rfl⟩, Prod.ext ?_ ?_⟩
        · have hx : x = a (V S.xi) := congrArg Prod.fst hxy
          change V (V.symm (a (V S.xi))) = x
          rw [V.apply_symm_apply, hx]
        · have hy : y = (star a) (V S.xi) := congrArg Prod.snd hxy
          change V ((star (V.conjStarAlgEquiv.symm a)) S.xi) = y
          rw [← map_star]
          change V (V.symm ((star a) (V S.xi))) = y
          rw [V.apply_symm_apply, hy]
      · rintro ⟨_, ⟨b, hb, rfl⟩, hxy⟩
        refine ⟨V.conjStarAlgEquiv b, ?_, Prod.ext ?_ ?_⟩
        · rw [mem_conjVonNeumannAlgebra_iff, V.conjStarAlgEquiv.symm_apply_apply]; exact hb
        · have hx : V (b S.xi) = x := congrArg Prod.fst hxy
          change x = V (b (V.symm (V S.xi)))
          rw [V.symm_apply_apply, hx]
        · have hy : V ((star b) S.xi) = y := congrArg Prod.snd hxy
          rw [← map_star]
          change y = V ((star b) (V.symm (V S.xi)))
          rw [V.symm_apply_apply, hy]
    rw [hcore, ← T.image_closure, S.tomita_graph]
    ext ⟨x, y⟩
    constructor
    · rintro ⟨⟨x', y'⟩, ⟨q', hq', rfl⟩, hxy⟩
      have hx : V x' = x := congrArg Prod.fst hxy
      have hy : V (S.J q') = y := congrArg Prod.snd hxy
      refine ⟨V q', ?_, ?_⟩
      · change Tendsto (fun n : ℕ =>
            V (S.D.calculus (halfExponentialCutoff n) (V.symm x))) atTop (𝓝 (V q'))
        rw [← hx, V.symm_apply_apply]
        exact (V.continuous.tendsto q').comp hq'
      · change y = V (S.J (V.symm (V q')))
        rw [V.symm_apply_apply, hy]
    · rintro ⟨q, hq, rfl⟩
      refine ⟨(V.symm x, S.J (V.symm q)), ⟨V.symm q, ?_, rfl⟩, Prod.ext (V.apply_symm_apply x) rfl⟩
      have ht := (V.symm.continuous.tendsto q).comp hq
      refine ht.congr fun n => ?_
      change V.symm (V (S.D.calculus (halfExponentialCutoff n) (V.symm x))) = _
      exact V.symm_apply_apply _

private theorem conjVonNeumannAlgebra_commutant {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (V : H ≃ₗᵢ[ℂ] H) (M : VonNeumannAlgebra H) :
    ((conjVonNeumannAlgebra V M).commutant : Set (H →L[ℂ] H)) =
      (conjVonNeumannAlgebra V M.commutant : Set (H →L[ℂ] H)) := by
  ext T
  simp only [SetLike.mem_coe, VonNeumannAlgebra.mem_commutant_iff, mem_conjVonNeumannAlgebra_iff]
  constructor
  · intro hT a ha
    have h1 := hT (V.conjStarAlgEquiv a) (by rwa [V.conjStarAlgEquiv.symm_apply_apply])
    have h2 := congrArg V.conjStarAlgEquiv.symm h1
    simpa only [map_mul, V.conjStarAlgEquiv.symm_apply_apply] using h2
  · intro hT b hb
    have h1 := hT (V.conjStarAlgEquiv.symm b) hb
    have h2 := congrArg V.conjStarAlgEquiv h1
    simpa only [map_mul, V.conjStarAlgEquiv.apply_symm_apply] using h2

private theorem exists_margin_of_compact_subset_Ioo {R : ℝ} (hR : 0 < R) {K : Set ℝ}
    (hK : IsCompact K) (hsub : K ⊆ Ioo (-R) R) :
    ∃ δ : ℝ, 0 < δ ∧ δ < R ∧ K ⊆ Icc (-(R - δ)) (R - δ) := by
  by_cases hne : K.Nonempty
  · obtain ⟨m, hmK, hmMin⟩ := hK.exists_isMinOn hne continuousOn_id
    obtain ⟨M, hMK, hMMax⟩ := hK.exists_isMaxOn hne continuousOn_id
    have hm := hsub hmK
    have hM := hsub hMK
    let δ : ℝ := min (m + R) (R - M) / 2
    have hδpos : 0 < δ := by
      dsimp only [δ]
      have h1 : 0 < m + R := by linarith [hm.1]
      have h2 : 0 < R - M := by linarith [hM.2]
      positivity
    have hδlt : δ < R := by
      dsimp only [δ]
      have hle : min (m + R) (R - M) ≤ (m + R + (R - M)) / 2 := by
        linarith [min_le_left (m + R) (R - M), min_le_right (m + R) (R - M)]
      have hmM : m ≤ M := hmMin hMK
      linarith
    refine ⟨δ, hδpos, hδlt, fun x hx => ?_⟩
    have hmx : m ≤ x := hmMin hx
    have hxM : x ≤ M := hMMax hx
    have h1 : δ ≤ m + R := by
      dsimp only [δ] at hδpos ⊢; linarith [min_le_left (m + R) (R - M), hδpos]
    have h2 : δ ≤ R - M := by
      dsimp only [δ] at hδpos ⊢; linarith [min_le_right (m + R) (R - M), hδpos]
    exact ⟨by linarith, by linarith⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    exact ⟨R / 2, by linarith, by linarith, Set.empty_subset _⟩

private def cayleyPullbackTestFn (R : ℝ) (hR : 0 < R) (f : ChiralTestFn)
    (hsupp : HasCompactSupport (f : ℝ → ℝ) ∧ tsupport (f : ℝ → ℝ) ⊆ Ioo (-R) R) : ChiralTestFn :=
  let hfun : ℝ → ℝ := fun y => if 0 < y then f (R * (y - 1) / (y + 1)) else 0
  have hmargin := exists_margin_of_compact_subset_Ioo hR hsupp.1 hsupp.2
  have hcs : HasCompactSupport hfun := by
    obtain ⟨δ, hδpos, hδlt, hsub⟩ := hmargin
    let a : ℝ := δ / (2 * R)
    let b : ℝ := 2 * R / δ
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a) (b := b))
      fun y hy => ?_
    rw [Function.mem_support] at hy
    dsimp only [hfun] at hy
    split_ifs at hy with hypos
    · have hmem : R * (y - 1) / (y + 1) ∈ Icc (-(R - δ)) (R - δ) :=
        hsub (subset_tsupport (f : ℝ → ℝ) hy)
      have hy1 : 0 < y + 1 := by linarith
      have hlo : -(R - δ) * (y + 1) ≤ R * (y - 1) := (le_div_iff₀ hy1).mp hmem.1
      have hhi : R * (y - 1) ≤ (R - δ) * (y + 1) := (div_le_iff₀ hy1).mp hmem.2
      constructor
      · dsimp only [a]; rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * R)]; nlinarith
      · dsimp only [b]; rw [le_div_iff₀ hδpos]; nlinarith
    · exact (hy rfl).elim
  have hsm : ContDiff ℝ (⊤ : ℕ∞) hfun := by
    obtain ⟨δ, hδpos, hδlt, hsub⟩ := hmargin
    let a : ℝ := δ / (2 * R)
    have hapos : 0 < a := by positivity
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : 0 < y
    · have hev : hfun =ᶠ[𝓝 y] fun t => f (R * (t - 1) / (t + 1)) := by
        filter_upwards [isOpen_Ioi.mem_nhds (show y ∈ Ioi (0 : ℝ) from hy)] with t ht
        exact if_pos (show 0 < t from ht)
      have hrat : ContDiffAt ℝ (⊤ : ℕ∞) (fun t : ℝ => R * (t - 1) / (t + 1)) y :=
        (contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const)).div
          (contDiffAt_id.add contDiffAt_const) (by linarith)
      exact (f.smooth'.contDiffAt.comp y hrat).congr_of_eventuallyEq hev
    · have hya : y < a := lt_of_le_of_lt (not_lt.mp hy) hapos
      have hev : hfun =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Iio.mem_nhds (show y ∈ Iio a from hya)] with t ht
        have hta : t < a := ht
        dsimp only [hfun]
        split_ifs with htpos
        · have hnot : R * (t - 1) / (t + 1) ∉ tsupport (f : ℝ → ℝ) := by
            intro hm
            have hmem := hsub hm
            have ht1 : 0 < t + 1 := by linarith
            have hlo : -(R - δ) * (t + 1) ≤ R * (t - 1) := (le_div_iff₀ ht1).mp hmem.1
            have hta' : 2 * R * t < δ := by
              linarith [(lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * R)).mp hta]
            nlinarith
          exact image_eq_zero_of_notMem_tsupport hnot
        · rfl
      exact contDiffAt_const.congr_of_eventuallyEq hev
  hcs.toSchwartzMap hsm

private theorem cayleyPullbackTestFn_apply (R : ℝ) (hR : 0 < R) (f : ChiralTestFn)
    (hsupp : HasCompactSupport (f : ℝ → ℝ) ∧ tsupport (f : ℝ → ℝ) ⊆ Ioo (-R) R) (y : ℝ) :
    cayleyPullbackTestFn R hR f hsupp y =
      if 0 < y then f (R * (y - 1) / (y + 1)) else 0 := rfl

private theorem cayleyPullbackTestFn_supp (R : ℝ) (hR : 0 < R) (f : ChiralTestFn)
    (hsupp : HasCompactSupport (f : ℝ → ℝ) ∧ tsupport (f : ℝ → ℝ) ⊆ Ioo (-R) R) :
    HasCompactSupport (cayleyPullbackTestFn R hR f hsupp : ℝ → ℝ) ∧
    tsupport (cayleyPullbackTestFn R hR f hsupp : ℝ → ℝ) ⊆ Ioi (0 : ℝ) := by
  obtain ⟨δ, hδpos, hδlt, hsub⟩ := exists_margin_of_compact_subset_Ioo hR hsupp.1 hsupp.2
  let a : ℝ := δ / (2 * R)
  let b : ℝ := 2 * R / δ
  have hsubIcc : Function.support (cayleyPullbackTestFn R hR f hsupp : ℝ → ℝ) ⊆ Icc a b := by
    intro y hy
    rw [Function.mem_support, cayleyPullbackTestFn_apply] at hy
    split_ifs at hy with hypos
    · have hmem : R * (y - 1) / (y + 1) ∈ Icc (-(R - δ)) (R - δ) :=
        hsub (subset_tsupport (f : ℝ → ℝ) hy)
      have hy1 : 0 < y + 1 := by linarith
      have hlo : -(R - δ) * (y + 1) ≤ R * (y - 1) := (le_div_iff₀ hy1).mp hmem.1
      have hhi : R * (y - 1) ≤ (R - δ) * (y + 1) := (div_le_iff₀ hy1).mp hmem.2
      exact ⟨(div_le_iff₀ (by positivity : (0 : ℝ) < 2 * R)).mpr (by nlinarith),
        (le_div_iff₀ hδpos).mpr (by nlinarith)⟩
    · exact (hy rfl).elim
  refine ⟨HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsubIcc, ?_⟩
  exact (closure_minimal hsubIcc isClosed_Icc).trans fun y hy =>
    lt_of_lt_of_le (by positivity : (0 : ℝ) < a) hy.1

private theorem chiralMobiusOneParticle_cayley_pullback (R : ℝ) (hR : 0 < R) (f : ChiralTestFn)
    (hsupp : HasCompactSupport (f : ℝ → ℝ) ∧ tsupport (f : ℝ → ℝ) ⊆ Ioo (-R) R) :
    chiralMobiusOneParticle (cayleySL2R R hR)
        (chiralOneParticleMap (cayleyPullbackTestFn R hR f hsupp)) =
      chiralOneParticleMap f := by
  have hts := (cayleyPullbackTestFn_supp R hR f hsupp).2
  refine chiralMobiusOneParticle_intertwines (cayleySL2R R hR) (cayleyPullbackTestFn R hR f hsupp) f
    (fun y hy => cayley_denom_ne_zero R hR (by linarith [show (0 : ℝ) < y from hts hy]))
    (fun x hx => ?_) (fun y hy => ?_)
  · have hxIoo : x ∈ Ioo (-R) R := hsupp.2 (subset_tsupport (f : ℝ → ℝ) hx)
    have hRx : 0 < R - x := by linarith [hxIoo.2]
    let y : ℝ := (R + x) / (R - x)
    have hypos : 0 < y := div_pos (by linarith [hxIoo.1]) hRx
    have hmob : mobiusReal (cayleySL2R R hR) y = x := by
      rw [mobiusReal_cayleySL2R R hR (by linarith)]
      have h1 : y - 1 = 2 * x / (R - x) := by dsimp only [y]; field_simp [hRx.ne']; ring
      have h2 : y + 1 = 2 * R / (R - x) := by dsimp only [y]; field_simp [hRx.ne']; ring
      rw [h1, h2]; field_simp [hRx.ne', hR.ne']
    refine ⟨y, subset_tsupport _ ?_, hmob.symm⟩
    rw [Function.mem_support, cayleyPullbackTestFn_apply, if_pos hypos]
    have hval : R * (y - 1) / (y + 1) = x := by
      rw [← mobiusReal_cayleySL2R R hR (by linarith), hmob]
    rw [hval]
    exact Function.mem_support.mp hx
  · have hypos : 0 < y := hts hy
    rw [mobiusReal_cayleySL2R R hR (by linarith), cayleyPullbackTestFn_apply, if_pos hypos]

private theorem intervalCayleyFockEquiv_weylState (R : ℝ) (hR : 0 < R) (f : ChiralTestFn)
    (hsupp : HasCompactSupport (f : ℝ → ℝ) ∧ tsupport (f : ℝ → ℝ) ⊆ Ioo (-R) R) :
    intervalCayleyFockEquiv R hR (chiralWeylState (cayleyPullbackTestFn R hR f hsupp)) =
      chiralWeylState f := by
  let h := cayleyPullbackTestFn R hR f hsupp
  have h1 : chiralWeylState h =
      Complex.exp (-(‖chiralOneParticleMap h‖ ^ 2 / 2 : ℝ)) •
        expVec (Complex.I • chiralOneParticleMap h) := by
    unfold chiralWeylState chiralWeylUnitary chiralVacuum
    rw [← expVec_zero, segalUnitaryGroup_expVec]
    simp only [Complex.ofReal_one, one_pow, mul_one, inner_zero_right, mul_zero,
      zero_add, add_zero, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_ofNat]
    congr 2; push_cast; ring
  have h2 : chiralWeylState f =
      Complex.exp (-(‖chiralOneParticleMap f‖ ^ 2 / 2 : ℝ)) •
        expVec (Complex.I • chiralOneParticleMap f) := by
    unfold chiralWeylState chiralWeylUnitary chiralVacuum
    rw [← expVec_zero, segalUnitaryGroup_expVec]
    simp only [Complex.ofReal_one, one_pow, mul_one, inner_zero_right, mul_zero,
      zero_add, add_zero, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_ofNat]
    congr 2; push_cast; ring
  rw [h1, h2, map_smul]
  change Complex.exp (-(‖chiralOneParticleMap h‖ ^ 2 / 2 : ℝ)) •
      secondQuantization ChiralOneParticleSpace
        (chiralMobiusOneParticle (cayleySL2R R hR)).toLinearIsometry
        (expVec (Complex.I • chiralOneParticleMap h)) = _
  rw [secondQuantization_expVec, map_smul]
  change Complex.exp (-(‖chiralOneParticleMap h‖ ^ 2 / 2 : ℝ)) •
      expVec (Complex.I • chiralMobiusOneParticle (cayleySL2R R hR) (chiralOneParticleMap h)) = _
  rw [chiralMobiusOneParticle_cayley_pullback R hR f hsupp]
  have hnorm : ‖chiralOneParticleMap f‖ = ‖chiralOneParticleMap h‖ := by
    rw [← chiralMobiusOneParticle_cayley_pullback R hR f hsupp,
      (chiralMobiusOneParticle (cayleySL2R R hR)).norm_map]
  rw [hnorm]

private theorem interval_energy_eq_halfLine_cayley (R : ℝ) (hR : 0 < R) (f : ChiralTestFn)
    (hsupp : HasCompactSupport (f : ℝ → ℝ) ∧ tsupport (f : ℝ → ℝ) ⊆ Ioo (-R) R) :
    ∫ x in Ioo (-R) R, ((R ^ 2 - x ^ 2) / (2 * R)) * chiralEnergyDensity f x =
      ∫ y in Ioi (0 : ℝ), y * chiralEnergyDensity (cayleyPullbackTestFn R hR f hsupp) y := by
  let Φ : ℝ → ℝ := fun y => R * (y - 1) / (y + 1)
  let Φ' : ℝ → ℝ := fun y => 2 * R / (y + 1) ^ 2
  have hderiv : ∀ y ∈ Ioi (0 : ℝ), HasDerivWithinAt Φ (Φ' y) (Ioi (0 : ℝ)) y := by
    intro y hy
    have hy1 : y + 1 ≠ 0 := by linarith [show (0 : ℝ) < y from hy]
    have hnum : HasDerivAt (fun t : ℝ => R * (t - 1)) R y := by
      simpa only [mul_one] using ((hasDerivAt_id' y).sub_const 1).const_mul R
    have hden : HasDerivAt (fun t : ℝ => t + 1) 1 y := (hasDerivAt_id' y).add_const 1
    have hq := hnum.div hden hy1
    have hval : (R * (y + 1) - R * (y - 1) * 1) / (y + 1) ^ 2 = Φ' y := by
      dsimp only [Φ']; field_simp [hy1]; ring
    rw [hval] at hq
    exact hq.hasDerivWithinAt
  have hinj : InjOn Φ (Ioi (0 : ℝ)) := by
    intro y₁ hy₁ y₂ hy₂ heq
    have h1 : y₁ + 1 ≠ 0 := by linarith [show (0 : ℝ) < y₁ from hy₁]
    have h2 : y₂ + 1 ≠ 0 := by linarith [show (0 : ℝ) < y₂ from hy₂]
    dsimp only [Φ] at heq
    have hmul : R * (y₁ - 1) * (y₂ + 1) = R * (y₂ - 1) * (y₁ + 1) := by
      have := (div_eq_div_iff h1 h2).mp heq; linarith
    nlinarith [hR]
  have himg : Φ '' Ioi (0 : ℝ) = Ioo (-R) R := by
    ext x
    simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo, Φ]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy1 : 0 < y + 1 := by linarith
      exact ⟨(lt_div_iff₀ hy1).mpr (by nlinarith), (div_lt_iff₀ hy1).mpr (by nlinarith)⟩
    · rintro ⟨hlo, hhi⟩
      have hRx : 0 < R - x := by linarith
      refine ⟨(R + x) / (R - x), div_pos (by linarith) hRx, ?_⟩
      field_simp [hRx.ne', hR.ne']; ring
  rw [← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  have hy0 : 0 < y := hy
  have hy1 : 0 < y + 1 := by linarith
  have hΦ'pos : 0 < Φ' y := div_pos (by positivity) (pow_pos hy1 2)
  have hhd : deriv (cayleyPullbackTestFn R hR f hsupp : ℝ → ℝ) y =
      deriv (f : ℝ → ℝ) (Φ y) * Φ' y := by
    have hev : (cayleyPullbackTestFn R hR f hsupp : ℝ → ℝ) =ᶠ[𝓝 y] (f : ℝ → ℝ) ∘ Φ := by
      filter_upwards [isOpen_Ioi.mem_nhds (show y ∈ Ioi (0 : ℝ) from hy0)] with t ht
      exact if_pos (show 0 < t from ht)
    rw [hev.deriv_eq]
    have hΦd : HasDerivAt Φ (Φ' y) y := by
      have hnum : HasDerivAt (fun t : ℝ => R * (t - 1)) R y := by
        simpa only [mul_one] using ((hasDerivAt_id' y).sub_const 1).const_mul R
      have hden : HasDerivAt (fun t : ℝ => t + 1) 1 y := (hasDerivAt_id' y).add_const 1
      have hq := hnum.div hden hy1.ne'
      have hval : (R * (y + 1) - R * (y - 1) * 1) / (y + 1) ^ 2 = Φ' y := by
        dsimp only [Φ']; field_simp [hy1.ne']; ring
      rwa [hval] at hq
    exact (f.differentiableAt.hasDerivAt.comp y hΦd).deriv
  simp only [smul_eq_mul, abs_of_pos hΦ'pos, chiralEnergyDensity, hhd]
  dsimp only [Φ, Φ']
  field_simp [hR.ne', hy1.ne']
  ring

end PrivateIntervalHelpers

section MainIntervalStatements

theorem cayleySL2R_maps_halfLine_to_interval (R : ℝ) (hR : 0 < R) :
    mobiusReal (cayleySL2R R hR) '' Ioi (0 : ℝ) = Ioo (-R) R ∧
    (∀ y : ℝ, 0 < y → mobiusReal (cayleySL2R R hR) y = R * (y - 1) / (y + 1)) := by
  have hval : ∀ y : ℝ, 0 < y → mobiusReal (cayleySL2R R hR) y = R * (y - 1) / (y + 1) :=
    fun y hy => mobiusReal_cayleySL2R R hR (by linarith)
  refine ⟨?_, hval⟩
  ext x
  simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [hval y hy]
    have hy1 : 0 < y + 1 := by linarith
    exact ⟨(lt_div_iff₀ hy1).mpr (by nlinarith), (div_lt_iff₀ hy1).mpr (by nlinarith)⟩
  · rintro ⟨hlo, hhi⟩
    have hRx : 0 < R - x := by linarith
    have hypos : 0 < (R + x) / (R - x) := div_pos (by linarith) hRx
    refine ⟨(R + x) / (R - x), hypos, ?_⟩
    rw [hval _ hypos]
    field_simp [hRx.ne', hR.ne']; ring

theorem cayleySL2R_conj_dilation_eq_intervalModular (R : ℝ) (hR : 0 < R) (s : ℝ) :
    cayleySL2R R hR * dilationSL2R s * (cayleySL2R R hR)⁻¹ = intervalModularSL2R R hR s := by
  rw [mul_inv_eq_iff_eq_mul]
  ext i j
  change ((cayleySL2R R hR).1 * (dilationSL2R s).1) i j =
    ((intervalModularSL2R R hR s).1 * (cayleySL2R R hR).1) i j
  simp only [cayleySL2R, dilationSL2R, intervalModularSL2R,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hsqrt2 : Real.sqrt (2 * R) = 2 * Real.sqrt (R / 2) := by
    have h1 : 2 * R = 4 * (R / 2) := by ring
    rw [h1, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
  rw [hsqrt2, Real.cosh_eq, Real.sinh_eq]
  have hspos : 0 < Real.sqrt (R / 2) := Real.sqrt_pos.mpr (by positivity)
  have hsq : Real.sqrt (R / 2) ^ 2 = R / 2 := Real.sq_sqrt (by positivity)
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero, zero_add]
  · field_simp [hspos.ne', hR.ne']; rw [hsq]; ring
  · field_simp [hspos.ne', hR.ne']; rw [hsq]; ring
  · field_simp [hspos.ne', hR.ne']; rw [hsq]; ring
  · field_simp [hspos.ne', hR.ne']; rw [hsq]; ring

theorem intervalCayleyFockEquiv_conj_halfLineVN (R : ℝ) (hR : 0 < R) :
    conjVonNeumannAlgebra (intervalCayleyFockEquiv R hR) (chiralRegionVN (Ioi (0 : ℝ))) =
      chiralRegionVN (Ioo (-R) R) := by
  unfold intervalCayleyFockEquiv
  rw [chiralRegionVN_mobius_covariance (cayleySL2R R hR) (Ioi (0 : ℝ))
    (fun y hy => cayley_denom_ne_zero R hR (by linarith [show (0 : ℝ) < y from hy])),
    (cayleySL2R_maps_halfLine_to_interval R hR).1]

theorem interval_modular_flow_and_haag_duality (R : ℝ) (hR : 0 < R) :
    (∃ S : StandardModularData ChiralFockSpace,
      S.M = chiralRegionVN (Ioo (-R) R) ∧
      S.xi = chiralVacuum ∧
      (∀ (t : ℝ) (x : ChiralFockSpace),
        S.D.unitary t x =
          chiralMobiusFockEquiv (intervalModularSL2R R hR (-2 * Real.pi * t)) x)) ∧
    ((chiralRegionVN (Ioo (-R) R)).commutant : Set (ChiralFockSpace →L[ℂ] ChiralFockSpace)) =
      (chiralRegionVN (Iio (-R) ∪ Ioi R) : Set (ChiralFockSpace →L[ℂ] ChiralFockSpace)) := by
  constructor
  · obtain ⟨S₀, hM₀, hxi₀, hU₀, _⟩ := halfLine_bisognano_wichmann
    let V := intervalCayleyFockEquiv R hR
    refine ⟨conjStandardModularData V S₀, ?_, ?_, ?_⟩
    · change conjVonNeumannAlgebra V S₀.M = chiralRegionVN (Ioo (-R) R)
      rw [hM₀]
      exact intervalCayleyFockEquiv_conj_halfLineVN R hR
    · change V S₀.xi = chiralVacuum
      rw [hxi₀]
      exact secondQuantization_vacuum (h := ChiralOneParticleSpace) _
    · intro t x
      change V (S₀.D.unitary t (V.symm x)) =
        chiralMobiusFockEquiv (intervalModularSL2R R hR (-2 * Real.pi * t)) x
      rw [hU₀, ← cayleySL2R_conj_dilation_eq_intervalModular R hR (-2 * Real.pi * t)]
      dsimp only [V, intervalCayleyFockEquiv]
      rw [chiralMobiusFockEquiv_symm_eq_inv, ← chiralMobiusFockEquiv_mul,
        ← chiralMobiusFockEquiv_mul, mul_assoc]
  · rw [← intervalCayleyFockEquiv_conj_halfLineVN R hR, conjVonNeumannAlgebra_commutant]
    have hcomm : (chiralRegionVN (Ioi (0 : ℝ))).commutant = chiralRegionVN (Iio (0 : ℝ)) :=
      SetLike.coe_injective halfLine_haag_duality
    rw [hcomm, ← chiralRegionVN_remove_point (Iio (0 : ℝ)) (-1)]
    unfold intervalCayleyFockEquiv
    rw [chiralRegionVN_mobius_covariance (cayleySL2R R hR) (Iio (0 : ℝ) \ {-1})
      (fun y hy => cayley_denom_ne_zero R hR hy.2),
      cayley_maps_Iio_diff_neg_one R hR]

theorem interval_coherent_arakiRelativeEntropy (R : ℝ) (hR : 0 < R) (f : ChiralTestFn)
    (hsupp : HasCompactSupport (f : ℝ → ℝ) ∧ tsupport (f : ℝ → ℝ) ⊆ Ioo (-R) R) :
    chiralWeylUnitary f ∈ chiralRegionVN (Ioo (-R) R) ∧
    0 ≤ intervalModularEnergy R f ∧
    arakiRelativeEntropy (intervalCutRelativeData R hR f) =
      ENNReal.ofReal (2 * Real.pi *
        ∫ x in Ioo (-R) R, ((R ^ 2 - x ^ 2) / (2 * R)) * chiralEnergyDensity f x) ∧
    arakiRelativeEntropy (intervalCutRelativeData R hR f) < ⊤ ∧
    (arakiRelativeEntropy (intervalCutRelativeData R hR f) = 0 ↔ f = 0) := by
  let h := cayleyPullbackTestFn R hR f hsupp
  have hhsupp := cayleyPullbackTestFn_supp R hR f hsupp
  obtain ⟨hWh, hEnn, hent, hlt, hzero⟩ := halfLine_coherent_arakiRelativeEntropy h hhsupp
  let V := intervalCayleyFockEquiv R hR
  have hM : conjVonNeumannAlgebra V (chiralRegionVN (Ioi (0 : ℝ))) = chiralRegionVN (Ioo (-R) R) :=
    intervalCayleyFockEquiv_conj_halfLineVN R hR
  have hphi : V chiralVacuum = chiralVacuum :=
    secondQuantization_vacuum (h := ChiralOneParticleSpace) _
  have hpsi : V (chiralWeylState h) = chiralWeylState f :=
    intervalCayleyFockEquiv_weylState R hR f hsupp
  have hsame : arakiRelativeEntropy (intervalCutRelativeData R hR f) =
      arakiRelativeEntropy (halfLineCutRelativeData h) := by
    rw [← arakiRelativeEntropy_conjRelativeData V (halfLineCutRelativeData h)]
    exact arakiRelativeEntropy_eq_of_same_data hM.symm hphi.symm hpsi.symm
  have hEeq : intervalModularEnergy R f = chiralHalfLineModularEnergy 0 h := by
    unfold intervalModularEnergy chiralHalfLineModularEnergy
    simp only [sub_zero]
    rw [interval_energy_eq_halfLine_cayley R hR f hsupp]
  have hWf : chiralWeylUnitary f ∈ chiralRegionVN (Ioo (-R) R) :=
    le_bicommutantVN _ (segalLocalAlgebra_generator_mem
      (K := chiralRegionOneParticle (Ioo (-R) R)) _ ⟨f, hsupp.1, hsupp.2, rfl⟩ 1)
  have hfh : h = 0 ↔ f = 0 := by
    constructor
    · intro hh0
      ext x
      by_cases hx : x ∈ Ioo (-R) R
      · have hRx : 0 < R - x := by linarith [hx.2]
        let y : ℝ := (R + x) / (R - x)
        have hypos : 0 < y := div_pos (by linarith [hx.1]) hRx
        have hy0 : h y = 0 := by rw [hh0]; rfl
        rw [cayleyPullbackTestFn_apply, if_pos hypos] at hy0
        have hval : R * (y - 1) / (y + 1) = x := by
          have h1 : y - 1 = 2 * x / (R - x) := by dsimp only [y]; field_simp [hRx.ne']; ring
          have h2 : y + 1 = 2 * R / (R - x) := by dsimp only [y]; field_simp [hRx.ne']; ring
          rw [h1, h2]; field_simp [hRx.ne', hR.ne']
        rwa [hval] at hy0
      · exact image_eq_zero_of_notMem_tsupport fun hm => hx (hsupp.2 hm)
    · intro hf0
      ext y
      rw [cayleyPullbackTestFn_apply, hf0]
      simp
  refine ⟨hWf, hEeq.symm ▸ hEnn, ?_, hsame.symm ▸ hlt, ?_⟩
  · rw [hsame, hent, interval_energy_eq_halfLine_cayley R hR f hsupp]
  · rw [hsame, hzero, hfh]


private theorem toComplexSchwartz1D_apply (f : ChiralTestFn) (x : ℝ) :
    toComplexSchwartz1D f x = (f x : ℂ) := rfl

private theorem measurable_chiralWeight :
    Measurable (fun ξ : ℝ => ENNReal.ofReal (2 * Real.pi * ξ)) :=
  ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_id)

private theorem ae_Ioi_of_ae_chiralMomentum {P : ℝ → Prop}
    (h : ∀ᵐ ξ ∂chiralMomentumMeasure, P ξ) :
    ∀ᵐ ξ ∂(volume.restrict (Ioi (0 : ℝ))), P ξ := by
  unfold chiralMomentumMeasure at h
  rw [ae_withDensity_iff measurable_chiralWeight] at h
  rw [ae_restrict_iff' measurableSet_Ioi] at h ⊢
  filter_upwards [h] with ξ hξ hpos
  exact hξ hpos (ENNReal.ofReal_pos.mpr (mul_pos (mul_pos two_pos Real.pi_pos) hpos)).ne'

private theorem memLp_chiral_of_integrableOn {u : ℝ → ℂ}
    (hu_meas : AEStronglyMeasurable u chiralMomentumMeasure)
    (hu_int : IntegrableOn (fun ξ : ℝ => (2 * Real.pi * ξ) * ‖u ξ‖ ^ 2) (Ioi (0 : ℝ)) volume) :
    MemLp u 2 chiralMomentumMeasure := by
  rw [memLp_two_iff_integrable_sq_norm hu_meas]
  unfold chiralMomentumMeasure
  rw [integrable_withDensity_iff_integrable_smul' measurable_chiralWeight
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine hu_int.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
  have hξpos : 0 < ξ := hξ
  have hnn : 0 ≤ 2 * Real.pi * ξ := by positivity
  simp only [ENNReal.toReal_ofReal hnn, smul_eq_mul]

private theorem chiralMomentumFn_memLp (f : ChiralTestFn) :
    MemLp (chiralMomentumFn f) 2 chiralMomentumMeasure := by
  let φ : SchwartzMap ℝ ℂ := fourierInv (toComplexSchwartz1D f)
  have hcont : Continuous (chiralMomentumFn f) := φ.continuous
  refine memLp_chiral_of_integrableOn hcont.aestronglyMeasurable ?_
  obtain ⟨C₀, hC₀⟩ := φ.decay' 0 0
  obtain ⟨C₂, hC₂⟩ := φ.decay' 2 0
  let M : ℝ := max C₀ 0 + max C₂ 0
  have hMnn : 0 ≤ M := by positivity
  have hbound : ∀ ξ : ℝ, 0 < ξ → ‖φ ξ‖ ≤ M / (1 + ξ ^ 2) := by
    intro ξ hξ
    have h0 : ‖φ ξ‖ ≤ max C₀ 0 := by
      have h := hC₀ ξ
      rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
      exact h.trans (le_max_left _ _)
    have h2 : ξ ^ 2 * ‖φ ξ‖ ≤ max C₂ 0 := by
      have h := hC₂ ξ
      rw [Real.norm_eq_abs, sq_abs, norm_iteratedFDeriv_zero] at h
      exact h.trans (le_max_left _ _)
    have hden : 0 < 1 + ξ ^ 2 := by positivity
    rw [le_div_iff₀ hden]
    nlinarith
  have hdom_cont : Continuous (fun ξ : ℝ => 2 * Real.pi * ξ * (M / (1 + ξ ^ 2)) ^ 2) :=
    (continuous_const.mul continuous_id).mul
      ((continuous_const.div (continuous_const.add (continuous_pow 2))
        (fun ξ => (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg ξ)).ne')).pow 2)
  have hint_dom : IntegrableOn (fun ξ : ℝ => 2 * Real.pi * ξ * (M / (1 + ξ ^ 2)) ^ 2)
      (Ioi (0 : ℝ)) volume := by
    have h1 : IntegrableOn (fun ξ : ℝ => 2 * Real.pi * ξ * (M / (1 + ξ ^ 2)) ^ 2)
        (Ioc (0 : ℝ) 1) volume :=
      hdom_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have h2 : IntegrableOn (fun ξ : ℝ => 2 * Real.pi * ξ * (M / (1 + ξ ^ 2)) ^ 2)
        (Ioi (1 : ℝ)) volume := by
      have hbase : IntegrableOn (fun ξ : ℝ => (2 * Real.pi * M ^ 2) * ξ ^ (-3 : ℝ))
          (Ioi (1 : ℝ)) volume :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) zero_lt_one).const_mul _
      refine hbase.mono' hdom_cont.aestronglyMeasurable ?_
      rw [ae_restrict_iff' measurableSet_Ioi]
      refine Filter.Eventually.of_forall fun ξ hξ => ?_
      have hξpos : 0 < ξ := lt_trans zero_lt_one hξ
      have hnn : 0 ≤ 2 * Real.pi * ξ * (M / (1 + ξ ^ 2)) ^ 2 := by positivity
      rw [Real.norm_of_nonneg hnn]
      have h1le : ξ ^ 2 ≤ 1 + ξ ^ 2 := by linarith
      have hdiv : M / (1 + ξ ^ 2) ≤ M / ξ ^ 2 :=
        div_le_div_of_nonneg_left hMnn (by positivity) h1le
      have hsq : (M / (1 + ξ ^ 2)) ^ 2 ≤ (M / ξ ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hdiv 2
      have hpow : ξ * (M / ξ ^ 2) ^ 2 = M ^ 2 * ξ ^ (-3 : ℝ) := by
        rw [Real.rpow_neg hξpos.le]
        norm_cast
        field_simp [hξpos.ne']
      calc 2 * Real.pi * ξ * (M / (1 + ξ ^ 2)) ^ 2
          ≤ 2 * Real.pi * ξ * (M / ξ ^ 2) ^ 2 := by gcongr
        _ = 2 * Real.pi * (ξ * (M / ξ ^ 2) ^ 2) := by ring
        _ = (2 * Real.pi * M ^ 2) * ξ ^ (-3 : ℝ) := by rw [hpow]; ring
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact h1.union h2
  refine hint_dom.mono' ((continuous_const.mul continuous_id).mul (hcont.norm.pow 2)).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Filter.Eventually.of_forall fun ξ hξ => ?_
  have hξpos : 0 < ξ := hξ
  rw [Real.norm_of_nonneg (by positivity)]
  have hsq : ‖φ ξ‖ ^ 2 ≤ (M / (1 + ξ ^ 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hbound ξ hξpos) 2
  exact mul_le_mul_of_nonneg_left hsq (by positivity)

private theorem chiralOneParticle_inner_eq (u v : ChiralOneParticleSpace) :
    inner ℂ u v = ∫ ξ in Ioi (0 : ℝ),
      ((2 * Real.pi * ξ : ℝ) : ℂ) * (starRingEnd ℂ (u ξ) * v ξ) := by
  rw [L2.inner_def]
  unfold chiralMomentumMeasure
  rw [integral_withDensity_eq_integral_toReal_smul measurable_chiralWeight
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioi fun ξ hξ => ?_
  have hξpos : 0 < ξ := hξ
  rw [ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
  simp only [RCLike.inner_apply, mul_comm]

private theorem chiralOneParticleMap_coeFn (f : ChiralTestFn) :
    (chiralOneParticleMap f : ℝ → ℂ) =ᵐ[chiralMomentumMeasure] chiralMomentumFn f :=
  (chiralMomentumFn_memLp f).coeFn_toLp

private theorem chiralWeylUnitary_star_mul (f : ChiralTestFn) :
    star (chiralWeylUnitary f) * chiralWeylUnitary f = 1 := by
  unfold chiralWeylUnitary
  rw [segalUnitaryGroup_star]
  ext Ψ
  change ((segalUnitaryGroup (chiralOneParticleMap f)).U (-1)).toClm
      (((segalUnitaryGroup (chiralOneParticleMap f)).U 1).toClm Ψ) = Ψ
  rw [← segalUnitaryGroup_add, neg_add_cancel, segalUnitaryGroup_zero]

private theorem chiralWeylUnitary_mul_star (f : ChiralTestFn) :
    chiralWeylUnitary f * star (chiralWeylUnitary f) = 1 := by
  unfold chiralWeylUnitary
  rw [segalUnitaryGroup_star]
  ext Ψ
  change ((segalUnitaryGroup (chiralOneParticleMap f)).U 1).toClm
      (((segalUnitaryGroup (chiralOneParticleMap f)).U (-1)).toClm Ψ) = Ψ
  rw [← segalUnitaryGroup_add, add_neg_cancel, segalUnitaryGroup_zero]

private theorem chiralWeylState_norm (f : ChiralTestFn) : ‖chiralWeylState f‖ = 1 := by
  unfold chiralWeylState chiralWeylUnitary chiralVacuum
  rw [segalUnitaryGroup_norm, vacuum_norm]

private def derivSchwartz1D (f : ChiralTestFn) : ChiralTestFn :=
  SchwartzMap.derivCLM ℝ ℝ f

private theorem derivSchwartz1D_apply (f : ChiralTestFn) (x : ℝ) :
    derivSchwartz1D f x = deriv (f : ℝ → ℝ) x :=
  SchwartzMap.derivCLM_apply ℝ f x

private theorem toComplexSchwartz1D_deriv (f : ChiralTestFn) :
    toComplexSchwartz1D (derivSchwartz1D f) =
      LineDeriv.lineDerivOp (1 : ℝ) (toComplexSchwartz1D f) := by
  ext x
  rw [toComplexSchwartz1D_apply, derivSchwartz1D_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hfd : HasFDerivAt (Complex.ofRealCLM ∘ (f : ℝ → ℝ))
      (Complex.ofRealCLM.comp (fderiv ℝ (f : ℝ → ℝ) x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x f.differentiableAt.hasFDerivAt
  change Complex.ofRealCLM (deriv (f : ℝ → ℝ) x) =
    fderiv ℝ (Complex.ofRealCLM ∘ (f : ℝ → ℝ)) x 1
  rw [hfd.fderiv, ContinuousLinearMap.comp_apply, f.differentiableAt.hasDerivAt.hasFDerivAt.fderiv]
  simp

private theorem chiralMomentumFn_deriv (f : ChiralTestFn) (ξ : ℝ) :
    chiralMomentumFn (derivSchwartz1D f) ξ =
      -((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I * chiralMomentumFn f ξ := by
  unfold chiralMomentumFn
  rw [toComplexSchwartz1D_deriv, SchwartzMap.fourierInv_lineDerivOp_eq]
  have htg : Function.HasTemperateGrowth (fun x : ℝ => x) := by fun_prop
  simp only [smul_apply, RCLike.inner_apply, conj_trivial, one_mul, smul_eq_mul]
  rw [SchwartzMap.smulLeftCLM_apply_apply htg]
  simp only [Complex.real_smul]
  push_cast
  ring

private theorem chiralMomentumFn_neg (f : ChiralTestFn) (ξ : ℝ) :
    chiralMomentumFn f (-ξ) = starRingEnd ℂ (chiralMomentumFn f ξ) := by
  unfold chiralMomentumFn
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq', Real.fourierInv_eq', ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, toComplexSchwartz1D_apply,
    map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
  congr 2
  push_cast
  ring

private theorem integral_Ioi_of_even {h : ℝ → ℝ} (hh : Integrable h volume)
    (heven : ∀ ξ : ℝ, h (-ξ) = h ξ) :
    ∫ ξ in Ioi (0 : ℝ), h ξ = (1 / 2) * ∫ ξ : ℝ, h ξ := by
  have hsplit : ∫ ξ : ℝ, h ξ = (∫ ξ in Iic (0 : ℝ), h ξ) + (∫ ξ in Ioi (0 : ℝ), h ξ) := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hh.integrableOn hh.integrableOn, Iic_union_Ioi, setIntegral_univ]
  have hneg : ∫ ξ in Iic (0 : ℝ), h ξ = ∫ ξ in Ioi (0 : ℝ), h ξ := by
    rw [integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio,
      ← integral_indicator measurableSet_Ioi, ← MeasureTheory.integral_neg_eq_self]
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    dsimp only
    by_cases hξ : 0 < ξ
    · have h1 : -ξ ∈ Iio (0 : ℝ) := neg_lt_zero.mpr hξ
      have h2 : ξ ∈ Ioi (0 : ℝ) := hξ
      rw [indicator_of_mem h1, indicator_of_mem h2, heven ξ]
    · have h1 : -ξ ∉ Iio (0 : ℝ) := fun hm => hξ (neg_lt_zero.mp hm)
      have h2 : ξ ∉ Ioi (0 : ℝ) := hξ
      rw [indicator_of_notMem h1, indicator_of_notMem h2]
  linarith

private theorem integrable_schwartz_mul (f g : ChiralTestFn) :
    Integrable (fun x : ℝ => f x * g x) volume := by
  obtain ⟨C, hC⟩ := f.decay' 0 0
  refine (g.integrable.norm.const_mul (max C 0)).mono'
    (f.continuous.mul g.continuous).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have hf : ‖f x‖ ≤ max C 0 := by
    have h := hC x
    rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
    exact h.trans (le_max_left _ _)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hf (norm_nonneg _)

private theorem integral_mul_deriv_eq_neg_integral_deriv_mul (f g : ChiralTestFn) :
    ∫ x : ℝ, f x * deriv (g : ℝ → ℝ) x = ∫ x : ℝ, (-deriv (f : ℝ → ℝ) x) * g x := by
  have h1 : Integrable (fun x : ℝ => f x * deriv (g : ℝ → ℝ) x) volume := by
    simpa only [derivSchwartz1D_apply] using integrable_schwartz_mul f (derivSchwartz1D g)
  have h2 : Integrable (fun x : ℝ => deriv (f : ℝ → ℝ) x * g x) volume := by
    simpa only [derivSchwartz1D_apply] using integrable_schwartz_mul (derivSchwartz1D f) g
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => f t * g t)
      (deriv (f : ℝ → ℝ) x * g x + f x * deriv (g : ℝ → ℝ) x) x := fun x =>
    f.differentiableAt.hasDerivAt.mul g.differentiableAt.hasDerivAt
  have hzero_lim (F : Filter ℝ) (hF : Tendsto (fun x : ℝ => |x|) F atTop) :
      Tendsto (fun x : ℝ => f x * g x) F (𝓝 0) := by
    obtain ⟨Cf, hCf⟩ := f.decay' 1 0
    obtain ⟨Cg, hCg⟩ := g.decay' 0 0
    let M : ℝ := max Cf 0 * max Cg 0
    have hbound : ∀ᶠ x in F, ‖f x * g x‖ ≤ M / |x| := by
      filter_upwards [(tendsto_atTop.mp hF) 1] with x hx
      have hxpos : 0 < |x| := lt_of_lt_of_le zero_lt_one hx
      have hfx : |x| * ‖f x‖ ≤ max Cf 0 := by
        have h := hCf x
        rw [pow_one, Real.norm_eq_abs, norm_iteratedFDeriv_zero] at h
        exact h.trans (le_max_left _ _)
      have hgx : ‖g x‖ ≤ max Cg 0 := by
        have h := hCg x
        rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
        exact h.trans (le_max_left _ _)
      rw [norm_mul, le_div_iff₀ hxpos]
      calc ‖f x‖ * ‖g x‖ * |x| = (|x| * ‖f x‖) * ‖g x‖ := by ring
        _ ≤ max Cf 0 * max Cg 0 := mul_le_mul hfx hgx (norm_nonneg _) (le_max_right _ _)
    have hdiv0 : Tendsto (fun x : ℝ => M / |x|) F (𝓝 0) :=
      tendsto_const_nhds.div_atTop hF
    refine squeeze_zero_norm' hbound hdiv0
  have htop : Tendsto (fun x : ℝ => f x * g x) atTop (𝓝 0) :=
    hzero_lim atTop (tendsto_abs_atTop_atTop)
  have hbot : Tendsto (fun x : ℝ => f x * g x) atBot (𝓝 0) :=
    hzero_lim atBot (tendsto_abs_atBot_atTop)
  have hint0 := MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv (h2.add h1) hbot htop
  rw [sub_self, integral_add h2 h1] at hint0
  have hneg : ∫ x : ℝ, (-deriv (f : ℝ → ℝ) x) * g x = -(∫ x : ℝ, deriv (f : ℝ → ℝ) x * g x) := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x => by ring)
  linarith

private theorem chiralOneParticleMap_neg (f : ChiralTestFn) :
    chiralOneParticleMap (-f) = -chiralOneParticleMap f := by
  apply Lp.ext
  filter_upwards [chiralOneParticleMap_coeFn (-f), chiralOneParticleMap_coeFn f,
    Lp.coeFn_neg (chiralOneParticleMap f)] with ξ h1 h2 h3
  rw [h1, h3, Pi.neg_apply, h2]
  have htc : toComplexSchwartz1D (-f) = -(toComplexSchwartz1D f) := by
    ext x
    change (((-f) x : ℝ) : ℂ) = -((f x : ℝ) : ℂ)
    simp
  change fourierInv (toComplexSchwartz1D (-f)) ξ = -fourierInv (toComplexSchwartz1D f) ξ
  rw [htc, ← neg_one_smul ℂ (toComplexSchwartz1D f), FourierTransform.fourierInv_smul,
    neg_one_smul]
  rfl

private theorem chiralOneParticleMap_add (f g : ChiralTestFn) :
    chiralOneParticleMap (f + g) = chiralOneParticleMap f + chiralOneParticleMap g := by
  apply Lp.ext
  filter_upwards [chiralOneParticleMap_coeFn (f + g), chiralOneParticleMap_coeFn f,
    chiralOneParticleMap_coeFn g,
    Lp.coeFn_add (chiralOneParticleMap f) (chiralOneParticleMap g)] with ξ hfg hf hg hadd
  rw [hfg, hadd, Pi.add_apply, hf, hg]
  have htc : toComplexSchwartz1D (f + g) = toComplexSchwartz1D f + toComplexSchwartz1D g := by
    ext x; simp [toComplexSchwartz1D_apply]
  change fourierInv (toComplexSchwartz1D (f + g)) ξ =
    fourierInv (toComplexSchwartz1D f) ξ + fourierInv (toComplexSchwartz1D g) ξ
  rw [htc, FourierTransform.fourierInv_add]
  rfl

private theorem chiralOneParticleMap_smul (c : ℝ) (f : ChiralTestFn) :
    chiralOneParticleMap (c • f) = (c : ℂ) • chiralOneParticleMap f := by
  apply Lp.ext
  filter_upwards [chiralOneParticleMap_coeFn (c • f), chiralOneParticleMap_coeFn f,
    Lp.coeFn_smul (c : ℂ) (chiralOneParticleMap f)] with ξ hcf hf hsm
  rw [hcf, hsm, Pi.smul_apply, hf]
  have htc : toComplexSchwartz1D (c • f) = (c : ℂ) • toComplexSchwartz1D f := by
    ext x; simp [toComplexSchwartz1D_apply]
  change fourierInv (toComplexSchwartz1D (c • f)) ξ =
    (c : ℂ) • fourierInv (toComplexSchwartz1D f) ξ
  rw [htc, FourierTransform.fourierInv_smul]
  rfl

private theorem chiralOneParticleMap_sub (f g : ChiralTestFn) :
    chiralOneParticleMap (f - g) = chiralOneParticleMap f - chiralOneParticleMap g := by
  rw [sub_eq_add_neg, chiralOneParticleMap_add, chiralOneParticleMap_neg, ← sub_eq_add_neg]

private theorem chiralOneParticleMap_sum {ι : Type*} (s : Finset ι) (F : ι → ChiralTestFn) :
    chiralOneParticleMap (∑ i ∈ s, F i) = ∑ i ∈ s, chiralOneParticleMap (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    apply Lp.ext
    filter_upwards [chiralOneParticleMap_coeFn 0,
      Lp.coeFn_zero ℂ 2 chiralMomentumMeasure] with ξ h0 hz
    rw [h0, hz]
    have htc : toComplexSchwartz1D 0 = 0 := by ext x; simp [toComplexSchwartz1D_apply]
    change fourierInv (toComplexSchwartz1D 0) ξ = 0
    rw [htc, ← zero_smul ℂ (0 : SchwartzMap ℝ ℂ), FourierTransform.fourierInv_smul, zero_smul]
    rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, chiralOneParticleMap_add, ih]

private theorem chiralOneParticleMap_inner_norm_sq_le (u v : ChiralTestFn) :
    4 * ‖inner ℂ (chiralOneParticleMap u) (chiralOneParticleMap v)‖ ^ 2 ≤
      (∫ x : ℝ, (deriv (u : ℝ → ℝ) x) ^ 2) * (∫ x : ℝ, (v x) ^ 2) := by
  let ψu : SchwartzMap ℝ ℂ := fourierInv (toComplexSchwartz1D (derivSchwartz1D u))
  let ψv : SchwartzMap ℝ ℂ := fourierInv (toComplexSchwartz1D v)
  have hsq_int (φ : SchwartzMap ℝ ℂ) : Integrable (fun ξ : ℝ => ‖φ ξ‖ ^ 2) volume := by
    obtain ⟨C, hC⟩ := φ.decay' 0 0
    refine (φ.integrable.norm.const_mul (max C 0)).mono'
      (φ.continuous.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
    have h0 : ‖φ ξ‖ ≤ max C 0 := by
      have h := hC ξ
      rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
      exact h.trans (le_max_left _ _)
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right h0 (norm_nonneg _)
  have hprod_int : Integrable (fun ξ : ℝ => ‖ψu ξ‖ * ‖ψv ξ‖) volume := by
    refine ((hsq_int ψu).add (hsq_int ψv)).mono'
      (ψu.continuous.norm.mul ψv.continuous.norm).aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    change ‖ψu ξ‖ * ‖ψv ξ‖ ≤ ‖ψu ξ‖ ^ 2 + ‖ψv ξ‖ ^ 2
    nlinarith [sq_nonneg (‖ψu ξ‖ - ‖ψv ξ‖), sq_nonneg ‖ψu ξ‖, sq_nonneg ‖ψv ξ‖]
  have hnorm_le : ‖inner ℂ (chiralOneParticleMap u) (chiralOneParticleMap v)‖ ≤
      ∫ ξ in Ioi (0 : ℝ), ‖ψu ξ‖ * ‖ψv ξ‖ := by
    rw [chiralOneParticle_inner_eq]
    have hcoe1 := ae_Ioi_of_ae_chiralMomentum (chiralOneParticleMap_coeFn u)
    have hcoe2 := ae_Ioi_of_ae_chiralMomentum (chiralOneParticleMap_coeFn v)
    have hcongr : ∫ ξ in Ioi (0 : ℝ),
        ((2 * Real.pi * ξ : ℝ) : ℂ) *
          (starRingEnd ℂ ((chiralOneParticleMap u : ℝ → ℂ) ξ) * (chiralOneParticleMap v : ℝ → ℂ) ξ) =
        ∫ ξ in Ioi (0 : ℝ),
          ((2 * Real.pi * ξ : ℝ) : ℂ) *
            (starRingEnd ℂ (chiralMomentumFn u ξ) * chiralMomentumFn v ξ) := by
      refine integral_congr_ae ?_
      filter_upwards [hcoe1, hcoe2] with ξ h1 h2
      rw [h1, h2]
    rw [hcongr]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine le_of_eq (setIntegral_congr_fun measurableSet_Ioi fun ξ hξ => ?_)
    have hξpos : 0 < ξ := hξ
    rw [norm_mul, norm_mul, Complex.norm_real, RCLike.norm_conj,
      Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * ξ), ← mul_assoc]
    congr 1
    change 2 * Real.pi * ξ * ‖chiralMomentumFn u ξ‖ = ‖chiralMomentumFn (derivSchwartz1D u) ξ‖
    rw [chiralMomentumFn_deriv u ξ, norm_mul, norm_mul, norm_neg, Complex.norm_real,
      Complex.norm_I, mul_one, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi * ξ)]
  let A : ℝ := ∫ ξ in Ioi (0 : ℝ), ‖ψu ξ‖ ^ 2
  let B : ℝ := ∫ ξ in Ioi (0 : ℝ), ‖ψv ξ‖ ^ 2
  let I : ℝ := ∫ ξ in Ioi (0 : ℝ), ‖ψu ξ‖ * ‖ψv ξ‖
  have hA_nn : 0 ≤ A := setIntegral_nonneg measurableSet_Ioi fun _ _ => sq_nonneg _
  have hB_nn : 0 ≤ B := setIntegral_nonneg measurableSet_Ioi fun _ _ => sq_nonneg _
  have hI_nn : 0 ≤ I := setIntegral_nonneg measurableSet_Ioi fun _ _ =>
    mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hcs : I ^ 2 ≤ A * B := by
    have hquad (t : ℝ) : 0 ≤ t ^ 2 * A + 2 * t * I + B := by
      have hnonneg : 0 ≤ ∫ ξ in Ioi (0 : ℝ), (t * ‖ψu ξ‖ + ‖ψv ξ‖) ^ 2 :=
        setIntegral_nonneg measurableSet_Ioi fun _ _ => sq_nonneg _
      have hexp : ∫ ξ in Ioi (0 : ℝ), (t * ‖ψu ξ‖ + ‖ψv ξ‖) ^ 2 =
          t ^ 2 * A + 2 * t * I + B := by
        have h1 : IntegrableOn (fun ξ => t ^ 2 * ‖ψu ξ‖ ^ 2) (Ioi (0 : ℝ)) volume :=
          (hsq_int ψu).integrableOn.const_mul _
        have h2 : IntegrableOn (fun ξ => 2 * t * (‖ψu ξ‖ * ‖ψv ξ‖)) (Ioi (0 : ℝ)) volume :=
          hprod_int.integrableOn.const_mul _
        have h3 : IntegrableOn (fun ξ => ‖ψv ξ‖ ^ 2) (Ioi (0 : ℝ)) volume :=
          (hsq_int ψv).integrableOn
        have h12 : IntegrableOn (fun ξ => t ^ 2 * ‖ψu ξ‖ ^ 2 + 2 * t * (‖ψu ξ‖ * ‖ψv ξ‖))
            (Ioi (0 : ℝ)) volume := h1.add h2
        have hpt : ∀ ξ : ℝ, (t * ‖ψu ξ‖ + ‖ψv ξ‖) ^ 2 =
            (t ^ 2 * ‖ψu ξ‖ ^ 2 + 2 * t * (‖ψu ξ‖ * ‖ψv ξ‖)) + ‖ψv ξ‖ ^ 2 := fun ξ => by ring
        simp_rw [hpt]
        rw [integral_add h12 h3, integral_add h1 h2, integral_const_mul, integral_const_mul]
      linarith
    by_cases hA0 : A = 0
    · have hI0 : I = 0 := by
        by_contra hIne
        have hneg := hquad (-(B + 1) / (2 * I))
        rw [hA0, mul_zero, zero_add] at hneg
        have hsimp : 2 * (-(B + 1) / (2 * I)) * I = -(B + 1) := by field_simp [hIne]
        linarith
      rw [hI0, hA0]; norm_num
    · have hApos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      have hmin := hquad (-I / A)
      have hsimp : (-I / A) ^ 2 * A + 2 * (-I / A) * I + B = (A * B - I ^ 2) / A := by
        field_simp [hApos.ne']; ring
      rw [hsimp, div_nonneg_iff] at hmin
      rcases hmin with ⟨hnum, _⟩ | ⟨_, hden⟩
      · linarith
      · linarith
  have hA_eq : A = (1 / 2) * ∫ x : ℝ, (deriv (u : ℝ → ℝ) x) ^ 2 := by
    have heven : ∀ ξ : ℝ, ‖ψu (-ξ)‖ ^ 2 = ‖ψu ξ‖ ^ 2 := fun ξ => by
      change ‖chiralMomentumFn (derivSchwartz1D u) (-ξ)‖ ^ 2 =
        ‖chiralMomentumFn (derivSchwartz1D u) ξ‖ ^ 2
      rw [chiralMomentumFn_neg, RCLike.norm_conj]
    dsimp only [A]
    rw [integral_Ioi_of_even (hsq_int ψu) heven,
      SchwartzMap.integral_norm_sq_fourierInv (toComplexSchwartz1D (derivSchwartz1D u))]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [toComplexSchwartz1D_apply, derivSchwartz1D_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hB_eq : B = (1 / 2) * ∫ x : ℝ, (v x) ^ 2 := by
    have heven : ∀ ξ : ℝ, ‖ψv (-ξ)‖ ^ 2 = ‖ψv ξ‖ ^ 2 := fun ξ => by
      change ‖chiralMomentumFn v (-ξ)‖ ^ 2 = ‖chiralMomentumFn v ξ‖ ^ 2
      rw [chiralMomentumFn_neg, RCLike.norm_conj]
    dsimp only [B]
    rw [integral_Ioi_of_even (hsq_int ψv) heven,
      SchwartzMap.integral_norm_sq_fourierInv (toComplexSchwartz1D v)]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [toComplexSchwartz1D_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hsq : ‖inner ℂ (chiralOneParticleMap u) (chiralOneParticleMap v)‖ ^ 2 ≤ I ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  have hfin : ‖inner ℂ (chiralOneParticleMap u) (chiralOneParticleMap v)‖ ^ 2 ≤ A * B :=
    hsq.trans hcs
  rw [hA_eq, hB_eq] at hfin
  linarith

private def dyadicTerm (g φ : ChiralTestFn) (hφ : HasCompactSupport (φ : ℝ → ℝ))
    (x₀ : ℝ) (k : ℕ) : ChiralTestFn :=
  let s : ℝ := (2 : ℝ) ^ k
  have hs : s ≠ 0 := pow_ne_zero k two_ne_zero
  let hfun : ℝ → ℝ := fun x => g x * φ (s * (x - x₀))
  have hcs : HasCompactSupport hfun := by
    obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall 0 |>.mp hφ.isCompact.isBounded
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall x₀ (|R| + 1)) fun x hx => ?_
    rw [Function.mem_support] at hx
    have hφnz : φ (s * (x - x₀)) ≠ 0 := right_ne_zero_of_mul hx
    have hmem := hR (subset_tsupport _ hφnz)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_mul,
      abs_of_pos (pow_pos two_pos k)] at hmem
    rw [Metric.mem_closedBall, dist_eq_norm, Real.norm_eq_abs]
    have hs1 : (1 : ℝ) ≤ s := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hle : |x - x₀| ≤ s * |x - x₀| := le_mul_of_one_le_left (abs_nonneg _) hs1
    linarith [le_abs_self R]
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) hfun :=
    g.smooth'.mul (φ.smooth'.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  hcs.toSchwartzMap hsmooth

private theorem dyadicTerm_apply (g φ : ChiralTestFn) (hφ : HasCompactSupport (φ : ℝ → ℝ))
    (x₀ : ℝ) (k : ℕ) (x : ℝ) :
    dyadicTerm g φ hφ x₀ k x = g x * φ ((2 : ℝ) ^ k * (x - x₀)) := rfl

private def dyadicAvg (g φ : ChiralTestFn) (hφ : HasCompactSupport (φ : ℝ → ℝ))
    (x₀ : ℝ) (n : ℕ) : ChiralTestFn :=
  (((n : ℝ) + 1)⁻¹) • ∑ k ∈ Finset.range (n + 1), dyadicTerm g φ hφ x₀ k

private theorem dyadicAvg_apply (g φ : ChiralTestFn) (hφ : HasCompactSupport (φ : ℝ → ℝ))
    (x₀ : ℝ) (n : ℕ) (x : ℝ) :
    dyadicAvg g φ hφ x₀ n x =
      (((n : ℝ) + 1)⁻¹) * ∑ k ∈ Finset.range (n + 1), g x * φ ((2 : ℝ) ^ k * (x - x₀)) := by
  unfold dyadicAvg
  simp only [smul_apply, smul_eq_mul, sum_apply, dyadicTerm_apply]

private theorem tendsto_chiralOneParticleMap_dyadicAvg (g φ : ChiralTestFn)
    (hφ : HasCompactSupport (φ : ℝ → ℝ)) (x₀ : ℝ) :
    Tendsto (fun n : ℕ => chiralOneParticleMap (dyadicAvg g φ hφ x₀ n)) atTop (𝓝 0) := by
  obtain ⟨R₀, hR₀⟩ := Metric.isBounded_iff_subset_closedBall 0 |>.mp hφ.isCompact.isBounded
  let R : ℝ := max R₀ 1
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hφ_supp : ∀ t : ℝ, t ∈ tsupport (φ : ℝ → ℝ) → |t| ≤ R := fun t ht => by
    have h := hR₀ ht
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  obtain ⟨Cg, hCg⟩ := g.decay' 0 0
  obtain ⟨Cg', hCg'⟩ := (derivSchwartz1D g).decay' 0 0
  obtain ⟨Cφ, hCφ⟩ := φ.decay' 0 0
  obtain ⟨Cφ', hCφ'⟩ := (derivSchwartz1D φ).decay' 0 0
  let Mg : ℝ := max Cg 0
  let Mg' : ℝ := max Cg' 0
  let Mφ : ℝ := max Cφ 0
  let Mφ' : ℝ := max Cφ' 0
  have hMg : ∀ x : ℝ, |g x| ≤ Mg := fun x => by
    have h := hCg x; rw [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  have hMg' : ∀ x : ℝ, |deriv (g : ℝ → ℝ) x| ≤ Mg' := fun x => by
    have h := hCg' x; rw [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    rw [← derivSchwartz1D_apply]
    exact h.trans (le_max_left _ _)
  have hMφ : ∀ t : ℝ, |φ t| ≤ Mφ := fun t => by
    have h := hCφ t; rw [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  have hMφ' : ∀ t : ℝ, |deriv (φ : ℝ → ℝ) t| ≤ Mφ' := fun t => by
    have h := hCφ' t; rw [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    rw [← derivSchwartz1D_apply]
    exact h.trans (le_max_left _ _)
  let A : ℝ := Mg * Mφ
  let B : ℝ := Mg' * Mφ + Mg * Mφ'
  have hAnn : 0 ≤ A := mul_nonneg (le_max_right _ _) (le_max_right _ _)
  have hBnn : 0 ≤ B := add_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _))
    (mul_nonneg (le_max_right _ _) (le_max_right _ _))
  have hL2_val (k : ℕ) :
      ∫ x : ℝ, (dyadicTerm g φ hφ x₀ k x) ^ 2 ≤ (2 * R * A ^ 2) * ((2 : ℝ) ^ k)⁻¹ := by
    let r : ℝ := R * ((2 : ℝ) ^ k)⁻¹
    have hrnn : 0 ≤ r := by positivity
    let I : Set ℝ := Icc (x₀ - r) (x₀ + r)
    have hzero_out : ∀ x ∉ I, (dyadicTerm g φ hφ x₀ k x) ^ 2 = 0 := by
      intro x hx
      rw [dyadicTerm_apply]
      have hφ0 : φ ((2 : ℝ) ^ k * (x - x₀)) = 0 := by
        by_contra hnz
        have hle := hφ_supp _ (subset_tsupport _ hnz)
        rw [abs_mul, abs_of_pos (pow_pos two_pos k)] at hle
        have hdx : |x - x₀| ≤ r := by
          dsimp only [r]
          rw [mul_comm, ← div_eq_inv_mul, le_div_iff₀ (pow_pos two_pos k), mul_comm]
          exact hle
        rw [abs_le] at hdx
        exact hx ⟨by linarith, by linarith⟩
      rw [hφ0, mul_zero, zero_pow two_ne_zero]
    have hpt_le : ∀ x : ℝ, (dyadicTerm g φ hφ x₀ k x) ^ 2 ≤ I.indicator (fun _ => A ^ 2) x := by
      intro x
      by_cases hx : x ∈ I
      · rw [indicator_of_mem hx, dyadicTerm_apply, ← sq_abs, abs_mul]
        exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          (mul_le_mul (hMg x) (hMφ _) (abs_nonneg _) (le_max_right _ _)) 2
      · rw [indicator_of_notMem hx, hzero_out x hx]
    have hint_lhs : Integrable (fun x : ℝ => (dyadicTerm g φ hφ x₀ k x) ^ 2) volume := by
      simpa only [sq] using integrable_schwartz_mul (dyadicTerm g φ hφ x₀ k) (dyadicTerm g φ hφ x₀ k)
    have hint_rhs : Integrable (I.indicator (fun _ : ℝ => A ^ 2)) volume :=
      (integrable_indicator_iff measurableSet_Icc).mpr
        (integrableOn_const (hs := measure_Icc_lt_top.ne))
    have hle := integral_mono hint_lhs hint_rhs hpt_le
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
      Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at hle
    refine hle.trans_eq ?_
    dsimp only [r]; ring
  have hL2_deriv (k : ℕ) :
      ∫ x : ℝ, (deriv (dyadicTerm g φ hφ x₀ k : ℝ → ℝ) x) ^ 2 ≤ (2 * R * B ^ 2) * (2 : ℝ) ^ k := by
    let r : ℝ := R * ((2 : ℝ) ^ k)⁻¹
    have hrnn : 0 ≤ r := by positivity
    let I : Set ℝ := Icc (x₀ - r) (x₀ + r)
    have hderiv_eq (x : ℝ) : deriv (dyadicTerm g φ hφ x₀ k : ℝ → ℝ) x =
        deriv (g : ℝ → ℝ) x * φ ((2 : ℝ) ^ k * (x - x₀)) +
        g x * ((2 : ℝ) ^ k * deriv (φ : ℝ → ℝ) ((2 : ℝ) ^ k * (x - x₀))) := by
      have h1 : HasDerivAt (g : ℝ → ℝ) (deriv (g : ℝ → ℝ) x) x := g.differentiableAt.hasDerivAt
      have hlin : HasDerivAt (fun t : ℝ => (2 : ℝ) ^ k * (t - x₀)) ((2 : ℝ) ^ k) x := by
        simpa only [mul_one] using ((hasDerivAt_id' x).sub_const x₀).const_mul ((2 : ℝ) ^ k)
      have h2 : HasDerivAt (fun t : ℝ => φ ((2 : ℝ) ^ k * (t - x₀)))
          (deriv (φ : ℝ → ℝ) ((2 : ℝ) ^ k * (x - x₀)) * (2 : ℝ) ^ k) x :=
        φ.differentiableAt.hasDerivAt.comp x hlin
      have hmul := h1.mul h2
      change deriv ((g : ℝ → ℝ) * fun t : ℝ => φ ((2 : ℝ) ^ k * (t - x₀))) x = _
      rw [hmul.deriv]
      ring
    have hzero_out : ∀ x ∉ I, (deriv (dyadicTerm g φ hφ x₀ k : ℝ → ℝ) x) ^ 2 = 0 := by
      intro x hx
      have hnot_tsupp : x ∉ tsupport (dyadicTerm g φ hφ x₀ k : ℝ → ℝ) := by
        intro hm
        have hsub : tsupport (dyadicTerm g φ hφ x₀ k : ℝ → ℝ) ⊆ I :=
          closure_minimal (fun y hy => by
            rw [Function.mem_support, dyadicTerm_apply] at hy
            have hle := hφ_supp _ (subset_tsupport _ (right_ne_zero_of_mul hy))
            rw [abs_mul, abs_of_pos (pow_pos two_pos k)] at hle
            have hdx : |y - x₀| ≤ r := by
              dsimp only [r]
              rw [mul_comm, ← div_eq_inv_mul, le_div_iff₀ (pow_pos two_pos k), mul_comm]
              exact hle
            rw [abs_le] at hdx
            exact ⟨by linarith, by linarith⟩) isClosed_Icc
        exact hx (hsub hm)
      have hzeq : (dyadicTerm g φ hφ x₀ k : ℝ → ℝ) =ᶠ[𝓝 x] fun _ => 0 :=
        notMem_tsupport_iff_eventuallyEq.mp hnot_tsupp
      rw [hzeq.deriv_eq, deriv_const, zero_pow two_ne_zero]
    have hpt_le : ∀ x : ℝ, (deriv (dyadicTerm g φ hφ x₀ k : ℝ → ℝ) x) ^ 2 ≤
        I.indicator (fun _ => (B * (2 : ℝ) ^ k) ^ 2) x := by
      intro x
      by_cases hx : x ∈ I
      · rw [indicator_of_mem hx, hderiv_eq x, ← sq_abs]
        have hs1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
        have hbound : |deriv (g : ℝ → ℝ) x * φ ((2 : ℝ) ^ k * (x - x₀)) +
            g x * ((2 : ℝ) ^ k * deriv (φ : ℝ → ℝ) ((2 : ℝ) ^ k * (x - x₀)))| ≤
            B * (2 : ℝ) ^ k := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (pow_pos two_pos k : (0 : ℝ) < (2 : ℝ) ^ k)]
          have h1 : |deriv (g : ℝ → ℝ) x| * |φ ((2 : ℝ) ^ k * (x - x₀))| ≤
              (Mg' * Mφ) * (2 : ℝ) ^ k := by
            calc |deriv (g : ℝ → ℝ) x| * |φ ((2 : ℝ) ^ k * (x - x₀))|
                ≤ Mg' * Mφ := mul_le_mul (hMg' x) (hMφ _) (abs_nonneg _) (le_max_right _ _)
              _ ≤ (Mg' * Mφ) * (2 : ℝ) ^ k :=
                le_mul_of_one_le_right (mul_nonneg (le_max_right _ _) (le_max_right _ _)) hs1
          have h2 : |g x| * ((2 : ℝ) ^ k * |deriv (φ : ℝ → ℝ) ((2 : ℝ) ^ k * (x - x₀))|) ≤
              (Mg * Mφ') * (2 : ℝ) ^ k := by
            have h2a := mul_le_mul (hMg x) (hMφ' ((2 : ℝ) ^ k * (x - x₀))) (abs_nonneg _) (le_max_right _ _)
            calc |g x| * ((2 : ℝ) ^ k * |deriv (φ : ℝ → ℝ) ((2 : ℝ) ^ k * (x - x₀))|)
                = (|g x| * |deriv (φ : ℝ → ℝ) ((2 : ℝ) ^ k * (x - x₀))|) * (2 : ℝ) ^ k := by ring
              _ ≤ (Mg * Mφ') * (2 : ℝ) ^ k :=
                mul_le_mul_of_nonneg_right h2a (pow_pos two_pos k).le
          dsimp only [B]
          linarith
        exact pow_le_pow_left₀ (abs_nonneg _) hbound 2
      · rw [indicator_of_notMem hx, hzero_out x hx]
    have hint_lhs : Integrable (fun x : ℝ => (deriv (dyadicTerm g φ hφ x₀ k : ℝ → ℝ) x) ^ 2) volume := by
      simpa only [sq, derivSchwartz1D_apply] using
        integrable_schwartz_mul (derivSchwartz1D (dyadicTerm g φ hφ x₀ k))
          (derivSchwartz1D (dyadicTerm g φ hφ x₀ k))
    have hint_rhs : Integrable (I.indicator (fun _ : ℝ => (B * (2 : ℝ) ^ k) ^ 2)) volume :=
      (integrable_indicator_iff measurableSet_Icc).mpr
        (integrableOn_const (hs := measure_Icc_lt_top.ne))
    have hle := integral_mono hint_lhs hint_rhs hpt_le
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
      Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at hle
    refine hle.trans_eq ?_
    dsimp only [r]
    have h2ne : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
    field_simp [h2ne]
    ring
  let C : ℝ := R * A * B
  have hCnn : 0 ≤ C := by positivity
  let q : ℝ := (Real.sqrt 2)⁻¹
  have hq0 : 0 < q := inv_pos.mpr (Real.sqrt_pos.mpr two_pos)
  have hq1 : q < 1 := by
    dsimp only [q]
    rw [inv_lt_one_iff₀]
    right
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hgram (j k : ℕ) :
      ‖inner ℂ (chiralOneParticleMap (dyadicTerm g φ hφ x₀ j))
        (chiralOneParticleMap (dyadicTerm g φ hφ x₀ k))‖ ≤ C * q ^ Nat.dist j k := by
    have hle_case {a b : ℕ} (hab : a ≤ b) :
        ‖inner ℂ (chiralOneParticleMap (dyadicTerm g φ hφ x₀ a))
          (chiralOneParticleMap (dyadicTerm g φ hφ x₀ b))‖ ≤ C * q ^ (b - a) := by
      have hsq := chiralOneParticleMap_inner_norm_sq_le
        (dyadicTerm g φ hφ x₀ a) (dyadicTerm g φ hφ x₀ b)
      have h1 := hL2_deriv a
      have h2 := hL2_val b
      have hnn1 : 0 ≤ ∫ x : ℝ, (deriv (dyadicTerm g φ hφ x₀ a : ℝ → ℝ) x) ^ 2 :=
        integral_nonneg fun _ => sq_nonneg _
      have hnn2 : 0 ≤ ∫ x : ℝ, (dyadicTerm g φ hφ x₀ b x) ^ 2 :=
        integral_nonneg fun _ => sq_nonneg _
      have hprod := mul_le_mul h1 h2 hnn2 (by positivity)
      have hpow : (2 : ℝ) ^ a * ((2 : ℝ) ^ b)⁻¹ = (q ^ (b - a)) ^ 2 := by
        have hq2 : q ^ 2 = (2 : ℝ)⁻¹ := by
          dsimp only [q]; rw [inv_pow, Real.sq_sqrt (by norm_num)]
        rw [← pow_mul, mul_comm (b - a) 2, pow_mul, hq2, inv_pow,
          ← div_eq_mul_inv, div_eq_iff (pow_ne_zero b two_ne_zero)]
        have hsplit : (2 : ℝ) ^ b = (2 : ℝ) ^ a * (2 : ℝ) ^ (b - a) := by
          rw [← pow_add, Nat.add_sub_of_le hab]
        rw [hsplit]
        field_simp [pow_ne_zero (b - a) two_ne_zero]
      have hbound_sq : ‖inner ℂ (chiralOneParticleMap (dyadicTerm g φ hφ x₀ a))
          (chiralOneParticleMap (dyadicTerm g φ hφ x₀ b))‖ ^ 2 ≤ (C * q ^ (b - a)) ^ 2 := by
        have hrhs : (2 * R * B ^ 2 * (2 : ℝ) ^ a) * (2 * R * A ^ 2 * ((2 : ℝ) ^ b)⁻¹) =
            4 * (C * q ^ (b - a)) ^ 2 := by
          calc (2 * R * B ^ 2 * (2 : ℝ) ^ a) * (2 * R * A ^ 2 * ((2 : ℝ) ^ b)⁻¹)
              = 4 * (R * A * B) ^ 2 * ((2 : ℝ) ^ a * ((2 : ℝ) ^ b)⁻¹) := by ring
            _ = 4 * (C * q ^ (b - a)) ^ 2 := by rw [hpow]; dsimp only [C]; ring
        linarith
      nlinarith [norm_nonneg (inner ℂ (chiralOneParticleMap (dyadicTerm g φ hφ x₀ a))
          (chiralOneParticleMap (dyadicTerm g φ hφ x₀ b))),
        mul_nonneg hCnn (pow_nonneg hq0.le (b - a))]
    by_cases hjk : j ≤ k
    · simpa only [Nat.dist_eq_sub_of_le hjk] using hle_case hjk
    · have hkj : k ≤ j := le_of_not_ge hjk
      rw [← inner_conj_symm, RCLike.norm_conj, Nat.dist_eq_sub_of_le_right hkj]
      exact hle_case hkj
  have hnorm_sq_bound (n : ℕ) :
      ‖chiralOneParticleMap (dyadicAvg g φ hφ x₀ n)‖ ^ 2 ≤
        (2 * C / (1 - q)) / ((n : ℝ) + 1) := by
    have havg_eq : chiralOneParticleMap (dyadicAvg g φ hφ x₀ n) =
        ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) •
          ∑ k ∈ Finset.range (n + 1), chiralOneParticleMap (dyadicTerm g φ hφ x₀ k) := by
      unfold dyadicAvg
      rw [chiralOneParticleMap_smul, chiralOneParticleMap_sum]
    rw [havg_eq, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
    have hsum_sq : ‖∑ k ∈ Finset.range (n + 1), chiralOneParticleMap (dyadicTerm g φ hφ x₀ k)‖ ^ 2 ≤
        ((n : ℝ) + 1) * (2 * C / (1 - q)) := by
      have hre : ‖∑ k ∈ Finset.range (n + 1), chiralOneParticleMap (dyadicTerm g φ hφ x₀ k)‖ ^ 2 =
          (∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
            inner ℂ (chiralOneParticleMap (dyadicTerm g φ hφ x₀ j))
              (chiralOneParticleMap (dyadicTerm g φ hφ x₀ k))).re := by
        have hc := inner_self_eq_norm_sq_to_K (𝕜 := ℂ)
          (∑ k ∈ Finset.range (n + 1), chiralOneParticleMap (dyadicTerm g φ hφ x₀ k))
        rw [← RCLike.ofReal_pow, sum_inner] at hc
        simp_rw [inner_sum] at hc
        have hcr := congrArg (RCLike.re (K := ℂ)) hc
        rw [RCLike.ofReal_re] at hcr
        exact hcr.symm
      rw [hre]
      refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
      have hrow (j : ℕ) :
          ‖∑ k ∈ Finset.range (n + 1),
              inner ℂ (chiralOneParticleMap (dyadicTerm g φ hφ x₀ j))
                (chiralOneParticleMap (dyadicTerm g φ hφ x₀ k))‖ ≤ 2 * C / (1 - q) := by
        refine (norm_sum_le _ _).trans ?_
        have h1 : ∑ k ∈ Finset.range (n + 1),
            ‖inner ℂ (chiralOneParticleMap (dyadicTerm g φ hφ x₀ j))
              (chiralOneParticleMap (dyadicTerm g φ hφ x₀ k))‖ ≤
            ∑ k ∈ Finset.range (n + 1), C * q ^ Nat.dist j k :=
          Finset.sum_le_sum fun k _ => hgram j k
        refine h1.trans ?_
        rw [← Finset.mul_sum]
        have hgeom : ∑ k ∈ Finset.range (n + 1), q ^ Nat.dist j k ≤ 2 / (1 - q) := by
          let S1 := (Finset.range (n + 1)).filter (fun k => k ≤ j)
          let S2 := (Finset.range (n + 1)).filter (fun k => j < k)
          have hsplit : ∑ k ∈ Finset.range (n + 1), q ^ Nat.dist j k =
              (∑ k ∈ S1, q ^ Nat.dist j k) + (∑ k ∈ S2, q ^ Nat.dist j k) := by
            rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun k => k ≤ j)]
            congr 1
            refine Finset.sum_congr (by ext k; simp [S2]) fun _ _ => rfl
          have hgeom_bound (N : ℕ) : ∑ m ∈ Finset.range N, q ^ m ≤ 1 / (1 - q) := by
            rw [geom_sum_eq hq1.ne]
            have h1q : 0 < 1 - q := sub_pos.mpr hq1
            have hrew : (q ^ N - 1) / (q - 1) = (1 - q ^ N) / (1 - q) := by
              rw [← neg_div_neg_eq]; congr 1 <;> ring
            rw [hrew]
            exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0.le N]) h1q.le
          have hS1 : ∑ k ∈ S1, q ^ Nat.dist j k ≤ 1 / (1 - q) := by
            have hinj : Set.InjOn (fun k => j - k) (S1 : Set ℕ) := by
              intro a ha b hb heq
              have ha' : a ≤ j := (Finset.mem_filter.mp ha).2
              have hb' : b ≤ j := (Finset.mem_filter.mp hb).2
              have hsub : j - a = j - b := heq
              omega
            have hsub : S1.image (fun k => j - k) ⊆ Finset.range (j + 1) := by
              intro m hm
              obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
              have hk' : k ≤ j := (Finset.mem_filter.mp hk).2
              exact Finset.mem_range.mpr (by omega)
            have heq : ∑ k ∈ S1, q ^ Nat.dist j k = ∑ m ∈ S1.image (fun k => j - k), q ^ m := by
              rw [Finset.sum_image hinj]
              refine Finset.sum_congr rfl fun k hk => ?_
              rw [Nat.dist_eq_sub_of_le_right (Finset.mem_filter.mp hk).2]
            rw [heq]
            exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
              pow_nonneg hq0.le _).trans (hgeom_bound (j + 1))
          have hS2 : ∑ k ∈ S2, q ^ Nat.dist j k ≤ 1 / (1 - q) := by
            have hinj : Set.InjOn (fun k => k - j) (S2 : Set ℕ) := by
              intro a ha b hb heq
              have ha' : j < a := (Finset.mem_filter.mp ha).2
              have hb' : j < b := (Finset.mem_filter.mp hb).2
              have hsub : a - j = b - j := heq
              omega
            have hsub : S2.image (fun k => k - j) ⊆ Finset.range (n + 1) := by
              intro m hm
              obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
              have hk' : k < n + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
              exact Finset.mem_range.mpr (by omega)
            have heq : ∑ k ∈ S2, q ^ Nat.dist j k = ∑ m ∈ S2.image (fun k => k - j), q ^ m := by
              rw [Finset.sum_image hinj]
              refine Finset.sum_congr rfl fun k hk => ?_
              rw [Nat.dist_eq_sub_of_le (le_of_lt (Finset.mem_filter.mp hk).2)]
            rw [heq]
            exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
              pow_nonneg hq0.le _).trans (hgeom_bound (n + 1))
          calc ∑ k ∈ Finset.range (n + 1), q ^ Nat.dist j k
              = (∑ k ∈ S1, q ^ Nat.dist j k) + (∑ k ∈ S2, q ^ Nat.dist j k) := hsplit
            _ ≤ 1 / (1 - q) + 1 / (1 - q) := add_le_add hS1 hS2
            _ = 2 / (1 - q) := by ring
        calc C * ∑ k ∈ Finset.range (n + 1), q ^ Nat.dist j k
            ≤ C * (2 / (1 - q)) := mul_le_mul_of_nonneg_left hgeom hCnn
          _ = 2 * C / (1 - q) := by ring
      calc ∑ j ∈ Finset.range (n + 1),
              ‖∑ k ∈ Finset.range (n + 1),
                inner ℂ (chiralOneParticleMap (dyadicTerm g φ hφ x₀ j))
                  (chiralOneParticleMap (dyadicTerm g φ hφ x₀ k))‖
          ≤ ∑ _j ∈ Finset.range (n + 1), (2 * C / (1 - q)) := Finset.sum_le_sum fun j _ => hrow j
        _ = ((n : ℝ) + 1) * (2 * C / (1 - q)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    calc (((n : ℝ) + 1)⁻¹) ^ 2 *
          ‖∑ k ∈ Finset.range (n + 1), chiralOneParticleMap (dyadicTerm g φ hφ x₀ k)‖ ^ 2
        ≤ (((n : ℝ) + 1)⁻¹) ^ 2 * (((n : ℝ) + 1) * (2 * C / (1 - q))) :=
          mul_le_mul_of_nonneg_left hsum_sq (sq_nonneg _)
      _ = (2 * C / (1 - q)) / ((n : ℝ) + 1) := by field_simp [hnpos.ne']
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsq_tend : Tendsto (fun n : ℕ => ‖chiralOneParticleMap (dyadicAvg g φ hφ x₀ n)‖ ^ 2)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun n => sq_nonneg _) hnorm_sq_bound ?_
    simpa only [mul_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 * C / (1 - q))).congr
      fun n => by ring
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hsq_tend

private theorem segalUnitaryGroup_tendsto_apply_generic {h : Type*} [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] [CompleteSpace h]
    (hdense : Dense ((Submodule.span ℂ (Set.range (expVec (h := h))) :
      Submodule ℂ (BoseFockSpace h)) : Set (BoseFockSpace h)))
    {v : ℕ → h} {v₀ : h} (hv : Tendsto v atTop (𝓝 v₀)) (t : ℝ) (x : BoseFockSpace h) :
    Tendsto (fun n : ℕ => ((segalUnitaryGroup (v n)).U t).toClm x)
      atTop (𝓝 (((segalUnitaryGroup v₀).U t).toClm x)) := by
  have hexp_tend (w : h) :
      Tendsto (fun n : ℕ => ((segalUnitaryGroup (v n)).U t).toClm (expVec w))
        atTop (𝓝 (((segalUnitaryGroup v₀).U t).toClm (expVec w))) := by
    simp_rw [segalUnitaryGroup_expVec]
    have hnorm_t : Tendsto (fun n : ℕ => ‖v n‖) atTop (𝓝 ‖v₀‖) := hv.norm
    have hinner_t : Tendsto (fun n : ℕ => inner ℂ (v n) w) atTop (𝓝 (inner ℂ v₀ w)) :=
      hv.inner tendsto_const_nhds
    have hcoeff : Tendsto (fun n : ℕ => Complex.exp
        (((-(t ^ 2 / 2 * ‖v n‖ ^ 2) : ℝ) : ℂ) + Complex.I * (t : ℂ) * inner ℂ (v n) w))
        atTop (𝓝 (Complex.exp
        (((-(t ^ 2 / 2 * ‖v₀‖ ^ 2) : ℝ) : ℂ) + Complex.I * (t : ℂ) * inner ℂ v₀ w))) := by
      refine Complex.continuous_exp.continuousAt.tendsto.comp ?_
      have h1 : Tendsto (fun n : ℕ => ((-(t ^ 2 / 2 * ‖v n‖ ^ 2) : ℝ) : ℂ)) atTop
          (𝓝 (((-(t ^ 2 / 2 * ‖v₀‖ ^ 2) : ℝ) : ℂ))) :=
        (Complex.continuous_ofReal.tendsto _).comp
          (((hnorm_t.pow 2).const_mul (t ^ 2 / 2)).neg)
      have h2 : Tendsto (fun n : ℕ => Complex.I * (t : ℂ) * inner ℂ (v n) w) atTop
          (𝓝 (Complex.I * (t : ℂ) * inner ℂ v₀ w)) :=
        hinner_t.const_mul (Complex.I * (t : ℂ))
      exact h1.add h2
    have hvec : Tendsto (fun n : ℕ => expVec (w + (Complex.I * (t : ℂ)) • v n)) atTop
        (𝓝 (expVec (w + (Complex.I * (t : ℂ)) • v₀))) :=
      (continuous_expVec.tendsto _).comp
        (tendsto_const_nhds.add (tendsto_const_nhds.smul hv))
    exact hcoeff.smul hvec
  have hspan (z : BoseFockSpace h) (hz : z ∈ Submodule.span ℂ (Set.range (expVec (h := h)))) :
      Tendsto (fun n : ℕ => ((segalUnitaryGroup (v n)).U t).toClm z)
        atTop (𝓝 (((segalUnitaryGroup v₀).U t).toClm z)) := by
    induction hz using Submodule.span_induction with
    | mem y hy => obtain ⟨w, rfl⟩ := hy; exact hexp_tend w
    | zero => simpa only [map_zero] using tendsto_const_nhds
    | add a b _ _ iha ihb => simpa only [map_add] using iha.add ihb
    | smul c a _ ih => simpa only [map_smul] using ih.const_smul c
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨z, hz, hzx⟩ := hdense.exists_dist_lt x (show 0 < ε / 3 by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hspan z hz) (ε / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm] at hzx ⊢
  have h1 : ‖((segalUnitaryGroup (v n)).U t).toClm x - ((segalUnitaryGroup (v n)).U t).toClm z‖ =
      ‖x - z‖ := by
    rw [← map_sub, segalUnitaryGroup_norm]
  have h2 : ‖((segalUnitaryGroup v₀).U t).toClm z - ((segalUnitaryGroup v₀).U t).toClm x‖ =
      ‖x - z‖ := by
    rw [← map_sub, segalUnitaryGroup_norm, norm_sub_rev]
  have h3 : ‖((segalUnitaryGroup (v n)).U t).toClm z - ((segalUnitaryGroup v₀).U t).toClm z‖ < ε / 3 := by
    simpa only [dist_eq_norm] using hN n hn
  have htri : ‖((segalUnitaryGroup (v n)).U t).toClm x - ((segalUnitaryGroup v₀).U t).toClm x‖ ≤
      ‖((segalUnitaryGroup (v n)).U t).toClm x - ((segalUnitaryGroup (v n)).U t).toClm z‖ +
      ‖((segalUnitaryGroup (v n)).U t).toClm z - ((segalUnitaryGroup v₀).U t).toClm z‖ +
      ‖((segalUnitaryGroup v₀).U t).toClm z - ((segalUnitaryGroup v₀).U t).toClm x‖ := by
    have hstep1 := norm_sub_le_norm_sub_add_norm_sub
      (((segalUnitaryGroup (v n)).U t).toClm x)
      (((segalUnitaryGroup (v n)).U t).toClm z)
      (((segalUnitaryGroup v₀).U t).toClm x)
    have hstep2 := norm_sub_le_norm_sub_add_norm_sub
      (((segalUnitaryGroup (v n)).U t).toClm z)
      (((segalUnitaryGroup v₀).U t).toClm z)
      (((segalUnitaryGroup v₀).U t).toClm x)
    linarith
  linarith

private theorem segalUnitaryGroup_tendsto_apply {v : ℕ → ChiralOneParticleSpace}
    {v₀ : ChiralOneParticleSpace} (hv : Tendsto v atTop (𝓝 v₀)) (t : ℝ) (x : ChiralFockSpace) :
    Tendsto (fun n : ℕ => ((segalUnitaryGroup (v n)).U t).toClm x)
      atTop (𝓝 (((segalUnitaryGroup v₀).U t).toClm x)) :=
  segalUnitaryGroup_tendsto_apply_generic dense_span_expVec_chiral hv t x

private theorem mem_chiralRegionVN_of_tendsto_apply {O : Set ℝ}
    {A : ℕ → ChiralFockSpace →L[ℂ] ChiralFockSpace}
    {A₀ : ChiralFockSpace →L[ℂ] ChiralFockSpace}
    (hmem : ∀ n : ℕ, A n ∈ chiralRegionVN O)
    (htend : ∀ x : ChiralFockSpace, Tendsto (fun n : ℕ => A n x) atTop (𝓝 (A₀ x))) :
    A₀ ∈ chiralRegionVN O := by
  intro B hB
  apply ContinuousLinearMap.ext
  intro x
  have hL : Tendsto (fun n : ℕ => B (A n x)) atTop (𝓝 (B (A₀ x))) :=
    (B.continuous.tendsto _).comp (htend x)
  have hR : Tendsto (fun n : ℕ => A n (B x)) atTop (𝓝 (A₀ (B x))) := htend (B x)
  have heq : (fun n : ℕ => B (A n x)) = fun n : ℕ => A n (B x) := by
    funext n
    exact congrArg (fun T : ChiralFockSpace →L[ℂ] ChiralFockSpace => T x) (hmem n B hB)
  rw [heq] at hL
  exact tendsto_nhds_unique hL hR

private theorem dilationSL2R_zero : dilationSL2R 0 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dilationSL2R]

private theorem dilationSL2R_add (s t : ℝ) :
    dilationSL2R (s + t) = dilationSL2R s * dilationSL2R t := by
  apply Subtype.ext
  ext i j
  change (dilationSL2R (s + t)).val i j = ((dilationSL2R s).val * (dilationSL2R t).val) i j
  fin_cases i <;> fin_cases j <;>
    simp [dilationSL2R, Matrix.mul_apply, Fin.sum_univ_two, ← Real.exp_add]
  · ring
  · ring

private theorem integrableOn_chiralWeight_inv_sq_poly :
    IntegrableOn (fun ξ : ℝ => 2 * Real.pi * ξ * ((1 + (2 * Real.pi * ξ) ^ 2)⁻¹) ^ 2)
      (Ioi (0 : ℝ)) volume := by
  have hcont : Continuous (fun ξ : ℝ => 2 * Real.pi * ξ * ((1 + (2 * Real.pi * ξ) ^ 2)⁻¹) ^ 2) :=
    (continuous_const.mul continuous_id).mul
      ((Continuous.inv₀ (continuous_const.add ((continuous_const.mul continuous_id).pow 2))
        fun ξ => ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _))).pow 2)
  have h1 : IntegrableOn (fun ξ : ℝ => 2 * Real.pi * ξ * ((1 + (2 * Real.pi * ξ) ^ 2)⁻¹) ^ 2)
      (Ioc (0 : ℝ) 1) volume :=
    hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h2 : IntegrableOn (fun ξ : ℝ => 2 * Real.pi * ξ * ((1 + (2 * Real.pi * ξ) ^ 2)⁻¹) ^ 2)
      (Ioi (1 : ℝ)) volume := by
    have hbase : IntegrableOn (fun ξ : ℝ => ((2 * Real.pi) ^ 3)⁻¹ * ξ ^ (-3 : ℝ))
        (Ioi (1 : ℝ)) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) zero_lt_one).const_mul _
    refine hbase.mono' hcont.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall fun ξ hξ => ?_
    have hξpos : 0 < ξ := lt_trans zero_lt_one hξ
    rw [Real.norm_of_nonneg (by positivity)]
    have h1le : (2 * Real.pi * ξ) ^ 2 ≤ 1 + (2 * Real.pi * ξ) ^ 2 := by linarith
    have hinv : (1 + (2 * Real.pi * ξ) ^ 2)⁻¹ ≤ ((2 * Real.pi * ξ) ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) h1le
    have hsq : ((1 + (2 * Real.pi * ξ) ^ 2)⁻¹) ^ 2 ≤ (((2 * Real.pi * ξ) ^ 2)⁻¹) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hinv 2
    have heq : 2 * Real.pi * ξ * (((2 * Real.pi * ξ) ^ 2)⁻¹) ^ 2 =
        ((2 * Real.pi) ^ 3)⁻¹ * ξ ^ (-3 : ℝ) := by
      rw [Real.rpow_neg hξpos.le]
      norm_cast
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hpi, hξpos.ne']
    calc 2 * Real.pi * ξ * ((1 + (2 * Real.pi * ξ) ^ 2)⁻¹) ^ 2
        ≤ 2 * Real.pi * ξ * (((2 * Real.pi * ξ) ^ 2)⁻¹) ^ 2 := by gcongr
      _ = ((2 * Real.pi) ^ 3)⁻¹ * ξ ^ (-3 : ℝ) := heq
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact h1.union h2


private def dilateTestFn (s : ℝ) (f : ChiralTestFn) : ChiralTestFn where
  toFun x := f (Real.exp (-s) * x)
  smooth' := f.smooth'.comp (contDiff_const.mul contDiff_id)
  decay' k n := by
    obtain ⟨C, hC⟩ := f.decay' k n
    let a : ℝ := Real.exp (-s)
    have hapos : 0 < a := Real.exp_pos (-s)
    refine ⟨max C 0 * (a⁻¹ ^ k * a ^ n), fun x => ?_⟩
    have hder : ‖iteratedFDeriv ℝ n (fun t : ℝ => f (a * t)) x‖ =
        a ^ n * ‖iteratedFDeriv ℝ n (f : ℝ → ℝ) (a * x)‖ := by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      change ‖iteratedDeriv n (fun t : ℝ => f.toFun (a * t)) x‖ =
        a ^ n * ‖iteratedDeriv n f.toFun (a * x)‖
      rw [congrFun (iteratedDeriv_comp_const_mul (n := n) (f.smooth'.of_le (by simp)) a) x,
        norm_mul, norm_pow, Real.norm_of_nonneg hapos.le]
    rw [hder]
    have hx : ‖x‖ ^ k = a⁻¹ ^ k * ‖a * x‖ ^ k := by
      rw [norm_mul, Real.norm_of_nonneg hapos.le, mul_pow, ← mul_assoc, ← mul_pow,
        inv_mul_cancel₀ hapos.ne', one_pow, one_mul]
    rw [hx]
    have hrew : a⁻¹ ^ k * ‖a * x‖ ^ k * (a ^ n * ‖iteratedFDeriv ℝ n (f : ℝ → ℝ) (a * x)‖) =
        (‖a * x‖ ^ k * ‖iteratedFDeriv ℝ n (f : ℝ → ℝ) (a * x)‖) * (a⁻¹ ^ k * a ^ n) := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_right ((hC (a * x)).trans (le_max_left _ _)) (by positivity)

private theorem chiralDilationOneParticle_oneParticleMap_coeFn (s : ℝ) (f : ChiralTestFn) :
    (chiralDilationOneParticle s (chiralOneParticleMap f) : ℝ → ℂ) =ᵐ[chiralMomentumMeasure]
      fun ξ : ℝ => ((Real.exp s : ℝ) : ℂ) * chiralMomentumFn f (Real.exp s * ξ) := by
  have hinter : chiralDilationOneParticle s (chiralOneParticleMap f) =
      chiralOneParticleMap (dilateTestFn s f) := by
    unfold chiralDilationOneParticle
    refine chiralMobiusOneParticle_intertwines (dilationSL2R s) f (dilateTestFn s f)
      (fun _ _ => by
        unfold dilationSL2R
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, zero_mul, zero_add]
        exact (Real.exp_pos _).ne')
      (fun x hx => ?_) (fun y _ => ?_)
    · rw [Function.mem_support] at hx
      refine ⟨Real.exp (-s) * x, subset_tsupport _ hx, ?_⟩
      unfold mobiusReal dilationSL2R
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, zero_mul, add_zero, zero_add]
      have h1 : Real.exp (s / 2) * (Real.exp (-s) * x) / Real.exp (-s / 2) =
          (Real.exp (s / 2) / Real.exp (-s / 2) * Real.exp (-s)) * x := by ring
      rw [h1, ← Real.exp_sub, show s / 2 - -s / 2 = s by ring, ← Real.exp_add, add_neg_cancel,
        Real.exp_zero, one_mul]
    · unfold mobiusReal dilationSL2R
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, zero_mul, add_zero, zero_add]
      change f (Real.exp (-s) * (Real.exp (s / 2) * y / Real.exp (-s / 2))) = f y
      have h1 : Real.exp (-s) * (Real.exp (s / 2) * y / Real.exp (-s / 2)) =
          (Real.exp (-s) * (Real.exp (s / 2) / Real.exp (-s / 2))) * y := by ring
      rw [h1, ← Real.exp_sub, show s / 2 - -s / 2 = s by ring, ← Real.exp_add, neg_add_cancel,
        Real.exp_zero, one_mul]
  rw [hinter]
  refine (chiralOneParticleMap_coeFn (dilateTestFn s f)).trans (ae_of_all _ fun ξ => ?_)
  change (fourierInv (toComplexSchwartz1D (dilateTestFn s f)) : ℝ → ℂ) ξ =
    ((Real.exp s : ℝ) : ℂ) * (fourierInv (toComplexSchwartz1D f) : ℝ → ℂ) (Real.exp s * ξ)
  rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe, Real.fourierInv_eq',
    Real.fourierInv_eq']
  have hcomp := Measure.integral_comp_mul_left
    (fun y : ℝ => Complex.exp (((2 * Real.pi * (y * (Real.exp s * ξ)) : ℝ) : ℂ) * Complex.I) *
      ((f y : ℝ) : ℂ)) (Real.exp (-s))
  rw [abs_inv, abs_of_pos (Real.exp_pos (-s)), ← Real.exp_neg, neg_neg, Complex.real_smul] at hcomp
  have hphase (x : ℝ) : Real.exp (-s) * x * (Real.exp s * ξ) = x * ξ := by
    have h1 : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc Real.exp (-s) * x * (Real.exp s * ξ) = (Real.exp (-s) * Real.exp s) * (x * ξ) := by ring
      _ = x * ξ := by rw [h1, one_mul]
  simp_rw [hphase] at hcomp
  have hL : ∫ v : ℝ, Complex.exp (((2 * Real.pi * inner ℝ v ξ : ℝ) : ℂ) * Complex.I) •
        toComplexSchwartz1D (dilateTestFn s f) v =
      ∫ x : ℝ, Complex.exp (((2 * Real.pi * (x * ξ) : ℝ) : ℂ) * Complex.I) *
        ((f (Real.exp (-s) * x) : ℝ) : ℂ) := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, toComplexSchwartz1D_apply]
    change Complex.exp (((2 * Real.pi * (ξ * x) : ℝ) : ℂ) * Complex.I) *
        ((f (Real.exp (-s) * x) : ℝ) : ℂ) = _
    rw [mul_comm ξ x]
  have hR : ∫ v : ℝ, Complex.exp (((2 * Real.pi * inner ℝ v (Real.exp s * ξ) : ℝ) : ℂ) * Complex.I) •
        toComplexSchwartz1D f v =
      ∫ y : ℝ, Complex.exp (((2 * Real.pi * (y * (Real.exp s * ξ)) : ℝ) : ℂ) * Complex.I) *
        ((f y : ℝ) : ℂ) := by
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, toComplexSchwartz1D_apply]
    rw [mul_comm (Real.exp s * ξ) y]
  rw [hL, hR]
  exact hcomp

private theorem norm_exp_I_sub_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  have hder : ∀ t ∈ (Set.univ : Set ℝ),
      HasDerivWithinAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I))
        (Complex.I * Complex.exp ((t : ℂ) * Complex.I)) Set.univ t := fun t _ => by
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I t := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
        (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
    exact (h1.cexp.congr_deriv (mul_comm _ _)).hasDerivWithinAt
  have hnorm : ∀ t ∈ (Set.univ : Set ℝ),
      ‖Complex.I * Complex.exp ((t : ℂ) * Complex.I)‖ ≤ (1 : ℝ) :=
    fun t _ => by rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp_ofReal_mul_I]
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le hder hnorm
    (Set.mem_univ b) (Set.mem_univ a)
  simpa only [one_mul, Real.norm_eq_abs] using h

private theorem continuous_character_mul (q : BoundedContinuousFunction ℝ ℂ)
    (hq : HasCompactSupport (q : ℝ → ℂ)) :
    Continuous (fun t : ℝ => spectralCharacter t * q) := by
  obtain ⟨M₀, hM₀⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hq.isCompact.isBounded
  let M : ℝ := max M₀ 1
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  rw [Metric.continuous_iff]
  intro t₀ ε hε
  refine ⟨ε / (M * (‖q‖ + 1)), by positivity, fun t ht => ?_⟩
  rw [dist_eq_norm] at ht ⊢
  have hle : ‖spectralCharacter t * q - spectralCharacter t₀ * q‖ ≤ ‖t - t₀‖ * M * ‖q‖ := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun u => ?_
    change ‖spectralCharacter t u * q u - spectralCharacter t₀ u * q u‖ ≤ ‖t - t₀‖ * M * ‖q‖
    by_cases hu : u ∈ tsupport (q : ℝ → ℂ)
    · have huM : |u| ≤ M := by
        have h := hM₀ hu
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at h
        exact h.trans (le_max_left _ _)
      have hfac : spectralCharacter t u * q u - spectralCharacter t₀ u * q u =
          (spectralCharacter t u - spectralCharacter t₀ u) * q u := by ring
      rw [hfac, norm_mul]
      have hexp : ‖spectralCharacter t u - spectralCharacter t₀ u‖ ≤ |t - t₀| * |u| := by
        have h := norm_exp_I_sub_le (t * u) (t₀ * u)
        rw [← sub_mul, abs_mul] at h
        exact h
      calc ‖spectralCharacter t u - spectralCharacter t₀ u‖ * ‖q u‖
          ≤ (|t - t₀| * |u|) * ‖q‖ :=
            mul_le_mul hexp (q.norm_coe_le_norm u) (norm_nonneg _) (by positivity)
        _ ≤ (‖t - t₀‖ * M) * ‖q‖ := by
            rw [Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left huM (abs_nonneg _)) (norm_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hu, mul_zero, mul_zero, sub_self, norm_zero]
      positivity
  have h1 : ‖t - t₀‖ * (M * (‖q‖ + 1)) < ε :=
    (lt_div_iff₀ (by positivity : 0 < M * (‖q‖ + 1))).mp ht
  have h2 : ‖t - t₀‖ * M * ‖q‖ ≤ ‖t - t₀‖ * (M * (‖q‖ + 1)) := by
    nlinarith [norm_nonneg (t - t₀), hMpos]
  linarith

private theorem realSpectralCalculus_apply_eq_integral {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (D : RealSpectralCalculus H)
    (f : BoundedContinuousFunction ℝ ℂ) (k : ℝ → ℂ) (hk : Integrable k volume)
    (hfk : ∀ u : ℝ, f u = ∫ t : ℝ, k t * spectralCharacter t u) (x : H) :
    D.calculus f x = ∫ t : ℝ, k t • D.unitary t x := by
  have hint_x (y : H) : Integrable (fun t : ℝ => k t • D.unitary t y) volume := by
    refine (hk.norm.mul_const ‖y‖).mono'
      (hk.aestronglyMeasurable.smul (D.continuous_unitary_apply y).aestronglyMeasurable)
      (ae_of_all _ fun t => ?_)
    rw [norm_smul, D.norm_unitary_apply]
  have hcont_rhs : Continuous (fun y : H => ∫ t : ℝ, k t • D.unitary t y) := by
    rw [Metric.continuous_iff]
    intro y₀ ε hε
    let C : ℝ := ∫ t : ℝ, ‖k t‖
    have hCnn : 0 ≤ C := integral_nonneg fun _ => norm_nonneg _
    refine ⟨ε / (C + 1), by positivity, fun y hy => ?_⟩
    rw [dist_eq_norm] at hy ⊢
    rw [← integral_sub (hint_x y) (hint_x y₀)]
    have hsub : (fun t : ℝ => k t • D.unitary t y - k t • D.unitary t y₀) =
        fun t => k t • D.unitary t (y - y₀) := by
      funext t; rw [map_sub, smul_sub]
    rw [hsub]
    have hbound : ‖∫ t : ℝ, k t • D.unitary t (y - y₀)‖ ≤ C * ‖y - y₀‖ := by
      refine (norm_integral_le_integral_norm _).trans ?_
      have heq : ∫ t : ℝ, ‖k t • D.unitary t (y - y₀)‖ = C * ‖y - y₀‖ := by
        have hpt : (fun t : ℝ => ‖k t • D.unitary t (y - y₀)‖) =
            fun t => ‖k t‖ * ‖y - y₀‖ := by
          funext t; rw [norm_smul, D.norm_unitary_apply]
        rw [hpt, integral_mul_const]
      exact le_of_eq heq
    have hlt : (C + 1) * ‖y - y₀‖ < ε := by
      have := (lt_div_iff₀ (by linarith : (0 : ℝ) < C + 1)).mp hy; linarith
    nlinarith [norm_nonneg (y - y₀)]
  have hcl : IsClosed {y : H | D.calculus f y = ∫ t : ℝ, k t • D.unitary t y} :=
    isClosed_eq (D.calculus f).continuous hcont_rhs
  have hsub : {y : H | ∃ q : BoundedContinuousFunction ℝ ℂ,
      HasCompactSupport (q : ℝ → ℂ) ∧ ∃ v : H, D.calculus q v = y} ⊆
      {y : H | D.calculus f y = ∫ t : ℝ, k t • D.unitary t y} := by
    rintro _ ⟨q, hq, v, rfl⟩
    have hi : Integrable (fun t : ℝ => k t • (spectralCharacter t * q)) volume := by
      refine (hk.norm.mul_const ‖q‖).mono'
        (hk.aestronglyMeasurable.smul (continuous_character_mul q hq).aestronglyMeasurable)
        (ae_of_all _ fun t => ?_)
      rw [norm_smul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun u => ?_
      change ‖spectralCharacter t u * q u‖ ≤ ‖q‖
      rw [norm_mul, show ‖spectralCharacter t u‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_mul]
      exact q.norm_coe_le_norm u
    have heq : (∫ t : ℝ, k t • (spectralCharacter t * q)) = f * q := by
      ext u
      have hEval := (BoundedContinuousFunction.evalCLM ℂ u).integral_comp_comm hi
      change (BoundedContinuousFunction.evalCLM ℂ u) (∫ t, k t • (spectralCharacter t * q)) =
        f u * q u
      rw [← hEval, hfk u, ← integral_mul_const]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      change k t * (spectralCharacter t u * q u) = k t * spectralCharacter t u * q u
      ring
    change (D.calculus f * D.calculus q) v = ∫ t : ℝ, k t • D.unitary t (D.calculus q v)
    rw [← map_mul, ← heq]
    have hc := D.calculusCLM.integral_comp_comm hi
    change (D.calculusCLM (∫ t, k t • (spectralCharacter t * q))) v = _
    rw [← hc, ContinuousLinearMap.integral_apply (D.calculusCLM.integrable_comp hi)]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    change D.calculus (k t • (spectralCharacter t * q)) v =
      k t • D.unitary t (D.calculus q v)
    rw [map_smul, map_mul]
    rfl
  exact (D.nondegenerate.closure_eq ▸ closure_minimal hsub hcl) (Set.mem_univ x)

private def gaussianConvolveBCF (g : BoundedContinuousFunction ℝ ℂ) (ε : ℝ) (hε : 0 < ε) :
    BoundedContinuousFunction ℝ ℂ :=
  let v : ℝ≥0 := ⟨2 * ε, by positivity⟩
  have hcont : Continuous (fun u : ℝ => ∫ s : ℝ, g (u - s) ∂(gaussianReal 0 v)) :=
    continuous_of_dominated
      (fun u => (g.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (fun u => ae_of_all _ fun s => g.norm_coe_le_norm (u - s))
      (integrable_const ‖g‖)
      (ae_of_all _ fun s => g.continuous.comp (continuous_id.sub continuous_const))
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun u => ∫ s : ℝ, g (u - s) ∂(gaussianReal 0 v))
    hcont ‖g‖ fun u => by
      refine (norm_integral_le_integral_norm _).trans ?_
      have hle : ∫ s : ℝ, ‖g (u - s)‖ ∂(gaussianReal 0 v) ≤
          ∫ _ : ℝ, ‖g‖ ∂(gaussianReal 0 v) :=
        integral_mono
          ((integrable_const ‖g‖).mono'
            (g.continuous.comp (continuous_const.sub continuous_id)).norm.aestronglyMeasurable
            (ae_of_all _ fun s => by
              rw [Real.norm_of_nonneg (norm_nonneg _)]; exact g.norm_coe_le_norm _))
          (integrable_const ‖g‖) fun _ => g.norm_coe_le_norm _
      refine hle.trans_eq ?_
      rw [integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul]

private theorem gaussianConvolveBCF_apply (g : BoundedContinuousFunction ℝ ℂ) (ε : ℝ) (hε : 0 < ε)
    (u : ℝ) :
    gaussianConvolveBCF g ε hε u =
      ∫ s : ℝ, g (u - s) ∂(gaussianReal 0 (⟨2 * ε, by positivity⟩ : ℝ≥0)) := rfl

private theorem gaussianFourier_inner_eq (ε : ℝ) (hε : 0 < ε) (w : ℝ) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, ((Real.exp (-(ε * t ^ 2)) : ℝ) : ℂ) *
          Complex.exp (((t * w : ℝ) : ℂ) * Complex.I) =
      ((gaussianPDFReal 0 (⟨2 * ε, by positivity⟩ : ℝ≥0) w : ℝ) : ℂ) := by
  let v' : ℝ≥0 := ⟨(2 * ε)⁻¹, by positivity⟩
  have hv'val : (v' : ℝ) = (2 * ε)⁻¹ := rfl
  have hv' : v' ≠ 0 := by
    intro h; have := congrArg NNReal.toReal h; rw [hv'val] at this
    exact (by positivity : (0 : ℝ) < (2 * ε)⁻¹).ne' this
  have hcf := ProbabilityTheory.charFun_gaussianReal (μ := 0) (v := v') w
  rw [MeasureTheory.charFun_apply_real,
    ProbabilityTheory.integral_gaussianReal_eq_integral_smul hv'] at hcf
  have hpdf (t : ℝ) : gaussianPDFReal 0 v' t =
      (Real.sqrt (Real.pi / ε))⁻¹ * Real.exp (-(ε * t ^ 2)) := by
    rw [ProbabilityTheory.gaussianPDFReal_def]
    dsimp only
    have h1 : 2 * Real.pi * (v' : ℝ) = Real.pi / ε := by
      rw [hv'val]; field_simp [hε.ne']
    have h2 : -(t - 0) ^ 2 / (2 * (v' : ℝ)) = -(ε * t ^ 2) := by
      rw [hv'val]; field_simp [hε.ne']; ring
    rw [h1, h2]
  have hlhs : ∫ x : ℝ, gaussianPDFReal 0 v' x • Complex.exp ((w : ℂ) * (x : ℂ) * Complex.I) =
      ((Real.sqrt (Real.pi / ε) : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, ((Real.exp (-(ε * t ^ 2)) : ℝ) : ℂ) *
          Complex.exp (((t * w : ℝ) : ℂ) * Complex.I) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only
    rw [Complex.real_smul, hpdf t, Complex.ofReal_mul, Complex.ofReal_inv, mul_assoc,
      Complex.ofReal_mul, mul_comm (t : ℂ) (w : ℂ)]
  rw [hlhs] at hcf
  have hsqne : ((Real.sqrt (Real.pi / ε) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have hint_eq : ∫ t : ℝ, ((Real.exp (-(ε * t ^ 2)) : ℝ) : ℂ) *
        Complex.exp (((t * w : ℝ) : ℂ) * Complex.I) =
      ((Real.sqrt (Real.pi / ε) : ℝ) : ℂ) * Complex.exp (-((w ^ 2 / (4 * ε) : ℝ) : ℂ)) := by
    have hmul := congrArg (fun z : ℂ => ((Real.sqrt (Real.pi / ε) : ℝ) : ℂ) * z) hcf
    rw [← mul_assoc, mul_inv_cancel₀ hsqne, one_mul] at hmul
    rw [hmul]
    congr 2
    rw [hv'val]
    simp only [Complex.ofReal_zero, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow, Complex.ofReal_inv]
    field_simp [Complex.ofReal_ne_zero.mpr hε.ne']
    ring
  let v2 : ℝ≥0 := ⟨2 * ε, by positivity⟩
  have hv2val : (v2 : ℝ) = 2 * ε := rfl
  change ((2 * Real.pi : ℝ) : ℂ)⁻¹ * _ = ((gaussianPDFReal 0 v2 w : ℝ) : ℂ)
  rw [hint_eq, ProbabilityTheory.gaussianPDFReal_def]
  dsimp only
  rw [hv2val, Complex.ofReal_mul (Real.sqrt (2 * Real.pi * (2 * ε)))⁻¹, Complex.ofReal_inv,
    Complex.ofReal_exp]
  have hcoef : ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ((Real.sqrt (Real.pi / ε) : ℝ) : ℂ) =
      ((Real.sqrt (2 * Real.pi * (2 * ε)) : ℝ) : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_inv]
    congr 1
    have hpos2 : 0 < Real.sqrt (2 * Real.pi * (2 * ε)) := Real.sqrt_pos.mpr (by positivity)
    have hprod_sq : Real.sqrt (Real.pi / ε) * Real.sqrt (2 * Real.pi * (2 * ε)) = 2 * Real.pi := by
      rw [← Real.sqrt_mul (by positivity)]
      have heq : (Real.pi / ε) * (2 * Real.pi * (2 * ε)) = (2 * Real.pi) ^ 2 := by
        field_simp [hε.ne']
      rw [heq, Real.sqrt_sq (by positivity)]
    rw [inv_mul_eq_iff_eq_mul₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0), ← div_eq_mul_inv,
      eq_div_iff hpos2.ne']
    exact hprod_sq
  rw [← mul_assoc, hcoef]
  congr 2
  simp only [sub_zero, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

private theorem gaussianConvolveBCF_fourier_repr (g : BoundedContinuousFunction ℝ ℂ)
    (hg : HasCompactSupport (g : ℝ → ℂ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℝ → ℂ, Integrable k volume ∧
      ∀ u : ℝ, gaussianConvolveBCF g ε hε u = ∫ t : ℝ, k t * spectralCharacter t u := by
  have hg_int : Integrable (g : ℝ → ℂ) volume := g.continuous.integrable_of_hasCompactSupport hg
  let k : ℝ → ℂ := fun t => ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    ((Real.exp (-(ε * t ^ 2)) : ℝ) : ℂ) *
    ∫ y : ℝ, g y * Complex.exp (-(((t * y : ℝ) : ℂ) * Complex.I))
  have hnorm_phase (t y : ℝ) : ‖Complex.exp (-(((t * y : ℝ) : ℂ) * Complex.I))‖ = 1 := by
    rw [show Complex.exp (-(((t * y : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (((-(t * y) : ℝ) : ℂ) * Complex.I) by push_cast; ring_nf,
      Complex.norm_exp_ofReal_mul_I]
  have hk_int : Integrable k volume := by
    have hcont_ft : Continuous (fun t : ℝ =>
        ∫ y : ℝ, g y * Complex.exp (-(((t * y : ℝ) : ℂ) * Complex.I))) :=
      continuous_of_dominated
        (fun t => (g.continuous.mul (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
            continuous_const).neg)).aestronglyMeasurable)
        (fun t => ae_of_all _ fun y => by rw [norm_mul, hnorm_phase, mul_one])
        hg_int.norm
        (ae_of_all _ fun y => continuous_const.mul (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).mul
            continuous_const).neg))
    have hcont_k : Continuous k :=
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)).neg))).mul hcont_ft
    refine ((integrable_exp_neg_mul_sq hε).const_mul
        ((2 * Real.pi)⁻¹ * ∫ y : ℝ, ‖g y‖)).mono' hcont_k.aestronglyMeasurable
      (ae_of_all _ fun t => ?_)
    dsimp only [k]
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi),
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have hft_le : ‖∫ y : ℝ, g y * Complex.exp (-(((t * y : ℝ) : ℂ) * Complex.I))‖ ≤
        ∫ y : ℝ, ‖g y‖ := by
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only
      rw [norm_mul, hnorm_phase, mul_one]
    have hrew : ((2 * Real.pi)⁻¹ * ∫ y : ℝ, ‖g y‖) * Real.exp (-ε * t ^ 2) =
        (2 * Real.pi)⁻¹ * Real.exp (-(ε * t ^ 2)) * ∫ y : ℝ, ‖g y‖ := by
      rw [neg_mul]; ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left hft_le (by positivity)
  refine ⟨k, hk_int, fun u => ?_⟩
  let F : ℝ → ℝ → ℂ := fun t y =>
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ((Real.exp (-(ε * t ^ 2)) : ℝ) : ℂ) *
      (g y * Complex.exp ((((t * (u - y) : ℝ) : ℂ) * Complex.I)))
  have hstep1 (t : ℝ) : k t * spectralCharacter t u = ∫ y : ℝ, F t y := by
    dsimp only [k, F]
    rw [mul_assoc, mul_comm _ (spectralCharacter t u), ← mul_assoc, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    change ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ((Real.exp (-(ε * t ^ 2)) : ℝ) : ℂ) *
        Complex.exp (((t * u : ℝ) : ℂ) * Complex.I) *
        (g y * Complex.exp (-(((t * y : ℝ) : ℂ) * Complex.I))) = _
    have hexp : Complex.exp (((t * u : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(((t * y : ℝ) : ℂ) * Complex.I)) =
        Complex.exp ((((t * (u - y) : ℝ) : ℂ) * Complex.I)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ((Real.exp (-(ε * t ^ 2)) : ℝ) : ℂ) *
          Complex.exp (((t * u : ℝ) : ℂ) * Complex.I) *
          (g y * Complex.exp (-(((t * y : ℝ) : ℂ) * Complex.I)))
        = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ((Real.exp (-(ε * t ^ 2)) : ℝ) : ℂ) *
            (g y * (Complex.exp (((t * u : ℝ) : ℂ) * Complex.I) *
              Complex.exp (-(((t * y : ℝ) : ℂ) * Complex.I)))) := by ring
      _ = _ := by rw [hexp]
  have hprod : Integrable (Function.uncurry F) (volume.prod volume) := by
    have hdom : Integrable (fun p : ℝ × ℝ =>
        ((2 * Real.pi)⁻¹ * Real.exp (-(ε * p.1 ^ 2))) * ‖g p.2‖) (volume.prod volume) := by
      have h1 : Integrable (fun t : ℝ => (2 * Real.pi)⁻¹ * Real.exp (-(ε * t ^ 2))) volume :=
        ((integrable_exp_neg_mul_sq hε).congr (ae_of_all _ fun t => by dsimp only; rw [neg_mul])).const_mul _
      exact h1.mul_prod hg_int.norm
    have hc : Continuous (Function.uncurry F) := by
      change Continuous (fun p : ℝ × ℝ =>
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ((Real.exp (-(ε * p.1 ^ 2)) : ℝ) : ℂ) *
          (g p.2 * Complex.exp ((((p.1 * (u - p.2) : ℝ) : ℂ) * Complex.I))))
      exact (continuous_const.mul (Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp
          (continuous_const.mul ((continuous_pow 2).comp continuous_fst)).neg))).mul
        ((g.continuous.comp continuous_snd).mul
          (Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp
              (continuous_fst.mul (continuous_const.sub continuous_snd))).mul continuous_const)))
    refine hdom.mono' hc.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    dsimp only [Function.uncurry, F]
    rw [norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi),
      Real.norm_of_nonneg (Real.exp_pos _).le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hswap : ∫ t : ℝ, ∫ y : ℝ, F t y = ∫ y : ℝ, ∫ t : ℝ, F t y :=
    MeasureTheory.integral_integral_swap hprod
  let v2 : ℝ≥0 := ⟨2 * ε, by positivity⟩
  have hstep2 : ∫ y : ℝ, ∫ t : ℝ, F t y =
      ∫ y : ℝ, ((gaussianPDFReal 0 v2 (u - y) : ℝ) : ℂ) * g y := by
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    have hrew : (fun t : ℝ => F t y) =
        fun t => (g y * ((2 * Real.pi : ℝ) : ℂ)⁻¹) *
          (((Real.exp (-(ε * t ^ 2)) : ℝ) : ℂ) *
            Complex.exp ((((t * (u - y) : ℝ) : ℂ) * Complex.I))) := by
      funext t; dsimp only [F]; ring
    rw [hrew, integral_const_mul, mul_assoc, gaussianFourier_inner_eq ε hε (u - y), mul_comm]
  have hsub := MeasureTheory.integral_sub_left_eq_self
    (fun s : ℝ => ((gaussianPDFReal 0 v2 s : ℝ) : ℂ) * g (u - s)) volume u
  have hsub' : (fun y : ℝ => ((gaussianPDFReal 0 v2 (u - y) : ℝ) : ℂ) * g y) =
      fun y => ((gaussianPDFReal 0 v2 (u - y) : ℝ) : ℂ) * g (u - (u - y)) := by
    funext y; rw [sub_sub_cancel]
  have hv2 : v2 ≠ 0 := by
    intro h; have := congrArg NNReal.toReal h; exact (by positivity : (0 : ℝ) < 2 * ε).ne' this
  rw [gaussianConvolveBCF_apply]
  change ∫ s : ℝ, g (u - s) ∂(gaussianReal 0 v2) = _
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul hv2]
  simp_rw [hstep1]
  rw [hswap, hstep2, hsub', hsub]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  dsimp only
  rw [Complex.real_smul]

private theorem gaussianConvolveBCF_tendsto (g : BoundedContinuousFunction ℝ ℂ)
    (hg : HasCompactSupport (g : ℝ → ℂ)) :
    Tendsto (fun n : ℕ => gaussianConvolveBCF g (1 / ((n : ℝ) + 1)) (by positivity))
      atTop (𝓝 g) := by
  have hg_unif : UniformContinuous (g : ℝ → ℂ) := by
    obtain ⟨M₀, hM₀⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hg.isCompact.isBounded
    let M : ℝ := max M₀ 0
    have hK := (isCompact_closedBall (0 : ℝ) (M + 1)).uniformContinuousOn_of_continuous
      g.continuous.continuousOn
    rw [Metric.uniformContinuous_iff]
    rw [Metric.uniformContinuousOn_iff] at hK
    intro η hη
    obtain ⟨δ₀, hδ₀pos, hδ₀⟩ := hK η hη
    refine ⟨min δ₀ 1, lt_min hδ₀pos zero_lt_one, fun x y hxy => ?_⟩
    have hxy1 : |x - y| < 1 := lt_of_lt_of_le (by simpa [Real.dist_eq] using hxy) (min_le_right _ _)
    have hxy0 : dist x y < δ₀ := lt_of_lt_of_le hxy (min_le_left _ _)
    by_cases hx : x ∈ Metric.closedBall (0 : ℝ) (M + 1)
    · by_cases hy : y ∈ Metric.closedBall (0 : ℝ) (M + 1)
      · exact hδ₀ x hx y hy hxy0
      · rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hy
        have hx' : M < |x| := by
          have := abs_sub_abs_le_abs_sub y x
          rw [abs_sub_comm] at this; linarith
        have hxn : x ∉ tsupport (g : ℝ → ℂ) := fun hm => by
          have := hM₀ hm
          rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
          linarith [le_max_left M₀ 0]
        have hyn : y ∉ tsupport (g : ℝ → ℂ) := fun hm => by
          have := hM₀ hm
          rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
          linarith [le_max_left M₀ 0]
        rw [image_eq_zero_of_notMem_tsupport hxn, image_eq_zero_of_notMem_tsupport hyn, dist_self]
        exact hη
    · rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hx
      have hy' : M < |y| := by
        have := abs_sub_abs_le_abs_sub x y; linarith
      have hxn : x ∉ tsupport (g : ℝ → ℂ) := fun hm => by
        have := hM₀ hm
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
        linarith [le_max_left M₀ 0]
      have hyn : y ∉ tsupport (g : ℝ → ℂ) := fun hm => by
        have := hM₀ hm
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
        linarith [le_max_left M₀ 0]
      rw [image_eq_zero_of_notMem_tsupport hxn, image_eq_zero_of_notMem_tsupport hyn, dist_self]
      exact hη
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuous_iff.mp hg_unif (η / 2) (by positivity)
  let tailFn : ℕ → ℝ → ℝ := fun n z =>
    if δ ≤ Real.sqrt (2 * (1 / ((n : ℝ) + 1))) * |z| then 2 * ‖g‖ else 0
  have htail_tend : Tendsto (fun n : ℕ => ∫ z : ℝ, tailFn n z ∂(gaussianReal 0 1))
      atTop (𝓝 0) := by
    rw [show (𝓝 (0 : ℝ)) = 𝓝 (∫ _ : ℝ, (0 : ℝ) ∂(gaussianReal 0 1)) by rw [integral_zero]]
    refine tendsto_integral_of_dominated_convergence (fun _ => 2 * ‖g‖)
      (fun n => by
        have hms : MeasurableSet {z : ℝ | δ ≤ Real.sqrt (2 * (1 / ((n : ℝ) + 1))) * |z|} :=
          isClosed_le continuous_const (continuous_const.mul continuous_abs) |>.measurableSet
        exact ((aestronglyMeasurable_const (b := 2 * ‖g‖)).indicator hms).congr
          (ae_of_all _ fun z => by simp [tailFn, Set.indicator]))
      (integrable_const _)
      (fun n => ae_of_all _ fun z => by
        dsimp only [tailFn]
        split_ifs
        · rw [Real.norm_of_nonneg (by positivity)]
        · rw [norm_zero]; positivity)
      (ae_of_all _ fun z => ?_)
    have hsqrt : Tendsto (fun n : ℕ => Real.sqrt (2 * (1 / ((n : ℝ) + 1))) * |z|)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (2 : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 : ℝ)
      simpa only [Function.comp_def, Real.sqrt_zero, zero_mul] using
        ((Real.continuous_sqrt.tendsto 0).comp h1).mul_const |z|
    have hev : ∀ᶠ n : ℕ in atTop, Real.sqrt (2 * (1 / ((n : ℝ) + 1))) * |z| < δ :=
      hsqrt (Iio_mem_nhds hδpos)
    refine tendsto_const_nhds.congr' (hev.mono fun n hn => ?_)
    dsimp only [tailFn]; rw [if_neg (not_le.mpr hn)]
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htail_tend (η / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  have htail_lt : ∫ z : ℝ, tailFn n z ∂(gaussianReal 0 1) < η / 2 := by
    have h := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun z => by
      dsimp only [tailFn]; split_ifs <;> positivity)] at h
    exact h
  have hbound : ‖gaussianConvolveBCF g (1 / ((n : ℝ) + 1)) (by positivity) - g‖ ≤
      η / 2 + ∫ z : ℝ, tailFn n z ∂(gaussianReal 0 1) := by
    refine (BoundedContinuousFunction.norm_le (by
      have : 0 ≤ ∫ z : ℝ, tailFn n z ∂(gaussianReal 0 1) :=
        integral_nonneg fun z => by dsimp only [tailFn]; split_ifs <;> positivity
      linarith)).mpr fun u => ?_
    change ‖gaussianConvolveBCF g (1 / ((n : ℝ) + 1)) (by positivity) u - g u‖ ≤ _
    rw [gaussianConvolveBCF_apply]
    let c : ℝ := Real.sqrt (2 * (1 / ((n : ℝ) + 1)))
    have hmap : gaussianReal 0 (⟨2 * (1 / ((n : ℝ) + 1)), by positivity⟩ : ℝ≥0) =
        (gaussianReal 0 1).map (fun z : ℝ => c * z) := by
      rw [ProbabilityTheory.gaussianReal_map_const_mul, mul_zero, mul_one]
      congr 1
      apply NNReal.eq
      change 2 * (1 / ((n : ℝ) + 1)) = c ^ 2
      exact (Real.sq_sqrt (by positivity)).symm
    have hma : AEMeasurable (fun z : ℝ => c * z) (gaussianReal 0 1) :=
      (continuous_const.mul continuous_id).aemeasurable
    have hmg : AEStronglyMeasurable (fun s : ℝ => g (u - s))
        ((gaussianReal 0 1).map (fun z : ℝ => c * z)) :=
      (g.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    rw [hmap, integral_map hma hmg]
    have hconst : g u = ∫ _ : ℝ, g u ∂(gaussianReal 0 1) := by simp
    have hint1 : Integrable (fun x : ℝ => g (u - c * x)) (gaussianReal 0 1) :=
      (integrable_const ‖g‖).mono'
        (g.continuous.comp (continuous_const.sub (continuous_const.mul continuous_id))).aestronglyMeasurable
        (ae_of_all _ fun _ => g.norm_coe_le_norm _)
    rw [hconst, ← integral_sub hint1 (integrable_const (g u))]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hpt (z : ℝ) : ‖g (u - c * z) - g u‖ ≤ η / 2 + tailFn n z := by
      dsimp only [tailFn]
      by_cases hz : δ ≤ c * |z|
      · rw [if_pos hz]
        have htri := norm_sub_le (g (u - c * z)) (g u)
        linarith [g.norm_coe_le_norm (u - c * z), g.norm_coe_le_norm u]
      · rw [if_neg hz, add_zero]
        have hd : dist (u - c * z) u < δ := by
          rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_mul,
            abs_of_nonneg (Real.sqrt_nonneg _)]
          exact not_le.mp hz
        have h1 : ‖g (u - c * z) - g u‖ < η / 2 := by simpa only [dist_eq_norm] using hδ hd
        exact h1.le
    have hint_tail : Integrable (tailFn n) (gaussianReal 0 1) := by
      have hms : MeasurableSet {z : ℝ | δ ≤ c * |z|} :=
        isClosed_le continuous_const (continuous_const.mul continuous_abs) |>.measurableSet
      refine (integrable_const (2 * ‖g‖)).mono'
        (((aestronglyMeasurable_const (b := 2 * ‖g‖)).indicator hms).congr (ae_of_all _ fun z => by
          dsimp only [tailFn, c]; simp only [Set.indicator, Set.mem_ofPred_eq]))
        (ae_of_all _ fun z => by dsimp only [tailFn]; split_ifs <;> simp [norm_nonneg])
    have hint_diff : Integrable (fun z : ℝ => ‖g (u - c * z) - g u‖) (gaussianReal 0 1) :=
      (hint1.sub (integrable_const (g u))).norm
    have hint_rhs : Integrable (fun z : ℝ => η / 2 + tailFn n z) (gaussianReal 0 1) :=
      ((integrable_const (η / 2)).add hint_tail).congr (ae_of_all _ fun _ => rfl)
    have hmono := integral_mono hint_diff hint_rhs hpt
    rwa [integral_add (integrable_const (η / 2)) hint_tail, integral_const, smul_eq_mul,
      Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul] at hmono
  linarith

private theorem realSpectralCalculus_calculus_eq_of_unitary_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (D₁ D₂ : RealSpectralCalculus H)
    (hU : ∀ t : ℝ, D₁.unitary t = D₂.unitary t) (F : BoundedContinuousFunction ℝ ℂ) :
    D₁.calculus F = D₂.calculus F := by
  have hcomp_eq (g : BoundedContinuousFunction ℝ ℂ) (hg : HasCompactSupport (g : ℝ → ℂ)) :
      D₁.calculus g = D₂.calculus g := by
    let gseq : ℕ → BoundedContinuousFunction ℝ ℂ :=
      fun n => gaussianConvolveBCF g (1 / ((n : ℝ) + 1)) (by positivity)
    have hgseq_cal (n : ℕ) : D₁.calculus (gseq n) = D₂.calculus (gseq n) := by
      obtain ⟨k, hk, hfk⟩ := gaussianConvolveBCF_fourier_repr g hg (1 / ((n : ℝ) + 1)) (by positivity)
      apply ContinuousLinearMap.ext
      intro x
      rw [realSpectralCalculus_apply_eq_integral D₁ (gseq n) k hk hfk x,
        realSpectralCalculus_apply_eq_integral D₂ (gseq n) k hk hfk x]
      simp_rw [hU]
    have hgseq_tend : Tendsto gseq atTop (𝓝 g) := gaussianConvolveBCF_tendsto g hg
    have ht1 : Tendsto (fun n => D₁.calculus (gseq n)) atTop (𝓝 (D₁.calculus g)) :=
      (D₁.calculusCLM.continuous.tendsto g).comp hgseq_tend
    have ht2 : Tendsto (fun n => D₂.calculus (gseq n)) atTop (𝓝 (D₂.calculus g)) :=
      (D₂.calculusCLM.continuous.tendsto g).comp hgseq_tend
    exact tendsto_nhds_unique ht1 (ht2.congr fun n => (hgseq_cal n).symm)
  apply ContinuousLinearMap.ext
  intro x
  have hcl : IsClosed {y : H | D₁.calculus F y = D₂.calculus F y} :=
    isClosed_eq (D₁.calculus F).continuous (D₂.calculus F).continuous
  have hsub : {y : H | ∃ g : BoundedContinuousFunction ℝ ℂ,
      HasCompactSupport (g : ℝ → ℂ) ∧ ∃ v : H, D₁.calculus g v = y} ⊆
      {y : H | D₁.calculus F y = D₂.calculus F y} := by
    rintro _ ⟨g, hg, v, rfl⟩
    have hFg : HasCompactSupport ((F * g : BoundedContinuousFunction ℝ ℂ) : ℝ → ℂ) := hg.mul_left
    change (D₁.calculus F * D₁.calculus g) v = D₂.calculus F (D₁.calculus g v)
    rw [← map_mul, hcomp_eq (F * g) hFg, map_mul, hcomp_eq g hg]
    rfl
  exact (D₁.nondegenerate.closure_eq ▸ closure_minimal hsub hcl) (Set.mem_univ x)

private def halfLineStandardModularData : StandardModularData ChiralFockSpace :=
  Classical.choose halfLine_bisognano_wichmann

private theorem halfLineStandardModularData_spec :
    halfLineStandardModularData.M = chiralRegionVN (Ioi (0 : ℝ)) ∧
    halfLineStandardModularData.xi = chiralVacuum ∧
    (∀ (t : ℝ) (x : ChiralFockSpace),
      halfLineStandardModularData.D.unitary t x =
        chiralMobiusFockEquiv (dilationSL2R (-2 * Real.pi * t)) x) ∧
    (∀ x : ChiralFockSpace, halfLineStandardModularData.J x = chiralReflectionFock.toFun x) :=
  Classical.choose_spec halfLine_bisognano_wichmann

private def chiralDilationGroup : StronglyContUnitaryGroup ChiralFockSpace where
  U t :=
    { toClm := (chiralMobiusFockEquiv (dilationSL2R (-2 * Real.pi * t))).toLinearIsometry.toContinuousLinearMap
      inner_preserving := fun x y =>
        (chiralMobiusFockEquiv (dilationSL2R (-2 * Real.pi * t))).inner_map_map x y
      surjective := (chiralMobiusFockEquiv (dilationSL2R (-2 * Real.pi * t))).surjective }
  map_zero := by
    apply UnitaryOp.ext'
    ext x
    change chiralMobiusFockEquiv (dilationSL2R (-2 * Real.pi * 0)) x = x
    rw [mul_zero, dilationSL2R_zero, chiralMobiusFockEquiv_one]
  map_add s t := by
    ext x
    change chiralMobiusFockEquiv (dilationSL2R (-2 * Real.pi * (s + t))) x =
      chiralMobiusFockEquiv (dilationSL2R (-2 * Real.pi * s))
        (chiralMobiusFockEquiv (dilationSL2R (-2 * Real.pi * t)) x)
    have hmul : dilationSL2R (-2 * Real.pi * (s + t)) =
        dilationSL2R (-2 * Real.pi * s) * dilationSL2R (-2 * Real.pi * t) := by
      rw [← dilationSL2R_add]; congr 1; ring
    rw [hmul, chiralMobiusFockEquiv_mul]
  strong_continuity x := by
    have hc := halfLineStandardModularData.D.continuous_unitary_apply x
    exact hc.congr fun t => halfLineStandardModularData_spec.2.2.1 t x

private def chiralDilationPVM : BorelPVM ChiralFockSpace :=
  let : Nontrivial ChiralFockSpace := segalFockNontrivial
  stoneSpectralPVMB (stonesEquivB.symm chiralDilationGroup)

private theorem stoneGroupB_chiralDilationPVM :
    BorelPVM.stoneGroupB chiralDilationPVM = chiralDilationGroup := by
  have : Nontrivial ChiralFockSpace := segalFockNontrivial
  change stonesEquivB (stonesEquivB.symm chiralDilationGroup) = chiralDilationGroup
  exact stonesEquivB.apply_symm_apply chiralDilationGroup

private theorem halfLineStandardModularData_D_eq_borel (F : BoundedContinuousFunction ℝ ℂ) :
    halfLineStandardModularData.D.calculus F =
      (borelRealSpectralCalculus chiralDilationPVM).calculus F := by
  refine realSpectralCalculus_calculus_eq_of_unitary_eq halfLineStandardModularData.D
    (borelRealSpectralCalculus chiralDilationPVM) (fun t => ?_) F
  apply ContinuousLinearMap.ext
  intro x
  rw [halfLineStandardModularData_spec.2.2.1 t x, borelRealSpectralCalculus_unitary_eq,
    stoneGroupB_chiralDilationPVM]
  rfl

private def xMulTestFn (f : ChiralTestFn) : ChiralTestFn :=
  SchwartzMap.smulLeftCLM ℝ (id : ℝ → ℝ) f

private theorem xMulTestFn_apply (f : ChiralTestFn) (x : ℝ) :
    xMulTestFn f x = x * f x := by
  unfold xMulTestFn
  rw [SchwartzMap.smulLeftCLM_apply_apply Function.HasTemperateGrowth.id]
  rfl

private def xMulDerivTestFn (f : ChiralTestFn) : ChiralTestFn :=
  xMulTestFn (derivSchwartz1D f)

private theorem xMulDerivTestFn_apply (f : ChiralTestFn) (x : ℝ) :
    xMulDerivTestFn f x = x * deriv (f : ℝ → ℝ) x := by
  unfold xMulDerivTestFn
  rw [xMulTestFn_apply]
  rfl

private theorem chiralMomentumFn_integral_eq (u : ChiralTestFn) (ξ : ℝ) :
    chiralMomentumFn u ξ =
      ∫ x : ℝ, Complex.exp (((2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) * (u x : ℂ) := by
  unfold chiralMomentumFn
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, toComplexSchwartz1D_apply]
  congr 2; push_cast; ring

private theorem hasDerivAt_chiralMomentumFn (f : ChiralTestFn) (ξ₀ : ℝ) :
    HasDerivAt (chiralMomentumFn f)
      (((2 * Real.pi : ℝ) : ℂ) * Complex.I * chiralMomentumFn (xMulTestFn f) ξ₀) ξ₀ := by
  let g : ChiralTestFn := xMulTestFn f
  have hfun : chiralMomentumFn f = fun ξ =>
      ∫ x : ℝ, Complex.exp (((2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) * (f x : ℂ) :=
    funext (chiralMomentumFn_integral_eq f)
  rw [hfun, chiralMomentumFn_integral_eq g ξ₀, ← integral_const_mul]
  have hbound_int : Integrable (fun x : ℝ => 2 * Real.pi * ‖g x‖) volume :=
    g.integrable.norm.const_mul (2 * Real.pi)
  have hf_int : Integrable (fun x : ℝ =>
      Complex.exp (((2 * Real.pi * x * ξ₀ : ℝ) : ℂ) * Complex.I) * (f x : ℂ)) volume := by
    refine f.integrable.norm.mono' ?_ (ae_of_all _ fun x => ?_)
    · exact ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp ((continuous_const.mul continuous_id).mul continuous_const)).mul
          continuous_const)).mul (Complex.continuous_ofReal.comp f.continuous)).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds ξ₀ zero_lt_one)
    (F := fun ξ x => Complex.exp (((2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) * (f x : ℂ))
    (F' := fun ξ x => ((2 * Real.pi : ℝ) : ℂ) * Complex.I *
      (Complex.exp (((2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) * (g x : ℂ)))
    (bound := fun x => 2 * Real.pi * ‖g x‖)
    (μ := volume)
    (Eventually.of_forall fun ξ =>
      ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp ((continuous_const.mul continuous_id).mul continuous_const)).mul
          continuous_const)).mul (Complex.continuous_ofReal.comp f.continuous)).aestronglyMeasurable)
    hf_int
    ((continuous_const.mul
      ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp ((continuous_const.mul continuous_id).mul continuous_const)).mul
          continuous_const)).mul (Complex.continuous_ofReal.comp g.continuous))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ξ _ => by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)])
    hbound_int
    (Filter.Eventually.of_forall fun x ξ _ => by
      have hl : HasDerivAt (fun w : ℝ => ((2 * Real.pi * x * w : ℝ) : ℂ) * Complex.I)
          (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) ξ := by
        have h1 : HasDerivAt (fun w : ℝ => 2 * Real.pi * x * w) (2 * Real.pi * x) ξ := by
          simpa only [mul_one] using (hasDerivAt_id' ξ).const_mul (2 * Real.pi * x)
        exact h1.ofReal_comp.mul_const Complex.I
      refine (hl.cexp.mul_const (f x : ℂ)).congr_deriv ?_
      have hgx : g x = x * f x := xMulTestFn_apply f x
      rw [hgx]; push_cast; ring)
  exact hd.2

private theorem chiralMomentumFn_xMulDeriv (f : ChiralTestFn) (ξ : ℝ) :
    chiralMomentumFn (xMulDerivTestFn f) ξ =
      -(chiralMomentumFn f ξ +
        (ξ : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * Complex.I * chiralMomentumFn (xMulTestFn f) ξ)) := by
  let g : ChiralTestFn := xMulTestFn f
  let h : ChiralTestFn := xMulDerivTestFn f
  let α : ℂ := ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I
  let F : ℝ → ℂ := fun x => Complex.exp (α * (x : ℂ)) * (g x : ℂ)
  let F' : ℝ → ℂ := fun x =>
    α * (Complex.exp (α * (x : ℂ)) * (g x : ℂ)) +
    Complex.exp (α * (x : ℂ)) * (f x : ℂ) +
    Complex.exp (α * (x : ℂ)) * (h x : ℂ)
  have hderiv (x : ℝ) : HasDerivAt F (F' x) x := by
    have h1 : HasDerivAt (fun t : ℝ => Complex.exp (α * (t : ℂ)))
        (Complex.exp (α * (x : ℂ)) * α) x := by
      have hl : HasDerivAt (fun t : ℝ => α * (t : ℂ)) α x := by
        simpa only [Complex.ofReal_one, mul_one] using (hasDerivAt_id' x).ofReal_comp.const_mul α
      exact hl.cexp
    have h2 : HasDerivAt (fun t : ℝ => (g t : ℂ)) ((f x : ℂ) + (h x : ℂ)) x := by
      have hd_r : HasDerivAt (fun t : ℝ => t * f t) (1 * f x + x * deriv (f : ℝ → ℝ) x) x :=
        (hasDerivAt_id' x).mul (f.differentiableAt (x := x)).hasDerivAt
      have hd_r' : HasDerivAt (fun t : ℝ => g t) (f x + h x) x := by
        have heq : (fun t : ℝ => g t) = fun t => t * f t := funext (xMulTestFn_apply f)
        rw [heq]
        refine hd_r.congr_deriv ?_
        rw [one_mul]
        exact congrArg (f x + ·) (xMulDerivTestFn_apply f x).symm
      simpa only [Complex.ofReal_add] using hd_r'.ofReal_comp
    refine (h1.mul h2).congr_deriv ?_
    dsimp only [F']; ring
  have hint_exp (u : ChiralTestFn) :
      Integrable (fun x : ℝ => Complex.exp (α * (x : ℂ)) * (u x : ℂ)) volume := by
    refine u.integrable.norm.mono' ?_ (ae_of_all _ fun x => ?_)
    · exact ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).mul
        (Complex.continuous_ofReal.comp u.continuous)).aestronglyMeasurable
    · have hexp : α * (x : ℂ) = ((2 * Real.pi * ξ * x : ℝ) : ℂ) * Complex.I := by
        dsimp only [α]; push_cast; ring
      rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
  have hzero_lim (L : Filter ℝ) (hL : Tendsto (fun x : ℝ => |x|) L atTop) :
      Tendsto F L (𝓝 0) := by
    obtain ⟨C, hC⟩ := g.decay' 1 0
    let M : ℝ := max C 0
    have hbound : ∀ᶠ x in L, ‖F x‖ ≤ M / |x| := by
      filter_upwards [(tendsto_atTop.mp hL) 1] with x hx
      have hxpos : 0 < |x| := lt_of_lt_of_le zero_lt_one hx
      have hgx : |x| * ‖g x‖ ≤ M := by
        have h1 := hC x
        rw [pow_one, Real.norm_eq_abs, norm_iteratedFDeriv_zero] at h1
        exact h1.trans (le_max_left _ _)
      have hexp : α * (x : ℂ) = ((2 * Real.pi * ξ * x : ℝ) : ℂ) * Complex.I := by
        dsimp only [α]; push_cast; ring
      dsimp only [F]
      rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        le_div_iff₀ hxpos, mul_comm]
      exact hgx
    exact squeeze_zero_norm' hbound (tendsto_const_nhds.div_atTop hL)
  have h0 := MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv
    (((hint_exp g).const_mul α).add (hint_exp f) |>.add (hint_exp h))
    (hzero_lim atBot tendsto_abs_atBot_atTop) (hzero_lim atTop tendsto_abs_atTop_atTop)
  rw [sub_self] at h0
  have hsplit1 : ∫ x : ℝ, F' x =
      (∫ x : ℝ, (α * (Complex.exp (α * (x : ℂ)) * (g x : ℂ)) +
        Complex.exp (α * (x : ℂ)) * (f x : ℂ))) +
      (∫ x : ℝ, Complex.exp (α * (x : ℂ)) * (h x : ℂ)) :=
    integral_add (((hint_exp g).const_mul α).add (hint_exp f)) (hint_exp h)
  have hsplit2 : ∫ x : ℝ, (α * (Complex.exp (α * (x : ℂ)) * (g x : ℂ)) +
        Complex.exp (α * (x : ℂ)) * (f x : ℂ)) =
      (∫ x : ℝ, α * (Complex.exp (α * (x : ℂ)) * (g x : ℂ))) +
      (∫ x : ℝ, Complex.exp (α * (x : ℂ)) * (f x : ℂ)) :=
    integral_add ((hint_exp g).const_mul α) (hint_exp f)
  rw [hsplit1, hsplit2, integral_const_mul] at h0
  have heq_m (u : ChiralTestFn) :
      ∫ x : ℝ, Complex.exp (α * (x : ℂ)) * (u x : ℂ) = chiralMomentumFn u ξ := by
    rw [chiralMomentumFn_integral_eq u ξ]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only [α]; congr 2; push_cast; ring
  rw [heq_m g, heq_m f, heq_m h] at h0
  have hα : α * chiralMomentumFn g ξ =
      (ξ : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * Complex.I * chiralMomentumFn g ξ) := by
    dsimp only [α]; push_cast; ring
  rw [hα] at h0
  linear_combination h0

private theorem hasDerivAt_chiralDilationOneParticle (f : ChiralTestFn) :
    HasDerivAt (fun s : ℝ => chiralDilationOneParticle s (chiralOneParticleMap f))
      (-(chiralOneParticleMap (xMulDerivTestFn f))) 0 := by
  let φ : SchwartzMap ℝ ℂ := fourierInv (toComplexSchwartz1D f)
  let ψ : SchwartzMap ℝ ℂ := fourierInv (toComplexSchwartz1D (xMulTestFn f))
  let F : ℝ → ℝ → ℂ := fun s ξ => ((Real.exp s : ℝ) : ℂ) * φ (Real.exp s * ξ)
  let F' : ℝ → ℝ → ℂ := fun s ξ => ((Real.exp s : ℝ) : ℂ) *
    (φ (Real.exp s * ξ) +
      ((Real.exp s * ξ : ℝ) : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * Complex.I * ψ (Real.exp s * ξ)))
  have hF_deriv (ξ s : ℝ) : HasDerivAt (fun t : ℝ => F t ξ) (F' s ξ) s := by
    have he : HasDerivAt (fun t : ℝ => ((Real.exp t : ℝ) : ℂ)) ((Real.exp s : ℝ) : ℂ) s :=
      (Real.hasDerivAt_exp s).ofReal_comp
    have harg : HasDerivAt (fun t : ℝ => Real.exp t * ξ) (Real.exp s * ξ) s :=
      (Real.hasDerivAt_exp s).mul_const ξ
    have hφd : HasDerivAt (fun η : ℝ => φ η)
        (((2 * Real.pi : ℝ) : ℂ) * Complex.I * ψ (Real.exp s * ξ)) (Real.exp s * ξ) :=
      hasDerivAt_chiralMomentumFn f (Real.exp s * ξ)
    have hcomp : HasDerivAt (fun t : ℝ => φ (Real.exp t * ξ))
        (((Real.exp s * ξ : ℝ) : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * Complex.I * ψ (Real.exp s * ξ))) s := by
      have h := hφd.scomp s harg
      change HasDerivAt (fun t : ℝ => φ (Real.exp t * ξ))
        ((Real.exp s * ξ) • (((2 * Real.pi : ℝ) : ℂ) * Complex.I * ψ (Real.exp s * ξ))) s at h
      rwa [Complex.real_smul] at h
    refine (he.mul hcomp).congr_deriv ?_
    dsimp only [F']; ring
  have hF'_0 (ξ : ℝ) : F' 0 ξ = -chiralMomentumFn (xMulDerivTestFn f) ξ := by
    dsimp only [F']
    rw [Real.exp_zero, Complex.ofReal_one, one_mul, one_mul, chiralMomentumFn_xMulDeriv f ξ,
      neg_neg]
    rfl
  obtain ⟨C0, hC0⟩ := φ.decay' 0 0
  obtain ⟨C2, hC2⟩ := φ.decay' 2 0
  obtain ⟨D1, hD1⟩ := ψ.decay' 1 0
  obtain ⟨D3, hD3⟩ := ψ.decay' 3 0
  let M : ℝ := 4 * Real.pi ^ 2 * Real.exp 1 *
    ((max C0 0 + max C2 0) + 2 * Real.pi * (max D1 0 + max D3 0)) * Real.exp 2
  have hMnn : 0 ≤ M := by positivity
  have hF'_bound (s : ℝ) (hs : |s| ≤ 1) (ξ : ℝ) (hξ : 0 < ξ) :
      ‖F' s ξ‖ ≤ M * (1 + (2 * Real.pi * ξ) ^ 2)⁻¹ := by
    let η : ℝ := Real.exp s * ξ
    have hηpos : 0 < η := mul_pos (Real.exp_pos s) hξ
    have hφ0 : ‖φ η‖ ≤ max C0 0 := by
      have h := hC0 η; rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
      exact h.trans (le_max_left _ _)
    have hφ2 : η ^ 2 * ‖φ η‖ ≤ max C2 0 := by
      have h := hC2 η; rw [Real.norm_eq_abs, sq_abs, norm_iteratedFDeriv_zero] at h
      exact h.trans (le_max_left _ _)
    have hψ1 : η * ‖ψ η‖ ≤ max D1 0 := by
      have h := hD1 η; rw [pow_one, Real.norm_eq_abs, abs_of_pos hηpos, norm_iteratedFDeriv_zero] at h
      exact h.trans (le_max_left _ _)
    have hψ3 : η ^ 3 * ‖ψ η‖ ≤ max D3 0 := by
      have h := hD3 η; rw [Real.norm_eq_abs, abs_of_pos hηpos, norm_iteratedFDeriv_zero] at h
      exact h.trans (le_max_left _ _)
    have hinner_bd : (1 + η ^ 2) *
        ‖φ η + (η : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * Complex.I * ψ η)‖ ≤
        (max C0 0 + max C2 0) + 2 * Real.pi * (max D1 0 + max D3 0) := by
      have htri : ‖φ η + (η : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * Complex.I * ψ η)‖ ≤
          ‖φ η‖ + 2 * Real.pi * (η * ‖ψ η‖) := by
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I,
          mul_one, Real.norm_of_nonneg hηpos.le, Real.norm_of_nonneg (by positivity)]
        linarith
      calc (1 + η ^ 2) * ‖φ η + (η : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * Complex.I * ψ η)‖
          ≤ (1 + η ^ 2) * (‖φ η‖ + 2 * Real.pi * (η * ‖ψ η‖)) :=
            mul_le_mul_of_nonneg_left htri (by positivity)
        _ = (‖φ η‖ + η ^ 2 * ‖φ η‖) + 2 * Real.pi * (η * ‖ψ η‖ + η ^ 3 * ‖ψ η‖) := by ring
        _ ≤ (max C0 0 + max C2 0) + 2 * Real.pi * (max D1 0 + max D3 0) := by gcongr
    have hexp_le : Real.exp s ≤ Real.exp 1 := Real.exp_le_exp.mpr (abs_le.mp hs).2
    have hexp_ge : Real.exp (-1) ≤ Real.exp s := Real.exp_le_exp.mpr (abs_le.mp hs).1
    have hden_cmp : 1 + (2 * Real.pi * ξ) ^ 2 ≤ (4 * Real.pi ^ 2 * Real.exp 2) * (1 + η ^ 2) := by
      have hpi1 : 1 ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      have he2 : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
      have hsq_exp : 1 ≤ Real.exp 2 * Real.exp s ^ 2 := by
        have h1 : Real.exp (-1) ^ 2 ≤ Real.exp s ^ 2 :=
          pow_le_pow_left₀ (Real.exp_pos _).le hexp_ge 2
        have h2 : Real.exp 2 * Real.exp (-1) ^ 2 = 1 := by
          rw [sq, ← Real.exp_add, ← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (2 : ℝ)]
      have hηsq : η ^ 2 = Real.exp s ^ 2 * ξ ^ 2 := by dsimp [η]; ring
      rw [hηsq]
      nlinarith [sq_nonneg ξ, Real.pi_pos]
    have hden_pos : 0 < 1 + (2 * Real.pi * ξ) ^ 2 := by positivity
    have hden_eta : 0 < 1 + η ^ 2 := by positivity
    have h1 : ‖F' s ξ‖ ≤ Real.exp 1 *
        ((max C0 0 + max C2 0) + 2 * Real.pi * (max D1 0 + max D3 0)) * (1 + η ^ 2)⁻¹ := by
      dsimp only [F']
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos s).le,
        ← div_eq_mul_inv, le_div_iff₀ hden_eta]
      calc Real.exp s * ‖φ η + (η : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * Complex.I * ψ η)‖ * (1 + η ^ 2)
          = Real.exp s * ((1 + η ^ 2) *
              ‖φ η + (η : ℂ) * (((2 * Real.pi : ℝ) : ℂ) * Complex.I * ψ η)‖) := by ring
        _ ≤ Real.exp 1 * ((max C0 0 + max C2 0) + 2 * Real.pi * (max D1 0 + max D3 0)) :=
            mul_le_mul hexp_le hinner_bd (by positivity) (Real.exp_pos _).le
    have h2 : (1 + η ^ 2)⁻¹ ≤ (4 * Real.pi ^ 2 * Real.exp 2) * (1 + (2 * Real.pi * ξ) ^ 2)⁻¹ := by
      rw [inv_eq_one_div, ← div_eq_mul_inv, div_le_div_iff₀ hden_eta hden_pos, one_mul]
      linarith [hden_cmp]
    calc ‖F' s ξ‖
        ≤ Real.exp 1 * ((max C0 0 + max C2 0) + 2 * Real.pi * (max D1 0 + max D3 0)) *
            ((4 * Real.pi ^ 2 * Real.exp 2) * (1 + (2 * Real.pi * ξ) ^ 2)⁻¹) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = M * (1 + (2 * Real.pi * ξ) ^ 2)⁻¹ := by dsimp [M]; ring
  rw [hasDerivAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun s : ℝ =>
      ∫ ξ in Ioi (0 : ℝ), 2 * Real.pi * ξ *
        ‖(s : ℂ)⁻¹ * (F s ξ - F 0 ξ) - F' 0 ξ‖ ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hdom := tendsto_integral_filter_of_dominated_convergence
      (fun ξ : ℝ => (2 * M) ^ 2 * (2 * Real.pi * ξ * ((1 + (2 * Real.pi * ξ) ^ 2)⁻¹) ^ 2))
      (F := fun (s : ℝ) (ξ : ℝ) => 2 * Real.pi * ξ * ‖(s : ℂ)⁻¹ * (F s ξ - F 0 ξ) - F' 0 ξ‖ ^ 2)
      (f := fun _ => (0 : ℝ))
      (l := 𝓝[≠] (0 : ℝ))
      (Eventually.of_forall fun (s : ℝ) => by
        have hF_c (t : ℝ) : Continuous (F t) :=
          continuous_const.mul (φ.continuous.comp (continuous_const.mul continuous_id))
        have hF'_c : Continuous (F' 0) := by
          have heq : F' 0 = fun ξ => -chiralMomentumFn (xMulDerivTestFn f) ξ := funext hF'_0
          rw [heq]
          exact (fourierInv (toComplexSchwartz1D (xMulDerivTestFn f))).continuous.neg
        exact ((continuous_const.mul continuous_id).mul
          (((continuous_const.mul ((hF_c s).sub (hF_c 0))).sub hF'_c).norm.pow 2)).aestronglyMeasurable)
      (by
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one),
          self_mem_nhdsWithin] with s hsball hsne
        rw [ae_restrict_iff' measurableSet_Ioi]
        refine Filter.Eventually.of_forall fun ξ hξ => ?_
        have hξpos : 0 < ξ := hξ
        have hmv := (convex_ball (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun t => F t ξ) (f' := fun t => F' t ξ)
          (C := M * (1 + (2 * Real.pi * ξ) ^ 2)⁻¹)
          (fun t _ => (hF_deriv ξ t).hasDerivWithinAt)
          (fun t ht => hF'_bound t (by
            rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht; exact ht.le) ξ hξpos)
          (Metric.mem_ball_self zero_lt_one) hsball
        have hs0 : s ≠ 0 := Set.mem_compl_singleton_iff.mp hsne
        have hne : |s| ≠ 0 := abs_ne_zero.mpr hs0
        have hq : ‖(s : ℂ)⁻¹ * (F s ξ - F 0 ξ)‖ ≤ M * (1 + (2 * Real.pi * ξ) ^ 2)⁻¹ := by
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
          have hmv' : ‖F s ξ - F 0 ξ‖ ≤ M * (1 + (2 * Real.pi * ξ) ^ 2)⁻¹ * |s| := by
            simpa only [sub_zero, Real.norm_eq_abs] using hmv
          calc |s|⁻¹ * ‖F s ξ - F 0 ξ‖
              ≤ |s|⁻¹ * (M * (1 + (2 * Real.pi * ξ) ^ 2)⁻¹ * |s|) :=
                mul_le_mul_of_nonneg_left hmv' (inv_nonneg.mpr (abs_nonneg _))
            _ = M * (1 + (2 * Real.pi * ξ) ^ 2)⁻¹ := by field_simp [hne]
        have hb0 := hF'_bound 0 (by simp) ξ hξpos
        have htri : ‖(s : ℂ)⁻¹ * (F s ξ - F 0 ξ) - F' 0 ξ‖ ≤
            (2 * M) * (1 + (2 * Real.pi * ξ) ^ 2)⁻¹ := by
          calc _ ≤ ‖(s : ℂ)⁻¹ * (F s ξ - F 0 ξ)‖ + ‖F' 0 ξ‖ := norm_sub_le _ _
            _ ≤ M * (1 + (2 * Real.pi * ξ) ^ 2)⁻¹ + M * (1 + (2 * Real.pi * ξ) ^ 2)⁻¹ :=
                add_le_add hq hb0
            _ = (2 * M) * (1 + (2 * Real.pi * ξ) ^ 2)⁻¹ := by ring
        rw [Real.norm_of_nonneg (by positivity)]
        have hsq' : ‖(s : ℂ)⁻¹ * (F s ξ - F 0 ξ) - F' 0 ξ‖ ^ 2 ≤
            (2 * M) ^ 2 * ((1 + (2 * Real.pi * ξ) ^ 2)⁻¹) ^ 2 := by
          simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) htri 2
        calc 2 * Real.pi * ξ * ‖(s : ℂ)⁻¹ * (F s ξ - F 0 ξ) - F' 0 ξ‖ ^ 2
            ≤ 2 * Real.pi * ξ * ((2 * M) ^ 2 * ((1 + (2 * Real.pi * ξ) ^ 2)⁻¹) ^ 2) := by gcongr
          _ = (2 * M) ^ 2 * (2 * Real.pi * ξ * ((1 + (2 * Real.pi * ξ) ^ 2)⁻¹) ^ 2) := by ring)
      (integrableOn_chiralWeight_inv_sq_poly.const_mul ((2 * M) ^ 2))
      (ae_of_all _ fun ξ => by
        have hd := hasDerivAt_iff_tendsto_slope.mp (hF_deriv ξ 0)
        have h1 : Tendsto (fun s : ℝ => 2 * Real.pi * ξ * ‖slope (fun t => F t ξ) 0 s - F' 0 ξ‖ ^ 2)
            (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
          simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero] using
            ((tendsto_iff_norm_sub_tendsto_zero.mp hd).pow 2).const_mul (2 * Real.pi * ξ)
        refine h1.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s _
        simp only [slope_def_module, sub_zero, Complex.real_smul, Complex.ofReal_inv])
    simpa only [integral_zero] using hdom
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s _
  have hnorm_sq : ‖slope (fun t => chiralDilationOneParticle t (chiralOneParticleMap f)) 0 s -
      (-(chiralOneParticleMap (xMulDerivTestFn f)))‖ ^ 2 =
      ∫ ξ in Ioi (0 : ℝ), 2 * Real.pi * ξ * ‖(s : ℂ)⁻¹ * (F s ξ - F 0 ξ) - F' 0 ξ‖ ^ 2 := by
    let v : ChiralOneParticleSpace :=
      slope (fun t => chiralDilationOneParticle t (chiralOneParticleMap f)) 0 s -
        (-(chiralOneParticleMap (xMulDerivTestFn f)))
    have hself : (inner ℂ v v).re = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) v
    rw [← hself, chiralOneParticle_inner_eq]
    have hcoe_v : ∀ᵐ ξ ∂(volume.restrict (Ioi (0 : ℝ))),
        (v : ℝ → ℂ) ξ = (s : ℂ)⁻¹ * (F s ξ - F 0 ξ) - F' 0 ξ := by
      have h1 := ae_Ioi_of_ae_chiralMomentum (chiralDilationOneParticle_oneParticleMap_coeFn s f)
      have h0 := ae_Ioi_of_ae_chiralMomentum (chiralDilationOneParticle_oneParticleMap_coeFn 0 f)
      have hd := ae_Ioi_of_ae_chiralMomentum (chiralOneParticleMap_coeFn (xMulDerivTestFn f))
      have hsub1 := ae_Ioi_of_ae_chiralMomentum
        (Lp.coeFn_sub (chiralDilationOneParticle s (chiralOneParticleMap f))
          (chiralDilationOneParticle 0 (chiralOneParticleMap f)))
      have hsm := ae_Ioi_of_ae_chiralMomentum
        (Lp.coeFn_smul (s⁻¹ : ℝ)
          (chiralDilationOneParticle s (chiralOneParticleMap f) -
            chiralDilationOneParticle 0 (chiralOneParticleMap f)))
      have hneg := ae_Ioi_of_ae_chiralMomentum
        (Lp.coeFn_neg (chiralOneParticleMap (xMulDerivTestFn f)))
      have hsub2 := ae_Ioi_of_ae_chiralMomentum
        (Lp.coeFn_sub
          ((s⁻¹ : ℝ) • (chiralDilationOneParticle s (chiralOneParticleMap f) -
            chiralDilationOneParticle 0 (chiralOneParticleMap f)))
          (-(chiralOneParticleMap (xMulDerivTestFn f))))
      filter_upwards [h1, h0, hd, hsub1, hsm, hneg, hsub2] with
        ξ h1ξ h0ξ hdξ hs1 hsmξ hnξ hs2
      have hv_eq : v = (s⁻¹ : ℝ) • (chiralDilationOneParticle s (chiralOneParticleMap f) -
          chiralDilationOneParticle 0 (chiralOneParticleMap f)) -
          (-(chiralOneParticleMap (xMulDerivTestFn f))) := by
        dsimp only [v]; rw [slope_def_module, sub_zero]
      rw [hv_eq, hs2, Pi.sub_apply, hsmξ, Pi.smul_apply, hs1, Pi.sub_apply, hnξ, Pi.neg_apply,
        h1ξ, h0ξ, hdξ, Complex.real_smul, Complex.ofReal_inv, hF'_0 ξ]
      rfl
    have hcongr : ∫ ξ in Ioi (0 : ℝ), ((2 * Real.pi * ξ : ℝ) : ℂ) *
        (starRingEnd ℂ ((v : ℝ → ℂ) ξ) * (v : ℝ → ℂ) ξ) =
        ∫ ξ in Ioi (0 : ℝ), ((2 * Real.pi * ξ *
          ‖(s : ℂ)⁻¹ * (F s ξ - F 0 ξ) - F' 0 ξ‖ ^ 2 : ℝ) : ℂ) := by
      refine integral_congr_ae ?_
      filter_upwards [hcoe_v] with ξ hξ
      rw [hξ, mul_comm (starRingEnd ℂ _), Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; ring
    rw [hcongr, integral_complex_ofReal, Complex.ofReal_re]
  dsimp only [Function.comp_def]
  rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]

private theorem im_inner_neg_xMulDeriv (f : ChiralTestFn) :
    (inner ℂ (chiralOneParticleMap f) (-(chiralOneParticleMap (xMulDerivTestFn f)))).im =
      ∫ x : ℝ, x * chiralEnergyDensity f x := by
  rw [inner_neg_right, Complex.neg_im, chiralOneParticleMap_im_inner f (xMulDerivTestFn f),
    integral_mul_deriv_eq_neg_integral_deriv_mul f (xMulDerivTestFn f)]
  have hneg_int : ∫ x : ℝ, -deriv (f : ℝ → ℝ) x * xMulDerivTestFn f x =
      -(∫ x : ℝ, deriv (f : ℝ → ℝ) x * xMulDerivTestFn f x) := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x => by ring)
  have heq : ∫ x : ℝ, deriv (f : ℝ → ℝ) x * xMulDerivTestFn f x =
      2 * ∫ x : ℝ, x * chiralEnergyDensity f x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [xMulDerivTestFn_apply, chiralEnergyDensity]
    change deriv (f : ℝ → ℝ) x * (x * deriv (f : ℝ → ℝ) x) =
      2 * (x * (1 / 2 * deriv (f : ℝ → ℝ) x ^ 2))
    ring
  rw [hneg_int, heq]; ring

private theorem chiralWeylState_eq_expVec (f : ChiralTestFn) :
    chiralWeylState f =
      Complex.exp ((-(‖chiralOneParticleMap f‖ ^ 2 / 2) : ℝ)) •
        expVec (Complex.I • chiralOneParticleMap f) := by
  unfold chiralWeylState chiralWeylUnitary chiralVacuum
  rw [← expVec_zero, segalUnitaryGroup_expVec]
  simp only [one_pow, one_div, Complex.ofReal_one, mul_one, inner_zero_right, mul_zero, add_zero,
    zero_add]
  congr 2
  push_cast; ring

private theorem chiralWeylState_dilation_characteristic (f : ChiralTestFn) (t : ℝ) :
    inner ℂ (chiralWeylState f)
        (((BorelPVM.stoneGroupB chiralDilationPVM).U t).toClm (chiralWeylState f)) =
      Complex.exp
        (inner ℂ (chiralOneParticleMap f)
          (chiralDilationOneParticle (-2 * Real.pi * t) (chiralOneParticleMap f)) -
          ((‖chiralOneParticleMap f‖ ^ 2 : ℝ) : ℂ)) := by
  rw [stoneGroupB_chiralDilationPVM, chiralWeylState_eq_expVec f]
  change inner ℂ (Complex.exp ((-(‖chiralOneParticleMap f‖ ^ 2 / 2) : ℝ)) •
      expVec (Complex.I • chiralOneParticleMap f))
    (secondQuantization ChiralOneParticleSpace
      (chiralDilationOneParticle (-2 * Real.pi * t)).toLinearIsometry
      (Complex.exp ((-(‖chiralOneParticleMap f‖ ^ 2 / 2) : ℝ)) •
        expVec (Complex.I • chiralOneParticleMap f))) = _
  rw [map_smul, secondQuantization_expVec, map_smul, inner_smul_left, inner_smul_right,
    inner_expVec, inner_smul_left, inner_smul_right, Complex.conj_I, neg_mul,
    ← mul_assoc Complex.I Complex.I, Complex.I_mul_I, neg_one_mul, neg_neg,
    ← Complex.exp_conj, Complex.conj_ofReal, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  change ((-(‖chiralOneParticleMap f‖ ^ 2 / 2) : ℝ) : ℂ) +
      ((-(‖chiralOneParticleMap f‖ ^ 2 / 2) : ℝ) : ℂ) +
      inner ℂ (chiralOneParticleMap f)
        (chiralDilationOneParticle (-2 * Real.pi * t) (chiralOneParticleMap f)) = _
  push_cast; ring

private theorem chiralWeylState_dilation_moments (f : ChiralTestFn) :
    let μ := BorelPVM.scalarPVMMeasureB chiralDilationPVM (chiralWeylState f)
    let E := 2 * Real.pi * ∫ x : ℝ, x * chiralEnergyDensity f x
    Integrable (fun s : ℝ => s) μ ∧
    Integrable (fun s : ℝ => s ^ 2) μ ∧
    -(∫ s : ℝ, s ∂μ) = E ∧
    (∫ s : ℝ, s ^ 2 ∂μ) ≤
      E ^ 2 + 4 * Real.pi ^ 2 * ‖chiralOneParticleMap (xMulDerivTestFn f)‖ ^ 2 := by
  intro μ E
  let u : ChiralOneParticleSpace := chiralOneParticleMap f
  let v : ChiralOneParticleSpace := chiralOneParticleMap (xMulDerivTestFn f)
  let vNeg : ChiralOneParticleSpace := -v
  let U1 : ℝ → ChiralOneParticleSpace ≃ₗᵢ[ℂ] ChiralOneParticleSpace := chiralDilationOneParticle
  have hU1_mul (σ s : ℝ) (x : ChiralOneParticleSpace) : U1 (σ + s) x = U1 σ (U1 s x) := by
    change chiralMobiusOneParticle (dilationSL2R (σ + s)) x =
      chiralMobiusOneParticle (dilationSL2R σ) (chiralMobiusOneParticle (dilationSL2R s) x)
    rw [dilationSL2R_add, chiralMobiusOneParticle_mul]
  have hU1_zero (x : ChiralOneParticleSpace) : U1 0 x = x := by
    change chiralMobiusOneParticle (dilationSL2R 0) x = x
    rw [dilationSL2R_zero, chiralMobiusOneParticle_one]
  have hU1_deriv (σ : ℝ) : HasDerivAt (fun s : ℝ => U1 s u) (U1 σ vNeg) σ := by
    have h0 : HasDerivAt (fun s : ℝ => U1 s u) vNeg 0 := hasDerivAt_chiralDilationOneParticle f
    have hcomp : HasDerivAt (fun s : ℝ => U1 σ (U1 (s - σ) u)) (U1 σ vNeg) σ := by
      have hlin : HasDerivAt (fun s : ℝ => s - σ) 1 σ := (hasDerivAt_id σ).sub_const σ
      have h0' : HasDerivAt (fun s : ℝ => U1 s u) vNeg (σ - σ) := by
        simpa only [sub_self] using h0
      have h1 : HasDerivAt (fun s : ℝ => U1 (s - σ) u) vNeg σ := by
        have hs := HasDerivAt.scomp (h := fun s : ℝ => s - σ) σ h0' hlin
        change HasDerivAt (fun s : ℝ => U1 (s - σ) u) ((1 : ℝ) • vNeg) σ at hs
        rwa [one_smul] at hs
      exact ((U1 σ).toLinearIsometry.toContinuousLinearMap.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
        σ h1
    refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    dsimp only; rw [← hU1_mul, add_sub_cancel]
  let α : ℝ → ℂ := fun σ => inner ℂ u (U1 σ u)
  let α' : ℝ → ℂ := fun σ => inner ℂ u (U1 σ vNeg)
  have hα_deriv (σ : ℝ) : HasDerivAt α (α' σ) σ :=
    ((innerSL ℂ u).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt σ (hU1_deriv σ)
  have hα'_eq (σ : ℝ) : α' σ = inner ℂ (U1 (-σ) u) vNeg := by
    dsimp only [α']
    rw [← (U1 (-σ)).inner_map_map u (U1 σ vNeg), ← hU1_mul, neg_add_cancel, hU1_zero]
  have hα'_deriv0 : HasDerivAt α' (inner ℂ (-vNeg) vNeg) 0 := by
    have hfun : α' = fun σ => (starRingEnd ℂ) (inner ℂ vNeg (U1 (-σ) u)) := by
      funext σ; rw [hα'_eq σ, inner_conj_symm]
    rw [hfun]
    have hneg : HasDerivAt (fun s : ℝ => U1 (-s) u) (-vNeg) 0 := by
      have h0' : HasDerivAt (fun s : ℝ => U1 s u) (U1 0 vNeg) (-0) := by
        simpa only [neg_zero] using hU1_deriv 0
      have h1 := h0'.scomp 0 (hasDerivAt_neg (0 : ℝ))
      change HasDerivAt (fun s : ℝ => U1 (-s) u) ((-1 : ℝ) • U1 0 vNeg) 0 at h1
      rwa [hU1_zero, neg_one_smul] at h1
    have hinner := ((innerSL ℂ vNeg).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt 0 hneg
    have hconj := (Complex.conjCLE.hasFDerivAt).comp_hasDerivAt 0 hinner
    refine hconj.congr_deriv ?_
    change (starRingEnd ℂ) (inner ℂ vNeg (-vNeg)) = inner ℂ (-vNeg) vNeg
    exact inner_conj_symm (-vNeg) vNeg
  have hre_uv0 : (inner ℂ u vNeg).re = 0 := by
    have heven : ∀ σ : ℝ, (α (-σ)).re = (α σ).re := fun σ => by
      dsimp only [α]
      have h1 : inner ℂ u (U1 (-σ) u) = inner ℂ (U1 σ u) u := by
        rw [← (U1 σ).inner_map_map, ← hU1_mul, add_neg_cancel, hU1_zero]
      rw [h1, ← inner_conj_symm, Complex.conj_re]
    have hslope_pos : Tendsto (fun σ : ℝ => ((α σ).re - (α 0).re) / σ) (𝓝[≠] (0 : ℝ))
        (𝓝 ((inner ℂ u vNeg).re)) := by
      have h1 := (Complex.continuous_re.tendsto _).comp (hasDerivAt_iff_tendsto_slope.mp (hα_deriv 0))
      have h0eq : (α' 0).re = (inner ℂ u vNeg).re := by dsimp only [α']; rw [hU1_zero]
      rw [h0eq] at h1
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with σ _
      simp only [Function.comp_def, slope_def_module, sub_zero, Complex.real_smul,
        Complex.re_ofReal_mul, Complex.sub_re, div_eq_inv_mul]
    have hslope_neg : Tendsto (fun σ : ℝ => ((α σ).re - (α 0).re) / σ) (𝓝[≠] (0 : ℝ))
        (𝓝 (-((inner ℂ u vNeg).re))) := by
      have hneg_map : Tendsto (fun σ : ℝ => -σ) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨(by simpa only [neg_zero] using
          (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds), ?_⟩
        filter_upwards [self_mem_nhdsWithin] with σ hσ
        exact neg_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hσ)
      have h2 := (hslope_pos.comp hneg_map).neg
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with σ _
      simp only [Function.comp_def, heven σ, div_neg, neg_neg]
    linarith [tendsto_nhds_unique hslope_pos hslope_neg]
  let φ : ℝ → ℂ := fun t => Complex.exp (α (-2 * Real.pi * t) - ((‖u‖ ^ 2 : ℝ) : ℂ))
  let φ' : ℝ → ℂ := fun t => φ t * (((-2 * Real.pi : ℝ) : ℂ) * α' (-2 * Real.pi * t))
  have hφ_eq (t : ℝ) :
      inner ℂ (chiralWeylState f)
          (((BorelPVM.stoneGroupB chiralDilationPVM).U t).toClm (chiralWeylState f)) = φ t :=
    chiralWeylState_dilation_characteristic f t
  have hφ_deriv (t : ℝ) : HasDerivAt φ (φ' t) t := by
    have hlin : HasDerivAt (fun s : ℝ => -2 * Real.pi * s) (-2 * Real.pi) t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-2 * Real.pi)
    have hαt : HasDerivAt (fun s : ℝ => α (-2 * Real.pi * s))
        (((-2 * Real.pi : ℝ) : ℂ) * α' (-2 * Real.pi * t)) t := by
      have h := (hα_deriv (-2 * Real.pi * t)).scomp t hlin
      change HasDerivAt (fun s : ℝ => α (-2 * Real.pi * s))
        ((-2 * Real.pi) • α' (-2 * Real.pi * t)) t at h
      rwa [Complex.real_smul] at h
    exact (hαt.sub_const ((‖u‖ ^ 2 : ℝ) : ℂ)).cexp
  have hφ0 : φ 0 = 1 := by
    dsimp only [φ, α]
    rw [mul_zero, hU1_zero, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    change Complex.exp (((‖u‖ : ℂ) ^ 2) - ((‖u‖ : ℂ) ^ 2)) = 1
    rw [sub_self, Complex.exp_zero]
  have hφ'0 : φ' 0 = (-(E : ℂ)) * Complex.I := by
    dsimp only [φ', α']
    rw [hφ0, one_mul, mul_zero, hU1_zero]
    have huv : inner ℂ u vNeg = ((inner ℂ u vNeg).im : ℂ) * Complex.I := by
      apply Complex.ext
      · simp [hre_uv0]
      · simp
    rw [huv]
    have hE_eq : E = 2 * Real.pi * (inner ℂ u vNeg).im := by
      dsimp only [E, vNeg, v, u]
      rw [im_inner_neg_xMulDeriv f]
    rw [hE_eq]
    push_cast; ring
  have hφ'0_re : (φ' 0).re = 0 := by rw [hφ'0]; simp
  let L : ℝ := E ^ 2 + 4 * Real.pi ^ 2 * ‖v‖ ^ 2
  have hφ''0 : HasDerivAt φ' ((-(L : ℝ) : ℂ)) 0 := by
    have hlin : HasDerivAt (fun s : ℝ => -2 * Real.pi * s) (-2 * Real.pi) 0 := by
      simpa only [mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul (-2 * Real.pi)
    have hα't : HasDerivAt (fun s : ℝ => α' (-2 * Real.pi * s))
        (((-2 * Real.pi : ℝ) : ℂ) * inner ℂ (-vNeg) vNeg) 0 := by
      have h0' : HasDerivAt α' (inner ℂ (-vNeg) vNeg) (-2 * Real.pi * 0) := by
        simpa only [mul_zero] using hα'_deriv0
      have h := h0'.scomp 0 hlin
      change HasDerivAt (fun s : ℝ => α' (-2 * Real.pi * s))
        ((-2 * Real.pi) • inner ℂ (-vNeg) vNeg) 0 at h
      rwa [Complex.real_smul] at h
    have hprod := (hφ_deriv 0).mul (hα't.const_mul ((-2 * Real.pi : ℝ) : ℂ))
    refine hprod.congr_deriv ?_
    have ha0 : ((-2 * Real.pi : ℝ) : ℂ) * α' (-2 * Real.pi * 0) = φ' 0 := by
      dsimp only [φ']; rw [hφ0, one_mul]
    have hvv : inner ℂ (-vNeg) vNeg = -((‖v‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [vNeg]
      rw [neg_neg, inner_neg_right, inner_self_eq_norm_sq_to_K]
      push_cast; rfl
    rw [ha0, hφ'0, hφ0, hvv]
    dsimp only [L]
    push_cast
    linear_combination (E : ℂ) ^ 2 * Complex.I_sq
  let F : ℝ → ℝ := fun t => 2 - 2 * (φ t).re
  let G : ℝ → ℝ := fun t => -2 * (φ' t).re
  have hF0 : F 0 = 0 := by simp [F, hφ0]
  have hG0 : G 0 = 0 := by simp [G, hφ'0_re]
  have hFG (t : ℝ) : HasDerivAt F (G t) t := by
    have hre : HasDerivAt (fun s : ℝ => (φ s).re) ((φ' t).re) t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hφ_deriv t)
    refine ((hasDerivAt_const t (2 : ℝ)).sub (hre.const_mul 2)).congr_deriv ?_
    dsimp only [G]; ring
  have hG_diff : HasDerivAt G (2 * L) 0 := by
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hφ''0
    refine (hre.const_mul (-2 : ℝ)).congr_deriv ?_
    simp only [Complex.reCLM_apply, Complex.neg_re, Complex.ofReal_re]; ring
  have hF_lim : Tendsto (fun t : ℝ => F t / t ^ 2) (𝓝[≠] 0) (𝓝 L) := by
    have hslope : Tendsto (fun c : ℝ => (G c / c) / 2) (𝓝[≠] 0) (𝓝 L) := by
      have hs := hasDerivAt_iff_tendsto_slope.mp hG_diff
      have hs' : Tendsto (fun c : ℝ => G c / c) (𝓝[≠] 0) (𝓝 (2 * L)) := by
        refine hs.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with c _
        simp [slope_def_field, hG0]
      have hd := hs'.div_const 2
      have hdiv : 2 * L / 2 = L := by ring
      rwa [hdiv] at hd
    rw [Metric.tendsto_nhdsWithin_nhds] at hslope ⊢
    intro ε hε
    obtain ⟨δ, hδ, hδ_spec⟩ := hslope ε hε
    refine ⟨δ, hδ, fun {t} htne htdist => ?_⟩
    have htab : |t| < δ := by simpa [Real.dist_eq] using htdist
    rcases lt_or_gt_of_ne htne with hneg | hpos
    · obtain ⟨c, hc, hrat⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
        (f := F) (f' := G) (g := fun s : ℝ => s ^ 2) (g' := fun s : ℝ => 2 * s) hneg
        (fun s _ => (hFG s).continuousAt.continuousWithinAt) (fun s _ => hFG s)
        (fun s _ => (continuous_pow 2).continuousAt.continuousWithinAt)
        (fun s _ => (hasDerivAt_pow 2 s).congr_deriv (by norm_num))
      have hc_ne : c ≠ 0 := hc.2.ne
      have hcdist : dist c 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_neg hc.2]
        have hab : -t < δ := by rwa [abs_of_neg hneg] at htab
        linarith [hc.1]
      have heq : F t / t ^ 2 = (G c / c) / 2 := by
        rw [hF0, zero_pow (by decide : 2 ≠ 0), zero_sub, zero_sub] at hrat
        rw [div_div, div_eq_div_iff (pow_ne_zero 2 htne) (mul_ne_zero hc_ne two_ne_zero)]
        linarith
      rw [heq]; exact hδ_spec hc_ne hcdist
    · obtain ⟨c, hc, hrat⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
        (f := F) (f' := G) (g := fun s : ℝ => s ^ 2) (g' := fun s : ℝ => 2 * s) hpos
        (fun s _ => (hFG s).continuousAt.continuousWithinAt) (fun s _ => hFG s)
        (fun s _ => (continuous_pow 2).continuousAt.continuousWithinAt)
        (fun s _ => (hasDerivAt_pow 2 s).congr_deriv (by norm_num))
      have hc_ne : c ≠ 0 := hc.1.ne'
      have hcdist : dist c 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]
        have hab : t < δ := by rwa [abs_of_pos hpos] at htab
        linarith [hc.2]
      have heq : F t / t ^ 2 = (G c / c) / 2 := by
        rw [hF0, zero_pow (by decide : 2 ≠ 0), sub_zero, sub_zero] at hrat
        rw [div_div, div_eq_div_iff (pow_ne_zero 2 htne) (mul_ne_zero hc_ne two_ne_zero)]
        linarith
      rw [heq]; exact hδ_spec hc_ne hcdist
  have h2_mem : Tendsto (fun t : ℝ =>
      (2 - 2 * (inner ℂ (chiralWeylState f)
        (((BorelPVM.stoneGroupB chiralDilationPVM).U t).toClm (chiralWeylState f))).re) / t ^ 2)
      (𝓝[≠] 0) (𝓝 L) := hF_lim.congr fun t => by rw [hφ_eq t]
  have hd_mem : HasDerivAt (fun t : ℝ =>
      inner ℂ (chiralWeylState f)
        (((BorelPVM.stoneGroupB chiralDilationPVM).U t).toClm (chiralWeylState f)))
      (φ' 0) 0 := (hφ_deriv 0).congr_of_eventuallyEq (Eventually.of_forall hφ_eq)
  obtain ⟨_, hint1, _, hmom1⟩ := mem_generator_domain_and_moment_of_second_diff_tendsto
    chiralDilationPVM (chiralWeylState_norm f) h2_mem hd_mem
  have hmom1_eq : -(∫ s : ℝ, s ∂μ) = E := by
    rw [hmom1, hφ'0]
    simp
  have hμ_univ : μ.real Set.univ = 1 := by
    rw [Measure.real, BorelPVM.scalarPVMMeasureB_univ, chiralWeylState_norm, mul_one,
      ENNReal.toReal_ofReal zero_le_one]
  have hφ_re (t : ℝ) : (φ t).re = ∫ s : ℝ, Real.cos (t * s) ∂μ := by
    rw [← hφ_eq t, BorelPVM.stoneGroupB_U_toClm_eq_offDiagOpB, BorelPVM.offDiagOpB_inner,
      BorelPVM.offDiagIntegralB_self]
    have hint_e : Integrable (fun s : ℝ => PhysProof.expFun t s) μ := by
      refine (integrable_const (1 : ℝ)).mono' (by unfold PhysProof.expFun; fun_prop)
        (ae_of_all _ fun s => ?_)
      unfold PhysProof.expFun
      have h : Complex.I * (t : ℂ) * (s : ℂ) = ((t * s : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [h, Complex.norm_exp_ofReal_mul_I]
    have hre_int := Complex.reCLM.integral_comp_comm hint_e
    change (∫ s : ℝ, PhysProof.expFun t s ∂μ).re = _
    rw [← Complex.reCLM_apply, ← hre_int]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    change (PhysProof.expFun t s).re = Real.cos (t * s)
    unfold PhysProof.expFun
    have h : Complex.I * (t : ℂ) * (s : ℂ) = ((t * s : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h, Complex.exp_ofReal_mul_I_re]
  have hF_int (t : ℝ) : F t = ∫ s : ℝ, (2 - 2 * Real.cos (t * s)) ∂μ := by
    have hint_cos : Integrable (fun s : ℝ => Real.cos (t * s)) μ :=
      (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun s => by
        simpa [Real.norm_eq_abs] using Real.abs_cos_le_one (t * s))
    rw [integral_sub (integrable_const (2 : ℝ)) (hint_cos.const_mul 2), integral_const,
      integral_const_mul, smul_eq_mul, hμ_univ, one_mul, ← hφ_re t]
  let tk : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have htk_pos (k : ℕ) : 0 < tk k := by dsimp [tk]; positivity
  have htk_lim : Tendsto tk atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun k => (htk_pos k).ne'⟩
  have hpt_lim (s : ℝ) :
      Tendsto (fun k : ℕ => ENNReal.ofReal ((2 - 2 * Real.cos (tk k * s)) / tk k ^ 2))
        atTop (𝓝 (ENNReal.ofReal (s ^ 2))) := by
    have hsin_deriv : HasDerivAt (fun t : ℝ => Real.sin (t * s / 2)) (s / 2) 0 := by
      have hlin : HasDerivAt (fun t : ℝ => t * s / 2) (s / 2) 0 := by
        simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const s).div_const 2
      exact hlin.sin.congr_deriv (by simp)
    have hslope' : Tendsto (fun t : ℝ => Real.sin (t * s / 2) / t) (𝓝[≠] 0) (𝓝 (s / 2)) := by
      refine (hasDerivAt_iff_tendsto_slope.mp hsin_deriv).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _; simp [slope_def_field]
    have hsq : Tendsto (fun t : ℝ => 4 * (Real.sin (t * s / 2) / t) ^ 2) (𝓝[≠] 0) (𝓝 (s ^ 2)) := by
      have h := (hslope'.pow 2).const_mul 4
      have heq : 4 * (s / 2) ^ 2 = s ^ 2 := by ring
      rwa [heq] at h
    have hreal : Tendsto (fun k : ℕ => (2 - 2 * Real.cos (tk k * s)) / tk k ^ 2)
        atTop (𝓝 (s ^ 2)) := by
      refine (hsq.comp htk_lim).congr fun k => ?_
      have hcos : 2 - 2 * Real.cos (tk k * s) = 4 * Real.sin (tk k * s / 2) ^ 2 := by
        have h1 := Real.cos_two_mul' (tk k * s / 2)
        rw [show 2 * (tk k * s / 2) = tk k * s by ring] at h1
        linarith [Real.sin_sq_add_cos_sq (tk k * s / 2)]
      rw [Function.comp_apply, hcos]; ring
    exact (ENNReal.continuous_ofReal.tendsto (s ^ 2)).comp hreal
  have hlint_k (k : ℕ) :
      ∫⁻ s : ℝ, ENNReal.ofReal ((2 - 2 * Real.cos (tk k * s)) / tk k ^ 2) ∂μ =
        ENNReal.ofReal (F (tk k) / tk k ^ 2) := by
    have hnn (s : ℝ) : 0 ≤ (2 - 2 * Real.cos (tk k * s)) / tk k ^ 2 :=
      div_nonneg (by linarith [Real.cos_le_one (tk k * s)]) (sq_nonneg _)
    have hint_k : Integrable (fun s : ℝ => (2 - 2 * Real.cos (tk k * s)) / tk k ^ 2) μ := by
      refine (integrable_const (4 / tk k ^ 2)).mono' (by fun_prop) (ae_of_all _ fun s => ?_)
      rw [Real.norm_of_nonneg (hnn s)]
      exact div_le_div_of_nonneg_right (by linarith [Real.neg_one_le_cos (tk k * s)]) (sq_nonneg _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_k (ae_of_all _ hnn),
      integral_div, hF_int (tk k)]
  have hfatou : ∫⁻ s : ℝ, ENNReal.ofReal (s ^ 2) ∂μ ≤ ENNReal.ofReal L := by
    have hliminf_eq : (fun s : ℝ => ENNReal.ofReal (s ^ 2)) =
        fun s => Filter.liminf
          (fun k : ℕ => ENNReal.ofReal ((2 - 2 * Real.cos (tk k * s)) / tk k ^ 2)) atTop := by
      funext s; exact (hpt_lim s).liminf_eq.symm
    rw [hliminf_eq]
    refine (MeasureTheory.lintegral_liminf_le fun k => by fun_prop).trans ?_
    have hlim_val : Tendsto (fun k : ℕ =>
        ∫⁻ s : ℝ, ENNReal.ofReal ((2 - 2 * Real.cos (tk k * s)) / tk k ^ 2) ∂μ)
        atTop (𝓝 (ENNReal.ofReal L)) := by
      simp_rw [hlint_k]
      exact (ENNReal.continuous_ofReal.tendsto L).comp (hF_lim.comp htk_lim)
    exact hlim_val.liminf_eq.le
  have hint2 : Integrable (fun s : ℝ => s ^ 2) μ := by
    refine ⟨(continuous_pow 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun s : ℝ => ‖s ^ 2‖ₑ) = fun s => ENNReal.ofReal (s ^ 2) := by
      funext s; rw [Real.eNorm_eq_ofReal (sq_nonneg s)]
    rw [heq]
    exact lt_of_le_of_lt hfatou ENNReal.ofReal_lt_top
  have hmom2 : (∫ s : ℝ, s ^ 2 ∂μ) ≤ L := by
    have hof : ENNReal.ofReal (∫ s : ℝ, s ^ 2 ∂μ) ≤ ENNReal.ofReal L := by
      rw [ofReal_integral_eq_lintegral_ofReal hint2 (ae_of_all _ fun s => sq_nonneg s)]
      exact hfatou
    exact (ENNReal.ofReal_le_ofReal_iff (by dsimp [L]; positivity)).mp hof
  exact ⟨hint1, hint2, hmom1_eq, hmom2⟩

private theorem chiralEnergyDensity_nonneg (f : ChiralTestFn) (x : ℝ) :
    0 ≤ chiralEnergyDensity f x := by
  unfold chiralEnergyDensity; positivity

private def chiralGraphProj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : RelativeCyclicSeparatingData H) (p : HilbertPair H) :
    HilbertPair H :=
  HilbertPair.pair
    (S.blockA (WithLp.fstL 2 ℂ H H p) + S.blockB (WithLp.sndL 2 ℂ H H p))
    (S.blockC (WithLp.fstL 2 ℂ H H p) + S.blockD (WithLp.sndL 2 ℂ H H p))

private theorem chiralGraphProj_pair_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : RelativeCyclicSeparatingData H) (x : H) :
    chiralGraphProj S (HilbertPair.pair x 0) = HilbertPair.pair (S.A x) (S.blockC x) := by
  unfold chiralGraphProj
  apply WithLp.ofLp_injective 2
  ext1
  · change S.blockA x + S.blockB 0 = S.A x
    rw [map_zero, add_zero, S.A_apply]
  · change S.blockC x + S.blockD 0 = S.blockC x
    rw [map_zero, add_zero]

private theorem chiralGraphProj_mem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : RelativeCyclicSeparatingData H) (p : HilbertPair H) :
    chiralGraphProj S p ∈ S.graph := by
  let : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  let : S.graph.HasOrthogonalProjection := S.graph_hasProjection
  rcases p with ⟨x, y⟩
  have hmem : S.graph.starProjection (HilbertPair.pair x y) ∈ S.graph :=
    Submodule.starProjection_apply_mem S.graph (HilbertPair.pair x y)
  rw [S.projection_pair] at hmem
  exact hmem

private theorem chiralGraphProj_orth {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : RelativeCyclicSeparatingData H) (p : HilbertPair H) :
    ∀ q ∈ S.graph, (inner ℂ q (p - chiralGraphProj S p)).re = 0 := by
  let : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  let : S.graph.HasOrthogonalProjection := S.graph_hasProjection
  rcases p with ⟨x, y⟩
  rintro ⟨qx, qy⟩ hq
  have h0 : inner ℝ (HilbertPair.pair qx qy)
      (HilbertPair.pair x y - S.graph.starProjection (HilbertPair.pair x y)) = 0 :=
    (Submodule.mem_orthogonal S.graph _).mp
      (Submodule.sub_starProjection_mem_orthogonal (K := S.graph) (HilbertPair.pair x y))
      (HilbertPair.pair qx qy) hq
  rw [S.projection_pair] at h0
  change (inner ℂ qx (x - (S.blockA x + S.blockB y))).re +
      (inner ℂ qy (y - (S.blockC x + S.blockD y))).re = 0 at h0
  change (inner ℂ (HilbertPair.pair qx qy)
      (HilbertPair.pair (x - (S.blockA x + S.blockB y))
        (y - (S.blockC x + S.blockD y)))).re = 0
  rw [HilbertPair.inner_pair, Complex.add_re]
  exact h0

private theorem chiralGraphProj_eq_of_decomp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : RelativeCyclicSeparatingData H)
    {p u v : HilbertPair H} (huv : p = u + v) (hu : u ∈ S.graph)
    (hv : ∀ q ∈ S.graph, (inner ℂ q v).re = 0) :
    chiralGraphProj S p = u := by
  have hdiff_mem : u - chiralGraphProj S p ∈ S.graph :=
    S.graph.sub_mem hu (chiralGraphProj_mem S p)
  have hdiff_eq : u - chiralGraphProj S p = (p - chiralGraphProj S p) - v := by
    rw [huv]; abel
  have h0 : (inner ℂ (u - chiralGraphProj S p) (u - chiralGraphProj S p)).re = 0 := by
    nth_rw 2 [hdiff_eq]
    rw [inner_sub_right, Complex.sub_re, chiralGraphProj_orth S p _ hdiff_mem,
      hv _ hdiff_mem, sub_zero]
  have hnsq : ‖u - chiralGraphProj S p‖ ^ 2 = 0 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    exact h0
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnsq))).symm

private def chiralRealToComplexCM : C(UnitInterval, ℝ) →ₐ[ℝ] C(UnitInterval, ℂ) where
  toFun f := ⟨fun r => (f r : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  map_one' := by ext r; simp
  map_mul' f g := by ext r; simp
  map_zero' := by ext r; simp
  map_add' f g := by ext r; simp
  commutes' r := by ext t; simp

private theorem norm_chiralRealToComplexCM_le (f : C(UnitInterval, ℝ)) :
    ‖chiralRealToComplexCM f‖ ≤ ‖f‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun r => ?_
  change ‖((f r : ℝ) : ℂ)‖ ≤ ‖f‖
  rw [Complex.norm_real]
  exact ContinuousMap.norm_coe_le_norm f r

private theorem chiralRealToComplexCM_continuous :
    Continuous (chiralRealToComplexCM : C(UnitInterval, ℝ) → C(UnitInterval, ℂ)) := by
  rw [Metric.continuous_iff]
  intro f ε hε
  refine ⟨ε, hε, fun g hdist => ?_⟩
  rw [dist_eq_norm] at hdist ⊢
  have hsub : chiralRealToComplexCM g - chiralRealToComplexCM f =
      chiralRealToComplexCM (g - f) := (map_sub chiralRealToComplexCM g f).symm
  rw [hsub]
  exact (norm_chiralRealToComplexCM_le (g - f)).trans_lt hdist

private theorem chiral_inner_unitary_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {u : H →L[ℂ] H} (huL : star u * u = 1) (x y : H) :
    inner ℂ (u x) (u y) = inner ℂ x y := by
  rw [← ContinuousLinearMap.adjoint_inner_right]
  change inner ℂ x ((star u * u) y) = inner ℂ x y
  rw [huL]; rfl

private theorem chiral_unitary_star_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {u : H →L[ℂ] H} (huL : star u * u = 1) (x : H) :
    (star u) (u x) = x := by
  change (star u * u) x = x; rw [huL]; rfl

private theorem chiral_unitary_apply_star {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {u : H →L[ℂ] H} (huR : u * star u = 1) (x : H) :
    u ((star u) x) = x := by
  change (u * star u) x = x; rw [huR]; rfl

private theorem chiral_commutant_split_D_calculus {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (S₀ : StandardModularData H)
    (uM uC : H →L[ℂ] H)
    (huM : uM ∈ S₀.M) (huML : star uM * uM = 1) (huMR : uM * star uM = 1)
    (huC : uC ∈ S₀.M.commutant) (huCL : star uC * uC = 1) (huCR : uC * star uC = 1)
    (S : RelativeCyclicSeparatingData H)
    (hM : S.M = S₀.M) (hphi : S.phi = S₀.xi) (hpsi : S.psi = uC (uM S₀.xi))
    (F : BoundedContinuousFunction ℝ ℂ) :
    S.D.calculus F = uC * S₀.D.calculus F * star uC := by
  let S_M := unitaryExcitationRelativeData S₀ uM huM huML huMR
  have hgraph_iff (x y : H) :
      HilbertPair.pair x y ∈ S.graph ↔ HilbertPair.pair ((star uC) x) y ∈ S_M.graph := by
    rw [S.graph_iff_closure, S_M.graph_iff_closure]
    let T : H × H ≃ₜ H × H :=
      { toFun := fun p => (uC p.1, p.2)
        invFun := fun p => ((star uC) p.1, p.2)
        left_inv := fun ⟨a, b⟩ => Prod.ext (chiral_unitary_star_apply huCL a) rfl
        right_inv := fun ⟨a, b⟩ => Prod.ext (chiral_unitary_apply_star huCR a) rfl
        continuous_toFun := (uC.continuous.comp continuous_fst).prodMk continuous_snd
        continuous_invFun := ((star uC).continuous.comp continuous_fst).prodMk continuous_snd }
    let CoreM := {p : H × H | ∃ a : H →L[ℂ] H, a ∈ S_M.M ∧ p = (a S_M.psi, (star a) S_M.phi)}
    let CoreS := {p : H × H | ∃ a : H →L[ℂ] H, a ∈ S.M ∧ p = (a S.psi, (star a) S.phi)}
    have hcore : CoreS = T '' CoreM := by
      ext ⟨x', y'⟩
      constructor
      · rintro ⟨a, ha, hxy⟩
        have ha₀ : a ∈ S₀.M := hM ▸ ha
        have hcomm := (VonNeumannAlgebra.mem_commutant_iff.mp huC) a ha₀
        refine ⟨(a S_M.psi, (star a) S_M.phi), ⟨a, ha₀, rfl⟩, ?_⟩
        apply Prod.ext
        · have hx : x' = a S.psi := congrArg Prod.fst hxy
          rw [hx, hpsi]
          change uC (a (uM S₀.xi)) = a (uC (uM S₀.xi))
          exact (congrArg (fun X : H →L[ℂ] H => X (uM S₀.xi)) hcomm).symm
        · have hy : y' = (star a) S.phi := congrArg Prod.snd hxy
          rw [hy, hphi]; rfl
      · rintro ⟨_, ⟨a, ha₀, rfl⟩, hxy⟩
        have hcomm := (VonNeumannAlgebra.mem_commutant_iff.mp huC) a ha₀
        refine ⟨a, hM.symm ▸ ha₀, ?_⟩
        apply Prod.ext
        · have hx : uC (a S_M.psi) = x' := congrArg Prod.fst hxy
          rw [← hx, hpsi]
          exact (congrArg (fun X : H →L[ℂ] H => X (uM S₀.xi)) hcomm).symm
        · have hy : (star a) S_M.phi = y' := congrArg Prod.snd hxy
          rw [← hy, hphi]; rfl
    change (x, y) ∈ closure CoreS ↔ ((star uC) x, y) ∈ closure CoreM
    rw [hcore, ← T.image_closure]
    constructor
    · rintro ⟨⟨a, b⟩, hab, hxy⟩
      have hx : uC a = x := congrArg Prod.fst hxy
      have hy : b = y := congrArg Prod.snd hxy
      rw [← hx, ← hy, chiral_unitary_star_apply huCL]
      exact hab
    · intro h
      exact ⟨((star uC) x, y), h, Prod.ext (chiral_unitary_apply_star huCR x) rfl⟩
  have hA : S.A = uC * S_M.A * star uC := by
    apply ContinuousLinearMap.ext
    intro x
    let ax : H := uC (S_M.A ((star uC) x))
    let cx : H := S_M.blockC ((star uC) x)
    have hmem : HilbertPair.pair ax cx ∈ S.graph := by
      rw [hgraph_iff]
      dsimp only [ax, cx]
      rw [chiral_unitary_star_apply huCL]
      have hp := chiralGraphProj_mem S_M (HilbertPair.pair ((star uC) x) 0)
      rwa [chiralGraphProj_pair_zero] at hp
    have horth : ∀ q ∈ S.graph, (inner ℂ q (HilbertPair.pair (x - ax) (-cx))).re = 0 := by
      rintro ⟨x', y'⟩ hp
      have hp' : HilbertPair.pair ((star uC) x') y' ∈ S_M.graph := (hgraph_iff x' y').mp hp
      have h0 := chiralGraphProj_orth S_M (HilbertPair.pair ((star uC) x) 0) _ hp'
      rw [chiralGraphProj_pair_zero] at h0
      have hxa : x - ax = uC ((star uC) x - S_M.A ((star uC) x)) := by
        rw [map_sub]
        change x - uC (S_M.A ((star uC) x)) = uC ((star uC) x) - uC (S_M.A ((star uC) x))
        rw [chiral_unitary_apply_star huCR]
      have h1 : inner ℂ x' (x - ax) =
          inner ℂ ((star uC) x') ((star uC) x - S_M.A ((star uC) x)) := by
        rw [hxa, ← chiral_inner_unitary_apply huCL ((star uC) x')
          ((star uC) x - S_M.A ((star uC) x)), chiral_unitary_apply_star huCR]
      change (inner ℂ (HilbertPair.pair x' y') (HilbertPair.pair (x - ax) (-cx))).re = 0
      rw [HilbertPair.inner_pair, Complex.add_re, h1]
      change (inner ℂ (HilbertPair.pair ((star uC) x') y')
        (HilbertPair.pair ((star uC) x - S_M.A ((star uC) x)) (0 - S_M.blockC ((star uC) x)))).re =
        0 at h0
      rw [HilbertPair.inner_pair, Complex.add_re, zero_sub] at h0
      exact h0
    have hsplit : HilbertPair.pair x 0 =
        HilbertPair.pair ax cx + HilbertPair.pair (x - ax) (-cx) := by
      apply WithLp.ofLp_injective 2
      ext1
      · change x = ax + (x - ax); abel
      · change (0 : H) = cx + -cx; simp
    have hproj := chiralGraphProj_eq_of_decomp S hsplit hmem horth
    rw [chiralGraphProj_pair_zero] at hproj
    exact congrArg (WithLp.fstL 2 ℂ H H) hproj
  have hconj_mul (T₁ T₂ : H →L[ℂ] H) :
      (uC * T₁ * star uC) * (uC * T₂ * star uC) = uC * (T₁ * T₂) * star uC := by
    calc (uC * T₁ * star uC) * (uC * T₂ * star uC)
        = uC * T₁ * (star uC * uC) * T₂ * star uC := by noncomm_ring
      _ = uC * (T₁ * T₂) * star uC := by rw [huCL]; noncomm_ring
  have hreal : ∀ g : C(UnitInterval, ℝ),
      S.intervalCalculus (chiralRealToComplexCM g) =
        uC * S_M.intervalCalculus (chiralRealToComplexCM g) * star uC := by
    have hcontR : Continuous (fun g : C(UnitInterval, ℝ) =>
        uC * S_M.intervalCalculus (chiralRealToComplexCM g) * star uC) :=
      (continuous_const.mul (S_M.intervalCalculus_continuous.comp
        chiralRealToComplexCM_continuous)).mul continuous_const
    have hcl : IsClosed {g : C(UnitInterval, ℝ) |
        S.intervalCalculus (chiralRealToComplexCM g) =
          uC * S_M.intervalCalculus (chiralRealToComplexCM g) * star uC} :=
      isClosed_eq (S.intervalCalculus_continuous.comp chiralRealToComplexCM_continuous) hcontR
    intro g
    induction g using ContinuousMap.induction_on_of_compact with
    | const c =>
      have hconst : chiralRealToComplexCM (ContinuousMap.const _ c) =
          (c : ℂ) • (1 : C(UnitInterval, ℂ)) := by ext t; simp [chiralRealToComplexCM]
      rw [hconst, map_smul, map_one, map_smul, map_one]
      calc (c : ℂ) • (1 : H →L[ℂ] H) = (c : ℂ) • (uC * star uC) := by rw [huCR]
        _ = uC * ((c : ℂ) • (1 : H →L[ℂ] H)) * star uC := by
            rw [mul_smul_comm, smul_mul_assoc, mul_one]
    | id =>
      have hid : chiralRealToComplexCM (ContinuousMap.restrict UnitInterval (ContinuousMap.id ℝ)) =
          intervalCoordinate := by ext t; rfl
      rw [hid, S.intervalCalculus_coordinate, S_M.intervalCalculus_coordinate, hA]
    | star_id =>
      simp only [star_trivial]
      have hid : chiralRealToComplexCM (ContinuousMap.restrict UnitInterval (ContinuousMap.id ℝ)) =
          intervalCoordinate := by ext t; rfl
      rw [hid, S.intervalCalculus_coordinate, S_M.intervalCalculus_coordinate, hA]
    | add g₁ g₂ h₁ h₂ =>
      rw [map_add, map_add, map_add, h₁, h₂, mul_add, add_mul]
    | mul g₁ g₂ h₁ h₂ =>
      rw [map_mul, map_mul, map_mul, h₁, h₂, hconj_mul]
    | frequently g hg =>
      have hmem : g ∈ closure {f : C(UnitInterval, ℝ) |
          S.intervalCalculus (chiralRealToComplexCM f) =
            uC * S_M.intervalCalculus (chiralRealToComplexCM f) * star uC} :=
        mem_closure_of_frequently_of_tendsto hg tendsto_id
      rwa [hcl.closure_eq] at hmem
  have hint (g : C(UnitInterval, ℂ)) :
      S.intervalCalculus g = uC * S_M.intervalCalculus g * star uC := by
    let gre : C(UnitInterval, ℝ) := ⟨fun r => (g r).re, Complex.continuous_re.comp g.continuous⟩
    let gim : C(UnitInterval, ℝ) := ⟨fun r => (g r).im, Complex.continuous_im.comp g.continuous⟩
    have hsplit : g = chiralRealToComplexCM gre + Complex.I • chiralRealToComplexCM gim := by
      ext r
      change g r = ((g r).re : ℂ) + Complex.I * ((g r).im : ℂ)
      rw [mul_comm, Complex.re_add_im]
    rw [hsplit, map_add, map_smul, map_add, map_smul, hreal gre, hreal gim,
      mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  have hDM : S.D.calculus F = uC * S_M.D.calculus F * star uC := by
    apply S.ext_of_mul_K
    change S.logCalculusOp F * S.K = (uC * S_M.D.calculus F * star uC) * S.K
    rw [S.logCalculusOp_mul_K]
    have hKS : S.K = uC * S_M.K * star uC := by
      rw [← S.intervalCalculus_weight, ← S_M.intervalCalculus_weight, hint]
    rw [hKS, hconj_mul]
    change S.intervalCalculus (weightedPullback F) = uC * (S_M.logCalculusOp F * S_M.K) * star uC
    rw [S_M.logCalculusOp_mul_K, hint]
    rfl
  rw [hDM, unitaryExcitationRelativeData_D_calculus]

private theorem chiral_commutant_split_inner_calculus {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (S₀ : StandardModularData H) (uM uC : H →L[ℂ] H)
    (huM : uM ∈ S₀.M) (huML : star uM * uM = 1) (huMR : uM * star uM = 1)
    (huC : uC ∈ S₀.M.commutant) (huCL : star uC * uC = 1) (huCR : uC * star uC = 1)
    (S : RelativeCyclicSeparatingData H)
    (hM : S.M = S₀.M) (hphi : S.phi = S₀.xi) (hpsi : S.psi = uC (uM S₀.xi))
    (F : BoundedContinuousFunction ℝ ℂ) :
    inner ℂ S.psi (S.D.calculus F S.psi) =
      inner ℂ (uM S₀.xi) (S₀.D.calculus F (uM S₀.xi)) := by
  rw [chiral_commutant_split_D_calculus S₀ uM uC huM huML huMR huC huCL huCR S hM hphi hpsi F, hpsi]
  change inner ℂ (uC (uM S₀.xi)) (uC (S₀.D.calculus F ((star uC) (uC (uM S₀.xi))))) = _
  rw [chiral_unitary_star_apply huCL, chiral_inner_unitary_apply huCL]

private theorem chiral_commutant_split_arakiRelativeEntropy {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (S₀ : StandardModularData H) (uM uC : H →L[ℂ] H)
    (huM : uM ∈ S₀.M) (huML : star uM * uM = 1) (huMR : uM * star uM = 1)
    (huC : uC ∈ S₀.M.commutant) (huCL : star uC * uC = 1) (huCR : uC * star uC = 1)
    (S : RelativeCyclicSeparatingData H)
    (hM : S.M = S₀.M) (hphi : S.phi = S₀.xi) (hpsi : S.psi = uC (uM S₀.xi)) :
    arakiRelativeEntropy S =
      arakiRelativeEntropy (unitaryExcitationRelativeData S₀ uM huM huML huMR) := by
  unfold arakiRelativeEntropy
  refine iSup_congr fun M => congrArg ENNReal.ofReal ?_
  unfold arakiApprox
  rw [chiral_commutant_split_inner_calculus S₀ uM uC huM huML huMR huC huCL huCR S hM hphi hpsi,
    unitaryExcitationRelativeData_D_calculus]
  rfl

private theorem chiral_segalUnitaryGroup_mul_of_im_zero {u v : ChiralOneParticleSpace}
    (him : (inner ℂ u v).im = 0) :
    ((segalUnitaryGroup u).U 1).toClm * ((segalUnitaryGroup v).U 1).toClm =
      ((segalUnitaryGroup (u + v)).U 1).toClm := by
  apply ContinuousLinearMap.ext
  intro x
  refine dense_span_expVec_chiral.induction ?_
    (isClosed_eq (((segalUnitaryGroup u).U 1).toClm * ((segalUnitaryGroup v).U 1).toClm).continuous
      ((segalUnitaryGroup (u + v)).U 1).toClm.continuous) x
  intro z hz
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, rfl⟩ := hy
    change ((segalUnitaryGroup u).U 1).toClm (((segalUnitaryGroup v).U 1).toClm (expVec w)) =
      ((segalUnitaryGroup (u + v)).U 1).toClm (expVec w)
    rw [segalUnitaryGroup_expVec v w 1, map_smul, segalUnitaryGroup_expVec u _ 1,
      segalUnitaryGroup_expVec (u + v) w 1, smul_smul]
    have hvec : w + (Complex.I * (1 : ℝ)) • v + (Complex.I * (1 : ℝ)) • u =
        w + (Complex.I * (1 : ℝ)) • (u + v) := by rw [smul_add]; abel
    rw [hvec]
    congr 1
    rw [← Complex.exp_add]
    congr 1
    rw [inner_add_right, inner_smul_right, inner_add_left]
    have hnorm : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 + 2 * (inner ℂ u v).re := by
      rw [norm_add_sq (𝕜 := ℂ)]
      simp only [RCLike.re_to_complex]; ring
    have hre_eq : inner ℂ u v = ((inner ℂ u v).re : ℂ) := by
      apply Complex.ext
      · rfl
      · simpa using him
    rw [hnorm]
    push_cast
    linear_combination (inner ℂ u v) * Complex.I_sq - hre_eq
  | zero => simp
  | add a b _ _ iha ihb => rw [map_add, map_add, iha, ihb]
  | smul c a _ ih => rw [map_smul, map_smul, ih]

private def chiralLowerBoundBCF (n : ℕ) : BoundedContinuousFunction ℝ ℂ :=
  halfExponentialCutoff n * halfExponentialCutoff n - 1 - clampedLog (n : ℝ)

private def chiralLowerBoundVal (n : ℕ) (u : ℝ) : ℝ :=
  Real.exp (min (n : ℝ) u) - 1 - max (-(n : ℝ)) (min (n : ℝ) u)

private theorem chiralLowerBoundBCF_apply (n : ℕ) (u : ℝ) :
    chiralLowerBoundBCF n u = ((chiralLowerBoundVal n u : ℝ) : ℂ) := by
  change (Real.exp (min (n : ℝ) u / 2) : ℂ) * (Real.exp (min (n : ℝ) u / 2) : ℂ) - 1 -
      ((max (-(n : ℝ)) (min (n : ℝ) u) : ℝ) : ℂ) = _
  rw [← Complex.ofReal_mul, ← Real.exp_add, add_halves]
  unfold chiralLowerBoundVal
  push_cast; ring

private theorem chiralLowerBoundVal_le_arakiCutoff {n M : ℕ}
    (hM : Real.exp (n : ℝ) + (n : ℝ) ≤ (M : ℝ)) (u : ℝ) :
    chiralLowerBoundVal n u ≤ min (M : ℝ) (kleinFn u) := by
  unfold chiralLowerBoundVal kleinFn
  apply le_min
  · have hexp : Real.exp (min (n : ℝ) u) ≤ Real.exp (n : ℝ) :=
      Real.exp_le_exp.mpr (min_le_left _ _)
    have hmax : -(n : ℝ) ≤ max (-(n : ℝ)) (min (n : ℝ) u) := le_max_left _ _
    linarith
  · by_cases hu_hi : u ≤ (n : ℝ)
    · rw [min_eq_right hu_hi]
      have hle : u ≤ max (-(n : ℝ)) u := le_max_right _ _
      linarith
    · push Not at hu_hi
      rw [min_eq_left hu_hi.le]
      have hn0 : -(n : ℝ) ≤ (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      rw [max_eq_right hn0]
      have hexp_n : 1 ≤ Real.exp (n : ℝ) := Real.one_le_exp (Nat.cast_nonneg n)
      have hdiff : 0 ≤ u - (n : ℝ) := by linarith
      have hexp_sub : u - (n : ℝ) ≤ Real.exp (u - (n : ℝ)) - 1 := by
        linarith [Real.add_one_le_exp (u - (n : ℝ))]
      have hmul : Real.exp u - Real.exp (n : ℝ) =
          Real.exp (n : ℝ) * (Real.exp (u - (n : ℝ)) - 1) := by
        rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
      nlinarith

private def chiralLowerBoundDiffRoot (n M : ℕ) : BoundedContinuousFunction ℝ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun u : ℝ =>
      ((Real.sqrt (max 0 (min (M : ℝ) (kleinFn u) - chiralLowerBoundVal n u)) : ℝ) : ℂ))
    (by unfold kleinFn chiralLowerBoundVal; fun_prop)
    (Real.sqrt ((M : ℝ) + 1 + (n : ℝ)))
    (fun u => by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      apply Real.sqrt_le_sqrt
      apply max_le (by positivity)
      have hminM : min (M : ℝ) (kleinFn u) ≤ (M : ℝ) := min_le_left _ _
      have hlb : -(1 + (n : ℝ)) ≤ chiralLowerBoundVal n u := by
        unfold chiralLowerBoundVal
        have hexp : 0 ≤ Real.exp (min (n : ℝ) u) := (Real.exp_pos _).le
        have hmax : max (-(n : ℝ)) (min (n : ℝ) u) ≤ (n : ℝ) :=
          max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (min_le_left _ _)
        linarith
      linarith)

private theorem chiral_lowerBoundBCF_le_arakiRelativeEntropy {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : RelativeCyclicSeparatingData H) (n : ℕ) :
    ENNReal.ofReal
        (‖S.D.calculus (halfExponentialCutoff n) S.psi‖ ^ 2 - 1 -
          (inner ℂ S.psi (S.D.calculus (clampedLog (n : ℝ)) S.psi)).re) ≤
      arakiRelativeEntropy S := by
  obtain ⟨M, hM⟩ := exists_nat_ge (Real.exp (n : ℝ) + (n : ℝ))
  refine (ENNReal.ofReal_le_ofReal ?_).trans
    (le_iSup (fun k : ℕ => ENNReal.ofReal (arakiApprox S k)) M)
  have hsub_eq : arakiCutoff M - chiralLowerBoundBCF n =
      star (chiralLowerBoundDiffRoot n M) * chiralLowerBoundDiffRoot n M := by
    ext u
    have hle := chiralLowerBoundVal_le_arakiCutoff hM u
    have hsub : 0 ≤ min (M : ℝ) (kleinFn u) - chiralLowerBoundVal n u := sub_nonneg.mpr hle
    change ((min (M : ℝ) (kleinFn u) : ℝ) : ℂ) - chiralLowerBoundBCF n u =
      star ((Real.sqrt (max 0 (min (M : ℝ) (kleinFn u) - chiralLowerBoundVal n u)) : ℝ) : ℂ) *
        ((Real.sqrt (max 0 (min (M : ℝ) (kleinFn u) - chiralLowerBoundVal n u)) : ℝ) : ℂ)
    rw [chiralLowerBoundBCF_apply, max_eq_right hsub, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul, Real.mul_self_sqrt hsub, Complex.ofReal_sub]
  have hdiff : arakiApprox S M - (inner ℂ S.psi (S.D.calculus (chiralLowerBoundBCF n) S.psi)).re =
      ‖S.D.calculus (chiralLowerBoundDiffRoot n M) S.psi‖ ^ 2 := by
    unfold arakiApprox
    rw [← Complex.sub_re, ← inner_sub_right, ← _root_.sub_apply, ← map_sub, hsub_eq,
      map_mul, map_star]
    change (inner ℂ S.psi ((ContinuousLinearMap.adjoint (S.D.calculus
      (chiralLowerBoundDiffRoot n M))) (S.D.calculus (chiralLowerBoundDiffRoot n M) S.psi))).re = _
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  have hlb_eq : (inner ℂ S.psi (S.D.calculus (chiralLowerBoundBCF n) S.psi)).re =
      ‖S.D.calculus (halfExponentialCutoff n) S.psi‖ ^ 2 - 1 -
        (inner ℂ S.psi (S.D.calculus (clampedLog (n : ℝ)) S.psi)).re := by
    unfold chiralLowerBoundBCF
    rw [map_sub, map_sub, map_one, map_mul, _root_.sub_apply, _root_.sub_apply,
      _root_.one_apply_eq_self, inner_sub_right, inner_sub_right, Complex.sub_re, Complex.sub_re]
    have hsa : star (halfExponentialCutoff n) = halfExponentialCutoff n := by
      ext u
      change star (Real.exp (min (n : ℝ) u / 2) : ℂ) = (Real.exp (min (n : ℝ) u / 2) : ℂ)
      exact Complex.conj_ofReal _
    have hnorm_half : (inner ℂ S.psi
        ((S.D.calculus (halfExponentialCutoff n) * S.D.calculus (halfExponentialCutoff n))
          S.psi)).re = ‖S.D.calculus (halfExponentialCutoff n) S.psi‖ ^ 2 := by
      nth_rw 1 [← hsa]
      rw [map_star]
      change (inner ℂ S.psi
        (ContinuousLinearMap.adjoint (S.D.calculus (halfExponentialCutoff n))
          (S.D.calculus (halfExponentialCutoff n) S.psi))).re = _
      rw [ContinuousLinearMap.adjoint_inner_right]
      exact inner_self_eq_norm_sq (𝕜 := ℂ) _
    have hpsi_re : (inner ℂ S.psi S.psi).re = 1 := by
      change RCLike.re (inner ℂ S.psi S.psi) = 1
      rw [inner_self_eq_norm_sq (𝕜 := ℂ), S.norm_psi]
      norm_num
    rw [hnorm_half, hpsi_re]
  linarith [sq_nonneg ‖S.D.calculus (chiralLowerBoundDiffRoot n M) S.psi‖]

private theorem chiral_arakiRelativeEntropy_eq_of_approx_and_second_moment {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : RelativeCyclicSeparatingData H)
    (Sn : ℕ → RelativeCyclicSeparatingData H)
    (E : ℕ → ℝ) (E₀ : ℝ)
    (hE_nn : ∀ k : ℕ, 0 ≤ E k)
    (hE_lim : Tendsto E atTop (𝓝 E₀))
    (hSn : ∀ k : ℕ, arakiRelativeEntropy (Sn k) = ENNReal.ofReal (E k))
    (hlsc : arakiRelativeEntropy S ≤ Filter.liminf (fun k => arakiRelativeEntropy (Sn k)) atTop)
    (hlim_clamped : ∀ R : ℝ, 0 < R →
      Tendsto (fun k => inner ℂ (Sn k).psi ((Sn k).D.calculus (clampedLog R) (Sn k).psi))
        atTop (𝓝 (inner ℂ S.psi (S.D.calculus (clampedLog R) S.psi))))
    (htail : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ∀ R : ℝ, 1 ≤ R →
      R * |-(inner ℂ (Sn k).psi ((Sn k).D.calculus (clampedLog R) (Sn k).psi)).re - E k| ≤ C) :
    0 ≤ E₀ ∧
    arakiRelativeEntropy S = ENNReal.ofReal E₀ ∧
    arakiRelativeEntropy S < ⊤ := by
  have hE₀_nn : 0 ≤ E₀ := ge_of_tendsto hE_lim (Eventually.of_forall hE_nn)
  have hupper : arakiRelativeEntropy S ≤ ENNReal.ofReal E₀ := by
    have hlimE : Tendsto (fun k => arakiRelativeEntropy (Sn k)) atTop (𝓝 (ENNReal.ofReal E₀)) := by
      have h1 := (ENNReal.continuous_ofReal.tendsto E₀).comp hE_lim
      exact h1.congr fun k => (hSn k).symm
    exact hlsc.trans hlimE.liminf_eq.le
  obtain ⟨C, hC0, hC⟩ := htail
  have hlower_n (n : ℕ) (hn : 1 ≤ n) :
      ENNReal.ofReal
          (‖S.D.calculus (halfExponentialCutoff n) S.psi‖ ^ 2 - 1 + E₀ - C / (n : ℝ)) ≤
        arakiRelativeEntropy S := by
    have hnR : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hnR
    have hstep_k (k : ℕ) :
        (n : ℝ) * E k - C ≤
          (n : ℝ) * (-(inner ℂ (Sn k).psi
            ((Sn k).D.calculus (clampedLog (n : ℝ)) (Sn k).psi)).re) := by
      have hck := hC k (n : ℝ) hnR
      have habs : -(-(inner ℂ (Sn k).psi
            ((Sn k).D.calculus (clampedLog (n : ℝ)) (Sn k).psi)).re - E k) ≤
          |-(inner ℂ (Sn k).psi ((Sn k).D.calculus (clampedLog (n : ℝ)) (Sn k).psi)).re - E k| :=
        neg_le_abs _
      have hmul := mul_le_mul_of_nonneg_left habs hn_pos.le
      linarith
    have hlim_L : Tendsto (fun k => (n : ℝ) * E k - C) atTop (𝓝 ((n : ℝ) * E₀ - C)) :=
      (hE_lim.const_mul (n : ℝ)).sub_const C
    have hlim_R : Tendsto (fun k => (n : ℝ) *
        (-(inner ℂ (Sn k).psi ((Sn k).D.calculus (clampedLog (n : ℝ)) (Sn k).psi)).re))
        atTop (𝓝 ((n : ℝ) *
          (-(inner ℂ S.psi (S.D.calculus (clampedLog (n : ℝ)) S.psi)).re))) :=
      (((Complex.continuous_re.tendsto _).comp (hlim_clamped (n : ℝ) hn_pos)).neg).const_mul
        (n : ℝ)
    have hlim_le := le_of_tendsto_of_tendsto hlim_L hlim_R (Eventually.of_forall hstep_k)
    have hdiv_le : E₀ - C / (n : ℝ) ≤
        -(inner ℂ S.psi (S.D.calculus (clampedLog (n : ℝ)) S.psi)).re := by
      have hmul_div : (n : ℝ) * (E₀ - C / (n : ℝ)) = (n : ℝ) * E₀ - C := by
        field_simp [hn_pos.ne']
      nlinarith
    refine (ENNReal.ofReal_le_ofReal ?_).trans (chiral_lowerBoundBCF_le_arakiRelativeEntropy S n)
    linarith
  have hlower : ENNReal.ofReal E₀ ≤ arakiRelativeEntropy S := by
    have hhalf_lim : Tendsto (fun n : ℕ => ‖S.D.calculus (halfExponentialCutoff n) S.psi‖ ^ 2)
        atTop (𝓝 (1 : ℝ)) := by
      have h1 : Tendsto (fun n : ℕ => ‖S.D.calculus (halfExponentialCutoff n) S.psi‖ ^ 2)
          atTop (𝓝 (‖S.J.symm S.phi‖ ^ 2)) :=
        (S.psi_mem_halfGraph.norm).pow 2
      have hnorm : ‖S.J.symm S.phi‖ ^ 2 = 1 := by
        rw [S.J.symm.norm_map, S.norm_phi, one_pow]
      rwa [hnorm] at h1
    have hseq_lim : Tendsto (fun n : ℕ =>
        ENNReal.ofReal
          (‖S.D.calculus (halfExponentialCutoff n) S.psi‖ ^ 2 - 1 + E₀ - C / (n : ℝ)))
        atTop (𝓝 (ENNReal.ofReal E₀)) := by
      have hr : Tendsto (fun n : ℕ =>
          ‖S.D.calculus (halfExponentialCutoff n) S.psi‖ ^ 2 - 1 + E₀ - C / (n : ℝ))
          atTop (𝓝 (1 - 1 + E₀ - 0)) :=
        (((hhalf_lim.sub_const 1).add_const E₀).sub (tendsto_const_div_atTop_nhds_zero_nat C))
      have heq : (1 : ℝ) - 1 + E₀ - 0 = E₀ := by ring
      rw [heq] at hr
      exact (ENNReal.continuous_ofReal.tendsto E₀).comp hr
    exact le_of_tendsto hseq_lim (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact hlower_n n hn)
  have heq := le_antisymm hupper hlower
  exact ⟨hE₀_nn, heq, heq.symm ▸ ENNReal.ofReal_lt_top⟩

private theorem chiralOneParticleMap_norm_sq_le_add (u : ChiralTestFn) :
    4 * ‖chiralOneParticleMap u‖ ^ 2 ≤
      (∫ x : ℝ, (deriv (u : ℝ → ℝ) x) ^ 2) + (∫ x : ℝ, (u x) ^ 2) := by
  have h4 := chiralOneParticleMap_inner_norm_sq_le u u
  have hinn : ‖inner ℂ (chiralOneParticleMap u) (chiralOneParticleMap u)‖ =
      ‖chiralOneParticleMap u‖ ^ 2 := by
    simp [inner_self_eq_norm_sq_to_K]
  rw [hinn] at h4
  have hA : 0 ≤ ∫ x : ℝ, (deriv (u : ℝ → ℝ) x) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hB : 0 ≤ ∫ x : ℝ, (u x) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  nlinarith [sq_nonneg ((∫ x : ℝ, (deriv (u : ℝ → ℝ) x) ^ 2) - (∫ x : ℝ, (u x) ^ 2)),
    sq_nonneg (2 * ‖chiralOneParticleMap u‖ ^ 2),
    sq_nonneg ((∫ x : ℝ, (deriv (u : ℝ → ℝ) x) ^ 2) + (∫ x : ℝ, (u x) ^ 2) -
      4 * ‖chiralOneParticleMap u‖ ^ 2)]

private def dyadicBump : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

private def dyadicBumpFn : ChiralTestFn :=
  dyadicBump.hasCompactSupport.toSchwartzMap dyadicBump.contDiff

private theorem dyadicBumpFn_nonneg (t : ℝ) : 0 ≤ dyadicBumpFn t :=
  dyadicBump.nonneg' t

private theorem dyadicBumpFn_le_one (t : ℝ) : dyadicBumpFn t ≤ 1 :=
  dyadicBump.le_one

private theorem dyadicBumpFn_one_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) : dyadicBumpFn t = 1 :=
  dyadicBump.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    exact ht)

private theorem dyadicBumpFn_zero_of_two_le_abs {t : ℝ} (ht : 2 ≤ |t|) : dyadicBumpFn t = 0 :=
  dyadicBump.zero_of_le_dist (by
    rw [dist_zero_right, Real.norm_eq_abs]
    exact ht)

private def irCutoffTestFn (u : ChiralTestFn) (n : ℕ) : ChiralTestFn :=
  let R : ℝ := (n : ℝ) + 1
  let hfun : ℝ → ℝ := fun x => u x * dyadicBumpFn (x / R)
  have hcs : HasCompactSupport hfun := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : ℝ) (2 * R)) fun x hx => ?_
    rw [Function.mem_support] at hx
    have hφnz : dyadicBumpFn (x / R) ≠ 0 := right_ne_zero_of_mul hx
    have hmem : x / R ∈ Metric.closedBall (0 : ℝ) 2 :=
      dyadicBump.tsupport_eq ▸ subset_tsupport (dyadicBumpFn : ℝ → ℝ) hφnz
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < R)] at hmem
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < R)).mp hmem
  hcs.toSchwartzMap (u.smooth'.mul (dyadicBumpFn.smooth'.comp (contDiff_id.div_const R)))

private theorem irCutoffTestFn_apply (u : ChiralTestFn) (n : ℕ) (x : ℝ) :
    irCutoffTestFn u n x = u x * dyadicBumpFn (x / ((n : ℝ) + 1)) := rfl

private theorem irCutoffTestFn_hasCompactSupport (u : ChiralTestFn) (n : ℕ) :
    HasCompactSupport (irCutoffTestFn u n : ℝ → ℝ) := by
  let R : ℝ := (n : ℝ) + 1
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : ℝ) (2 * R)) fun x hx => ?_
  rw [Function.mem_support, irCutoffTestFn_apply] at hx
  have hφnz : dyadicBumpFn (x / R) ≠ 0 := right_ne_zero_of_mul hx
  have hmem : x / R ∈ Metric.closedBall (0 : ℝ) 2 :=
    dyadicBump.tsupport_eq ▸ subset_tsupport (dyadicBumpFn : ℝ → ℝ) hφnz
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < R)] at hmem
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < R)).mp hmem

private theorem irCutoffTestFn_deriv (u : ChiralTestFn) (n : ℕ) (x : ℝ) :
    deriv (irCutoffTestFn u n : ℝ → ℝ) x =
      deriv (u : ℝ → ℝ) x * dyadicBumpFn (x / ((n : ℝ) + 1)) +
        u x * (deriv (dyadicBumpFn : ℝ → ℝ) (x / ((n : ℝ) + 1)) * ((n : ℝ) + 1)⁻¹) := by
  have h1 : HasDerivAt (u : ℝ → ℝ) (deriv (u : ℝ → ℝ) x) x := u.differentiableAt.hasDerivAt
  have hdiv : HasDerivAt (fun t : ℝ => t / ((n : ℝ) + 1)) (((n : ℝ) + 1)⁻¹) x := by
    simpa only [one_div] using (hasDerivAt_id' x).div_const ((n : ℝ) + 1)
  have h2 : HasDerivAt (fun t : ℝ => dyadicBumpFn (t / ((n : ℝ) + 1)))
      (deriv (dyadicBumpFn : ℝ → ℝ) (x / ((n : ℝ) + 1)) * ((n : ℝ) + 1)⁻¹) x :=
    dyadicBumpFn.differentiableAt.hasDerivAt.comp x hdiv
  exact (h1.mul h2).deriv

private theorem chiralWeylUnitary_mem_regionVN_of_tsupport_subset (U : Set ℝ) (u : ChiralTestFn)
    (hu : tsupport (u : ℝ → ℝ) ⊆ U) :
    chiralWeylUnitary u ∈ chiralRegionVN U := by
  obtain ⟨Mφ', hMφ'0, hMφ'⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |deriv (dyadicBumpFn : ℝ → ℝ) t| ≤ M := by
    obtain ⟨Cφ', hCφ'⟩ := (derivSchwartz1D dyadicBumpFn).decay' 0 0
    refine ⟨max Cφ' 0, le_max_right _ _, fun t => ?_⟩
    have h := hCφ' t
    rw [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    change |derivSchwartz1D dyadicBumpFn t| ≤ Cφ' at h
    rw [derivSchwartz1D_apply] at h
    exact h.trans (le_max_left _ _)
  have hun_mem (n : ℕ) : chiralWeylUnitary (irCutoffTestFn u n) ∈ chiralRegionVN U := by
    have hts : tsupport (irCutoffTestFn u n : ℝ → ℝ) ⊆ U :=
      (tsupport_mul_subset_left (f := (u : ℝ → ℝ))
        (g := fun x => dyadicBumpFn (x / ((n : ℝ) + 1)))).trans hu
    exact le_bicommutantVN _ (segalLocalAlgebra_generator_mem
      (K := chiralRegionOneParticle U) _
      ⟨irCutoffTestFn u n, irCutoffTestFn_hasCompactSupport u n, hts, rfl⟩ 1)
  have hint_u2 : Integrable (fun x : ℝ => (u x) ^ 2) volume := by
    simpa only [sq] using integrable_schwartz_mul u u
  have hint_du2 : Integrable (fun x : ℝ => (deriv (u : ℝ → ℝ) x) ^ 2) volume := by
    simpa only [sq, derivSchwartz1D_apply] using
      integrable_schwartz_mul (derivSchwartz1D u) (derivSchwartz1D u)
  have hval_tend : Tendsto (fun n : ℕ => ∫ x : ℝ, (irCutoffTestFn u n x - u x) ^ 2)
      atTop (𝓝 0) := by
    have h0 : ∫ _ : ℝ, (0 : ℝ) = 0 := integral_zero ℝ ℝ
    rw [← h0]
    have hmeas_val (n : ℕ) :
        AEStronglyMeasurable (fun x : ℝ => (irCutoffTestFn u n x - u x) ^ 2) volume :=
      ((continuous_pow 2).comp
        (continuous_sub.comp ((irCutoffTestFn u n).continuous.prodMk u.continuous))).aestronglyMeasurable
    refine tendsto_integral_of_dominated_convergence (fun x => (u x) ^ 2)
      hmeas_val
      hint_u2 (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _), irCutoffTestFn_apply]
      have h1 : |dyadicBumpFn (x / ((n : ℝ) + 1)) - 1| ≤ 1 := by
        rw [abs_le]; exact ⟨by linarith [dyadicBumpFn_nonneg (x / ((n : ℝ) + 1))],
          by linarith [dyadicBumpFn_le_one (x / ((n : ℝ) + 1))]⟩
      have hsq : (u x * dyadicBumpFn (x / ((n : ℝ) + 1)) - u x) ^ 2 =
          (u x) ^ 2 * (dyadicBumpFn (x / ((n : ℝ) + 1)) - 1) ^ 2 := by ring
      rw [hsq]
      have hle1 : (dyadicBumpFn (x / ((n : ℝ) + 1)) - 1) ^ 2 ≤ 1 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (dyadicBumpFn (x / ((n : ℝ) + 1)) - 1)]
      exact mul_le_of_le_one_right (sq_nonneg _) hle1
    · obtain ⟨N, hN⟩ := exists_nat_gt |x|
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
      rw [irCutoffTestFn_apply]
      have hle : |x / ((n : ℝ) + 1)| ≤ 1 := by
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [abs_div, abs_of_pos hpos, div_le_one hpos]
        have hnR : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      rw [dyadicBumpFn_one_of_abs_le_one hle, mul_one, sub_self, zero_pow two_ne_zero]
  have hder_tend : Tendsto (fun n : ℕ =>
      ∫ x : ℝ, (deriv ((irCutoffTestFn u n - u : ChiralTestFn) : ℝ → ℝ) x) ^ 2) atTop (𝓝 0) := by
    have h0 : ∫ _ : ℝ, (0 : ℝ) = 0 := integral_zero ℝ ℝ
    rw [← h0]
    have hmeas_der (n : ℕ) :
        AEStronglyMeasurable (fun x : ℝ =>
          (deriv ((irCutoffTestFn u n - u : ChiralTestFn) : ℝ → ℝ) x) ^ 2) volume :=
      ((continuous_pow 2).comp ((derivSchwartz1D (irCutoffTestFn u n - u)).continuous.congr
        fun x => derivSchwartz1D_apply _ x)).aestronglyMeasurable
    have hbound_int : Integrable
        (fun x : ℝ => 2 * (deriv (u : ℝ → ℝ) x) ^ 2 + 2 * Mφ' ^ 2 * (u x) ^ 2) volume :=
      ((hint_du2.const_mul 2).add (hint_u2.const_mul (2 * Mφ' ^ 2))).congr
        (ae_of_all _ fun _ => rfl)
    refine tendsto_integral_of_dominated_convergence
      (fun x => 2 * (deriv (u : ℝ → ℝ) x) ^ 2 + 2 * Mφ' ^ 2 * (u x) ^ 2)
      hmeas_der
      hbound_int
      (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hd : deriv ((irCutoffTestFn u n - u : ChiralTestFn) : ℝ → ℝ) x =
          deriv (u : ℝ → ℝ) x * (dyadicBumpFn (x / ((n : ℝ) + 1)) - 1) +
            u x * (deriv (dyadicBumpFn : ℝ → ℝ) (x / ((n : ℝ) + 1)) * ((n : ℝ) + 1)⁻¹) := by
        change deriv (fun t => irCutoffTestFn u n t - u t) x = _
        rw [((irCutoffTestFn u n).differentiableAt.hasDerivAt.fun_sub u.differentiableAt.hasDerivAt).deriv,
          irCutoffTestFn_deriv]; ring
      rw [hd]
      have h1 : (dyadicBumpFn (x / ((n : ℝ) + 1)) - 1) ^ 2 ≤ 1 := by
        have hab : |dyadicBumpFn (x / ((n : ℝ) + 1)) - 1| ≤ 1 := by
          rw [abs_le]; exact ⟨by linarith [dyadicBumpFn_nonneg (x / ((n : ℝ) + 1))],
            by linarith [dyadicBumpFn_le_one (x / ((n : ℝ) + 1))]⟩
        rw [← sq_abs]; nlinarith [abs_nonneg (dyadicBumpFn (x / ((n : ℝ) + 1)) - 1)]
      have h2 : (deriv (dyadicBumpFn : ℝ → ℝ) (x / ((n : ℝ) + 1)) * ((n : ℝ) + 1)⁻¹) ^ 2 ≤
          Mφ' ^ 2 := by
        have hinv : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
        have hmul : |deriv (dyadicBumpFn : ℝ → ℝ) (x / ((n : ℝ) + 1)) * ((n : ℝ) + 1)⁻¹| ≤ Mφ' := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹)]
          exact (mul_le_of_le_one_right (abs_nonneg _) hinv).trans (hMφ' _)
        rw [← sq_abs]
        nlinarith [abs_nonneg (deriv (dyadicBumpFn : ℝ → ℝ) (x / ((n : ℝ) + 1)) * ((n : ℝ) + 1)⁻¹)]
      nlinarith [sq_nonneg (deriv (u : ℝ → ℝ) x * (dyadicBumpFn (x / ((n : ℝ) + 1)) - 1) -
        u x * (deriv (dyadicBumpFn : ℝ → ℝ) (x / ((n : ℝ) + 1)) * ((n : ℝ) + 1)⁻¹)),
        sq_nonneg (deriv (u : ℝ → ℝ) x), sq_nonneg (u x)]
    · obtain ⟨N, hN⟩ := exists_nat_gt |x|
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
      have hlt : |x / ((n : ℝ) + 1)| < 1 := by
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [abs_div, abs_of_pos hpos, div_lt_one hpos]
        have hnR : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      have hev : (fun t => irCutoffTestFn u n t - u t) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        have hopen : IsOpen {t : ℝ | |t / ((n : ℝ) + 1)| < 1} :=
          isOpen_lt (continuous_abs.comp (continuous_id.div_const _)) continuous_const
        filter_upwards [hopen.mem_nhds hlt] with t ht
        rw [irCutoffTestFn_apply, dyadicBumpFn_one_of_abs_le_one ht.le, mul_one, sub_self]
      change (deriv (fun t => irCutoffTestFn u n t - u t) x) ^ 2 = 0
      rw [hev.deriv_eq, deriv_const, zero_pow two_ne_zero]
  have hv_tend : Tendsto (fun n : ℕ => chiralOneParticleMap (irCutoffTestFn u n)) atTop
      (𝓝 (chiralOneParticleMap u)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto
        (fun n : ℕ => ‖chiralOneParticleMap (irCutoffTestFn u n) - chiralOneParticleMap u‖ ^ 2)
        atTop (𝓝 0) := by
      refine squeeze_zero
        (g := fun n : ℕ =>
          ((∫ x : ℝ, (deriv ((irCutoffTestFn u n - u : ChiralTestFn) : ℝ → ℝ) x) ^ 2) +
            (∫ x : ℝ, (irCutoffTestFn u n x - u x) ^ 2)) / 4)
        (fun _ => sq_nonneg _) (fun n => ?_) ?_
      · rw [← chiralOneParticleMap_sub]
        have hb : 4 * ‖chiralOneParticleMap (irCutoffTestFn u n - u)‖ ^ 2 ≤
            (∫ x : ℝ, (deriv ((irCutoffTestFn u n - u : ChiralTestFn) : ℝ → ℝ) x) ^ 2) +
              (∫ x : ℝ, (irCutoffTestFn u n x - u x) ^ 2) :=
          chiralOneParticleMap_norm_sq_le_add (irCutoffTestFn u n - u)
        linarith
      · have hs := (hder_tend.add hval_tend).div_const 4
        simpa only [add_zero, zero_div] using hs
    have hrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hrt
  exact mem_chiralRegionVN_of_tendsto_apply hun_mem (segalUnitaryGroup_tendsto_apply hv_tend 1)

private theorem finset_sum_sq_eq_of_at_most_one {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, a i ≠ 0 → a j ≠ 0 → i = j) :
    (∑ i ∈ s, a i) ^ 2 = ∑ i ∈ s, (a i) ^ 2 := by
  by_cases hex : ∃ i ∈ s, a i ≠ 0
  · obtain ⟨i₀, hi₀, hai₀⟩ := hex
    have h1 : ∑ i ∈ s, a i = a i₀ := Finset.sum_eq_single i₀
      (fun j hj hne => by_contra fun hnz => hne (hdisj j hj i₀ hi₀ hnz hai₀))
      (fun h => (h hi₀).elim)
    have h2 : ∑ i ∈ s, (a i) ^ 2 = (a i₀) ^ 2 := Finset.sum_eq_single i₀
      (fun j hj hne => by
        have hz : a j = 0 := by_contra fun hnz => hne (hdisj j hj i₀ hi₀ hnz hai₀)
        rw [hz, zero_pow two_ne_zero])
      (fun h => (h hi₀).elim)
    rw [h1, h2]
  · push Not at hex
    rw [Finset.sum_eq_zero hex, zero_pow two_ne_zero,
      Finset.sum_eq_zero (fun i hi => by rw [hex i hi, zero_pow two_ne_zero])]

private theorem tendsto_weighted_sq_of_L2_diff {a : ℕ → ℝ → ℝ} {b : ℝ → ℝ}
    (ha_int : ∀ n : ℕ, IntegrableOn (fun x : ℝ => x * (a n x) ^ 2) (Ioi (0 : ℝ)) volume)
    (hb_int : IntegrableOn (fun x : ℝ => x * (b x) ^ 2) (Ioi (0 : ℝ)) volume)
    (hdiff_int : ∀ n : ℕ, IntegrableOn (fun x : ℝ => x * (a n x - b x) ^ 2) (Ioi (0 : ℝ)) volume)
    (hdiff_tend : Tendsto (fun n : ℕ => ∫ x in Ioi (0 : ℝ), x * (a n x - b x) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ∫ x in Ioi (0 : ℝ), x * (a n x) ^ 2)
      atTop (𝓝 (∫ x in Ioi (0 : ℝ), x * (b x) ^ 2)) := by
  let B : ℝ := ∫ x in Ioi (0 : ℝ), x * (b x) ^ 2
  have hB_nn : 0 ≤ B := setIntegral_nonneg measurableSet_Ioi fun x hx =>
    mul_nonneg (le_of_lt hx) (sq_nonneg _)
  rw [Metric.tendsto_atTop]
  intro δ hδ
  let ε : ℝ := δ / (2 * (B + 1))
  have hε_pos : 0 < ε := by positivity
  have hεB : ε * B < δ / 2 := by
    have hp : 0 < B + 1 := by linarith
    calc ε * B < ε * (B + 1) := mul_lt_mul_of_pos_left (by linarith) hε_pos
      _ = δ / 2 := by dsimp [ε]; field_simp [hp.ne']
  have hc_pos : 0 < 1 + ε⁻¹ := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdiff_tend (δ / (2 * (1 + ε⁻¹))) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, ← integral_sub (ha_int n) hb_int]
  have hsub_pt (x : ℝ) (hx : 0 < x) :
      |x * (a n x) ^ 2 - x * (b x) ^ 2| ≤
        (1 + ε⁻¹) * (x * (a n x - b x) ^ 2) + ε * (x * (b x) ^ 2) := by
    have h1 : x * (a n x) ^ 2 - x * (b x) ^ 2 =
        x * ((a n x - b x) ^ 2 + 2 * b x * (a n x - b x)) := by ring
    rw [h1, abs_mul, abs_of_pos hx]
    have h2 : |(a n x - b x) ^ 2 + 2 * b x * (a n x - b x)| ≤
        (a n x - b x) ^ 2 + 2 * |b x| * |a n x - b x| := by
      calc |(a n x - b x) ^ 2 + 2 * b x * (a n x - b x)|
          ≤ |(a n x - b x) ^ 2| + |2 * b x * (a n x - b x)| := abs_add_le _ _
        _ = (a n x - b x) ^ 2 + 2 * |b x| * |a n x - b x| := by
            rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_mul, abs_of_pos two_pos]
    have h3 : 2 * |b x| * |a n x - b x| ≤ ε * (b x) ^ 2 + ε⁻¹ * (a n x - b x) ^ 2 := by
      have hsq : 0 ≤ (Real.sqrt ε * |b x| - |a n x - b x| / Real.sqrt ε) ^ 2 := sq_nonneg _
      have hspos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε_pos
      have hmul : (Real.sqrt ε * |b x| - |a n x - b x| / Real.sqrt ε) ^ 2 =
          ε * (b x) ^ 2 - 2 * |b x| * |a n x - b x| + ε⁻¹ * (a n x - b x) ^ 2 := by
        have hsq1 : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε_pos.le
        have h1 : (Real.sqrt ε * |b x| - |a n x - b x| / Real.sqrt ε) ^ 2 =
            Real.sqrt ε ^ 2 * |b x| ^ 2 - 2 * |b x| * |a n x - b x| +
              |a n x - b x| ^ 2 / Real.sqrt ε ^ 2 := by
          field_simp [hspos.ne']; ring
        rw [h1, hsq1, sq_abs, sq_abs, div_eq_mul_inv]; ring
      linarith
    have hcomb : |(a n x - b x) ^ 2 + 2 * b x * (a n x - b x)| ≤
        (1 + ε⁻¹) * (a n x - b x) ^ 2 + ε * (b x) ^ 2 := by linarith
    have hxm := mul_le_mul_of_nonneg_left hcomb hx.le
    linarith
  have hnorm_le : |∫ x in Ioi (0 : ℝ), (x * (a n x) ^ 2 - x * (b x) ^ 2)| ≤
      ∫ x in Ioi (0 : ℝ), ((1 + ε⁻¹) * (x * (a n x - b x) ^ 2) + ε * (x * (b x) ^ 2)) := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine setIntegral_mono_on ((ha_int n).sub hb_int).norm
      (((hdiff_int n).const_mul (1 + ε⁻¹)).add (hb_int.const_mul ε)) measurableSet_Ioi
      fun x hx => ?_
    simpa only [Real.norm_eq_abs] using hsub_pt x hx
  rw [integral_add ((hdiff_int n).const_mul (1 + ε⁻¹)) (hb_int.const_mul ε),
    integral_const_mul, integral_const_mul] at hnorm_le
  have hdn := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun x hx =>
    mul_nonneg (le_of_lt hx) (sq_nonneg _))] at hdn
  have h1 : (1 + ε⁻¹) * ∫ x in Ioi (0 : ℝ), x * (a n x - b x) ^ 2 < δ / 2 := by
    calc (1 + ε⁻¹) * ∫ x in Ioi (0 : ℝ), x * (a n x - b x) ^ 2
        < (1 + ε⁻¹) * (δ / (2 * (1 + ε⁻¹))) := mul_lt_mul_of_pos_left hdn hc_pos
      _ = δ / 2 := by field_simp [hc_pos.ne']
  linarith

private theorem dyadicBumpFn_deriv_supp {t : ℝ} (hne : deriv (dyadicBumpFn : ℝ → ℝ) t ≠ 0) :
    1 < |t| ∧ |t| < 2 := by
  have hcont : Continuous (deriv (dyadicBumpFn : ℝ → ℝ)) := (derivSchwartz1D dyadicBumpFn).continuous
  constructor
  · by_contra hle
    push Not at hle
    rcases lt_or_eq_of_le hle with h1 | h1
    · have hev : (dyadicBumpFn : ℝ → ℝ) =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds h1] with s hs
        exact dyadicBumpFn_one_of_abs_le_one hs.le
      exact hne (by rw [hev.deriv_eq, deriv_const])
    · have htend : Tendsto (fun m : ℕ =>
          deriv (dyadicBumpFn : ℝ → ℝ) ((1 - 1 / ((m : ℝ) + 2)) * t))
          atTop (𝓝 (deriv (dyadicBumpFn : ℝ → ℝ) t)) := by
        have hinv : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 2)) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun m => by
            dsimp only [Function.comp_apply]; push_cast; ring_nf
        have hs : Tendsto (fun m : ℕ => (1 - 1 / ((m : ℝ) + 2)) * t) atTop (𝓝 ((1 - 0) * t)) :=
          (tendsto_const_nhds.sub hinv).mul_const t
        rw [sub_zero, one_mul] at hs
        exact (hcont.tendsto t).comp hs
      have hzero : ∀ m : ℕ, deriv (dyadicBumpFn : ℝ → ℝ) ((1 - 1 / ((m : ℝ) + 2)) * t) = 0 := by
        intro m
        have hpos : (0 : ℝ) < 1 - 1 / ((m : ℝ) + 2) := by
          have h2 : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
          have hinv : 1 / ((m : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos h2
          linarith
        have hlt1 : |(1 - 1 / ((m : ℝ) + 2)) * t| < 1 := by
          rw [abs_mul, abs_of_pos hpos, h1, mul_one]
          have : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
          linarith
        have hev : (dyadicBumpFn : ℝ → ℝ) =ᶠ[𝓝 ((1 - 1 / ((m : ℝ) + 2)) * t)] fun _ => (1 : ℝ) := by
          filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hlt1] with s hs
          exact dyadicBumpFn_one_of_abs_le_one hs.le
        rw [hev.deriv_eq, deriv_const]
      exact hne (tendsto_nhds_unique htend (tendsto_const_nhds.congr fun m => (hzero m).symm))
  · by_contra hge
    push Not at hge
    rcases lt_or_eq_of_le hge with h2 | h2
    · have hev : (dyadicBumpFn : ℝ → ℝ) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_lt (continuous_const (y := (2 : ℝ))) continuous_abs).mem_nhds h2] with s hs
        exact dyadicBumpFn_zero_of_two_le_abs hs.le
      exact hne (by rw [hev.deriv_eq, deriv_const])
    · have htend : Tendsto (fun m : ℕ =>
          deriv (dyadicBumpFn : ℝ → ℝ) ((1 + 1 / ((m : ℝ) + 1)) * t))
          atTop (𝓝 (deriv (dyadicBumpFn : ℝ → ℝ) t)) := by
        have hs : Tendsto (fun m : ℕ => (1 + 1 / ((m : ℝ) + 1)) * t) atTop (𝓝 ((1 + 0) * t)) :=
          (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat).mul_const t
        rw [add_zero, one_mul] at hs
        exact (hcont.tendsto t).comp hs
      have hzero : ∀ m : ℕ, deriv (dyadicBumpFn : ℝ → ℝ) ((1 + 1 / ((m : ℝ) + 1)) * t) = 0 := by
        intro m
        have hgt2 : 2 < |(1 + 1 / ((m : ℝ) + 1)) * t| := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 + 1 / ((m : ℝ) + 1)), ← h2]
          have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
          linarith
        have hev : (dyadicBumpFn : ℝ → ℝ) =ᶠ[𝓝 ((1 + 1 / ((m : ℝ) + 1)) * t)] fun _ => (0 : ℝ) := by
          filter_upwards [(isOpen_lt (continuous_const (y := (2 : ℝ))) continuous_abs).mem_nhds hgt2] with s hs
          exact dyadicBumpFn_zero_of_two_le_abs hs.le
        rw [hev.deriv_eq, deriv_const]
      exact hne (tendsto_nhds_unique htend (tendsto_const_nhds.congr fun m => (hzero m).symm))

private theorem chiral_continuous_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    (hg : ∀ i ∈ s, Continuous (g i)) : Continuous (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuous_const
  | insert a s ha ih =>
    have h1 := hg a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hg i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    exact h1.add h2

private theorem chiral_integrable_finset_sum {ι : Type*} {μ : Measure ℝ} (s : Finset ι)
    (g : ι → ℝ → ℝ) (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun x => ∑ i ∈ s, g i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact integrable_zero ℝ ℝ μ
  | insert a s ha ih =>
    have h1 := hg a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hg i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    exact h1.add h2

private theorem chiral_integral_finset_sum {ι : Type*} {μ : Measure ℝ} (s : Finset ι)
    (g : ι → ℝ → ℝ) (hg : ∀ i ∈ s, Integrable (g i) μ) :
    ∫ x, ∑ i ∈ s, g i x ∂μ = ∑ i ∈ s, ∫ x, g i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, integral_zero]
  | insert a s ha ih =>
    have h1 := hg a (Finset.mem_insert_self a s)
    have h2 := chiral_integrable_finset_sum s g fun i hi => hg i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [integral_add h1 h2, ih fun i hi => hg i (Finset.mem_insert_of_mem hi)]

private theorem bounded_of_tendsto_real {u : ℕ → ℝ} {L : ℝ} (h : Tendsto u atTop (𝓝 L)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, |u n| ≤ M := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h 1 zero_lt_one
  let S : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    (fun k => |u k|)
  have hS0 : 0 ≤ S := le_trans (abs_nonneg _)
    (Finset.le_sup' (fun k => |u k|) (Finset.mem_range.mpr (Nat.succ_pos _)))
  refine ⟨S + |L| + 1, by linarith [abs_nonneg L], fun n => ?_⟩
  by_cases hn : n < N
  · have hle := Finset.le_sup' (fun k => |u k|) (Finset.mem_range.mpr (Nat.lt_succ_of_lt hn))
    linarith [abs_nonneg L]
  · have hlt := hN n (not_lt.mp hn)
    rw [Real.dist_eq] at hlt
    have habs : |u n| ≤ |u n - L| + |L| := by
      have := abs_add_le (u n - L) L; simpa only [sub_add_cancel] using this
    linarith


private theorem chiralWeylState_clampedLog_tail_bound (g : ChiralTestFn) {K : ℝ} (hK : 0 < K) :
    let E := 2 * Real.pi * ∫ x : ℝ, x * chiralEnergyDensity g x
    K * |-(inner ℂ (chiralWeylState g)
        (halfLineStandardModularData.D.calculus (clampedLog K)
          (chiralWeylState g))).re - E| ≤
      E ^ 2 + 4 * Real.pi ^ 2 * ‖chiralOneParticleMap (xMulDerivTestFn g)‖ ^ 2 := by
  intro E
  let μ := BorelPVM.scalarPVMMeasureB chiralDilationPVM (chiralWeylState g)
  obtain ⟨hint1, hint2, hmom1, hmom2⟩ := chiralWeylState_dilation_moments g
  have hcl_eq : (inner ℂ (chiralWeylState g)
      (halfLineStandardModularData.D.calculus (clampedLog K) (chiralWeylState g))).re =
      ∫ s : ℝ, max (-K) (min K s) ∂μ := by
    rw [halfLineStandardModularData_D_eq_borel]
    change (inner ℂ (chiralWeylState g)
      (BorelPVM.offDiagOpB chiralDilationPVM (clampedLog K)
        (clampedLog K).continuous.measurable (clampedLog K).norm_coe_le_norm
        (chiralWeylState g))).re = _
    rw [BorelPVM.offDiagOpB_inner, BorelPVM.offDiagIntegralB_self]
    have hfun : (fun s : ℝ => (clampedLog K s : ℂ)) =
        fun s => ((max (-K) (min K s) : ℝ) : ℂ) := funext fun _ => rfl
    rw [hfun, integral_complex_ofReal, Complex.ofReal_re]
  have hint_cl : Integrable (fun s : ℝ => max (-K) (min K s)) μ :=
    (integrable_const K).mono' (by fun_prop) (ae_of_all _ fun s => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩)
  have hdiff_eq : -(inner ℂ (chiralWeylState g)
      (halfLineStandardModularData.D.calculus (clampedLog K) (chiralWeylState g))).re - E =
      ∫ s : ℝ, (s - max (-K) (min K s)) ∂μ := by
    dsimp only [E]
    rw [hcl_eq, integral_sub hint1 hint_cl, ← hmom1]
    ring
  rw [hdiff_eq]
  have hpt (s : ℝ) : K * |s - max (-K) (min K s)| ≤ s ^ 2 := by
    by_cases hhi : K < s
    · rw [min_eq_left hhi.le, max_eq_right (by linarith), abs_of_nonneg (by linarith)]
      nlinarith
    · by_cases hlo : s < -K
      · rw [min_eq_right (by linarith), max_eq_left hlo.le, abs_of_neg (by linarith)]
        nlinarith
      · push Not at hhi hlo
        rw [min_eq_right hhi, max_eq_right hlo, sub_self, abs_zero, mul_zero]
        exact sq_nonneg s
  have h1 : K * |∫ s : ℝ, (s - max (-K) (min K s)) ∂μ| ≤
      K * ∫ s : ℝ, |s - max (-K) (min K s)| ∂μ := by
    refine mul_le_mul_of_nonneg_left ?_ hK.le
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (fun s : ℝ => s - max (-K) (min K s))
  have h2 : K * ∫ s : ℝ, |s - max (-K) (min K s)| ∂μ ≤ ∫ s : ℝ, s ^ 2 ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono ((hint1.sub hint_cl).norm.const_mul K) hint2 hpt
  exact (h1.trans h2).trans hmom2

private def intervalStdData (R : ℝ) (hR : 0 < R) : StandardModularData ChiralFockSpace :=
  conjStandardModularData (intervalCayleyFockEquiv R hR) halfLineStandardModularData

private theorem intervalStdData_M (R : ℝ) (hR : 0 < R) :
    (intervalStdData R hR).M = chiralRegionVN (Ioo (-R) R) := by
  change conjVonNeumannAlgebra (intervalCayleyFockEquiv R hR) halfLineStandardModularData.M = _
  rw [halfLineStandardModularData_spec.1]
  exact intervalCayleyFockEquiv_conj_halfLineVN R hR

private theorem intervalStdData_xi (R : ℝ) (hR : 0 < R) :
    (intervalStdData R hR).xi = chiralVacuum := by
  change intervalCayleyFockEquiv R hR halfLineStandardModularData.xi = chiralVacuum
  rw [halfLineStandardModularData_spec.2.1]
  exact secondQuantization_vacuum (h := ChiralOneParticleSpace) _

private def scaledBumpFn (R : ℝ) (hR : 0 < R) : ChiralTestFn :=
  let hfun : ℝ → ℝ := fun t => dyadicBumpFn ((8 / R) * t)
  have hcs : HasCompactSupport hfun := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) (R / 4))
      fun t ht => ?_
    rw [Function.mem_support] at ht
    by_contra hnot
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hnot
    have h2 : 2 ≤ |(8 / R) * t| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 8 / R)]
      have h1 : (8 / R) * (R / 4) = 2 := by field_simp [hR.ne']; ring
      nlinarith [div_pos (by norm_num : (0 : ℝ) < 8) hR]
    exact ht (dyadicBumpFn_zero_of_two_le_abs h2)
  hcs.toSchwartzMap (dyadicBumpFn.smooth'.comp (contDiff_const.mul contDiff_id))

private theorem scaledBumpFn_apply (R : ℝ) (hR : 0 < R) (t : ℝ) :
    scaledBumpFn R hR t = dyadicBumpFn ((8 / R) * t) := rfl

private theorem scaledBumpFn_hasCompactSupport (R : ℝ) (hR : 0 < R) :
    HasCompactSupport (scaledBumpFn R hR : ℝ → ℝ) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) (R / 4))
    fun t ht => ?_
  rw [Function.mem_support, scaledBumpFn_apply] at ht
  by_contra hnot
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hnot
  have h2 : 2 ≤ |(8 / R) * t| := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 8 / R)]
    have h1 : (8 / R) * (R / 4) = 2 := by field_simp [hR.ne']; ring
    nlinarith [div_pos (by norm_num : (0 : ℝ) < 8) hR]
  exact ht (dyadicBumpFn_zero_of_two_le_abs h2)

private theorem scaledBumpFn_nonneg (R : ℝ) (hR : 0 < R) (t : ℝ) :
    0 ≤ scaledBumpFn R hR t := dyadicBumpFn_nonneg _

private theorem scaledBumpFn_le_one (R : ℝ) (hR : 0 < R) (t : ℝ) :
    scaledBumpFn R hR t ≤ 1 := dyadicBumpFn_le_one _

private theorem scaledBumpFn_one_of_abs_le (R : ℝ) (hR : 0 < R) {t : ℝ} (ht : |t| ≤ R / 8) :
    scaledBumpFn R hR t = 1 := by
  rw [scaledBumpFn_apply]
  refine dyadicBumpFn_one_of_abs_le_one ?_
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 8 / R)]
  have h1 : (8 / R) * (R / 8) = 1 := by field_simp [hR.ne']
  nlinarith [div_pos (by norm_num : (0 : ℝ) < 8) hR]

private theorem scaledBumpFn_zero_of_le_abs (R : ℝ) (hR : 0 < R) {t : ℝ} (ht : R / 4 ≤ |t|) :
    scaledBumpFn R hR t = 0 := by
  rw [scaledBumpFn_apply]
  refine dyadicBumpFn_zero_of_two_le_abs ?_
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 8 / R)]
  have h1 : (8 / R) * (R / 4) = 2 := by field_simp [hR.ne']; ring
  nlinarith [div_pos (by norm_num : (0 : ℝ) < 8) hR]

private theorem scaledBumpFn_deriv (R : ℝ) (hR : 0 < R) (t : ℝ) :
    deriv (scaledBumpFn R hR : ℝ → ℝ) t = (8 / R) * deriv (dyadicBumpFn : ℝ → ℝ) ((8 / R) * t) := by
  have hm : HasDerivAt (fun s : ℝ => (8 / R) * s) (8 / R) t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul (8 / R)
  exact ((dyadicBumpFn.differentiableAt.hasDerivAt.comp t hm).congr_deriv (mul_comm _ _)).deriv

private theorem scaledBumpFn_deriv_supp (R : ℝ) (hR : 0 < R) {t : ℝ}
    (hne : deriv (scaledBumpFn R hR : ℝ → ℝ) t ≠ 0) :
    R / 8 < |t| ∧ |t| < R / 4 := by
  rw [scaledBumpFn_deriv] at hne
  have h := dyadicBumpFn_deriv_supp (right_ne_zero_of_mul hne)
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 8 / R)] at h
  have h1 : (8 / R) * (R / 8) = 1 := by field_simp [hR.ne']
  have h2 : (8 / R) * (R / 4) = 2 := by field_simp [hR.ne']; ring
  have hpos : 0 < 8 / R := by positivity
  exact ⟨by nlinarith, by nlinarith⟩

private def intervalChi (R : ℝ) (hR : 0 < R) (a : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ((n : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (n + 1), scaledBumpFn R hR ((2 : ℝ) ^ k * (x - a))

private def intervalChiDeriv (R : ℝ) (hR : 0 < R) (a : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ((n : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (n + 1),
    (2 : ℝ) ^ k * deriv (scaledBumpFn R hR : ℝ → ℝ) ((2 : ℝ) ^ k * (x - a))

private theorem intervalChi_nonneg (R : ℝ) (hR : 0 < R) (a : ℝ) (n : ℕ) (x : ℝ) :
    0 ≤ intervalChi R hR a n x :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => scaledBumpFn_nonneg R hR _)

private theorem intervalChi_le_one (R : ℝ) (hR : 0 < R) (a : ℝ) (n : ℕ) (x : ℝ) :
    intervalChi R hR a n x ≤ 1 := by
  unfold intervalChi
  have hsum : ∑ k ∈ Finset.range (n + 1), scaledBumpFn R hR ((2 : ℝ) ^ k * (x - a)) ≤
      (n : ℝ) + 1 := by
    calc ∑ k ∈ Finset.range (n + 1), scaledBumpFn R hR ((2 : ℝ) ^ k * (x - a))
        ≤ ∑ _k ∈ Finset.range (n + 1), (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ => scaledBumpFn_le_one R hR _
      _ = (n : ℝ) + 1 := by simp
  rw [← div_eq_inv_mul, div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  exact hsum

private theorem intervalChi_zero_of_far (R : ℝ) (hR : 0 < R) (a : ℝ) (n : ℕ) {x : ℝ}
    (hx : R / 4 ≤ |x - a|) : intervalChi R hR a n x = 0 := by
  unfold intervalChi
  have hz : ∀ k ∈ Finset.range (n + 1), scaledBumpFn R hR ((2 : ℝ) ^ k * (x - a)) = 0 := by
    intro k _
    refine scaledBumpFn_zero_of_le_abs R hR ?_
    rw [abs_mul, abs_of_pos (pow_pos two_pos k)]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ one_le_two
    nlinarith [abs_nonneg (x - a)]
  rw [Finset.sum_eq_zero hz, mul_zero]

private theorem intervalChi_one_of_near (R : ℝ) (hR : 0 < R) (a : ℝ) (n : ℕ) {x : ℝ}
    (hx : |x - a| ≤ (R / 8) * ((2 : ℝ) ^ n)⁻¹) : intervalChi R hR a n x = 1 := by
  unfold intervalChi
  have h1 : ∀ k ∈ Finset.range (n + 1), scaledBumpFn R hR ((2 : ℝ) ^ k * (x - a)) = 1 := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ one_le_two hkn
    refine scaledBumpFn_one_of_abs_le R hR ?_
    rw [abs_mul, abs_of_pos (pow_pos two_pos k)]
    calc (2 : ℝ) ^ k * |x - a| ≤ (2 : ℝ) ^ n * |x - a| :=
          mul_le_mul_of_nonneg_right hpow (abs_nonneg _)
      _ ≤ (2 : ℝ) ^ n * ((R / 8) * ((2 : ℝ) ^ n)⁻¹) :=
          mul_le_mul_of_nonneg_left hx (pow_nonneg two_pos.le n)
      _ = R / 8 := by field_simp [pow_ne_zero n two_ne_zero]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    Nat.cast_add, Nat.cast_one, inv_mul_cancel₀ (by positivity)]

private theorem intervalChi_hasDerivAt (R : ℝ) (hR : 0 < R) (a : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (intervalChi R hR a n) (intervalChiDeriv R hR a n x) x := by
  have hterm (k : ℕ) : HasDerivAt (fun t => scaledBumpFn R hR ((2 : ℝ) ^ k * (t - a)))
      ((2 : ℝ) ^ k * deriv (scaledBumpFn R hR : ℝ → ℝ) ((2 : ℝ) ^ k * (x - a))) x := by
    have hm : HasDerivAt (fun t => (2 : ℝ) ^ k * (t - a)) ((2 : ℝ) ^ k) x := by
      simpa only [mul_one] using ((hasDerivAt_id' x).sub_const a).const_mul ((2 : ℝ) ^ k)
    exact ((scaledBumpFn R hR).differentiableAt.hasDerivAt.comp x hm).congr_deriv (mul_comm _ _)
  exact (HasDerivAt.fun_sum fun k _ => hterm k).const_mul (((n : ℝ) + 1)⁻¹)

private def intervalCutFn (R : ℝ) (hR : 0 < R) (f : ChiralTestFn) (n : ℕ) : ChiralTestFn :=
  f - dyadicAvg f (scaledBumpFn R hR) (scaledBumpFn_hasCompactSupport R hR) (-R) n -
    dyadicAvg f (scaledBumpFn R hR) (scaledBumpFn_hasCompactSupport R hR) R n

private theorem intervalCutFn_apply (R : ℝ) (hR : 0 < R) (f : ChiralTestFn) (n : ℕ) (x : ℝ) :
    intervalCutFn R hR f n x =
      f x * (1 - intervalChi R hR (-R) n x - intervalChi R hR R n x) := by
  change f x - dyadicAvg f (scaledBumpFn R hR) (scaledBumpFn_hasCompactSupport R hR) (-R) n x -
      dyadicAvg f (scaledBumpFn R hR) (scaledBumpFn_hasCompactSupport R hR) R n x = _
  rw [dyadicAvg_apply, dyadicAvg_apply]
  unfold intervalChi
  simp only [← Finset.mul_sum]
  ring

private theorem intervalCutFn_vanish_left (R : ℝ) (hR : 0 < R) (f : ChiralTestFn) (n : ℕ)
    {x : ℝ} (hx : |x - (-R)| ≤ (R / 8) * ((2 : ℝ) ^ n)⁻¹) :
    intervalCutFn R hR f n x = 0 := by
  rw [intervalCutFn_apply, intervalChi_one_of_near R hR (-R) n hx]
  have hfar : R / 4 ≤ |x - R| := by
    have hinv : ((2 : ℝ) ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
    have hle : |x + R| ≤ R / 8 := by
      have : |x - (-R)| = |x + R| := by rw [sub_neg_eq_add]
      rw [← this]; exact hx.trans (mul_le_of_le_one_right (by positivity) hinv)
    rw [abs_le] at hle
    rw [abs_of_neg (by linarith)]
    linarith
  rw [intervalChi_zero_of_far R hR R n hfar]; ring

private theorem intervalCutFn_vanish_right (R : ℝ) (hR : 0 < R) (f : ChiralTestFn) (n : ℕ)
    {x : ℝ} (hx : |x - R| ≤ (R / 8) * ((2 : ℝ) ^ n)⁻¹) :
    intervalCutFn R hR f n x = 0 := by
  rw [intervalCutFn_apply, intervalChi_one_of_near R hR R n hx]
  have hfar : R / 4 ≤ |x - (-R)| := by
    have hinv : ((2 : ℝ) ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
    have hle : |x - R| ≤ R / 8 := hx.trans (mul_le_of_le_one_right (by positivity) hinv)
    rw [abs_le] at hle
    rw [sub_neg_eq_add, abs_of_pos (by linarith)]
    linarith
  rw [intervalChi_zero_of_far R hR (-R) n hfar]; ring

private def intervalCutIn (R : ℝ) (hR : 0 < R) (f : ChiralTestFn) (n : ℕ) : ChiralTestFn :=
  let g := intervalCutFn R hR f n
  let r : ℝ := (R / 8) * ((2 : ℝ) ^ n)⁻¹
  have hrpos : 0 < r := by positivity
  let hfun : ℝ → ℝ := fun x => if -R < x ∧ x < R then g x else 0
  have hsub : Function.support hfun ⊆ Icc (-R + r) (R - r) := by
    intro x hx
    rw [Function.mem_support] at hx
    dsimp only [hfun] at hx
    split_ifs at hx with hI
    · constructor
      · by_contra hlt; push Not at hlt
        exact hx (intervalCutFn_vanish_left R hR f n (by
          dsimp only [r] at hlt
          rw [sub_neg_eq_add, abs_of_pos (by linarith)]; linarith))
      · by_contra hgt; push Not at hgt
        exact hx (intervalCutFn_vanish_right R hR f n (by
          dsimp only [r] at hgt
          rw [abs_of_neg (by linarith)]; linarith))
    · exact (hx rfl).elim
  have hcs : HasCompactSupport hfun :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsub
  have hsm : ContDiff ℝ (⊤ : ℕ∞) hfun := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : -R < x ∧ x < R
    · have hev : hfun =ᶠ[𝓝 x] (g : ℝ → ℝ) := by
        filter_upwards [isOpen_Ioo.mem_nhds (show x ∈ Ioo (-R) R from hx)] with t ht
        exact if_pos ht
      exact g.smooth'.contDiffAt.congr_of_eventuallyEq hev
    · by_cases hxL : x ≤ -R
      · have hlt : x < -R + r := by linarith
        have hev : hfun =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [isOpen_Iio.mem_nhds (show x ∈ Iio (-R + r) from hlt)] with t ht
          dsimp only [hfun]
          split_ifs with htI
          · exact intervalCutFn_vanish_left R hR f n (by
              have ht' : t < -R + r := ht
              dsimp only [r] at ht'
              rw [sub_neg_eq_add, abs_of_pos (by linarith [htI.1])]; linarith)
          · rfl
        exact contDiffAt_const.congr_of_eventuallyEq hev
      · have hxR : R ≤ x := by
          push Not at hxL
          by_contra hlt; push Not at hlt; exact hx ⟨hxL, hlt⟩
        have hgt : R - r < x := by linarith
        have hev : hfun =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [isOpen_Ioi.mem_nhds (show x ∈ Ioi (R - r) from hgt)] with t ht
          dsimp only [hfun]
          split_ifs with htI
          · exact intervalCutFn_vanish_right R hR f n (by
              have ht' : R - r < t := ht
              dsimp only [r] at ht'
              rw [abs_of_neg (by linarith [htI.2])]; linarith)
          · rfl
        exact contDiffAt_const.congr_of_eventuallyEq hev
  hcs.toSchwartzMap hsm

private def intervalCutOut (R : ℝ) (hR : 0 < R) (f : ChiralTestFn) (n : ℕ) : ChiralTestFn :=
  intervalCutFn R hR f n - intervalCutIn R hR f n

private theorem intervalCutIn_apply (R : ℝ) (hR : 0 < R) (f : ChiralTestFn) (n : ℕ) (x : ℝ) :
    intervalCutIn R hR f n x = if -R < x ∧ x < R then intervalCutFn R hR f n x else 0 := rfl

private theorem intervalCutIn_supp (R : ℝ) (hR : 0 < R) (f : ChiralTestFn) (n : ℕ) :
    HasCompactSupport (intervalCutIn R hR f n : ℝ → ℝ) ∧
    tsupport (intervalCutIn R hR f n : ℝ → ℝ) ⊆ Ioo (-R) R := by
  let r : ℝ := (R / 8) * ((2 : ℝ) ^ n)⁻¹
  have hrpos : 0 < r := by positivity
  have hsub : Function.support (intervalCutIn R hR f n : ℝ → ℝ) ⊆ Icc (-R + r) (R - r) := by
    intro x hx
    rw [Function.mem_support, intervalCutIn_apply] at hx
    split_ifs at hx with hI
    · constructor
      · by_contra hlt; push Not at hlt
        exact hx (intervalCutFn_vanish_left R hR f n (by
          dsimp only [r] at hlt
          rw [sub_neg_eq_add, abs_of_pos (by linarith)]; linarith))
      · by_contra hgt; push Not at hgt
        exact hx (intervalCutFn_vanish_right R hR f n (by
          dsimp only [r] at hgt
          rw [abs_of_neg (by linarith)]; linarith))
    · exact (hx rfl).elim
  refine ⟨HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsub, ?_⟩
  exact (closure_minimal hsub isClosed_Icc).trans fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩

private theorem intervalCutOut_tsupport (R : ℝ) (hR : 0 < R) (f : ChiralTestFn) (n : ℕ) :
    tsupport (intervalCutOut R hR f n : ℝ → ℝ) ⊆ Iio (-R) ∪ Ioi R := by
  let r : ℝ := (R / 8) * ((2 : ℝ) ^ n)⁻¹
  have hrpos : 0 < r := by positivity
  have hsub : Function.support (intervalCutOut R hR f n : ℝ → ℝ) ⊆
      Iic (-R - r) ∪ Ici (R + r) := by
    intro x hx
    rw [Function.mem_support] at hx
    change intervalCutFn R hR f n x - intervalCutIn R hR f n x ≠ 0 at hx
    rw [intervalCutIn_apply] at hx
    split_ifs at hx with hI
    · exact (hx (sub_self _)).elim
    · rw [sub_zero] at hx
      by_cases hL : x ≤ -R
      · left; by_contra hgt; rw [Set.mem_Iic, not_le] at hgt
        exact hx (intervalCutFn_vanish_left R hR f n (by
          dsimp only [r] at hgt
          rw [sub_neg_eq_add, abs_of_nonpos (by linarith)]; linarith))
      · right; push Not at hL
        have hR' : R ≤ x := by by_contra hlt; push Not at hlt; exact hI ⟨hL, hlt⟩
        by_contra hlt; rw [Set.mem_Ici, not_le] at hlt
        exact hx (intervalCutFn_vanish_right R hR f n (by
          dsimp only [r] at hlt
          rw [abs_of_nonneg (by linarith)]; linarith))
  refine (closure_minimal hsub (isClosed_Iic.union isClosed_Ici)).trans ?_
  rintro x (hx | hx)
  · left; change x < -R; linarith [show x ≤ -R - r from hx, hrpos]
  · right; change R < x; linarith [show R + r ≤ x from hx, hrpos]

private theorem intervalCut_add (R : ℝ) (hR : 0 < R) (f : ChiralTestFn) (n : ℕ) :
    intervalCutIn R hR f n + intervalCutOut R hR f n = intervalCutFn R hR f n := by
  unfold intervalCutOut; abel

private theorem intervalCut_sub_linear (R : ℝ) (hR : 0 < R) (f g : ChiralTestFn) (n : ℕ) :
    intervalCutIn R hR f n - intervalCutIn R hR g n = intervalCutIn R hR (f - g) n ∧
    intervalCutOut R hR f n - intervalCutOut R hR g n = intervalCutOut R hR (f - g) n := by
  have hfn : intervalCutFn R hR f n - intervalCutFn R hR g n = intervalCutFn R hR (f - g) n := by
    ext x
    change intervalCutFn R hR f n x - intervalCutFn R hR g n x = intervalCutFn R hR (f - g) n x
    rw [intervalCutFn_apply, intervalCutFn_apply, intervalCutFn_apply]
    change f x * _ - g x * _ = (f x - g x) * _
    ring
  have hin : intervalCutIn R hR f n - intervalCutIn R hR g n = intervalCutIn R hR (f - g) n := by
    ext x
    change intervalCutIn R hR f n x - intervalCutIn R hR g n x = intervalCutIn R hR (f - g) n x
    rw [intervalCutIn_apply, intervalCutIn_apply, intervalCutIn_apply]
    split_ifs
    · have hx := congrArg (fun u : ChiralTestFn => u x) hfn
      exact hx
    · simp
  refine ⟨hin, ?_⟩
  unfold intervalCutOut
  rw [← hfn, ← hin]; abel

private theorem chiral_im_inner_eq_zero_of_interval_split (R : ℝ) (gOut gIn : ChiralTestFn)
    (hOut : tsupport (gOut : ℝ → ℝ) ⊆ Iio (-R) ∪ Ioi R)
    (hIn : tsupport (gIn : ℝ → ℝ) ⊆ Ioo (-R) R) :
    (inner ℂ (chiralOneParticleMap gOut) (chiralOneParticleMap gIn)).im = 0 := by
  rw [chiralOneParticleMap_im_inner]
  have hzero : ∀ x : ℝ, gOut x * deriv (gIn : ℝ → ℝ) x = 0 := fun x => by
    by_cases hx : x ∈ Ioo (-R) R
    · have hnot : x ∉ tsupport (gOut : ℝ → ℝ) := fun hm => by
        rcases hOut hm with h1 | h2
        · exact lt_asymm hx.1 h1
        · exact lt_asymm hx.2 h2
      rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]
    · have hnot : x ∉ tsupport (gIn : ℝ → ℝ) := fun hm => hx (hIn hm)
      have hev : (gIn : ℝ → ℝ) =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
        notMem_tsupport_iff_eventuallyEq.mp hnot
      rw [hev.deriv_eq, deriv_const, mul_zero]
  simp [hzero]

private theorem interval_split_cut_properties (R : ℝ) (hR : 0 < R)
    (gIn gOut : ChiralTestFn)
    (hIn : HasCompactSupport (gIn : ℝ → ℝ) ∧ tsupport (gIn : ℝ → ℝ) ⊆ Ioo (-R) R)
    (hOut : tsupport (gOut : ℝ → ℝ) ⊆ Iio (-R) ∪ Ioi R) :
    (∀ F : BoundedContinuousFunction ℝ ℂ,
      inner ℂ (intervalCutRelativeData R hR (gIn + gOut)).psi
        ((intervalCutRelativeData R hR (gIn + gOut)).D.calculus F
          (intervalCutRelativeData R hR (gIn + gOut)).psi) =
        inner ℂ (chiralWeylState (cayleyPullbackTestFn R hR gIn hIn))
          (halfLineStandardModularData.D.calculus F
            (chiralWeylState (cayleyPullbackTestFn R hR gIn hIn)))) ∧
    arakiRelativeEntropy (intervalCutRelativeData R hR (gIn + gOut)) =
      ENNReal.ofReal (intervalModularEnergy R gIn) := by
  have him := chiral_im_inner_eq_zero_of_interval_split R gOut gIn hOut hIn.2
  have hW_eq : chiralWeylUnitary gOut * chiralWeylUnitary gIn =
      chiralWeylUnitary (gIn + gOut) := by
    change ((segalUnitaryGroup (chiralOneParticleMap gOut)).U 1).toClm *
        ((segalUnitaryGroup (chiralOneParticleMap gIn)).U 1).toClm =
      ((segalUnitaryGroup (chiralOneParticleMap (gIn + gOut))).U 1).toClm
    rw [chiral_segalUnitaryGroup_mul_of_im_zero him, add_comm, ← chiralOneParticleMap_add]
  have hpsi : (intervalCutRelativeData R hR (gIn + gOut)).psi =
      chiralWeylUnitary gOut (chiralWeylUnitary gIn (intervalStdData R hR).xi) := by
    rw [intervalStdData_xi]
    change chiralWeylUnitary (gIn + gOut) chiralVacuum =
      (chiralWeylUnitary gOut * chiralWeylUnitary gIn) chiralVacuum
    rw [hW_eq]
  have huM : chiralWeylUnitary gIn ∈ (intervalStdData R hR).M := by
    rw [intervalStdData_M]
    exact le_bicommutantVN _ (segalLocalAlgebra_generator_mem
      (K := chiralRegionOneParticle (Ioo (-R) R)) _ ⟨gIn, hIn.1, hIn.2, rfl⟩ 1)
  have huC : chiralWeylUnitary gOut ∈ (intervalStdData R hR).M.commutant := by
    rw [intervalStdData_M]
    have hmem := chiralWeylUnitary_mem_regionVN_of_tsupport_subset (Iio (-R) ∪ Ioi R) gOut hOut
    have hdual : (chiralRegionVN (Ioo (-R) R)).commutant = chiralRegionVN (Iio (-R) ∪ Ioi R) :=
      SetLike.coe_injective (interval_modular_flow_and_haag_duality R hR).2
    exact hdual.symm ▸ hmem
  constructor
  · intro F
    rw [chiral_commutant_split_inner_calculus (intervalStdData R hR)
      (chiralWeylUnitary gIn) (chiralWeylUnitary gOut)
      huM (chiralWeylUnitary_star_mul gIn) (chiralWeylUnitary_mul_star gIn)
      huC (chiralWeylUnitary_star_mul gOut) (chiralWeylUnitary_mul_star gOut)
      (intervalCutRelativeData R hR (gIn + gOut))
      (intervalStdData_M R hR).symm (intervalStdData_xi R hR).symm hpsi F]
    rw [intervalStdData_xi]
    let V := intervalCayleyFockEquiv R hR
    let h := cayleyPullbackTestFn R hR gIn hIn
    have hVg : V (chiralWeylState h) = chiralWeylState gIn :=
      intervalCayleyFockEquiv_weylState R hR gIn hIn
    change inner ℂ (chiralWeylState gIn)
      (V (halfLineStandardModularData.D.calculus F (V.symm (chiralWeylState gIn)))) = _
    rw [← hVg, V.symm_apply_apply, V.inner_map_map]
  · rw [chiral_commutant_split_arakiRelativeEntropy (intervalStdData R hR)
      (chiralWeylUnitary gIn) (chiralWeylUnitary gOut)
      huM (chiralWeylUnitary_star_mul gIn) (chiralWeylUnitary_mul_star gIn)
      huC (chiralWeylUnitary_star_mul gOut) (chiralWeylUnitary_mul_star gOut)
      (intervalCutRelativeData R hR (gIn + gOut))
      (intervalStdData_M R hR).symm (intervalStdData_xi R hR).symm hpsi]
    have hsame : arakiRelativeEntropy (unitaryExcitationRelativeData (intervalStdData R hR)
          (chiralWeylUnitary gIn) huM (chiralWeylUnitary_star_mul gIn)
          (chiralWeylUnitary_mul_star gIn)) =
        arakiRelativeEntropy (intervalCutRelativeData R hR gIn) :=
      arakiRelativeEntropy_eq_of_same_data (intervalStdData_M R hR) (intervalStdData_xi R hR)
        (by change chiralWeylUnitary gIn (intervalStdData R hR).xi = chiralWeylState gIn
            rw [intervalStdData_xi]; rfl)
    rw [hsame]
    exact (interval_coherent_arakiRelativeEntropy R hR gIn hIn).2.2.1

private theorem weyl_inv_mul_weylState (g f : ChiralTestFn) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      ((segalUnitaryGroup (chiralOneParticleMap g)).U (-1)).toClm (chiralWeylState f) =
        c • chiralWeylState (f - g) := by
  let u : ChiralOneParticleSpace := chiralOneParticleMap g
  let v : ChiralOneParticleSpace := chiralOneParticleMap f
  refine ⟨Complex.exp (Complex.I * (((inner ℂ u v).im : ℝ) : ℂ)), ?_, ?_⟩
  · rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  · rw [chiralWeylState_eq_expVec f, chiralWeylState_eq_expVec (f - g), map_smul,
      segalUnitaryGroup_expVec, smul_smul, smul_smul]
    have hsub : chiralOneParticleMap (f - g) = v - u := chiralOneParticleMap_sub f g
    rw [hsub]
    have hvec : Complex.I • v + (Complex.I * ((-1 : ℝ) : ℂ)) • u = Complex.I • (v - u) := by
      simp only [Complex.ofReal_neg, Complex.ofReal_one, mul_neg, mul_one, neg_smul, smul_sub]
      abel
    rw [hvec]
    congr 1
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [inner_smul_right, norm_sub_sq (𝕜 := ℂ) v u]
    have hre : RCLike.re (inner ℂ v u) = (inner ℂ u v).re := by
      simpa only [RCLike.re_to_complex] using inner_re_symm (𝕜 := ℂ) v u
    rw [hre]
    change (((-(‖v‖ ^ 2 / 2) : ℝ) : ℂ) +
      (((-((-1 : ℝ) ^ 2 / 2 * ‖u‖ ^ 2) : ℝ) : ℂ) +
        Complex.I * ((-1 : ℝ) : ℂ) * (Complex.I * inner ℂ u v))) = _
    set ar : ℝ := (inner ℂ u v).re
    set bi : ℝ := (inner ℂ u v).im
    have hiu : inner ℂ u v = (ar : ℂ) + (bi : ℂ) * Complex.I :=
      (Complex.re_add_im (inner ℂ u v)).symm
    rw [hiu]
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_sq, one_pow, mul_one, mul_neg,
      Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_sub, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_pow, one_div]
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
    ring_nf
    rw [Complex.I_sq, hI3]
    push_cast
    ring

private theorem interval_pair_split_properties (R : ℝ) (hR : 0 < R)
    (fIn fOut gIn gOut : ChiralTestFn)
    (hfIn : HasCompactSupport (fIn : ℝ → ℝ) ∧ tsupport (fIn : ℝ → ℝ) ⊆ Ioo (-R) R)
    (hfOut : tsupport (fOut : ℝ → ℝ) ⊆ Iio (-R) ∪ Ioi R)
    (hgIn : HasCompactSupport (gIn : ℝ → ℝ) ∧ tsupport (gIn : ℝ → ℝ) ⊆ Ioo (-R) R)
    (hgOut : tsupport (gOut : ℝ → ℝ) ⊆ Iio (-R) ∪ Ioi R) :
    let dIn := fIn - gIn
    have hdIn : HasCompactSupport (dIn : ℝ → ℝ) ∧ tsupport (dIn : ℝ → ℝ) ⊆ Ioo (-R) R :=
      ⟨hfIn.1.sub hgIn.1, (tsupport_sub (f := (fIn : ℝ → ℝ)) (g := (gIn : ℝ → ℝ))).trans
        (Set.union_subset hfIn.2 hgIn.2)⟩
    (∀ F : BoundedContinuousFunction ℝ ℂ,
      inner ℂ (intervalPairRelativeData R hR (fIn + fOut) (gIn + gOut)).psi
        ((intervalPairRelativeData R hR (fIn + fOut) (gIn + gOut)).D.calculus F
          (intervalPairRelativeData R hR (fIn + fOut) (gIn + gOut)).psi) =
        inner ℂ (chiralWeylState (cayleyPullbackTestFn R hR dIn hdIn))
          (halfLineStandardModularData.D.calculus F
            (chiralWeylState (cayleyPullbackTestFn R hR dIn hdIn)))) ∧
    arakiRelativeEntropy (intervalPairRelativeData R hR (fIn + fOut) (gIn + gOut)) =
      ENNReal.ofReal (intervalModularEnergy R dIn) := by
  intro dIn hdIn
  let dOut : ChiralTestFn := fOut - gOut
  have hdOut : tsupport (dOut : ℝ → ℝ) ⊆ Iio (-R) ∪ Ioi R :=
    (tsupport_sub (f := (fOut : ℝ → ℝ)) (g := (gOut : ℝ → ℝ))).trans
      (Set.union_subset hfOut hgOut)
  let M := chiralRegionVN (Ioo (-R) R)
  let uM : ChiralFockSpace →L[ℂ] ChiralFockSpace := chiralWeylUnitary gIn
  let uC : ChiralFockSpace →L[ℂ] ChiralFockSpace := chiralWeylUnitary gOut
  have huM : uM ∈ M :=
    le_bicommutantVN _ (segalLocalAlgebra_generator_mem
      (K := chiralRegionOneParticle (Ioo (-R) R)) _ ⟨gIn, hgIn.1, hgIn.2, rfl⟩ 1)
  have huC : uC ∈ M.commutant := by
    have hmem := chiralWeylUnitary_mem_regionVN_of_tsupport_subset (Iio (-R) ∪ Ioi R) gOut hgOut
    have hdual : M.commutant = chiralRegionVN (Iio (-R) ∪ Ioi R) :=
      SetLike.coe_injective (interval_modular_flow_and_haag_duality R hR).2
    exact hdual.symm ▸ hmem
  have him_g := chiral_im_inner_eq_zero_of_interval_split R gOut gIn hgOut hgIn.2
  have hWg : uC * uM = chiralWeylUnitary (gIn + gOut) := by
    change ((segalUnitaryGroup (chiralOneParticleMap gOut)).U 1).toClm *
        ((segalUnitaryGroup (chiralOneParticleMap gIn)).U 1).toClm =
      ((segalUnitaryGroup (chiralOneParticleMap (gIn + gOut))).U 1).toClm
    rw [chiral_segalUnitaryGroup_mul_of_im_zero him_g, add_comm, ← chiralOneParticleMap_add]
  let U_g := (segalUnitaryGroup (chiralOneParticleMap (gIn + gOut))).U 1
  let W : ChiralFockSpace ≃ₗᵢ[ℂ] ChiralFockSpace :=
    LinearIsometryEquiv.ofSurjective
      { toLinearMap := U_g.toClm.toLinearMap, norm_map' := U_g.norm_apply } U_g.surjective
  have hW_toClm : ∀ x, W x = (uC * uM) x := fun x => by
    rw [hWg]; rfl
  have hW_symm_toClm : ∀ x, W.symm x = (star uM * star uC) x := fun x => by
    apply W.injective
    rw [W.apply_symm_apply, hW_toClm]
    change x = (uC * uM * (star uM * star uC)) x
    have h1 : uC * uM * (star uM * star uC) = uC * (uM * star uM) * star uC := by noncomm_ring
    rw [h1, chiralWeylUnitary_mul_star gIn, mul_one, chiralWeylUnitary_mul_star gOut]; rfl
  have hW_conj_M : conjVonNeumannAlgebra W.symm M = M := by
    ext a
    rw [mem_conjVonNeumannAlgebra_iff]
    have hconj_eq (b : ChiralFockSpace →L[ℂ] ChiralFockSpace) (hb : b ∈ M) :
        W.conjStarAlgEquiv b = uM * b * star uM := by
      apply ContinuousLinearMap.ext; intro x
      change W (b (W.symm x)) = (uM * b * star uM) x
      rw [hW_toClm, hW_symm_toClm]
      change (uC * (uM * b * star uM) * star uC) x = (uM * b * star uM) x
      have hm : uM * b * star uM ∈ M := mul_mem (mul_mem huM hb) (star_mem huM)
      have hcomm := (VonNeumannAlgebra.mem_commutant_iff.mp huC) _ hm
      calc (uC * (uM * b * star uM) * star uC) x
          = ((uM * b * star uM) * uC * star uC) x := by rw [hcomm]
        _ = ((uM * b * star uM) * (uC * star uC)) x := by rw [mul_assoc]
        _ = (uM * b * star uM) x := by rw [chiralWeylUnitary_mul_star gOut, mul_one]
    have hsymm_eq (b : ChiralFockSpace →L[ℂ] ChiralFockSpace) (hb : b ∈ M) :
        W.symm.conjStarAlgEquiv b = star uM * b * uM := by
      apply ContinuousLinearMap.ext; intro x
      change W.symm (b (W x)) = (star uM * b * uM) x
      rw [hW_symm_toClm, hW_toClm]
      change (star uM * (star uC * b * uC) * uM) x = (star uM * b * uM) x
      have hcomm := (VonNeumannAlgebra.mem_commutant_iff.mp (star_mem huC)) b hb
      calc (star uM * (star uC * b * uC) * uM) x
          = (star uM * (b * (star uC * uC)) * uM) x := by rw [← hcomm]; noncomm_ring
        _ = (star uM * b * uM) x := by rw [chiralWeylUnitary_star_mul gOut, mul_one]
    constructor
    · intro ha
      have h1 : W.symm.conjStarAlgEquiv (W.conjStarAlgEquiv a) = a := by
        ext x; change W.symm (W (a (W.symm (W x)))) = a x; simp
      rw [← h1]
      change W.symm.conjStarAlgEquiv (W.symm.conjStarAlgEquiv.symm a) ∈ M
      rw [hsymm_eq _ ha]
      exact mul_mem (mul_mem (star_mem huM) ha) huM
    · intro ha
      change W.conjStarAlgEquiv a ∈ M
      rw [hconj_eq a ha]
      exact mul_mem (mul_mem huM ha) (star_mem huM)
  let S_pair := intervalPairRelativeData R hR (fIn + fOut) (gIn + gOut)
  let S_conj := conjRelativeData W.symm S_pair
  have hS_M : S_conj.M = (intervalStdData R hR).M := by
    rw [intervalStdData_M]; exact hW_conj_M
  have hS_phi : S_conj.phi = (intervalStdData R hR).xi := by
    rw [intervalStdData_xi]
    change W.symm (chiralWeylState (gIn + gOut)) = chiralVacuum
    have hWvac : chiralWeylState (gIn + gOut) = W chiralVacuum := rfl
    rw [hWvac, W.symm_apply_apply]
  obtain ⟨c, hc1, hWpsi⟩ := weyl_inv_mul_weylState (gIn + gOut) (fIn + fOut)
  have hW_symm_eq_inv : W.symm (chiralWeylState (fIn + fOut)) =
      ((segalUnitaryGroup (chiralOneParticleMap (gIn + gOut))).U (-1)).toClm
        (chiralWeylState (fIn + fOut)) := by
    apply W.injective
    rw [W.apply_symm_apply]
    symm
    change ((segalUnitaryGroup (chiralOneParticleMap (gIn + gOut))).U 1).toClm
      (((segalUnitaryGroup (chiralOneParticleMap (gIn + gOut))).U (-1)).toClm
        (chiralWeylState (fIn + fOut))) = chiralWeylState (fIn + fOut)
    rw [← segalUnitaryGroup_add, add_neg_cancel, segalUnitaryGroup_zero]
  have hdiff_eq : (fIn + fOut) - (gIn + gOut) = dIn + dOut := by dsimp only [dIn, dOut]; abel
  have him_d := chiral_im_inner_eq_zero_of_interval_split R dOut dIn hdOut hdIn.2
  have hWd : chiralWeylUnitary dOut * chiralWeylUnitary dIn = chiralWeylUnitary (dIn + dOut) := by
    change ((segalUnitaryGroup (chiralOneParticleMap dOut)).U 1).toClm *
        ((segalUnitaryGroup (chiralOneParticleMap dIn)).U 1).toClm =
      ((segalUnitaryGroup (chiralOneParticleMap (dIn + dOut))).U 1).toClm
    rw [chiral_segalUnitaryGroup_mul_of_im_zero him_d, add_comm, ← chiralOneParticleMap_add]
  let vM : ChiralFockSpace →L[ℂ] ChiralFockSpace := chiralWeylUnitary dIn
  let vC : ChiralFockSpace →L[ℂ] ChiralFockSpace := c • chiralWeylUnitary dOut
  have hvM : vM ∈ (intervalStdData R hR).M := by
    rw [intervalStdData_M]
    exact le_bicommutantVN _ (segalLocalAlgebra_generator_mem
      (K := chiralRegionOneParticle (Ioo (-R) R)) _ ⟨dIn, hdIn.1, hdIn.2, rfl⟩ 1)
  have hvC : vC ∈ (intervalStdData R hR).M.commutant := by
    rw [intervalStdData_M]
    have hmem := chiralWeylUnitary_mem_regionVN_of_tsupport_subset (Iio (-R) ∪ Ioi R) dOut hdOut
    have hdual : (chiralRegionVN (Ioo (-R) R)).commutant = chiralRegionVN (Iio (-R) ∪ Ioi R) :=
      SetLike.coe_injective (interval_modular_flow_and_haag_duality R hR).2
    have hmem' : chiralWeylUnitary dOut ∈ (chiralRegionVN (Ioo (-R) R)).commutant :=
      hdual.symm ▸ hmem
    exact (chiralRegionVN (Ioo (-R) R)).commutant.smul_mem hmem' c
  have hcc : starRingEnd ℂ c * c = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc1]; norm_num
  have hvCL : star vC * vC = 1 := by
    dsimp only [vC]
    rw [star_smul, smul_mul_smul_comm, Complex.star_def, hcc, one_smul,
      chiralWeylUnitary_star_mul dOut]
  have hvCR : vC * star vC = 1 := by
    dsimp only [vC]
    rw [star_smul, smul_mul_smul_comm, Complex.star_def, mul_comm c, hcc, one_smul,
      chiralWeylUnitary_mul_star dOut]
  have hS_psi : S_conj.psi = vC (vM (intervalStdData R hR).xi) := by
    rw [intervalStdData_xi]
    change W.symm (chiralWeylState (fIn + fOut)) = (c • chiralWeylUnitary dOut) (chiralWeylUnitary dIn chiralVacuum)
    rw [hW_symm_eq_inv, hWpsi, hdiff_eq]
    change c • (chiralWeylUnitary (dIn + dOut) chiralVacuum) =
      c • ((chiralWeylUnitary dOut * chiralWeylUnitary dIn) chiralVacuum)
    rw [hWd]
  constructor
  · intro F
    have hconj_in : inner ℂ S_pair.psi (S_pair.D.calculus F S_pair.psi) =
        inner ℂ S_conj.psi (S_conj.D.calculus F S_conj.psi) := by
      rw [conjRelativeData_D_calculus]
      change inner ℂ S_pair.psi (S_pair.D.calculus F S_pair.psi) =
        inner ℂ (W.symm S_pair.psi) (W.symm (S_pair.D.calculus F (W (W.symm S_pair.psi))))
      rw [W.apply_symm_apply, W.symm.inner_map_map]
    rw [hconj_in, chiral_commutant_split_inner_calculus (intervalStdData R hR) vM vC
      hvM (chiralWeylUnitary_star_mul dIn) (chiralWeylUnitary_mul_star dIn)
      hvC hvCL hvCR S_conj hS_M hS_phi hS_psi F, intervalStdData_xi]
    let V := intervalCayleyFockEquiv R hR
    let h := cayleyPullbackTestFn R hR dIn hdIn
    have hVg : V (chiralWeylState h) = chiralWeylState dIn :=
      intervalCayleyFockEquiv_weylState R hR dIn hdIn
    change inner ℂ (chiralWeylState dIn)
      (V (halfLineStandardModularData.D.calculus F (V.symm (chiralWeylState dIn)))) = _
    rw [← hVg, V.symm_apply_apply, V.inner_map_map]
  · rw [← arakiRelativeEntropy_conjRelativeData W.symm S_pair]
    rw [chiral_commutant_split_arakiRelativeEntropy (intervalStdData R hR) vM vC
      hvM (chiralWeylUnitary_star_mul dIn) (chiralWeylUnitary_mul_star dIn)
      hvC hvCL hvCR S_conj hS_M hS_phi hS_psi]
    have hsame : arakiRelativeEntropy (unitaryExcitationRelativeData (intervalStdData R hR)
          vM hvM (chiralWeylUnitary_star_mul dIn) (chiralWeylUnitary_mul_star dIn)) =
        arakiRelativeEntropy (intervalCutRelativeData R hR dIn) :=
      arakiRelativeEntropy_eq_of_same_data (intervalStdData_M R hR) (intervalStdData_xi R hR)
        (by change chiralWeylUnitary dIn (intervalStdData R hR).xi = chiralWeylState dIn
            rw [intervalStdData_xi]; rfl)
    rw [hsame]
    exact (interval_coherent_arakiRelativeEntropy R hR dIn hdIn).2.2.1

private def betaDerivTestFn (R : ℝ) (g : ChiralTestFn) : ChiralTestFn :=
  (R / 2) • derivSchwartz1D g - (2 * R)⁻¹ • xMulTestFn (xMulTestFn (derivSchwartz1D g))

private theorem betaDerivTestFn_apply (R : ℝ) (hR : 0 < R) (g : ChiralTestFn) (x : ℝ) :
    betaDerivTestFn R g x = ((R ^ 2 - x ^ 2) / (2 * R)) * deriv (g : ℝ → ℝ) x := by
  unfold betaDerivTestFn
  simp only [sub_apply, smul_apply, smul_eq_mul, xMulTestFn_apply, derivSchwartz1D_apply]
  field_simp [hR.ne']

private theorem xMulDeriv_cayleyPullback_norm_eq (R : ℝ) (hR : 0 < R) (g : ChiralTestFn)
    (hg : HasCompactSupport (g : ℝ → ℝ) ∧ tsupport (g : ℝ → ℝ) ⊆ Ioo (-R) R) :
    ‖chiralOneParticleMap (xMulDerivTestFn (cayleyPullbackTestFn R hR g hg))‖ =
      ‖chiralOneParticleMap (betaDerivTestFn R g)‖ := by
  let h := cayleyPullbackTestFn R hR g hg
  have hhsupp := cayleyPullbackTestFn_supp R hR g hg
  have hts_xh : tsupport (xMulDerivTestFn h : ℝ → ℝ) ⊆ Ioi (0 : ℝ) := by
    have hsub : Function.support (xMulDerivTestFn h : ℝ → ℝ) ⊆ tsupport (h : ℝ → ℝ) := by
      intro y hy
      rw [Function.mem_support, xMulDerivTestFn_apply] at hy
      by_contra hnot
      have hev : (h : ℝ → ℝ) =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
        notMem_tsupport_iff_eventuallyEq.mp hnot
      exact hy (by rw [hev.deriv_eq, deriv_const, mul_zero])
    exact (closure_minimal hsub (isClosed_tsupport _)).trans hhsupp.2
  have hval (y : ℝ) (hy : 0 < y) :
      betaDerivTestFn R g (mobiusReal (cayleySL2R R hR) y) = xMulDerivTestFn h y := by
    rw [mobiusReal_cayleySL2R R hR (by linarith), betaDerivTestFn_apply R hR, xMulDerivTestFn_apply]
    have hhd : deriv (h : ℝ → ℝ) y =
        deriv (g : ℝ → ℝ) (R * (y - 1) / (y + 1)) * (2 * R / (y + 1) ^ 2) := by
      have hev : (h : ℝ → ℝ) =ᶠ[𝓝 y] fun t => g (R * (t - 1) / (t + 1)) := by
        filter_upwards [isOpen_Ioi.mem_nhds (show y ∈ Ioi (0 : ℝ) from hy)] with t ht
        exact if_pos (show 0 < t from ht)
      rw [hev.deriv_eq]
      have hy1 : y + 1 ≠ 0 := by linarith
      have hnum : HasDerivAt (fun t : ℝ => R * (t - 1)) R y := by
        simpa only [mul_one] using ((hasDerivAt_id' y).sub_const 1).const_mul R
      have hden : HasDerivAt (fun t : ℝ => t + 1) 1 y := (hasDerivAt_id' y).add_const 1
      have hΦ : HasDerivAt (fun t : ℝ => R * (t - 1) / (t + 1)) (2 * R / (y + 1) ^ 2) y := by
        refine (hnum.div hden hy1).congr_deriv ?_; field_simp [hy1]; ring
      exact (g.differentiableAt.hasDerivAt.comp y hΦ).deriv
    rw [hhd]
    have hy1 : y + 1 ≠ 0 := by linarith
    field_simp [hR.ne', hy1]; ring
  have hinter : chiralMobiusOneParticle (cayleySL2R R hR)
      (chiralOneParticleMap (xMulDerivTestFn h)) = chiralOneParticleMap (betaDerivTestFn R g) := by
    refine chiralMobiusOneParticle_intertwines (cayleySL2R R hR)
      (xMulDerivTestFn h) (betaDerivTestFn R g)
      (fun y hy => cayley_denom_ne_zero R hR (by linarith [show (0 : ℝ) < y from hts_xh hy]))
      (fun x hx => ?_) (fun y hy => hval y (hts_xh hy))
    rw [Function.mem_support] at hx
    have hxts : x ∈ tsupport (g : ℝ → ℝ) := by
      by_contra hnot
      have hev : (g : ℝ → ℝ) =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
        notMem_tsupport_iff_eventuallyEq.mp hnot
      rw [betaDerivTestFn_apply R hR, hev.deriv_eq, deriv_const, mul_zero] at hx
      exact hx rfl
    have hxIoo : x ∈ Ioo (-R) R := hg.2 hxts
    have hRx : 0 < R - x := by linarith [hxIoo.2]
    let y : ℝ := (R + x) / (R - x)
    have hypos : 0 < y := div_pos (by linarith [hxIoo.1]) hRx
    have hmob : mobiusReal (cayleySL2R R hR) y = x := by
      rw [mobiusReal_cayleySL2R R hR (by linarith)]
      have h1 : y - 1 = 2 * x / (R - x) := by dsimp only [y]; field_simp [hRx.ne']; ring
      have h2 : y + 1 = 2 * R / (R - x) := by dsimp only [y]; field_simp [hRx.ne']; ring
      rw [h1, h2]; field_simp [hRx.ne', hR.ne']
    refine ⟨y, subset_tsupport _ ?_, hmob.symm⟩
    rw [Function.mem_support, ← hval y hypos, hmob]
    exact hx
  rw [← hinter, (chiralMobiusOneParticle (cayleySL2R R hR)).norm_map]

private theorem intervalChiDeriv_sq_integral_right (R : ℝ) (hR : 0 < R) (n : ℕ) :
    ∫ x in Ioo (-R) R, (x + R) * (intervalChiDeriv R hR (-R) n x) ^ 2 ≤
      (∫ t in Ioi (0 : ℝ), t * (deriv (scaledBumpFn R hR : ℝ → ℝ) t) ^ 2) / ((n : ℝ) + 1) := by
  let Cφ : ℝ := ∫ t in Ioi (0 : ℝ), t * (deriv (scaledBumpFn R hR : ℝ → ℝ) t) ^ 2
  have hpt : ∀ x ∈ Ioi (-R),
      (x + R) * (intervalChiDeriv R hR (-R) n x) ^ 2 =
        (((n : ℝ) + 1) ^ 2)⁻¹ * ∑ k ∈ Finset.range (n + 1),
          (2 : ℝ) ^ k * (((2 : ℝ) ^ k * (x + R)) *
            (deriv (scaledBumpFn R hR : ℝ → ℝ) ((2 : ℝ) ^ k * (x + R))) ^ 2) := by
    intro x hx
    have hx0 : 0 < x + R := by linarith [show -R < x from hx]
    unfold intervalChiDeriv
    simp only [sub_neg_eq_add]
    rw [mul_pow, inv_pow, ← mul_assoc, mul_comm (x + R)]
    have hdisj : ∀ i ∈ Finset.range (n + 1), ∀ j ∈ Finset.range (n + 1),
        (2 : ℝ) ^ i * deriv (scaledBumpFn R hR : ℝ → ℝ) ((2 : ℝ) ^ i * (x + R)) ≠ 0 →
        (2 : ℝ) ^ j * deriv (scaledBumpFn R hR : ℝ → ℝ) ((2 : ℝ) ^ j * (x + R)) ≠ 0 → i = j := by
      intro i _ j _ hi hj
      have hdi := scaledBumpFn_deriv_supp R hR (right_ne_zero_of_mul hi)
      have hdj := scaledBumpFn_deriv_supp R hR (right_ne_zero_of_mul hj)
      rw [abs_of_pos (mul_pos (pow_pos two_pos i) hx0)] at hdi
      rw [abs_of_pos (mul_pos (pow_pos two_pos j) hx0)] at hdj
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hp : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ j :=
          pow_le_pow_right₀ one_le_two (Nat.succ_le_of_lt hlt)
        rw [pow_succ'] at hp
        have h2 : 2 * ((2 : ℝ) ^ i * (x + R)) ≤ (2 : ℝ) ^ j * (x + R) := by nlinarith [hx0]
        linarith [hdi.1, hdj.2]
      · have hp : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ i :=
          pow_le_pow_right₀ one_le_two (Nat.succ_le_of_lt hgt)
        rw [pow_succ'] at hp
        have h2 : 2 * ((2 : ℝ) ^ j * (x + R)) ≤ (2 : ℝ) ^ i * (x + R) := by nlinarith [hx0]
        linarith [hdj.1, hdi.2]
    rw [finset_sum_sq_eq_of_at_most_one _ _ hdisj, mul_assoc, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun k _ => by ring
  have hterm_int (k : ℕ) :
      IntegrableOn (fun x : ℝ => (2 : ℝ) ^ k * (((2 : ℝ) ^ k * (x + R)) *
        (deriv (scaledBumpFn R hR : ℝ → ℝ) ((2 : ℝ) ^ k * (x + R))) ^ 2)) (Ioi (-R)) volume ∧
      ∫ x in Ioi (-R), (2 : ℝ) ^ k * (((2 : ℝ) ^ k * (x + R)) *
        (deriv (scaledBumpFn R hR : ℝ → ℝ) ((2 : ℝ) ^ k * (x + R))) ^ 2) = Cφ := by
    let a : ℝ := (2 : ℝ) ^ k
    have hapos : 0 < a := pow_pos two_pos k
    have hhi : IntegrableOn (fun x : ℝ =>
        (a * (x + R)) * (deriv (scaledBumpFn R hR : ℝ → ℝ) (a * (x + R))) ^ 2) (Ioi (-R)) volume := by
      have hdb : Continuous (deriv (scaledBumpFn R hR : ℝ → ℝ)) :=
        (derivSchwartz1D (scaledBumpFn R hR)).continuous.congr fun t => derivSchwartz1D_apply _ t
      have hcont : Continuous (fun x : ℝ =>
          (a * (x + R)) * (deriv (scaledBumpFn R hR : ℝ → ℝ) (a * (x + R))) ^ 2) := by fun_prop
      have hcs : HasCompactSupport (fun x : ℝ =>
          (a * (x + R)) * (deriv (scaledBumpFn R hR : ℝ → ℝ) (a * (x + R))) ^ 2) := by
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (-R) (R / 4))
          fun x hx => ?_
        rw [Function.mem_support] at hx
        have hdnz : deriv (scaledBumpFn R hR : ℝ → ℝ) (a * (x + R)) ≠ 0 := by
          intro hz; exact hx (by rw [hz, zero_pow two_ne_zero, mul_zero])
        have hlt := (scaledBumpFn_deriv_supp R hR hdnz).2
        rw [abs_mul, abs_of_pos hapos] at hlt
        have ha1 : (1 : ℝ) ≤ a := one_le_pow₀ one_le_two
        rw [Metric.mem_closedBall, Real.dist_eq, sub_neg_eq_add]
        nlinarith [abs_nonneg (x + R)]
      exact (hcont.integrable_of_hasCompactSupport hcs).integrableOn
    refine ⟨hhi.const_mul a, ?_⟩
    rw [integral_const_mul, ← integral_indicator measurableSet_Ioi]
    have hshift := MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure ℝ))
      (fun x : ℝ => (Ioi (-R)).indicator
        (fun t => a * (t + R) * (deriv (scaledBumpFn R hR : ℝ → ℝ) (a * (t + R))) ^ 2) x) (-R)
    rw [← hshift]
    have hcomp := Measure.integral_comp_mul_left
      (fun t : ℝ => (Ioi (0 : ℝ)).indicator
        (fun s => s * (deriv (scaledBumpFn R hR : ℝ → ℝ) s) ^ 2) t) a
    simp only [abs_inv, abs_of_pos hapos, smul_eq_mul] at hcomp
    have hind : ∫ x : ℝ, (Ioi (-R)).indicator
        (fun t => a * (t + R) * (deriv (scaledBumpFn R hR : ℝ → ℝ) (a * (t + R))) ^ 2) (x + -R) =
        ∫ x : ℝ, (Ioi (0 : ℝ)).indicator
          (fun s => s * (deriv (scaledBumpFn R hR : ℝ → ℝ) s) ^ 2) (a * x) := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      by_cases hx : 0 < x
      · have hm1 : x + -R ∈ Ioi (-R) := by simp only [Set.mem_Ioi]; linarith
        rw [Set.indicator_of_mem hm1, Set.indicator_of_mem (show a * x ∈ Ioi (0 : ℝ) from mul_pos hapos hx)]
        have : x + -R + R = x := by ring
        rw [this]
      · have hm1 : x + -R ∉ Ioi (-R) := by simp only [Set.mem_Ioi]; linarith
        have hm2 : a * x ∉ Ioi (0 : ℝ) := fun h => hx (pos_of_mul_pos_right h hapos.le)
        rw [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2]
    rw [hind, hcomp, ← mul_assoc, mul_inv_cancel₀ hapos.ne', one_mul,
      integral_indicator measurableSet_Ioi]
  have hint_full : IntegrableOn (fun x : ℝ => (x + R) * (intervalChiDeriv R hR (-R) n x) ^ 2)
      (Ioi (-R)) volume := by
    have heq : IntegrableOn (fun x : ℝ => (((n : ℝ) + 1) ^ 2)⁻¹ * ∑ k ∈ Finset.range (n + 1),
        (2 : ℝ) ^ k * (((2 : ℝ) ^ k * (x + R)) *
          (deriv (scaledBumpFn R hR : ℝ → ℝ) ((2 : ℝ) ^ k * (x + R))) ^ 2)) (Ioi (-R)) volume :=
      (chiral_integrable_finset_sum _ _ fun k _ => (hterm_int k).1).const_mul _
    exact heq.congr_fun (fun x hx => (hpt x hx).symm) measurableSet_Ioi
  have hle_set : ∫ x in Ioo (-R) R, (x + R) * (intervalChiDeriv R hR (-R) n x) ^ 2 ≤
      ∫ x in Ioi (-R), (x + R) * (intervalChiDeriv R hR (-R) n x) ^ 2 :=
    setIntegral_mono_set hint_full
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx =>
        mul_nonneg (by linarith [show -R < x from hx]) (sq_nonneg _))
      (Eventually.of_forall fun _ hx => hx.1)
  refine hle_set.trans_eq ?_
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul,
    chiral_integral_finset_sum _ _ fun k _ => (hterm_int k).1]
  have hsum_eq : ∑ k ∈ Finset.range (n + 1), ∫ x in Ioi (-R),
      (2 : ℝ) ^ k * (((2 : ℝ) ^ k * (x + R)) *
        (deriv (scaledBumpFn R hR : ℝ → ℝ) ((2 : ℝ) ^ k * (x + R))) ^ 2) =
      ((n : ℝ) + 1) * Cφ := by
    simp_rw [fun k => (hterm_int k).2]; simp [Nat.cast_add]
  rw [hsum_eq]
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  dsimp only [Cφ]; field_simp [hpos.ne']

private theorem intervalChiDeriv_sq_integral_left (R : ℝ) (hR : 0 < R) (n : ℕ) :
    ∫ x in Ioo (-R) R, (R - x) * (intervalChiDeriv R hR R n x) ^ 2 ≤
      (∫ t in Iio (0 : ℝ), (-t) * (deriv (scaledBumpFn R hR : ℝ → ℝ) t) ^ 2) / ((n : ℝ) + 1) := by
  let Cφ : ℝ := ∫ t in Iio (0 : ℝ), (-t) * (deriv (scaledBumpFn R hR : ℝ → ℝ) t) ^ 2
  have hpt : ∀ x ∈ Iio R,
      (R - x) * (intervalChiDeriv R hR R n x) ^ 2 =
        (((n : ℝ) + 1) ^ 2)⁻¹ * ∑ k ∈ Finset.range (n + 1),
          (2 : ℝ) ^ k * ((-(2 : ℝ) ^ k * (x - R)) *
            (deriv (scaledBumpFn R hR : ℝ → ℝ) ((2 : ℝ) ^ k * (x - R))) ^ 2) := by
    intro x hx
    have hx0 : 0 < R - x := by linarith [show x < R from hx]
    unfold intervalChiDeriv
    rw [mul_pow, inv_pow, ← mul_assoc, mul_comm (R - x)]
    have hdisj : ∀ i ∈ Finset.range (n + 1), ∀ j ∈ Finset.range (n + 1),
        (2 : ℝ) ^ i * deriv (scaledBumpFn R hR : ℝ → ℝ) ((2 : ℝ) ^ i * (x - R)) ≠ 0 →
        (2 : ℝ) ^ j * deriv (scaledBumpFn R hR : ℝ → ℝ) ((2 : ℝ) ^ j * (x - R)) ≠ 0 → i = j := by
      intro i _ j _ hi hj
      have hdi := scaledBumpFn_deriv_supp R hR (right_ne_zero_of_mul hi)
      have hdj := scaledBumpFn_deriv_supp R hR (right_ne_zero_of_mul hj)
      have hni : |(2 : ℝ) ^ i * (x - R)| = (2 : ℝ) ^ i * (R - x) := by
        rw [abs_mul, abs_of_pos (pow_pos two_pos i), abs_of_neg (by linarith)]; ring
      have hnj : |(2 : ℝ) ^ j * (x - R)| = (2 : ℝ) ^ j * (R - x) := by
        rw [abs_mul, abs_of_pos (pow_pos two_pos j), abs_of_neg (by linarith)]; ring
      rw [hni] at hdi; rw [hnj] at hdj
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hp : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ j :=
          pow_le_pow_right₀ one_le_two (Nat.succ_le_of_lt hlt)
        rw [pow_succ'] at hp
        have h2 : 2 * ((2 : ℝ) ^ i * (R - x)) ≤ (2 : ℝ) ^ j * (R - x) := by nlinarith [hx0]
        linarith [hdi.1, hdj.2]
      · have hp : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ i :=
          pow_le_pow_right₀ one_le_two (Nat.succ_le_of_lt hgt)
        rw [pow_succ'] at hp
        have h2 : 2 * ((2 : ℝ) ^ j * (R - x)) ≤ (2 : ℝ) ^ i * (R - x) := by nlinarith [hx0]
        linarith [hdj.1, hdi.2]
    rw [finset_sum_sq_eq_of_at_most_one _ _ hdisj, mul_assoc, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun k _ => by ring
  have hterm_int (k : ℕ) :
      IntegrableOn (fun x : ℝ => (2 : ℝ) ^ k * ((-(2 : ℝ) ^ k * (x - R)) *
        (deriv (scaledBumpFn R hR : ℝ → ℝ) ((2 : ℝ) ^ k * (x - R))) ^ 2)) (Iio R) volume ∧
      ∫ x in Iio R, (2 : ℝ) ^ k * ((-(2 : ℝ) ^ k * (x - R)) *
        (deriv (scaledBumpFn R hR : ℝ → ℝ) ((2 : ℝ) ^ k * (x - R))) ^ 2) = Cφ := by
    let a : ℝ := (2 : ℝ) ^ k
    have hapos : 0 < a := pow_pos two_pos k
    have hhi : IntegrableOn (fun x : ℝ =>
        (-(a * (x - R))) * (deriv (scaledBumpFn R hR : ℝ → ℝ) (a * (x - R))) ^ 2) (Iio R) volume := by
      have hdb : Continuous (deriv (scaledBumpFn R hR : ℝ → ℝ)) :=
        (derivSchwartz1D (scaledBumpFn R hR)).continuous.congr fun t => derivSchwartz1D_apply _ t
      have hcont : Continuous (fun x : ℝ =>
          (-(a * (x - R))) * (deriv (scaledBumpFn R hR : ℝ → ℝ) (a * (x - R))) ^ 2) := by fun_prop
      have hcs : HasCompactSupport (fun x : ℝ =>
          (-(a * (x - R))) * (deriv (scaledBumpFn R hR : ℝ → ℝ) (a * (x - R))) ^ 2) := by
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall R (R / 4))
          fun x hx => ?_
        rw [Function.mem_support] at hx
        have hdnz : deriv (scaledBumpFn R hR : ℝ → ℝ) (a * (x - R)) ≠ 0 := by
          intro hz; exact hx (by rw [hz, zero_pow two_ne_zero, mul_zero])
        have hlt := (scaledBumpFn_deriv_supp R hR hdnz).2
        rw [abs_mul, abs_of_pos hapos] at hlt
        have ha1 : (1 : ℝ) ≤ a := one_le_pow₀ one_le_two
        rw [Metric.mem_closedBall, Real.dist_eq]
        nlinarith [abs_nonneg (x - R)]
      exact (hcont.integrable_of_hasCompactSupport hcs).integrableOn
    have hhi' : IntegrableOn (fun x : ℝ =>
        (-a * (x - R)) * (deriv (scaledBumpFn R hR : ℝ → ℝ) (a * (x - R))) ^ 2) (Iio R) volume :=
      hhi.congr_fun (fun x _ => by ring) measurableSet_Iio
    refine ⟨hhi'.const_mul a, ?_⟩
    rw [integral_const_mul, ← integral_indicator measurableSet_Iio]
    have hshift := MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure ℝ))
      (fun x : ℝ => (Iio R).indicator
        (fun t => (-a * (t - R)) * (deriv (scaledBumpFn R hR : ℝ → ℝ) (a * (t - R))) ^ 2) x) R
    rw [← hshift]
    have hcomp := Measure.integral_comp_mul_left
      (fun t : ℝ => (Iio (0 : ℝ)).indicator
        (fun s => (-s) * (deriv (scaledBumpFn R hR : ℝ → ℝ) s) ^ 2) t) a
    simp only [abs_inv, abs_of_pos hapos, smul_eq_mul] at hcomp
    have hind : ∫ x : ℝ, (Iio R).indicator
        (fun t => (-a * (t - R)) * (deriv (scaledBumpFn R hR : ℝ → ℝ) (a * (t - R))) ^ 2) (x + R) =
        ∫ x : ℝ, (Iio (0 : ℝ)).indicator
          (fun s => (-s) * (deriv (scaledBumpFn R hR : ℝ → ℝ) s) ^ 2) (a * x) := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      by_cases hx : x < 0
      · have hm1 : x + R ∈ Iio R := by simp only [Set.mem_Iio]; linarith
        have hm2 : a * x ∈ Iio (0 : ℝ) := mul_neg_of_pos_of_neg hapos hx
        rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2, add_sub_cancel_right]; ring
      · have hm1 : x + R ∉ Iio R := by simp only [Set.mem_Iio]; linarith
        have hm2 : a * x ∉ Iio (0 : ℝ) := fun h => hx (neg_of_mul_neg_right h hapos.le)
        rw [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2]
    rw [hind, hcomp, ← mul_assoc, mul_inv_cancel₀ hapos.ne', one_mul,
      integral_indicator measurableSet_Iio]
  have hint_full : IntegrableOn (fun x : ℝ => (R - x) * (intervalChiDeriv R hR R n x) ^ 2)
      (Iio R) volume := by
    have heq : IntegrableOn (fun x : ℝ => (((n : ℝ) + 1) ^ 2)⁻¹ * ∑ k ∈ Finset.range (n + 1),
        (2 : ℝ) ^ k * ((-(2 : ℝ) ^ k * (x - R)) *
          (deriv (scaledBumpFn R hR : ℝ → ℝ) ((2 : ℝ) ^ k * (x - R))) ^ 2)) (Iio R) volume :=
      (chiral_integrable_finset_sum _ _ fun k _ => (hterm_int k).1).const_mul _
    exact heq.congr_fun (fun x hx => (hpt x hx).symm) measurableSet_Iio
  have hle_set : ∫ x in Ioo (-R) R, (R - x) * (intervalChiDeriv R hR R n x) ^ 2 ≤
      ∫ x in Iio R, (R - x) * (intervalChiDeriv R hR R n x) ^ 2 :=
    setIntegral_mono_set hint_full
      (ae_restrict_of_forall_mem measurableSet_Iio fun x hx =>
        mul_nonneg (by linarith [show x < R from hx]) (sq_nonneg _))
      (Eventually.of_forall fun _ hx => hx.2)
  refine hle_set.trans_eq ?_
  rw [setIntegral_congr_fun measurableSet_Iio hpt, integral_const_mul,
    chiral_integral_finset_sum _ _ fun k _ => (hterm_int k).1]
  have hsum_eq : ∑ k ∈ Finset.range (n + 1), ∫ x in Iio R,
      (2 : ℝ) ^ k * ((-(2 : ℝ) ^ k * (x - R)) *
        (deriv (scaledBumpFn R hR : ℝ → ℝ) ((2 : ℝ) ^ k * (x - R))) ^ 2) =
      ((n : ℝ) + 1) * Cφ := by
    simp_rw [fun k => (hterm_int k).2]; simp [Nat.cast_add]
  rw [hsum_eq]
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  dsimp only [Cφ]; field_simp [hpos.ne']

private theorem intervalCutIn_deriv_Ioo (R : ℝ) (hR : 0 < R) (f : ChiralTestFn) (n : ℕ)
    {x : ℝ} (hx : x ∈ Ioo (-R) R) :
    deriv (intervalCutIn R hR f n : ℝ → ℝ) x =
      deriv (f : ℝ → ℝ) x * (1 - intervalChi R hR (-R) n x - intervalChi R hR R n x) -
        f x * (intervalChiDeriv R hR (-R) n x + intervalChiDeriv R hR R n x) := by
  have hev : (intervalCutIn R hR f n : ℝ → ℝ) =ᶠ[𝓝 x]
      fun t => f t * (1 - intervalChi R hR (-R) n t - intervalChi R hR R n t) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    rw [intervalCutIn_apply, if_pos (show -R < t ∧ t < R from ht), intervalCutFn_apply]
  rw [hev.deriv_eq]
  have h1 : HasDerivAt (f : ℝ → ℝ) (deriv (f : ℝ → ℝ) x) x := f.differentiableAt.hasDerivAt
  have h2 : HasDerivAt (fun t => 1 - intervalChi R hR (-R) n t - intervalChi R hR R n t)
      (-(intervalChiDeriv R hR (-R) n x + intervalChiDeriv R hR R n x)) x :=
    (((hasDerivAt_const x (1 : ℝ)).sub (intervalChi_hasDerivAt R hR (-R) n x)).sub
      (intervalChi_hasDerivAt R hR R n x)).congr_deriv (by ring)
  rw [(h1.fun_mul h2).deriv]; ring

private theorem intervalChi_tendsto_zero (R : ℝ) (hR : 0 < R) (a x : ℝ) (hxa : x ≠ a) :
    Tendsto (fun n : ℕ => intervalChi R hR a n x) atTop (𝓝 0) := by
  have hpos : 0 < |x - a| := abs_pos.mpr (sub_ne_zero.mpr hxa)
  obtain ⟨K, hK⟩ := exists_nat_gt ((R / 4) / |x - a|)
  have hbound (n : ℕ) : intervalChi R hR a n x ≤ (K : ℝ) / ((n : ℝ) + 1) := by
    unfold intervalChi
    rw [← div_eq_inv_mul]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hzero_ge : ∀ k ∈ Finset.range (n + 1), k ∉ Finset.range K →
        scaledBumpFn R hR ((2 : ℝ) ^ k * (x - a)) = 0 := by
      intro k _ hk
      have hge : K ≤ k := Nat.le_of_not_lt (Finset.mem_range.not.mp hk)
      have h1 : (K : ℝ) ≤ (2 : ℝ) ^ k :=
        (Nat.cast_le.mpr hge).trans (by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le)
      have h2k : R / 4 ≤ (2 : ℝ) ^ k * |x - a| := ((div_lt_iff₀ hpos).mp (lt_of_lt_of_le hK h1)).le
      exact scaledBumpFn_zero_of_le_abs R hR (by rwa [abs_mul, abs_of_pos (pow_pos two_pos k)])
    have hsum : ∑ k ∈ Finset.range (n + 1), scaledBumpFn R hR ((2 : ℝ) ^ k * (x - a)) ≤
        ∑ _k ∈ Finset.range K, (1 : ℝ) := by
      calc ∑ k ∈ Finset.range (n + 1), scaledBumpFn R hR ((2 : ℝ) ^ k * (x - a))
          ≤ ∑ k ∈ Finset.range (n + 1) ∪ Finset.range K, scaledBumpFn R hR ((2 : ℝ) ^ k * (x - a)) :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
              fun _ _ _ => scaledBumpFn_nonneg R hR _
        _ = ∑ k ∈ Finset.range K, scaledBumpFn R hR ((2 : ℝ) ^ k * (x - a)) :=
            (Finset.sum_subset Finset.subset_union_right fun k hk hnot =>
              hzero_ge k ((Finset.mem_union.mp hk).resolve_right hnot) hnot).symm
        _ ≤ ∑ _k ∈ Finset.range K, (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ => scaledBumpFn_le_one R hR _
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] using hsum
  exact squeeze_zero (fun n => intervalChi_nonneg R hR a n x) hbound
    (by simpa only [div_eq_mul_inv, one_mul, mul_zero] using
      (tendsto_const_nhds (x := (K : ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat)

private theorem tendsto_interval_weighted_sq_of_L2_diff {R : ℝ} (hR : 0 < R)
    {a : ℕ → ℝ → ℝ} {b : ℝ → ℝ}
    (ha_int : ∀ n : ℕ, IntegrableOn (fun x : ℝ => ((R ^ 2 - x ^ 2) / (2 * R)) * (a n x) ^ 2)
      (Ioo (-R) R) volume)
    (hb_int : IntegrableOn (fun x : ℝ => ((R ^ 2 - x ^ 2) / (2 * R)) * (b x) ^ 2)
      (Ioo (-R) R) volume)
    (hdiff_int : ∀ n : ℕ, IntegrableOn (fun x : ℝ => ((R ^ 2 - x ^ 2) / (2 * R)) * (a n x - b x) ^ 2)
      (Ioo (-R) R) volume)
    (hdiff_tend : Tendsto (fun n : ℕ =>
      ∫ x in Ioo (-R) R, ((R ^ 2 - x ^ 2) / (2 * R)) * (a n x - b x) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ∫ x in Ioo (-R) R, ((R ^ 2 - x ^ 2) / (2 * R)) * (a n x) ^ 2)
      atTop (𝓝 (∫ x in Ioo (-R) R, ((R ^ 2 - x ^ 2) / (2 * R)) * (b x) ^ 2)) := by
  let w : ℝ → ℝ := fun x => (R ^ 2 - x ^ 2) / (2 * R)
  have hw_nn : ∀ x ∈ Ioo (-R) R, 0 ≤ w x := fun x hx =>
    div_nonneg (by nlinarith [hx.1, hx.2]) (by positivity)
  let B : ℝ := ∫ x in Ioo (-R) R, w x * (b x) ^ 2
  have hB_nn : 0 ≤ B := setIntegral_nonneg measurableSet_Ioo fun x hx =>
    mul_nonneg (hw_nn x hx) (sq_nonneg _)
  rw [Metric.tendsto_atTop]
  intro δ hδ
  let ε : ℝ := δ / (2 * (B + 1))
  have hε_pos : 0 < ε := by positivity
  have hεB : ε * B < δ / 2 := by
    have hp : 0 < B + 1 := by linarith
    calc ε * B < ε * (B + 1) := mul_lt_mul_of_pos_left (by linarith) hε_pos
      _ = δ / 2 := by dsimp [ε]; field_simp [hp.ne']
  have hc_pos : 0 < 1 + ε⁻¹ := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdiff_tend (δ / (2 * (1 + ε⁻¹))) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, ← integral_sub (ha_int n) hb_int]
  have hsub_pt (x : ℝ) (hx : x ∈ Ioo (-R) R) :
      |w x * (a n x) ^ 2 - w x * (b x) ^ 2| ≤
        (1 + ε⁻¹) * (w x * (a n x - b x) ^ 2) + ε * (w x * (b x) ^ 2) := by
    have h1 : w x * (a n x) ^ 2 - w x * (b x) ^ 2 =
        w x * ((a n x - b x) ^ 2 + 2 * b x * (a n x - b x)) := by ring
    rw [h1, abs_mul, abs_of_nonneg (hw_nn x hx)]
    have h2 : |(a n x - b x) ^ 2 + 2 * b x * (a n x - b x)| ≤
        (a n x - b x) ^ 2 + 2 * |b x| * |a n x - b x| := by
      calc |(a n x - b x) ^ 2 + 2 * b x * (a n x - b x)|
          ≤ |(a n x - b x) ^ 2| + |2 * b x * (a n x - b x)| := abs_add_le _ _
        _ = (a n x - b x) ^ 2 + 2 * |b x| * |a n x - b x| := by
            rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_mul, abs_of_pos two_pos]
    have h3 : 2 * |b x| * |a n x - b x| ≤ ε * (b x) ^ 2 + ε⁻¹ * (a n x - b x) ^ 2 := by
      have hsq : 0 ≤ (Real.sqrt ε * |b x| - |a n x - b x| / Real.sqrt ε) ^ 2 := sq_nonneg _
      have hsq_r : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε_pos.le
      have hsq_inv : (Real.sqrt ε)⁻¹ ^ 2 = ε⁻¹ := by rw [inv_pow, hsq_r]
      have hne : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε_pos).ne'
      have hexp : (Real.sqrt ε * |b x| - |a n x - b x| / Real.sqrt ε) ^ 2 =
          ε * (b x) ^ 2 - 2 * |b x| * |a n x - b x| + ε⁻¹ * (a n x - b x) ^ 2 := by
        rw [sub_sq, mul_pow, div_pow, hsq_r, sq_abs, sq_abs, div_eq_mul_inv]
        have hmid : 2 * (Real.sqrt ε * |b x|) * (|a n x - b x| * (Real.sqrt ε)⁻¹) =
            2 * |b x| * |a n x - b x| := by field_simp [hne]
        rw [hmid, div_eq_inv_mul]
      linarith
    have h4 : (a n x - b x) ^ 2 + 2 * |b x| * |a n x - b x| ≤
        (1 + ε⁻¹) * (a n x - b x) ^ 2 + ε * (b x) ^ 2 := by linarith
    have h5 := mul_le_mul_of_nonneg_left (h2.trans h4) (hw_nn x hx)
    linarith
  have hnorm_le : |∫ x in Ioo (-R) R, (w x * (a n x) ^ 2 - w x * (b x) ^ 2)| ≤
      (1 + ε⁻¹) * (∫ x in Ioo (-R) R, w x * (a n x - b x) ^ 2) + ε * B := by
    have h1 : |∫ x in Ioo (-R) R, (w x * (a n x) ^ 2 - w x * (b x) ^ 2)| ≤
        ∫ x in Ioo (-R) R, |w x * (a n x) ^ 2 - w x * (b x) ^ 2| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun x => w x * (a n x) ^ 2 - w x * (b x) ^ 2)
    have hrhs_int : IntegrableOn
        (fun x => (1 + ε⁻¹) * (w x * (a n x - b x) ^ 2) + ε * (w x * (b x) ^ 2))
        (Ioo (-R) R) volume :=
      (((hdiff_int n).const_mul (1 + ε⁻¹)).add (hb_int.const_mul ε)).congr (ae_of_all _ fun _ => rfl)
    have h2 : ∫ x in Ioo (-R) R, |w x * (a n x) ^ 2 - w x * (b x) ^ 2| ≤
        ∫ x in Ioo (-R) R, ((1 + ε⁻¹) * (w x * (a n x - b x) ^ 2) + ε * (w x * (b x) ^ 2)) :=
      setIntegral_mono_on ((ha_int n).sub hb_int).norm hrhs_int measurableSet_Ioo hsub_pt
    rw [integral_add ((hdiff_int n).const_mul (1 + ε⁻¹)) (hb_int.const_mul ε),
      integral_const_mul, integral_const_mul] at h2
    exact h1.trans h2
  have hdn := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg measurableSet_Ioo fun x hx =>
    mul_nonneg (hw_nn x hx) (sq_nonneg _))] at hdn
  have h1 : (1 + ε⁻¹) * ∫ x in Ioo (-R) R, w x * (a n x - b x) ^ 2 < δ / 2 := by
    calc (1 + ε⁻¹) * ∫ x in Ioo (-R) R, w x * (a n x - b x) ^ 2
        < (1 + ε⁻¹) * (δ / (2 * (1 + ε⁻¹))) := mul_lt_mul_of_pos_left hdn hc_pos
      _ = δ / 2 := by field_simp [hc_pos.ne']
  linarith

private theorem intervalCutEnergy_tendsto (R : ℝ) (hR : 0 < R) (f : ChiralTestFn) :
    Tendsto (fun n : ℕ => intervalModularEnergy R (intervalCutIn R hR f n))
      atTop (𝓝 (intervalModularEnergy R f)) := by
  let w : ℝ → ℝ := fun x => (R ^ 2 - x ^ 2) / (2 * R)
  have hw_nn : ∀ x ∈ Ioo (-R) R, 0 ≤ w x := fun x hx =>
    div_nonneg (by nlinarith [hx.1, hx.2]) (by positivity)
  have hE_rew (g : ChiralTestFn) : intervalModularEnergy R g =
      Real.pi * ∫ x in Ioo (-R) R, w x * (deriv (g : ℝ → ℝ) x) ^ 2 := by
    unfold intervalModularEnergy
    have h1 : (fun x : ℝ => w x * chiralEnergyDensity g x) =
        fun x => (1 / 2 : ℝ) * (w x * (deriv (g : ℝ → ℝ) x) ^ 2) := by
      funext x; unfold chiralEnergyDensity; ring
    change 2 * Real.pi * ∫ x in Ioo (-R) R, w x * chiralEnergyDensity g x = _
    rw [h1, integral_const_mul]; ring
  obtain ⟨Cf, hCf⟩ := f.decay' 0 0
  let Mf : ℝ := max Cf 0
  have hMf : ∀ x : ℝ, |f x| ≤ Mf := fun x => by
    have h := hCf x; rw [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  have hcont_df : Continuous (deriv (f : ℝ → ℝ)) :=
    (derivSchwartz1D f).continuous.congr fun x => derivSchwartz1D_apply f x
  have hcont_chi (a : ℝ) (n : ℕ) : Continuous (intervalChi R hR a n) := by
    unfold intervalChi
    exact continuous_const.mul (chiral_continuous_finset_sum (Finset.range (n + 1))
      (fun k x => scaledBumpFn R hR ((2 : ℝ) ^ k * (x - a))) fun k _ =>
        (scaledBumpFn R hR).continuous.comp (by fun_prop))
  have hcont_chi' (a : ℝ) (n : ℕ) : Continuous (intervalChiDeriv R hR a n) := by
    unfold intervalChiDeriv
    have hsb : Continuous (deriv (scaledBumpFn R hR : ℝ → ℝ)) :=
      (derivSchwartz1D (scaledBumpFn R hR)).continuous.congr fun t => derivSchwartz1D_apply _ t
    exact continuous_const.mul (chiral_continuous_finset_sum (Finset.range (n + 1))
      (fun k x => (2 : ℝ) ^ k * deriv (scaledBumpFn R hR : ℝ → ℝ) ((2 : ℝ) ^ k * (x - a)))
      fun k _ => continuous_const.mul (hsb.comp (by fun_prop)))
  have hint_wdf2 : IntegrableOn (fun x : ℝ => w x * (deriv (f : ℝ → ℝ) x) ^ 2)
      (Ioo (-R) R) volume :=
    (by dsimp only [w]; fun_prop : Continuous (fun x => w x * (deriv (f : ℝ → ℝ) x) ^ 2)).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hchi_sum_le (n : ℕ) (x : ℝ) :
      intervalChi R hR (-R) n x + intervalChi R hR R n x ≤ 1 := by
    by_cases hx : x ≤ 0
    · have hR0 : intervalChi R hR R n x = 0 :=
        intervalChi_zero_of_far R hR R n (by rw [abs_of_neg (by linarith)]; linarith)
      rw [hR0, add_zero]; exact intervalChi_le_one R hR (-R) n x
    · have hL0 : intervalChi R hR (-R) n x = 0 :=
        intervalChi_zero_of_far R hR (-R) n (by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; linarith)
      rw [hL0, zero_add]; exact intervalChi_le_one R hR R n x
  have hterm1 : Tendsto (fun n : ℕ =>
      ∫ x in Ioo (-R) R, w x * (deriv (f : ℝ → ℝ) x) ^ 2 *
        (intervalChi R hR (-R) n x + intervalChi R hR R n x) ^ 2) atTop (𝓝 0) := by
    rw [show (𝓝 (0 : ℝ)) = 𝓝 (∫ _ in Ioo (-R) R, (0 : ℝ)) by rw [integral_zero]]
    refine tendsto_integral_of_dominated_convergence (fun x => w x * (deriv (f : ℝ → ℝ) x) ^ 2)
      (fun n => by
        have hc : Continuous (fun x => w x * (deriv (f : ℝ → ℝ) x) ^ 2 *
            (intervalChi R hR (-R) n x + intervalChi R hR R n x) ^ 2) := by
          have h1 := hcont_chi (-R) n; have h2 := hcont_chi R n; dsimp only [w]; fun_prop
        exact hc.aestronglyMeasurable)
      hint_wdf2
      (fun n => by
        rw [ae_restrict_iff' measurableSet_Ioo]
        refine ae_of_all _ fun x hx => ?_
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hw_nn x hx) (sq_nonneg _)) (sq_nonneg _))]
        have hnn : 0 ≤ intervalChi R hR (-R) n x + intervalChi R hR R n x :=
          add_nonneg (intervalChi_nonneg R hR (-R) n x) (intervalChi_nonneg R hR R n x)
        exact mul_le_of_le_one_right (mul_nonneg (hw_nn x hx) (sq_nonneg _))
          (by nlinarith [hchi_sum_le n x]))
      (by
        rw [ae_restrict_iff' measurableSet_Ioo]
        refine ae_of_all _ fun x hx => ?_
        have htL := intervalChi_tendsto_zero R hR (-R) x (ne_of_gt hx.1)
        have htR := intervalChi_tendsto_zero R hR R x (ne_of_lt hx.2)
        have ht := (htL.add htR).pow 2
        simpa only [add_zero, zero_pow two_ne_zero, mul_zero] using
          (tendsto_const_nhds (x := w x * (deriv (f : ℝ → ℝ) x) ^ 2)).mul ht)
  let CL : ℝ := ∫ t in Ioi (0 : ℝ), t * (deriv (scaledBumpFn R hR : ℝ → ℝ) t) ^ 2
  let CR : ℝ := ∫ t in Iio (0 : ℝ), (-t) * (deriv (scaledBumpFn R hR : ℝ → ℝ) t) ^ 2
  have hdiff_tend : Tendsto (fun n : ℕ =>
      ∫ x in Ioo (-R) R, w x * (deriv (intervalCutIn R hR f n : ℝ → ℝ) x - deriv (f : ℝ → ℝ) x) ^ 2)
      atTop (𝓝 0) := by
    refine squeeze_zero
      (fun n => setIntegral_nonneg measurableSet_Ioo fun x hx =>
        mul_nonneg (hw_nn x hx) (sq_nonneg _))
      (fun n => ?_)
      (by
        have h2t : Tendsto (fun n : ℕ =>
            4 * (Mf ^ 2 * ((CL + CR) / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
          have hd : Tendsto (fun n : ℕ => (CL + CR) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
            simpa only [div_eq_mul_inv, one_mul, mul_zero] using
              (tendsto_const_nhds (x := CL + CR)).mul tendsto_one_div_add_atTop_nhds_zero_nat
          simpa only [mul_zero] using (hd.const_mul (Mf ^ 2)).const_mul 4
        simpa only [mul_zero, add_zero] using (hterm1.const_mul 2).add h2t)
    have hint_d : IntegrableOn
        (fun x => w x * (deriv (intervalCutIn R hR f n : ℝ → ℝ) x - deriv (f : ℝ → ℝ) x) ^ 2)
        (Ioo (-R) R) volume := by
      have hc : Continuous (fun x =>
          w x * (deriv (intervalCutIn R hR f n : ℝ → ℝ) x - deriv (f : ℝ → ℝ) x) ^ 2) := by
        have h1 : Continuous (deriv (intervalCutIn R hR f n : ℝ → ℝ)) :=
          (derivSchwartz1D (intervalCutIn R hR f n)).continuous.congr fun x => derivSchwartz1D_apply _ x
        dsimp only [w]; fun_prop
      exact hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hint1 : IntegrableOn (fun x => w x * (deriv (f : ℝ → ℝ) x) ^ 2 *
        (intervalChi R hR (-R) n x + intervalChi R hR R n x) ^ 2) (Ioo (-R) R) volume := by
      have hc : Continuous (fun x => w x * (deriv (f : ℝ → ℝ) x) ^ 2 *
          (intervalChi R hR (-R) n x + intervalChi R hR R n x) ^ 2) := by
        have h1 := hcont_chi (-R) n; have h2 := hcont_chi R n; dsimp only [w]; fun_prop
      exact hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hintL : IntegrableOn (fun x => (x + R) * (intervalChiDeriv R hR (-R) n x) ^ 2)
        (Ioo (-R) R) volume := by
      have hc : Continuous (fun x => (x + R) * (intervalChiDeriv R hR (-R) n x) ^ 2) := by
        have h1 := hcont_chi' (-R) n; fun_prop
      exact hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hintR : IntegrableOn (fun x => (R - x) * (intervalChiDeriv R hR R n x) ^ 2)
        (Ioo (-R) R) volume := by
      have hc : Continuous (fun x => (R - x) * (intervalChiDeriv R hR R n x) ^ 2) := by
        have h1 := hcont_chi' R n; fun_prop
      exact hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hint_rhs : IntegrableOn (fun x =>
        2 * (w x * (deriv (f : ℝ → ℝ) x) ^ 2 *
          (intervalChi R hR (-R) n x + intervalChi R hR R n x) ^ 2) +
        (4 * Mf ^ 2) * ((x + R) * (intervalChiDeriv R hR (-R) n x) ^ 2 +
          (R - x) * (intervalChiDeriv R hR R n x) ^ 2)) (Ioo (-R) R) volume :=
      ((hint1.const_mul 2).add ((hintL.add hintR).const_mul (4 * Mf ^ 2))).congr
        (ae_of_all _ fun _ => rfl)
    have hpt (x : ℝ) (hx : x ∈ Ioo (-R) R) :
        w x * (deriv (intervalCutIn R hR f n : ℝ → ℝ) x - deriv (f : ℝ → ℝ) x) ^ 2 ≤
          2 * (w x * (deriv (f : ℝ → ℝ) x) ^ 2 *
            (intervalChi R hR (-R) n x + intervalChi R hR R n x) ^ 2) +
          (4 * Mf ^ 2) * ((x + R) * (intervalChiDeriv R hR (-R) n x) ^ 2 +
            (R - x) * (intervalChiDeriv R hR R n x) ^ 2) := by
      rw [intervalCutIn_deriv_Ioo R hR f n hx]
      have hf2 : (f x) ^ 2 ≤ Mf ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hMf x) 2
      have hwxL : w x ≤ x + R := by
        dsimp only [w]
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * R)]
        have hfac : R ^ 2 - x ^ 2 = (x + R) * (R - x) := by ring
        rw [hfac]; nlinarith [hx.1, hx.2]
      have hwxR : w x ≤ R - x := by
        dsimp only [w]
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * R)]
        have hfac : R ^ 2 - x ^ 2 = (R - x) * (x + R) := by ring
        rw [hfac]; nlinarith [hx.1, hx.2]
      have hstep1 : (deriv (f : ℝ → ℝ) x * (1 - intervalChi R hR (-R) n x - intervalChi R hR R n x) -
            f x * (intervalChiDeriv R hR (-R) n x + intervalChiDeriv R hR R n x) -
            deriv (f : ℝ → ℝ) x) ^ 2 ≤
          2 * (deriv (f : ℝ → ℝ) x) ^ 2 * (intervalChi R hR (-R) n x + intervalChi R hR R n x) ^ 2 +
          4 * (f x) ^ 2 * ((intervalChiDeriv R hR (-R) n x) ^ 2 + (intervalChiDeriv R hR R n x) ^ 2) := by
        nlinarith [sq_nonneg (deriv (f : ℝ → ℝ) x * (intervalChi R hR (-R) n x + intervalChi R hR R n x) -
            f x * (intervalChiDeriv R hR (-R) n x + intervalChiDeriv R hR R n x)),
          sq_nonneg (intervalChiDeriv R hR (-R) n x - intervalChiDeriv R hR R n x),
          sq_nonneg (f x)]
      have hstep2 := mul_le_mul_of_nonneg_left hstep1 (hw_nn x hx)
      have hstep3 : w x * (4 * (f x) ^ 2 * ((intervalChiDeriv R hR (-R) n x) ^ 2 +
            (intervalChiDeriv R hR R n x) ^ 2)) ≤
          (4 * Mf ^ 2) * ((x + R) * (intervalChiDeriv R hR (-R) n x) ^ 2 +
            (R - x) * (intervalChiDeriv R hR R n x) ^ 2) := by
        have hA : w x * (intervalChiDeriv R hR (-R) n x) ^ 2 ≤
            (x + R) * (intervalChiDeriv R hR (-R) n x) ^ 2 :=
          mul_le_mul_of_nonneg_right hwxL (sq_nonneg _)
        have hB : w x * (intervalChiDeriv R hR R n x) ^ 2 ≤
            (R - x) * (intervalChiDeriv R hR R n x) ^ 2 :=
          mul_le_mul_of_nonneg_right hwxR (sq_nonneg _)
        have hC : 0 ≤ (x + R) * (intervalChiDeriv R hR (-R) n x) ^ 2 +
            (R - x) * (intervalChiDeriv R hR R n x) ^ 2 :=
          add_nonneg (mul_nonneg (by linarith [hx.1]) (sq_nonneg _))
            (mul_nonneg (by linarith [hx.2]) (sq_nonneg _))
        nlinarith [hf2, hw_nn x hx]
      linarith
    have hmono := setIntegral_mono_on hint_d hint_rhs measurableSet_Ioo hpt
    have hsplit : ∫ x in Ioo (-R) R,
          (2 * (w x * (deriv (f : ℝ → ℝ) x) ^ 2 *
            (intervalChi R hR (-R) n x + intervalChi R hR R n x) ^ 2) +
          (4 * Mf ^ 2) * ((x + R) * (intervalChiDeriv R hR (-R) n x) ^ 2 +
            (R - x) * (intervalChiDeriv R hR R n x) ^ 2)) =
        2 * (∫ x in Ioo (-R) R, w x * (deriv (f : ℝ → ℝ) x) ^ 2 *
            (intervalChi R hR (-R) n x + intervalChi R hR R n x) ^ 2) +
          (4 * Mf ^ 2) * ((∫ x in Ioo (-R) R, (x + R) * (intervalChiDeriv R hR (-R) n x) ^ 2) +
            (∫ x in Ioo (-R) R, (R - x) * (intervalChiDeriv R hR R n x) ^ 2)) := by
      have hintLR : IntegrableOn
          (fun x => (x + R) * (intervalChiDeriv R hR (-R) n x) ^ 2 +
            (R - x) * (intervalChiDeriv R hR R n x) ^ 2) (Ioo (-R) R) volume :=
        (hintL.add hintR).congr (ae_of_all _ fun _ => rfl)
      rw [integral_add (hint1.const_mul 2) (hintLR.const_mul (4 * Mf ^ 2)),
        integral_const_mul, integral_const_mul, integral_add hintL hintR]
    rw [hsplit] at hmono
    have hL := intervalChiDeriv_sq_integral_right R hR n
    have hR' := intervalChiDeriv_sq_integral_left R hR n
    have hdiv : CL / ((n : ℝ) + 1) + CR / ((n : ℝ) + 1) = (CL + CR) / ((n : ℝ) + 1) := by ring
    nlinarith [sq_nonneg Mf]
  have hsq_tend := tendsto_interval_weighted_sq_of_L2_diff hR
    (a := fun n x => deriv (intervalCutIn R hR f n : ℝ → ℝ) x)
    (b := fun x => deriv (f : ℝ → ℝ) x)
    (fun n => by
      have hc : Continuous (fun x => w x * (deriv (intervalCutIn R hR f n : ℝ → ℝ) x) ^ 2) := by
        have h1 : Continuous (deriv (intervalCutIn R hR f n : ℝ → ℝ)) :=
          (derivSchwartz1D (intervalCutIn R hR f n)).continuous.congr fun x => derivSchwartz1D_apply _ x
        dsimp only [w]; fun_prop
      exact hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    hint_wdf2
    (fun n => by
      have hc : Continuous (fun x =>
          w x * (deriv (intervalCutIn R hR f n : ℝ → ℝ) x - deriv (f : ℝ → ℝ) x) ^ 2) := by
        have h1 : Continuous (deriv (intervalCutIn R hR f n : ℝ → ℝ)) :=
          (derivSchwartz1D (intervalCutIn R hR f n)).continuous.congr fun x => derivSchwartz1D_apply _ x
        dsimp only [w]; fun_prop
      exact hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    hdiff_tend
  rw [hE_rew f]
  exact (hsq_tend.const_mul Real.pi).congr fun n => (hE_rew (intervalCutIn R hR f n)).symm

private def scaledEtaLeft (R : ℝ) (hR : 0 < R) : ChiralTestFn :=
  let hfun : ℝ → ℝ := fun t => if 0 < t then t * deriv (scaledBumpFn R hR : ℝ → ℝ) t else 0
  have hsub : Function.support hfun ⊆ Icc (R / 8) (R / 4) := by
    intro t ht
    rw [Function.mem_support] at ht
    dsimp only [hfun] at ht
    split_ifs at ht with hpos
    · have h := scaledBumpFn_deriv_supp R hR (right_ne_zero_of_mul ht)
      rw [abs_of_pos hpos] at h
      exact ⟨h.1.le, h.2.le⟩
    · exact (ht rfl).elim
  have hcs : HasCompactSupport hfun :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsub
  have hsm : ContDiff ℝ (⊤ : ℕ∞) hfun := by
    rw [contDiff_iff_contDiffAt]
    intro t
    by_cases ht : 0 < t
    · have hev : hfun =ᶠ[𝓝 t] fun s => s * deriv (scaledBumpFn R hR : ℝ → ℝ) s := by
        filter_upwards [isOpen_Ioi.mem_nhds (show t ∈ Ioi (0 : ℝ) from ht)] with s hs
        exact if_pos (show 0 < s from hs)
      exact (contDiffAt_id.mul ((derivSchwartz1D (scaledBumpFn R hR)).smooth'.contDiffAt.congr_of_eventuallyEq
        (Eventually.of_forall fun s => derivSchwartz1D_apply _ s))).congr_of_eventuallyEq hev
    · have hlt : t < R / 8 := by linarith
      have hev : hfun =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Iio.mem_nhds (show t ∈ Iio (R / 8) from hlt)] with s hs
        dsimp only [hfun]
        split_ifs with hspos
        · have hev1 : (scaledBumpFn R hR : ℝ → ℝ) =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
            filter_upwards [(isOpen_lt continuous_abs (continuous_const (y := R / 8))).mem_nhds
              (show |s| < R / 8 by rw [abs_of_pos hspos]; exact show s < R / 8 from hs)] with u hu
            exact scaledBumpFn_one_of_abs_le R hR hu.le
          rw [hev1.deriv_eq, deriv_const, mul_zero]
        · rfl
      exact contDiffAt_const.congr_of_eventuallyEq hev
  hcs.toSchwartzMap hsm

private def scaledEtaRight (R : ℝ) (hR : 0 < R) : ChiralTestFn :=
  let hfun : ℝ → ℝ := fun t => if t < 0 then t * deriv (scaledBumpFn R hR : ℝ → ℝ) t else 0
  have hsub : Function.support hfun ⊆ Icc (-(R / 4)) (-(R / 8)) := by
    intro t ht
    rw [Function.mem_support] at ht
    dsimp only [hfun] at ht
    split_ifs at ht with hneg
    · have h := scaledBumpFn_deriv_supp R hR (right_ne_zero_of_mul ht)
      rw [abs_of_neg hneg] at h
      exact ⟨by linarith [h.2], by linarith [h.1]⟩
    · exact (ht rfl).elim
  have hcs : HasCompactSupport hfun :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsub
  have hsm : ContDiff ℝ (⊤ : ℕ∞) hfun := by
    rw [contDiff_iff_contDiffAt]
    intro t
    by_cases ht : t < 0
    · have hev : hfun =ᶠ[𝓝 t] fun s => s * deriv (scaledBumpFn R hR : ℝ → ℝ) s := by
        filter_upwards [isOpen_Iio.mem_nhds (show t ∈ Iio (0 : ℝ) from ht)] with s hs
        exact if_pos (show s < 0 from hs)
      exact (contDiffAt_id.mul ((derivSchwartz1D (scaledBumpFn R hR)).smooth'.contDiffAt.congr_of_eventuallyEq
        (Eventually.of_forall fun s => derivSchwartz1D_apply _ s))).congr_of_eventuallyEq hev
    · have hgt : -(R / 8) < t := by linarith
      have hev : hfun =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Ioi.mem_nhds (show t ∈ Ioi (-(R / 8)) from hgt)] with s hs
        dsimp only [hfun]
        split_ifs with hsneg
        · have hev1 : (scaledBumpFn R hR : ℝ → ℝ) =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
            filter_upwards [(isOpen_lt continuous_abs (continuous_const (y := R / 8))).mem_nhds
              (show |s| < R / 8 by rw [abs_of_neg hsneg]; linarith [show -(R / 8) < s from hs])] with u hu
            exact scaledBumpFn_one_of_abs_le R hR hu.le
          rw [hev1.deriv_eq, deriv_const, mul_zero]
        · rfl
      exact contDiffAt_const.congr_of_eventuallyEq hev
  hcs.toSchwartzMap hsm

private theorem scaledEtaLeft_hasCompactSupport (R : ℝ) (hR : 0 < R) :
    HasCompactSupport (scaledEtaLeft R hR : ℝ → ℝ) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := R / 8) (b := R / 4))
    fun t ht => ?_
  rw [Function.mem_support] at ht
  change (if 0 < t then t * deriv (scaledBumpFn R hR : ℝ → ℝ) t else 0) ≠ 0 at ht
  split_ifs at ht with hpos
  · have h := scaledBumpFn_deriv_supp R hR (right_ne_zero_of_mul ht)
    rw [abs_of_pos hpos] at h; exact ⟨h.1.le, h.2.le⟩
  · exact (ht rfl).elim

private theorem scaledEtaRight_hasCompactSupport (R : ℝ) (hR : 0 < R) :
    HasCompactSupport (scaledEtaRight R hR : ℝ → ℝ) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := -(R / 4)) (b := -(R / 8))) fun t ht => ?_
  rw [Function.mem_support] at ht
  change (if t < 0 then t * deriv (scaledBumpFn R hR : ℝ → ℝ) t else 0) ≠ 0 at ht
  split_ifs at ht with hneg
  · have h := scaledBumpFn_deriv_supp R hR (right_ne_zero_of_mul ht)
    rw [abs_of_neg hneg] at h; exact ⟨by linarith [h.2], by linarith [h.1]⟩
  · exact (ht rfl).elim

private theorem intervalCut_betaDeriv_norm_bounded (R : ℝ) (hR : 0 < R) (f : ChiralTestFn) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
      ‖chiralOneParticleMap (betaDerivTestFn R (intervalCutIn R hR f n))‖ ^ 2 ≤ B := by
  obtain ⟨Cη, hCη⟩ := (xMulDerivTestFn (scaledBumpFn R hR)).decay' 0 0
  let Mη : ℝ := max Cη 0
  have hMη : ∀ t : ℝ, |t * deriv (scaledBumpFn R hR : ℝ → ℝ) t| ≤ Mη := fun t => by
    have h := hCη t
    rw [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    change |xMulDerivTestFn (scaledBumpFn R hR) t| ≤ Cη at h
    rw [xMulDerivTestFn_apply] at h
    exact h.trans (le_max_left _ _)
  have hχ'x_le (a : ℝ) (n : ℕ) (x : ℝ) : |(x - a) * intervalChiDeriv R hR a n x| ≤ Mη := by
    unfold intervalChiDeriv
    rw [← mul_assoc, mul_comm (x - a), mul_assoc, Finset.mul_sum, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹)]
    have hsum : |∑ k ∈ Finset.range (n + 1),
        (x - a) * ((2 : ℝ) ^ k * deriv (scaledBumpFn R hR : ℝ → ℝ) ((2 : ℝ) ^ k * (x - a)))| ≤
        ((n : ℝ) + 1) * Mη := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ k ∈ Finset.range (n + 1),
            |(x - a) * ((2 : ℝ) ^ k * deriv (scaledBumpFn R hR : ℝ → ℝ) ((2 : ℝ) ^ k * (x - a)))|
          ≤ ∑ _k ∈ Finset.range (n + 1), Mη := Finset.sum_le_sum fun k _ => by
            have hre : (x - a) * ((2 : ℝ) ^ k * deriv (scaledBumpFn R hR : ℝ → ℝ)
                ((2 : ℝ) ^ k * (x - a))) =
                ((2 : ℝ) ^ k * (x - a)) * deriv (scaledBumpFn R hR : ℝ → ℝ)
                  ((2 : ℝ) ^ k * (x - a)) := by ring
            rw [hre]; exact hMη _
        _ = ((n : ℝ) + 1) * Mη := by simp [Nat.cast_add]
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    calc ((n : ℝ) + 1)⁻¹ * |∑ k ∈ Finset.range (n + 1),
          (x - a) * ((2 : ℝ) ^ k * deriv (scaledBumpFn R hR : ℝ → ℝ) ((2 : ℝ) ^ k * (x - a)))|
        ≤ ((n : ℝ) + 1)⁻¹ * (((n : ℝ) + 1) * Mη) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = Mη := by field_simp [hpos.ne']
  let fL : ChiralTestFn := (1 / 2 : ℝ) • f - (2 * R)⁻¹ • xMulTestFn f
  let fR : ChiralTestFn := (1 / 2 : ℝ) • f + (2 * R)⁻¹ • xMulTestFn f
  have hfL_apply (x : ℝ) : fL x = ((R - x) / (2 * R)) * f x := by
    dsimp only [fL]
    simp only [sub_apply, smul_apply, smul_eq_mul, xMulTestFn_apply]
    field_simp [hR.ne']
  have hfR_apply (x : ℝ) : fR x = ((R + x) / (2 * R)) * f x := by
    dsimp only [fR]
    simp only [add_apply, smul_apply, smul_eq_mul, xMulTestFn_apply]
    field_simp [hR.ne']
  let wnL : ℕ → ChiralTestFn := fun n =>
    dyadicAvg fL (scaledEtaLeft R hR) (scaledEtaLeft_hasCompactSupport R hR) (-R) n
  let wnR : ℕ → ChiralTestFn := fun n =>
    dyadicAvg fR (scaledEtaRight R hR) (scaledEtaRight_hasCompactSupport R hR) R n
  let vn : ℕ → ChiralTestFn := fun n =>
    betaDerivTestFn R (intervalCutIn R hR f n) + wnL n - wnR n
  have hvn_apply (n : ℕ) (x : ℝ) :
      vn n x = if x ∈ Ioo (-R) R then
        betaDerivTestFn R f x * (1 - intervalChi R hR (-R) n x - intervalChi R hR R n x) else 0 := by
    change betaDerivTestFn R (intervalCutIn R hR f n) x + wnL n x - wnR n x = _
    rw [betaDerivTestFn_apply R hR, dyadicAvg_apply, dyadicAvg_apply]
    by_cases hx : x ∈ Ioo (-R) R
    · rw [if_pos hx, intervalCutIn_deriv_Ioo R hR f n hx, betaDerivTestFn_apply R hR]
      have hLsum : ∑ k ∈ Finset.range (n + 1),
            fL x * scaledEtaLeft R hR ((2 : ℝ) ^ k * (x - (-R))) =
          fL x * ((x + R) * ∑ k ∈ Finset.range (n + 1),
            (2 : ℝ) ^ k * deriv (scaledBumpFn R hR : ℝ → ℝ) ((2 : ℝ) ^ k * (x - (-R)))) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        change fL x * (if 0 < (2 : ℝ) ^ k * (x - (-R)) then
          ((2 : ℝ) ^ k * (x - (-R))) * deriv (scaledBumpFn R hR : ℝ → ℝ) ((2 : ℝ) ^ k * (x - (-R)))
          else 0) = _
        rw [if_pos (mul_pos (pow_pos two_pos k) (by linarith [hx.1]))]; ring
      have hRsum : ∑ k ∈ Finset.range (n + 1),
            fR x * scaledEtaRight R hR ((2 : ℝ) ^ k * (x - R)) =
          fR x * ((x - R) * ∑ k ∈ Finset.range (n + 1),
            (2 : ℝ) ^ k * deriv (scaledBumpFn R hR : ℝ → ℝ) ((2 : ℝ) ^ k * (x - R))) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        change fR x * (if (2 : ℝ) ^ k * (x - R) < 0 then
          ((2 : ℝ) ^ k * (x - R)) * deriv (scaledBumpFn R hR : ℝ → ℝ) ((2 : ℝ) ^ k * (x - R))
          else 0) = _
        rw [if_pos (mul_neg_of_pos_of_neg (pow_pos two_pos k) (by linarith [hx.2]))]; ring
      rw [hLsum, hRsum, hfL_apply, hfR_apply]
      unfold intervalChiDeriv
      field_simp [hR.ne']; ring
    · rw [if_neg hx]
      have hnot : x ∉ tsupport (intervalCutIn R hR f n : ℝ → ℝ) :=
        fun hm => hx ((intervalCutIn_supp R hR f n).2 hm)
      have hev : (intervalCutIn R hR f n : ℝ → ℝ) =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
        notMem_tsupport_iff_eventuallyEq.mp hnot
      have hL0 : ∀ k ∈ Finset.range (n + 1),
          fL x * scaledEtaLeft R hR ((2 : ℝ) ^ k * (x - (-R))) = 0 := by
        intro k _
        change fL x * (if 0 < (2 : ℝ) ^ k * (x - (-R)) then
          ((2 : ℝ) ^ k * (x - (-R))) * deriv (scaledBumpFn R hR : ℝ → ℝ) ((2 : ℝ) ^ k * (x - (-R)))
          else 0) = 0
        split_ifs with hpos
        · have hxL : -R < x := by
            have := pos_of_mul_pos_right hpos (pow_nonneg two_pos.le k); linarith
          have hxR : R ≤ x := by by_contra hlt; push Not at hlt; exact hx ⟨hxL, hlt⟩
          have hfar : R / 4 ≤ |(2 : ℝ) ^ k * (x - (-R))| := by
            rw [abs_of_pos hpos]
            have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ one_le_two
            nlinarith
          have hz : deriv (scaledBumpFn R hR : ℝ → ℝ) ((2 : ℝ) ^ k * (x - (-R))) = 0 := by
            by_contra hne; linarith [(scaledBumpFn_deriv_supp R hR hne).2]
          rw [hz, mul_zero, mul_zero]
        · rw [mul_zero]
      have hR0 : ∀ k ∈ Finset.range (n + 1),
          fR x * scaledEtaRight R hR ((2 : ℝ) ^ k * (x - R)) = 0 := by
        intro k _
        change fR x * (if (2 : ℝ) ^ k * (x - R) < 0 then
          ((2 : ℝ) ^ k * (x - R)) * deriv (scaledBumpFn R hR : ℝ → ℝ) ((2 : ℝ) ^ k * (x - R))
          else 0) = 0
        split_ifs with hneg
        · have hxR : x < R := by
            have := neg_of_mul_neg_right hneg (pow_nonneg two_pos.le k); linarith
          have hxL : x ≤ -R := by by_contra hgt; push Not at hgt; exact hx ⟨hgt, hxR⟩
          have hfar : R / 4 ≤ |(2 : ℝ) ^ k * (x - R)| := by
            rw [abs_of_neg hneg]
            have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ one_le_two
            nlinarith
          have hz : deriv (scaledBumpFn R hR : ℝ → ℝ) ((2 : ℝ) ^ k * (x - R)) = 0 := by
            by_contra hne; linarith [(scaledBumpFn_deriv_supp R hR hne).2]
          rw [hz, mul_zero, mul_zero]
        · rw [mul_zero]
      rw [hev.deriv_eq, deriv_const, Finset.sum_eq_zero hL0, Finset.sum_eq_zero hR0]
      ring
  have hchi_sum_le (n : ℕ) (x : ℝ) :
      intervalChi R hR (-R) n x + intervalChi R hR R n x ≤ 1 := by
    by_cases hx : x ≤ 0
    · rw [intervalChi_zero_of_far R hR R n (by rw [abs_of_neg (by linarith)]; linarith), add_zero]
      exact intervalChi_le_one R hR (-R) n x
    · rw [intervalChi_zero_of_far R hR (-R) n (by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; linarith),
        zero_add]
      exact intervalChi_le_one R hR R n x
  have hvn_val_le (n : ℕ) (x : ℝ) : (vn n x) ^ 2 ≤ (betaDerivTestFn R f x) ^ 2 := by
    rw [hvn_apply]
    split_ifs
    · have hnn : 0 ≤ intervalChi R hR (-R) n x + intervalChi R hR R n x :=
        add_nonneg (intervalChi_nonneg R hR (-R) n x) (intervalChi_nonneg R hR R n x)
      have h1 : (1 - intervalChi R hR (-R) n x - intervalChi R hR R n x) ^ 2 ≤ 1 := by
        nlinarith [hchi_sum_le n x]
      rw [mul_pow]; exact mul_le_of_le_one_right (sq_nonneg _) h1
    · rw [zero_pow two_ne_zero]; exact sq_nonneg _
  have hvn_deriv_le (n : ℕ) (x : ℝ) :
      (deriv (vn n : ℝ → ℝ) x) ^ 2 ≤
        2 * (deriv (betaDerivTestFn R f : ℝ → ℝ) x) ^ 2 +
          8 * Mη ^ 2 * (deriv (f : ℝ → ℝ) x) ^ 2 := by
    by_cases hx : x ∈ Ioo (-R) R
    · have hev : (vn n : ℝ → ℝ) =ᶠ[𝓝 x]
          fun t => betaDerivTestFn R f t *
            (1 - intervalChi R hR (-R) n t - intervalChi R hR R n t) := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
        rw [hvn_apply, if_pos ht]
      rw [hev.deriv_eq]
      have h1 : HasDerivAt (betaDerivTestFn R f : ℝ → ℝ)
          (deriv (betaDerivTestFn R f : ℝ → ℝ) x) x := (betaDerivTestFn R f).differentiableAt.hasDerivAt
      have h2 : HasDerivAt (fun t => 1 - intervalChi R hR (-R) n t - intervalChi R hR R n t)
          (-(intervalChiDeriv R hR (-R) n x + intervalChiDeriv R hR R n x)) x :=
        (((hasDerivAt_const x (1 : ℝ)).sub (intervalChi_hasDerivAt R hR (-R) n x)).sub
          (intervalChi_hasDerivAt R hR R n x)).congr_deriv (by ring)
      rw [(h1.fun_mul h2).deriv, betaDerivTestFn_apply R hR]
      have hnn : 0 ≤ intervalChi R hR (-R) n x + intervalChi R hR R n x :=
        add_nonneg (intervalChi_nonneg R hR (-R) n x) (intervalChi_nonneg R hR R n x)
      have h1sq : (1 - intervalChi R hR (-R) n x - intervalChi R hR R n x) ^ 2 ≤ 1 := by
        nlinarith [hchi_sum_le n x]
      have hfac : ((R ^ 2 - x ^ 2) / (2 * R)) *
            (-(intervalChiDeriv R hR (-R) n x + intervalChiDeriv R hR R n x)) =
          -((R - x) / (2 * R)) * ((x - (-R)) * intervalChiDeriv R hR (-R) n x) +
            ((R + x) / (2 * R)) * ((x - R) * intervalChiDeriv R hR R n x) := by
        field_simp [hR.ne']; ring
      have hbound_w : |((R ^ 2 - x ^ 2) / (2 * R)) *
          (-(intervalChiDeriv R hR (-R) n x + intervalChiDeriv R hR R n x))| ≤ 2 * Mη := by
        rw [hfac]
        have hA : |(R - x) / (2 * R)| ≤ 1 := by
          rw [abs_of_pos (div_pos (by linarith [hx.2]) (by positivity)),
            div_le_one (by positivity)]; linarith [hx.1]
        have hB : |(R + x) / (2 * R)| ≤ 1 := by
          rw [abs_of_pos (div_pos (by linarith [hx.1]) (by positivity)),
            div_le_one (by positivity)]; linarith [hx.2]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul (-((R - x) / (2 * R))), abs_neg, abs_mul ((R + x) / (2 * R))]
        have h1' : |(R - x) / (2 * R)| * |(x - (-R)) * intervalChiDeriv R hR (-R) n x| ≤ Mη :=
          (mul_le_of_le_one_left (abs_nonneg _) hA).trans (hχ'x_le (-R) n x)
        have h2' : |(R + x) / (2 * R)| * |(x - R) * intervalChiDeriv R hR R n x| ≤ Mη :=
          (mul_le_of_le_one_left (abs_nonneg _) hB).trans (hχ'x_le R n x)
        linarith
      have h2sq : (((R ^ 2 - x ^ 2) / (2 * R)) *
          (-(intervalChiDeriv R hR (-R) n x + intervalChiDeriv R hR R n x))) ^ 2 ≤ 4 * Mη ^ 2 := by
        rw [← sq_abs]
        have := pow_le_pow_left₀ (abs_nonneg _) hbound_w 2
        linarith
      have hrew : deriv (betaDerivTestFn R f : ℝ → ℝ) x *
            (1 - intervalChi R hR (-R) n x - intervalChi R hR R n x) +
          ((R ^ 2 - x ^ 2) / (2 * R)) * deriv (f : ℝ → ℝ) x *
            -(intervalChiDeriv R hR (-R) n x + intervalChiDeriv R hR R n x) =
          deriv (betaDerivTestFn R f : ℝ → ℝ) x *
            (1 - intervalChi R hR (-R) n x - intervalChi R hR R n x) +
          deriv (f : ℝ → ℝ) x * (((R ^ 2 - x ^ 2) / (2 * R)) *
            -(intervalChiDeriv R hR (-R) n x + intervalChiDeriv R hR R n x)) := by ring
      rw [hrew]
      nlinarith [sq_nonneg (deriv (betaDerivTestFn R f : ℝ → ℝ) x *
          (1 - intervalChi R hR (-R) n x - intervalChi R hR R n x) -
          deriv (f : ℝ → ℝ) x * (((R ^ 2 - x ^ 2) / (2 * R)) *
            -(intervalChiDeriv R hR (-R) n x + intervalChiDeriv R hR R n x))),
        sq_nonneg (deriv (betaDerivTestFn R f : ℝ → ℝ) x), sq_nonneg (deriv (f : ℝ → ℝ) x)]
    · let r : ℝ := (R / 8) * ((2 : ℝ) ^ n)⁻¹
      have hrpos : 0 < r := by positivity
      have hev : (vn n : ℝ → ℝ) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        by_cases hxL : x ≤ -R
        · have hx_lt : x < -R + r := by linarith
          filter_upwards [isOpen_Iio.mem_nhds (show x ∈ Iio (-R + r) from hx_lt)] with t ht
          rw [hvn_apply]
          split_ifs with htI
          · have hL1 : intervalChi R hR (-R) n t = 1 :=
              intervalChi_one_of_near R hR (-R) n (by
                have ht' : t < -R + r := ht
                dsimp only [r] at ht'
                rw [sub_neg_eq_add, abs_of_pos (by linarith [htI.1])]; linarith)
            have hR0 : intervalChi R hR R n t = 0 :=
              intervalChi_zero_of_far R hR R n (by
                have hinv : ((2 : ℝ) ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
                have htr : t < -R + R / 8 := by
                  have : r ≤ R / 8 := mul_le_of_le_one_right (by positivity) hinv
                  linarith [show t < -R + r from ht]
                rw [abs_of_neg (by linarith [htI.2])]; linarith)
            rw [hL1, hR0]; ring
          · rfl
        · push Not at hxL
          have hxR : R ≤ x := by by_contra hlt; push Not at hlt; exact hx ⟨hxL, hlt⟩
          have hx_gt : R - r < x := by linarith
          filter_upwards [isOpen_Ioi.mem_nhds (show x ∈ Ioi (R - r) from hx_gt)] with t ht
          rw [hvn_apply]
          split_ifs with htI
          · have hR1 : intervalChi R hR R n t = 1 :=
              intervalChi_one_of_near R hR R n (by
                have ht' : R - r < t := ht
                dsimp only [r] at ht'
                rw [abs_of_neg (by linarith [htI.2])]; linarith)
            have hL0 : intervalChi R hR (-R) n t = 0 :=
              intervalChi_zero_of_far R hR (-R) n (by
                have hinv : ((2 : ℝ) ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
                have htr : R - R / 8 < t := by
                  have : r ≤ R / 8 := mul_le_of_le_one_right (by positivity) hinv
                  linarith [show R - r < t from ht]
                rw [sub_neg_eq_add, abs_of_pos (by linarith [htI.1])]; linarith)
            rw [hL0, hR1]; ring
          · rfl
      rw [hev.deriv_eq, deriv_const, zero_pow two_ne_zero]; positivity
  let Bv : ℝ := ((∫ x : ℝ, (2 * (deriv (betaDerivTestFn R f : ℝ → ℝ) x) ^ 2 +
      8 * Mη ^ 2 * (deriv (f : ℝ → ℝ) x) ^ 2)) +
      (∫ x : ℝ, (betaDerivTestFn R f x) ^ 2)) / 4
  have hvn_norm_sq (n : ℕ) : ‖chiralOneParticleMap (vn n)‖ ^ 2 ≤ Bv := by
    have h4 := chiralOneParticleMap_norm_sq_le_add (vn n)
    have hint_v2 : Integrable (fun x : ℝ => (vn n x) ^ 2) volume := by
      simpa only [sq] using integrable_schwartz_mul (vn n) (vn n)
    have hint_dv2 : Integrable (fun x : ℝ => (deriv (vn n : ℝ → ℝ) x) ^ 2) volume := by
      simpa only [sq, derivSchwartz1D_apply] using
        integrable_schwartz_mul (derivSchwartz1D (vn n)) (derivSchwartz1D (vn n))
    have hint_bf2 : Integrable (fun x : ℝ => (betaDerivTestFn R f x) ^ 2) volume := by
      simpa only [sq] using integrable_schwartz_mul (betaDerivTestFn R f) (betaDerivTestFn R f)
    have hint_dbf2 : Integrable (fun x : ℝ => (deriv (betaDerivTestFn R f : ℝ → ℝ) x) ^ 2) volume := by
      simpa only [sq, derivSchwartz1D_apply] using
        integrable_schwartz_mul (derivSchwartz1D (betaDerivTestFn R f))
          (derivSchwartz1D (betaDerivTestFn R f))
    have hint_df2 : Integrable (fun x : ℝ => (deriv (f : ℝ → ℝ) x) ^ 2) volume := by
      simpa only [sq, derivSchwartz1D_apply] using
        integrable_schwartz_mul (derivSchwartz1D f) (derivSchwartz1D f)
    have h1 := integral_mono hint_v2 hint_bf2 (hvn_val_le n)
    have h2 : ∫ x : ℝ, (deriv (vn n : ℝ → ℝ) x) ^ 2 ≤
        ∫ x : ℝ, (2 * (deriv (betaDerivTestFn R f : ℝ → ℝ) x) ^ 2 +
          8 * Mη ^ 2 * (deriv (f : ℝ → ℝ) x) ^ 2) :=
      integral_mono hint_dv2 (((hint_dbf2.const_mul 2).add (hint_df2.const_mul (8 * Mη ^ 2))).congr
        (ae_of_all _ fun _ => rfl)) (hvn_deriv_le n)
    dsimp only [Bv]; linarith
  have hwnL_tend : Tendsto (fun n : ℕ => ‖chiralOneParticleMap (wnL n)‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using (tendsto_chiralOneParticleMap_dyadicAvg fL (scaledEtaLeft R hR)
      (scaledEtaLeft_hasCompactSupport R hR) (-R)).norm
  have hwnR_tend : Tendsto (fun n : ℕ => ‖chiralOneParticleMap (wnR n)‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using (tendsto_chiralOneParticleMap_dyadicAvg fR (scaledEtaRight R hR)
      (scaledEtaRight_hasCompactSupport R hR) R).norm
  obtain ⟨MwL, hMwL0, hL_le⟩ := bounded_of_tendsto_real hwnL_tend
  obtain ⟨MwR, hMwR0, hR_le⟩ := bounded_of_tendsto_real hwnR_tend
  refine ⟨3 * max Bv 0 + 3 * MwL ^ 2 + 3 * MwR ^ 2, by positivity, fun n => ?_⟩
  have hgx_eq : betaDerivTestFn R (intervalCutIn R hR f n) = vn n - wnL n + wnR n := by
    dsimp only [vn]; abel
  rw [hgx_eq, chiralOneParticleMap_add, chiralOneParticleMap_sub]
  have htri : ‖chiralOneParticleMap (vn n) - chiralOneParticleMap (wnL n) +
      chiralOneParticleMap (wnR n)‖ ≤
      ‖chiralOneParticleMap (vn n)‖ + ‖chiralOneParticleMap (wnL n)‖ +
        ‖chiralOneParticleMap (wnR n)‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  have hsq : ‖chiralOneParticleMap (vn n) - chiralOneParticleMap (wnL n) +
      chiralOneParticleMap (wnR n)‖ ^ 2 ≤
      3 * ‖chiralOneParticleMap (vn n)‖ ^ 2 + 3 * ‖chiralOneParticleMap (wnL n)‖ ^ 2 +
        3 * ‖chiralOneParticleMap (wnR n)‖ ^ 2 := by
    nlinarith [sq_nonneg (‖chiralOneParticleMap (vn n)‖ - ‖chiralOneParticleMap (wnL n)‖),
      sq_nonneg (‖chiralOneParticleMap (vn n)‖ - ‖chiralOneParticleMap (wnR n)‖),
      sq_nonneg (‖chiralOneParticleMap (wnL n)‖ - ‖chiralOneParticleMap (wnR n)‖),
      norm_nonneg (chiralOneParticleMap (vn n) - chiralOneParticleMap (wnL n) +
        chiralOneParticleMap (wnR n)),
      norm_nonneg (chiralOneParticleMap (vn n)),
      norm_nonneg (chiralOneParticleMap (wnL n)),
      norm_nonneg (chiralOneParticleMap (wnR n))]
  have hv2 : ‖chiralOneParticleMap (vn n)‖ ^ 2 ≤ max Bv 0 :=
    (hvn_norm_sq n).trans (le_max_left _ _)
  have hL2 : ‖chiralOneParticleMap (wnL n)‖ ^ 2 ≤ MwL ^ 2 := by
    have h := hL_le n; rw [abs_of_nonneg (norm_nonneg _)] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hR2 : ‖chiralOneParticleMap (wnR n)‖ ^ 2 ≤ MwR ^ 2 := by
    have h := hR_le n; rw [abs_of_nonneg (norm_nonneg _)] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  linarith

private theorem intervalCut_seq_psi_tendsto (R : ℝ) (hR : 0 < R) (f : ChiralTestFn) :
    Tendsto (fun n => chiralWeylState (intervalCutIn R hR f n + intervalCutOut R hR f n))
      atTop (𝓝 (chiralWeylState f)) := by
  have hv : Tendsto (fun n => chiralOneParticleMap (intervalCutIn R hR f n + intervalCutOut R hR f n))
      atTop (𝓝 (chiralOneParticleMap f)) := by
    have heq : (fun n => chiralOneParticleMap (intervalCutIn R hR f n + intervalCutOut R hR f n)) =
        fun n => chiralOneParticleMap f -
          chiralOneParticleMap (dyadicAvg f (scaledBumpFn R hR)
            (scaledBumpFn_hasCompactSupport R hR) (-R) n) -
          chiralOneParticleMap (dyadicAvg f (scaledBumpFn R hR)
            (scaledBumpFn_hasCompactSupport R hR) R n) := by
      funext n
      rw [intervalCut_add R hR f n]
      unfold intervalCutFn
      rw [chiralOneParticleMap_sub, chiralOneParticleMap_sub]
    rw [heq]
    have hL := tendsto_chiralOneParticleMap_dyadicAvg f (scaledBumpFn R hR)
      (scaledBumpFn_hasCompactSupport R hR) (-R)
    have hR' := tendsto_chiralOneParticleMap_dyadicAvg f (scaledBumpFn R hR)
      (scaledBumpFn_hasCompactSupport R hR) R
    simpa only [sub_zero] using (tendsto_const_nhds.sub hL).sub hR'
  exact segalUnitaryGroup_tendsto_apply hv 1 chiralVacuum

private theorem interval_cut_integral_eq_zero_iff (R : ℝ) (hR : 0 < R) (f : ChiralTestFn) :
    (intervalModularEnergy R f = 0) ↔ ∀ x ∈ Ioo (-R) R, deriv (f : ℝ → ℝ) x = 0 := by
  constructor
  · intro hval0
    unfold intervalModularEnergy at hval0
    have hint0 : ∫ x in Ioo (-R) R, ((R ^ 2 - x ^ 2) / (2 * R)) * chiralEnergyDensity f x = 0 :=
      (mul_eq_zero.mp hval0).resolve_left (by positivity)
    have hcont_df : Continuous (deriv (f : ℝ → ℝ)) :=
      (derivSchwartz1D f).continuous.congr fun x => derivSchwartz1D_apply f x
    have hcont_g : Continuous (fun x => ((R ^ 2 - x ^ 2) / (2 * R)) * chiralEnergyDensity f x) := by
      unfold chiralEnergyDensity; fun_prop
    have hint_g : IntegrableOn (fun x => ((R ^ 2 - x ^ 2) / (2 * R)) * chiralEnergyDensity f x)
        (Ioo (-R) R) volume :=
      hcont_g.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hae0 : (fun x => ((R ^ 2 - x ^ 2) / (2 * R)) * chiralEnergyDensity f x) =ᵐ[
        volume.restrict (Ioo (-R) R)] 0 := by
      rw [← integral_eq_zero_iff_of_nonneg_ae _ hint_g]
      · exact hint0
      · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioo]
        exact Eventually.of_forall fun x hx =>
          mul_nonneg (div_nonneg (by nlinarith [hx.1, hx.2]) (by positivity))
            (chiralEnergyDensity_nonneg f x)
    intro x hx
    have hzero_x : ((R ^ 2 - x ^ 2) / (2 * R)) * chiralEnergyDensity f x = 0 := by
      by_contra hne
      have hpos : 0 < ((R ^ 2 - x ^ 2) / (2 * R)) * chiralEnergyDensity f x :=
        lt_of_le_of_ne (mul_nonneg (div_nonneg (by nlinarith [hx.1, hx.2]) (by positivity))
          (chiralEnergyDensity_nonneg f x)) (Ne.symm hne)
      have hopen : IsOpen ({y : ℝ | 0 < ((R ^ 2 - y ^ 2) / (2 * R)) * chiralEnergyDensity f y} ∩
          Ioo (-R) R) := (isOpen_lt continuous_const hcont_g).inter isOpen_Ioo
      have hmeas_pos : 0 < volume ({y : ℝ | 0 < ((R ^ 2 - y ^ 2) / (2 * R)) *
          chiralEnergyDensity f y} ∩ Ioo (-R) R) := hopen.measure_pos volume ⟨x, hpos, hx⟩
      have hmeas_zero : volume ({y : ℝ | 0 < ((R ^ 2 - y ^ 2) / (2 * R)) *
          chiralEnergyDensity f y} ∩ Ioo (-R) R) = 0 := by
        have hae0' : ∀ᵐ y ∂(volume.restrict (Ioo (-R) R)),
            ((R ^ 2 - y ^ 2) / (2 * R)) * chiralEnergyDensity f y = 0 := hae0
        rw [ae_restrict_iff' measurableSet_Ioo] at hae0'
        refine measure_mono_null (fun y hy => ?_) hae0'
        intro himp; exact hy.1.ne' (himp hy.2)
      exact hmeas_pos.ne' hmeas_zero
    have hwpos : 0 < (R ^ 2 - x ^ 2) / (2 * R) :=
      div_pos (by nlinarith [hx.1, hx.2]) (by positivity)
    have hT0 : chiralEnergyDensity f x = 0 := (mul_eq_zero.mp hzero_x).resolve_left hwpos.ne'
    unfold chiralEnergyDensity at hT0
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hT0).resolve_left (by norm_num))
  · intro hderiv
    unfold intervalModularEnergy
    have hzero : ∀ x ∈ Ioo (-R) R,
        ((R ^ 2 - x ^ 2) / (2 * R)) * chiralEnergyDensity f x = 0 := fun x hx => by
      simp [chiralEnergyDensity, hderiv x hx]
    rw [setIntegral_eq_zero_of_forall_eq_zero hzero, mul_zero]

private theorem intervalCut_seq_tail_bound (R : ℝ) (hR : 0 < R) (f : ChiralTestFn) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ K : ℝ, 1 ≤ K →
      K * |-(inner ℂ (intervalCutRelativeData R hR
            (intervalCutIn R hR f n + intervalCutOut R hR f n)).psi
          ((intervalCutRelativeData R hR
            (intervalCutIn R hR f n + intervalCutOut R hR f n)).D.calculus (clampedLog K)
            (intervalCutRelativeData R hR
              (intervalCutIn R hR f n + intervalCutOut R hR f n)).psi)).re -
          intervalModularEnergy R (intervalCutIn R hR f n)| ≤ C := by
  obtain ⟨B, hB0, hB⟩ := intervalCut_betaDeriv_norm_bounded R hR f
  obtain ⟨ME, hME0, hE_le⟩ := bounded_of_tendsto_real (intervalCutEnergy_tendsto R hR f)
  refine ⟨ME ^ 2 + 4 * Real.pi ^ 2 * B, by positivity, fun n K hK => ?_⟩
  have hprops := interval_split_cut_properties R hR (intervalCutIn R hR f n)
    (intervalCutOut R hR f n) (intervalCutIn_supp R hR f n) (intervalCutOut_tsupport R hR f n)
  let h := cayleyPullbackTestFn R hR (intervalCutIn R hR f n) (intervalCutIn_supp R hR f n)
  have hE_eq : 2 * Real.pi * ∫ y : ℝ, y * chiralEnergyDensity h y =
      intervalModularEnergy R (intervalCutIn R hR f n) := by
    have hsupp : ∫ y : ℝ, y * chiralEnergyDensity h y =
        ∫ y in Ioi (0 : ℝ), y * chiralEnergyDensity h y := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
      have hnot : y ∉ tsupport (h : ℝ → ℝ) :=
        fun hm => hy ((cayleyPullbackTestFn_supp R hR _ _).2 hm)
      have hev : (h : ℝ → ℝ) =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
        notMem_tsupport_iff_eventuallyEq.mp hnot
      simp [chiralEnergyDensity, hev.deriv_eq, deriv_const]
    rw [hsupp, ← interval_energy_eq_halfLine_cayley R hR (intervalCutIn R hR f n)
      (intervalCutIn_supp R hR f n)]
    rfl
  have htb := chiralWeylState_clampedLog_tail_bound h (lt_of_lt_of_le zero_lt_one hK)
  rw [congrArg Complex.re (hprops.1 (clampedLog K)), ← hE_eq]
  refine htb.trans ?_
  rw [hE_eq, xMulDeriv_cayleyPullback_norm_eq R hR (intervalCutIn R hR f n)
    (intervalCutIn_supp R hR f n)]
  have hEn2 : (intervalModularEnergy R (intervalCutIn R hR f n)) ^ 2 ≤ ME ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hE_le n) 2
  exact add_le_add hEn2 (mul_le_mul_of_nonneg_left (hB n) (by positivity))

theorem interval_cut_coherent_arakiRelativeEntropy (R : ℝ) (hR : 0 < R) (f : ChiralTestFn) :
    0 ≤ intervalModularEnergy R f ∧
    arakiRelativeEntropy (intervalCutRelativeData R hR f) =
      ENNReal.ofReal (2 * Real.pi *
        ∫ x in Ioo (-R) R, ((R ^ 2 - x ^ 2) / (2 * R)) * chiralEnergyDensity f x) ∧
    arakiRelativeEntropy (intervalCutRelativeData R hR f) < ⊤ ∧
    (arakiRelativeEntropy (intervalCutRelativeData R hR f) = 0 ↔
      ∀ x ∈ Ioo (-R) R, deriv (f : ℝ → ℝ) x = 0) := by
  have hE_nn (n : ℕ) : 0 ≤ intervalModularEnergy R (intervalCutIn R hR f n) :=
    (interval_coherent_arakiRelativeEntropy R hR (intervalCutIn R hR f n)
      (intervalCutIn_supp R hR f n)).2.1
  have hSn_ent (n : ℕ) :
      arakiRelativeEntropy (intervalCutRelativeData R hR
        (intervalCutIn R hR f n + intervalCutOut R hR f n)) =
        ENNReal.ofReal (intervalModularEnergy R (intervalCutIn R hR f n)) :=
    (interval_split_cut_properties R hR (intervalCutIn R hR f n) (intervalCutOut R hR f n)
      (intervalCutIn_supp R hR f n) (intervalCutOut_tsupport R hR f n)).2
  have hpsi := intervalCut_seq_psi_tendsto R hR f
  have hlsc := arakiRelativeEntropy_le_liminf_seq
    (fun n => intervalCutRelativeData R hR (intervalCutIn R hR f n + intervalCutOut R hR f n))
    (intervalCutRelativeData R hR f) (fun _ => rfl) (fun _ => rfl) hpsi
  have hlim_clamped (K : ℝ) (_ : 0 < K) :=
    relative_modular_calculus_inner_tendsto_seq
      (fun n => intervalCutRelativeData R hR (intervalCutIn R hR f n + intervalCutOut R hR f n))
      (intervalCutRelativeData R hR f) (fun _ => rfl) (fun _ => rfl) hpsi (clampedLog K)
  obtain ⟨hE₀_nn, hent, hlt⟩ := chiral_arakiRelativeEntropy_eq_of_approx_and_second_moment
    (intervalCutRelativeData R hR f)
    (fun n => intervalCutRelativeData R hR (intervalCutIn R hR f n + intervalCutOut R hR f n))
    (fun n => intervalModularEnergy R (intervalCutIn R hR f n))
    (intervalModularEnergy R f)
    hE_nn (intervalCutEnergy_tendsto R hR f) hSn_ent hlsc hlim_clamped
    (intervalCut_seq_tail_bound R hR f)
  refine ⟨hE₀_nn, hent, hlt, ?_⟩
  rw [hent, ENNReal.ofReal_eq_zero]
  exact ⟨fun hle => (interval_cut_integral_eq_zero_iff R hR f).mp (le_antisymm hle hE₀_nn),
    fun hd => le_of_eq ((interval_cut_integral_eq_zero_iff R hR f).mpr hd)⟩

private def translateTestFn (a : ℝ) (f : ChiralTestFn) : ChiralTestFn where
  toFun x := f (x - a)
  smooth' := f.smooth'.comp (contDiff_id.sub contDiff_const)
  decay' := by
    intro k n
    have hbind : ∀ j : ℕ, ∃ Cj : ℝ, 0 ≤ Cj ∧
        ∀ y : ℝ, ‖y‖ ^ j * ‖iteratedFDeriv ℝ n (f : ℝ → ℝ) y‖ ≤ Cj := fun j => by
      obtain ⟨C, hC⟩ := f.decay' j n
      exact ⟨max C 0, le_max_right _ _, fun y => (hC y).trans (le_max_left _ _)⟩
    choose C hCnn hC using hbind
    refine ⟨∑ j ∈ Finset.range (k + 1),
        ((Nat.choose k j : ℝ) * ‖a‖ ^ (k - j)) * C j, fun x => ?_⟩
    have hder : iteratedFDeriv ℝ n (fun t : ℝ => f (t - a)) x =
        iteratedFDeriv ℝ n (f : ℝ → ℝ) (x - a) := by
      simpa only [sub_eq_add_neg] using
        iteratedFDeriv_comp_add_right (f := (f : ℝ → ℝ)) n (-a) x
    rw [hder]
    have hnorm : ‖x‖ ^ k ≤ (‖x - a‖ + ‖a‖) ^ k :=
      pow_le_pow_left₀ (norm_nonneg x) (by
        have h := norm_add_le (x - a) a; simpa only [sub_add_cancel] using h) k
    rw [add_pow] at hnorm
    calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (f : ℝ → ℝ) (x - a)‖
        ≤ (∑ j ∈ Finset.range (k + 1), ‖x - a‖ ^ j * ‖a‖ ^ (k - j) * (Nat.choose k j : ℝ)) *
            ‖iteratedFDeriv ℝ n (f : ℝ → ℝ) (x - a)‖ :=
          mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
      _ = ∑ j ∈ Finset.range (k + 1),
            ((Nat.choose k j : ℝ) * ‖a‖ ^ (k - j)) *
              (‖x - a‖ ^ j * ‖iteratedFDeriv ℝ n (f : ℝ → ℝ) (x - a)‖) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ j ∈ Finset.range (k + 1),
            ((Nat.choose k j : ℝ) * ‖a‖ ^ (k - j)) * C j :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hC j (x - a)) (by positivity)

private theorem translateTestFn_apply (a : ℝ) (f : ChiralTestFn) (x : ℝ) :
    translateTestFn a f x = f (x - a) := rfl

private theorem mobiusReal_translationSL2R (a x : ℝ) :
    mobiusReal (translationSL2R a) x = x + a := by
  unfold mobiusReal translationSL2R
  simp

private theorem chiralMobiusFockEquiv_translation_weylState (a : ℝ) (f : ChiralTestFn) :
    chiralMobiusFockEquiv (translationSL2R a) (chiralWeylState f) =
      chiralWeylState (translateTestFn a f) := by
  have hone : chiralMobiusOneParticle (translationSL2R a) (chiralOneParticleMap f) =
      chiralOneParticleMap (translateTestFn a f) := by
    refine chiralMobiusOneParticle_intertwines (translationSL2R a) f (translateTestFn a f)
      (fun y _ => by unfold translationSL2R; simp) (fun x hx => ?_) (fun y _ => ?_)
    · rw [Function.mem_support, translateTestFn_apply] at hx
      exact ⟨x - a, subset_tsupport _ hx, by rw [mobiusReal_translationSL2R]; ring⟩
    · rw [mobiusReal_translationSL2R, translateTestFn_apply, add_sub_cancel_right]
  have hw (u : ChiralTestFn) : chiralWeylState u =
      Complex.exp (-(‖chiralOneParticleMap u‖ ^ 2 / 2 : ℝ)) •
        expVec (Complex.I • chiralOneParticleMap u) := by
    unfold chiralWeylState chiralWeylUnitary chiralVacuum
    rw [← expVec_zero, segalUnitaryGroup_expVec]
    simp only [Complex.ofReal_one, one_pow, mul_one, inner_zero_right, mul_zero,
      zero_add, add_zero, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_ofNat]
    congr 2; push_cast; ring
  rw [hw f, hw (translateTestFn a f), map_smul]
  change Complex.exp (-(‖chiralOneParticleMap f‖ ^ 2 / 2 : ℝ)) •
      secondQuantization ChiralOneParticleSpace
        (chiralMobiusOneParticle (translationSL2R a)).toLinearIsometry
        (expVec (Complex.I • chiralOneParticleMap f)) = _
  rw [secondQuantization_expVec, map_smul]
  change Complex.exp (-(‖chiralOneParticleMap f‖ ^ 2 / 2 : ℝ)) •
      expVec (Complex.I • chiralMobiusOneParticle (translationSL2R a) (chiralOneParticleMap f)) = _
  rw [hone]
  have hnorm : ‖chiralOneParticleMap (translateTestFn a f)‖ = ‖chiralOneParticleMap f‖ := by
    rw [← hone, (chiralMobiusOneParticle (translationSL2R a)).norm_map]
  rw [hnorm]

private theorem chiralEnergyDensity_translate (a : ℝ) (f : ChiralTestFn) (x : ℝ) :
    chiralEnergyDensity (translateTestFn a f) x = chiralEnergyDensity f (x - a) := by
  unfold chiralEnergyDensity
  have hd : deriv (translateTestFn a f : ℝ → ℝ) x = deriv (f : ℝ → ℝ) (x - a) := by
    change deriv ((f : ℝ → ℝ) ∘ fun t => t - a) x = _
    have h1 : HasDerivAt (fun t : ℝ => t - a) 1 x := (hasDerivAt_id' x).sub_const a
    simpa only [mul_one] using (f.differentiableAt.hasDerivAt.comp x h1).deriv
  rw [hd]

private theorem integrable_chiralEnergyDensity (f : ChiralTestFn) :
    Integrable (chiralEnergyDensity f) volume := by
  have hdf : Integrable (fun x : ℝ => (deriv (f : ℝ → ℝ) x) ^ 2) volume := by
    let df : ChiralTestFn := SchwartzMap.derivCLM ℝ ℝ f
    obtain ⟨C, hC⟩ := df.decay' 2 0
    obtain ⟨C0, hC0⟩ := df.decay' 0 0
    have hcont : Continuous (fun x : ℝ => (deriv (f : ℝ → ℝ) x) ^ 2) :=
      (continuous_pow 2).comp (df.continuous.congr fun x => by
        change (fderiv ℝ (f : ℝ → ℝ) x) 1 = deriv (f : ℝ → ℝ) x; rfl)
    let M : ℝ := (max C 0 + max C0 0) ^ 2
    have hdom : Integrable (fun x : ℝ => M / (1 + x ^ 2)) volume := by
      simpa only [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul M
    refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h0 : |deriv (f : ℝ → ℝ) x| ≤ max C0 0 := by
      have h := hC0 x
      rw [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
      exact h.trans (le_max_left _ _)
    have h2 : x ^ 2 * |deriv (f : ℝ → ℝ) x| ≤ max C 0 := by
      have h := hC x
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs] at h
      exact h.trans (le_max_left _ _)
    have h12 : (1 + x ^ 2) * |deriv (f : ℝ → ℝ) x| ≤ max C 0 + max C0 0 := by linarith
    have hpos : 0 < 1 + x ^ 2 := by positivity
    have hab : |deriv (f : ℝ → ℝ) x| ≤ (max C 0 + max C0 0) / (1 + x ^ 2) :=
      (le_div_iff₀ hpos).mpr (by linarith)
    have hsq : (deriv (f : ℝ → ℝ) x) ^ 2 ≤ ((max C 0 + max C0 0) / (1 + x ^ 2)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hab 2
    have hge1 : 1 ≤ 1 + x ^ 2 := by linarith [sq_nonneg x]
    have hden : (1 + x ^ 2) ≤ (1 + x ^ 2) ^ 2 := by nlinarith
    calc (deriv (f : ℝ → ℝ) x) ^ 2
        ≤ M / (1 + x ^ 2) ^ 2 := by dsimp only [M]; rwa [div_pow] at hsq
      _ ≤ M / (1 + x ^ 2) :=
          div_le_div_of_nonneg_left (sq_nonneg _) hpos hden
  have heq : chiralEnergyDensity f = fun x => (1 / 2 : ℝ) * (deriv (f : ℝ → ℝ) x) ^ 2 := by
    funext x; rfl
  rw [heq]; exact hdf.const_mul (1 / 2)

private theorem integrable_mul_chiralEnergyDensity (f : ChiralTestFn) :
    Integrable (fun x : ℝ => x * chiralEnergyDensity f x) volume := by
  let df : ChiralTestFn := SchwartzMap.derivCLM ℝ ℝ f
  obtain ⟨C3, hC3⟩ := df.decay' 3 0
  obtain ⟨C0, hC0⟩ := df.decay' 0 0
  have hcont_df : Continuous (deriv (f : ℝ → ℝ)) :=
    df.continuous.congr fun x => by
      change (fderiv ℝ (f : ℝ → ℝ) x) 1 = deriv (f : ℝ → ℝ) x; rfl
  have hcont : Continuous (fun x : ℝ => x * chiralEnergyDensity f x) := by
    unfold chiralEnergyDensity; fun_prop
  let M : ℝ := (max C3 0 + max C0 0) ^ 2
  have hdom : Integrable (fun x : ℝ => M / (1 + x ^ 2)) volume := by
    simpa only [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul M
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, chiralEnergyDensity, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg (sq_nonneg (deriv (f : ℝ → ℝ) x))]
  have h0 : |deriv (f : ℝ → ℝ) x| ≤ max C0 0 := by
    have h := hC0 x
    rw [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  have h3 : |x| ^ 3 * |deriv (f : ℝ → ℝ) x| ≤ max C3 0 := by
    have h := hC3 x
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  have hpos : 0 < 1 + x ^ 2 := by positivity
  have hkey : |x| * (1 + x ^ 2) ≤ 2 * (1 + |x| ^ 3) := by
    have hsq : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    have hle1 : |x| ≤ 1 + |x| ^ 3 := by
      rcases le_or_gt |x| 1 with h | h
      · linarith [pow_nonneg (abs_nonneg x) 3]
      · nlinarith [sq_nonneg |x|]
    rw [hsq]; linarith
  have hbound : |x| * (1 + x ^ 2) * |deriv (f : ℝ → ℝ) x| ≤ 2 * (max C3 0 + max C0 0) := by
    calc |x| * (1 + x ^ 2) * |deriv (f : ℝ → ℝ) x|
        ≤ 2 * (1 + |x| ^ 3) * |deriv (f : ℝ → ℝ) x| :=
          mul_le_mul_of_nonneg_right hkey (abs_nonneg _)
      _ = 2 * (|deriv (f : ℝ → ℝ) x| + |x| ^ 3 * |deriv (f : ℝ → ℝ) x|) := by ring
      _ ≤ 2 * (max C0 0 + max C3 0) := mul_le_mul_of_nonneg_left (add_le_add h0 h3) (by positivity)
      _ = 2 * (max C3 0 + max C0 0) := by ring
  have hprod : (|x| * |deriv (f : ℝ → ℝ) x|) * |deriv (f : ℝ → ℝ) x| ≤ 2 * (M / (1 + x ^ 2)) := by
    have h1 : |x| * |deriv (f : ℝ → ℝ) x| ≤ 2 * (max C3 0 + max C0 0) / (1 + x ^ 2) :=
      (le_div_iff₀ hpos).mpr (by linarith)
    have h2 : |deriv (f : ℝ → ℝ) x| ≤ max C3 0 + max C0 0 := by linarith [le_max_right C3 0]
    calc (|x| * |deriv (f : ℝ → ℝ) x|) * |deriv (f : ℝ → ℝ) x|
        ≤ (2 * (max C3 0 + max C0 0) / (1 + x ^ 2)) * (max C3 0 + max C0 0) :=
          mul_le_mul h1 h2 (abs_nonneg _) (div_nonneg (by positivity) hpos.le)
      _ = 2 * (M / (1 + x ^ 2)) := by dsimp only [M]; ring
  have hrew : |x| * ((1 / 2 : ℝ) * deriv (f : ℝ → ℝ) x ^ 2) =
      (1 / 2 : ℝ) * ((|x| * |deriv (f : ℝ → ℝ) x|) * |deriv (f : ℝ → ℝ) x|) := by
    rw [← sq_abs (deriv (f : ℝ → ℝ) x)]; ring
  rw [hrew]
  linarith [div_nonneg (sq_nonneg (max C3 0 + max C0 0)) hpos.le]

private theorem gaussian_iteratedDeriv_poly (n : ℕ) :
    ∃ c : ℕ → ℝ, ∀ x : ℝ,
      iteratedDeriv n (fun t : ℝ => Real.exp (-(t ^ 2))) x =
        (∑ j ∈ Finset.range (n + 1), c j * x ^ j) * Real.exp (-(x ^ 2)) := by
  induction n with
  | zero =>
    refine ⟨fun _ => 1, fun x => ?_⟩
    simp [iteratedDeriv_zero]
  | succ m ih =>
    obtain ⟨c, hc⟩ := ih
    let d : ℕ → ℝ := fun j =>
      (if j + 1 < m + 1 then ((j + 1 : ℕ) : ℝ) * c (j + 1) else 0) +
      (if 0 < j ∧ j - 1 < m + 1 then -2 * c (j - 1) else 0)
    refine ⟨d, fun x => ?_⟩
    rw [iteratedDeriv_succ, show iteratedDeriv m (fun t : ℝ => Real.exp (-(t ^ 2))) =
      fun t => (∑ j ∈ Finset.range (m + 1), c j * t ^ j) * Real.exp (-(t ^ 2)) from funext hc]
    have hpoly : HasDerivAt (fun t : ℝ => ∑ j ∈ Finset.range (m + 1), c j * t ^ j)
        (∑ j ∈ Finset.range (m + 1), c j * ((j : ℝ) * x ^ (j - 1))) x := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      have hp : HasDerivAt (fun t : ℝ => t ^ j) ((j : ℝ) * x ^ (j - 1)) x := by
        simpa only [mul_one] using hasDerivAt_pow j x
      exact hp.const_mul (c j)
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (-(t ^ 2)))
        ((-2 * x) * Real.exp (-(x ^ 2))) x := by
      have hsq : HasDerivAt (fun t : ℝ => -(t ^ 2)) (-2 * x) x := by
        have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
          simpa using hasDerivAt_pow 2 x
        exact h1.neg.congr_deriv (by ring)
      exact (hsq.exp).congr_deriv (by ring)
    rw [(hpoly.fun_mul hexp).deriv]
    have hfact : (∑ j ∈ Finset.range (m + 1), c j * ((j : ℝ) * x ^ (j - 1))) *
          Real.exp (-(x ^ 2)) +
        (∑ j ∈ Finset.range (m + 1), c j * x ^ j) * ((-2 * x) * Real.exp (-(x ^ 2))) =
        ((∑ j ∈ Finset.range (m + 1), c j * ((j : ℝ) * x ^ (j - 1))) +
          ∑ j ∈ Finset.range (m + 1), (-2 * c j) * x ^ (j + 1)) * Real.exp (-(x ^ 2)) := by
      rw [add_mul, ← mul_assoc _ (-2 * x)]
      congr 1
      rw [Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by rw [pow_succ]; ring
    rw [hfact]
    congr 1
    have h1 : ∑ j ∈ Finset.range (m + 1), c j * ((j : ℝ) * x ^ (j - 1)) =
        ∑ j ∈ Finset.range (m + 2),
          (if j + 1 < m + 1 then ((j + 1 : ℕ) : ℝ) * c (j + 1) else 0) * x ^ j := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [Nat.lt_irrefl, ite_false, zero_mul, add_zero,
        show ¬ (m + 1 + 1 < m + 1) by omega]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjlt : j + 1 < m + 1 := Nat.succ_lt_succ (Finset.mem_range.mp hj)
      rw [if_pos hjlt, Nat.add_sub_cancel]; ring
    have h2 : ∑ j ∈ Finset.range (m + 1), (-2 * c j) * x ^ (j + 1) =
        ∑ j ∈ Finset.range (m + 2),
          (if 0 < j ∧ j - 1 < m + 1 then -2 * c (j - 1) else 0) * x ^ j := by
      symm
      rw [Finset.sum_range_succ', if_neg (by omega), zero_mul, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjlt : j < m + 1 := Finset.mem_range.mp hj
      rw [if_pos ⟨Nat.succ_pos j, by simpa using hjlt⟩, Nat.add_sub_cancel]
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by dsimp only [d]; ring

private theorem tendsto_pow_abs_mul_exp_neg_mul_sq (a : ℝ) (ha : 0 < a) (k : ℕ) :
    Tendsto (fun x : ℝ => |x| ^ k * Real.exp (-(a * x ^ 2))) (cocompact ℝ) (𝓝 0) := by
  have hbound : ∀ x : ℝ, 1 ≤ |x| →
      |x| ^ k * Real.exp (-(a * x ^ 2)) ≤ ((Nat.factorial (k + 1) : ℝ) / a ^ (k + 1)) / |x| := by
    intro x hx
    have hxpos : 0 < |x| := lt_of_lt_of_le zero_lt_one hx
    have hu : 0 ≤ a * x ^ 2 := by positivity
    have hexp_ge : (a * x ^ 2) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) ≤ Real.exp (a * x ^ 2) :=
      Real.pow_div_factorial_le_exp (a * x ^ 2) hu (k + 1)
    have hpow_ge : |x| ^ (k + 1) ≤ (x ^ 2) ^ (k + 1) := by
      have h1 : |x| ≤ x ^ 2 := by rw [← sq_abs x]; nlinarith
      exact pow_le_pow_left₀ hxpos.le h1 (k + 1)
    have hfac_pos : (0 : ℝ) < (Nat.factorial (k + 1) : ℝ) := by positivity
    have hden_pos : 0 < a ^ (k + 1) * |x| ^ (k + 1) := by positivity
    have h1 : Real.exp (-(a * x ^ 2)) ≤
        (Nat.factorial (k + 1) : ℝ) / (a ^ (k + 1) * |x| ^ (k + 1)) := by
      rw [Real.exp_neg, le_div_iff₀ hden_pos, mul_comm, ← div_eq_mul_inv,
        div_le_iff₀ (Real.exp_pos _)]
      have h2 : a ^ (k + 1) * |x| ^ (k + 1) ≤ (a * x ^ 2) ^ (k + 1) := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left hpow_ge (by positivity)
      have h3 : (a * x ^ 2) ^ (k + 1) ≤ (Nat.factorial (k + 1) : ℝ) * Real.exp (a * x ^ 2) := by
        rw [mul_comm (Nat.factorial (k + 1) : ℝ)]; exact (div_le_iff₀ hfac_pos).mp hexp_ge
      linarith
    calc |x| ^ k * Real.exp (-(a * x ^ 2))
        ≤ |x| ^ k * ((Nat.factorial (k + 1) : ℝ) / (a ^ (k + 1) * |x| ^ (k + 1))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((Nat.factorial (k + 1) : ℝ) / a ^ (k + 1)) / |x| := by
          rw [pow_succ |x| k]; field_simp [hxpos.ne', ha.ne']
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C : ℝ := (Nat.factorial (k + 1) : ℝ) / a ^ (k + 1)
  let R : ℝ := max 1 (C / ε + 1)
  rw [Filter.Eventually, Filter.mem_cocompact]
  refine ⟨Metric.closedBall (0 : ℝ) R, isCompact_closedBall 0 R, fun x hx => ?_⟩
  simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hx
  have hx1 : 1 ≤ |x| := (le_max_left 1 _).trans hx.le
  have hxC : C / ε < |x| := lt_of_le_of_lt (by linarith [le_max_right (1 : ℝ) (C / ε + 1)]) hx
  have hxpos : 0 < |x| := lt_of_lt_of_le zero_lt_one hx1
  have hle := hbound x hx1
  have hlt : C / |x| < ε := by
    rw [div_lt_iff₀ hxpos]
    have h1 := (div_lt_iff₀ hε).mp hxC
    linarith
  simp only [Set.mem_setOf_eq, Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg x) k) (Real.exp_pos _).le)]
  exact lt_of_le_of_lt hle hlt

private def gaussianTestFn : ChiralTestFn where
  toFun x := Real.exp (-(x ^ 2))
  smooth' := (contDiff_id.pow 2).neg.exp
  decay' k n := by
    obtain ⟨c, hc⟩ := gaussian_iteratedDeriv_poly n
    have hterm (j : ℕ) : ∃ M : ℝ, 0 ≤ M ∧
        ∀ x : ℝ, |x| ^ (k + j) * Real.exp (-(x ^ 2)) ≤ M := by
      have ht : Tendsto (fun x : ℝ => |x| ^ (k + j) * Real.exp (-(x ^ 2)))
          (cocompact ℝ) (𝓝 0) :=
        (tendsto_pow_abs_mul_exp_neg_mul_sq 1 one_pos (k + j)).congr fun x => by rw [one_mul]
      have hev : ∀ᶠ x in cocompact ℝ,
          |x| ^ (k + j) * Real.exp (-(x ^ 2)) ∈ Metric.closedBall (0 : ℝ) 1 :=
        ht (Metric.closedBall_mem_nhds 0 one_pos)
      obtain ⟨K, hK, hsub⟩ := Filter.mem_cocompact.mp hev
      have hcont : Continuous (fun x : ℝ => |x| ^ (k + j) * Real.exp (-(x ^ 2))) := by fun_prop
      obtain ⟨M0, hM0⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
      refine ⟨max M0 1, le_trans zero_le_one (le_max_right _ _), fun x => ?_⟩
      have hnn : 0 ≤ |x| ^ (k + j) * Real.exp (-(x ^ 2)) := by positivity
      by_cases hx : x ∈ K
      · have hb := hM0 x hx
        rw [Real.norm_of_nonneg hnn] at hb
        exact hb.trans (le_max_left _ _)
      · have hb := hsub hx
        simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right,
          Real.norm_of_nonneg hnn] at hb
        exact hb.trans (le_max_right _ _)
    choose M hMnn hM using hterm
    refine ⟨∑ j ∈ Finset.range (n + 1), |c j| * M j, fun x => ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hc x, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |x| ^ k * (|∑ j ∈ Finset.range (n + 1), c j * x ^ j| * Real.exp (-(x ^ 2)))
        ≤ |x| ^ k * ((∑ j ∈ Finset.range (n + 1), |c j * x ^ j|) * Real.exp (-(x ^ 2))) := by
          gcongr
          exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ Finset.range (n + 1), |c j| * (|x| ^ (k + j) * Real.exp (-(x ^ 2))) := by
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [abs_mul, abs_pow, pow_add]; ring
      _ ≤ ∑ j ∈ Finset.range (n + 1), |c j| * M j :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hM j x) (abs_nonneg _)

private theorem gaussianTestFn_apply (x : ℝ) : gaussianTestFn x = Real.exp (-(x ^ 2)) := rfl

private theorem gaussianTestFn_deriv (x : ℝ) :
    deriv (gaussianTestFn : ℝ → ℝ) x = -2 * x * Real.exp (-(x ^ 2)) := by
  have hsq : HasDerivAt (fun t : ℝ => -(t ^ 2)) (-2 * x) x := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    exact h1.neg.congr_deriv (by ring)
  exact ((hsq.exp).congr_deriv (by ring)).deriv

private theorem exp_neg_le_quad {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  let g : ℝ → ℝ := fun t => 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hder : ∀ t ∈ Ici (0 : ℝ), HasDerivAt g (-1 + t + Real.exp (-t)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => 1 - s + s ^ 2 / 2) (-1 + t) t := by
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
        exact (hp.div_const 2).congr_deriv (by ring)
      exact (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).add hsq).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t :=
      ((hasDerivAt_neg t).exp).congr_deriv (by ring)
    exact (h1.sub h2).congr_deriv (by ring)
  have hmono : MonotoneOn g (Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · dsimp only [g]; fun_prop
    · intro t ht; exact (hder t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hder t (interior_subset ht)).deriv]
      linarith [Real.add_one_le_exp (-t)]
  have h0 : g 0 ≤ g u := hmono (Set.mem_Ici.mpr le_rfl) hu hu
  dsimp only [g] at h0
  simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    add_zero, neg_zero, Real.exp_zero, sub_self] at h0
  linarith

theorem boundedInterval_cut_coherent_arakiRelativeEntropy (a b : ℝ) (hab : a < b)
    (f : ChiralTestFn) :
    0 ≤ boundedIntervalModularEnergy a b f ∧
    arakiRelativeEntropy (boundedIntervalCutRelativeData a b hab f) =
      ENNReal.ofReal (2 * Real.pi *
        ∫ x in Ioo a b, ((b - x) * (x - a) / (b - a)) * chiralEnergyDensity f x) ∧
    arakiRelativeEntropy (boundedIntervalCutRelativeData a b hab f) < ⊤ ∧
    (arakiRelativeEntropy (boundedIntervalCutRelativeData a b hab f) = 0 ↔
      ∀ x ∈ Ioo a b, deriv (f : ℝ → ℝ) x = 0) := by
  let c : ℝ := (a + b) / 2
  let R : ℝ := (b - a) / 2
  have hR : 0 < R := by dsimp only [R]; linarith
  let g : ChiralTestFn := translateTestFn (-c) f
  have hfg : translateTestFn c g = f := by
    ext x; simp [g, translateTestFn_apply]
  let U : ChiralFockSpace ≃ₗᵢ[ℂ] ChiralFockSpace := chiralMobiusFockEquiv (translationSL2R c)
  have hM : conjVonNeumannAlgebra U (chiralRegionVN (Ioo (-R) R)) = chiralRegionVN (Ioo a b) := by
    have hcov := chiralRegionVN_mobius_covariance (translationSL2R c) (Ioo (-R) R)
      (fun _ _ => by unfold translationSL2R; simp)
    have himg : mobiusReal (translationSL2R c) '' Ioo (-R) R = Ioo a b := by
      ext x
      simp only [Set.mem_image, Set.mem_Ioo, mobiusReal_translationSL2R]
      refine ⟨fun ⟨y, ⟨h1, h2⟩, heq⟩ => ⟨by dsimp only [c, R] at *; linarith,
        by dsimp only [c, R] at *; linarith⟩, fun ⟨h1, h2⟩ => ⟨x - c, ⟨?_, ?_⟩, by ring⟩⟩
      · dsimp only [c, R]; linarith
      · dsimp only [c, R]; linarith
    rwa [himg] at hcov
  have hphi : U chiralVacuum = chiralVacuum :=
    secondQuantization_vacuum (h := ChiralOneParticleSpace) _
  have hpsi : U (chiralWeylState g) = chiralWeylState f := by
    rw [chiralMobiusFockEquiv_translation_weylState, hfg]
  have hsame : arakiRelativeEntropy (boundedIntervalCutRelativeData a b hab f) =
      arakiRelativeEntropy (intervalCutRelativeData R hR g) := by
    rw [← arakiRelativeEntropy_conjRelativeData U (intervalCutRelativeData R hR g)]
    exact arakiRelativeEntropy_eq_of_same_data hM.symm hphi.symm hpsi.symm
  have hmod_eq : boundedIntervalModularEnergy a b f = intervalModularEnergy R g := by
    unfold boundedIntervalModularEnergy intervalModularEnergy
    congr 1
    have hcomp := MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure ℝ))
      (fun x : ℝ => (Ioo a b).indicator
        (fun t => ((b - t) * (t - a) / (b - a)) * chiralEnergyDensity f t) x) c
    rw [← integral_indicator measurableSet_Ioo, ← hcomp, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    by_cases hy : y ∈ Ioo (-R) R
    · have hyc : y + c ∈ Ioo a b := by
        simp only [Set.mem_Ioo] at hy ⊢; dsimp only [c, R] at *; constructor <;> linarith
      rw [Set.indicator_of_mem hyc, Set.indicator_of_mem hy]
      have hdg : chiralEnergyDensity g y = chiralEnergyDensity f (y + c) := by
        dsimp only [g]; rw [chiralEnergyDensity_translate, sub_neg_eq_add]
      rw [hdg]
      have hw : (b - (y + c)) * (y + c - a) / (b - a) = (R ^ 2 - y ^ 2) / (2 * R) := by
        dsimp only [c, R]
        have hba : b - a ≠ 0 := by linarith
        field_simp [hba]; ring
      rw [hw]
    · have hyc : y + c ∉ Ioo a b := by
        intro hmem; apply hy
        simp only [Set.mem_Ioo] at hmem ⊢; dsimp only [c, R] at *; constructor <;> linarith
      rw [Set.indicator_of_notMem hyc, Set.indicator_of_notMem hy]
  obtain ⟨hnn0, hent0, hlt0, hzero0⟩ := interval_cut_coherent_arakiRelativeEntropy R hR g
  have hent : arakiRelativeEntropy (boundedIntervalCutRelativeData a b hab f) =
      ENNReal.ofReal (boundedIntervalModularEnergy a b f) := by
    rw [hsame, hent0, hmod_eq]; rfl
  refine ⟨hmod_eq.symm ▸ hnn0, hent, hent.symm ▸ ENNReal.ofReal_lt_top, ?_⟩
  rw [hsame, hzero0]
  constructor
  · intro h x hx
    have hy : x - c ∈ Ioo (-R) R := by
      simp only [Set.mem_Ioo] at hx ⊢; dsimp only [c, R]; constructor <;> linarith
    have hg := h (x - c) hy
    have hd : deriv (g : ℝ → ℝ) (x - c) = deriv (f : ℝ → ℝ) x := by
      dsimp only [g]
      change deriv ((f : ℝ → ℝ) ∘ fun t => t - (-c)) (x - c) = _
      have h1 : HasDerivAt (fun t : ℝ => t - (-c)) 1 (x - c) :=
        (hasDerivAt_id' (x - c)).sub_const (-c)
      simpa only [sub_neg_eq_add, sub_add_cancel, mul_one] using
        (f.differentiableAt.hasDerivAt.comp (x - c) h1).deriv
    rwa [hd] at hg
  · intro h y hy
    have hx : y + c ∈ Ioo a b := by
      simp only [Set.mem_Ioo] at hy ⊢; dsimp only [c, R] at *; constructor <;> linarith
    have hd : deriv (g : ℝ → ℝ) y = deriv (f : ℝ → ℝ) (y + c) := by
      dsimp only [g]
      change deriv ((f : ℝ → ℝ) ∘ fun t => t - (-c)) y = _
      have h1 : HasDerivAt (fun t : ℝ => t - (-c)) 1 y := (hasDerivAt_id' y).sub_const (-c)
      simpa only [sub_neg_eq_add, mul_one] using (f.differentiableAt.hasDerivAt.comp y h1).deriv
    rw [hd]; exact h (y + c) hx

private theorem intervalPair_seq_tail_bound (R : ℝ) (hR : 0 < R) (f g : ChiralTestFn) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ K : ℝ, 1 ≤ K →
      K * |-(inner ℂ (intervalPairRelativeData R hR
            (intervalCutIn R hR f n + intervalCutOut R hR f n)
            (intervalCutIn R hR g n + intervalCutOut R hR g n)).psi
          ((intervalPairRelativeData R hR
            (intervalCutIn R hR f n + intervalCutOut R hR f n)
            (intervalCutIn R hR g n + intervalCutOut R hR g n)).D.calculus (clampedLog K)
            (intervalPairRelativeData R hR
              (intervalCutIn R hR f n + intervalCutOut R hR f n)
              (intervalCutIn R hR g n + intervalCutOut R hR g n)).psi)).re -
          intervalModularEnergy R (intervalCutIn R hR (f - g) n)| ≤ C := by
  obtain ⟨B, hB0, hB⟩ := intervalCut_betaDeriv_norm_bounded R hR (f - g)
  obtain ⟨ME, hME0, hE_le⟩ := bounded_of_tendsto_real (intervalCutEnergy_tendsto R hR (f - g))
  refine ⟨ME ^ 2 + 4 * Real.pi ^ 2 * B, by positivity, fun n K hK => ?_⟩
  have hprops := interval_pair_split_properties R hR
    (intervalCutIn R hR f n) (intervalCutOut R hR f n)
    (intervalCutIn R hR g n) (intervalCutOut R hR g n)
    (intervalCutIn_supp R hR f n) (intervalCutOut_tsupport R hR f n)
    (intervalCutIn_supp R hR g n) (intervalCutOut_tsupport R hR g n)
  have hlin := (intervalCut_sub_linear R hR f g n).1
  let dIn := intervalCutIn R hR f n - intervalCutIn R hR g n
  have hdIn : HasCompactSupport (dIn : ℝ → ℝ) ∧ tsupport (dIn : ℝ → ℝ) ⊆ Ioo (-R) R :=
    ⟨(intervalCutIn_supp R hR f n).1.sub (intervalCutIn_supp R hR g n).1,
      (tsupport_sub (f := (intervalCutIn R hR f n : ℝ → ℝ))
        (g := (intervalCutIn R hR g n : ℝ → ℝ))).trans
        (Set.union_subset (intervalCutIn_supp R hR f n).2 (intervalCutIn_supp R hR g n).2)⟩
  let h := cayleyPullbackTestFn R hR dIn hdIn
  have hE_eq : 2 * Real.pi * ∫ y : ℝ, y * chiralEnergyDensity h y =
      intervalModularEnergy R (intervalCutIn R hR (f - g) n) := by
    have hsupp : ∫ y : ℝ, y * chiralEnergyDensity h y =
        ∫ y in Ioi (0 : ℝ), y * chiralEnergyDensity h y := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
      have hnot : y ∉ tsupport (h : ℝ → ℝ) :=
        fun hm => hy ((cayleyPullbackTestFn_supp R hR _ _).2 hm)
      have hev : (h : ℝ → ℝ) =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
        notMem_tsupport_iff_eventuallyEq.mp hnot
      simp [chiralEnergyDensity, hev.deriv_eq, deriv_const]
    rw [hsupp, ← interval_energy_eq_halfLine_cayley R hR dIn hdIn]
    change intervalModularEnergy R dIn = _
    dsimp only [dIn]; rw [hlin]
  have htb := chiralWeylState_clampedLog_tail_bound h (lt_of_lt_of_le zero_lt_one hK)
  rw [congrArg Complex.re (hprops.1 (clampedLog K)), ← hE_eq]
  refine htb.trans ?_
  rw [hE_eq, xMulDeriv_cayleyPullback_norm_eq R hR dIn hdIn]
  dsimp only [dIn]; rw [hlin]
  have hEn2 : (intervalModularEnergy R (intervalCutIn R hR (f - g) n)) ^ 2 ≤ ME ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hE_le n) 2
  exact add_le_add hEn2 (mul_le_mul_of_nonneg_left (hB n) (by positivity))

theorem interval_coherent_pair_arakiRelativeEntropy (R : ℝ) (hR : 0 < R)
    (f g : ChiralTestFn) :
    arakiRelativeEntropy (intervalPairRelativeData R hR f g) =
      ENNReal.ofReal (intervalModularEnergy R (f - g)) ∧
    arakiRelativeEntropy (intervalPairRelativeData R hR f g) =
      arakiRelativeEntropy (intervalPairRelativeData R hR g f) ∧
    arakiRelativeEntropy (intervalPairRelativeData R hR f g) < ⊤ := by
  have hpair_eq (u v : ChiralTestFn) :
      arakiRelativeEntropy (intervalPairRelativeData R hR u v) =
        ENNReal.ofReal (intervalModularEnergy R (u - v)) ∧
      arakiRelativeEntropy (intervalPairRelativeData R hR u v) < ⊤ := by
    have hE_nn (n : ℕ) : 0 ≤ intervalModularEnergy R (intervalCutIn R hR (u - v) n) :=
      (interval_coherent_arakiRelativeEntropy R hR (intervalCutIn R hR (u - v) n)
        (intervalCutIn_supp R hR (u - v) n)).2.1
    have hSn_ent (n : ℕ) :
        arakiRelativeEntropy (intervalPairRelativeData R hR
          (intervalCutIn R hR u n + intervalCutOut R hR u n)
          (intervalCutIn R hR v n + intervalCutOut R hR v n)) =
          ENNReal.ofReal (intervalModularEnergy R (intervalCutIn R hR (u - v) n)) := by
      rw [(interval_pair_split_properties R hR
        (intervalCutIn R hR u n) (intervalCutOut R hR u n)
        (intervalCutIn R hR v n) (intervalCutOut R hR v n)
        (intervalCutIn_supp R hR u n) (intervalCutOut_tsupport R hR u n)
        (intervalCutIn_supp R hR v n) (intervalCutOut_tsupport R hR v n)).2,
        (intervalCut_sub_linear R hR u v n).1]
    have hphi := intervalCut_seq_psi_tendsto R hR v
    have hpsi := intervalCut_seq_psi_tendsto R hR u
    have hlsc := arakiRelativeEntropy_le_liminf
      (fun n => intervalPairRelativeData R hR
        (intervalCutIn R hR u n + intervalCutOut R hR u n)
        (intervalCutIn R hR v n + intervalCutOut R hR v n))
      (intervalPairRelativeData R hR u v) (fun _ => rfl) hphi hpsi
    have hlim_clamped (K : ℝ) (_ : 0 < K) :=
      relative_modular_calculus_inner_tendsto
        (fun n => intervalPairRelativeData R hR
          (intervalCutIn R hR u n + intervalCutOut R hR u n)
          (intervalCutIn R hR v n + intervalCutOut R hR v n))
        (intervalPairRelativeData R hR u v) (fun _ => rfl) hphi hpsi (clampedLog K)
    obtain ⟨_, hent, hlt⟩ := chiral_arakiRelativeEntropy_eq_of_approx_and_second_moment
      (intervalPairRelativeData R hR u v)
      (fun n => intervalPairRelativeData R hR
        (intervalCutIn R hR u n + intervalCutOut R hR u n)
        (intervalCutIn R hR v n + intervalCutOut R hR v n))
      (fun n => intervalModularEnergy R (intervalCutIn R hR (u - v) n))
      (intervalModularEnergy R (u - v))
      hE_nn (intervalCutEnergy_tendsto R hR (u - v)) hSn_ent hlsc hlim_clamped
      (intervalPair_seq_tail_bound R hR u v)
    exact ⟨hent, hlt⟩
  obtain ⟨hfg, hlt⟩ := hpair_eq f g
  obtain ⟨hgf, _⟩ := hpair_eq g f
  have hsymm : intervalModularEnergy R (f - g) = intervalModularEnergy R (g - f) := by
    unfold intervalModularEnergy chiralEnergyDensity
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ => ?_
    have hneg : f - g = -(g - f) := by abel
    have hd : deriv ((f - g : ChiralTestFn) : ℝ → ℝ) x =
        -deriv ((g - f : ChiralTestFn) : ℝ → ℝ) x := by
      rw [hneg]
      change deriv (fun t => -(g - f) t) x = _
      exact ((g - f).differentiableAt.hasDerivAt.neg).deriv
    rw [hd, neg_sq]
  exact ⟨hfg, by rw [hfg, hgf, hsymm], hlt⟩

theorem interval_coherent_exterior_support_arakiRelativeEntropy_zero (R : ℝ) (hR : 0 < R)
    (f : ChiralTestFn) (hext : ∀ x ∈ Ioo (-R) R, f x = 0) :
    arakiRelativeEntropy (intervalCutRelativeData R hR f) = 0 ∧
    intervalModularEnergy R f = 0 := by
  have hd0 : ∀ x ∈ Ioo (-R) R, deriv (f : ℝ → ℝ) x = 0 := by
    intro x hx
    have hev : (f : ℝ → ℝ) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
      exact hext t ht
    rw [hev.deriv_eq, deriv_const]
  refine ⟨(interval_cut_coherent_arakiRelativeEntropy R hR f).2.2.2.mpr hd0, ?_⟩
  unfold intervalModularEnergy
  have hzero : ∫ x in Ioo (-R) R, ((R ^ 2 - x ^ 2) / (2 * R)) * chiralEnergyDensity f x =
      ∫ _ in Ioo (-R) R, (0 : ℝ) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    simp [chiralEnergyDensity, hd0 x hx]
  rw [hzero, integral_zero, mul_zero]

theorem interval_coherent_arakiRelativeEntropy_mono {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₁₂ : R₁ ≤ R₂)
    (f : ChiralTestFn) :
    arakiRelativeEntropy (intervalCutRelativeData R₁ hR₁ f) ≤
      arakiRelativeEntropy (intervalCutRelativeData R₂ (lt_of_lt_of_le hR₁ hR₁₂) f) := by
  exact PhysProof.Physics.QFT.FreeField.RelativeEntropyMonotonicity.arakiRelativeEntropy_mono_of_le
    (intervalCutRelativeData R₁ hR₁ f)
    (intervalCutRelativeData R₂ (lt_of_lt_of_le hR₁ hR₁₂) f)
    (chiralRegionVN_isotony (Set.Ioo_subset_Ioo (by linarith) hR₁₂)) rfl rfl

theorem interval_coherent_arakiRelativeEntropy_strictMono {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂)
    (f : ChiralTestFn) (hne : ∃ x ∈ Ioo (-R₂) R₂, deriv (f : ℝ → ℝ) x ≠ 0) :
    arakiRelativeEntropy (intervalCutRelativeData R₁ hR₁ f) <
      arakiRelativeEntropy (intervalCutRelativeData R₂ (lt_trans hR₁ hR₁₂) f) := by
  have hR₂ : 0 < R₂ := lt_trans hR₁ hR₁₂
  obtain ⟨hnn₁, hent₁, _, _⟩ := interval_cut_coherent_arakiRelativeEntropy R₁ hR₁ f
  obtain ⟨hnn₂, hent₂, _, _⟩ := interval_cut_coherent_arakiRelativeEntropy R₂ hR₂ f
  rw [hent₁, hent₂]
  have hlt : intervalModularEnergy R₁ f < intervalModularEnergy R₂ f := by
    unfold intervalModularEnergy
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    let w₁ : ℝ → ℝ := fun x => max 0 ((R₁ ^ 2 - x ^ 2) / (2 * R₁))
    let w₂ : ℝ → ℝ := fun x => (R₂ ^ 2 - x ^ 2) / (2 * R₂)
    let h : ℝ → ℝ := fun x => (w₂ x - w₁ x) * chiralEnergyDensity f x
    have hcont_df : Continuous (deriv (f : ℝ → ℝ)) :=
      (SchwartzMap.derivCLM ℝ ℝ f).continuous.congr fun x => by
        change (fderiv ℝ (f : ℝ → ℝ) x) 1 = deriv (f : ℝ → ℝ) x; rfl
    have hcont_T : Continuous (chiralEnergyDensity f) := by
      unfold chiralEnergyDensity; fun_prop
    have hcont_w₁ : Continuous w₁ := by dsimp only [w₁]; fun_prop
    have hcont_w₂ : Continuous w₂ := by dsimp only [w₂]; fun_prop
    have hcont_h : Continuous h := by dsimp only [h]; fun_prop
    have hint_w₁T : IntegrableOn (fun x => w₁ x * chiralEnergyDensity f x) (Ioo (-R₂) R₂) volume :=
      (hcont_w₁.mul hcont_T).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hint_w₂T : IntegrableOn (fun x => w₂ x * chiralEnergyDensity f x) (Ioo (-R₂) R₂) volume :=
      (hcont_w₂.mul hcont_T).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hint_h : IntegrableOn h (Ioo (-R₂) R₂) volume :=
      hcont_h.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hI₁ : ∫ x in Ioo (-R₁) R₁, ((R₁ ^ 2 - x ^ 2) / (2 * R₁)) * chiralEnergyDensity f x =
        ∫ x in Ioo (-R₂) R₂, w₁ x * chiralEnergyDensity f x := by
      rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      by_cases hx1 : x ∈ Ioo (-R₁) R₁
      · have hx2 : x ∈ Ioo (-R₂) R₂ := Set.Ioo_subset_Ioo (by linarith) hR₁₂.le hx1
        rw [Set.indicator_of_mem hx1, Set.indicator_of_mem hx2]
        have hpos : 0 ≤ (R₁ ^ 2 - x ^ 2) / (2 * R₁) :=
          div_nonneg (by nlinarith [hx1.1, hx1.2]) (by positivity)
        dsimp only [w₁]; rw [max_eq_right hpos]
      · rw [Set.indicator_of_notMem hx1]
        by_cases hx2 : x ∈ Ioo (-R₂) R₂
        · rw [Set.indicator_of_mem hx2]
          have hnp : (R₁ ^ 2 - x ^ 2) / (2 * R₁) ≤ 0 := by
            refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
            simp only [Set.mem_Ioo, not_and_or, not_lt] at hx1
            rcases hx1 with hle | hge <;> nlinarith
          dsimp only [w₁]; rw [max_eq_left hnp, zero_mul]
        · rw [Set.indicator_of_notMem hx2]
    have hdiff : (∫ x in Ioo (-R₂) R₂, w₂ x * chiralEnergyDensity f x) -
        (∫ x in Ioo (-R₁) R₁, ((R₁ ^ 2 - x ^ 2) / (2 * R₁)) * chiralEnergyDensity f x) =
        ∫ x in Ioo (-R₂) R₂, h x := by
      rw [hI₁, ← integral_sub hint_w₂T hint_w₁T]
      refine setIntegral_congr_fun measurableSet_Ioo fun x _ => by dsimp only [h]; ring
    have hw_lt : ∀ x ∈ Ioo (-R₂) R₂, w₁ x < w₂ x := by
      intro x hx
      have hw₂pos : 0 < w₂ x := div_pos (by nlinarith [hx.1, hx.2]) (by positivity)
      dsimp only [w₁, w₂]
      refine max_lt hw₂pos ?_
      have hsub : (R₂ ^ 2 - x ^ 2) / (2 * R₂) - (R₁ ^ 2 - x ^ 2) / (2 * R₁) =
          (R₂ - R₁) * (R₁ * R₂ + x ^ 2) / (2 * R₁ * R₂) := by
        field_simp [hR₁.ne', hR₂.ne']; ring
      have hpos : 0 < (R₂ - R₁) * (R₁ * R₂ + x ^ 2) / (2 * R₁ * R₂) :=
        div_pos (mul_pos (by linarith) (by nlinarith [sq_nonneg x])) (by positivity)
      linarith
    have hh_nn : ∀ x ∈ Ioo (-R₂) R₂, 0 ≤ h x := fun x hx =>
      mul_nonneg (sub_nonneg.mpr (hw_lt x hx).le) (by unfold chiralEnergyDensity; positivity)
    obtain ⟨x₀, hx₀, hdx₀⟩ := hne
    have hh₀pos : 0 < h x₀ :=
      mul_pos (sub_pos.mpr (hw_lt x₀ hx₀))
        (by unfold chiralEnergyDensity; exact mul_pos (by norm_num) (sq_pos_of_ne_zero hdx₀))
    have hopen : IsOpen {x : ℝ | x ∈ Ioo (-R₂) R₂ ∧ h x₀ / 2 < h x} :=
      isOpen_Ioo.inter (isOpen_lt continuous_const hcont_h)
    have hmem₀ : x₀ ∈ {x : ℝ | x ∈ Ioo (-R₂) R₂ ∧ h x₀ / 2 < h x} := ⟨hx₀, by linarith⟩
    obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp hopen x₀ hmem₀
    have hsub_ball : Ioo (x₀ - ε) (x₀ + ε) ⊆ Ioo (-R₂) R₂ := fun x hx =>
      (hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)).1
    have hlb : ∀ x ∈ Ioo (x₀ - ε) (x₀ + ε), h x₀ / 2 ≤ h x := fun x hx =>
      (hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)).2.le
    have hpos_int : 0 < ∫ x in Ioo (-R₂) R₂, h x := by
      have hstep1 : ∫ x in Ioo (x₀ - ε) (x₀ + ε), (h x₀ / 2) ≤
          ∫ x in Ioo (x₀ - ε) (x₀ + ε), h x :=
        setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
          (hint_h.mono_set hsub_ball) measurableSet_Ioo hlb
      have hstep2 : ∫ x in Ioo (x₀ - ε) (x₀ + ε), h x ≤ ∫ x in Ioo (-R₂) R₂, h x :=
        setIntegral_mono_set hint_h (ae_restrict_of_forall_mem measurableSet_Ioo hh_nn)
          (Eventually.of_forall hsub_ball)
      have hconst : ∫ _ in Ioo (x₀ - ε) (x₀ + ε), (h x₀ / 2) = ε * h x₀ := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
          ENNReal.toReal_ofReal (by linarith)]
        ring
      linarith [mul_pos hεpos hh₀pos]
    dsimp only [w₂] at hdiff
    linarith
  exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hnn₁ hlt)).mpr hlt

theorem interval_coherent_bekenstein_energy_bound (R : ℝ) (hR : 0 < R) (f : ChiralTestFn) :
    (arakiRelativeEntropy (intervalCutRelativeData R hR f)).toReal ≤
      Real.pi * R * ∫ x in Ioo (-R) R, chiralEnergyDensity f x ∧
    Real.pi * R * ∫ x in Ioo (-R) R, chiralEnergyDensity f x ≤
      Real.pi * R * ∫ x : ℝ, chiralEnergyDensity f x := by
  obtain ⟨hnn, hent, _, _⟩ := interval_cut_coherent_arakiRelativeEntropy R hR f
  have hintT : Integrable (chiralEnergyDensity f) volume := integrable_chiralEnergyDensity f
  constructor
  · unfold intervalModularEnergy at hnn
    rw [hent, ENNReal.toReal_ofReal hnn]
    have hcont_df : Continuous (deriv (f : ℝ → ℝ)) :=
      (SchwartzMap.derivCLM ℝ ℝ f).continuous.congr fun x => by
        change (fderiv ℝ (f : ℝ → ℝ) x) 1 = deriv (f : ℝ → ℝ) x; rfl
    have hcont_wT : Continuous (fun x => ((R ^ 2 - x ^ 2) / (2 * R)) * chiralEnergyDensity f x) := by
      unfold chiralEnergyDensity; fun_prop
    have hint_lhs : IntegrableOn
        (fun x => ((R ^ 2 - x ^ 2) / (2 * R)) * chiralEnergyDensity f x) (Ioo (-R) R) volume :=
      hcont_wT.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hmono : ∫ x in Ioo (-R) R, ((R ^ 2 - x ^ 2) / (2 * R)) * chiralEnergyDensity f x ≤
        ∫ x in Ioo (-R) R, (R / 2) * chiralEnergyDensity f x := by
      refine setIntegral_mono_on hint_lhs (hintT.integrableOn.const_mul (R / 2))
        measurableSet_Ioo fun x _ => ?_
      have hw : (R ^ 2 - x ^ 2) / (2 * R) ≤ R / 2 := by
        rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith [sq_nonneg x]
      exact mul_le_mul_of_nonneg_right hw (by unfold chiralEnergyDensity; positivity)
    rw [integral_const_mul] at hmono
    have h2pi := mul_le_mul_of_nonneg_left hmono (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    linarith
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact setIntegral_le_integral hintT (ae_of_all _ fun x => by unfold chiralEnergyDensity; positivity)

theorem interval_coherent_to_halfLine_limit (f : ChiralTestFn) (L : ℕ → ℝ)
    (hLpos : ∀ n : ℕ, 0 < L n) (hLtop : Tendsto L atTop atTop) :
    Tendsto
      (fun n : ℕ => (arakiRelativeEntropy
        (boundedIntervalCutRelativeData 0 (L n) (hLpos n) f)).toReal)
      atTop (𝓝 (chiralHalfLineModularEnergy 0 f)) := by
  have heq (n : ℕ) : (arakiRelativeEntropy (boundedIntervalCutRelativeData 0 (L n) (hLpos n) f)).toReal =
      2 * Real.pi * ∫ x in Ioi (0 : ℝ),
        (Ioo 0 (L n)).indicator (fun t => (1 - t / L n) * (t * chiralEnergyDensity f t)) x := by
    obtain ⟨hnn, hent, _, _⟩ := boundedInterval_cut_coherent_arakiRelativeEntropy 0 (L n) (hLpos n) f
    unfold boundedIntervalModularEnergy at hnn
    rw [hent, ENNReal.toReal_ofReal hnn]
    congr 1
    rw [setIntegral_indicator measurableSet_Ioo,
      show Ioi (0 : ℝ) ∩ Ioo 0 (L n) = Ioo 0 (L n) from
        Set.inter_eq_right.mpr fun x hx => hx.1]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    have hLn : L n ≠ 0 := (hLpos n).ne'
    field_simp [hLn]; ring
  simp_rw [heq]
  have hcont_df : Continuous (deriv (f : ℝ → ℝ)) :=
    (SchwartzMap.derivCLM ℝ ℝ f).continuous.congr fun x => by
      change (fderiv ℝ (f : ℝ → ℝ) x) 1 = deriv (f : ℝ → ℝ) x; rfl
  have hmeas (n : ℕ) : AEStronglyMeasurable
      ((Ioo 0 (L n)).indicator (fun t => (1 - t / L n) * (t * chiralEnergyDensity f t)))
      (volume.restrict (Ioi (0 : ℝ))) := by
    have hc : Continuous (fun t => (1 - t / L n) * (t * chiralEnergyDensity f t)) := by
      unfold chiralEnergyDensity; fun_prop
    exact (hc.aestronglyMeasurable).indicator measurableSet_Ioo
  have hdom : IntegrableOn (fun x : ℝ => x * chiralEnergyDensity f x) (Ioi (0 : ℝ)) volume :=
    (integrable_mul_chiralEnergyDensity f).integrableOn
  have hlim : Tendsto (fun n : ℕ => ∫ x in Ioi (0 : ℝ),
        (Ioo 0 (L n)).indicator (fun t => (1 - t / L n) * (t * chiralEnergyDensity f t)) x)
      atTop (𝓝 (∫ x in Ioi (0 : ℝ), x * chiralEnergyDensity f x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => x * chiralEnergyDensity f x)
      hmeas hdom (fun n => ?_) ?_
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine ae_of_all _ fun x hx => ?_
      have hx0 : 0 < x := hx
      by_cases hmem : x ∈ Ioo 0 (L n)
      · rw [Set.indicator_of_mem hmem]
        have h1 : 0 ≤ 1 - x / L n := sub_nonneg.mpr ((div_le_one (hLpos n)).mpr hmem.2.le)
        have h2 : 1 - x / L n ≤ 1 := by linarith [div_nonneg hx0.le (hLpos n).le]
        have hnn : 0 ≤ (1 - x / L n) * (x * chiralEnergyDensity f x) :=
          mul_nonneg h1 (mul_nonneg hx0.le (by unfold chiralEnergyDensity; positivity))
        rw [Real.norm_of_nonneg hnn]
        exact mul_le_of_le_one_left (mul_nonneg hx0.le (by unfold chiralEnergyDensity; positivity)) h2
      · rw [Set.indicator_of_notMem hmem, norm_zero]
        exact mul_nonneg hx0.le (by unfold chiralEnergyDensity; positivity)
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine ae_of_all _ fun x hx => ?_
      have hx0 : 0 < x := hx
      have hev : ∀ᶠ n in atTop,
          (Ioo 0 (L n)).indicator (fun t => (1 - t / L n) * (t * chiralEnergyDensity f t)) x =
            (1 - x / L n) * (x * chiralEnergyDensity f x) := by
        filter_upwards [hLtop.eventually_gt_atTop x] with n hn
        exact Set.indicator_of_mem (show x ∈ Ioo 0 (L n) from ⟨hx0, hn⟩) _
      refine Tendsto.congr' (hev.mono fun _ h => h.symm) ?_
      have hdiv : Tendsto (fun n : ℕ => x / L n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hLtop
      simpa only [sub_zero, one_mul] using
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hdiv).mul_const (x * chiralEnergyDensity f x)
  unfold chiralHalfLineModularEnergy
  simpa only [sub_zero] using hlim.const_mul (2 * Real.pi)

theorem interval_compact_wave_nonzero_witness :
    ∃ f : ChiralTestFn,
      HasCompactSupport (f : ℝ → ℝ) ∧
      tsupport (f : ℝ → ℝ) ⊆ Ioo (-1 : ℝ) 1 ∧
      0 < arakiRelativeEntropy (intervalCutRelativeData 1 one_pos f) ∧
      arakiRelativeEntropy (intervalCutRelativeData 1 one_pos f) <
        arakiRelativeEntropy (intervalCutRelativeData 2 (by norm_num) f) ∧
      arakiRelativeEntropy (intervalCutRelativeData 2 (by norm_num) f) < ⊤ := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let f : ChiralTestFn := b.hasCompactSupport.toSchwartzMap b.contDiff
  have hcs : HasCompactSupport (f : ℝ → ℝ) := b.hasCompactSupport
  have hts : tsupport (f : ℝ → ℝ) ⊆ Ioo (-1 : ℝ) 1 := by
    have heq : tsupport (f : ℝ → ℝ) = Metric.closedBall (0 : ℝ) (1 / 2) := b.tsupport_eq
    rw [heq]
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hx
    exact ⟨by linarith, by linarith⟩
  have hf0 : f 0 = 1 := b.one_of_mem_closedBall (by simp [b])
  have hf1 : f (1 / 2) = 0 := b.zero_of_le_dist (by simp [b])
  obtain ⟨c, hcIoo, hdc⟩ := exists_deriv_eq_slope (f : ℝ → ℝ) (by norm_num : (0 : ℝ) < 1 / 2)
    f.continuous.continuousOn (fun x _ => f.differentiableAt.differentiableWithinAt)
  have hdc_ne : deriv (f : ℝ → ℝ) c ≠ 0 := by
    rw [hdc, hf0, hf1]; norm_num
  have hc1 : c ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hcIoo.1], by linarith [hcIoo.2]⟩
  have hc2 : c ∈ Ioo (-2 : ℝ) 2 := ⟨by linarith [hcIoo.1], by linarith [hcIoo.2]⟩
  have hne0 : arakiRelativeEntropy (intervalCutRelativeData 1 one_pos f) ≠ 0 := by
    intro h0
    exact hdc_ne ((interval_cut_coherent_arakiRelativeEntropy 1 one_pos f).2.2.2.mp h0 c hc1)
  have hstrict := interval_coherent_arakiRelativeEntropy_strictMono one_pos (by norm_num : (1 : ℝ) < 2) f
    ⟨c, hc2, hdc_ne⟩
  have hlt := (interval_cut_coherent_arakiRelativeEntropy 2 (by norm_num) f).2.2.1
  exact ⟨f, hcs, hts, pos_iff_ne_zero.mpr hne0, hstrict, hlt⟩

theorem interval_gaussian_boundary_cutting_witness :
    ∃ f : ChiralTestFn,
      (∀ x : ℝ, f x = Real.exp (-(x ^ 2))) ∧
      f (-1) ≠ 0 ∧
      f 1 ≠ 0 ∧
      0 < arakiRelativeEntropy (intervalCutRelativeData 1 one_pos f) ∧
      arakiRelativeEntropy (intervalCutRelativeData 1 one_pos f) <
        arakiRelativeEntropy (halfLineCutRelativeData f) ∧
      arakiRelativeEntropy (halfLineCutRelativeData f) = ENNReal.ofReal (Real.pi / 2) := by
  let f : ChiralTestFn := gaussianTestFn
  have hT (x : ℝ) : chiralEnergyDensity f x = 2 * x ^ 2 * Real.exp (-(2 * x ^ 2)) := by
    unfold chiralEnergyDensity
    rw [gaussianTestFn_deriv]
    have hsq : Real.exp (-(x ^ 2)) ^ 2 = Real.exp (-(2 * x ^ 2)) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have h1 : (1 / 2 : ℝ) * (-2 * x * Real.exp (-(x ^ 2))) ^ 2 =
        2 * x ^ 2 * Real.exp (-(x ^ 2)) ^ 2 := by ring
    rw [h1, hsq]
  have hhalf_int : ∫ x in Ioi (0 : ℝ), x * chiralEnergyDensity f x = 1 / 4 := by
    let F : ℝ → ℝ := fun x => -((2 * x ^ 2 + 1) / 4) * Real.exp (-(2 * x ^ 2))
    have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt F (x * chiralEnergyDensity f x) x := by
      intro x _
      rw [hT x]
      have h1 : HasDerivAt (fun t : ℝ => -((2 * t ^ 2 + 1) / 4)) (-x) x := by
        have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
        exact ((((hp.const_mul 2).add_const 1).div_const 4).neg).congr_deriv (by ring)
      have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(2 * t ^ 2)))
          ((-4 * x) * Real.exp (-(2 * x ^ 2))) x := by
        have hp : HasDerivAt (fun t : ℝ => -(2 * t ^ 2)) (-4 * x) x := by
          have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
          exact ((hsq.const_mul 2).neg).congr_deriv (by ring)
        exact (hp.exp).congr_deriv (by ring)
      exact (h1.fun_mul h2).congr_deriv (by ring)
    have hlim : Tendsto F atTop (𝓝 0) := by
      have hat : Tendsto (id : ℝ → ℝ) atTop (cocompact ℝ) := by
        rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
        exact tendsto_atTop_mono (fun x : ℝ => by rw [Real.norm_eq_abs]; exact le_abs_self x)
          tendsto_id
      have h0 : Tendsto (fun x : ℝ => Real.exp (-(2 * x ^ 2))) atTop (𝓝 0) :=
        ((tendsto_pow_abs_mul_exp_neg_mul_sq 2 two_pos 0).comp hat).congr
          fun x => by simp
      have h2 : Tendsto (fun x : ℝ => x ^ 2 * Real.exp (-(2 * x ^ 2))) atTop (𝓝 0) :=
        ((tendsto_pow_abs_mul_exp_neg_mul_sq 2 two_pos 2).comp hat).congr
          fun x => by simp [sq_abs]
      have hcomb : Tendsto (fun x : ℝ => (-1 / 2 : ℝ) * (x ^ 2 * Real.exp (-(2 * x ^ 2))) +
          (-1 / 4 : ℝ) * Real.exp (-(2 * x ^ 2))) atTop (𝓝 0) := by
        simpa only [mul_zero, add_zero] using (h2.const_mul (-1 / 2)).add (h0.const_mul (-1 / 4))
      exact hcomb.congr fun x => by dsimp only [F]; ring
    have hcontF : ContinuousWithinAt F (Ici 0) 0 := (by dsimp only [F]; fun_prop : Continuous F).continuousWithinAt
    have hval := integral_Ioi_of_hasDerivAt_of_tendsto hcontF hderiv
      (integrable_mul_chiralEnergyDensity f).integrableOn hlim
    rw [hval]
    dsimp only [F]
    norm_num
  have hhalf_ent : arakiRelativeEntropy (halfLineCutRelativeData f) = ENNReal.ofReal (Real.pi / 2) := by
    rw [(halfLine_cut_coherent_arakiRelativeEntropy f).2.1, hhalf_int]
    congr 1; ring
  have hpos_int : 0 < arakiRelativeEntropy (intervalCutRelativeData 1 one_pos f) := by
    refine pos_iff_ne_zero.mpr fun h0 => ?_
    have hd := (interval_cut_coherent_arakiRelativeEntropy 1 one_pos f).2.2.2.mp h0 (1 / 2)
      (by norm_num)
    rw [gaussianTestFn_deriv] at hd
    have hne : -2 * (1 / 2 : ℝ) * Real.exp (-((1 / 2 : ℝ) ^ 2)) ≠ 0 := by
      have hexp : Real.exp (-((1 / 2 : ℝ) ^ 2)) ≠ 0 := (Real.exp_pos _).ne'
      intro hz; apply hexp; linarith
    exact hne hd
  have hlt_half : arakiRelativeEntropy (intervalCutRelativeData 1 one_pos f) <
      arakiRelativeEntropy (halfLineCutRelativeData f) := by
    rw [(interval_cut_coherent_arakiRelativeEntropy 1 one_pos f).2.1, hhalf_ent]
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
    have hbound : ∫ x in Ioo (-1 : ℝ) 1, ((1 ^ 2 - x ^ 2) / (2 * 1)) * chiralEnergyDensity f x ≤
        52 / 315 := by
      have hint_lhs : IntegrableOn
          (fun x => ((1 ^ 2 - x ^ 2) / (2 * 1)) * chiralEnergyDensity f x) (Ioo (-1) 1) volume := by
        have hc : Continuous (fun x => ((1 ^ 2 - x ^ 2) / (2 * 1)) * chiralEnergyDensity f x) := by
          simp_rw [hT]; fun_prop
        exact hc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      let P : ℝ → ℝ := fun x => x ^ 2 - 3 * x ^ 4 + 4 * x ^ 6 - 2 * x ^ 8
      have hint_P : IntegrableOn P (Ioo (-1) 1) volume :=
        (by dsimp only [P]; fun_prop : Continuous P).continuousOn.integrableOn_Icc.mono_set
          Ioo_subset_Icc_self
      have hmono : ∫ x in Ioo (-1 : ℝ) 1, ((1 ^ 2 - x ^ 2) / (2 * 1)) * chiralEnergyDensity f x ≤
          ∫ x in Ioo (-1 : ℝ) 1, P x := by
        refine setIntegral_mono_on hint_lhs hint_P measurableSet_Ioo fun x hx => ?_
        rw [hT x]
        have he := exp_neg_le_quad (by positivity : (0 : ℝ) ≤ 2 * x ^ 2)
        have hfac : 0 ≤ x ^ 2 * (1 - x ^ 2) := mul_nonneg (sq_nonneg x) (by nlinarith [hx.1, hx.2])
        have hlhs : ((1 ^ 2 - x ^ 2) / (2 * 1)) * (2 * x ^ 2 * Real.exp (-(2 * x ^ 2))) =
            x ^ 2 * (1 - x ^ 2) * Real.exp (-(2 * x ^ 2)) := by ring
        have hrhs : x ^ 2 * (1 - x ^ 2) * (1 - 2 * x ^ 2 + (2 * x ^ 2) ^ 2 / 2) = P x := by
          dsimp only [P]; ring
        rw [hlhs, ← hrhs]
        exact mul_le_mul_of_nonneg_left he hfac
      have hP_eval : ∫ x in Ioo (-1 : ℝ) 1, P x = 52 / 315 := by
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        let Q : ℝ → ℝ := fun x =>
          x ^ 3 / 3 - 3 * x ^ 5 / 5 + 4 * x ^ 7 / 7 - 2 * x ^ 9 / 9
        have hQ : ∀ x ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt Q (P x) x := by
          intro x _
          have h3 : HasDerivAt (fun t : ℝ => t ^ 3 / 3) (x ^ 2) x :=
            ((hasDerivAt_pow 3 x).div_const 3).congr_deriv (by ring)
          have h5 : HasDerivAt (fun t : ℝ => 3 * t ^ 5 / 5) (3 * x ^ 4) x :=
            ((((hasDerivAt_pow 5 x).const_mul 3).div_const 5)).congr_deriv (by ring)
          have h7 : HasDerivAt (fun t : ℝ => 4 * t ^ 7 / 7) (4 * x ^ 6) x :=
            ((((hasDerivAt_pow 7 x).const_mul 4).div_const 7)).congr_deriv (by ring)
          have h9 : HasDerivAt (fun t : ℝ => 2 * t ^ 9 / 9) (2 * x ^ 8) x :=
            ((((hasDerivAt_pow 9 x).const_mul 2).div_const 9)).congr_deriv (by ring)
          exact (((h3.sub h5).add h7).sub h9).congr_deriv rfl
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hQ
          ((by dsimp only [P]; fun_prop : Continuous P).intervalIntegrable _ _)]
        dsimp only [Q]; norm_num
      linarith
    nlinarith [Real.pi_pos]
  exact ⟨f, gaussianTestFn_apply, (Real.exp_pos _).ne', (Real.exp_pos _).ne',
    hpos_int, hlt_half, hhalf_ent⟩

theorem interval_constant_plateau_zero_entropy_control :
    ∃ f : ChiralTestFn,
      HasCompactSupport (f : ℝ → ℝ) ∧
      (∀ x ∈ Icc (-1 : ℝ) 1, f x = 1) ∧
      chiralOneParticleMap f ≠ 0 ∧
      arakiRelativeEntropy (intervalCutRelativeData 1 one_pos f) = 0 ∧
      0 < arakiRelativeEntropy (intervalCutRelativeData 3 (by norm_num) f) ∧
      arakiRelativeEntropy (intervalCutRelativeData 3 (by norm_num) f) < ⊤ := by
  let b : ContDiffBump (0 : ℝ) := ⟨3 / 2, 5 / 2, by norm_num, by norm_num⟩
  let f : ChiralTestFn := b.hasCompactSupport.toSchwartzMap b.contDiff
  have hcs : HasCompactSupport (f : ℝ → ℝ) := b.hasCompactSupport
  have hone : ∀ x ∈ Icc (-1 : ℝ) 1, f x = 1 := fun x hx =>
    b.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
      dsimp only [b]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hent1 : arakiRelativeEntropy (intervalCutRelativeData 1 one_pos f) = 0 := by
    refine (interval_cut_coherent_arakiRelativeEntropy 1 one_pos f).2.2.2.mpr fun x hx => ?_
    have hev : (f : ℝ → ℝ) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
      exact hone t ⟨ht.1.le, ht.2.le⟩
    rw [hev.deriv_eq, deriv_const]
  have hf1 : f (3 / 2) = 1 := b.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]; norm_num [b])
  have hf2 : f (5 / 2) = 0 := b.zero_of_le_dist (by
    rw [dist_zero_right, Real.norm_eq_abs]; norm_num [b])
  obtain ⟨c, hcIoo, hdc⟩ := exists_deriv_eq_slope (f : ℝ → ℝ) (by norm_num : (3 / 2 : ℝ) < 5 / 2)
    f.continuous.continuousOn (fun x _ => f.differentiableAt.differentiableWithinAt)
  have hdc_ne : deriv (f : ℝ → ℝ) c ≠ 0 := by rw [hdc, hf1, hf2]; norm_num
  have hc3 : c ∈ Ioo (-3 : ℝ) 3 := ⟨by linarith [hcIoo.1], by linarith [hcIoo.2]⟩
  have hne3 : arakiRelativeEntropy (intervalCutRelativeData 3 (by norm_num) f) ≠ 0 := by
    intro h0
    exact hdc_ne ((interval_cut_coherent_arakiRelativeEntropy 3 (by norm_num) f).2.2.2.mp h0 c hc3)
  have hlt3 := (interval_cut_coherent_arakiRelativeEntropy 3 (by norm_num) f).2.2.1
  have hK_ne : chiralOneParticleMap f ≠ 0 := by
    intro hK0
    have hpsi0 : chiralWeylState f = chiralWeylState 0 := by
      unfold chiralWeylState chiralWeylUnitary
      have h0 : chiralOneParticleMap (0 : ChiralTestFn) = 0 := by
        have h := chiralOneParticleMap_sub 0 0; simpa using h
      rw [hK0, h0]
    have hsame : arakiRelativeEntropy (intervalCutRelativeData 3 (by norm_num) f) =
        arakiRelativeEntropy (intervalCutRelativeData 3 (by norm_num) 0) :=
      arakiRelativeEntropy_eq_of_same_data rfl rfl hpsi0
    have h0 : arakiRelativeEntropy (intervalCutRelativeData 3 (by norm_num) 0) = 0 :=
      (interval_cut_coherent_arakiRelativeEntropy 3 (by norm_num) 0).2.2.2.mpr fun _ _ => by
        change deriv (fun _ : ℝ => (0 : ℝ)) _ = 0; exact deriv_const _ _
    exact hne3 (hsame.trans h0)
  exact ⟨f, hcs, hone, hK_ne, hent1, pos_iff_ne_zero.mpr hne3, hlt3⟩

theorem interval_exterior_wave_zero_entropy_witness :
    ∃ f : ChiralTestFn,
      HasCompactSupport (f : ℝ → ℝ) ∧
      tsupport (f : ℝ → ℝ) ⊆ Ioo (2 : ℝ) 4 ∧
      chiralOneParticleMap f ≠ 0 ∧
      arakiRelativeEntropy (intervalCutRelativeData 1 one_pos f) = 0 ∧
      0 < arakiRelativeEntropy (intervalCutRelativeData 5 (by norm_num) f) ∧
      arakiRelativeEntropy (intervalCutRelativeData 5 (by norm_num) f) < ⊤ := by
  let b : ContDiffBump (3 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let f : ChiralTestFn := b.hasCompactSupport.toSchwartzMap b.contDiff
  have hcs : HasCompactSupport (f : ℝ → ℝ) := b.hasCompactSupport
  have hts : tsupport (f : ℝ → ℝ) ⊆ Ioo (2 : ℝ) 4 := by
    have heq : tsupport (f : ℝ → ℝ) = Metric.closedBall (3 : ℝ) (1 / 2) := b.tsupport_eq
    rw [heq]
    intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
    exact ⟨by linarith, by linarith⟩
  have hent1 : arakiRelativeEntropy (intervalCutRelativeData 1 one_pos f) = 0 :=
    (interval_coherent_exterior_support_arakiRelativeEntropy_zero 1 one_pos f fun x hx =>
      image_eq_zero_of_notMem_tsupport fun hm => by linarith [hx.2, (hts hm).1]).1
  have hf3 : f 3 = 1 := b.one_of_mem_closedBall (by simp [b])
  have hf72 : f (7 / 2) = 0 := b.zero_of_le_dist (by
    rw [Real.dist_eq, abs_of_nonneg (by norm_num)]; norm_num [b])
  obtain ⟨c, hcIoo, hdc⟩ := exists_deriv_eq_slope (f : ℝ → ℝ) (by norm_num : (3 : ℝ) < 7 / 2)
    f.continuous.continuousOn (fun x _ => f.differentiableAt.differentiableWithinAt)
  have hdc_ne : deriv (f : ℝ → ℝ) c ≠ 0 := by rw [hdc, hf3, hf72]; norm_num
  have hc5 : c ∈ Ioo (-5 : ℝ) 5 := ⟨by linarith [hcIoo.1], by linarith [hcIoo.2]⟩
  have hne5 : arakiRelativeEntropy (intervalCutRelativeData 5 (by norm_num) f) ≠ 0 := by
    intro h0
    exact hdc_ne ((interval_cut_coherent_arakiRelativeEntropy 5 (by norm_num) f).2.2.2.mp h0 c hc5)
  have hlt5 := (interval_cut_coherent_arakiRelativeEntropy 5 (by norm_num) f).2.2.1
  have hK_ne : chiralOneParticleMap f ≠ 0 := by
    intro hK0
    have hpsi0 : chiralWeylState f = chiralWeylState 0 := by
      unfold chiralWeylState chiralWeylUnitary
      have h0 : chiralOneParticleMap (0 : ChiralTestFn) = 0 := by
        have h := chiralOneParticleMap_sub 0 0; simpa using h
      rw [hK0, h0]
    have hsame : arakiRelativeEntropy (intervalCutRelativeData 5 (by norm_num) f) =
        arakiRelativeEntropy (intervalCutRelativeData 5 (by norm_num) 0) :=
      arakiRelativeEntropy_eq_of_same_data rfl rfl hpsi0
    have h0 : arakiRelativeEntropy (intervalCutRelativeData 5 (by norm_num) 0) = 0 :=
      (interval_cut_coherent_arakiRelativeEntropy 5 (by norm_num) 0).2.2.2.mpr fun _ _ => by
        change deriv (fun _ : ℝ => (0 : ℝ)) _ = 0; exact deriv_const _ _
    exact hne5 (hsame.trans h0)
  exact ⟨f, hcs, hts, hK_ne, hent1, pos_iff_ne_zero.mpr hne5, hlt5⟩

end MainIntervalStatements

assert_pure_kernel cayleySL2R
assert_pure_kernel intervalModularSL2R
assert_pure_kernel intervalCayleyFockEquiv
assert_pure_kernel intervalModularEnergy
assert_pure_kernel boundedIntervalModularEnergy
assert_pure_kernel intervalCutRelativeData
assert_pure_kernel intervalPairRelativeData
assert_pure_kernel boundedIntervalCutRelativeData
assert_pure_kernel cayleySL2R_maps_halfLine_to_interval
assert_pure_kernel cayleySL2R_conj_dilation_eq_intervalModular
assert_pure_kernel intervalCayleyFockEquiv_conj_halfLineVN
assert_pure_kernel interval_modular_flow_and_haag_duality
assert_pure_kernel interval_coherent_arakiRelativeEntropy
assert_pure_kernel interval_cut_coherent_arakiRelativeEntropy
assert_pure_kernel boundedInterval_cut_coherent_arakiRelativeEntropy
assert_pure_kernel interval_coherent_pair_arakiRelativeEntropy
assert_pure_kernel interval_coherent_exterior_support_arakiRelativeEntropy_zero
assert_pure_kernel interval_coherent_arakiRelativeEntropy_mono
assert_pure_kernel interval_coherent_arakiRelativeEntropy_strictMono
assert_pure_kernel interval_coherent_bekenstein_energy_bound
assert_pure_kernel interval_coherent_to_halfLine_limit
assert_pure_kernel interval_compact_wave_nonzero_witness
assert_pure_kernel interval_gaussian_boundary_cutting_witness
assert_pure_kernel interval_constant_plateau_zero_entropy_control
assert_pure_kernel interval_exterior_wave_zero_entropy_witness

assert_statement_coupled cayleySL2R_maps_halfLine_to_interval [cayleySL2R, mobiusReal]
assert_statement_coupled cayleySL2R_conj_dilation_eq_intervalModular
  [cayleySL2R, dilationSL2R, intervalModularSL2R]
assert_statement_coupled intervalCayleyFockEquiv_conj_halfLineVN
  [intervalCayleyFockEquiv, chiralRegionVN, conjVonNeumannAlgebra]
assert_statement_coupled interval_modular_flow_and_haag_duality
  [chiralRegionVN, chiralVacuum, chiralMobiusFockEquiv, intervalModularSL2R]
assert_statement_coupled interval_coherent_arakiRelativeEntropy
  [chiralWeylUnitary, chiralRegionVN, intervalModularEnergy, arakiRelativeEntropy,
    intervalCutRelativeData, chiralEnergyDensity]
assert_statement_coupled interval_cut_coherent_arakiRelativeEntropy
  [intervalModularEnergy, arakiRelativeEntropy, intervalCutRelativeData, chiralEnergyDensity]
assert_statement_coupled boundedInterval_cut_coherent_arakiRelativeEntropy
  [boundedIntervalModularEnergy, arakiRelativeEntropy, boundedIntervalCutRelativeData,
    chiralEnergyDensity]
assert_statement_coupled interval_coherent_pair_arakiRelativeEntropy
  [arakiRelativeEntropy, intervalPairRelativeData, intervalModularEnergy]
assert_statement_coupled interval_coherent_exterior_support_arakiRelativeEntropy_zero
  [arakiRelativeEntropy, intervalCutRelativeData, intervalModularEnergy]
assert_statement_coupled interval_coherent_arakiRelativeEntropy_mono
  [arakiRelativeEntropy, intervalCutRelativeData]
assert_statement_coupled interval_coherent_arakiRelativeEntropy_strictMono
  [arakiRelativeEntropy, intervalCutRelativeData]
assert_statement_coupled interval_coherent_bekenstein_energy_bound
  [arakiRelativeEntropy, intervalCutRelativeData, chiralEnergyDensity]
assert_statement_coupled interval_coherent_to_halfLine_limit
  [arakiRelativeEntropy, boundedIntervalCutRelativeData, chiralHalfLineModularEnergy]
assert_statement_coupled interval_compact_wave_nonzero_witness
  [arakiRelativeEntropy, intervalCutRelativeData]
assert_statement_coupled interval_gaussian_boundary_cutting_witness
  [arakiRelativeEntropy, intervalCutRelativeData, halfLineCutRelativeData]
assert_statement_coupled interval_constant_plateau_zero_entropy_control
  [chiralOneParticleMap, arakiRelativeEntropy, intervalCutRelativeData]
assert_statement_coupled interval_exterior_wave_zero_entropy_witness
  [chiralOneParticleMap, arakiRelativeEntropy, intervalCutRelativeData]

end

end PhysProof.Physics.QFT.ChiralIntervalRelativeEntropy
