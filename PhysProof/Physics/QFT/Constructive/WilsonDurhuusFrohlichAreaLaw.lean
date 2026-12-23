import PhysProof.Physics.QFT.Constructive.WilsonStrongCouplingDecayRate
import PhysProof.Physics.QFT.Constructive.WilsonEvenTorusRectangleTower
import PhysProof.Physics.QFT.Constructive.WilsonTransferL2SquareRoot
import PhysProof.Physics.QFT.Constructive.WilsonTemporalTransfer
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Durhuus-Fröhlich Rectangular Wilson Loop Area Law — Finite-box-uniform area law for 4D SU(N) Wilson loops and unconditional transfer-matrix square roots. -/

noncomputable section

namespace PhysProof.WilsonDurhuusFrohlichAreaLaw

open Matrix MeasureTheory ProbabilityTheory WilsonConfiguration WilsonGibbs ActivatedPlaquette
open LatticeRectangle WilsonPlaquetteGraph WilsonStrongCouplingDecayRate
open WilsonEvenTorusRectangleTower
open scoped BigOperators ENNReal InnerProductSpace ComplexConjugate

section FinsetHelpers

private theorem finset_integrable_sum {α E ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) (f : ι → α → E)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a t)
    have hft : Integrable (fun x => ∑ i ∈ t, f i x) μ :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact hfa.add hft

private theorem finset_integral_sum {α E ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s : Finset ι) (f : ι → α → E)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a t)
    have hft : Integrable (fun x => ∑ i ∈ t, f i x) μ :=
      finset_integrable_sum t f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [heq, integral_add hfa hft, Finset.sum_insert ha,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private theorem finset_sum_biUnion_le {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    calc ∑ x ∈ t a ∪ u.biUnion t, f x
        ≤ ∑ x ∈ t a, f x + ∑ x ∈ u.biUnion t, f x := by
          have := Finset.sum_union_inter (s₁ := t a) (s₂ := u.biUnion t) (f := f)
          have hnn : 0 ≤ ∑ x ∈ t a ∩ u.biUnion t, f x := Finset.sum_nonneg fun x _ => hf x
          linarith
      _ ≤ ∑ x ∈ t a, f x + ∑ i ∈ u, ∑ x ∈ t i, f x := add_le_add le_rfl ih

end FinsetHelpers

section CenterElement

def centerPhase (N : ℕ) : ℂ :=
  Complex.exp (((2 * Real.pi / (N : ℝ)) : ℝ) * Complex.I)

theorem star_centerPhase_mul (N : ℕ) : star (centerPhase N) * centerPhase N = 1 := by
  unfold centerPhase
  rw [Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

theorem centerPhase_pow (N : ℕ) (hN : 0 < N) : centerPhase N ^ N = 1 := by
  unfold centerPhase
  rw [← Complex.exp_natCast_mul]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hmul : (N : ℂ) * (((2 * Real.pi / (N : ℝ)) : ℝ) * Complex.I) = 2 * Real.pi * Complex.I := by
    have hr : (N : ℝ) * (2 * Real.pi / (N : ℝ)) = 2 * Real.pi := by field_simp [hN0]
    rw [← mul_assoc]
    exact_mod_cast congrArg (fun x : ℝ => (x : ℂ) * Complex.I) hr
  rw [hmul, Complex.exp_two_pi_mul_I]

theorem centerPhase_ne_one {N : ℕ} (hN : 2 ≤ N) : centerPhase N ≠ 1 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [centerPhase, Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hpos : 0 < 2 * Real.pi / (N : ℝ) := div_pos (by positivity) (by linarith)
  have hle : 2 * Real.pi / (N : ℝ) ≤ Real.pi := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < (N : ℝ))]
    nlinarith [Real.pi_pos]
  have hlt : Real.cos (2 * Real.pi / (N : ℝ)) < Real.cos 0 :=
    Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨hpos.le, hle⟩ hpos
  rw [Real.cos_zero] at hlt
  linarith

def centerSU (N : ℕ) (hN : 0 < N) : GaugeGroup N :=
  ⟨centerPhase N • (1 : Matrix (Fin N) (Fin N) ℂ), by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    constructor
    · rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
        star_centerPhase_mul, one_smul]
    · rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, centerPhase_pow N hN]⟩

theorem centerSU_val (N : ℕ) (hN : 0 < N) :
    (centerSU N hN).val = centerPhase N • (1 : Matrix (Fin N) (Fin N) ℂ) := rfl

theorem centerSU_commute (N : ℕ) (hN : 0 < N) (g : GaugeGroup N) :
    centerSU N hN * g = g * centerSU N hN := by
  apply Subtype.ext
  change (centerSU N hN).val * g.val = g.val * (centerSU N hN).val
  rw [centerSU_val, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

theorem centerSU_inv_val (N : ℕ) (hN : 0 < N) :
    ((centerSU N hN)⁻¹).val = star (centerPhase N) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  show star (centerSU N hN).val = _
  rw [Matrix.star_eq_conjTranspose, centerSU_val, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one]

theorem star_centerPhase_ne_one {N : ℕ} (hN : 2 ≤ N) : star (centerPhase N) ≠ 1 := by
  intro h
  have h' := congrArg star h
  rw [star_star, star_one] at h'
  exact centerPhase_ne_one hN h'

end CenterElement

section HilbertSchmidt

abbrev MatEuc (N : ℕ) : Type := EuclideanSpace ℂ (Fin N × Fin N)

def matToEuc {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) : MatEuc N :=
  WithLp.toLp 2 (fun ij : Fin N × Fin N => X ij.1 ij.2)

def eucToMat {N : ℕ} (v : MatEuc N) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j => v (i, j)

@[scoped simp] theorem eucToMat_matToEuc {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) :
    eucToMat (matToEuc X) = X := rfl

@[scoped simp] theorem matToEuc_eucToMat {N : ℕ} (v : MatEuc N) :
    matToEuc (eucToMat v) = v := rfl

@[scoped simp] theorem matToEuc_add {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) :
    matToEuc (X + Y) = matToEuc X + matToEuc Y := rfl

@[scoped simp] theorem matToEuc_smul_complex {N : ℕ} (c : ℂ) (X : Matrix (Fin N) (Fin N) ℂ) :
    matToEuc (c • X) = c • matToEuc X := rfl

@[scoped simp] theorem matToEuc_smul_real {N : ℕ} (c : ℝ) (X : Matrix (Fin N) (Fin N) ℂ) :
    matToEuc (c • X) = c • matToEuc X := rfl

@[scoped simp] theorem eucToMat_add {N : ℕ} (u v : MatEuc N) :
    eucToMat (u + v) = eucToMat u + eucToMat v := rfl

@[scoped simp] theorem eucToMat_smul_real {N : ℕ} (c : ℝ) (v : MatEuc N) :
    eucToMat (c • v) = c • eucToMat v := rfl

theorem continuous_matToEuc {N : ℕ} : Continuous (matToEuc (N := N)) := by
  unfold matToEuc
  refine (PiLp.continuous_toLp 2 (fun _ : Fin N × Fin N => ℂ)).comp ?_
  apply continuous_pi
  intro ij
  exact (continuous_apply ij.2).comp (continuous_apply ij.1)

theorem continuous_eucToMat {N : ℕ} : Continuous (eucToMat (N := N)) := by
  unfold eucToMat
  apply continuous_pi; intro i; apply continuous_pi; intro j
  exact (PiLp.continuous_apply 2 (fun _ : Fin N × Fin N => ℂ) (i, j))

def conjAct {N : ℕ} (g h : GaugeGroup N) (v : MatEuc N) : MatEuc N :=
  matToEuc (g.val * eucToMat v * h.val)

theorem conjAct_add {N : ℕ} (g h : GaugeGroup N) (u v : MatEuc N) :
    conjAct g h (u + v) = conjAct g h u + conjAct g h v := by
  unfold conjAct
  rw [eucToMat_add, Matrix.mul_add, Matrix.add_mul, matToEuc_add]

theorem conjAct_smul_real {N : ℕ} (g h : GaugeGroup N) (c : ℝ) (v : MatEuc N) :
    conjAct g h (c • v) = c • conjAct g h v := by
  unfold conjAct
  rw [eucToMat_smul_real, Matrix.mul_smul, Matrix.smul_mul, matToEuc_smul_real]

theorem conjAct_smul_complex {N : ℕ} (g h : GaugeGroup N) (c : ℂ) (v : MatEuc N) :
    conjAct g h (c • v) = c • conjAct g h v := by
  unfold conjAct
  change matToEuc (g.val * (c • eucToMat v) * h.val) = _
  rw [Matrix.mul_smul, Matrix.smul_mul, matToEuc_smul_complex]

theorem matToEuc_norm_sq {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) :
    ‖matToEuc X‖ ^ 2 = ∑ i : Fin N, ∑ j : Fin N, ‖X i j‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  rfl

theorem matToEuc_norm_sq_eq_re_trace {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) :
    ‖matToEuc X‖ ^ 2 = ((Xᴴ * X).trace).re := by
  rw [matToEuc_norm_sq]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem matToEuc_norm_mul_left {N : ℕ} (g : GaugeGroup N) (X : Matrix (Fin N) (Fin N) ℂ) :
    ‖matToEuc (g.val * X)‖ = ‖matToEuc X‖ := by
  have hu : g.valᴴ * g.val = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp g.property).1
    rwa [Matrix.star_eq_conjTranspose] at h
  have hsq : ‖matToEuc (g.val * X)‖ ^ 2 = ‖matToEuc X‖ ^ 2 := by
    rw [matToEuc_norm_sq_eq_re_trace, matToEuc_norm_sq_eq_re_trace, Matrix.conjTranspose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc g.valᴴ g.val X, hu, Matrix.one_mul]
  nlinarith [norm_nonneg (matToEuc (g.val * X)), norm_nonneg (matToEuc X)]

theorem matToEuc_norm_mul_right {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) (g : GaugeGroup N) :
    ‖matToEuc (X * g.val)‖ = ‖matToEuc X‖ := by
  have hu : g.val * g.valᴴ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp g.property).1
    rwa [Matrix.star_eq_conjTranspose] at h
  have htr : ((X * g.val)ᴴ * (X * g.val)).trace = (Xᴴ * X).trace := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Xᴴ X g.val,
      ← Matrix.mul_assoc g.valᴴ (Xᴴ * X) g.val, Matrix.trace_mul_comm,
      ← Matrix.mul_assoc g.val g.valᴴ (Xᴴ * X), hu, Matrix.one_mul]
  have hsq : ‖matToEuc (X * g.val)‖ ^ 2 = ‖matToEuc X‖ ^ 2 := by
    rw [matToEuc_norm_sq_eq_re_trace, matToEuc_norm_sq_eq_re_trace, htr]
  nlinarith [norm_nonneg (matToEuc (X * g.val)), norm_nonneg (matToEuc X)]

theorem norm_conjAct {N : ℕ} (g h : GaugeGroup N) (v : MatEuc N) :
    ‖conjAct g h v‖ = ‖v‖ := by
  unfold conjAct
  rw [matToEuc_norm_mul_right, matToEuc_norm_mul_left, matToEuc_eucToMat]

theorem matToEuc_norm_conjTranspose {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) :
    ‖matToEuc Xᴴ‖ = ‖matToEuc X‖ := by
  have hsq : ‖matToEuc Xᴴ‖ ^ 2 = ‖matToEuc X‖ ^ 2 := by
    rw [matToEuc_norm_sq, matToEuc_norm_sq, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp [Matrix.conjTranspose_apply]
  nlinarith [norm_nonneg (matToEuc Xᴴ), norm_nonneg (matToEuc X)]

theorem matToEuc_norm_unitary {N : ℕ} (g : GaugeGroup N) :
    ‖matToEuc g.val‖ ^ 2 = (N : ℝ) := by
  have hu : g.valᴴ * g.val = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp g.property).1
    rwa [Matrix.star_eq_conjTranspose] at h
  rw [matToEuc_norm_sq_eq_re_trace, hu, Matrix.trace_one]
  simp

theorem inner_matToEuc_conjTranspose {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (v : MatEuc N) :
    ⟪matToEuc Aᴴ, v⟫_ℂ = (A * eucToMat v).trace := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, matToEuc, eucToMat,
    Pi.star_apply, Matrix.conjTranspose_apply, star_star]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem abs_re_trace_mul_le {N : ℕ} (A : GaugeGroup N) (v : MatEuc N) :
    |((A.val * eucToMat v).trace).re| ^ 2 ≤ (N : ℝ) * ‖v‖ ^ 2 := by
  have hcs : ‖(A.val * eucToMat v).trace‖ ≤ ‖matToEuc A.val‖ * ‖v‖ := by
    rw [← inner_matToEuc_conjTranspose, ← matToEuc_norm_conjTranspose A.val]
    exact norm_inner_le_norm _ _
  have hre : |((A.val * eucToMat v).trace).re| ≤ ‖matToEuc A.val‖ * ‖v‖ :=
    (Complex.abs_re_le_norm _).trans hcs
  have hsq : |((A.val * eucToMat v).trace).re| ^ 2 ≤ (‖matToEuc A.val‖ * ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hre 2
  rw [mul_pow, matToEuc_norm_unitary] at hsq
  exact hsq

end HilbertSchmidt

section SlabGeometry

abbrev SpDir (ν : Fin 4) : Type := { α : Fin 4 // α ≠ ν }

abbrev SpEdge (L : ℕ) (ν : Fin 4) : Type := { e : Edge 4 L // e.2 ≠ ν }

abbrev SlabSite (L : ℕ) (ν : Fin 4) : Type := { x : Site 4 L // x ν = 0 }

abbrev SlabPlaqIdx (L : ℕ) (ν : Fin 4) : Type := SlabSite L ν × SpDir ν

local instance (ν : Fin 4) : Fintype (SpDir ν) := inferInstance
local instance (L : ℕ) [NeZero L] (ν : Fin 4) : Fintype (SpEdge L ν) := inferInstance
local instance (L : ℕ) [NeZero L] (ν : Fin 4) : Fintype (SlabSite L ν) := inferInstance
local instance (L : ℕ) [NeZero L] (ν : Fin 4) : Fintype (SlabPlaqIdx L ν) := inferInstance

theorem card_spDir (ν : Fin 4) : Fintype.card (SpDir ν) = 3 := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]

theorem card_spDir_prod_bool (ν : Fin 4) : Fintype.card (SpDir ν × Bool) = 6 := by
  rw [Fintype.card_prod, card_spDir, Fintype.card_bool]

def projSlab {L : ℕ} (ν : Fin 4) (x : Site 4 L) : SlabSite L ν :=
  ⟨Function.update x ν 0, by simp⟩

def liftSlab {L : ℕ} (ν : Fin 4) (t : ZMod L) (y : SlabSite L ν) : Site 4 L :=
  Function.update y.val ν t

@[scoped simp] theorem liftSlab_apply_self {L : ℕ} (ν : Fin 4) (t : ZMod L) (y : SlabSite L ν) :
    liftSlab ν t y ν = t := by
  simp [liftSlab]

@[scoped simp] theorem liftSlab_apply_ne {L : ℕ} (ν : Fin 4) (t : ZMod L) (y : SlabSite L ν)
    {α : Fin 4} (hα : α ≠ ν) : liftSlab ν t y α = y.val α := by
  simp [liftSlab, Function.update_of_ne hα]

@[scoped simp] theorem projSlab_liftSlab {L : ℕ} (ν : Fin 4) (t : ZMod L) (y : SlabSite L ν) :
    projSlab ν (liftSlab ν t y) = y := by
  apply Subtype.ext
  funext α
  by_cases h : α = ν
  · subst h; simp [projSlab, y.property]
  · simp [projSlab, liftSlab, Function.update_of_ne h]

@[scoped simp] theorem liftSlab_projSlab {L : ℕ} (ν : Fin 4) (x : Site 4 L) :
    liftSlab ν (x ν) (projSlab ν x) = x := by
  funext α
  by_cases h : α = ν
  · subst h; simp [liftSlab]
  · simp [liftSlab, projSlab, Function.update_of_ne h]

def slabStep {L : ℕ} {ν : Fin 4} (y : SlabSite L ν) (ρ : SpDir ν) : SlabSite L ν :=
  ⟨shift y.val ρ.val, by simp [shift, shiftBy, Function.update_of_ne ρ.property.symm, y.property]⟩

def slabUnstep {L : ℕ} {ν : Fin 4} (y : SlabSite L ν) (ρ : SpDir ν) : SlabSite L ν :=
  ⟨unshift y.val ρ.val, by simp [unshift, Function.update_of_ne ρ.property.symm, y.property]⟩

@[scoped simp] theorem slabStep_slabUnstep {L : ℕ} {ν : Fin 4} (y : SlabSite L ν) (ρ : SpDir ν) :
    slabStep (slabUnstep y ρ) ρ = y := by
  apply Subtype.ext
  exact shift_unshift y.val ρ.val

@[scoped simp] theorem slabUnstep_slabStep {L : ℕ} {ν : Fin 4} (y : SlabSite L ν) (ρ : SpDir ν) :
    slabUnstep (slabStep y ρ) ρ = y := by
  apply Subtype.ext
  exact unshift_shift y.val ρ.val

theorem liftSlab_slabStep {L : ℕ} {ν : Fin 4} (t : ZMod L) (y : SlabSite L ν) (ρ : SpDir ν) :
    liftSlab ν t (slabStep y ρ) = shift (liftSlab ν t y) ρ.val := by
  funext α
  by_cases hν : α = ν
  · subst hν
    simp [liftSlab, shift, shiftBy, Function.update_of_ne ρ.property.symm]
  · by_cases hρ : α = ρ.val
    · subst hρ
      simp [liftSlab, slabStep, shift, shiftBy, Function.update_of_ne hν]
    · simp [liftSlab, slabStep, shift, shiftBy, Function.update_of_ne hν, Function.update_of_ne hρ]

def slabShiftBy {L : ℕ} {ν : Fin 4} (y : SlabSite L ν) (ρ : SpDir ν) (k : ℕ) : SlabSite L ν :=
  ⟨shiftBy y.val ρ.val k, by simp [shiftBy, Function.update_of_ne ρ.property.symm, y.property]⟩

def edgeEquivSlab (L : ℕ) (ν : Fin 4) :
    Edge 4 L ≃ SpEdge L ν ⊕ (ZMod L × SlabSite L ν) where
  toFun e := if h : e.2 ≠ ν then Sum.inl ⟨e, h⟩ else Sum.inr (e.1 ν, projSlab ν e.1)
  invFun
    | Sum.inl e => e.val
    | Sum.inr (t, y) => (liftSlab ν t y, ν)
  left_inv e := by
    by_cases h : e.2 ≠ ν
    · simp [h]
    · have he : e.2 = ν := not_not.mp h
      simp [liftSlab_projSlab, Prod.ext_iff, he]
  right_inv s := by
    rcases s with ⟨e, he⟩ | ⟨t, y⟩
    · simp [he]
    · simp

def combineConfig {N L : ℕ} {ν : Fin 4}
    (Usp : ConfigSpace N (SpEdge L ν))
    (G : ZMod L → ConfigSpace N (SlabSite L ν)) : ConfigSpace N (Edge 4 L) :=
  fun e => if h : e.2 ≠ ν then Usp ⟨e, h⟩ else G (e.1 ν) (projSlab ν e.1)

@[scoped simp] theorem combineConfig_temporal {N L : ℕ} {ν : Fin 4}
    (Usp : ConfigSpace N (SpEdge L ν)) (G : ZMod L → ConfigSpace N (SlabSite L ν))
    (t : ZMod L) (y : SlabSite L ν) :
    combineConfig Usp G (liftSlab ν t y, ν) = G t y := by
  simp [combineConfig]

def slabPlaq {L : ℕ} (ν : Fin 4) (t : ZMod L) (p : SlabPlaqIdx L ν) : TorusPlaq 4 L :=
  (liftSlab ν t p.1, planeOf ν p.2.val p.2.property.symm)

theorem slabPlaq_injective {L : ℕ} (ν : Fin 4) :
    Function.Injective (fun tp : ZMod L × SlabPlaqIdx L ν => slabPlaq ν tp.1 tp.2) := by
  rintro ⟨t₁, y₁, ρ₁⟩ ⟨t₂, y₂, ρ₂⟩ h
  have hsite : liftSlab ν t₁ y₁ = liftSlab ν t₂ y₂ := congrArg Prod.fst h
  have hdir : planeOf ν ρ₁.val ρ₁.property.symm = planeOf ν ρ₂.val ρ₂.property.symm :=
    congrArg Prod.snd h
  have ht : t₁ = t₂ := by
    have := congrFun hsite ν
    simpa using this
  have hy : y₁ = y₂ := by
    have := congrArg (projSlab ν) hsite
    simpa using this
  have hρ : ρ₁ = ρ₂ := by
    apply Subtype.ext
    have hpair : (min ν ρ₁.val, max ν ρ₁.val) = (min ν ρ₂.val, max ν ρ₂.val) :=
      congrArg Subtype.val hdir
    have hmin := congrArg Prod.fst hpair
    have hmax := congrArg Prod.snd hpair
    rcases lt_or_gt_of_ne ρ₁.property with h1 | h1 <;>
      rcases lt_or_gt_of_ne ρ₂.property with h2 | h2
    · rw [min_eq_right h1.le, min_eq_right h2.le] at hmin; exact hmin
    · rw [min_eq_right h1.le, min_eq_left h2.le] at hmin; exact absurd hmin ρ₁.property
    · rw [min_eq_left h1.le, min_eq_right h2.le] at hmin; exact absurd hmin.symm ρ₂.property
    · rw [max_eq_right h1.le, max_eq_right h2.le] at hmax; exact hmax
  subst ht hy hρ
  rfl

def isSpatialPlaq {L : ℕ} (ν : Fin 4) (p : TorusPlaq 4 L) : Bool :=
  decide (p.2.val.1 ≠ ν ∧ p.2.val.2 ≠ ν)

theorem spatialPlaq_holonomy_indep {N L : ℕ} {ν : Fin 4}
    (Usp : ConfigSpace N (SpEdge L ν))
    (G₁ G₂ : ZMod L → ConfigSpace N (SlabSite L ν))
    (p : TorusPlaq 4 L) (hp : isSpatialPlaq ν p = true) :
    plaqHolonomy (combineConfig Usp G₁) (plaqTuple p) =
      plaqHolonomy (combineConfig Usp G₂) (plaqTuple p) := by
  have ⟨h1, h2⟩ : p.2.val.1 ≠ ν ∧ p.2.val.2 ≠ ν := by
    simpa [isSpatialPlaq] using hp
  unfold plaqHolonomy plaqTuple edgeFactor
  simp [combineConfig, h1, h2]

theorem slabPlaq_holonomy_eq {N L : ℕ} {ν : Fin 4}
    (Usp : ConfigSpace N (SpEdge L ν))
    (G₁ G₂ : ZMod L → ConfigSpace N (SlabSite L ν))
    (t : ZMod L) (p : SlabPlaqIdx L ν) (hG : G₁ t = G₂ t) :
    plaqHolonomy (combineConfig Usp G₁) (plaqTuple (slabPlaq ν t p)) =
      plaqHolonomy (combineConfig Usp G₂) (plaqTuple (slabPlaq ν t p)) := by
  rcases p with ⟨y, ρ⟩
  have hshift : shift (liftSlab ν t y) ρ.val = liftSlab ν t (slabStep y ρ) :=
    (liftSlab_slabStep t y ρ).symm
  rcases lt_or_gt_of_ne ρ.property with hlt | hgt
  · have hpl : slabPlaq ν t (y, ρ) = (liftSlab ν t y, ⟨(ρ.val, ν), hlt⟩) := by
      unfold slabPlaq
      rw [planeOf_of_gt hlt]
    rw [hpl]
    unfold plaqHolonomy plaqTuple edgeFactor
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hshift,
      combineConfig, ρ.property, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceDIte,
      ite_true, ite_false, Bool.false_eq_true, liftSlab_apply_self, projSlab_liftSlab, hG]
  · have hpl : slabPlaq ν t (y, ρ) = (liftSlab ν t y, ⟨(ν, ρ.val), hgt⟩) := by
      unfold slabPlaq
      rw [planeOf_of_lt hgt]
    rw [hpl]
    unfold plaqHolonomy plaqTuple edgeFactor
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hshift,
      combineConfig, ρ.property, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceDIte,
      ite_true, ite_false, Bool.false_eq_true, liftSlab_apply_self, projSlab_liftSlab, hG]

theorem slabPlaq_center_invariant {N L : ℕ} (hN : 0 < N) {ν : Fin 4}
    (Usp : ConfigSpace N (SpEdge L ν)) (t : ZMod L) (p : SlabPlaqIdx L ν)
    (g : ConfigSpace N (SlabSite L ν)) (K : Finset (SlabSite L ν))
    (hK : p.1 ∈ K ↔ slabStep p.1 p.2 ∈ K) :
    let g' : ConfigSpace N (SlabSite L ν) := fun z =>
      if z ∈ K then centerSU N hN * g z else g z
    plaqHolonomy (combineConfig Usp (fun _ => g')) (plaqTuple (slabPlaq ν t p)) =
      plaqHolonomy (combineConfig Usp (fun _ => g)) (plaqTuple (slabPlaq ν t p)) := by
  intro g'
  rcases p with ⟨y, ρ⟩
  have hshift : shift (liftSlab ν t y) ρ.val = liftSlab ν t (slabStep y ρ) :=
    (liftSlab_slabStep t y ρ).symm
  by_cases hy : y ∈ K
  · have hy' : slabStep y ρ ∈ K := hK.mp hy
    have hg1 : g' y = centerSU N hN * g y := by simp [g', hy]
    have hg2 : g' (slabStep y ρ) = centerSU N hN * g (slabStep y ρ) := by simp [g', hy']
    set z := centerSU N hN
    rcases lt_or_gt_of_ne ρ.property with hlt | hgt
    · have hpl : slabPlaq ν t (y, ρ) = (liftSlab ν t y, ⟨(ρ.val, ν), hlt⟩) := by
        unfold slabPlaq; rw [planeOf_of_gt hlt]
      rw [hpl]
      unfold plaqHolonomy plaqTuple edgeFactor
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hshift,
        combineConfig, ρ.property, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceDIte,
        ite_true, ite_false, Bool.false_eq_true, projSlab_liftSlab, hg1, hg2]
      set u0 := Usp ⟨(liftSlab ν t y, ρ.val), ρ.property⟩
      set u2 := Usp ⟨(shift (liftSlab ν t y) ν, ρ.val), ρ.property⟩
      have hcz1 : z * g (slabStep y ρ) = g (slabStep y ρ) * z := centerSU_commute N hN _
      have hcz2 : z * u2⁻¹ = u2⁻¹ * z := centerSU_commute N hN _
      have hcz3 : z * (g y)⁻¹ = (g y)⁻¹ * z := centerSU_commute N hN _
      rw [hcz1, _root_.mul_inv_rev]
      calc u0 * (g (slabStep y ρ) * z) * u2⁻¹ * ((g y)⁻¹ * z⁻¹)
          = u0 * g (slabStep y ρ) * (z * u2⁻¹) * (g y)⁻¹ * z⁻¹ := by group
        _ = u0 * g (slabStep y ρ) * (u2⁻¹ * z) * (g y)⁻¹ * z⁻¹ := by rw [hcz2]
        _ = u0 * g (slabStep y ρ) * u2⁻¹ * (z * (g y)⁻¹) * z⁻¹ := by group
        _ = u0 * g (slabStep y ρ) * u2⁻¹ * ((g y)⁻¹ * z) * z⁻¹ := by rw [hcz3]
        _ = u0 * g (slabStep y ρ) * u2⁻¹ * (g y)⁻¹ := by group
    · have hpl : slabPlaq ν t (y, ρ) = (liftSlab ν t y, ⟨(ν, ρ.val), hgt⟩) := by
        unfold slabPlaq; rw [planeOf_of_lt hgt]
      rw [hpl]
      unfold plaqHolonomy plaqTuple edgeFactor
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hshift,
        combineConfig, ρ.property, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceDIte,
        ite_true, ite_false, Bool.false_eq_true, projSlab_liftSlab, hg1, hg2]
      set u1 := Usp ⟨(shift (liftSlab ν t y) ν, ρ.val), ρ.property⟩
      set u3 := Usp ⟨(liftSlab ν t y, ρ.val), ρ.property⟩
      have hcz1 : z * g y = g y * z := centerSU_commute N hN _
      have hcz2 : z * u1 = u1 * z := centerSU_commute N hN _
      have hcz3 : z * (g (slabStep y ρ))⁻¹ = (g (slabStep y ρ))⁻¹ * z := centerSU_commute N hN _
      rw [hcz1, _root_.mul_inv_rev]
      calc g y * z * u1 * ((g (slabStep y ρ))⁻¹ * z⁻¹) * u3⁻¹
          = g y * (z * u1) * (g (slabStep y ρ))⁻¹ * z⁻¹ * u3⁻¹ := by group
        _ = g y * (u1 * z) * (g (slabStep y ρ))⁻¹ * z⁻¹ * u3⁻¹ := by rw [hcz2]
        _ = g y * u1 * (z * (g (slabStep y ρ))⁻¹) * z⁻¹ * u3⁻¹ := by group
        _ = g y * u1 * ((g (slabStep y ρ))⁻¹ * z) * z⁻¹ * u3⁻¹ := by rw [hcz3]
        _ = g y * u1 * (g (slabStep y ρ))⁻¹ * u3⁻¹ := by group
  · have hy' : slabStep y ρ ∉ K := fun h => hy (hK.mpr h)
    have hg1 : g' y = g y := by simp [g', hy]
    have hg2 : g' (slabStep y ρ) = g (slabStep y ρ) := by simp [g', hy']
    rcases lt_or_gt_of_ne ρ.property with hlt | hgt
    · have hpl : slabPlaq ν t (y, ρ) = (liftSlab ν t y, ⟨(ρ.val, ν), hlt⟩) := by
        unfold slabPlaq; rw [planeOf_of_gt hlt]
      rw [hpl]
      unfold plaqHolonomy plaqTuple edgeFactor
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hshift,
        combineConfig, ρ.property, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceDIte,
        ite_true, ite_false, Bool.false_eq_true, projSlab_liftSlab, hg1, hg2]
    · have hpl : slabPlaq ν t (y, ρ) = (liftSlab ν t y, ⟨(ν, ρ.val), hgt⟩) := by
        unfold slabPlaq; rw [planeOf_of_lt hgt]
      rw [hpl]
      unfold plaqHolonomy plaqTuple edgeFactor
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hshift,
        combineConfig, ρ.property, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceDIte,
        ite_true, ite_false, Bool.false_eq_true, projSlab_liftSlab, hg1, hg2]

end SlabGeometry

section SlabPercolation

def zmodDist {L : ℕ} [NeZero L] (u v : ZMod L) : ℕ :=
  min (v - u).val (u - v).val

theorem zmodDist_self {L : ℕ} [NeZero L] (u : ZMod L) : zmodDist u u = 0 := by
  simp [zmodDist]

theorem zmodDist_symm {L : ℕ} [NeZero L] (u v : ZMod L) : zmodDist u v = zmodDist v u := by
  simp [zmodDist, min_comm]

theorem zmodDist_add_one {L : ℕ} [NeZero L] (u : ZMod L) : zmodDist u (u + 1) ≤ 1 := by
  unfold zmodDist
  have h1 : (u + 1 - u).val ≤ 1 := by
    rw [add_sub_cancel_left]
    rcases eq_or_ne L 1 with rfl | hL1
    · have h10 : (1 : ZMod 1) = 0 := Subsingleton.elim _ _
      rw [h10, ZMod.val_zero]
      omega
    · have : Fact (1 < L) := ⟨by have := NeZero.pos L; omega⟩
      rw [ZMod.val_one]
  exact (Nat.min_le_left _ _).trans h1

theorem zmodDist_sub_one {L : ℕ} [NeZero L] (u : ZMod L) : zmodDist u (u - 1) ≤ 1 := by
  rw [zmodDist_symm]
  have h := zmodDist_add_one (u - 1)
  rwa [sub_add_cancel] at h

theorem zmodDist_triangle {L : ℕ} [NeZero L] (u v w : ZMod L) :
    zmodDist u w ≤ zmodDist u v + zmodDist v w := by
  have hval_add : ∀ a b : ZMod L, (a + b).val ≤ a.val + b.val := fun a b => by
    rw [ZMod.val_add]
    exact Nat.mod_le _ _
  have h1 : zmodDist u w ≤ (v - u).val + (w - v).val := by
    refine (Nat.min_le_left _ _).trans ?_
    have : w - u = (v - u) + (w - v) := by ring
    rw [this]; exact hval_add _ _
  have h2 : zmodDist u w ≤ (u - v).val + (v - w).val := by
    refine (Nat.min_le_right _ _).trans ?_
    have : u - w = (u - v) + (v - w) := by ring
    rw [this]; exact hval_add _ _
  have h3 : zmodDist u w ≤ (v - u).val + (v - w).val := by
    by_cases hvw : v - w = 0
    · have : w = v := (sub_eq_zero.mp hvw).symm
      subst this; exact (Nat.min_le_left _ _).trans (Nat.le_add_right _ _)
    · by_cases hvu : v - u = 0
      · have : u = v := (sub_eq_zero.mp hvu).symm
        subst this; exact (Nat.min_le_right _ _).trans (Nat.le_add_left _ _)
      · by_cases hcmp : (v - u).val ≤ (v - w).val
        · have hsub : u - w = (v - w) - (v - u) := by ring
          have hsub_val : (u - w).val ≤ (v - w).val - (v - u).val := by
            rw [hsub]
            have hcast : ((v - w).val - (v - u).val : ℕ) < L := by
              have := ZMod.val_lt (v - w); omega
            have heq : (v - w) - (v - u) = (((v - w).val - (v - u).val : ℕ) : ZMod L) := by
              rw [Nat.cast_sub hcmp, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
            rw [heq, ZMod.val_natCast_of_lt hcast]
          exact (Nat.min_le_right _ _).trans (hsub_val.trans (by omega))
        · have hcmp' : (v - w).val ≤ (v - u).val := Nat.le_of_not_ge hcmp
          have hsub : w - u = (v - u) - (v - w) := by ring
          have hsub_val : (w - u).val ≤ (v - u).val - (v - w).val := by
            rw [hsub]
            have hcast : ((v - u).val - (v - w).val : ℕ) < L := by
              have := ZMod.val_lt (v - u); omega
            have heq : (v - u) - (v - w) = (((v - u).val - (v - w).val : ℕ) : ZMod L) := by
              rw [Nat.cast_sub hcmp', ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
            rw [heq, ZMod.val_natCast_of_lt hcast]
          exact (Nat.min_le_left _ _).trans (hsub_val.trans (by omega))
  have h4 : zmodDist u w ≤ (u - v).val + (w - v).val := by
    by_cases hcmp : (u - v).val ≤ (w - v).val
    · have hsub : w - u = (w - v) - (u - v) := by ring
      have hcast : ((w - v).val - (u - v).val : ℕ) < L := by
        have := ZMod.val_lt (w - v); omega
      have heq : (w - v) - (u - v) = (((w - v).val - (u - v).val : ℕ) : ZMod L) := by
        rw [Nat.cast_sub hcmp, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      have hsub_val : (w - u).val = (w - v).val - (u - v).val := by
        rw [hsub, heq, ZMod.val_natCast_of_lt hcast]
      exact (Nat.min_le_left _ _).trans (by omega)
    · have hcmp' : (w - v).val ≤ (u - v).val := Nat.le_of_not_ge hcmp
      have hsub : u - w = (u - v) - (w - v) := by ring
      have hcast : ((u - v).val - (w - v).val : ℕ) < L := by
        have := ZMod.val_lt (u - v); omega
      have heq : (u - v) - (w - v) = (((u - v).val - (w - v).val : ℕ) : ZMod L) := by
        rw [Nat.cast_sub hcmp', ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      have hsub_val : (u - w).val = (u - v).val - (w - v).val := by
        rw [hsub, heq, ZMod.val_natCast_of_lt hcast]
      exact (Nat.min_le_right _ _).trans (by omega)
  unfold zmodDist
  rcases le_total (v - u).val (u - v).val with huv | huv <;>
    rcases le_total (w - v).val (v - w).val with hvw | hvw
  · rw [min_eq_left huv, min_eq_left hvw]; exact h1
  · rw [min_eq_left huv, min_eq_right hvw]; exact h3
  · rw [min_eq_right huv, min_eq_left hvw]; exact h4
  · rw [min_eq_right huv, min_eq_right hvw]; exact h2

theorem zmodDist_shift_eq {L : ℕ} [NeZero L] (u : ZMod L) (R : ℕ) (hR : 2 * R ≤ L) :
    zmodDist u (u + (R : ZMod L)) = R := by
  have hRL : R < L := by
    rcases Nat.eq_zero_or_pos R with rfl | hRpos
    · exact NeZero.pos L
    · omega
  unfold zmodDist
  have h1 : (u + (R : ZMod L) - u).val = R := by
    rw [add_sub_cancel_left, ZMod.val_natCast_of_lt hRL]
  have h2 : (u - (u + (R : ZMod L))).val = (-(R : ZMod L)).val := by
    congr 1; ring
  rw [h1, h2]
  by_cases hR0 : (R : ZMod L) = 0
  · have : R = 0 := by
      have := congrArg ZMod.val hR0
      rwa [ZMod.val_natCast_of_lt hRL, ZMod.val_zero] at this
    subst this; simp
  · rw [ZMod.neg_val]
    simp only [hR0, ↓reduceIte, ZMod.val_natCast_of_lt hRL]
    omega

def slabMove {L : ℕ} {ν : Fin 4} (y : SlabSite L ν) (d : SpDir ν × Bool) : SlabSite L ν :=
  if d.2 then slabStep y d.1 else slabUnstep y d.1

def slabMovePlaq {L : ℕ} {ν : Fin 4} (y : SlabSite L ν) (d : SpDir ν × Bool) : SlabPlaqIdx L ν :=
  if d.2 then (y, d.1) else (slabUnstep y d.1, d.1)

theorem slabMove_zmodDist_le {L : ℕ} [NeZero L] {ν : Fin 4} (μ : SpDir ν)
    (y : SlabSite L ν) (d : SpDir ν × Bool) :
    zmodDist (y.val μ.val) ((slabMove y d).val μ.val) ≤ 1 := by
  rcases d with ⟨ρ, b⟩
  by_cases hμ : μ.val = ρ.val
  · cases b
    · simp only [slabMove, Bool.false_eq_true, ite_false, slabUnstep, unshift, hμ,
        Function.update_self]
      exact zmodDist_sub_one _
    · simp only [slabMove, ite_true, slabStep, shift, shiftBy, hμ, Function.update_self,
        Nat.cast_one]
      exact zmodDist_add_one _
  · cases b
    · simp [slabMove, slabUnstep, unshift, Function.update_of_ne hμ, zmodDist_self]
    · simp [slabMove, slabStep, shift, shiftBy, Function.update_of_ne hμ, zmodDist_self]

def walkVertex {L : ℕ} {ν : Fin 4} (a : SlabSite L ν) :
    ∀ {n : ℕ}, (Fin n → SpDir ν × Bool) → Fin (n + 1) → SlabSite L ν
  | 0, _, _ => a
  | _ + 1, s, i =>
      i.cases a (fun j => walkVertex (slabMove a (s 0)) (fun k => s k.succ) j)

theorem walkVertex_zero {L : ℕ} {ν : Fin 4} (a : SlabSite L ν)
    {n : ℕ} (s : Fin n → SpDir ν × Bool) :
    walkVertex a s 0 = a := by
  cases n <;> rfl

theorem walkVertex_succ {L : ℕ} {ν : Fin 4} (a : SlabSite L ν)
    {n : ℕ} (s : Fin n → SpDir ν × Bool) (k : Fin n) :
    walkVertex a s k.succ = slabMove (walkVertex a s k.castSucc) (s k) := by
  induction n generalizing a with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    refine Fin.cases ?_ ?_ k
    · change walkVertex (slabMove a (s 0)) (fun k => s k.succ) 0 =
        slabMove (walkVertex a s 0) (s 0)
      rw [walkVertex_zero, walkVertex_zero]
    · intro j
      simpa [walkVertex] using ih (slabMove a (s 0)) (fun r => s r.succ) j

theorem walkVertex_zmodDist_le {L : ℕ} [NeZero L] {ν : Fin 4} (μ : SpDir ν)
    (a : SlabSite L ν) {n : ℕ} (s : Fin n → SpDir ν × Bool) (i : Fin (n + 1)) :
    zmodDist (a.val μ.val) ((walkVertex a s i).val μ.val) ≤ i.val := by
  induction n generalizing a with
  | zero =>
    have hi : i = 0 := Fin.ext (by omega)
    subst hi
    simp [walkVertex, zmodDist_self]
  | succ m ih =>
    refine Fin.cases ?_ ?_ i
    · simp [walkVertex, zmodDist_self]
    · intro j
      have h1 := slabMove_zmodDist_le μ a (s 0)
      have h2 := ih (slabMove a (s 0)) (fun k => s k.succ) j
      have htr := zmodDist_triangle (a.val μ.val) ((slabMove a (s 0)).val μ.val)
        ((walkVertex (slabMove a (s 0)) (fun k => s k.succ) j).val μ.val)
      have hle : zmodDist (a.val μ.val)
          ((walkVertex (slabMove a (s 0)) (fun k => s k.succ) j).val μ.val) ≤ j.val + 1 := by
        have := htr.trans (Nat.add_le_add h1 h2); omega
      simpa [walkVertex] using hle

def walkPlaqs {L : ℕ} {ν : Fin 4} (a : SlabSite L ν) {n : ℕ}
    (s : Fin n → SpDir ν × Bool) : Finset (SlabPlaqIdx L ν) :=
  Finset.univ.image fun k : Fin n => slabMovePlaq (walkVertex a s k.castSucc) (s k)

theorem walkPlaqs_card_of_injective {L : ℕ} {ν : Fin 4} (a : SlabSite L ν) {n : ℕ}
    (s : Fin n → SpDir ν × Bool) (hinj : Function.Injective (walkVertex a s)) :
    (walkPlaqs a s).card = n := by
  unfold walkPlaqs
  rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro j k hjk
  change slabMovePlaq (walkVertex a s j.castSucc) (s j) =
    slabMovePlaq (walkVertex a s k.castSucc) (s k) at hjk
  have hpair : ∀ (x : SlabSite L ν) (d : SpDir ν × Bool),
      ({(slabMovePlaq x d).1, slabStep (slabMovePlaq x d).1 (slabMovePlaq x d).2} :
        Set (SlabSite L ν)) = {x, slabMove x d} := by
    intro x ⟨ρ, b⟩
    cases b
    · simp [slabMovePlaq, slabMove, Set.pair_comm]
    · simp [slabMovePlaq, slabMove]
  have heq_set : ({walkVertex a s j.castSucc, walkVertex a s j.succ} : Set (SlabSite L ν)) =
      {walkVertex a s k.castSucc, walkVertex a s k.succ} := by
    rw [walkVertex_succ, walkVertex_succ, ← hpair, ← hpair, hjk]
  have hmem : walkVertex a s j.castSucc ∈ ({walkVertex a s k.castSucc, walkVertex a s k.succ} :
      Set (SlabSite L ν)) := by
    rw [← heq_set]; exact Set.mem_insert _ _
  have hmem2 : walkVertex a s j.succ ∈ ({walkVertex a s k.castSucc, walkVertex a s k.succ} :
      Set (SlabSite L ν)) := by
    rw [← heq_set]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  rcases hmem with h1 | h1
  · exact Fin.castSucc_injective _ (hinj h1)
  · have hj1 : j.castSucc = k.succ := hinj h1
    rcases hmem2 with h2 | h2
    · have hj2 : j.succ = k.castSucc := hinj h2
      have hv1 := congrArg Fin.val hj1
      have hv2 := congrArg Fin.val hj2
      simp only [Fin.val_castSucc, Fin.val_succ] at hv1 hv2
      omega
    · have hj2 : j.succ = k.succ := hinj h2
      have hv1 := congrArg Fin.val hj1
      have hv2 := congrArg Fin.val hj2
      simp only [Fin.val_castSucc, Fin.val_succ] at hv1 hv2
      omega

theorem walkVertex_snoc_castSucc {L : ℕ} {ν : Fin 4} (a : SlabSite L ν)
    {n : ℕ} (s : Fin n → SpDir ν × Bool) (d : SpDir ν × Bool) (i : Fin (n + 1)) :
    walkVertex a (Fin.snoc s d) i.castSucc = walkVertex a s i := by
  induction n generalizing a with
  | zero =>
    have hi : i = 0 := Fin.ext (by omega)
    subst hi
    change walkVertex a (Fin.snoc s d) 0 = walkVertex a s 0
    rw [walkVertex_zero, walkVertex_zero]
  | succ m ih =>
    refine Fin.cases ?_ ?_ i
    · change walkVertex a (Fin.snoc s d) 0 = walkVertex a s 0
      rw [walkVertex_zero, walkVertex_zero]
    · intro j
      have hs0 : (Fin.snoc s d : Fin (m + 2) → SpDir ν × Bool) 0 = s 0 := by
        simp
      have htail : (fun k : Fin (m + 1) => (Fin.snoc s d : Fin (m + 2) → SpDir ν × Bool) k.succ) =
          Fin.snoc (fun k : Fin m => s k.succ) d := by
        funext k
        refine Fin.lastCases ?_ ?_ k
        · change (Fin.snoc s d : Fin (m + 2) → SpDir ν × Bool) (Fin.last (m + 1)) =
            (Fin.snoc (fun k : Fin m => s k.succ) d : Fin (m + 1) → SpDir ν × Bool) (Fin.last m)
          rw [Fin.snoc_last, Fin.snoc_last]
        · intro r
          change (Fin.snoc s d : Fin (m + 2) → SpDir ν × Bool) r.succ.castSucc =
            (Fin.snoc (fun k : Fin m => s k.succ) d : Fin (m + 1) → SpDir ν × Bool) r.castSucc
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      change walkVertex (slabMove a ((Fin.snoc s d : Fin (m + 2) → SpDir ν × Bool) 0))
          (fun k => (Fin.snoc s d : Fin (m + 2) → SpDir ν × Bool) k.succ) j.castSucc =
        walkVertex (slabMove a (s 0)) (fun k => s k.succ) j
      rw [hs0, htail]
      exact ih (slabMove a (s 0)) (fun k => s k.succ) j

def activeAdj {L : ℕ} {ν : Fin 4} (C : Finset (SlabPlaqIdx L ν))
    (y z : SlabSite L ν) : Prop :=
  ∃ d : SpDir ν × Bool, slabMove y d = z ∧ slabMovePlaq y d ∈ C

theorem activeAdj_symm {L : ℕ} {ν : Fin 4} (C : Finset (SlabPlaqIdx L ν))
    {y z : SlabSite L ν} (h : activeAdj C y z) : activeAdj C z y := by
  obtain ⟨⟨ρ, b⟩, hmv, hmem⟩ := h
  cases b
  · refine ⟨(ρ, true), ?_, ?_⟩
    · simp only [slabMove, Bool.false_eq_true, ite_false] at hmv
      simp [slabMove, ← hmv]
    · simp only [slabMove, Bool.false_eq_true, ite_false] at hmv
      simpa [slabMovePlaq, ← hmv] using hmem
  · refine ⟨(ρ, false), ?_, ?_⟩
    · simp only [slabMove, ite_true] at hmv
      simp [slabMove, ← hmv]
    · simp only [slabMove, ite_true] at hmv
      simpa [slabMovePlaq, ← hmv] using hmem

def ActiveConn {L : ℕ} {ν : Fin 4} (C : Finset (SlabPlaqIdx L ν))
    (a b : SlabSite L ν) : Prop :=
  Relation.ReflTransGen (activeAdj C) a b

theorem activeConn_iff_exists_simple_walk {L : ℕ} {ν : Fin 4}
    (C : Finset (SlabPlaqIdx L ν)) (a b : SlabSite L ν) :
    ActiveConn C a b →
      ∃ (n : ℕ) (s : Fin n → SpDir ν × Bool),
        walkVertex a s (Fin.last n) = b ∧
        Function.Injective (walkVertex a s) ∧
        walkPlaqs a s ⊆ C := by
  intro hconn
  have hex : ∃ (n : ℕ) (s : Fin n → SpDir ν × Bool),
      walkVertex a s (Fin.last n) = b ∧ walkPlaqs a s ⊆ C := by
    induction hconn with
    | refl =>
      refine ⟨0, Fin.elim0, rfl, ?_⟩
      simp [walkPlaqs]
    | tail _ hadj ih =>
      obtain ⟨n, s, hend, hsub⟩ := ih
      obtain ⟨d, hmv, hmem⟩ := hadj
      let s' : Fin (n + 1) → SpDir ν × Bool := Fin.snoc s d
      refine ⟨n + 1, s', ?_, ?_⟩
      · have hlast := walkVertex_succ a s' (Fin.last n)
        rw [walkVertex_snoc_castSucc a s d (Fin.last n), hend] at hlast
        have hsd : s' (Fin.last n) = d := by simp [s']
        rw [hsd, hmv] at hlast
        exact hlast
      · intro p hp
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hp
        refine Fin.lastCases ?_ ?_ k
        · rw [walkVertex_snoc_castSucc a s d (Fin.last n), hend]
          have hsd : s' (Fin.last n) = d := by simp [s']
          rw [hsd]
          exact hmem
        · intro r
          rw [walkVertex_snoc_castSucc a s d r.castSucc]
          have hsr : s' r.castSucc = s r := by simp [s']
          rw [hsr]
          exact hsub (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)
  classical
  let P : ℕ → Prop := fun n => ∃ s : Fin n → SpDir ν × Bool,
    walkVertex a s (Fin.last n) = b ∧ walkPlaqs a s ⊆ C
  have hP : ∃ n, P n := hex
  let n₀ := Nat.find hP
  obtain ⟨s₀, hend₀, hsub₀⟩ := Nat.find_spec hP
  have hno_loop : ∀ i j : Fin (n₀ + 1), i < j → walkVertex a s₀ i = walkVertex a s₀ j → False := by
    intro i j hlt hij
    have hi_lt : i.val < n₀ + 1 := i.isLt
    have hj_lt : j.val < n₀ + 1 := j.isLt
    have hltv : i.val < j.val := hlt
    let m : ℕ := n₀ - (j.val - i.val)
    have hm_lt : m < n₀ := by omega
    have hm_add : m + (j.val - i.val) = n₀ := by omega
    let s₁ : Fin m → SpDir ν × Bool := fun k =>
      if hk : k.val < i.val then s₀ ⟨k.val, by omega⟩
      else s₀ ⟨k.val + (j.val - i.val), by omega⟩
    have hw_nat : ∀ (r : ℕ) (hr : r < m + 1),
        walkVertex a s₁ ⟨r, hr⟩ =
          if hri : r < i.val then walkVertex a s₀ ⟨r, by omega⟩
          else walkVertex a s₀ ⟨r + (j.val - i.val), by omega⟩ := by
      intro r
      induction r with
      | zero =>
        intro hr
        change walkVertex a s₁ 0 = _
        rw [walkVertex_zero]
        by_cases hi0 : 0 < i.val
        · simp [hi0, walkVertex_zero]
        · have hi_eq : i = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
          simp only [hi0, ↓reduceDIte, zero_add]
          have hj_eq : (⟨j.val - i.val, by omega⟩ : Fin (n₀ + 1)) = j := by
            apply Fin.ext; simp [hi_eq]
          rw [hj_eq, ← hij, hi_eq, walkVertex_zero]
      | succ r ih =>
        intro hr
        let kprev : Fin m := ⟨r, by omega⟩
        have hstep1 : walkVertex a s₁ ⟨r + 1, hr⟩ =
            slabMove (walkVertex a s₁ ⟨r, by omega⟩) (s₁ kprev) :=
          walkVertex_succ a s₁ kprev
        rw [hstep1, ih (by omega)]
        by_cases hri : r < i.val
        · simp only [hri, ↓reduceDIte, kprev, s₁]
          have hstep0 := walkVertex_succ a s₀ ⟨r, by omega⟩
          change slabMove (walkVertex a s₀ (⟨r, by omega⟩ : Fin n₀).castSucc)
            (s₀ ⟨r, by omega⟩) = _
          rw [← hstep0]
          by_cases hr1 : r + 1 < i.val
          · simp [hr1]
          · have hri_eq : r + 1 = i.val := by omega
            have hi_eq : (⟨r, by omega⟩ : Fin n₀).succ = i := Fin.ext hri_eq
            have hj_eq : (⟨r + 1 + (j.val - i.val), by omega⟩ : Fin (n₀ + 1)) = j :=
              Fin.ext (by dsimp only; omega)
            simp only [hr1, ↓reduceDIte]
            rw [hi_eq, hj_eq, hij]
        · simp only [hri, ↓reduceDIte, kprev, s₁]
          have hr1 : ¬ (r + 1 < i.val) := by omega
          simp only [hr1, ↓reduceDIte]
          have hstep0 := walkVertex_succ a s₀ ⟨r + (j.val - i.val), by omega⟩
          change slabMove (walkVertex a s₀ (⟨r + (j.val - i.val), by omega⟩ : Fin n₀).castSucc)
            (s₀ ⟨r + (j.val - i.val), by omega⟩) = _
          rw [← hstep0]
          congr 1
          apply Fin.ext
          simp only [Fin.val_succ]
          omega
    have hend₁ : walkVertex a s₁ (Fin.last m) = b := by
      have h := hw_nat m (Nat.lt_succ_self m)
      have hnot : ¬ (m < i.val) := by omega
      simp only [hnot, ↓reduceDIte] at h
      have hlast_eq : (⟨m + (j.val - i.val), by omega⟩ : Fin (n₀ + 1)) = Fin.last n₀ :=
        Fin.ext hm_add
      rw [hlast_eq, hend₀] at h
      exact h
    have hsub₁ : walkPlaqs a s₁ ⊆ C := by
      intro p hp
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hp
      have h := hw_nat k.val (by omega)
      change walkVertex a s₁ k.castSucc = _ at h
      rw [h]
      by_cases hk : k.val < i.val
      · simp only [hk, ↓reduceDIte, s₁]
        exact hsub₀ (Finset.mem_image.mpr ⟨⟨k.val, by omega⟩, Finset.mem_univ _, rfl⟩)
      · simp only [hk, ↓reduceDIte, s₁]
        exact hsub₀ (Finset.mem_image.mpr
          ⟨⟨k.val + (j.val - i.val), by omega⟩, Finset.mem_univ _, rfl⟩)
    exact Nat.find_min hP hm_lt ⟨s₁, hend₁, hsub₁⟩
  refine ⟨n₀, s₀, hend₀, ?_, hsub₀⟩
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hno_loop i j hlt hij
  · exact hno_loop j i hgt hij.symm

theorem activeConn_component_closed {L : ℕ} {ν : Fin 4}
    (C : Finset (SlabPlaqIdx L ν)) (a : SlabSite L ν) (p : SlabPlaqIdx L ν) (hp : p ∈ C) :
    ActiveConn C a p.1 ↔ ActiveConn C a (slabStep p.1 p.2) := by
  constructor
  · intro h
    exact h.tail ⟨(p.2, true), rfl, by simpa [slabMovePlaq] using hp⟩
  · intro h
    exact h.tail (activeAdj_symm C ⟨(p.2, true), rfl, by simpa [slabMovePlaq] using hp⟩)

end SlabPercolation

section SlabContraction

variable {N L : ℕ} [NeZero L] {ν : Fin 4}

def slabPlaqAction (t : ZMod L) (Usp : ConfigSpace N (SpEdge L ν))
    (p : SlabPlaqIdx L ν) (g : ConfigSpace N (SlabSite L ν)) : ℝ :=
  plaqAction (plaqTuple (slabPlaq ν t p)) (combineConfig Usp (fun _ => g))

omit [NeZero L] in
theorem continuous_slabPlaqAction (t : ZMod L) (Usp : ConfigSpace N (SpEdge L ν))
    (p : SlabPlaqIdx L ν) :
    Continuous (slabPlaqAction (N := N) t Usp p) := by
  unfold slabPlaqAction
  have hc : Continuous (fun g : ConfigSpace N (SlabSite L ν) =>
      combineConfig Usp (fun _ => g)) := by
    apply continuous_pi
    intro e
    by_cases h : e.2 ≠ ν
    · have heq : (fun g : ConfigSpace N (SlabSite L ν) => combineConfig Usp (fun _ => g) e) =
          fun _ => Usp ⟨e, h⟩ := funext fun _ => by unfold combineConfig; split_ifs; rfl
      rw [heq]; exact continuous_const
    · have heq : (fun g : ConfigSpace N (SlabSite L ν) => combineConfig Usp (fun _ => g) e) =
          fun g => g (projSlab ν e.1) := funext fun _ => by unfold combineConfig; split_ifs; rfl
      rw [heq]; exact continuous_apply (projSlab ν e.1)
  exact (continuous_plaqAction _).comp hc

def slabAction (t : ZMod L) (Usp : ConfigSpace N (SpEdge L ν))
    (g : ConfigSpace N (SlabSite L ν)) : ℝ :=
  ∑ p : SlabPlaqIdx L ν, slabPlaqAction t Usp p g

theorem continuous_slabAction (t : ZMod L) (Usp : ConfigSpace N (SpEdge L ν)) :
    Continuous (slabAction (N := N) t Usp) :=
  continuous_finsetSum _ fun p _ => continuous_slabPlaqAction t Usp p

def slabWeight (t : ZMod L) (Usp : ConfigSpace N (SpEdge L ν)) (β : ℝ)
    (g : ConfigSpace N (SlabSite L ν)) : ℝ :=
  Real.exp (-β * slabAction t Usp g)

theorem slabWeight_pos (t : ZMod L) (Usp : ConfigSpace N (SpEdge L ν)) (β : ℝ)
    (g : ConfigSpace N (SlabSite L ν)) : 0 < slabWeight t Usp β g :=
  Real.exp_pos _

theorem continuous_slabWeight (t : ZMod L) (Usp : ConfigSpace N (SpEdge L ν)) (β : ℝ) :
    Continuous (slabWeight (N := N) t Usp β) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_slabAction t Usp))

def slabActWeight (t : ZMod L) (Usp : ConfigSpace N (SpEdge L ν)) (β : ℝ)
    (C : Finset (SlabPlaqIdx L ν)) (g : ConfigSpace N (SlabSite L ν)) : ℝ :=
  Real.exp (-2 * β) ^ (Fintype.card (SlabPlaqIdx L ν)) *
    ∏ p ∈ C, activity β (slabPlaqAction t Usp p g)

theorem slabActWeight_nonneg (t : ZMod L) (Usp : ConfigSpace N (SpEdge L ν))
    {β : ℝ} (hβ : 0 ≤ β) (C : Finset (SlabPlaqIdx L ν))
    (g : ConfigSpace N (SlabSite L ν)) :
    0 ≤ slabActWeight t Usp β C g := by
  apply mul_nonneg (pow_nonneg (Real.exp_pos _).le _)
  exact Finset.prod_nonneg fun p _ => activity_plaqAction_nonneg hβ _ _

theorem continuous_slabActWeight (t : ZMod L) (Usp : ConfigSpace N (SpEdge L ν)) (β : ℝ)
    (C : Finset (SlabPlaqIdx L ν)) :
    Continuous (slabActWeight (N := N) t Usp β C) := by
  unfold slabActWeight
  apply continuous_const.mul
  apply continuous_finsetProd
  intro p _
  unfold activity
  exact (Real.continuous_exp.comp
    (continuous_const.mul (continuous_const.sub (continuous_slabPlaqAction t Usp p)))).sub
    continuous_const

theorem sum_slabActWeight (t : ZMod L) (Usp : ConfigSpace N (SpEdge L ν)) (β : ℝ)
    (g : ConfigSpace N (SlabSite L ν)) :
    ∑ C ∈ (Finset.univ : Finset (SlabPlaqIdx L ν)).powerset, slabActWeight t Usp β C g =
      slabWeight t Usp β g := by
  unfold slabActWeight slabWeight slabAction
  rw [← Finset.mul_sum, ← Finset.prod_one_add, Finset.mul_sum, Real.exp_sum,
    Finset.prod_congr rfl fun p _ => weight_split β (slabPlaqAction t Usp p g),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

theorem sum_slabActWeight_superset_le (t : ZMod L) (Usp : ConfigSpace N (SpEdge L ν))
    {β : ℝ} (hβ : 0 ≤ β) (Q : Finset (SlabPlaqIdx L ν))
    (g : ConfigSpace N (SlabSite L ν)) :
    ∑ C ∈ ((Finset.univ : Finset (SlabPlaqIdx L ν)).powerset.filter fun C => Q ⊆ C),
        slabActWeight t Usp β C g ≤
      activationBound β ^ Q.card * slabWeight t Usp β g := by
  classical
  let U : Finset (SlabPlaqIdx L ν) := Finset.univ
  have hbij : (∑ C ∈ U.powerset.filter (fun C => Q ⊆ C),
        ∏ p ∈ C, activity β (slabPlaqAction t Usp p g)) =
      (∏ p ∈ Q, activity β (slabPlaqAction t Usp p g)) *
        ∏ p ∈ U \ Q, (1 + activity β (slabPlaqAction t Usp p g)) := by
    rw [Finset.prod_one_add, Finset.mul_sum]
    symm
    refine Finset.sum_bij' (fun B _ => Q ∪ B) (fun C _ => C \ Q) ?_ ?_ ?_ ?_ ?_
    · intro B hB
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
        Finset.subset_union_left⟩
    · intro C _
      exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl)
    · intro B hB
      have hdisj : Disjoint Q B := Finset.disjoint_left.mpr fun x hxQ hxB =>
        (Finset.mem_sdiff.mp ((Finset.mem_powerset.mp hB) hxB)).2 hxQ
      rw [Finset.union_sdiff_cancel_left hdisj]
    · intro C hC
      exact Finset.union_sdiff_of_subset (Finset.mem_filter.mp hC).2
    · intro B hB
      have hdisj : Disjoint Q B := Finset.disjoint_left.mpr fun x hxQ hxB =>
        (Finset.mem_sdiff.mp ((Finset.mem_powerset.mp hB) hxB)).2 hxQ
      exact (Finset.prod_union hdisj).symm
  have hQ_le : ∏ p ∈ Q, activity β (slabPlaqAction t Usp p g) ≤
      activationBound β ^ Q.card * ∏ p ∈ Q, (1 + activity β (slabPlaqAction t Usp p g)) := by
    calc ∏ p ∈ Q, activity β (slabPlaqAction t Usp p g)
        ≤ ∏ p ∈ Q, (activationBound β * (1 + activity β (slabPlaqAction t Usp p g))) :=
          Finset.prod_le_prod₀ (fun p _ => activity_plaqAction_nonneg hβ _ _)
            (fun p _ => activity_le_activationBound hβ _ _)
      _ = activationBound β ^ Q.card * ∏ p ∈ Q, (1 + activity β (slabPlaqAction t Usp p g)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hprod_split : (∏ p ∈ Q, (1 + activity β (slabPlaqAction t Usp p g))) *
      (∏ p ∈ U \ Q, (1 + activity β (slabPlaqAction t Usp p g))) =
      ∏ p ∈ U, (1 + activity β (slabPlaqAction t Usp p g)) := by
    rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ Q)]
  have hnn_rest : 0 ≤ ∏ p ∈ U \ Q, (1 + activity β (slabPlaqAction t Usp p g)) :=
    Finset.prod_nonneg fun p _ => by
      have ha := activity_plaqAction_nonneg hβ (plaqTuple (slabPlaq ν t p))
        (combineConfig Usp (fun _ => g))
      unfold slabPlaqAction
      linarith
  have hmain : (∑ C ∈ U.powerset.filter (fun C => Q ⊆ C),
        ∏ p ∈ C, activity β (slabPlaqAction t Usp p g)) ≤
      activationBound β ^ Q.card * ∏ p ∈ U, (1 + activity β (slabPlaqAction t Usp p g)) := by
    rw [hbij, ← hprod_split, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hQ_le hnn_rest
  unfold slabActWeight
  rw [← Finset.mul_sum]
  have hsw : slabWeight t Usp β g =
      Real.exp (-2 * β) ^ (Fintype.card (SlabPlaqIdx L ν)) *
        ∏ p ∈ U, (1 + activity β (slabPlaqAction t Usp p g)) := by
    rw [← sum_slabActWeight t Usp β g]
    unfold slabActWeight
    rw [← Finset.mul_sum, ← Finset.prod_one_add]
  rw [hsw]
  have he := mul_le_mul_of_nonneg_left hmain
    (pow_nonneg (Real.exp_pos (-2 * β)).le (Fintype.card (SlabPlaqIdx L ν)))
  linarith

theorem slab_disconnected_fiber_zero (hN : 2 ≤ N) (t : ZMod L)
    (Usp : ConfigSpace N (SpEdge L ν)) (β : ℝ) (a b : SlabSite L ν)
    (C : Finset (SlabPlaqIdx L ν)) (hdisc : ¬ ActiveConn C a b)
    (X : MatEuc N) :
    (∫ g, slabActWeight t Usp β C g • conjAct (g b) (g a)⁻¹ X
      ∂configMeasure N (SlabSite L ν)) = 0 := by
  classical
  have hN0 : 0 < N := by omega
  let K : Finset (SlabSite L ν) := Finset.univ.filter fun z => ActiveConn C a z
  have haK : a ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
  have hbK : b ∉ K := fun h => hdisc (Finset.mem_filter.mp h).2
  let gShift : ConfigSpace N (SlabSite L ν) := fun z =>
    if z ∈ K then centerSU N hN0 else 1
  have hpi_inv : (configMeasure N (SlabSite L ν)).IsMulLeftInvariant := by
    refine ⟨fun h => ?_⟩
    have hmap : (fun U : ConfigSpace N (SlabSite L ν) => h * U) = fun U z => h z * U z := rfl
    rw [hmap]
    have hpi := Measure.pi_map_pi (μ := fun _ : SlabSite L ν => suHaar N)
      (f := fun z (u : GaugeGroup N) => h z * u)
      (fun z => (measurable_const_mul (h z)).aemeasurable)
    rw [hpi]
    congr 1
    funext z
    exact map_mul_left_eq_self (suHaar N) (h z)
  let F : ConfigSpace N (SlabSite L ν) → MatEuc N :=
    fun g => slabActWeight t Usp β C g • conjAct (g b) (g a)⁻¹ X
  have hshift_eq : ∀ g, F (gShift * g) = star (centerPhase N) • F g := by
    intro g
    have hw : slabActWeight t Usp β C (gShift * g) = slabActWeight t Usp β C g := by
      unfold slabActWeight
      apply congrArg (Real.exp (-2 * β) ^ Fintype.card (SlabPlaqIdx L ν) * ·)
      apply Finset.prod_congr rfl
      intro p hp
      apply congrArg (fun u : GaugeGroup N =>
        activity β (1 - (1 / (N : ℝ)) * ((u : Matrix (Fin N) (Fin N) ℂ).trace).re))
      have hK_iff : p.1 ∈ K ↔ slabStep p.1 p.2 ∈ K := by
        simp only [K, Finset.mem_filter, Finset.mem_univ, true_and]
        exact activeConn_component_closed C a p hp
      have hfn : (gShift * g) = fun z => if z ∈ K then centerSU N hN0 * g z else g z := by
        funext z
        by_cases hz : z ∈ K <;> simp [gShift, hz]
      rw [hfn]
      exact slabPlaq_center_invariant hN0 Usp t p g K hK_iff
    have hb_eq : ((gShift * g) b).val = (g b).val := by simp [gShift, hbK]
    have ha_eq : (((gShift * g) a)⁻¹).val = star (centerPhase N) • ((g a)⁻¹).val := by
      have hga : (gShift * g) a = centerSU N hN0 * g a := by simp [gShift, haK]
      rw [hga, _root_.mul_inv_rev]
      change ((g a)⁻¹).val * ((centerSU N hN0)⁻¹).val = _
      rw [centerSU_inv_val, Matrix.mul_smul, Matrix.mul_one]
    dsimp only [F]
    unfold conjAct
    rw [hw, hb_eq, ha_eq, Matrix.mul_smul, matToEuc_smul_complex, smul_comm]
  have hint_eq : (∫ g, F g ∂configMeasure N (SlabSite L ν)) =
      star (centerPhase N) • ∫ g, F g ∂configMeasure N (SlabSite L ν) := by
    calc (∫ g, F g ∂configMeasure N (SlabSite L ν))
        = ∫ g, F (gShift * g) ∂configMeasure N (SlabSite L ν) :=
          (integral_mul_left_eq_self F gShift).symm
      _ = ∫ g, star (centerPhase N) • F g ∂configMeasure N (SlabSite L ν) := by
          simp_rw [hshift_eq]
      _ = star (centerPhase N) • ∫ g, F g ∂configMeasure N (SlabSite L ν) :=
          integral_smul _ _
  have hzero : (star (centerPhase N) - 1) • (∫ g, F g ∂configMeasure N (SlabSite L ν)) = 0 := by
    rw [sub_smul, one_smul, ← hint_eq, sub_self]
  exact (smul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr (star_centerPhase_ne_one hN))

def slabZ (t : ZMod L) (Usp : ConfigSpace N (SpEdge L ν)) (β : ℝ) : ℝ :=
  ∫ g, slabWeight t Usp β g ∂configMeasure N (SlabSite L ν)

theorem slabZ_pos (t : ZMod L) (Usp : ConfigSpace N (SpEdge L ν)) (β : ℝ) :
    0 < slabZ t Usp β :=
  partitionZ_pos (configMeasure N (SlabSite L ν)) (slabAction t Usp)
    (continuous_slabAction t Usp) β

def slabOp (t : ZMod L) (Usp : ConfigSpace N (SpEdge L ν)) (β : ℝ)
    (a b : SlabSite L ν) (X : MatEuc N) : MatEuc N :=
  (slabZ t Usp β)⁻¹ • ∫ g, slabWeight t Usp β g • conjAct (g b) (g a)⁻¹ X
    ∂configMeasure N (SlabSite L ν)

omit [NeZero L] in
theorem continuous_conjAct_site (a b : SlabSite L ν) (X : MatEuc N) :
    Continuous (fun g : ConfigSpace N (SlabSite L ν) => conjAct (g b) (g a)⁻¹ X) := by
  unfold conjAct
  exact continuous_matToEuc.comp
    (((continuous_subtypeVal.comp (continuous_apply b)).mul continuous_const).mul
      (continuous_subtypeVal.comp (continuous_apply a).inv))

theorem norm_slabOp_le (hN : 2 ≤ N) (t : ZMod L) (Usp : ConfigSpace N (SpEdge L ν))
    {β : ℝ} (hβ : 0 ≤ β) (hsmall : 6 * activationBound β < 1)
    (μ : SpDir ν) (a : SlabSite L ν) (R : ℕ) (hR : 2 * R ≤ L)
    (X : MatEuc N) :
    let b := slabShiftBy a μ R
    (1 - 6 * activationBound β) * ‖slabOp t Usp β a b X‖ ≤
      (6 * activationBound β) ^ R * ‖X‖ := by
  classical
  intro b
  let μH := configMeasure N (SlabSite L ν)
  let q := activationBound β
  have hq : 0 ≤ q := activationBound_nonneg hβ
  have hZpos : 0 < slabZ t Usp β := slabZ_pos t Usp β
  have hmat_cont : Continuous (fun g : ConfigSpace N (SlabSite L ν) => conjAct (g b) (g a)⁻¹ X) :=
    continuous_conjAct_site a b X
  have hF_int : ∀ C : Finset (SlabPlaqIdx L ν),
      Integrable (fun g => slabActWeight t Usp β C g • conjAct (g b) (g a)⁻¹ X) μH :=
    fun C => ((continuous_slabActWeight t Usp β C).smul hmat_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hexpand : (∫ g, slabWeight t Usp β g • conjAct (g b) (g a)⁻¹ X ∂μH) =
      ∑ C ∈ (Finset.univ : Finset (SlabPlaqIdx L ν)).powerset,
        ∫ g, slabActWeight t Usp β C g • conjAct (g b) (g a)⁻¹ X ∂μH := by
    rw [← finset_integral_sum _ _ fun C _ => hF_int C]
    congr 1
    funext g
    rw [← Finset.sum_smul, sum_slabActWeight]
  let connSet : Finset (Finset (SlabPlaqIdx L ν)) :=
    (Finset.univ : Finset (SlabPlaqIdx L ν)).powerset.filter fun C => ActiveConn C a b
  have hfilt : (∑ C ∈ (Finset.univ : Finset (SlabPlaqIdx L ν)).powerset,
        ∫ g, slabActWeight t Usp β C g • conjAct (g b) (g a)⁻¹ X ∂μH) =
      ∑ C ∈ connSet,
        ∫ g, slabActWeight t Usp β C g • conjAct (g b) (g a)⁻¹ X ∂μH := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro C hC hnot
    have hdisc : ¬ ActiveConn C a b := fun hc => hnot (Finset.mem_filter.mpr ⟨hC, hc⟩)
    exact slab_disconnected_fiber_zero hN t Usp β a b C hdisc X
  have hfiber_norm : ∀ C ∈ connSet,
      ‖∫ g, slabActWeight t Usp β C g • conjAct (g b) (g a)⁻¹ X ∂μH‖ ≤
        (∫ g, slabActWeight t Usp β C g ∂μH) * ‖X‖ := by
    intro C _
    calc ‖∫ g, slabActWeight t Usp β C g • conjAct (g b) (g a)⁻¹ X ∂μH‖
        ≤ ∫ g, ‖slabActWeight t Usp β C g • conjAct (g b) (g a)⁻¹ X‖ ∂μH :=
          norm_integral_le_integral_norm _
      _ = ∫ g, slabActWeight t Usp β C g * ‖X‖ ∂μH := by
          congr 1; funext g
          rw [norm_smul, Real.norm_of_nonneg (slabActWeight_nonneg t Usp hβ C g), norm_conjAct]
      _ = (∫ g, slabActWeight t Usp β C g ∂μH) * ‖X‖ := integral_mul_const _ _
  have hconn_prob : ∑ C ∈ connSet, (∫ g, slabActWeight t Usp β C g ∂μH) ≤
      ((6 * q) ^ R / (1 - 6 * q)) * slabZ t Usp β := by
    let M := Fintype.card (SlabSite L ν)
    have hcover : ∀ C ∈ connSet, ∃ n ∈ Finset.Ico R M,
        ∃ s : Fin n → SpDir ν × Bool,
          Function.Injective (walkVertex a s) ∧ walkPlaqs a s ⊆ C := by
      intro C hC
      have hc : ActiveConn C a b := (Finset.mem_filter.mp hC).2
      obtain ⟨n, s, hend, hinj, hsub⟩ := activeConn_iff_exists_simple_walk C a b hc
      have hge : R ≤ n := by
        have hd := walkVertex_zmodDist_le μ a s (Fin.last n)
        rw [hend] at hd
        have hshift_eq : b.val μ.val = a.val μ.val + (R : ZMod L) := by
          simp [b, slabShiftBy, shiftBy]
        rw [hshift_eq, zmodDist_shift_eq _ R hR] at hd
        simpa using hd
      have hlt : n < M := by
        have hcard := Fintype.card_le_of_injective (walkVertex a s) hinj
        rw [Fintype.card_fin] at hcard
        omega
      exact ⟨n, Finset.mem_Ico.mpr ⟨hge, hlt⟩, s, hinj, hsub⟩
    have hpt : ∀ g : ConfigSpace N (SlabSite L ν),
        ∑ C ∈ connSet, slabActWeight t Usp β C g ≤
          ((6 * q) ^ R / (1 - 6 * q)) * slabWeight t Usp β g := by
      intro g
      let goodWalks (n : ℕ) : Finset (Fin n → SpDir ν × Bool) :=
        Finset.univ.filter fun s => Function.Injective (walkVertex a s)
      have hsub_union : connSet ⊆ (Finset.Ico R M).biUnion fun n =>
          (goodWalks n).biUnion fun s =>
            (Finset.univ : Finset (SlabPlaqIdx L ν)).powerset.filter fun C =>
              walkPlaqs a s ⊆ C := by
        intro C hC
        obtain ⟨n, hn, s, hinj, hsub⟩ := hcover C hC
        exact Finset.mem_biUnion.mpr ⟨n, hn, Finset.mem_biUnion.mpr
          ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hsub⟩⟩⟩
      have hsum_le : ∑ C ∈ connSet, slabActWeight t Usp β C g ≤
          ∑ n ∈ Finset.Ico R M, ∑ s ∈ goodWalks n,
            ∑ C ∈ (Finset.univ : Finset (SlabPlaqIdx L ν)).powerset.filter
                (fun C => walkPlaqs a s ⊆ C),
              slabActWeight t Usp β C g := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_union
          fun C _ _ => slabActWeight_nonneg t Usp hβ C g).trans ?_
        refine (finset_sum_biUnion_le _ _ _ fun C =>
          slabActWeight_nonneg t Usp hβ C g).trans ?_
        apply Finset.sum_le_sum
        intro n _
        exact finset_sum_biUnion_le _ _ _ fun C => slabActWeight_nonneg t Usp hβ C g
      have hstep : ∀ n ∈ Finset.Ico R M,
          ∑ s ∈ goodWalks n,
            ∑ C ∈ (Finset.univ : Finset (SlabPlaqIdx L ν)).powerset.filter
                (fun C => walkPlaqs a s ⊆ C),
              slabActWeight t Usp β C g ≤
          (6 * q) ^ n * slabWeight t Usp β g := by
        intro n _
        calc ∑ s ∈ goodWalks n,
              ∑ C ∈ (Finset.univ : Finset (SlabPlaqIdx L ν)).powerset.filter
                  (fun C => walkPlaqs a s ⊆ C),
                slabActWeight t Usp β C g
            ≤ ∑ s ∈ goodWalks n, q ^ n * slabWeight t Usp β g := by
              apply Finset.sum_le_sum
              intro s hs
              have hinj : Function.Injective (walkVertex a s) := (Finset.mem_filter.mp hs).2
              have hcard := walkPlaqs_card_of_injective a s hinj
              simpa only [hcard] using sum_slabActWeight_superset_le t Usp hβ (walkPlaqs a s) g
          _ = ((goodWalks n).card : ℝ) * (q ^ n * slabWeight t Usp β g) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (6 : ℝ) ^ n * (q ^ n * slabWeight t Usp β g) := by
              have hcard_le : (goodWalks n).card ≤ 6 ^ n := by
                calc (goodWalks n).card ≤ (Finset.univ : Finset (Fin n → SpDir ν × Bool)).card :=
                      Finset.card_filter_le _ _
                  _ = Fintype.card (Fin n → SpDir ν × Bool) := Finset.card_univ
                  _ = (Fintype.card (SpDir ν × Bool)) ^ n := by rw [Fintype.card_fun, Fintype.card_fin]
                  _ = 6 ^ n := by rw [card_spDir_prod_bool]
              have hcr : ((goodWalks n).card : ℝ) ≤ (6 : ℝ) ^ n := by exact_mod_cast hcard_le
              exact mul_le_mul_of_nonneg_right hcr
                (mul_nonneg (pow_nonneg hq n) (slabWeight_pos t Usp β g).le)
          _ = (6 * q) ^ n * slabWeight t Usp β g := by rw [mul_pow, mul_assoc]
      have hgeo : ∑ n ∈ Finset.Ico R M, (6 * q) ^ n ≤ (6 * q) ^ R / (1 - 6 * q) := by
        have hr0 : 0 ≤ 6 * q := by positivity
        have hr1 : 6 * q < 1 := hsmall
        rcases le_or_gt M R with hMR | hRM
        · rw [Finset.Ico_eq_empty_of_le hMR, Finset.sum_empty]
          exact div_nonneg (pow_nonneg hr0 R) (by linarith)
        · have htsum : ∑' k : ℕ, (6 * q) ^ (R + k) = (6 * q) ^ R / (1 - 6 * q) := by
            simp_rw [pow_add]
            rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]
          rw [← htsum]
          have hsumm : Summable (fun k : ℕ => (6 * q) ^ (R + k)) := by
            simp_rw [pow_add]
            exact (summable_geometric_of_lt_one hr0 hr1).mul_left ((6 * q) ^ R)
          have hfin : ∑ n ∈ Finset.Ico R M, (6 * q) ^ n =
              ∑ k ∈ Finset.range (M - R), (6 * q) ^ (R + k) := by
            rw [Finset.sum_Ico_eq_sum_range]
          rw [hfin]
          exact hsumm.sum_le_tsum (Finset.range (M - R)) fun k _ => pow_nonneg hr0 _
      calc ∑ C ∈ connSet, slabActWeight t Usp β C g
          ≤ ∑ n ∈ Finset.Ico R M, (6 * q) ^ n * slabWeight t Usp β g :=
            hsum_le.trans (Finset.sum_le_sum hstep)
        _ = (∑ n ∈ Finset.Ico R M, (6 * q) ^ n) * slabWeight t Usp β g := by
            rw [Finset.sum_mul]
        _ ≤ ((6 * q) ^ R / (1 - 6 * q)) * slabWeight t Usp β g :=
            mul_le_mul_of_nonneg_right hgeo (slabWeight_pos t Usp β g).le
    have hint_lhs : Integrable (fun g => ∑ C ∈ connSet, slabActWeight t Usp β C g) μH :=
      finset_integrable_sum _ _ fun C _ =>
        (continuous_slabActWeight t Usp β C).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have hint_rhs : Integrable (fun g =>
        ((6 * q) ^ R / (1 - 6 * q)) * slabWeight t Usp β g) μH :=
      (continuous_const.mul (continuous_slabWeight t Usp β)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    calc ∑ C ∈ connSet, ∫ g, slabActWeight t Usp β C g ∂μH
        = ∫ g, ∑ C ∈ connSet, slabActWeight t Usp β C g ∂μH :=
          (finset_integral_sum _ _ fun C _ =>
            (continuous_slabActWeight t Usp β C).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)).symm
      _ ≤ ∫ g, ((6 * q) ^ R / (1 - 6 * q)) * slabWeight t Usp β g ∂μH :=
          integral_mono hint_lhs hint_rhs hpt
      _ = ((6 * q) ^ R / (1 - 6 * q)) * slabZ t Usp β := integral_const_mul _ _
  have hdiv : ‖slabOp t Usp β a b X‖ ≤ ((6 * q) ^ R / (1 - 6 * q)) * ‖X‖ := by
    unfold slabOp
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hZpos.le), hexpand, hfilt]
    calc (slabZ t Usp β)⁻¹ * ‖∑ C ∈ connSet,
          ∫ g, slabActWeight t Usp β C g • conjAct (g b) (g a)⁻¹ X ∂μH‖
        ≤ (slabZ t Usp β)⁻¹ * ∑ C ∈ connSet,
            ‖∫ g, slabActWeight t Usp β C g • conjAct (g b) (g a)⁻¹ X ∂μH‖ := by
          gcongr; exact norm_sum_le _ _
      _ ≤ (slabZ t Usp β)⁻¹ * ∑ C ∈ connSet,
            ((∫ g, slabActWeight t Usp β C g ∂μH) * ‖X‖) := by
          gcongr with C hC; exact hfiber_norm C hC
      _ = (slabZ t Usp β)⁻¹ * ((∑ C ∈ connSet, ∫ g, slabActWeight t Usp β C g ∂μH) * ‖X‖) := by
          rw [Finset.sum_mul]
      _ ≤ (slabZ t Usp β)⁻¹ * ((((6 * q) ^ R / (1 - 6 * q)) * slabZ t Usp β) * ‖X‖) := by gcongr
      _ = ((6 * q) ^ R / (1 - 6 * q)) * ‖X‖ := by
          field_simp [hZpos.ne']
  have hdenpos : 0 < 1 - 6 * q := by linarith
  calc (1 - 6 * q) * ‖slabOp t Usp β a b X‖
      ≤ (1 - 6 * q) * (((6 * q) ^ R / (1 - 6 * q)) * ‖X‖) :=
        mul_le_mul_of_nonneg_left hdiv hdenpos.le
    _ = (6 * q) ^ R * ‖X‖ := by field_simp [hdenpos.ne']

end SlabContraction

section AreaLawMain

variable {N L : ℕ} [NeZero L]

def spatialAction {ν : Fin 4} (Usp : ConfigSpace N (SpEdge L ν)) : ℝ :=
  ∑ p ∈ (Finset.univ : Finset (TorusPlaq 4 L)).filter (fun p => isSpatialPlaq ν p = true),
    plaqAction (plaqTuple p) (combineConfig Usp 1)

theorem continuous_spatialAction {ν : Fin 4} :
    Continuous (spatialAction (N := N) (L := L) (ν := ν)) := by
  unfold spatialAction
  apply continuous_finsetSum
  intro p _
  have hc : Continuous (fun Usp : ConfigSpace N (SpEdge L ν) => combineConfig Usp (1 : _)) := by
    apply continuous_pi
    intro e
    by_cases h : e.2 ≠ ν
    · have heq : (fun Usp : ConfigSpace N (SpEdge L ν) => combineConfig Usp (1 : _) e) =
          fun Usp => Usp ⟨e, h⟩ := funext fun _ => by unfold combineConfig; split_ifs; rfl
      rw [heq]; exact continuous_apply (⟨e, h⟩ : SpEdge L ν)
    · have heq : (fun Usp : ConfigSpace N (SpEdge L ν) => combineConfig Usp (1 : _) e) =
          fun _ => 1 := funext fun _ => by unfold combineConfig; split_ifs; rfl
      rw [heq]; exact continuous_const
  exact (continuous_plaqAction _).comp hc

theorem wilsonGibbsAction_split {ν : Fin 4}
    (Usp : ConfigSpace N (SpEdge L ν))
    (G : ZMod L → ConfigSpace N (SlabSite L ν)) :
    wilsonGibbsAction (torusPlaquettes 4 L) (combineConfig Usp G) =
      spatialAction Usp + ∑ t : ZMod L, slabAction t Usp (G t) := by
  classical
  rw [wilsonGibbsAction_torusPlaquettes]
  have hpart : (∑ p : TorusPlaq 4 L, plaqAction (plaqTuple p) (combineConfig Usp G)) =
      (∑ p ∈ Finset.univ.filter (fun p => isSpatialPlaq ν p = true),
        plaqAction (plaqTuple p) (combineConfig Usp G)) +
      (∑ p ∈ Finset.univ.filter (fun p => isSpatialPlaq ν p = false),
        plaqAction (plaqTuple p) (combineConfig Usp G)) := by
    have hdisj : Disjoint
        (Finset.univ.filter (fun p : TorusPlaq 4 L => isSpatialPlaq ν p = true))
        (Finset.univ.filter (fun p : TorusPlaq 4 L => isSpatialPlaq ν p = false)) := by
      rw [Finset.disjoint_filter]
      intro p _ h1 h2; rw [h1] at h2; cases h2
    rw [← Finset.sum_union hdisj]
    congr 1
    ext p
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    cases isSpatialPlaq ν p <;> simp
  change (∑ p : TorusPlaq 4 L, plaqAction (plaqTuple p) (combineConfig Usp G)) = _
  rw [hpart]
  refine congrArg₂ (· + ·) ?_ ?_
  · unfold spatialAction
    apply Finset.sum_congr rfl
    intro p hp
    have hsp := (Finset.mem_filter.mp hp).2
    apply congrArg (fun u : GaugeGroup N =>
      1 - (1 / (N : ℝ)) * ((u : Matrix (Fin N) (Fin N) ℂ).trace).re)
    exact spatialPlaq_holonomy_indep Usp G 1 p hsp
  · unfold slabAction slabPlaqAction
    rw [← Fintype.sum_prod_type']
    symm
    refine Finset.sum_bij'
      (fun tp _ => slabPlaq ν tp.1 tp.2)
      (fun p hp =>
        let ρ : SpDir ν :=
          if h1 : p.2.val.1 = ν then ⟨p.2.val.2, by have := p.2.property; omega⟩
          else ⟨p.2.val.1, h1⟩
        (p.1 ν, (projSlab ν p.1, ρ)))
      ?_ ?_ ?_ ?_ ?_
    · intro tp _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [isSpatialPlaq, decide_eq_false_iff_not, not_and_or, not_not]
      rcases lt_or_gt_of_ne tp.2.2.property with hlt | hgt
      · have hpl : (slabPlaq ν tp.1 tp.2).2 = ⟨(tp.2.2.val, ν), hlt⟩ := by
          unfold slabPlaq; exact planeOf_of_gt hlt
        exact Or.inr (by rw [hpl]; simp)
      · have hpl : (slabPlaq ν tp.1 tp.2).2 = ⟨(ν, tp.2.2.val), hgt⟩ := by
          unfold slabPlaq; exact planeOf_of_lt hgt
        exact Or.inl (by rw [hpl])
    · intro p _
      exact Finset.mem_univ _
    · intro tp _
      apply slabPlaq_injective ν
      apply Prod.ext
      · dsimp only [slabPlaq]; exact liftSlab_projSlab ν _
      · dsimp only [slabPlaq]
        rcases lt_or_gt_of_ne tp.2.2.property with hlt | hgt
        · have hne : tp.2.2.val ≠ ν := tp.2.2.property
          simp only [planeOf_of_gt hlt, hne, ↓reduceDIte]
        · simp only [planeOf_of_lt hgt, ↓reduceDIte]
    · intro p hp
      have hf := (Finset.mem_filter.mp hp).2
      simp only [isSpatialPlaq, decide_eq_false_iff_not, not_and_or, not_not] at hf
      apply Prod.ext
      · exact liftSlab_projSlab ν p.1
      · by_cases h1 : p.2.val.1 = ν
        · simp only [h1, ↓reduceDIte, slabPlaq]
          have hlt : ν < p.2.val.2 := h1 ▸ p.2.property
          rw [planeOf_of_lt hlt]
          apply Subtype.ext
          exact Prod.ext h1.symm rfl
        · have h2 : p.2.val.2 = ν := hf.resolve_left h1
          simp only [h1, ↓reduceDIte, slabPlaq]
          have hlt : p.2.val.1 < ν := h2 ▸ p.2.property
          rw [planeOf_of_gt hlt]
          apply Subtype.ext
          exact Prod.ext rfl h2.symm
    · intro tp _
      apply congrArg (fun u : GaugeGroup N =>
        1 - (1 / (N : ℝ)) * ((u : Matrix (Fin N) (Fin N) ℂ).trace).re)
      exact slabPlaq_holonomy_eq Usp (fun _ => G tp.1) G tp.1 tp.2 rfl

def tempLegForward {ν : Fin 4} (t₀ : ZMod L) (a b : SlabSite L ν)
    (B : MatEuc N) (G : ZMod L → ConfigSpace N (SlabSite L ν)) :
    ℕ → MatEuc N
  | 0 => B
  | k + 1 =>
      tempLegForward t₀ a b
        (conjAct (G (t₀ + (k : ZMod L)) b) (G (t₀ + (k : ZMod L)) a)⁻¹ B) G k

def iterSlabOpFwd {ν : Fin 4} (Usp : ConfigSpace N (SpEdge L ν)) (β : ℝ)
    (t₀ : ZMod L) (a b : SlabSite L ν) :
    ℕ → MatEuc N → MatEuc N
  | 0, X => X
  | k + 1, X => iterSlabOpFwd Usp β t₀ a b k (slabOp (t₀ + (k : ZMod L)) Usp β a b X)

theorem norm_iterSlabOpFwd_le {ν : Fin 4} (hN : 2 ≤ N)
    (Usp : ConfigSpace N (SpEdge L ν)) {β : ℝ} (hβ : 0 ≤ β)
    (hsmall : 6 * activationBound β < 1)
    (t₀ : ZMod L) (μ : SpDir ν) (a : SlabSite L ν) (R : ℕ) (hR : 2 * R ≤ L)
    (T : ℕ) (X : MatEuc N) :
    (1 - 6 * activationBound β) ^ T * ‖iterSlabOpFwd Usp β t₀ a (slabShiftBy a μ R) T X‖ ≤
      ((6 * activationBound β) ^ R) ^ T * ‖X‖ := by
  induction T generalizing X with
  | zero => simp [iterSlabOpFwd]
  | succ k ih =>
    simp only [iterSlabOpFwd]
    have h1 := ih (slabOp (t₀ + (k : ZMod L)) Usp β a (slabShiftBy a μ R) X)
    have h2 := norm_slabOp_le hN (t₀ + (k : ZMod L)) Usp hβ hsmall μ a R hR X
    have hdennn : 0 ≤ 1 - 6 * activationBound β := by linarith
    have hqnn : 0 ≤ (6 * activationBound β) ^ R :=
      pow_nonneg (mul_nonneg (by norm_num) (activationBound_nonneg hβ)) R
    calc (1 - 6 * activationBound β) ^ (k + 1) *
            ‖iterSlabOpFwd Usp β t₀ a (slabShiftBy a μ R) k
              (slabOp (t₀ + (k : ZMod L)) Usp β a (slabShiftBy a μ R) X)‖
        = (1 - 6 * activationBound β) *
            ((1 - 6 * activationBound β) ^ k *
              ‖iterSlabOpFwd Usp β t₀ a (slabShiftBy a μ R) k
                (slabOp (t₀ + (k : ZMod L)) Usp β a (slabShiftBy a μ R) X)‖) := by
          rw [pow_succ', mul_assoc]
      _ ≤ (1 - 6 * activationBound β) *
            (((6 * activationBound β) ^ R) ^ k *
              ‖slabOp (t₀ + (k : ZMod L)) Usp β a (slabShiftBy a μ R) X‖) := by gcongr
      _ = ((6 * activationBound β) ^ R) ^ k *
            ((1 - 6 * activationBound β) *
              ‖slabOp (t₀ + (k : ZMod L)) Usp β a (slabShiftBy a μ R) X‖) := by ring
      _ ≤ ((6 * activationBound β) ^ R) ^ k *
            ((6 * activationBound β) ^ R * ‖X‖) := by gcongr
      _ = ((6 * activationBound β) ^ R) ^ (k + 1) * ‖X‖ := by
          rw [pow_succ, mul_assoc]

omit [NeZero L] in
theorem tempLegForward_eq_legs {ν : Fin 4} (x₀ : Site 4 L) (μ : SpDir ν)
    (R T : ℕ) (Usp : ConfigSpace N (SpEdge L ν))
    (G : ZMod L → ConfigSpace N (SlabSite L ν)) (B : MatEuc N) :
    matToEuc ((loopHolonomy (combineConfig Usp G) (forwardLeg (shiftBy x₀ μ.val R) ν T)).val *
        eucToMat B *
        (loopHolonomy (combineConfig Usp G) (reverseWalk (forwardLeg x₀ ν T))).val) =
      tempLegForward (x₀ ν) (projSlab ν x₀) (slabShiftBy (projSlab ν x₀) μ R) B G T := by
  induction T generalizing B with
  | zero =>
    simp [tempLegForward, forwardLeg, reverseWalk]
  | succ k ih =>
    let U := combineConfig Usp G
    have hrf : forwardLeg (shiftBy x₀ μ.val R) ν (k + 1) =
        forwardLeg (shiftBy x₀ μ.val R) ν k ++
          [((shiftBy (shiftBy x₀ μ.val R) ν k, ν), true)] := by
      simp [forwardLeg, List.range_succ]
    have hlf : reverseWalk (forwardLeg x₀ ν (k + 1)) =
        ((shiftBy x₀ ν k, ν), false) :: reverseWalk (forwardLeg x₀ ν k) := by
      simp [forwardLeg, reverseWalk, List.range_succ]
    have hr_val : (loopHolonomy U (forwardLeg (shiftBy x₀ μ.val R) ν (k + 1))).val =
        (loopHolonomy U (forwardLeg (shiftBy x₀ μ.val R) ν k)).val *
          (G (x₀ ν + (k : ZMod L)) (slabShiftBy (projSlab ν x₀) μ R)).val := by
      rw [hrf, loopHolonomy_append]
      change (loopHolonomy U (forwardLeg (shiftBy x₀ μ.val R) ν k)).val *
          (U (shiftBy (shiftBy x₀ μ.val R) ν k, ν) * 1).val = _
      rw [mul_one]
      congr 1
      have hsite : shiftBy (shiftBy x₀ μ.val R) ν k =
          liftSlab ν (x₀ ν + (k : ZMod L)) (slabShiftBy (projSlab ν x₀) μ R) := by
        funext α
        by_cases hν : α = ν
        · subst hν; simp [shiftBy, liftSlab, Function.update_of_ne μ.property.symm]
        · by_cases hμ : α = μ.val
          · subst hμ; simp [shiftBy, liftSlab, slabShiftBy, projSlab, Function.update_of_ne hν]
          · simp [shiftBy, liftSlab, slabShiftBy, projSlab, Function.update_of_ne hν,
              Function.update_of_ne hμ]
      rw [hsite]
      simp [U]
    have hl_val : (loopHolonomy U (reverseWalk (forwardLeg x₀ ν (k + 1)))).val =
        ((G (x₀ ν + (k : ZMod L)) (projSlab ν x₀))⁻¹).val *
          (loopHolonomy U (reverseWalk (forwardLeg x₀ ν k))).val := by
      rw [hlf, loopHolonomy_cons]
      change ((U (shiftBy x₀ ν k, ν))⁻¹).val *
          (loopHolonomy U (reverseWalk (forwardLeg x₀ ν k))).val = _
      congr 2
      have hsite : shiftBy x₀ ν k = liftSlab ν (x₀ ν + (k : ZMod L)) (projSlab ν x₀) := by
        funext α
        by_cases hν : α = ν
        · subst hν; simp [shiftBy, liftSlab]
        · simp [shiftBy, liftSlab, projSlab, Function.update_of_ne hν]
      rw [hsite]
      simp [U]
    change matToEuc ((loopHolonomy U (forwardLeg (shiftBy x₀ μ.val R) ν (k + 1))).val *
      eucToMat B * (loopHolonomy U (reverseWalk (forwardLeg x₀ ν (k + 1)))).val) = _
    rw [hr_val, hl_val]
    have hassoc : (loopHolonomy U (forwardLeg (shiftBy x₀ μ.val R) ν k)).val *
        (G (x₀ ν + (k : ZMod L)) (slabShiftBy (projSlab ν x₀) μ R)).val * eucToMat B *
        (((G (x₀ ν + (k : ZMod L)) (projSlab ν x₀))⁻¹).val *
          (loopHolonomy U (reverseWalk (forwardLeg x₀ ν k))).val) =
      (loopHolonomy U (forwardLeg (shiftBy x₀ μ.val R) ν k)).val *
        eucToMat (conjAct (G (x₀ ν + (k : ZMod L)) (slabShiftBy (projSlab ν x₀) μ R))
          (G (x₀ ν + (k : ZMod L)) (projSlab ν x₀))⁻¹ B) *
        (loopHolonomy U (reverseWalk (forwardLeg x₀ ν k))).val := by
      simp only [conjAct, eucToMat_matToEuc, Matrix.mul_assoc]
    rw [hassoc]
    exact ih (conjAct (G (x₀ ν + (k : ZMod L)) (slabShiftBy (projSlab ν x₀) μ R))
      (G (x₀ ν + (k : ZMod L)) (projSlab ν x₀))⁻¹ B)

theorem integral_slab_prod_tempLegForward {ν : Fin 4}
    (Usp : ConfigSpace N (SpEdge L ν)) (β : ℝ) (t₀ : ZMod L)
    (a b : SlabSite L ν) (T : ℕ) (hT : T ≤ L)
    (B : MatEuc N) :
    (∫ G : ZMod L → ConfigSpace N (SlabSite L ν),
        (∏ t : ZMod L, slabWeight t Usp β (G t)) • tempLegForward t₀ a b B G T
      ∂Measure.pi fun _ : ZMod L => configMeasure N (SlabSite L ν)) =
      (∏ t : ZMod L, slabZ t Usp β) • iterSlabOpFwd Usp β t₀ a b T B := by
  have hgen : ∀ (S : Finset (ZMod L)) (k : ℕ),
      (∀ j : ℕ, j < k → t₀ + (j : ZMod L) ∈ S) →
      (∀ i j : ℕ, i < j → j < k → t₀ + (i : ZMod L) ≠ t₀ + (j : ZMod L)) →
      ∀ (X : MatEuc N),
        (∫ G : (t : S) → ConfigSpace N (SlabSite L ν),
            (∏ t : S, slabWeight t.val Usp β (G t)) •
              tempLegForward t₀ a b X (fun t => if h : t ∈ S then G ⟨t, h⟩ else 1) k
          ∂Measure.pi fun _ : S => configMeasure N (SlabSite L ν)) =
          (∏ t : S, slabZ t.val Usp β) • iterSlabOpFwd Usp β t₀ a b k X := by
    intro S k
    induction k generalizing S with
    | zero =>
      intro _ _ X
      simp only [tempLegForward, iterSlabOpFwd]
      rw [integral_smul_const, integral_fintype_prod_eq_prod]
      rfl
    | succ m ih =>
      intro hmem hdist X
      let tk : ZMod L := t₀ + (m : ZMod L)
      have htk : tk ∈ S := hmem m (Nat.lt_succ_self m)
      let S' : Finset (ZMod L) := S.erase tk
      have hmem' : ∀ j < m, t₀ + (j : ZMod L) ∈ S' := fun j hj =>
        Finset.mem_erase.mpr ⟨hdist j m hj (Nat.lt_succ_self m), hmem j (Nat.lt_succ_of_lt hj)⟩
      have hdist' : ∀ i j, i < j → j < m → t₀ + (i : ZMod L) ≠ t₀ + (j : ZMod L) :=
        fun i j hij hjm => hdist i j hij (Nat.lt_succ_of_lt hjm)
      let eS : ↥S ≃ Option ↥S' :=
        { toFun := fun t => if h : t.val = tk then none
            else some ⟨t.val, Finset.mem_erase.mpr ⟨h, t.property⟩⟩
          invFun := fun o => match o with
            | none => ⟨tk, htk⟩
            | some u => ⟨u.val, Finset.mem_of_mem_erase u.property⟩
          left_inv := fun t => by by_cases h : t.val = tk <;> simp [h, Subtype.ext_iff]
          right_inv := fun o => by
            cases o with
            | none => simp
            | some u =>
              have hne : u.val ≠ tk := (Finset.mem_erase.mp u.property).1
              simp [hne] }
      let ePi : ((t : S) → ConfigSpace N (SlabSite L ν)) ≃ᵐ
          ConfigSpace N (SlabSite L ν) × ((t : S') → ConfigSpace N (SlabSite L ν)) :=
        { toFun := fun G => (G ⟨tk, htk⟩, fun u => G ⟨u.val, Finset.mem_of_mem_erase u.property⟩)
          invFun := fun p t =>
            if h : t.val = tk then p.1 else p.2 ⟨t.val, Finset.mem_erase.mpr ⟨h, t.property⟩⟩
          left_inv := fun G => by
            funext t
            dsimp only
            by_cases h : t.val = tk
            · split_ifs; congr 1; exact Subtype.ext h.symm
            · split_ifs; rfl
          right_inv := fun p => by
            apply Prod.ext
            · simp
            · funext u
              have hne : u.val ≠ tk := (Finset.mem_erase.mp u.property).1
              simp [hne]
          measurable_toFun :=
            (measurable_pi_apply (⟨tk, htk⟩ : S)).prodMk
              (measurable_pi_iff.mpr fun u : S' =>
                measurable_pi_apply (⟨u.val, Finset.mem_of_mem_erase u.property⟩ : S))
          measurable_invFun := measurable_pi_iff.mpr fun t : S => by
            change Measurable fun p : ConfigSpace N (SlabSite L ν) × ((u : S') → ConfigSpace N (SlabSite L ν)) =>
              if h' : t.val = tk then p.1 else p.2 ⟨t.val, Finset.mem_erase.mpr ⟨h', t.property⟩⟩
            by_cases h : t.val = tk
            · have heq : (fun p : ConfigSpace N (SlabSite L ν) × ((u : S') → ConfigSpace N (SlabSite L ν)) =>
                  if h' : t.val = tk then p.1 else p.2 ⟨t.val, Finset.mem_erase.mpr ⟨h', t.property⟩⟩) =
                  fun p => p.1 := funext fun _ => by split_ifs; rfl
              rw [heq]; exact measurable_fst
            · have heq : (fun p : ConfigSpace N (SlabSite L ν) × ((u : S') → ConfigSpace N (SlabSite L ν)) =>
                  if h' : t.val = tk then p.1 else p.2 ⟨t.val, Finset.mem_erase.mpr ⟨h', t.property⟩⟩) =
                  fun p => p.2 ⟨t.val, Finset.mem_erase.mpr ⟨h, t.property⟩⟩ :=
                funext fun _ => by split_ifs; rfl
              rw [heq]
              exact (measurable_pi_apply (⟨t.val, Finset.mem_erase.mpr ⟨h, t.property⟩⟩ : S')).comp
                measurable_snd }
      have hmp_symm : MeasurePreserving ePi.symm
          ((configMeasure N (SlabSite L ν)).prod
            (Measure.pi fun _ : S' => configMeasure N (SlabSite L ν)))
          (Measure.pi fun _ : S => configMeasure N (SlabSite L ν)) := by
        refine ⟨ePi.symm.measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
        rw [Measure.map_apply ePi.symm.measurable (MeasurableSet.univ_pi hs)]
        have hpre : ePi.symm ⁻¹' Set.univ.pi s =
            s ⟨tk, htk⟩ ×ˢ Set.univ.pi (fun u : S' => s ⟨u.val, Finset.mem_of_mem_erase u.property⟩) := by
          ext ⟨g, G'⟩
          simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
          constructor
          · intro hall
            refine ⟨by simpa [ePi] using hall ⟨tk, htk⟩, fun u => ?_⟩
            have hne : u.val ≠ tk := (Finset.mem_erase.mp u.property).1
            simpa [ePi, hne] using hall ⟨u.val, Finset.mem_of_mem_erase u.property⟩
          · rintro ⟨h1, h2⟩ t
            change (if h : t.val = tk then g else G' ⟨t.val, Finset.mem_erase.mpr ⟨h, t.property⟩⟩) ∈ s t
            by_cases h : t.val = tk
            · split_ifs
              have ht_eq : t = ⟨tk, htk⟩ := Subtype.ext h
              rwa [ht_eq]
            · split_ifs
              exact h2 ⟨t.val, Finset.mem_erase.mpr ⟨h, t.property⟩⟩
        rw [hpre, Measure.prod_prod, Measure.pi_pi]
        symm
        rw [Fintype.prod_equiv eS _ (fun o : Option S' =>
            match o with
            | none => configMeasure N (SlabSite L ν) (s ⟨tk, htk⟩)
            | some u => configMeasure N (SlabSite L ν) (s ⟨u.val, Finset.mem_of_mem_erase u.property⟩))
          (fun t => by
            by_cases h : t.val = tk
            · simp only [eS, Equiv.coe_fn_mk, h, ↓reduceDIte]
              congr 2; exact Subtype.ext h
            · simp only [eS, Equiv.coe_fn_mk, h, ↓reduceDIte])]
        exact Fintype.prod_option _
      let body (g : ConfigSpace N (SlabSite L ν))
          (G' : (t : S') → ConfigSpace N (SlabSite L ν)) : MatEuc N :=
        (slabWeight tk Usp β g * ∏ t : S', slabWeight t.val Usp β (G' t)) •
          tempLegForward t₀ a b (conjAct (g b) (g a)⁻¹ X)
            (fun t => if h : t ∈ S' then G' ⟨t, h⟩ else 1) m
      rw [← hmp_symm.integral_comp']
      have hrew : ∀ p : ConfigSpace N (SlabSite L ν) × ((t : S') → ConfigSpace N (SlabSite L ν)),
          (∏ t : S, slabWeight t.val Usp β (ePi.symm p t)) •
            tempLegForward t₀ a b X (fun t => if h : t ∈ S then ePi.symm p ⟨t, h⟩ else 1) (m + 1) =
          body p.1 p.2 := by
        rintro ⟨g, G'⟩
        have hprod_eq : (∏ t : S, slabWeight t.val Usp β (ePi.symm (g, G') t)) =
            slabWeight tk Usp β g * ∏ t : S', slabWeight t.val Usp β (G' t) := by
          rw [Fintype.prod_equiv eS _ (fun o : Option S' =>
              match o with
              | none => slabWeight tk Usp β g
              | some u => slabWeight u.val Usp β (G' u))
            (fun t => by
              change slabWeight t.val Usp β
                (if h' : t.val = tk then g else G' ⟨t.val, Finset.mem_erase.mpr ⟨h', t.property⟩⟩) = _
              by_cases h : t.val = tk
              · simp only [eS, Equiv.coe_fn_mk, h, ↓reduceDIte]
              · simp only [eS, Equiv.coe_fn_mk, h, ↓reduceDIte])]
          exact Fintype.prod_option _
        have htemp_indep : ∀ (k : ℕ) (hk : ∀ j < k, t₀ + (j : ZMod L) ∈ S')
            (G₁ G₂ : ZMod L → ConfigSpace N (SlabSite L ν))
            (hagree : ∀ t ∈ S', G₁ t = G₂ t) (Y : MatEuc N),
            tempLegForward t₀ a b Y G₁ k = tempLegForward t₀ a b Y G₂ k := by
          intro k
          induction k with
          | zero => intro _ _ _ _ _; rfl
          | succ r ihr =>
            intro hr G₁ G₂ hagree Y
            simp only [tempLegForward]
            rw [hagree (t₀ + (r : ZMod L)) (hr r (Nat.lt_succ_self r))]
            exact ihr (fun j hj => hr j (Nat.lt_succ_of_lt hj)) G₁ G₂ hagree _
        dsimp only [body, tempLegForward]
        rw [hprod_eq]
        congr 1
        have htk_eq : (if h : tk ∈ S then ePi.symm (g, G') ⟨tk, h⟩ else 1) = g := by
          simp [htk, ePi]
        rw [htk_eq]
        apply htemp_indep m hmem'
        intro t ht
        have htS : t ∈ S := Finset.mem_of_mem_erase ht
        have hne : t ≠ tk := (Finset.mem_erase.mp ht).1
        simp [ht, htS, ePi, hne]
      simp_rw [hrew]
      have hbody_cont : Continuous (fun p : ConfigSpace N (SlabSite L ν) ×
          ((t : S') → ConfigSpace N (SlabSite L ν)) => body p.1 p.2) := by
        have htlf_cont : ∀ (k : ℕ), Continuous (fun q : MatEuc N ×
            ((t : S') → ConfigSpace N (SlabSite L ν)) =>
            tempLegForward t₀ a b q.1 (fun t => if h : t ∈ S' then q.2 ⟨t, h⟩ else 1) k) := by
          intro k
          induction k with
          | zero => exact continuous_fst
          | succ r ihr =>
            simp only [tempLegForward]
            refine ihr.comp (Continuous.prodMk ?_ continuous_snd)
            by_cases hr : t₀ + (r : ZMod L) ∈ S'
            · simp only [hr, ↓reduceDIte]
              have hgb : Continuous (fun q : MatEuc N ×
                  ((t : S') → ConfigSpace N (SlabSite L ν)) =>
                  (q.2 ⟨t₀ + (r : ZMod L), hr⟩ b).val) :=
                continuous_subtypeVal.comp ((continuous_apply b).comp
                  ((continuous_apply (⟨t₀ + (r : ZMod L), hr⟩ : S')).comp continuous_snd))
              have hga : Continuous (fun q : MatEuc N ×
                  ((t : S') → ConfigSpace N (SlabSite L ν)) =>
                  ((q.2 ⟨t₀ + (r : ZMod L), hr⟩ a)⁻¹).val) :=
                continuous_subtypeVal.comp (continuous_inv.comp ((continuous_apply a).comp
                  ((continuous_apply (⟨t₀ + (r : ZMod L), hr⟩ : S')).comp continuous_snd)))
              exact continuous_matToEuc.comp
                ((hgb.mul (continuous_eucToMat.comp continuous_fst)).mul hga)
            · simp only [hr, ↓reduceDIte]
              exact continuous_matToEuc.comp
                ((continuous_const.mul (continuous_eucToMat.comp continuous_fst)).mul continuous_const)
        have hmat : Continuous (fun g : ConfigSpace N (SlabSite L ν) => conjAct (g b) (g a)⁻¹ X) :=
          continuous_conjAct_site a b X
        have hw1 : Continuous (fun p : ConfigSpace N (SlabSite L ν) ×
            ((t : S') → ConfigSpace N (SlabSite L ν)) =>
            slabWeight tk Usp β p.1 * ∏ t : S', slabWeight t.val Usp β (p.2 t)) :=
          ((continuous_slabWeight tk Usp β).comp continuous_fst).mul
            (continuous_finsetProd _ fun t _ =>
              (continuous_slabWeight t.val Usp β).comp ((continuous_apply t).comp continuous_snd))
        exact hw1.smul ((htlf_cont m).comp ((hmat.comp continuous_fst).prodMk continuous_snd))
      rw [integral_prod _ (hbody_cont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))]
      have hlin_iter : ∀ (k : ℕ) (c : ℝ) (Y : MatEuc N),
          iterSlabOpFwd Usp β t₀ a b k (c • Y) = c • iterSlabOpFwd Usp β t₀ a b k Y := by
        intro k
        induction k with
        | zero => intro _ _; rfl
        | succ r ihr =>
          intro c Y
          simp only [iterSlabOpFwd]
          have hso : slabOp (t₀ + (r : ZMod L)) Usp β a b (c • Y) =
              c • slabOp (t₀ + (r : ZMod L)) Usp β a b Y := by
            unfold slabOp
            simp only [conjAct_smul_real, smul_comm _ c, integral_smul]
          rw [hso, ihr]
      have hinner : ∀ g : ConfigSpace N (SlabSite L ν),
          (∫ G', body g G' ∂Measure.pi fun _ : S' => configMeasure N (SlabSite L ν)) =
            (∏ t : S', slabZ t.val Usp β) •
              iterSlabOpFwd Usp β t₀ a b m
                (slabWeight tk Usp β g • conjAct (g b) (g a)⁻¹ X) := by
        intro g
        have hbody_smul : ∀ G', body g G' =
            slabWeight tk Usp β g • ((∏ t : S', slabWeight t.val Usp β (G' t)) •
              tempLegForward t₀ a b (conjAct (g b) (g a)⁻¹ X)
                (fun t => if h : t ∈ S' then G' ⟨t, h⟩ else 1) m) := fun G' => by
          simp [body, smul_smul]
        simp_rw [hbody_smul, integral_smul]
        rw [ih S' hmem' hdist' (conjAct (g b) (g a)⁻¹ X), hlin_iter, smul_comm]
      simp_rw [hinner, integral_smul]
      have hcomm_iter : ∀ (k : ℕ) (F : ConfigSpace N (SlabSite L ν) → MatEuc N),
          Continuous F →
          (∫ g, iterSlabOpFwd Usp β t₀ a b k (F g) ∂configMeasure N (SlabSite L ν)) =
            iterSlabOpFwd Usp β t₀ a b k (∫ g, F g ∂configMeasure N (SlabSite L ν)) := by
        intro k
        induction k with
        | zero => intro _ _; rfl
        | succ r ihr =>
          intro F hF
          have hslab_clm : ∀ t', ∃ L : MatEuc N →L[ℝ] MatEuc N,
              ∀ Y, L Y = slabOp t' Usp β a b Y := by
            intro t'
            let Llin : MatEuc N →ₗ[ℝ] MatEuc N :=
              { toFun := slabOp t' Usp β a b
                map_add' := fun Y₁ Y₂ => by
                  unfold slabOp
                  have h1 : Integrable (fun g => slabWeight t' Usp β g •
                      conjAct (g b) (g a)⁻¹ Y₁) (configMeasure N (SlabSite L ν)) :=
                    ((continuous_slabWeight t' Usp β).smul
                      (continuous_conjAct_site a b Y₁)).integrable_of_hasCompactSupport
                      (HasCompactSupport.of_compactSpace _)
                  have h2 : Integrable (fun g => slabWeight t' Usp β g •
                      conjAct (g b) (g a)⁻¹ Y₂) (configMeasure N (SlabSite L ν)) :=
                    ((continuous_slabWeight t' Usp β).smul
                      (continuous_conjAct_site a b Y₂)).integrable_of_hasCompactSupport
                      (HasCompactSupport.of_compactSpace _)
                  simp only [conjAct_add, smul_add]
                  rw [integral_add h1 h2, smul_add]
                map_smul' := fun c Y => by
                  unfold slabOp
                  simp only [RingHom.id_apply, conjAct_smul_real, smul_comm _ c, integral_smul] }
            exact ⟨Llin.toContinuousLinearMap, fun _ => rfl⟩
          obtain ⟨Lclm, hLclm⟩ := hslab_clm (t₀ + (r : ZMod L))
          simp only [iterSlabOpFwd]
          rw [ihr (fun g => slabOp (t₀ + (r : ZMod L)) Usp β a b (F g))
            (by
              have hEq : (fun g => slabOp (t₀ + (r : ZMod L)) Usp β a b (F g)) = Lclm ∘ F :=
                funext fun g => (hLclm (F g)).symm
              rw [hEq]
              exact Lclm.continuous.comp hF)]
          congr 1
          simp_rw [← hLclm]
          exact Lclm.integral_comp_comm
            (hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      have hFcont : Continuous (fun g : ConfigSpace N (SlabSite L ν) =>
          slabWeight tk Usp β g • conjAct (g b) (g a)⁻¹ X) :=
        (continuous_slabWeight tk Usp β).smul (continuous_conjAct_site a b X)
      rw [hcomm_iter m _ hFcont]
      have hZ_eq : (∏ t : S, slabZ t.val Usp β) =
          slabZ tk Usp β * ∏ t : S', slabZ t.val Usp β := by
        rw [Fintype.prod_equiv eS _ (fun o : Option S' =>
            match o with
            | none => slabZ tk Usp β
            | some u => slabZ u.val Usp β)
          (fun t => by
            by_cases h : t.val = tk
            · simp only [eS, Equiv.coe_fn_mk, h, ↓reduceDIte]
            · simp only [eS, Equiv.coe_fn_mk, h, ↓reduceDIte])]
        exact Fintype.prod_option _
      have hZpos : slabZ tk Usp β ≠ 0 := (slabZ_pos tk Usp β).ne'
      have hmul_back : (∫ g, slabWeight tk Usp β g • conjAct (g b) (g a)⁻¹ X
            ∂configMeasure N (SlabSite L ν)) =
          slabZ tk Usp β • slabOp tk Usp β a b X := by
        unfold slabOp
        rw [smul_smul, mul_inv_cancel₀ hZpos, one_smul]
      rw [hmul_back, hlin_iter, smul_smul, mul_comm, ← hZ_eq]
      rfl
  have hdistT : ∀ i j : ℕ, i < j → j < T → t₀ + (i : ZMod L) ≠ t₀ + (j : ZMod L) := by
    intro i j hij hjT heq
    have hcast : (i : ZMod L) = (j : ZMod L) := add_left_cancel heq
    have hvi : (i : ZMod L).val = i := ZMod.val_natCast_of_lt (by omega)
    have hvj : (j : ZMod L).val = j := ZMod.val_natCast_of_lt (by omega)
    have := congrArg ZMod.val hcast
    omega
  have hu := hgen Finset.univ T (fun _ _ => Finset.mem_univ _) hdistT B
  let eU : ↥(Finset.univ : Finset (ZMod L)) ≃ ZMod L :=
    Equiv.subtypeUnivEquiv (fun _ => Finset.mem_univ _)
  let ePiU : ((t : ↥(Finset.univ : Finset (ZMod L))) → ConfigSpace N (SlabSite L ν)) ≃ᵐ
      (ZMod L → ConfigSpace N (SlabSite L ν)) :=
    { toFun := fun G t => G ⟨t, Finset.mem_univ t⟩
      invFun := fun G t => G t.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      measurable_toFun := measurable_pi_iff.mpr fun t : ZMod L =>
        measurable_pi_apply (⟨t, Finset.mem_univ t⟩ : ↥(Finset.univ : Finset (ZMod L)))
      measurable_invFun := measurable_pi_iff.mpr fun t : ↥(Finset.univ : Finset (ZMod L)) =>
        measurable_pi_apply t.val }
  have hmpU : MeasurePreserving ePiU
      (Measure.pi fun _ : ↥(Finset.univ : Finset (ZMod L)) => configMeasure N (SlabSite L ν))
      (Measure.pi fun _ : ZMod L => configMeasure N (SlabSite L ν)) := by
    refine ⟨ePiU.measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
    rw [Measure.map_apply ePiU.measurable (MeasurableSet.univ_pi hs)]
    have hpre : ePiU ⁻¹' Set.univ.pi s = Set.univ.pi fun t : ↥(Finset.univ : Finset (ZMod L)) => s t.val := by
      ext G; simp [ePiU, Set.mem_pi]
    rw [hpre, Measure.pi_pi]
    exact eU.prod_comp (fun t => configMeasure N (SlabSite L ν) (s t))
  rw [← hmpU.integral_comp']
  have hprodZ : (∏ t : ↥(Finset.univ : Finset (ZMod L)), slabZ t.val Usp β) =
      ∏ t : ZMod L, slabZ t Usp β :=
    eU.prod_comp (fun t => slabZ t Usp β)
  rw [← hprodZ, ← hu]
  congr 1
  funext G
  have hG_eq : ePiU G = fun t => if h : t ∈ (Finset.univ : Finset (ZMod L)) then G ⟨t, h⟩ else 1 := by
    funext t
    simp [ePiU]
  have hprodW : (∏ t : ZMod L, slabWeight t Usp β (ePiU G t)) =
      ∏ t : ↥(Finset.univ : Finset (ZMod L)), slabWeight t.val Usp β (G t) :=
    (eU.prod_comp (fun t => slabWeight t Usp β (ePiU G t))).symm
  rw [hprodW, hG_eq]

theorem abs_wilsonW_durhuusFrohlich_geometric {ν : Fin 4} (hN : 2 ≤ N)
    {β : ℝ} (hβ : 0 ≤ β) (hsmall : 6 * activationBound β < 1)
    (x₀ : Site 4 L) (μ : Fin 4) (hμν : μ ≠ ν)
    (R T : ℕ) (hR : 2 * R ≤ L) (hT : T ≤ L) :
    (1 - 6 * activationBound β) ^ T *
        |wilsonW (N := N) (torusPlaquettes 4 L) β x₀ μ ν R T| ≤
      ((6 * activationBound β) ^ R) ^ T := by
  have hdenpos : 0 < 1 - 6 * activationBound β := by linarith
  suffices hdiv : |wilsonW (N := N) (torusPlaquettes 4 L) β x₀ μ ν R T| ≤
      ((6 * activationBound β) ^ R / (1 - 6 * activationBound β)) ^ T by
    have hpowpos : 0 < (1 - 6 * activationBound β) ^ T := pow_pos hdenpos T
    calc (1 - 6 * activationBound β) ^ T *
            |wilsonW (N := N) (torusPlaquettes 4 L) β x₀ μ ν R T|
        ≤ (1 - 6 * activationBound β) ^ T *
            ((6 * activationBound β) ^ R / (1 - 6 * activationBound β)) ^ T :=
          mul_le_mul_of_nonneg_left hdiv hpowpos.le
      _ = ((6 * activationBound β) ^ R) ^ T := by
          rw [div_pow, mul_div_cancel₀ _ hpowpos.ne']
  have hN0 : 0 < N := by omega
  let μdir : SpDir ν := ⟨μ, hμν⟩
  let q := activationBound β
  let ρ := (6 * q) ^ R / (1 - 6 * q)
  let μsp := configMeasure N (SpEdge L ν)
  let μtm := Measure.pi fun _ : ZMod L => configMeasure N (SlabSite L ν)
  let eFull : ConfigSpace N (Edge 4 L) ≃ᵐ
      ConfigSpace N (SpEdge L ν) × (ZMod L → ConfigSpace N (SlabSite L ν)) :=
    { toFun := fun U => (fun e => U e.val, fun t y => U (liftSlab ν t y, ν))
      invFun := fun p => combineConfig p.1 p.2
      left_inv := fun U => by
        funext e
        dsimp only [combineConfig]
        by_cases h : e.2 ≠ ν
        · split_ifs; rfl
        · split_ifs
          have he : e.2 = ν := not_not.mp h
          have heq : (liftSlab ν (e.1 ν) (projSlab ν e.1), ν) = e :=
            Prod.ext (liftSlab_projSlab ν e.1) he.symm
          rw [heq]
      right_inv := fun ⟨Usp, G⟩ => by
        apply Prod.ext
        · funext ⟨e, he⟩
          dsimp only [combineConfig]; split_ifs; rfl
        · funext t y
          exact combineConfig_temporal Usp G t y
      measurable_toFun :=
        (measurable_pi_iff.mpr fun e : SpEdge L ν => measurable_pi_apply e.val).prodMk
          (measurable_pi_iff.mpr fun t : ZMod L =>
            measurable_pi_iff.mpr fun y : SlabSite L ν =>
              measurable_pi_apply (liftSlab ν t y, ν))
      measurable_invFun := measurable_pi_iff.mpr fun e : Edge 4 L => by
        change Measurable fun p : ConfigSpace N (SpEdge L ν) × (ZMod L → ConfigSpace N (SlabSite L ν)) =>
          combineConfig p.1 p.2 e
        by_cases h : e.2 ≠ ν
        · have heq : (fun p : ConfigSpace N (SpEdge L ν) × (ZMod L → ConfigSpace N (SlabSite L ν)) =>
              combineConfig p.1 p.2 e) = fun p => p.1 ⟨e, h⟩ :=
            funext fun _ => by unfold combineConfig; split_ifs; rfl
          rw [heq]
          exact (measurable_pi_apply (⟨e, h⟩ : SpEdge L ν)).comp measurable_fst
        · have heq : (fun p : ConfigSpace N (SpEdge L ν) × (ZMod L → ConfigSpace N (SlabSite L ν)) =>
              combineConfig p.1 p.2 e) = fun p => p.2 (e.1 ν) (projSlab ν e.1) :=
            funext fun _ => by unfold combineConfig; split_ifs; rfl
          rw [heq]
          exact (measurable_pi_apply (projSlab ν e.1)).comp
            ((measurable_pi_apply (e.1 ν)).comp measurable_snd) }
  have hmpFull_symm : MeasurePreserving eFull.symm (μsp.prod μtm) (configMeasure N (Edge 4 L)) := by
    refine ⟨eFull.symm.measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
    rw [Measure.map_apply eFull.symm.measurable (MeasurableSet.univ_pi hs)]
    have hpre : eFull.symm ⁻¹' Set.univ.pi s =
        (Set.univ.pi fun e : SpEdge L ν => s e.val) ×ˢ
          (Set.univ.pi fun t : ZMod L => Set.univ.pi fun y : SlabSite L ν => s (liftSlab ν t y, ν)) := by
      ext ⟨Usp, G⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
      constructor
      · intro hall
        refine ⟨fun e => ?_, fun t y => ?_⟩
        · have h := hall e.val
          change combineConfig Usp G e.val ∈ s e.val at h
          have he := e.property
          unfold combineConfig at h; split_ifs at h; exact h
        · have h := hall (liftSlab ν t y, ν)
          simpa [eFull, combineConfig_temporal] using h
      · rintro ⟨h1, h2⟩ e
        change combineConfig Usp G e ∈ s e
        unfold combineConfig
        by_cases h : e.2 ≠ ν
        · split_ifs; exact h1 ⟨e, h⟩
        · split_ifs
          have he : e.2 = ν := not_not.mp h
          have heq : (liftSlab ν (e.1 ν) (projSlab ν e.1), ν) = e :=
            Prod.ext (liftSlab_projSlab ν e.1) he.symm
          have hs_eq : s e = s (liftSlab ν (e.1 ν) (projSlab ν e.1), ν) := congrArg s heq.symm
          rw [hs_eq]
          exact h2 (e.1 ν) (projSlab ν e.1)
    rw [hpre, Measure.prod_prod]
    dsimp only [μsp, μtm, configMeasure]
    rw [Measure.pi_pi, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    have hprod_sum : (∏ e : SpEdge L ν, suHaar N (s e.val)) *
          (∏ t : ZMod L, ∏ y : SlabSite L ν, suHaar N (s (liftSlab ν t y, ν))) =
        ∏ x : SpEdge L ν ⊕ (ZMod L × SlabSite L ν),
          match x with
          | Sum.inl e => suHaar N (s e.val)
          | Sum.inr (t, y) => suHaar N (s (liftSlab ν t y, ν)) := by
      rw [Fintype.prod_sum_type, Fintype.prod_prod_type]
    rw [hprod_sum]
    symm
    exact Fintype.prod_equiv (edgeEquivSlab L ν) (fun e => suHaar N (s e)) (fun x =>
      match x with
      | Sum.inl e => suHaar N (s e.val)
      | Sum.inr (t, y) => suHaar N (s (liftSlab ν t y, ν))) fun e => by
        change suHaar N (s e) = match (if h : e.2 ≠ ν then
              (Sum.inl (⟨e, h⟩ : SpEdge L ν) : SpEdge L ν ⊕ (ZMod L × SlabSite L ν))
            else Sum.inr (e.1 ν, projSlab ν e.1)) with
          | Sum.inl e => suHaar N (s e.val)
          | Sum.inr (t, y) => suHaar N (s (liftSlab ν t y, ν))
        by_cases h : e.2 ≠ ν
        · split_ifs; rfl
        · split_ifs
          have he : e.2 = ν := not_not.mp h
          have heq : (liftSlab ν (e.1 ν) (projSlab ν e.1), ν) = e :=
            Prod.ext (liftSlab_projSlab ν e.1) he.symm
          dsimp only
          rw [heq]
  have heFull_symm : ∀ (Usp : ConfigSpace N (SpEdge L ν))
      (G : ZMod L → ConfigSpace N (SlabSite L ν)),
      eFull.symm (Usp, G) = combineConfig Usp G := fun _ _ => rfl
  have hZpos : 0 < partitionZ (configMeasure N (Edge 4 L)) (wilsonGibbsAction (torusPlaquettes 4 L)) β :=
    wilsonPartitionZ_pos (torusPlaquettes 4 L) β
  have hW_ratio : wilsonW (N := N) (torusPlaquettes 4 L) β x₀ μ ν R T =
      (partitionZ (configMeasure N (Edge 4 L)) (wilsonGibbsAction (torusPlaquettes 4 L)) β)⁻¹ *
        ∫ U, Real.exp (-β * wilsonGibbsAction (torusPlaquettes 4 L) U) *
          loopObservable (rectangleLoop x₀ μ ν R T) U ∂configMeasure N (Edge 4 L) := by
    unfold wilsonW loopExpectation wilsonGibbs gibbsMeasure
    rw [integral_smul_measure, integral_withDensity_eq_integral_toReal_smul]
    · simp only [ENNReal.toReal_inv, ENNReal.toReal_ofReal hZpos.le,
        ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
    · exact (Real.continuous_exp.comp (continuous_const.mul
        (continuous_wilsonGibbsAction _))).measurable.ennreal_ofReal
    · exact Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [hW_ratio, abs_mul, abs_of_pos (inv_pos.mpr hZpos), inv_mul_le_iff₀ hZpos]
  have hcomb_cont : Continuous (fun p : ConfigSpace N (SpEdge L ν) ×
      (ZMod L → ConfigSpace N (SlabSite L ν)) => eFull.symm p) := by
    apply continuous_pi
    intro e
    change Continuous (fun p : ConfigSpace N (SpEdge L ν) ×
      (ZMod L → ConfigSpace N (SlabSite L ν)) => combineConfig p.1 p.2 e)
    by_cases h : e.2 ≠ ν
    · have heq : (fun p : ConfigSpace N (SpEdge L ν) × (ZMod L → ConfigSpace N (SlabSite L ν)) =>
          combineConfig p.1 p.2 e) = fun p => p.1 ⟨e, h⟩ :=
        funext fun _ => by unfold combineConfig; split_ifs; rfl
      rw [heq]
      exact (continuous_apply (⟨e, h⟩ : SpEdge L ν)).comp continuous_fst
    · have heq : (fun p : ConfigSpace N (SpEdge L ν) × (ZMod L → ConfigSpace N (SlabSite L ν)) =>
          combineConfig p.1 p.2 e) = fun p => p.2 (e.1 ν) (projSlab ν e.1) :=
        funext fun _ => by unfold combineConfig; split_ifs; rfl
      rw [heq]
      exact (continuous_apply (projSlab ν e.1)).comp
        ((continuous_apply (e.1 ν)).comp continuous_snd)
  have hnum_eq : (∫ U, Real.exp (-β * wilsonGibbsAction (torusPlaquettes 4 L) U) *
        loopObservable (rectangleLoop x₀ μ ν R T) U ∂configMeasure N (Edge 4 L)) =
      ∫ Usp, Real.exp (-β * spatialAction Usp) *
        (∫ G, (∏ t : ZMod L, slabWeight t Usp β (G t)) *
          loopObservable (rectangleLoop x₀ μ ν R T) (combineConfig Usp G) ∂μtm) ∂μsp := by
    rw [← hmpFull_symm.integral_comp']
    have hcont_num : Continuous (fun p : ConfigSpace N (SpEdge L ν) ×
        (ZMod L → ConfigSpace N (SlabSite L ν)) =>
        Real.exp (-β * wilsonGibbsAction (torusPlaquettes 4 L) (eFull.symm p)) *
          loopObservable (rectangleLoop x₀ μ ν R T) (eFull.symm p)) :=
      (Real.continuous_exp.comp (continuous_const.mul
        ((continuous_wilsonGibbsAction _).comp hcomb_cont))).mul
        ((continuous_loopObservable _).comp hcomb_cont)
    rw [integral_prod _ (hcont_num.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
    congr 1
    funext Usp
    rw [← integral_const_mul]
    congr 1
    funext G
    rw [heFull_symm, wilsonGibbsAction_split, mul_add, Real.exp_add, Finset.mul_sum, Real.exp_sum,
      mul_assoc]
    rfl
  have hZ_eq : partitionZ (configMeasure N (Edge 4 L)) (wilsonGibbsAction (torusPlaquettes 4 L)) β =
      ∫ Usp, Real.exp (-β * spatialAction Usp) * (∏ t : ZMod L, slabZ t Usp β) ∂μsp := by
    unfold partitionZ
    rw [← hmpFull_symm.integral_comp']
    have hcont_Z : Continuous (fun p : ConfigSpace N (SpEdge L ν) ×
        (ZMod L → ConfigSpace N (SlabSite L ν)) =>
        Real.exp (-β * wilsonGibbsAction (torusPlaquettes 4 L) (eFull.symm p))) :=
      Real.continuous_exp.comp (continuous_const.mul
        ((continuous_wilsonGibbsAction _).comp hcomb_cont))
    rw [integral_prod _ (hcont_Z.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
    congr 1
    funext Usp
    have hsp : ∀ G, Real.exp (-β * wilsonGibbsAction (torusPlaquettes 4 L) (eFull.symm (Usp, G))) =
        Real.exp (-β * spatialAction Usp) * ∏ t : ZMod L, slabWeight t Usp β (G t) := by
      intro G
      rw [heFull_symm, wilsonGibbsAction_split, mul_add, Real.exp_add, Finset.mul_sum, Real.exp_sum]
      rfl
    dsimp only [μtm]
    simp_rw [hsp, integral_const_mul]
    rw [integral_fintype_prod_eq_prod]
    rfl
  have hZ_int_sp : Integrable (fun Usp : ConfigSpace N (SpEdge L ν) =>
      Real.exp (-β * spatialAction Usp) * (∏ t : ZMod L, slabZ t Usp β)) μsp := by
    have hcont_Z : Continuous (fun p : ConfigSpace N (SpEdge L ν) ×
        (ZMod L → ConfigSpace N (SlabSite L ν)) =>
        Real.exp (-β * wilsonGibbsAction (torusPlaquettes 4 L) (eFull.symm p))) :=
      Real.continuous_exp.comp (continuous_const.mul
        ((continuous_wilsonGibbsAction _).comp hcomb_cont))
    have hint_left := (hcont_Z.integrable_of_hasCompactSupport (μ := μsp.prod μtm)
      (HasCompactSupport.of_compactSpace _)).integral_prod_left
    have hfun : (fun Usp => ∫ G, Real.exp (-β * wilsonGibbsAction (torusPlaquettes 4 L) (eFull.symm (Usp, G))) ∂μtm) =
        fun Usp => Real.exp (-β * spatialAction Usp) * (∏ t : ZMod L, slabZ t Usp β) := by
      funext Usp
      have hsp : ∀ G, Real.exp (-β * wilsonGibbsAction (torusPlaquettes 4 L) (eFull.symm (Usp, G))) =
          Real.exp (-β * spatialAction Usp) * ∏ t : ZMod L, slabWeight t Usp β (G t) := by
        intro G
        rw [heFull_symm, wilsonGibbsAction_split, mul_add, Real.exp_add, Finset.mul_sum, Real.exp_sum]
        rfl
      dsimp only [μtm]
      simp_rw [hsp, integral_const_mul]
      rw [integral_fintype_prod_eq_prod]
      rfl
    rwa [hfun] at hint_left
  have hcond : ∀ Usp : ConfigSpace N (SpEdge L ν),
      |∫ G, (∏ t : ZMod L, slabWeight t Usp β (G t)) *
          loopObservable (rectangleLoop x₀ μ ν R T) (combineConfig Usp G) ∂μtm| ≤
        (∏ t : ZMod L, slabZ t Usp β) * ρ ^ T := by
    intro Usp
    let A : GaugeGroup N := loopHolonomy (combineConfig Usp 1) (forwardLeg x₀ μ R)
    let B : GaugeGroup N :=
      loopHolonomy (combineConfig Usp 1) (reverseWalk (forwardLeg (shiftBy x₀ ν T) μ R))
    have hA_eq : ∀ G, loopHolonomy (combineConfig Usp G) (forwardLeg x₀ μ R) = A := by
      intro G
      apply WilsonReflectedRectangle.loopHolonomy_eq_of_eqOn {e : Edge 4 L | e.2 ≠ ν}
      · intro e he
        have hne : e.2 ≠ ν := he
        unfold combineConfig; split_ifs; rfl
      · intro eb heb
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp heb
        exact hμν
    have hB_eq : ∀ G,
        loopHolonomy (combineConfig Usp G) (reverseWalk (forwardLeg (shiftBy x₀ ν T) μ R)) = B := by
      intro G
      apply WilsonReflectedRectangle.loopHolonomy_eq_of_eqOn {e : Edge 4 L | e.2 ≠ ν}
      · intro e he
        have hne : e.2 ≠ ν := he
        unfold combineConfig; split_ifs; rfl
      · intro eb heb
        obtain ⟨eb', heb', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp heb)
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp heb'
        exact hμν
    have hobs_eq : ∀ G,
        loopObservable (rectangleLoop x₀ μ ν R T) (combineConfig Usp G) =
          (1 / (N : ℝ)) * ((A.val *
            eucToMat (tempLegForward (x₀ ν) (projSlab ν x₀) (slabShiftBy (projSlab ν x₀) μdir R)
              (matToEuc B.val) G T)).trace).re := by
      intro G
      unfold loopObservable rectangleLoop
      rw [loopHolonomy_append, loopHolonomy_append, loopHolonomy_append, hA_eq G, hB_eq G]
      change (1 / (N : ℝ)) * (((A.val *
          (loopHolonomy (combineConfig Usp G) (forwardLeg (shiftBy x₀ μ R) ν T)).val *
          B.val *
          (loopHolonomy (combineConfig Usp G) (reverseWalk (forwardLeg x₀ ν T))).val)).trace).re = _
      rw [Matrix.mul_assoc A.val, Matrix.mul_assoc A.val,
        ← tempLegForward_eq_legs x₀ μdir R T Usp G (matToEuc B.val), eucToMat_matToEuc]
      rfl
    simp_rw [hobs_eq]
    let φ : MatEuc N →ₗ[ℝ] ℝ :=
      { toFun := fun Y => (1 / (N : ℝ)) * ((A.val * eucToMat Y).trace).re
        map_add' := fun Y₁ Y₂ => by
          rw [eucToMat_add, Matrix.mul_add, Matrix.trace_add, Complex.add_re, mul_add]
        map_smul' := fun c Y => by
          simp only [RingHom.id_apply, eucToMat_smul_real, Matrix.mul_smul, Matrix.trace_smul,
            smul_eq_mul, Complex.real_smul, Complex.re_ofReal_mul]
          ring }
    let φclm : MatEuc N →L[ℝ] ℝ := φ.toContinuousLinearMap
    have hφ_int : (∫ G, (∏ t : ZMod L, slabWeight t Usp β (G t)) *
          ((1 / (N : ℝ)) * ((A.val *
            eucToMat (tempLegForward (x₀ ν) (projSlab ν x₀) (slabShiftBy (projSlab ν x₀) μdir R)
              (matToEuc B.val) G T)).trace).re) ∂μtm) =
        φclm (∫ G, (∏ t : ZMod L, slabWeight t Usp β (G t)) •
          tempLegForward (x₀ ν) (projSlab ν x₀) (slabShiftBy (projSlab ν x₀) μdir R)
            (matToEuc B.val) G T ∂μtm) := by
      have hterm : ∀ G, (∏ t : ZMod L, slabWeight t Usp β (G t)) *
          ((1 / (N : ℝ)) * ((A.val *
            eucToMat (tempLegForward (x₀ ν) (projSlab ν x₀) (slabShiftBy (projSlab ν x₀) μdir R)
              (matToEuc B.val) G T)).trace).re) =
          φclm ((∏ t : ZMod L, slabWeight t Usp β (G t)) •
            tempLegForward (x₀ ν) (projSlab ν x₀) (slabShiftBy (projSlab ν x₀) μdir R)
              (matToEuc B.val) G T) := fun G => by
        change _ = φ ((∏ t : ZMod L, slabWeight t Usp β (G t)) • _)
        rw [map_smul]; rfl
      simp_rw [hterm]
      have hcont_tlf : Continuous (fun G : ZMod L → ConfigSpace N (SlabSite L ν) =>
          (∏ t : ZMod L, slabWeight t Usp β (G t)) •
            tempLegForward (x₀ ν) (projSlab ν x₀) (slabShiftBy (projSlab ν x₀) μdir R)
              (matToEuc B.val) G T) := by
        have hw : Continuous (fun G : ZMod L → ConfigSpace N (SlabSite L ν) =>
            ∏ t : ZMod L, slabWeight t Usp β (G t)) :=
          continuous_finsetProd _ fun t _ =>
            (continuous_slabWeight t Usp β).comp (continuous_apply t)
        have hleg : Continuous (fun G : ZMod L → ConfigSpace N (SlabSite L ν) =>
            tempLegForward (x₀ ν) (projSlab ν x₀) (slabShiftBy (projSlab ν x₀) μdir R)
              (matToEuc B.val) G T) := by
          have hrew : (fun G : ZMod L → ConfigSpace N (SlabSite L ν) =>
              tempLegForward (x₀ ν) (projSlab ν x₀) (slabShiftBy (projSlab ν x₀) μdir R)
                (matToEuc B.val) G T) = fun G =>
              matToEuc ((loopHolonomy (combineConfig Usp G) (forwardLeg (shiftBy x₀ μ R) ν T)).val *
                B.val *
                (loopHolonomy (combineConfig Usp G) (reverseWalk (forwardLeg x₀ ν T))).val) :=
            funext fun G => (tempLegForward_eq_legs x₀ μdir R T Usp G (matToEuc B.val)).symm
          rw [hrew]
          have hcombG : Continuous (fun G : ZMod L → ConfigSpace N (SlabSite L ν) =>
              combineConfig Usp G) := by
            apply continuous_pi
            intro e
            by_cases h : e.2 ≠ ν
            · have heq : (fun G : ZMod L → ConfigSpace N (SlabSite L ν) => combineConfig Usp G e) =
                  fun _ => Usp ⟨e, h⟩ := funext fun _ => by unfold combineConfig; split_ifs; rfl
              rw [heq]; exact continuous_const
            · have heq : (fun G : ZMod L → ConfigSpace N (SlabSite L ν) => combineConfig Usp G e) =
                  fun G => G (e.1 ν) (projSlab ν e.1) :=
                funext fun _ => by unfold combineConfig; split_ifs; rfl
              rw [heq]
              exact (continuous_apply (projSlab ν e.1)).comp (continuous_apply (e.1 ν))
          exact continuous_matToEuc.comp
            (((continuous_subtypeVal.comp ((continuous_loopHolonomy _).comp hcombG)).mul
              continuous_const).mul
              (continuous_subtypeVal.comp ((continuous_loopHolonomy _).comp hcombG)))
        exact hw.smul hleg
      exact φclm.integral_comp_comm (hcont_tlf.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
    rw [hφ_int, integral_slab_prod_tempLegForward Usp β (x₀ ν) (projSlab ν x₀)
      (slabShiftBy (projSlab ν x₀) μdir R) T hT (matToEuc B.val), map_smul, smul_eq_mul, abs_mul,
      abs_of_pos (Finset.prod_pos fun t _ => slabZ_pos t Usp β)]
    have hφ_le : |φclm (iterSlabOpFwd Usp β (x₀ ν) (projSlab ν x₀)
          (slabShiftBy (projSlab ν x₀) μdir R) T (matToEuc B.val))| ≤ ρ ^ T := by
      set Y := iterSlabOpFwd Usp β (x₀ ν) (projSlab ν x₀)
        (slabShiftBy (projSlab ν x₀) μdir R) T (matToEuc B.val)
      have h1 := abs_re_trace_mul_le A Y
      have h2 := norm_iterSlabOpFwd_le hN Usp hβ hsmall (x₀ ν) μdir (projSlab ν x₀) R hR T
        (matToEuc B.val)
      have hpowpos : 0 < (1 - 6 * q) ^ T := pow_pos hdenpos T
      have h2' : ‖Y‖ ≤ ρ ^ T * ‖matToEuc B.val‖ := by
        have hmul : (1 - 6 * q) ^ T * ‖Y‖ ≤ (1 - 6 * q) ^ T * (ρ ^ T * ‖matToEuc B.val‖) := by
          have hrw : (1 - 6 * q) ^ T * (ρ ^ T * ‖matToEuc B.val‖) =
              ((6 * q) ^ R) ^ T * ‖matToEuc B.val‖ := by
            dsimp only [ρ]
            rw [div_pow, ← mul_assoc, mul_div_cancel₀ _ hpowpos.ne']
          rw [hrw]
          exact h2
        exact le_of_mul_le_mul_left hmul hpowpos
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN0
      have hρnn : 0 ≤ ρ :=
        div_nonneg (pow_nonneg (mul_nonneg (by norm_num) (activationBound_nonneg hβ)) R) hdenpos.le
      have hsq : |φclm Y| ^ 2 ≤ (ρ ^ T) ^ 2 := by
        have hφdef : |φclm Y| = (1 / (N : ℝ)) * |((A.val * eucToMat Y).trace).re| := by
          change |(1 / (N : ℝ)) * ((A.val * eucToMat Y).trace).re| = _
          rw [abs_mul, abs_of_pos (by positivity)]
        rw [hφdef, mul_pow]
        have hYsq : ‖Y‖ ^ 2 ≤ (ρ ^ T) ^ 2 * (N : ℝ) := by
          have := pow_le_pow_left₀ (norm_nonneg Y) h2' 2
          rwa [mul_pow, matToEuc_norm_unitary B] at this
        calc (1 / (N : ℝ)) ^ 2 * |((A.val * eucToMat Y).trace).re| ^ 2
            ≤ (1 / (N : ℝ)) ^ 2 * ((N : ℝ) * ‖Y‖ ^ 2) := by gcongr
          _ ≤ (1 / (N : ℝ)) ^ 2 * ((N : ℝ) * ((ρ ^ T) ^ 2 * (N : ℝ))) := by gcongr
          _ = (ρ ^ T) ^ 2 := by field_simp [hNpos.ne']
      nlinarith [abs_nonneg (φclm Y), pow_nonneg hρnn T]
    exact mul_le_mul_of_nonneg_left hφ_le (Finset.prod_pos fun t _ => slabZ_pos t Usp β).le
  rw [hnum_eq, hZ_eq, ← integral_mul_const]
  calc |∫ Usp, Real.exp (-β * spatialAction Usp) *
          (∫ G, (∏ t : ZMod L, slabWeight t Usp β (G t)) *
            loopObservable (rectangleLoop x₀ μ ν R T) (combineConfig Usp G) ∂μtm) ∂μsp|
      ≤ ∫ Usp, |Real.exp (-β * spatialAction Usp) *
          (∫ G, (∏ t : ZMod L, slabWeight t Usp β (G t)) *
            loopObservable (rectangleLoop x₀ μ ν R T) (combineConfig Usp G) ∂μtm)| ∂μsp :=
        abs_integral_le_integral_abs
    _ ≤ ∫ Usp, Real.exp (-β * spatialAction Usp) * (∏ t : ZMod L, slabZ t Usp β) * ρ ^ T ∂μsp := by
        apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        · exact hZ_int_sp.mul_const (ρ ^ T)
        · refine Filter.Eventually.of_forall fun Usp => ?_
          dsimp only
          rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc]
          exact mul_le_mul_of_nonneg_left (hcond Usp) (Real.exp_pos _).le

def strongCouplingStringTension (β : ℝ) : ℝ :=
  -Real.log (12 * activationBound β)

theorem strongCouplingStringTension_pos {β : ℝ} (hβ : 0 < β) (hβsmall : β ≤ 1 / 160) :
    Real.log 2 < strongCouplingStringTension β := by
  unfold strongCouplingStringTension
  have hqpos : 0 < activationBound β := by
    unfold activationBound
    linarith [Real.exp_lt_one_iff.mpr (show -2 * β < 0 by linarith)]
  have hqle : activationBound β ≤ 2 * β := activationBound_le_two_mul β
  have hlt : 12 * activationBound β < 1 / 2 := by linarith
  have hlog : Real.log (12 * activationBound β) < Real.log (1 / 2) :=
    Real.log_lt_log (by positivity) hlt
  rw [one_div, Real.log_inv] at hlog
  linarith

theorem slab_factor_le_twelve_q {β : ℝ} (hβ : 0 ≤ β) (hβsmall : β ≤ 1 / 160)
    {R : ℕ} (hR1 : 1 ≤ R) :
    (6 * activationBound β) ^ R ≤
      (1 - 6 * activationBound β) * (12 * activationBound β) ^ R := by
  have hqnn : 0 ≤ activationBound β := activationBound_nonneg hβ
  have hqle : activationBound β ≤ 2 * β := activationBound_le_two_mul β
  have hden : (1 / 2 : ℝ) ≤ 1 - 6 * activationBound β := by linarith
  have hpow2 : (2 : ℝ) ≤ (2 : ℝ) ^ R := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ R := pow_le_pow_right₀ (by norm_num) hR1
  have h1 : (6 * activationBound β) ^ R ≤ (1 / 2 : ℝ) * (12 * activationBound β) ^ R := by
    calc (6 * activationBound β) ^ R
        = (1 / 2 : ℝ) * (2 * (6 * activationBound β) ^ R) := by ring
      _ ≤ (1 / 2 : ℝ) * ((2 : ℝ) ^ R * (6 * activationBound β) ^ R) := by gcongr
      _ = (1 / 2 : ℝ) * (12 * activationBound β) ^ R := by rw [← mul_pow]; congr 2; ring
  exact h1.trans (mul_le_mul_of_nonneg_right hden (pow_nonneg (by positivity) R))

theorem wilsonW_durhuusFrohlich_area_law_beta {N L : ℕ} [NeZero L]
    (hN : 2 ≤ N) {β : ℝ} (hβ : 0 < β) (hβsmall : β ≤ 1 / 160)
    (x₀ : Site 4 L) (μ ν : Fin 4) (hμν : μ ≠ ν)
    (R T : ℕ) (hR1 : 1 ≤ R) (hR : 2 * R ≤ L) (hT : T ≤ L) :
    |wilsonW (N := N) (torusPlaquettes 4 L) β x₀ μ ν R T| ≤
      Real.exp (-strongCouplingStringTension β * ((R : ℝ) * (T : ℝ))) := by
  have hqpos : 0 < activationBound β := by
    unfold activationBound
    linarith [Real.exp_lt_one_iff.mpr (show -2 * β < 0 by linarith)]
  have hqle : activationBound β ≤ 2 * β := activationBound_le_two_mul β
  have hsmall : 6 * activationBound β < 1 := by linarith
  have hgeom := abs_wilsonW_durhuusFrohlich_geometric (N := N) (L := L) hN hβ.le hsmall
    x₀ μ hμν R T hR hT
  have hfac := slab_factor_le_twelve_q hβ.le hβsmall hR1
  have hpow : ((6 * activationBound β) ^ R) ^ T ≤
      (1 - 6 * activationBound β) ^ T * ((12 * activationBound β) ^ R) ^ T := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (pow_nonneg (by positivity) R) hfac T
  have hbound : |wilsonW (N := N) (torusPlaquettes 4 L) β x₀ μ ν R T| ≤
      ((12 * activationBound β) ^ R) ^ T :=
    le_of_mul_le_mul_left (hgeom.trans hpow) (pow_pos (by linarith) T)
  refine hbound.trans_eq ?_
  rw [← pow_mul, show ((12 * activationBound β) ^ (R * T)) =
      Real.exp (Real.log (12 * activationBound β) * ((R * T : ℕ) : ℝ)) by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity)]]
  unfold strongCouplingStringTension
  congr 1
  push_cast
  ring

theorem wilsonW_durhuusFrohlich_area_law_uniform {N L : ℕ} [NeZero L]
    (hN : 2 ≤ N) {β : ℝ} (hβ : 0 ≤ β) (hβsmall : β ≤ 1 / 160)
    (x₀ : Site 4 L) (μ ν : Fin 4) (hμν : μ ≠ ν)
    (R T : ℕ) (hR1 : 1 ≤ R) (hR : 2 * R ≤ L) (hT : T ≤ L) :
    |wilsonW (N := N) (torusPlaquettes 4 L) β x₀ μ ν R T| ≤
      Real.exp (-Real.log 2 * ((R : ℝ) * (T : ℝ))) := by
  have hqnn : 0 ≤ activationBound β := activationBound_nonneg hβ
  have hqle : activationBound β ≤ 2 * β := activationBound_le_two_mul β
  have hsmall : 6 * activationBound β < 1 := by linarith
  have hgeom := abs_wilsonW_durhuusFrohlich_geometric (N := N) (L := L) hN hβ hsmall
    x₀ μ hμν R T hR hT
  have hfac : (6 * activationBound β) ^ R ≤
      (1 - 6 * activationBound β) * (1 / 2 : ℝ) ^ R :=
    (slab_factor_le_twelve_q hβ hβsmall hR1).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) R) (by linarith))
  have hpow : ((6 * activationBound β) ^ R) ^ T ≤
      (1 - 6 * activationBound β) ^ T * ((1 / 2 : ℝ) ^ R) ^ T := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (pow_nonneg (by positivity) R) hfac T
  have hbound : |wilsonW (N := N) (torusPlaquettes 4 L) β x₀ μ ν R T| ≤
      ((1 / 2 : ℝ) ^ R) ^ T :=
    le_of_mul_le_mul_left (hgeom.trans hpow) (pow_pos (by linarith) T)
  refine hbound.trans_eq ?_
  rw [← pow_mul, show ((1 / 2 : ℝ) ^ (R * T)) =
      Real.exp (Real.log (1 / 2) * ((R * T : ℕ) : ℝ)) by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]]
  rw [one_div, Real.log_inv]
  congr 1
  push_cast
  ring

theorem wilsonW_even_torus_two_sided_area_law {m : ℕ} [NeZero m]
    {β : ℝ} (hβ : 0 < β) (hβsmall : β ≤ 1 / 160)
    (x₀ : Site 4 (2 * m)) (μ ν : Fin 4) (hμν : μ ≠ ν)
    (R T : ℕ) (hR1 : 1 ≤ R) (hR : R ≤ m) (hT1 : 1 ≤ T) (hT : T ≤ 2 * m) :
    0 < wilsonW (N := 2) (torusPlaquettes 4 (2 * m)) β x₀ μ ν R T ∧
      wilsonW (N := 2) (torusPlaquettes 4 (2 * m)) β x₀ μ ν 1 1 ^ (R * T) ≤
        wilsonW (N := 2) (torusPlaquettes 4 (2 * m)) β x₀ μ ν R T ∧
      wilsonW (N := 2) (torusPlaquettes 4 (2 * m)) β x₀ μ ν R T ≤
        Real.exp (-strongCouplingStringTension β * ((R : ℝ) * (T : ℝ))) := by
  have hR2m : R ≤ 2 * m := by omega
  have hlow := neg_log_wilsonW_even_box_div_IJ_bounds (m := m) hβ x₀ μ ν hμν R T hR1 hR2m hT1 hT
  have hWpos := wilsonW_even_box_pos (m := m) hβ x₀ μ ν hμν R T hR2m hT
  have hW1pos := wilsonW_even_box_pos (m := m) hβ x₀ μ ν hμν 1 1 (by omega) (by omega)
  have hup := wilsonW_durhuusFrohlich_area_law_beta (N := 2) (L := 2 * m) (by omega)
    hβ hβsmall x₀ μ ν hμν R T hR1 (by omega) hT
  rw [abs_of_pos hWpos] at hup
  have hRTpos : (0 : ℝ) < (R : ℝ) * (T : ℝ) := by
    have hRp : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
    have hTp : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
    exact mul_pos hRp hTp
  have hlow_log : ((R : ℝ) * (T : ℝ)) *
        Real.log (wilsonW (N := 2) (torusPlaquettes 4 (2 * m)) β x₀ μ ν 1 1) ≤
      Real.log (wilsonW (N := 2) (torusPlaquettes 4 (2 * m)) β x₀ μ ν R T) := by
    have hdiv := (div_le_iff₀ hRTpos).mp hlow.2
    linarith
  have hlow_exp : wilsonW (N := 2) (torusPlaquettes 4 (2 * m)) β x₀ μ ν 1 1 ^ (R * T) ≤
      wilsonW (N := 2) (torusPlaquettes 4 (2 * m)) β x₀ μ ν R T := by
    have hexp := Real.exp_le_exp.mpr hlow_log
    rw [Real.exp_log hWpos] at hexp
    refine le_trans ?_ hexp
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hW1pos]
    apply le_of_eq
    congr 1
    push_cast
    ring
  exact ⟨hWpos, hlow_exp, hup⟩

theorem durhuusFrohlich_and_decayRate_four_log_two {β : ℝ} (hβ : 0 ≤ β) (hβsmall : β ≤ 1 / 160) :
    ValidDecayRate β (Real.log 2) ∧
      ∀ (N L : ℕ) [NeZero L], 2 ≤ N →
        ∀ (x₀ : Site 4 L) (μ ν : Fin 4), μ ≠ ν →
          ∀ (R T : ℕ), 1 ≤ R → 2 * R ≤ L → T ≤ L →
            |wilsonW (N := N) (torusPlaquettes 4 L) β x₀ μ ν R T| ≤
              Real.exp (-Real.log 2 * ((R : ℝ) * (T : ℝ))) :=
  ⟨validDecayRate_four_log_two hβ hβsmall,
   fun _N _L _ hN x₀ μ ν hμν R T hR1 hR hT =>
     wilsonW_durhuusFrohlich_area_law_uniform hN hβ hβsmall x₀ μ ν hμν R T hR1 hR hT⟩

theorem wilsonW_N_one_violates_area_law {L : ℕ} [NeZero L] (β : ℝ)
    (x₀ : Site 4 L) (μ ν : Fin 4) (R T : ℕ) :
    wilsonW (N := 1) (torusPlaquettes 4 L) β x₀ μ ν R T = 1 := by
  have := wilsonGibbs_isProbability (N := 1) (E := Edge 4 L) (torusPlaquettes 4 L) β
  unfold wilsonW loopExpectation
  have h1 : ∀ U : ConfigSpace 1 (Edge 4 L),
      loopObservable (rectangleLoop x₀ μ ν R T) U = 1 := by
    intro U
    unfold loopObservable
    have hdet := (Matrix.mem_specialUnitaryGroup_iff.mp
      (loopHolonomy U (rectangleLoop x₀ μ ν R T)).property).2
    have htr : ((loopHolonomy U (rectangleLoop x₀ μ ν R T) :
        Matrix (Fin 1) (Fin 1) ℂ).trace) = 1 := by
      simpa [Matrix.det_fin_one, Matrix.trace, Matrix.diag] using hdet
    rw [htr]
    simp
  simp_rw [h1, integral_const, probReal_univ, one_smul]

theorem wilsonW_area_law_nonvacuous_witness :
    Real.log 2 < strongCouplingStringTension (1 / 320) ∧
      0 < wilsonW (N := 2) (torusPlaquettes 4 (2 * 3)) (1 / 320) 0 0 1 2 2 ∧
      wilsonW (N := 2) (torusPlaquettes 4 (2 * 3)) (1 / 320) 0 0 1 1 1 ^ (2 * 2) ≤
        wilsonW (N := 2) (torusPlaquettes 4 (2 * 3)) (1 / 320) 0 0 1 2 2 ∧
      wilsonW (N := 2) (torusPlaquettes 4 (2 * 3)) (1 / 320) 0 0 1 2 2 ≤
        Real.exp (-strongCouplingStringTension (1 / 320) * ((2 : ℝ) * (2 : ℝ))) ∧
      ¬ (|wilsonW (N := 1) (torusPlaquettes 4 (2 * 3)) (1 / 320) 0 0 1 2 2| ≤
        Real.exp (-Real.log 2 * ((2 : ℝ) * (2 : ℝ)))) := by
  have hst := strongCouplingStringTension_pos (β := 1 / 320) (by norm_num) (by norm_num)
  have htw := wilsonW_even_torus_two_sided_area_law (m := 3) (β := 1 / 320)
    (by norm_num) (by norm_num) 0 0 1 (by decide) 2 2 (by omega) (by omega) (by omega) (by omega)
  refine ⟨hst, htw.1, htw.2.1, htw.2.2, ?_⟩
  rw [wilsonW_N_one_violates_area_law, abs_one]
  have hlt : Real.exp (-Real.log 2 * ((2 : ℝ) * (2 : ℝ))) < 1 := by
    rw [Real.exp_lt_one_iff]
    nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  linarith

end AreaLawMain

assert_no_sorry centerPhase_ne_one
assert_no_sorry matToEuc_norm_mul_left
assert_no_sorry matToEuc_norm_mul_right
assert_no_sorry abs_re_trace_mul_le
assert_no_sorry slab_disconnected_fiber_zero
assert_no_sorry norm_slabOp_le
assert_no_sorry abs_wilsonW_durhuusFrohlich_geometric
assert_no_sorry strongCouplingStringTension_pos
assert_no_sorry wilsonW_durhuusFrohlich_area_law_beta
assert_no_sorry wilsonW_durhuusFrohlich_area_law_uniform
assert_no_sorry wilsonW_even_torus_two_sided_area_law
assert_no_sorry durhuusFrohlich_and_decayRate_four_log_two
assert_no_sorry wilsonW_N_one_violates_area_law
assert_no_sorry wilsonW_area_law_nonvacuous_witness

assert_pure_kernel centerPhase_ne_one
assert_pure_kernel matToEuc_norm_mul_left
assert_pure_kernel matToEuc_norm_mul_right
assert_pure_kernel abs_re_trace_mul_le
assert_pure_kernel slab_disconnected_fiber_zero
assert_pure_kernel norm_slabOp_le
assert_pure_kernel abs_wilsonW_durhuusFrohlich_geometric
assert_pure_kernel strongCouplingStringTension_pos
assert_pure_kernel wilsonW_durhuusFrohlich_area_law_beta
assert_pure_kernel wilsonW_durhuusFrohlich_area_law_uniform
assert_pure_kernel wilsonW_even_torus_two_sided_area_law
assert_pure_kernel durhuusFrohlich_and_decayRate_four_log_two
assert_pure_kernel wilsonW_N_one_violates_area_law
assert_pure_kernel wilsonW_area_law_nonvacuous_witness

end PhysProof.WilsonDurhuusFrohlichAreaLaw

namespace PhysProof.Constructive

theorem transferMatrix_positive_unconditional (N : ℕ) (ν : Fin 4) {β : ℝ} (hβ : 0 ≤ β) :
    ∃! A : WilsonTransferL2.State N ν →L[ℂ] WilsonTransferL2.State N ν,
      A.IsPositive ∧ A.adjoint = A ∧ A * A = WilsonTransferL2.transfer ν hβ := by
  refine ⟨WilsonTransferL2.sqrtTransfer ν hβ,
    ⟨WilsonTransferL2.sqrtTransfer_isPositive ν hβ,
     WilsonTransferL2.sqrtTransfer_adjoint_eq_self ν hβ,
     WilsonTransferL2.sqrtTransfer_mul_self ν hβ⟩, ?_⟩
  rintro A ⟨hpos, _, hsq⟩
  exact (WilsonTransferL2.sqrtTransfer_unique ν hβ A hpos hsq).symm

theorem temporalTransferMatrix_positive_unconditional (N ds L : ℕ) [NeZero L]
    {β : ℝ} (hβ : 0 ≤ β) :
    ∃! A : WilsonTemporalTransfer.State N ds L →L[ℂ] WilsonTemporalTransfer.State N ds L,
      A.IsPositive ∧ A.adjoint = A ∧
        A * A = WilsonTemporalTransfer.temporalTransfer N ds L hβ := by
  refine ⟨WilsonTemporalTransfer.sqrtTemporalTransfer N ds L hβ,
    ⟨WilsonTemporalTransfer.sqrtTemporalTransfer_isPositive N ds L hβ,
     by
       rw [← ContinuousLinearMap.star_eq_adjoint,
         (WilsonTemporalTransfer.sqrtTemporalTransfer_isSelfAdjoint N ds L hβ).star_eq],
     WilsonTemporalTransfer.sqrtTemporalTransfer_mul_self N ds L hβ⟩, ?_⟩
  rintro A ⟨hpos, _, hsq⟩
  exact (WilsonTemporalTransfer.sqrtTemporalTransfer_unique N ds L hβ A hpos hsq).symm

assert_no_sorry transferMatrix_positive_unconditional
assert_no_sorry temporalTransferMatrix_positive_unconditional
assert_pure_kernel transferMatrix_positive_unconditional
assert_pure_kernel temporalTransferMatrix_positive_unconditional

end PhysProof.Constructive
