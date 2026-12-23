import PhysProof.Physics.GUT.ElitzurInequality
import PhysProof.Physics.QFT.Constructive.HaarPointExpectation
import PhysProof.Physics.QFT.Constructive.WilsonGibbsMeasure
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Covariance
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Fröhlich-Morchio-Strocchi Mechanism — Finite-lattice SU(2) gauge-Higgs composite Higgs and vector triplet observables with simultaneous Elitzur VEV vanishing. -/

noncomputable section

namespace PhysProof.FmsMechanism

open Matrix MeasureTheory ProbabilityTheory WilsonConfiguration WilsonGibbs ElitzurInequality
open scoped ENNReal

abbrev SU2 : Type := GaugeGroup 2

abbrev HiggsDoublet : Type := Fin 2 → ℂ

def higgsNormSq (φ : HiggsDoublet) : ℝ :=
  Complex.normSq (φ 0) + Complex.normSq (φ 1)

theorem higgsNormSq_nonneg (φ : HiggsDoublet) : 0 ≤ higgsNormSq φ :=
  add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

def higgsMatrix (φ : HiggsDoublet) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![φ 0, -star (φ 1); φ 1, star (φ 0)]

def pauliMat : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | ⟨0, _⟩ => !![0, 1; 1, 0]
  | ⟨1, _⟩ => !![0, -Complex.I; Complex.I, 0]
  | ⟨2, _⟩ => !![1, 0; 0, -1]

theorem su2_conjTranspose_eq_adjugate (g : SU2) : g.1ᴴ = g.1.adjugate := by
  have hmem := Matrix.mem_specialUnitaryGroup_iff.mp g.2
  have hu : g.1ᴴ * g.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp hmem.1
  have hadj : g.1 * g.1.adjugate = 1 := by
    rw [Matrix.mul_adjugate, hmem.2, one_smul]
  calc g.1ᴴ = g.1ᴴ * 1 := (Matrix.mul_one _).symm
    _ = g.1ᴴ * (g.1 * g.1.adjugate) := by rw [hadj]
    _ = (g.1ᴴ * g.1) * g.1.adjugate := (Matrix.mul_assoc _ _ _).symm
    _ = g.1.adjugate := by rw [hu, Matrix.one_mul]

theorem su2_entry_one_one (g : SU2) : g.1 1 1 = star (g.1 0 0) := by
  have h := congrFun₂ (su2_conjTranspose_eq_adjugate g) 0 0
  simp only [Matrix.conjTranspose_apply, Matrix.adjugate_fin_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero] at h
  exact h.symm

theorem su2_entry_zero_one (g : SU2) : g.1 0 1 = -star (g.1 1 0) := by
  have h := congrFun₂ (su2_conjTranspose_eq_adjugate g) 1 0
  simp only [Matrix.conjTranspose_apply, Matrix.adjugate_fin_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero] at h
  have h' := congrArg star h
  simp only [star_star, star_neg] at h'
  exact h'

theorem su2_normSq_col0 (g : SU2) :
    Complex.normSq (g.1 0 0) + Complex.normSq (g.1 1 0) = 1 := by
  have hmem := Matrix.mem_specialUnitaryGroup_iff.mp g.2
  have hu := congrFun₂ (Matrix.mem_unitaryGroup_iff'.mp hmem.1) 0 0
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Fin.sum_univ_two, Matrix.one_apply_eq] at hu
  have h0 : star (g.1 0 0) * g.1 0 0 = (Complex.normSq (g.1 0 0) : ℂ) := by
    rw [mul_comm]; exact Complex.mul_conj (g.1 0 0)
  have h1 : star (g.1 1 0) * g.1 1 0 = (Complex.normSq (g.1 1 0) : ℂ) := by
    rw [mul_comm]; exact Complex.mul_conj (g.1 1 0)
  rw [h0, h1] at hu
  exact_mod_cast hu

theorem higgsMatrix_left_covariant (g : SU2) (φ : HiggsDoublet) :
    higgsMatrix (g.1.mulVec φ) = g.1 * higgsMatrix φ := by
  have h11 := su2_entry_one_one g
  have h01 := su2_entry_zero_one g
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [higgsMatrix, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      h11, h01]
  ring

theorem higgsMatrix_conjTranspose_mul (φ : HiggsDoublet) :
    (higgsMatrix φ)ᴴ * higgsMatrix φ = ((higgsNormSq φ : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h0 : (starRingEnd ℂ) (φ 0) * φ 0 = (Complex.normSq (φ 0) : ℂ) := by
    rw [mul_comm]; exact Complex.mul_conj (φ 0)
  have h1 : (starRingEnd ℂ) (φ 1) * φ 1 = (Complex.normSq (φ 1) : ℂ) := by
    rw [mul_comm]; exact Complex.mul_conj (φ 1)
  have h0' : φ 0 * (starRingEnd ℂ) (φ 0) = (Complex.normSq (φ 0) : ℂ) := Complex.mul_conj (φ 0)
  have h1' : φ 1 * (starRingEnd ℂ) (φ 1) = (Complex.normSq (φ 1) : ℂ) := Complex.mul_conj (φ 1)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [higgsMatrix, higgsNormSq, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, h0, h1, h0', h1'] <;>
    ring

theorem higgsMatrix_det (φ : HiggsDoublet) :
    (higgsMatrix φ).det = ((higgsNormSq φ : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two]
  simp only [higgsMatrix, higgsNormSq, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Complex.ofReal_add]
  have h0 : φ 0 * star (φ 0) = (Complex.normSq (φ 0) : ℂ) := Complex.mul_conj (φ 0)
  have h1 : φ 1 * star (φ 1) = (Complex.normSq (φ 1) : ℂ) := Complex.mul_conj (φ 1)
  rw [neg_mul, sub_neg_eq_add, mul_comm (star (φ 1)) (φ 1), h0, h1]

theorem higgsNormSq_gauge_inv (g : SU2) (φ : HiggsDoublet) :
    higgsNormSq (g.1.mulVec φ) = higgsNormSq φ := by
  have hdet := higgsMatrix_det (g.1.mulVec φ)
  rw [higgsMatrix_left_covariant, Matrix.det_mul, (Matrix.mem_specialUnitaryGroup_iff.mp g.2).2,
    one_mul, higgsMatrix_det] at hdet
  exact_mod_cast hdet.symm

def gaugeActLink {V E : Type*} (G : LinkGraph V E) (g : V → SU2) (U : E → SU2) : E → SU2 :=
  fun e => g (G.src e) * U e * (g (G.tgt e))⁻¹

def gaugeActHiggs {V : Type*} (g : V → SU2) (Φ : V → HiggsDoublet) : V → HiggsDoublet :=
  fun x => (g x).1.mulVec (Φ x)

def higgsHopping {V E : Type*} (G : LinkGraph V E) (e : E)
    (U : E → SU2) (Φ : V → HiggsDoublet) : ℝ :=
  ((star (Φ (G.src e))) ⬝ᵥ (U e).1.mulVec (Φ (G.tgt e))).re

theorem higgsHopping_gauge_inv {V E : Type*} (G : LinkGraph V E) (e : E)
    (g : V → SU2) (U : E → SU2) (Φ : V → HiggsDoublet) :
    higgsHopping G e (gaugeActLink G g U) (gaugeActHiggs g Φ) = higgsHopping G e U Φ := by
  unfold higgsHopping gaugeActLink gaugeActHiggs
  congr 1
  have hsrc : (g (G.src e)).1ᴴ * (g (G.src e)).1 = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp (g (G.src e)).2).1
  have htgt : ((g (G.tgt e))⁻¹).1 * (g (G.tgt e)).1 = 1 := by
    have h := congrArg Subtype.val (inv_mul_cancel (g (G.tgt e)))
    exact h
  have hvec : (g (G.src e) * U e * (g (G.tgt e))⁻¹).1.mulVec ((g (G.tgt e)).1.mulVec (Φ (G.tgt e))) =
      (g (G.src e)).1.mulVec ((U e).1.mulVec (Φ (G.tgt e))) := by
    change ((g (G.src e)).1 * (U e).1 * ((g (G.tgt e))⁻¹).1).mulVec
      ((g (G.tgt e)).1.mulVec (Φ (G.tgt e))) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, htgt, Matrix.mul_one,
      ← Matrix.mulVec_mulVec]
  rw [hvec, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    hsrc, Matrix.one_mulVec]

def fmsHiggsComposite {V : Type*} (Φ : V → HiggsDoublet) (x : V) : ℝ :=
  higgsNormSq (Φ x)

def fmsVectorComposite {V E : Type*} (G : LinkGraph V E) (a : Fin 3) (e : E)
    (U : E → SU2) (Φ : V → HiggsDoublet) : ℝ :=
  (Matrix.trace (pauliMat a * (higgsMatrix (Φ (G.src e)))ᴴ * (U e).1 *
    higgsMatrix (Φ (G.tgt e)))).im

theorem fmsHiggsComposite_gauge_inv {V : Type*} (g : V → SU2) (Φ : V → HiggsDoublet) (x : V) :
    fmsHiggsComposite (gaugeActHiggs g Φ) x = fmsHiggsComposite Φ x :=
  higgsNormSq_gauge_inv (g x) (Φ x)

theorem fmsVectorComposite_gauge_inv {V E : Type*} (G : LinkGraph V E) (a : Fin 3) (e : E)
    (g : V → SU2) (U : E → SU2) (Φ : V → HiggsDoublet) :
    fmsVectorComposite G a e (gaugeActLink G g U) (gaugeActHiggs g Φ) =
      fmsVectorComposite G a e U Φ := by
  unfold fmsVectorComposite gaugeActLink gaugeActHiggs
  apply congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (Matrix.trace M).im)
  rw [higgsMatrix_left_covariant, higgsMatrix_left_covariant, Matrix.conjTranspose_mul]
  have hsrc : (g (G.src e)).1ᴴ * (g (G.src e)).1 = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp (g (G.src e)).2).1
  have htgt : ((g (G.tgt e))⁻¹).1 * (g (G.tgt e)).1 = 1 :=
    congrArg Subtype.val (inv_mul_cancel (g (G.tgt e)))
  change pauliMat a * ((higgsMatrix (Φ (G.src e)))ᴴ * (g (G.src e)).1ᴴ) *
      ((g (G.src e)).1 * (U e).1 * ((g (G.tgt e))⁻¹).1) *
      ((g (G.tgt e)).1 * higgsMatrix (Φ (G.tgt e))) = _
  calc pauliMat a * ((higgsMatrix (Φ (G.src e)))ᴴ * (g (G.src e)).1ᴴ) *
        ((g (G.src e)).1 * (U e).1 * ((g (G.tgt e))⁻¹).1) *
        ((g (G.tgt e)).1 * higgsMatrix (Φ (G.tgt e)))
      = pauliMat a * (higgsMatrix (Φ (G.src e)))ᴴ *
        ((g (G.src e)).1ᴴ * (g (G.src e)).1) * (U e).1 *
        (((g (G.tgt e))⁻¹).1 * (g (G.tgt e)).1) * higgsMatrix (Φ (G.tgt e)) := by
          simp only [Matrix.mul_assoc]
    _ = pauliMat a * (higgsMatrix (Φ (G.src e)))ᴴ * (U e).1 *
        higgsMatrix (Φ (G.tgt e)) := by
          rw [hsrc, htgt, Matrix.mul_one, Matrix.mul_one]

def higgsPhase (φ : HiggsDoublet) (hφ : 0 < higgsNormSq φ) : SU2 :=
  ⟨(((Real.sqrt (higgsNormSq φ))⁻¹ : ℝ) : ℂ) • higgsMatrix φ, by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    have hsq : Real.sqrt (higgsNormSq φ) * Real.sqrt (higgsNormSq φ) = higgsNormSq φ :=
      Real.mul_self_sqrt hφ.le
    have hinv_sq : (Real.sqrt (higgsNormSq φ))⁻¹ * (Real.sqrt (higgsNormSq φ))⁻¹ *
        higgsNormSq φ = 1 := by
      rw [← mul_inv, hsq, inv_mul_cancel₀ hφ.ne']
    constructor
    · rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
        Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul,
        higgsMatrix_conjTranspose_mul, smul_smul, smul_smul]
      have hsc : (((Real.sqrt (higgsNormSq φ))⁻¹ : ℝ) : ℂ) *
          (((Real.sqrt (higgsNormSq φ))⁻¹ : ℝ) : ℂ) * ((higgsNormSq φ : ℝ) : ℂ) = 1 := by
        exact_mod_cast hinv_sq
      rw [hsc, one_smul]
    · rw [Matrix.det_smul, Fintype.card_fin, higgsMatrix_det, sq]
      exact_mod_cast hinv_sq⟩

theorem higgsMatrix_eq_sqrt_smul_phase (φ : HiggsDoublet) (hφ : 0 < higgsNormSq φ) :
    higgsMatrix φ = ((Real.sqrt (higgsNormSq φ) : ℝ) : ℂ) • (higgsPhase φ hφ).1 := by
  have hne : (Real.sqrt (higgsNormSq φ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hφ).ne'
  simp only [higgsPhase, smul_smul]
  have h1 : ((Real.sqrt (higgsNormSq φ) : ℝ) : ℂ) * (((Real.sqrt (higgsNormSq φ))⁻¹ : ℝ) : ℂ) = 1 := by
    exact_mod_cast mul_inv_cancel₀ (Real.sqrt_pos.mpr hφ).ne'
  rw [h1, one_smul]

theorem higgsPhase_gauge_covariant (g : SU2) (φ : HiggsDoublet) (hφ : 0 < higgsNormSq φ) :
    higgsPhase (g.1.mulVec φ) (by rwa [higgsNormSq_gauge_inv]) = g * higgsPhase φ hφ := by
  apply Subtype.ext
  change ((((Real.sqrt (higgsNormSq (g.1.mulVec φ)))⁻¹ : ℝ) : ℂ) • higgsMatrix (g.1.mulVec φ)) =
    g.1 * ((((Real.sqrt (higgsNormSq φ))⁻¹ : ℝ) : ℂ) • higgsMatrix φ)
  rw [higgsNormSq_gauge_inv, higgsMatrix_left_covariant, Matrix.mul_smul]

def dressedLink {V E : Type*} (G : LinkGraph V E) (e : E) (U : E → SU2)
    (Φ : V → HiggsDoublet)
    (hsrc : 0 < higgsNormSq (Φ (G.src e)))
    (htgt : 0 < higgsNormSq (Φ (G.tgt e))) : SU2 :=
  (higgsPhase (Φ (G.src e)) hsrc)⁻¹ * U e * higgsPhase (Φ (G.tgt e)) htgt

theorem dressedLink_gauge_inv {V E : Type*} (G : LinkGraph V E) (e : E)
    (g : V → SU2) (U : E → SU2) (Φ : V → HiggsDoublet)
    (hsrc : 0 < higgsNormSq (Φ (G.src e)))
    (htgt : 0 < higgsNormSq (Φ (G.tgt e))) :
    dressedLink G e (gaugeActLink G g U) (gaugeActHiggs g Φ)
      (by rwa [gaugeActHiggs, higgsNormSq_gauge_inv])
      (by rwa [gaugeActHiggs, higgsNormSq_gauge_inv]) =
      dressedLink G e U Φ hsrc htgt := by
  unfold dressedLink gaugeActLink gaugeActHiggs
  rw [higgsPhase_gauge_covariant (g (G.src e)) (Φ (G.src e)) hsrc,
    higgsPhase_gauge_covariant (g (G.tgt e)) (Φ (G.tgt e)) htgt]
  group

def radialHiggs {V : Type*} (r : V → ℝ) (h : V → SU2) : V → HiggsDoublet :=
  fun x i => (r x : ℂ) * (h x).1 i 0

theorem radialHiggs_normSq {V : Type*} (r : V → ℝ) (h : V → SU2) (x : V) :
    higgsNormSq (radialHiggs r h x) = r x ^ 2 := by
  unfold higgsNormSq radialHiggs
  rw [map_mul, map_mul, Complex.normSq_ofReal, ← mul_add, su2_normSq_col0, mul_one, sq]

theorem fmsHiggsComposite_radial_expansion {V : Type*} (v : ℝ) (η : V → ℝ) (h : V → SU2) (x : V) :
    fmsHiggsComposite (radialHiggs (fun y => v + η y) h) x =
      v ^ 2 + 2 * v * η x + η x ^ 2 := by
  unfold fmsHiggsComposite
  rw [radialHiggs_normSq]
  ring

theorem fmsHiggsComposite_covariance_expansion {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (η₁ η₂ : Ω → ℝ) (v : ℝ)
    (hη₁ : MemLp η₁ 2 μ) (hη₂ : MemLp η₂ 2 μ)
    (hsq₁ : MemLp (fun ω => η₁ ω ^ 2) 2 μ) (hsq₂ : MemLp (fun ω => η₂ ω ^ 2) 2 μ) :
    covariance (fun ω => v ^ 2 + 2 * v * η₁ ω + η₁ ω ^ 2)
      (fun ω => v ^ 2 + 2 * v * η₂ ω + η₂ ω ^ 2) μ =
      4 * v ^ 2 * covariance η₁ η₂ μ +
      2 * v * (covariance η₁ (fun ω => η₂ ω ^ 2) μ + covariance (fun ω => η₁ ω ^ 2) η₂ μ) +
      covariance (fun ω => η₁ ω ^ 2) (fun ω => η₂ ω ^ 2) μ := by
  have hm1 : MemLp (fun ω => 2 * v * η₁ ω) 2 μ := hη₁.const_mul (2 * v)
  have hm2 : MemLp (fun ω => 2 * v * η₂ ω) 2 μ := hη₂.const_mul (2 * v)
  have hc1 : (fun ω => v ^ 2 + 2 * v * η₁ ω + η₁ ω ^ 2) =
      (fun ω => v ^ 2 + (2 * v * η₁ ω + η₁ ω ^ 2)) := by funext ω; ring
  have hc2 : (fun ω => v ^ 2 + 2 * v * η₂ ω + η₂ ω ^ 2) =
      (fun ω => v ^ 2 + (2 * v * η₂ ω + η₂ ω ^ 2)) := by funext ω; ring
  have hint1 : Integrable (fun ω => 2 * v * η₁ ω + η₁ ω ^ 2) μ :=
    (hm1.add hsq₁).integrable one_le_two
  have hint2 : Integrable (fun ω => 2 * v * η₂ ω + η₂ ω ^ 2) μ :=
    (hm2.add hsq₂).integrable one_le_two
  have hcl : ∀ (c : ℝ) (X Y : Ω → ℝ),
      covariance (fun ω => c * X ω) Y μ = c * covariance X Y μ := by
    intro c X Y
    unfold covariance
    simp only [integral_const_mul, ← mul_sub, mul_assoc]
  have hcr : ∀ (c : ℝ) (X Y : Ω → ℝ),
      covariance X (fun ω => c * Y ω) μ = c * covariance X Y μ := by
    intro c X Y
    rw [covariance_comm, hcl, covariance_comm]
  rw [hc1, hc2, covariance_const_add_left hint1, covariance_const_add_right hint2]
  change covariance ((fun ω => 2 * v * η₁ ω) + (fun ω => η₁ ω ^ 2))
    ((fun ω => 2 * v * η₂ ω) + (fun ω => η₂ ω ^ 2)) μ = _
  rw [covariance_add_left hm1 hsq₁ (hm2.add hsq₂),
    covariance_add_right hm1 hm2 hsq₂,
    covariance_add_right hsq₁ hm2 hsq₂,
    hcl, hcr, hcl, hcr]
  ring

theorem fmsVectorComposite_dressed_eq {V E : Type*} (G : LinkGraph V E) (a : Fin 3) (e : E)
    (U : E → SU2) (Φ : V → HiggsDoublet)
    (hsrc : 0 < higgsNormSq (Φ (G.src e)))
    (htgt : 0 < higgsNormSq (Φ (G.tgt e))) :
    fmsVectorComposite G a e U Φ =
      Real.sqrt (higgsNormSq (Φ (G.src e))) * Real.sqrt (higgsNormSq (Φ (G.tgt e))) *
        (Matrix.trace (pauliMat a * (dressedLink G e U Φ hsrc htgt).1)).im := by
  unfold fmsVectorComposite dressedLink
  have h1 := higgsMatrix_eq_sqrt_smul_phase (Φ (G.src e)) hsrc
  have h2 := higgsMatrix_eq_sqrt_smul_phase (Φ (G.tgt e)) htgt
  have hinv : ((higgsPhase (Φ (G.src e)) hsrc)⁻¹).1 = (higgsPhase (Φ (G.src e)) hsrc).1ᴴ := by
    show ((higgsPhase (Φ (G.src e)) hsrc)⁻¹).1 = star (higgsPhase (Φ (G.src e)) hsrc).1
    rfl
  rw [h1, h2, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.trace_smul, smul_eq_mul,
    ← Complex.ofReal_mul, Complex.im_ofReal_mul]
  rw [mul_comm (Real.sqrt (higgsNormSq (Φ (G.tgt e)))) (Real.sqrt (higgsNormSq (Φ (G.src e))))]
  apply congrArg (fun x : ℝ =>
    Real.sqrt (higgsNormSq (Φ (G.src e))) * Real.sqrt (higgsNormSq (Φ (G.tgt e))) * x)
  apply congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (Matrix.trace M).im)
  change pauliMat a * (higgsPhase (Φ (G.src e)) hsrc).1ᴴ * (U e).1 *
      (higgsPhase (Φ (G.tgt e)) htgt).1 =
    pauliMat a * (((higgsPhase (Φ (G.src e)) hsrc)⁻¹).1 * (U e).1 *
      (higgsPhase (Φ (G.tgt e)) htgt).1)
  rw [hinv]
  simp only [Matrix.mul_assoc]

def su2VectorComp (a : Fin 3) (V : SU2) : ℝ :=
  (Matrix.trace (pauliMat a * V.1)).im / 2

theorem su2_quaternion_norm_eq_one (V : SU2) :
    (V.1 0 0).re ^ 2 + ∑ a : Fin 3, su2VectorComp a V ^ 2 = 1 := by
  have h11 := su2_entry_one_one V
  have h01 := su2_entry_zero_one V
  have hns := su2_normSq_col0 V
  have h0 : su2VectorComp 0 V = (V.1 1 0).im := by
    unfold su2VectorComp pauliMat
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue, zero_mul, one_mul, zero_add, add_zero, h01, Complex.add_im,
      Complex.neg_im, Complex.star_def, Complex.conj_im]
    ring
  have h1 : su2VectorComp 1 V = -(V.1 1 0).re := by
    unfold su2VectorComp pauliMat
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue, zero_mul, zero_add, add_zero, h01, Complex.add_im, neg_mul,
      Complex.neg_im, Complex.mul_im, Complex.I_re, Complex.I_im, one_mul,
      Complex.star_def, Complex.neg_re, Complex.conj_re]
    ring
  have h2 : su2VectorComp 2 V = (V.1 0 0).im := by
    unfold su2VectorComp pauliMat
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue, zero_mul, one_mul, neg_one_mul, zero_add, add_zero, h11,
      Complex.add_im, Complex.neg_im, Complex.star_def, Complex.conj_im]
    ring
  rw [Fin.sum_univ_three, h0, h1, h2]
  simp only [Complex.normSq_apply] at hns
  nlinarith

theorem su2_proca_mass_lower_bound (V : SU2) :
    (∑ a : Fin 3, su2VectorComp a V ^ 2) / 2 ≤ 1 - (V.1 0 0).re := by
  have hq := su2_quaternion_norm_eq_one V
  have hsum_nn : 0 ≤ ∑ a : Fin 3, su2VectorComp a V ^ 2 :=
    Finset.sum_nonneg fun a _ => sq_nonneg _
  have hc_le : (V.1 0 0).re ≤ 1 := by nlinarith
  have hc_ge : -1 ≤ (V.1 0 0).re := by nlinarith
  nlinarith

def fixedLengthHiggs {V : Type*} (v : ℝ) (h : V → SU2) : V → HiggsDoublet :=
  fun x i => (v : ℂ) * (h x).1 i 0

theorem fixedLengthHiggs_normSq {V : Type*} (v : ℝ) (h : V → SU2) (x : V) :
    higgsNormSq (fixedLengthHiggs v h x) = v ^ 2 := by
  unfold higgsNormSq fixedLengthHiggs
  rw [map_mul, map_mul, Complex.normSq_ofReal, ← mul_add, su2_normSq_col0, mul_one, sq]

theorem fixedLengthHiggs_gauge_covariant {V : Type*} (v : ℝ) (g h : V → SU2) (x : V) :
    gaugeActHiggs g (fixedLengthHiggs v h) x = fixedLengthHiggs v (fun y => g y * h y) x := by
  ext i
  simp only [gaugeActHiggs, fixedLengthHiggs, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Submonoid.coe_mul, Matrix.mul_apply]
  ring

abbrev GaugeHiggsConfig (V E : Type*) : Type _ := ConfigSpace 2 E × ConfigSpace 2 V

def IsGaugeInvariantHiggsAction {V E : Type*} (G : LinkGraph V E)
    (S : GaugeHiggsConfig V E → ℝ) : Prop :=
  ∀ (g : V → SU2) (p : GaugeHiggsConfig V E),
    S (gaugeActLink G g p.1, fun y => g y * p.2 y) = S p

def centerSiteGauge {V : Type*} [DecidableEq V] (x₀ : V) : V → SU2 :=
  Function.update (1 : V → SU2) x₀ negOneSU2

def centerSiteShift {V E : Type*} [DecidableEq V] (G : LinkGraph V E) (x₀ : V) :
    GaugeHiggsConfig V E :=
  (fun e => centerSiteGauge x₀ (G.src e) * (centerSiteGauge x₀ (G.tgt e))⁻¹,
   centerSiteGauge x₀)

theorem negOneSU2_inv_self : (negOneSU2 : SU2)⁻¹ = negOneSU2 :=
  inv_eq_of_mul_eq_one_right (by apply Subtype.ext; simp [coe_negOneSU2])

theorem negOneSU2_commute (g : SU2) : Commute (negOneSU2 : SU2) g := by
  change negOneSU2 * g = g * negOneSU2
  apply Subtype.ext
  simp [coe_negOneSU2]

theorem centerSiteShift_mul_eq {V E : Type*} [DecidableEq V] (G : LinkGraph V E) (x₀ : V)
    (p : GaugeHiggsConfig V E) :
    centerSiteShift G x₀ * p =
      (gaugeActLink G (centerSiteGauge x₀) p.1, fun y => centerSiteGauge x₀ y * p.2 y) := by
  apply Prod.ext
  · funext e
    change centerSiteGauge x₀ (G.src e) * (centerSiteGauge x₀ (G.tgt e))⁻¹ * p.1 e =
      centerSiteGauge x₀ (G.src e) * p.1 e * (centerSiteGauge x₀ (G.tgt e))⁻¹
    have hcomm : Commute (centerSiteGauge x₀ (G.tgt e))⁻¹ (p.1 e) := by
      unfold centerSiteGauge
      by_cases h : G.tgt e = x₀
      · rw [h, Function.update_self, negOneSU2_inv_self]
        exact negOneSU2_commute (p.1 e)
      · rw [Function.update_of_ne h, Pi.one_apply, inv_one]
        exact Commute.one_left _
    rw [mul_assoc, hcomm.eq, ← mul_assoc]
  · rfl

noncomputable def gaugeHiggsHaar (V E : Type*) [Fintype V] [Fintype E] :
    Measure (GaugeHiggsConfig V E) :=
  (configMeasure 2 E).prod (configMeasure 2 V)

local instance gaugeHiggsHaar_isProbability (V E : Type*) [Fintype V] [Fintype E] :
    IsProbabilityMeasure (gaugeHiggsHaar V E) := by
  unfold gaugeHiggsHaar
  infer_instance

theorem configMeasure_isMulLeftInvariant (E : Type*) [Fintype E] :
    (configMeasure 2 E).IsMulLeftInvariant := by
  refine ⟨fun g => ?_⟩
  have hmap : (fun U : ConfigSpace 2 E => g * U) = fun U e => g e * U e := rfl
  rw [hmap]
  have hpi := Measure.pi_map_pi (μ := fun _ : E => suHaar 2)
    (f := fun e (u : SU2) => g e * u)
    (fun e => (measurable_const_mul (g e)).aemeasurable)
  rw [hpi]
  congr 1
  funext e
  exact map_mul_left_eq_self (suHaar 2) (g e)

local instance gaugeHiggsHaar_isMulLeftInvariant (V E : Type*) [Fintype V] [Fintype E] :
    (gaugeHiggsHaar V E).IsMulLeftInvariant := by
  have := configMeasure_isMulLeftInvariant E
  have := configMeasure_isMulLeftInvariant V
  refine ⟨fun g => ?_⟩
  unfold gaugeHiggsHaar
  have hprod : (fun p : GaugeHiggsConfig V E => g * p) = Prod.map (g.1 * ·) (g.2 * ·) := rfl
  rw [hprod, ← Measure.map_prod_map _ _ (measurable_const_mul g.1) (measurable_const_mul g.2),
    map_mul_left_eq_self, map_mul_left_eq_self]

noncomputable def fmsGibbs {V E : Type*} [Fintype V] [Fintype E]
    (S : GaugeHiggsConfig V E → ℝ) (β : ℝ) : Measure (GaugeHiggsConfig V E) :=
  gibbsMeasure (gaugeHiggsHaar V E) S β

theorem fms_elitzur_naive_vev_zero {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (G : LinkGraph V E) (S : GaugeHiggsConfig V E → ℝ) (hS : Continuous S)
    (hinv : IsGaugeInvariantHiggsAction G S) (β v : ℝ) (x₀ : V) (i : Fin 2) :
    (∫ p, fixedLengthHiggs v p.2 x₀ i ∂fmsGibbs S β) = 0 := by
  let μ := gaugeHiggsHaar V E
  let g₀ : GaugeHiggsConfig V E := centerSiteShift G x₀
  have hSshift : ∀ p, S (g₀ * p) = S p := fun p => by
    rw [centerSiteShift_mul_eq]; exact hinv (centerSiteGauge x₀) p
  have hflip : ∀ p : GaugeHiggsConfig V E,
      fixedLengthHiggs v (g₀ * p).2 x₀ i = -fixedLengthHiggs v p.2 x₀ i := by
    intro p
    change (v : ℂ) * ((centerSiteGauge x₀ x₀ * p.2 x₀ : SU2) : Matrix (Fin 2) (Fin 2) ℂ) i 0 =
      -((v : ℂ) * (p.2 x₀ : Matrix (Fin 2) (Fin 2) ℂ) i 0)
    have hcx : centerSiteGauge x₀ x₀ = negOneSU2 := by simp [centerSiteGauge]
    rw [hcx]
    have hmat : ((negOneSU2 * p.2 x₀ : SU2) : Matrix (Fin 2) (Fin 2) ℂ) = -(p.2 x₀).1 := by
      simp [coe_negOneSU2]
    rw [hmat, Matrix.neg_apply, mul_neg]
  have hwt : ∀ p, ((ENNReal.ofReal (partitionZ μ S β))⁻¹ *
      ENNReal.ofReal (Real.exp (-β * S p))).toReal =
      (partitionZ μ S β)⁻¹ * Real.exp (-β * S p) := by
    intro p
    rw [ENNReal.toReal_mul, ← ENNReal.ofReal_inv_of_pos (partitionZ_pos μ S hS β),
      ENNReal.toReal_ofReal (inv_nonneg.mpr (partitionZ_pos μ S hS β).le),
      ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hf_eq : (∫ p, fixedLengthHiggs v p.2 x₀ i ∂fmsGibbs S β) =
      ∫ p, ((partitionZ μ S β)⁻¹ * Real.exp (-β * S p)) • fixedLengthHiggs v p.2 x₀ i ∂μ := by
    unfold fmsGibbs gibbsMeasure
    rw [integral_smul_measure, integral_withDensity_eq_integral_toReal_smul]
    · simp only [ENNReal.toReal_inv, ENNReal.toReal_ofReal (partitionZ_pos (gaugeHiggsHaar V E) S hS β).le,
        ENNReal.toReal_ofReal (Real.exp_pos _).le, ← integral_smul, smul_smul]
      rfl
    · exact (Real.continuous_exp.comp (continuous_const.mul hS)).measurable.ennreal_ofReal
    · exact Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [hf_eq]
  apply integral_eq_zero_of_mul_left_eq_neg (g := g₀)
  intro p
  rw [hSshift p, hflip p, smul_neg]

theorem fms_composite_higgs_expect_eq_v_sq {V E : Type*} [Fintype V] [Fintype E]
    (S : GaugeHiggsConfig V E → ℝ) (hS : Continuous S) (β v : ℝ) (x₀ : V) :
    (∫ p, fmsHiggsComposite (fixedLengthHiggs v p.2) x₀ ∂fmsGibbs S β) = v ^ 2 := by
  have : IsProbabilityMeasure (fmsGibbs S β) :=
    gibbsMeasure_isProbability (gaugeHiggsHaar V E) S hS β
  have hconst : (fun p : GaugeHiggsConfig V E => fmsHiggsComposite (fixedLengthHiggs v p.2) x₀) =
      fun _ => v ^ 2 := by
    funext p
    exact fixedLengthHiggs_normSq v p.2 x₀
  rw [hconst, integral_const, probReal_univ, one_smul]

def pauliSU2 (a : Fin 3) : SU2 :=
  ⟨Complex.I • pauliMat a, by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    fin_cases a
    · constructor
      · rw [Matrix.mem_unitaryGroup_iff']
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [pauliMat, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I]
      · simp [pauliMat, Matrix.det_fin_two, Complex.I_mul_I]
    · constructor
      · rw [Matrix.mem_unitaryGroup_iff']
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [pauliMat, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I]
      · simp [pauliMat, Matrix.det_fin_two, Complex.I_mul_I]
    · constructor
      · rw [Matrix.mem_unitaryGroup_iff']
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [pauliMat, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I]
      · simp [pauliMat, Matrix.det_fin_two, Complex.I_mul_I]⟩

theorem trace_pauliMat_pauliSU2_im (a : Fin 3) :
    (Matrix.trace (pauliMat a * (pauliSU2 a).1)).im = 2 := by
  fin_cases a <;>
    simp [pauliMat, pauliSU2, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.I_mul_I] <;>
    norm_num

theorem continuous_fmsVectorComposite_fixed {V E : Type*} (G : LinkGraph V E)
    (a : Fin 3) (e : E) (v : ℝ) :
    Continuous (fun p : GaugeHiggsConfig V E =>
      fmsVectorComposite G a e p.1 (fixedLengthHiggs v p.2)) := by
  have hhm : ∀ x : V, Continuous (fun h : ConfigSpace 2 V =>
      higgsMatrix (fixedLengthHiggs v h x)) := by
    intro x
    apply continuous_matrix
    intro i j
    have hc : ∀ k : Fin 2, Continuous (fun h : ConfigSpace 2 V =>
        fixedLengthHiggs v h x k) := fun k =>
      continuous_const.mul ((continuous_apply (0 : Fin 2)).comp
        ((continuous_apply k).comp
          ((continuous_subtypeVal : Continuous (fun g : SU2 => (g : Matrix (Fin 2) (Fin 2) ℂ))).comp
            (continuous_apply x))))
    fin_cases i <;> fin_cases j
    · simpa [higgsMatrix] using hc 0
    · simpa [higgsMatrix, Function.comp_def] using (continuous_star.comp (hc 1)).neg
    · simpa [higgsMatrix] using hc 1
    · simpa [higgsMatrix, Function.comp_def] using continuous_star.comp (hc 0)
  have hu : Continuous (fun p : GaugeHiggsConfig V E => (p.1 e).1) :=
    (continuous_subtypeVal : Continuous (fun g : SU2 => (g : Matrix (Fin 2) (Fin 2) ℂ))).comp
      ((continuous_apply e).comp continuous_fst)
  have hprod : Continuous (fun p : GaugeHiggsConfig V E =>
      pauliMat a * (higgsMatrix (fixedLengthHiggs v p.2 (G.src e)))ᴴ * (p.1 e).1 *
        higgsMatrix (fixedLengthHiggs v p.2 (G.tgt e))) :=
    ((continuous_const.mul ((hhm (G.src e)).comp continuous_snd).matrix_conjTranspose).mul hu).mul
      ((hhm (G.tgt e)).comp continuous_snd)
  exact Complex.continuous_im.comp hprod.matrix_trace

theorem fms_composite_vector_sq_pos {V E : Type*} [Fintype V] [Fintype E]
    (G : LinkGraph V E) (S : GaugeHiggsConfig V E → ℝ) (hS : Continuous S)
    (β : ℝ) {v : ℝ} (hv : v ≠ 0) (a : Fin 3) (e : E) :
    0 < ∫ p, fmsVectorComposite G a e p.1 (fixedLengthHiggs v p.2) ^ 2 ∂fmsGibbs S β := by
  let μ := gaugeHiggsHaar V E
  have : (suHaar 2).IsOpenPosMeasure := by unfold suHaar; infer_instance
  have : μ.IsOpenPosMeasure := by unfold μ gaugeHiggsHaar configMeasure; infer_instance
  let f : GaugeHiggsConfig V E → ℝ := fun p =>
    fmsVectorComposite G a e p.1 (fixedLengthHiggs v p.2) ^ 2
  have hf_cont : Continuous f := (continuous_fmsVectorComposite_fixed G a e v).pow 2
  let w : GaugeHiggsConfig V E → ℝ := fun p => (partitionZ μ S β)⁻¹ * Real.exp (-β * S p)
  have hw_cont : Continuous w :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul hS))
  have hw_pos : ∀ p, 0 < w p := fun p =>
    mul_pos (inv_pos.mpr (partitionZ_pos μ S hS β)) (Real.exp_pos _)
  have hint_eq : (∫ p, f p ∂fmsGibbs S β) = ∫ p, w p * f p ∂μ := by
    unfold fmsGibbs gibbsMeasure
    rw [integral_smul_measure, integral_withDensity_eq_integral_toReal_smul]
    · simp only [ENNReal.toReal_inv,
        ENNReal.toReal_ofReal (partitionZ_pos (gaugeHiggsHaar V E) S hS β).le,
        ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, w, mul_assoc]
      rw [← integral_const_mul]
    · exact (Real.continuous_exp.comp (continuous_const.mul hS)).measurable.ennreal_ofReal
    · exact Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [hint_eq]
  let p₀ : GaugeHiggsConfig V E := (fun _ => pauliSU2 a, 1)
  have hv_val : fmsVectorComposite G a e p₀.1 (fixedLengthHiggs v p₀.2) = 2 * v ^ 2 := by
    unfold fmsVectorComposite
    have hhm1 : ∀ x : V, higgsMatrix (fixedLengthHiggs v p₀.2 x) =
        ((v : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      intro x
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [p₀, fixedLengthHiggs, higgsMatrix]
    rw [hhm1 (G.src e), hhm1 (G.tgt e), Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, Matrix.conjTranspose_one]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul,
      Matrix.trace_smul, smul_eq_mul, ← Complex.ofReal_mul, Complex.im_ofReal_mul]
    change v * v * (Matrix.trace (pauliMat a * (pauliSU2 a).1)).im = 2 * v ^ 2
    rw [trace_pauliMat_pauliSU2_im a]
    ring
  have hp₀_ne : w p₀ * f p₀ ≠ 0 := by
    apply mul_ne_zero (hw_pos p₀).ne'
    dsimp only [f]
    rw [hv_val]
    positivity
  exact integral_pos_of_integrable_nonneg_ne_zero (x := p₀)
    (hw_cont.mul hf_cont)
    ((hw_cont.mul hf_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun p => mul_nonneg (hw_pos p).le (sq_nonneg _))
    hp₀_ne

def brokenVectorComposite {V E : Type*} (G : LinkGraph V E) (a : Fin 3) (e : E)
    (Φ : V → HiggsDoublet) : ℝ :=
  (Matrix.trace (pauliMat a * (higgsMatrix (Φ (G.src e)))ᴴ *
    higgsMatrix (Φ (G.tgt e)))).im

theorem brokenVectorComposite_not_gauge_inv :
    ∃ (g : Fin 2 → SU2) (Φ : Fin 2 → HiggsDoublet),
      brokenVectorComposite twoLinkGraph 0 (0 : Fin 2) (gaugeActHiggs g Φ) ≠
        brokenVectorComposite twoLinkGraph 0 (0 : Fin 2) Φ := by
  let g : Fin 2 → SU2 := fun x => if x = 0 then 1 else pauliSU2 0
  let Φ : Fin 2 → HiggsDoublet := fun _ => ![1, 0]
  refine ⟨g, Φ, ?_⟩
  have hhm : higgsMatrix (![1, 0] : HiggsDoublet) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [higgsMatrix]
  have h0 : brokenVectorComposite twoLinkGraph 0 (0 : Fin 2) Φ = 0 := by
    unfold brokenVectorComposite twoLinkGraph
    simp only [Φ, hhm, Matrix.conjTranspose_one, Matrix.mul_one]
    simp [pauliMat, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have h1 : brokenVectorComposite twoLinkGraph 0 (0 : Fin 2) (gaugeActHiggs g Φ) = 2 := by
    unfold brokenVectorComposite gaugeActHiggs twoLinkGraph
    simp only [higgsMatrix_left_covariant, Φ, hhm, Matrix.mul_one, g,
      show (1 : Fin 2) ≠ 0 by decide, ite_true, ite_false]
    change (Matrix.trace (pauliMat 0 * (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (pauliSU2 0).1)).im = 2
    rw [Matrix.conjTranspose_one, Matrix.mul_one]
    exact trace_pauliMat_pauliSU2_im 0
  rw [h0, h1]
  norm_num

def tiltedHiggsAction (p : GaugeHiggsConfig (Fin 2) (Fin 2)) : ℝ :=
  -((p.2 0).1 0 0).re

theorem continuous_tiltedHiggsAction : Continuous tiltedHiggsAction :=
  (Complex.continuous_re.comp ((continuous_apply (0 : Fin 2)).comp
    ((continuous_apply (0 : Fin 2)).comp
      ((continuous_subtypeVal : Continuous (fun g : SU2 => (g : Matrix (Fin 2) (Fin 2) ℂ))).comp
        ((continuous_apply (0 : Fin 2)).comp continuous_snd))))).neg

theorem tiltedHiggsAction_not_gauge_inv :
    ¬ IsGaugeInvariantHiggsAction twoLinkGraph tiltedHiggsAction := by
  intro hinv
  have h := hinv (centerSiteGauge (0 : Fin 2)) (1, 1)
  have hcx : centerSiteGauge (0 : Fin 2) 0 = negOneSU2 := by simp [centerSiteGauge]
  have hlhs : tiltedHiggsAction
      (gaugeActLink twoLinkGraph (centerSiteGauge (0 : Fin 2)) 1,
        fun y => centerSiteGauge (0 : Fin 2) y * (1 : ConfigSpace 2 (Fin 2)) y) = 1 := by
    unfold tiltedHiggsAction
    simp only [hcx, Pi.one_apply, mul_one, coe_negOneSU2, Matrix.neg_apply, Matrix.one_apply_eq,
      Complex.neg_re, Complex.one_re, neg_neg]
  have hrhs : tiltedHiggsAction (1, 1) = -1 := by
    unfold tiltedHiggsAction
    simp only [Pi.one_apply, OneMemClass.coe_one, Matrix.one_apply_eq, Complex.one_re]
  rw [hlhs, hrhs] at h
  norm_num at h

theorem fms_tilted_naive_vev_re_pos :
    0 < (∫ p, fixedLengthHiggs 1 p.2 0 0 ∂fmsGibbs tiltedHiggsAction 1).re := by
  let μ := gaugeHiggsHaar (Fin 2) (Fin 2)
  have : (suHaar 2).IsOpenPosMeasure := by unfold suHaar; infer_instance
  have : μ.IsOpenPosMeasure := by unfold μ gaugeHiggsHaar configMeasure; infer_instance
  let Z := partitionZ μ tiltedHiggsAction 1
  have hZpos : 0 < Z := partitionZ_pos μ tiltedHiggsAction continuous_tiltedHiggsAction 1
  let f : GaugeHiggsConfig (Fin 2) (Fin 2) → ℝ := fun p => ((p.2 0).1 0 0).re
  have hf_cont : Continuous f :=
    Complex.continuous_re.comp ((continuous_apply (0 : Fin 2)).comp
      ((continuous_apply (0 : Fin 2)).comp
        ((continuous_subtypeVal : Continuous (fun g : SU2 => (g : Matrix (Fin 2) (Fin 2) ℂ))).comp
          ((continuous_apply (0 : Fin 2)).comp continuous_snd))))
  have hφ_cont : Continuous (fun p : GaugeHiggsConfig (Fin 2) (Fin 2) =>
      fixedLengthHiggs 1 p.2 0 0) :=
    continuous_const.mul ((continuous_apply (0 : Fin 2)).comp
      ((continuous_apply (0 : Fin 2)).comp
        ((continuous_subtypeVal : Continuous (fun g : SU2 => (g : Matrix (Fin 2) (Fin 2) ℂ))).comp
          ((continuous_apply (0 : Fin 2)).comp continuous_snd))))
  have hre_int : (∫ p, fixedLengthHiggs 1 p.2 0 0 ∂fmsGibbs tiltedHiggsAction 1).re =
      Z⁻¹ * ∫ p, Real.exp (f p) * f p ∂μ := by
    unfold fmsGibbs gibbsMeasure
    rw [integral_smul_measure, integral_withDensity_eq_integral_toReal_smul]
    · have hZreal : (ENNReal.ofReal (partitionZ (gaugeHiggsHaar (Fin 2) (Fin 2))
          tiltedHiggsAction 1)).toReal = Z := ENNReal.toReal_ofReal hZpos.le
      simp only [ENNReal.toReal_inv, hZreal, ENNReal.toReal_ofReal (Real.exp_pos _).le]
      rw [Complex.real_smul, Complex.re_ofReal_mul]
      congr 1
      change Complex.reCLM (∫ p, Real.exp (-1 * tiltedHiggsAction p) •
        fixedLengthHiggs 1 p.2 0 0 ∂μ) = _
      have hint_c : Integrable (fun p : GaugeHiggsConfig (Fin 2) (Fin 2) =>
          Real.exp (-1 * tiltedHiggsAction p) • fixedLengthHiggs 1 p.2 0 0) μ :=
        ((Real.continuous_exp.comp
          (continuous_const.mul continuous_tiltedHiggsAction)).smul hφ_cont).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [← Complex.reCLM.integral_comp_comm hint_c]
      congr 1
      funext p
      simp only [Complex.reCLM_apply, Complex.real_smul, Complex.re_ofReal_mul, tiltedHiggsAction,
        neg_mul, one_mul, neg_neg, fixedLengthHiggs, Complex.ofReal_one, f]
    · exact (Real.continuous_exp.comp
        (continuous_const.mul continuous_tiltedHiggsAction)).measurable.ennreal_ofReal
    · exact Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [hre_int]
  apply mul_pos (inv_pos.mpr hZpos)
  let g₀ : GaugeHiggsConfig (Fin 2) (Fin 2) := centerSiteShift twoLinkGraph 0
  have hf_flip : ∀ p, f (g₀ * p) = -f p := by
    intro p
    have hcx : centerSiteGauge (0 : Fin 2) 0 = negOneSU2 := by simp [centerSiteGauge]
    change ((centerSiteGauge (0 : Fin 2) 0 * p.2 0 : SU2).1 0 0).re = -((p.2 0).1 0 0).re
    rw [hcx]
    have hmat : ((negOneSU2 * p.2 0 : SU2) : Matrix (Fin 2) (Fin 2) ℂ) = -(p.2 0).1 := by
      simp [coe_negOneSU2]
    rw [hmat, Matrix.neg_apply, Complex.neg_re]
  have hsym : (∫ p, Real.exp (f p) * f p ∂μ) = ∫ p, -(Real.exp (-f p) * f p) ∂μ := by
    calc (∫ p, Real.exp (f p) * f p ∂μ)
        = ∫ p, Real.exp (f (g₀ * p)) * f (g₀ * p) ∂μ := (integral_mul_left_eq_self _ g₀).symm
      _ = ∫ p, -(Real.exp (-f p) * f p) ∂μ := by
          congr 1; funext p; rw [hf_flip p]; ring
  have hcont1 : Continuous (fun p => Real.exp (f p) * f p) :=
    (Real.continuous_exp.comp hf_cont).mul hf_cont
  have hcont2 : Continuous (fun p => -(Real.exp (-f p) * f p)) :=
    ((Real.continuous_exp.comp hf_cont.neg).mul hf_cont).neg
  have hdiff_cont : Continuous (fun p => (Real.exp (f p) - Real.exp (-f p)) * f p) :=
    ((Real.continuous_exp.comp hf_cont).sub (Real.continuous_exp.comp hf_cont.neg)).mul hf_cont
  have htwice : 2 * (∫ p, Real.exp (f p) * f p ∂μ) =
      ∫ p, (Real.exp (f p) - Real.exp (-f p)) * f p ∂μ := by
    have hadd := integral_add
      (hcont1.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _))
      (hcont2.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _))
    have hpt : (fun p => Real.exp (f p) * f p + -(Real.exp (-f p) * f p)) =
        fun p => (Real.exp (f p) - Real.exp (-f p)) * f p := by funext p; ring
    rw [hpt] at hadd
    linarith [hsym]
  have hnn : ∀ p, 0 ≤ (Real.exp (f p) - Real.exp (-f p)) * f p := by
    intro p
    rcases le_total 0 (f p) with hx | hx
    · exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) hx
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith))) hx
  have hp₀ : (Real.exp (f (1, 1)) - Real.exp (-f (1, 1))) * f (1, 1) ≠ 0 := by
    have hf1 : f (1, 1) = 1 := by
      simp [f]
    rw [hf1, mul_one]
    exact sub_ne_zero.mpr (ne_of_gt (Real.exp_lt_exp.mpr (by norm_num)))
  have hpos := integral_pos_of_integrable_nonneg_ne_zero (x := (1, 1))
    hdiff_cont
    (hdiff_cont.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _))
    hnn hp₀
  linarith

theorem fms_composite_vector_sq_zero_at_v_zero {V E : Type*} [Fintype V] [Fintype E]
    (G : LinkGraph V E) (S : GaugeHiggsConfig V E → ℝ) (β : ℝ) (a : Fin 3) (e : E) :
    (∫ p, fmsVectorComposite G a e p.1 (fixedLengthHiggs 0 p.2) ^ 2 ∂fmsGibbs S β) = 0 := by
  have hzero : (fun p : GaugeHiggsConfig V E =>
      fmsVectorComposite G a e p.1 (fixedLengthHiggs 0 p.2) ^ 2) = fun _ => 0 := by
    funext p
    have hhm : ∀ x : V, higgsMatrix (fixedLengthHiggs 0 p.2 x) = 0 := by
      intro x
      ext i j
      fin_cases i <;> fin_cases j <;> simp [higgsMatrix, fixedLengthHiggs]
    unfold fmsVectorComposite
    rw [hhm (G.src e), hhm (G.tgt e)]
    simp
  rw [hzero, integral_zero]

def twoLinkHoppingAction (v : ℝ) (p : GaugeHiggsConfig (Fin 2) (Fin 2)) : ℝ :=
  -∑ e : Fin 2, higgsHopping twoLinkGraph e p.1 (fixedLengthHiggs v p.2)

theorem continuous_twoLinkHoppingAction (v : ℝ) : Continuous (twoLinkHoppingAction v) := by
  have he : ∀ e : Fin 2, Continuous (fun p : GaugeHiggsConfig (Fin 2) (Fin 2) =>
      higgsHopping twoLinkGraph e p.1 (fixedLengthHiggs v p.2)) := by
    intro e
    unfold higgsHopping fixedLengthHiggs
    apply Complex.continuous_re.comp
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply]
    have hcomp : ∀ (x : Fin 2) (i : Fin 2), Continuous (fun p : GaugeHiggsConfig (Fin 2) (Fin 2) =>
        ((v : ℂ) * (p.2 x).1 i 0)) := fun x i =>
      continuous_const.mul ((continuous_apply (0 : Fin 2)).comp
        ((continuous_apply i).comp
          ((continuous_subtypeVal : Continuous (fun g : SU2 => (g : Matrix (Fin 2) (Fin 2) ℂ))).comp
            ((continuous_apply x).comp continuous_snd))))
    have hu : ∀ (i j : Fin 2), Continuous (fun p : GaugeHiggsConfig (Fin 2) (Fin 2) =>
        (p.1 e).1 i j) := fun i j =>
      (continuous_apply j).comp ((continuous_apply i).comp
        ((continuous_subtypeVal : Continuous (fun g : SU2 => (g : Matrix (Fin 2) (Fin 2) ℂ))).comp
          ((continuous_apply e).comp continuous_fst)))
    exact ((continuous_star.comp (hcomp _ 0)).mul
        (((hu 0 0).mul (hcomp _ 0)).add ((hu 0 1).mul (hcomp _ 1)))).add
      ((continuous_star.comp (hcomp _ 1)).mul
        (((hu 1 0).mul (hcomp _ 0)).add ((hu 1 1).mul (hcomp _ 1))))
  unfold twoLinkHoppingAction
  simp only [Fin.sum_univ_two]
  exact ((he 0).add (he 1)).neg

theorem twoLinkHoppingAction_gauge_inv (v : ℝ) :
    IsGaugeInvariantHiggsAction twoLinkGraph (twoLinkHoppingAction v) := by
  intro g p
  unfold twoLinkHoppingAction
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  have hcov : fixedLengthHiggs v (fun y => g y * p.2 y) =
      gaugeActHiggs g (fixedLengthHiggs v p.2) := by
    funext x
    exact (fixedLengthHiggs_gauge_covariant v g p.2 x).symm
  rw [hcov]
  exact higgsHopping_gauge_inv twoLinkGraph e g p.1 (fixedLengthHiggs v p.2)

theorem twoLinkHoppingAction_nonconst :
    twoLinkHoppingAction 1 (1, 1) ≠ twoLinkHoppingAction 1 (fun _ => pauliSU2 0, 1) := by
  have h1 : twoLinkHoppingAction 1 (1, 1) = -2 := by
    unfold twoLinkHoppingAction higgsHopping fixedLengthHiggs twoLinkGraph
    simp [Fin.sum_univ_two, dotProduct, Matrix.mulVec]
  have h2 : twoLinkHoppingAction 1 (fun _ => pauliSU2 0, 1) = 0 := by
    unfold twoLinkHoppingAction higgsHopping fixedLengthHiggs twoLinkGraph pauliSU2 pauliMat
    simp [Fin.sum_univ_two, dotProduct, Matrix.mulVec]
  rw [h1, h2]
  norm_num

assert_no_sorry radialHiggs_normSq
assert_no_sorry higgsMatrix_left_covariant
assert_no_sorry higgsMatrix_conjTranspose_mul
assert_no_sorry higgsMatrix_det
assert_no_sorry higgsNormSq_gauge_inv
assert_no_sorry higgsHopping_gauge_inv
assert_no_sorry fmsHiggsComposite_gauge_inv
assert_no_sorry fmsVectorComposite_gauge_inv
assert_no_sorry dressedLink_gauge_inv
assert_no_sorry fmsHiggsComposite_radial_expansion
assert_no_sorry fmsHiggsComposite_covariance_expansion
assert_no_sorry fmsVectorComposite_dressed_eq
assert_no_sorry su2_quaternion_norm_eq_one
assert_no_sorry su2_proca_mass_lower_bound
assert_no_sorry fms_elitzur_naive_vev_zero
assert_no_sorry fms_composite_higgs_expect_eq_v_sq
assert_no_sorry fms_composite_vector_sq_pos
assert_no_sorry brokenVectorComposite_not_gauge_inv
assert_no_sorry tiltedHiggsAction_not_gauge_inv
assert_no_sorry fms_tilted_naive_vev_re_pos
assert_no_sorry fms_composite_vector_sq_zero_at_v_zero
assert_no_sorry twoLinkHoppingAction_gauge_inv
assert_no_sorry twoLinkHoppingAction_nonconst

assert_pure_kernel radialHiggs_normSq
assert_pure_kernel higgsMatrix_left_covariant
assert_pure_kernel higgsMatrix_conjTranspose_mul
assert_pure_kernel higgsMatrix_det
assert_pure_kernel higgsNormSq_gauge_inv
assert_pure_kernel higgsHopping_gauge_inv
assert_pure_kernel fmsHiggsComposite_gauge_inv
assert_pure_kernel fmsVectorComposite_gauge_inv
assert_pure_kernel dressedLink_gauge_inv
assert_pure_kernel fmsHiggsComposite_radial_expansion
assert_pure_kernel fmsHiggsComposite_covariance_expansion
assert_pure_kernel fmsVectorComposite_dressed_eq
assert_pure_kernel su2_quaternion_norm_eq_one
assert_pure_kernel su2_proca_mass_lower_bound
assert_pure_kernel fms_elitzur_naive_vev_zero
assert_pure_kernel fms_composite_higgs_expect_eq_v_sq
assert_pure_kernel fms_composite_vector_sq_pos
assert_pure_kernel brokenVectorComposite_not_gauge_inv
assert_pure_kernel tiltedHiggsAction_not_gauge_inv
assert_pure_kernel fms_tilted_naive_vev_re_pos
assert_pure_kernel fms_composite_vector_sq_zero_at_v_zero
assert_pure_kernel twoLinkHoppingAction_gauge_inv
assert_pure_kernel twoLinkHoppingAction_nonconst

end PhysProof.FmsMechanism
