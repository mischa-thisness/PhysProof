import PhysProof.Physics.QFT.Axioms.HermitianCyclicFields
import PhysProof.Physics.QFT.Axioms.SchwingerFamily
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! Spin Matrices from Euclidean Tensor Types — A continuous representation of O(4) is polynomial, extends to complex Lorentz matrices, and gives the spin matrices of the Minkowski fields. -/

noncomputable section

open MeasureTheory Topology PhysProof.OSSchwartz

namespace PhysProof.Spin

abbrev Entry : Type := Fin 4 × Fin 4

def entries {K : Type*} (X : Matrix (Fin 4) (Fin 4) K) : Entry → K := fun p => X p.1 p.2

scoped instance : MeasurableSpace Rotation := borel _
scoped instance : BorelSpace Rotation := ⟨rfl⟩

scoped instance : CompactSpace Rotation :=
  inferInstanceAs (CompactSpace (unitary (Matrix (Fin 4) (Fin 4) ℝ)))

scoped instance : IsTopologicalGroup Rotation :=
  inferInstanceAs (IsTopologicalGroup (unitary (Matrix (Fin 4) (Fin 4) ℝ)))

scoped instance : T2Space Rotation :=
  inferInstanceAs (T2Space (unitary (Matrix (Fin 4) (Fin 4) ℝ)))

abbrev haarO : Measure Rotation := Measure.haar

theorem continuous_entry (p : Entry) :
    Continuous fun R : Rotation => (R : Matrix (Fin 4) (Fin 4) ℝ) p.1 p.2 :=
  (continuous_apply p.2).comp ((continuous_apply p.1).comp continuous_subtypeVal)

def coord (p : Entry) : C(Rotation, ℝ) := ⟨_, continuous_entry p⟩

theorem integrable_of_continuous {f : Rotation → ℝ} (hf : Continuous f) :
    Integrable f haarO :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

def pairing (k : C(Rotation, ℝ)) : C(Rotation, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun φ => ∫ g, φ g * k g ∂haarO
      map_add' := fun φ χ => by
        rw [← integral_add (integrable_of_continuous (by fun_prop))
          (integrable_of_continuous (by fun_prop))]
        simp [add_mul]
      map_smul' := fun c φ => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        simp [mul_assoc] }
    (∫ g, ‖k g‖ ∂haarO) (fun φ => by
      change ‖∫ g, φ g * k g ∂haarO‖ ≤ _
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [mul_comm, ← integral_const_mul]
      refine integral_mono (integrable_of_continuous (by fun_prop))
        (integrable_of_continuous (by fun_prop)) fun g => ?_
      change ‖φ g * k g‖ ≤ ‖φ‖ * ‖k g‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (φ.norm_coe_le_norm g) (norm_nonneg _))

theorem pairing_apply (k φ : C(Rotation, ℝ)) :
    pairing k φ = ∫ g, φ g * k g ∂haarO := rfl

def entryFunctions : Subalgebra ℝ C(Rotation, ℝ) :=
  (MvPolynomial.aeval coord : MvPolynomial Entry ℝ →ₐ[ℝ] C(Rotation, ℝ)).range

theorem aeval_coord_apply (p : MvPolynomial Entry ℝ) (R : Rotation) :
    (MvPolynomial.aeval coord p : C(Rotation, ℝ)) R =
      MvPolynomial.eval (entries (R : Matrix (Fin 4) (Fin 4) ℝ)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, coord, entries]

theorem entryFunctions_dense : entryFunctions.topologicalClosure = ⊤ := by
  apply ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
  intro R S hRS
  have h : ∃ p : Entry, (R : Matrix (Fin 4) (Fin 4) ℝ) p.1 p.2 ≠
      (S : Matrix (Fin 4) (Fin 4) ℝ) p.1 p.2 := by
    by_contra h
    push Not at h
    exact hRS (Subtype.ext (Matrix.ext fun i j => h (i, j)))
  obtain ⟨p, hp⟩ := h
  exact ⟨coord p, ⟨coord p, ⟨MvPolynomial.X p, by simp⟩, rfl⟩, hp⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def coefficient (T : TensorType ι) (i j : ι) : C(Rotation, ℝ) :=
  ⟨fun R => T.rep R i j, (continuous_apply j).comp ((continuous_apply i).comp T.continuous_rep)⟩

def smear (T : TensorType ι) : C(Rotation, ℝ) →L[ℝ] (ι → ι → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j => pairing (coefficient T i j)

theorem smear_apply (T : TensorType ι) (φ : C(Rotation, ℝ)) (i j : ι) :
    smear T φ i j = ∫ g, φ g * T.rep g i j ∂haarO := rfl

def unitCoefficients (ι : Type) [DecidableEq ι] : ι → ι → ℝ := fun i j => (1 : Matrix ι ι ℝ) i j

theorem exists_smear_close (T : TensorType ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ, ‖smear T φ - unitCoefficients ι‖ ≤ ε := by
  let d : Rotation → ℝ := fun g => ‖(fun i j => coefficient T i j g - unitCoefficients ι i j : ι → ι → ℝ)‖
  have hd : Continuous d := by fun_prop
  let ψ : C(Rotation, ℝ) := ⟨fun g => max 0 (ε - d g), by fun_prop⟩
  have hψ0 : ∀ g, 0 ≤ ψ g := fun g => le_max_left _ _
  have hψ1 : ψ 1 ≠ 0 := by
    have : d 1 = 0 := by
      change ‖(fun i j => T.rep 1 i j - unitCoefficients ι i j : ι → ι → ℝ)‖ = 0
      rw [map_one, norm_eq_zero]
      ext i j
      simp [unitCoefficients]
    change max 0 (ε - d 1) ≠ 0
    rw [this, sub_zero, max_eq_right hε.le]
    exact hε.ne'
  have hc : 0 < ∫ g, ψ g ∂haarO :=
    ψ.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (HasCompactSupport.of_compactSpace _) hψ0 hψ1
  set c := ∫ g, ψ g ∂haarO with hcdef
  refine ⟨c⁻¹ • ψ, ?_⟩
  rw [pi_norm_le_iff_of_nonneg hε.le]
  intro i
  rw [pi_norm_le_iff_of_nonneg hε.le]
  intro j
  have hval : (smear T (c⁻¹ • ψ) - unitCoefficients ι) i j =
      c⁻¹ * ∫ g, ψ g * (coefficient T i j g - unitCoefficients ι i j) ∂haarO := by
    have h1 : ∫ g, ψ g * (coefficient T i j g - unitCoefficients ι i j) ∂haarO =
        (∫ g, ψ g * coefficient T i j g ∂haarO) - c * unitCoefficients ι i j := by
      simp only [mul_sub]
      rw [integral_sub (integrable_of_continuous (by fun_prop))
        (integrable_of_continuous (by fun_prop)), integral_mul_const]
    rw [h1, mul_sub, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
    rw [map_smul]
    rfl
  rw [hval, norm_mul, norm_inv, Real.norm_of_nonneg hc.le, inv_mul_le_iff₀ hc]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [hcdef, ← integral_mul_const]
  refine integral_mono (integrable_of_continuous (by fun_prop))
    (integrable_of_continuous (by fun_prop)) fun g => ?_
  change ‖ψ g * (coefficient T i j g - unitCoefficients ι i j)‖ ≤ ψ g * ε
  rw [norm_mul, Real.norm_of_nonneg (hψ0 g)]
  by_cases hg : d g ≤ ε
  · refine mul_le_mul_of_nonneg_left (le_trans ?_ hg) (hψ0 g)
    exact (norm_le_pi_norm (fun j => coefficient T i j g - unitCoefficients ι i j) j).trans
      (norm_le_pi_norm (fun i j => coefficient T i j g - unitCoefficients ι i j) i)
  · have : ψ g = 0 := max_eq_left (sub_nonpos.mpr (not_le.mp hg).le)
    simp [this]

omit [DecidableEq ι] in
theorem isClosed_submodule (W : Submodule ℝ (ι → ι → ℝ)) : IsClosed (W : Set (ι → ι → ℝ)) :=
  W.isClosed_of_finiteDimensional

theorem exists_polynomial_smear (T : TensorType ι) :
    ∃ p : MvPolynomial Entry ℝ, smear T (MvPolynomial.aeval coord p) = unitCoefficients ι := by
  let W : Submodule ℝ (ι → ι → ℝ) :=
    (Subalgebra.toSubmodule entryFunctions).map (smear T).toLinearMap
  have hW : IsClosed (W : Set (ι → ι → ℝ)) := isClosed_submodule W
  have hall : ∀ φ, smear T φ ∈ W := by
    intro φ
    have hφ : φ ∈ closure (entryFunctions : Set C(Rotation, ℝ)) := by
      have : φ ∈ entryFunctions.topologicalClosure := by
        rw [entryFunctions_dense]; trivial
      exact this
    have := map_mem_closure (smear T).continuous hφ
      (t := (W : Set (ι → ι → ℝ))) (fun χ hχ => ⟨χ, hχ, rfl⟩)
    rwa [hW.closure_eq] at this
  have hone : unitCoefficients ι ∈ W := by
    have : unitCoefficients ι ∈ closure (W : Set (ι → ι → ℝ)) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨φ, hφ⟩ := exists_smear_close T (half_pos hε)
      refine ⟨_, hall φ, ?_⟩
      rw [dist_comm, dist_eq_norm]
      linarith
    rwa [hW.closure_eq] at this
  obtain ⟨φ, ⟨p, hp⟩, h⟩ := hone
  exact ⟨p, by rw [← h, ← hp]; rfl⟩

theorem exists_separated (p : MvPolynomial Entry ℝ) :
    ∃ (κ : Type) (_ : Fintype κ) (a : κ → MvPolynomial Entry ℝ) (b : κ → C(Rotation, ℝ)),
      ∀ h g : Rotation, MvPolynomial.eval (entries ((h⁻¹ * g : Rotation) : Matrix (Fin 4) (Fin 4) ℝ)) p =
        ∑ l, MvPolynomial.eval (entries (h : Matrix (Fin 4) (Fin 4) ℝ)) (a l) * b l g := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨Unit, inferInstance, fun _ => MvPolynomial.C c, fun _ => 1, by simp⟩
  | add p q hp hq =>
    obtain ⟨κ, _, a, b, h⟩ := hp
    obtain ⟨κ', _, a', b', h'⟩ := hq
    refine ⟨κ ⊕ κ', inferInstance, Sum.elim a a', Sum.elim b b', fun x y => ?_⟩
    rw [map_add, h, h', Fintype.sum_sum_type]
    rfl
  | mul_X p e hp =>
    obtain ⟨κ, _, a, b, h⟩ := hp
    refine ⟨κ × Fin 4, inferInstance, fun l => a l.1 * MvPolynomial.X (l.2, e.1),
      fun l => b l.1 * coord (l.2, e.2), fun x y => ?_⟩
    have hx : entries ((x⁻¹ * y : Rotation) : Matrix (Fin 4) (Fin 4) ℝ) e =
        ∑ k, (x : Matrix (Fin 4) (Fin 4) ℝ) k e.1 * (y : Matrix (Fin 4) (Fin 4) ℝ) k e.2 := by
      change ((star (x : Matrix (Fin 4) (Fin 4) ℝ)) * (y : Matrix (Fin 4) (Fin 4) ℝ)) e.1 e.2 = _
      simp [Matrix.mul_apply, Matrix.star_apply]
    rw [map_mul, h, MvPolynomial.eval_X, hx, Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [map_mul, MvPolynomial.eval_X, entries, _root_.mul_apply]
    change _ = _ * _ * (_ * (y : Matrix (Fin 4) (Fin 4) ℝ) k e.2)
    ring

theorem exists_polynomial_rep (T : TensorType ι) :
    ∃ q : ι → ι → MvPolynomial Entry ℝ, ∀ (R : Rotation) (i j : ι),
      T.rep R i j = MvPolynomial.eval (entries (R : Matrix (Fin 4) (Fin 4) ℝ)) (q i j) := by
  obtain ⟨p, hp⟩ := exists_polynomial_smear T
  obtain ⟨κ, _, a, b, hab⟩ := exists_separated p
  refine ⟨fun i j => ∑ l, a l * MvPolynomial.C (∫ g, b l g * T.rep g i j ∂haarO), fun R i j => ?_⟩
  have h1 : T.rep R i j =
      ∫ g, MvPolynomial.eval (entries (g : Matrix (Fin 4) (Fin 4) ℝ)) p * T.rep (R * g) i j ∂haarO := by
    have hk : ∀ k, (1 : Matrix ι ι ℝ) k j =
        ∫ g, MvPolynomial.eval (entries (g : Matrix (Fin 4) (Fin 4) ℝ)) p * T.rep g k j ∂haarO := by
      intro k
      have := congrFun (congrFun hp k) j
      rw [smear_apply] at this
      simp only [aeval_coord_apply] at this
      exact this.symm
    have hint : ∀ k, Integrable (fun g : Rotation => T.rep R i k *
        (MvPolynomial.eval (entries (g : Matrix (Fin 4) (Fin 4) ℝ)) p * T.rep g k j)) haarO := by
      intro k
      refine integrable_of_continuous (continuous_const.mul (Continuous.mul ?_ (coefficient T k j).continuous))
      exact (ContinuousMap.continuous (MvPolynomial.aeval coord p)).congr (aeval_coord_apply p)
    calc T.rep R i j = (T.rep R * (1 : Matrix ι ι ℝ)) i j := by rw [mul_one]
      _ = ∑ k, T.rep R i k * ∫ g, MvPolynomial.eval (entries (g : Matrix (Fin 4) (Fin 4) ℝ)) p *
            T.rep g k j ∂haarO := by
          rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun k _ => by rw [hk]
      _ = _ := by
          simp only [← integral_const_mul]
          rw [← integral_finsetSum _ fun k _ => hint k]
          refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
          simp only [map_mul, Matrix.mul_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
  have h2 := integral_mul_left_eq_self (μ := haarO)
    (fun g : Rotation => MvPolynomial.eval
      (entries ((R⁻¹ * g : Rotation) : Matrix (Fin 4) (Fin 4) ℝ)) p * T.rep g i j) R
  simp only [inv_mul_cancel_left] at h2
  rw [h1, h2]
  simp only [hab, Finset.sum_mul]
  rw [integral_finsetSum]
  · simp only [map_sum, map_mul, MvPolynomial.eval_C, ← integral_const_mul, mul_assoc]
  · intro l _
    simp only [mul_assoc]
    exact integrable_of_continuous
      (continuous_const.mul ((b l).continuous.mul (coefficient T i j).continuous))

end PhysProof.Spin

end

noncomputable section

open Topology Matrix

namespace PhysProof.Spin

abbrev Mat (K : Type) : Type := Matrix (Fin 4) (Fin 4) K

def complexify (R : Mat ℝ) : Mat ℂ := R.map Complex.ofRealHom

theorem complexify_mul (R S : Mat ℝ) : complexify (R * S) = complexify R * complexify S :=
  Matrix.map_mul

theorem complexify_one : complexify 1 = 1 := by simp [complexify]

theorem complexify_add (R S : Mat ℝ) : complexify (R + S) = complexify R + complexify S :=
  Matrix.map_add _ (map_add Complex.ofRealHom) R S

theorem complexify_sub (R S : Mat ℝ) : complexify (R - S) = complexify R - complexify S :=
  Matrix.map_sub _ (map_sub Complex.ofRealHom) R S

theorem complexify_transpose (R : Mat ℝ) : complexify Rᵀ = (complexify R)ᵀ := rfl

theorem complexify_det (R : Mat ℝ) : (complexify R).det = (R.det : ℂ) :=
  (RingHom.map_det Complex.ofRealHom R).symm

theorem complexify_diagonal (d : Fin 4 → ℝ) :
    complexify (diagonal d) = diagonal fun i => (d i : ℂ) :=
  Matrix.diagonal_map (map_zero Complex.ofRealHom)

theorem complexify_inv (R : Mat ℝ) (h : R.det ≠ 0) : complexify R⁻¹ = (complexify R)⁻¹ := by
  refine (Matrix.inv_eq_right_inv ?_).symm
  rw [← complexify_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), complexify_one]

structure IsSpecial {K : Type} [CommRing K] (X : Mat K) : Prop where
  orthogonal : Xᵀ * X = 1
  det_eq_one : X.det = 1

theorem IsSpecial.mul {K : Type} [CommRing K] {X Y : Mat K} (hX : IsSpecial X)
    (hY : IsSpecial Y) : IsSpecial (X * Y) :=
  ⟨by rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Xᵀ, hX.orthogonal, Matrix.one_mul,
      hY.orthogonal], by rw [det_mul, hX.det_eq_one, hY.det_eq_one, one_mul]⟩

theorem IsSpecial.one {K : Type} [CommRing K] : IsSpecial (1 : Mat K) := ⟨by simp, by simp⟩

theorem IsSpecial.complexify {R : Mat ℝ} (h : IsSpecial R) : IsSpecial (complexify R) :=
  ⟨by rw [← complexify_transpose, ← complexify_mul, h.orthogonal, complexify_one],
    by rw [complexify_det, h.det_eq_one, Complex.ofReal_one]⟩

theorem det_one_add_ne_zero {A : Mat ℝ} (hA : Aᵀ = -A) : (1 + A).det ≠ 0 := by
  intro h
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  apply hv
  have h1 : v ⬝ᵥ A *ᵥ v = 0 := by
    have h2 : v ⬝ᵥ A *ᵥ v = -(v ⬝ᵥ A *ᵥ v) := by
      conv_lhs => rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA, dotProduct_comm,
        Matrix.neg_mulVec, dotProduct_neg]
    linarith
  have h3 : v ⬝ᵥ v = 0 := by
    have := congrArg (v ⬝ᵥ ·) hv0
    simpa [Matrix.add_mulVec, dotProduct_add, h1] using this
  exact dotProduct_self_eq_zero.mp h3

def cayley {K : Type} [Field K] (A : Mat K) : Mat K := (1 - A) * (1 + A)⁻¹

theorem complexify_cayley {A : Mat ℝ} (h : (1 + A).det ≠ 0) :
    complexify (cayley A) = cayley (complexify A) := by
  rw [cayley, cayley, complexify_mul, complexify_inv _ h, complexify_sub, complexify_add,
    complexify_one]

theorem cayley_isSpecial {K : Type} [Field K] {A : Mat K} (hA : Aᵀ = -A)
    (hdet : (1 + A).det ≠ 0) : IsSpecial (cayley A) := by
  have hu : IsUnit (1 + A).det := isUnit_iff_ne_zero.mpr hdet
  have ht : (1 + A)ᵀ = 1 - A := by rw [transpose_add, transpose_one, hA, sub_eq_add_neg]
  have ht' : (1 - A)ᵀ = 1 + A := by rw [← ht, transpose_transpose]
  have hd : (1 - A).det = (1 + A).det := by rw [← ht, det_transpose]
  have hu' : IsUnit (1 - A).det := by rw [hd]; exact hu
  have hcomm : (1 + A) * (1 - A) = (1 - A) * (1 + A) := by noncomm_ring
  refine ⟨?_, ?_⟩
  · rw [cayley, transpose_mul, ht', transpose_nonsing_inv, ht, Matrix.mul_assoc,
      ← Matrix.mul_assoc (1 + A), hcomm, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu,
      Matrix.mul_one, Matrix.nonsing_inv_mul _ hu']
  · rw [cayley, det_mul, hd, ← det_mul, Matrix.mul_nonsing_inv _ hu, det_one]

theorem exists_cayley {Y : Mat ℂ} (hY : Yᵀ * Y = 1) (hdet : (1 + Y).det ≠ 0) :
    ∃ A : Mat ℂ, Aᵀ = -A ∧ (1 + A).det ≠ 0 ∧ cayley A = Y := by
  have hu : IsUnit (1 + Y).det := isUnit_iff_ne_zero.mpr hdet
  have hY' : Y * Yᵀ = 1 := mul_eq_one_comm.mp hY
  have hcomm : (1 + Y) * (1 - Y) = (1 - Y) * (1 + Y) := by noncomm_ring
  have hsum : 1 + (1 - Y) * (1 + Y)⁻¹ = (2 : ℂ) • (1 + Y)⁻¹ := by
    calc 1 + (1 - Y) * (1 + Y)⁻¹ = (1 + Y) * (1 + Y)⁻¹ + (1 - Y) * (1 + Y)⁻¹ := by
          rw [Matrix.mul_nonsing_inv _ hu]
      _ = ((2 : ℂ) • (1 : Mat ℂ)) * (1 + Y)⁻¹ := by
          rw [← Matrix.add_mul]; congr 1; rw [two_smul]; abel
      _ = _ := by rw [Matrix.smul_mul, Matrix.one_mul]
  have hdiff : 1 - (1 - Y) * (1 + Y)⁻¹ = (2 : ℂ) • (Y * (1 + Y)⁻¹) := by
    calc 1 - (1 - Y) * (1 + Y)⁻¹ = (1 + Y) * (1 + Y)⁻¹ - (1 - Y) * (1 + Y)⁻¹ := by
          rw [Matrix.mul_nonsing_inv _ hu]
      _ = ((2 : ℂ) • Y) * (1 + Y)⁻¹ := by
          rw [← Matrix.sub_mul]; congr 1; rw [two_smul]; abel
      _ = _ := by rw [Matrix.smul_mul]
  refine ⟨(1 - Y) * (1 + Y)⁻¹, ?_, ?_, ?_⟩
  · have hut : IsUnit (1 + Yᵀ).det := by
      rw [show (1 + Yᵀ) = (1 + Y)ᵀ by simp, det_transpose]; exact hu
    have h1 : (1 + Yᵀ) * (((1 - Y) * (1 + Y)⁻¹)ᵀ * (1 + Y)) =
        (1 + Yᵀ) * (-((1 - Y) * (1 + Y)⁻¹) * (1 + Y)) := by
      rw [Matrix.neg_mul, Matrix.mul_assoc (1 - Y), Matrix.nonsing_inv_mul _ hu, Matrix.mul_one,
        transpose_mul, transpose_nonsing_inv, show (1 + Y)ᵀ = 1 + Yᵀ by simp,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hut, Matrix.one_mul,
        transpose_sub, transpose_one]
      simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_sub, hY, neg_sub]
      abel
    have h2 := congrArg ((1 + Yᵀ)⁻¹ * ·) h1
    simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hut, Matrix.one_mul] at h2
    have h3 := congrArg (· * (1 + Y)⁻¹) h2
    simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one] using h3
  · rw [hsum, det_smul]
    refine mul_ne_zero (by norm_num) ?_
    rw [det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero hdet
  · rw [cayley, hsum, hdiff]
    have hinv : ((2 : ℂ) • (1 + Y)⁻¹)⁻¹ = (2 : ℂ)⁻¹ • (1 + Y) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.nonsing_inv_mul _ hu]
      norm_num
    rw [hinv, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hu]
    norm_num

theorem exists_sign_det_ne_zero {X : Mat ℂ} (hX : X.det = 1) :
    ∃ d : Fin 4 → ℝ, (∀ i, d i * d i = 1) ∧ ∏ i, d i = 1 ∧
      (diagonal (fun i => (d i : ℂ)) + X).det ≠ 0 := by
  by_contra h
  push Not at h
  have key : ∀ a b c : ℝ, a * a = 1 → b * b = 1 → c * c = 1 →
      (diagonal (fun i => ((![a, b, c, a * b * c] i : ℝ) : ℂ)) + X).det = 0 := by
    intro a b c ha hb hc
    refine h _ ?_ ?_
    · intro i
      fin_cases i
      · exact ha
      · exact hb
      · exact hc
      · change a * b * c * (a * b * c) = 1
        linear_combination (b * b * c * c) * ha + (c * c) * hb + hc
    · rw [Fin.prod_univ_four]
      change a * b * c * (a * b * c) = 1
      linear_combination (b * b * c * c) * ha + (c * c) * hb + hc
  have p : (1 : ℝ) * 1 = 1 := by norm_num
  have m : (-1 : ℝ) * -1 = 1 := by norm_num
  have h1 := key 1 1 1 p p p
  have h2 := key 1 1 (-1) p p m
  have h3 := key 1 (-1) 1 p m p
  have h4 := key 1 (-1) (-1) p m m
  have h5 := key (-1) 1 1 m p p
  have h6 := key (-1) 1 (-1) m p m
  have h7 := key (-1) (-1) 1 m m p
  have h8 := key (-1) (-1) (-1) m m m
  simp only [det_succ_row_zero, Fin.sum_univ_succ, Matrix.add_apply, diagonal_apply] at h1 h2 h3 h4 h5 h6 h7 h8 hX
  simp [Fin.succAbove, Matrix.submatrix_apply, Matrix.add_apply, diagonal_apply] at h1 h2 h3 h4 h5 h6 h7 h8 hX
  have : (8 : ℂ) * (1 + 1) = 0 := by
    linear_combination h1 + h2 + h3 + h4 + h5 + h6 + h7 + h8 - 8 * hX
  norm_num at this

theorem differentiableAt_det {n : ℕ} {M : ℂ → Matrix (Fin n) (Fin n) ℂ} {z : ℂ}
    (h : ∀ i j, DifferentiableAt ℂ (fun t => M t i j) z) :
    DifferentiableAt ℂ (fun t => (M t).det) z := by
  simp only [det_apply]
  fun_prop

theorem differentiableAt_inv {n : ℕ} {M : ℂ → Matrix (Fin n) (Fin n) ℂ} {z : ℂ}
    (h : ∀ i j, DifferentiableAt ℂ (fun t => M t i j) z) (hz : (M z).det ≠ 0) (i j : Fin n) :
    DifferentiableAt ℂ (fun t => (M t)⁻¹ i j) z := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', adjugate_apply]
  refine ((differentiableAt_det h).inv hz).mul (differentiableAt_det fun k l => ?_)
  by_cases hk : k = j
  · subst hk; simp
  · simpa [Matrix.updateRow_ne hk] using h k l

theorem differentiableAt_mul {M N : ℂ → Mat ℂ} {z : ℂ}
    (hM : ∀ i j, DifferentiableAt ℂ (fun t => M t i j) z)
    (hN : ∀ i j, DifferentiableAt ℂ (fun t => N t i j) z) (i j : Fin 4) :
    DifferentiableAt ℂ (fun t => (M t * N t) i j) z := by
  simp only [Matrix.mul_apply]
  fun_prop

theorem differentiableAt_cayley {M : ℂ → Mat ℂ} {z : ℂ}
    (h : ∀ i j, DifferentiableAt ℂ (fun t => M t i j) z) (hz : (1 + M z).det ≠ 0) (i j : Fin 4) :
    DifferentiableAt ℂ (fun t => cayley (M t) i j) z := by
  refine differentiableAt_mul (M := fun t => 1 - M t) (N := fun t => (1 + M t)⁻¹)
    (fun i j => ?_) (differentiableAt_inv (M := fun t => 1 + M t) (fun i j => ?_) hz) i j
  · simp only [Matrix.sub_apply]
    exact (differentiableAt_const _).fun_sub (h i j)
  · simp only [Matrix.add_apply]
    exact (differentiableAt_const _).fun_add (h i j)

theorem differentiableAt_eval {M : ℂ → Mat ℂ} {z : ℂ}
    (h : ∀ i j, DifferentiableAt ℂ (fun t => M t i j) z) (p : MvPolynomial Entry ℂ) :
    DifferentiableAt ℂ (fun t => MvPolynomial.eval (entries (M t)) p) z := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa only [map_add] using hp.fun_add hq
  | mul_X p e hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.fun_mul (h e.1 e.2)

theorem finite_det_zeros {M N : Mat ℂ} (h : M.det ≠ 0) :
    {t : ℂ | (M + t • N).det = 0}.Finite := by
  let q : Polynomial ℂ := (M.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • N.map Polynomial.C).det
  have hq : ∀ t, q.eval t = (M + t • N).det := by
    intro t
    change Polynomial.evalRingHom t _ = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp
    exact mul_comm _ _
  have hq0 : q ≠ 0 := by
    intro h0
    apply h
    have := hq 0
    rw [h0] at this
    simpa using this.symm
  refine (q.roots.toFinset.finite_toSet).subset fun t ht => ?_
  simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq0, Polynomial.IsRoot.def]
  rw [hq]; exact ht

theorem eval_eq_zero_of_real {p : MvPolynomial Entry ℂ}
    (h : ∀ R : Mat ℝ, IsSpecial R → MvPolynomial.eval (entries (complexify R)) p = 0)
    {X : Mat ℂ} (hX : IsSpecial X) : MvPolynomial.eval (entries X) p = 0 := by
  obtain ⟨d, hd, hdp, hdX⟩ := exists_sign_det_ne_zero hX.det_eq_one
  have hD : IsSpecial (diagonal d) :=
    ⟨by rw [diagonal_transpose, diagonal_mul_diagonal]; simp [hd], by rw [det_diagonal, hdp]⟩
  set D : Mat ℂ := complexify (diagonal d) with hDdef
  have hDc : IsSpecial D := hD.complexify
  have hDt : Dᵀ = D := by rw [hDdef, ← complexify_transpose, diagonal_transpose]
  have hDD : D * D = 1 := by rw [← hDc.orthogonal, hDt]
  have hY : IsSpecial (D * X) := hDc.mul hX
  have hYd : (1 + D * X).det ≠ 0 := by
    have : 1 + D * X = D * (D + X) := by rw [Matrix.mul_add, hDD]
    rw [this, det_mul, hDc.det_eq_one, one_mul, hDdef, complexify_diagonal]
    exact hdX
  obtain ⟨A, hA, hA1, hAY⟩ := exists_cayley hY.orthogonal hYd
  have hXA : X = D * cayley A := by rw [hAY, ← Matrix.mul_assoc, hDD, Matrix.one_mul]
  let A₁ : Mat ℝ := A.map Complex.re
  let A₂ : Mat ℝ := A.map Complex.im
  have hA₁ : A₁ᵀ = -A₁ := by
    ext i j
    exact congrArg Complex.re (congrFun (congrFun hA i) j)
  have hA₂ : A₂ᵀ = -A₂ := by
    ext i j
    exact congrArg Complex.im (congrFun (congrFun hA i) j)
  have hAsum : A = complexify A₁ + Complex.I • complexify A₂ := by
    ext i j
    simp only [complexify, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, A₁, A₂,
      Complex.ofRealHom_eq_coe]
    rw [mul_comm]; exact (Complex.re_add_im _).symm
  let B : ℂ → Mat ℂ := fun t => complexify A₁ + t • complexify A₂
  let g : ℂ → ℂ := fun t => MvPolynomial.eval (entries (D * cayley (B t))) p
  let U : Set ℂ := {t | (1 + B t).det = 0}ᶜ
  have hBreal : ∀ t : ℝ, B t = complexify (A₁ + t • A₂) := by
    intro t
    ext i j
    simp [B, complexify]
  have hanti : ∀ t : ℝ, (A₁ + t • A₂)ᵀ = -(A₁ + t • A₂) := by
    intro t
    rw [transpose_add, transpose_smul, hA₁, hA₂, smul_neg, neg_add]
  have hreal : ∀ t : ℝ, g t = 0 := by
    intro t
    have hdet := det_one_add_ne_zero (hanti t)
    have : D * cayley (B t) = complexify (diagonal d * cayley (A₁ + t • A₂)) := by
      rw [complexify_mul, complexify_cayley hdet, hBreal]
    change MvPolynomial.eval (entries (D * cayley (B t))) p = 0
    rw [this]
    exact h _ (hD.mul (cayley_isSpecial (hanti t) hdet))
  have hrealU : ∀ t : ℝ, (t : ℂ) ∈ U := by
    intro t ht
    have : (1 + B t).det = 0 := ht
    rw [hBreal, ← complexify_one, ← complexify_add, complexify_det] at this
    exact det_one_add_ne_zero (hanti t) (by exact_mod_cast this)
  have hfin : {t : ℂ | (1 + B t).det = 0}.Finite := by
    have h0 : (1 + complexify A₁).det ≠ 0 := by
      have := hrealU 0
      simpa [U, B] using this
    simpa only [B, add_assoc] using finite_det_zeros (N := complexify A₂) h0
  have hUopen : IsOpen U := hfin.isClosed.isOpen_compl
  have hUconn : IsPreconnected U :=
    (hfin.countable.isConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)).isPreconnected
  have hB : ∀ (z : ℂ) (i j : Fin 4), DifferentiableAt ℂ (fun t => B t i j) z := by
    intro z i j
    simp only [B, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have hg : AnalyticOnNhd ℂ g U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => DifferentiableAt.differentiableWithinAt ?_) hUopen
    exact differentiableAt_eval (M := fun t => D * cayley (B t))
      (differentiableAt_mul (M := fun _ => D) (N := fun t => cayley (B t))
        (fun _ _ => differentiableAt_const _) (differentiableAt_cayley (hB z) hz)) p
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), g z = 0 := by
    have ht : Filter.Tendsto (fun n : ℕ => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) Filter.atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall fun n => ?_⟩
      · have := (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
        rwa [Complex.ofReal_zero] at this
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero]
        positivity
    exact ht.frequently (Filter.Frequently.of_forall fun n => hreal _)
  have h0U : (0 : ℂ) ∈ U := by simpa using hrealU 0
  have hIU : Complex.I ∈ U := by
    change ¬ (1 + B Complex.I).det = 0
    rw [show B Complex.I = A from hAsum.symm]
    exact hA1
  have hfinal := hg.eqOn_zero_of_preconnected_of_frequently_eq_zero hUconn h0U hfreq hIU
  change MvPolynomial.eval (entries (D * cayley (B Complex.I))) p = 0 at hfinal
  rwa [show B Complex.I = A from hAsum.symm, ← hXA] at hfinal

end PhysProof.Spin

end

noncomputable section

open Matrix PhysProof.OSSchwartz

namespace PhysProof.Spin

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def polynomialRep (T : TensorType ι) : ι → ι → MvPolynomial Entry ℝ :=
  Classical.choose (exists_polynomial_rep T)

theorem polynomialRep_spec (T : TensorType ι) (R : Rotation) (i j : ι) :
    T.rep R i j = MvPolynomial.eval (entries (R : Mat ℝ)) (polynomialRep T i j) :=
  Classical.choose_spec (exists_polynomial_rep T) R i j

def extend (T : TensorType ι) (X : Mat ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => MvPolynomial.aeval (entries X) (polynomialRep T i j)

theorem extend_apply (T : TensorType ι) (X : Mat ℂ) (i j : ι) :
    extend T X i j = MvPolynomial.aeval (entries X) (polynomialRep T i j) := rfl

theorem extend_eq_eval (T : TensorType ι) (X : Mat ℂ) (i j : ι) :
    extend T X i j =
      MvPolynomial.eval (entries X) (MvPolynomial.map Complex.ofRealHom (polynomialRep T i j)) := by
  rw [MvPolynomial.eval_map]; rfl

theorem aeval_complexify (p : MvPolynomial Entry ℝ) (R : Mat ℝ) :
    MvPolynomial.aeval (entries (complexify R)) p = ((MvPolynomial.eval (entries R) p : ℝ) : ℂ) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p e hp =>
    rw [map_mul, map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X, Complex.ofReal_mul]
    rfl

theorem aeval_conj (p : MvPolynomial Entry ℝ) (X : Mat ℂ) :
    MvPolynomial.aeval (entries (X.map (starRingEnd ℂ))) p =
      starRingEnd ℂ (MvPolynomial.aeval (entries X) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p e hp => simp [hp, entries]

theorem extend_complexify (T : TensorType ι) (R : Rotation) :
    extend T (complexify (R : Mat ℝ)) = (T.rep R).map Complex.ofRealHom := by
  ext i j
  rw [extend_apply, aeval_complexify, ← polynomialRep_spec]
  rfl

theorem extend_conj (T : TensorType ι) (X : Mat ℂ) :
    extend T (X.map (starRingEnd ℂ)) = (extend T X).map (starRingEnd ℂ) := by
  ext i j
  exact aeval_conj _ X

theorem extend_one (T : TensorType ι) : extend T 1 = 1 := by
  have h := extend_complexify T 1
  rw [map_one, show ((1 : Rotation) : Mat ℝ) = 1 from rfl, complexify_one] at h
  rw [h]; simp

def precompose (A C : Mat ℂ) : MvPolynomial Entry ℂ →ₐ[ℂ] MvPolynomial Entry ℂ :=
  MvPolynomial.aeval fun e =>
    ∑ k, ∑ l, MvPolynomial.C (A e.1 k * C l e.2) * MvPolynomial.X (k, l)

theorem eval_precompose (A C X : Mat ℂ) (p : MvPolynomial Entry ℂ) :
    MvPolynomial.eval (entries X) (precompose A C p) = MvPolynomial.eval (entries (A * X * C)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [precompose]
  | add p q hp hq => simp [hp, hq]
  | mul_X p e hp =>
    have he : MvPolynomial.eval (entries X) (precompose A C (MvPolynomial.X e)) =
        entries (A * X * C) e := by
      simp only [precompose, MvPolynomial.aeval_X, map_sum, map_mul, MvPolynomial.eval_C,
        MvPolynomial.eval_X, entries, Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [map_mul, map_mul, hp, he, map_mul, MvPolynomial.eval_X]

def rotationOf (R : Mat ℝ) (h : Rᵀ * R = 1) : Rotation :=
  ⟨R, (Matrix.mem_orthogonalGroup_iff' (Fin 4) ℝ).mpr h⟩

theorem extend_mul_right {T : TensorType ι} {C : Mat ℂ}
    (h : ∀ R : Mat ℝ, IsSpecial R → extend T (complexify R * C) = extend T (complexify R) * extend T C)
    {X : Mat ℂ} (hX : IsSpecial X) : extend T (X * C) = extend T X * extend T C := by
  ext i j
  let q : ι → ι → MvPolynomial Entry ℂ := fun i j =>
    MvPolynomial.map Complex.ofRealHom (polynomialRep T i j)
  let p : MvPolynomial Entry ℂ :=
    precompose 1 C (q i j) - ∑ k, q i k * MvPolynomial.C (extend T C k j)
  have hp : ∀ Y : Mat ℂ, MvPolynomial.eval (entries Y) p =
      extend T (Y * C) i j - (extend T Y * extend T C) i j := by
    intro Y
    simp only [p, map_sub, map_sum, map_mul, MvPolynomial.eval_C, eval_precompose, Matrix.one_mul,
      Matrix.mul_apply]
    simp only [q, ← extend_eq_eval]
  have := eval_eq_zero_of_real (p := p) (fun R hR => by rw [hp, h R hR, sub_self]) hX
  rw [hp] at this
  exact sub_eq_zero.mp this

theorem extend_mul_left {T : TensorType ι} {C : Mat ℂ}
    (h : ∀ R : Mat ℝ, IsSpecial R → extend T (C * complexify R) = extend T C * extend T (complexify R))
    {X : Mat ℂ} (hX : IsSpecial X) : extend T (C * X) = extend T C * extend T X := by
  ext i j
  let q : ι → ι → MvPolynomial Entry ℂ := fun i j =>
    MvPolynomial.map Complex.ofRealHom (polynomialRep T i j)
  let p : MvPolynomial Entry ℂ :=
    precompose C 1 (q i j) - ∑ k, MvPolynomial.C (extend T C i k) * q k j
  have hp : ∀ Y : Mat ℂ, MvPolynomial.eval (entries Y) p =
      extend T (C * Y) i j - (extend T C * extend T Y) i j := by
    intro Y
    simp only [p, map_sub, map_sum, map_mul, MvPolynomial.eval_C, eval_precompose, Matrix.mul_one]
    simp only [q, ← extend_eq_eval, Matrix.mul_apply]
  have := eval_eq_zero_of_real (p := p) (fun R hR => by rw [hp, h R hR, sub_self]) hX
  rw [hp] at this
  exact sub_eq_zero.mp this

theorem extend_mul_real (T : TensorType ι) (R S : Rotation) :
    extend T (complexify (R : Mat ℝ) * complexify (S : Mat ℝ)) =
      extend T (complexify (R : Mat ℝ)) * extend T (complexify (S : Mat ℝ)) := by
  have h := extend_complexify T (R * S)
  rw [show ((R * S : Rotation) : Mat ℝ) = (R : Mat ℝ) * (S : Mat ℝ) from rfl, complexify_mul,
    map_mul, Matrix.map_mul] at h
  rw [h, extend_complexify, extend_complexify]

theorem extend_mul_rotation (T : TensorType ι) {X : Mat ℂ} (hX : IsSpecial X) (S : Rotation) :
    extend T (X * complexify (S : Mat ℝ)) = extend T X * extend T (complexify (S : Mat ℝ)) :=
  extend_mul_right (fun R hR => extend_mul_real T (rotationOf R hR.orthogonal) S) hX

theorem extend_rotation_mul (T : TensorType ι) {X : Mat ℂ} (hX : IsSpecial X) (S : Rotation) :
    extend T (complexify (S : Mat ℝ) * X) = extend T (complexify (S : Mat ℝ)) * extend T X :=
  extend_mul_left (fun R hR => extend_mul_real T S (rotationOf R hR.orthogonal)) hX

theorem extend_mul (T : TensorType ι) {X Y : Mat ℂ} (hX : IsSpecial X) (hY : IsSpecial Y) :
    extend T (X * Y) = extend T X * extend T Y :=
  extend_mul_left (fun R hR => extend_mul_rotation T hX (rotationOf R hR.orthogonal)) hY

def reflectionMatrix (K : Type) [Zero K] [One K] [Neg K] : Mat K :=
  diagonal fun μ => if μ = 0 then -1 else 1

theorem reflectionMatrix_mul_self {K : Type} [CommRing K] :
    reflectionMatrix K * reflectionMatrix K = 1 := by
  rw [reflectionMatrix, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  ext μ
  split_ifs <;> simp

theorem complexify_reflection : complexify (reflectionMatrix ℝ) = reflectionMatrix ℂ := by
  rw [reflectionMatrix, complexify_diagonal, reflectionMatrix]
  congr 1
  ext μ
  split_ifs <;> simp

def timeReflection : Rotation :=
  rotationOf (reflectionMatrix ℝ) (by
    rw [show (reflectionMatrix ℝ)ᵀ = reflectionMatrix ℝ from diagonal_transpose _,
      reflectionMatrix_mul_self])

theorem extend_reflection (T : TensorType ι) :
    extend T (reflectionMatrix ℂ) = diagonal fun i => (T.sign i : ℂ) := by
  rw [← complexify_reflection]
  refine (extend_complexify T timeReflection).trans ?_
  rw [T.rep_timeReflection timeReflection rfl]
  exact Matrix.diagonal_map (map_zero Complex.ofRealHom)

theorem extend_mul_reflection (T : TensorType ι) {X : Mat ℂ} (hX : IsSpecial X) :
    extend T (X * reflectionMatrix ℂ) = extend T X * extend T (reflectionMatrix ℂ) := by
  rw [← complexify_reflection]
  exact extend_mul_rotation T hX timeReflection

theorem extend_reflection_mul (T : TensorType ι) {X : Mat ℂ} (hX : IsSpecial X) :
    extend T (reflectionMatrix ℂ * X) = extend T (reflectionMatrix ℂ) * extend T X := by
  rw [← complexify_reflection]
  exact extend_rotation_mul T hX timeReflection

theorem exists_complex_extension (T : TensorType ι) :
    ∃ q : ι → ι → MvPolynomial Entry ℝ, ∃ P : Mat ℂ → Matrix ι ι ℂ,
      (∀ X i j, P X i j = MvPolynomial.aeval (fun p : Entry => X p.1 p.2) (q i j)) ∧
      (∀ R : Rotation, P ((R : Mat ℝ).map Complex.ofReal) = (T.rep R).map Complex.ofReal) ∧
      P 1 = 1 ∧
      (∀ X Y : Mat ℂ, IsSpecial X → IsSpecial Y → P (X * Y) = P X * P Y) ∧
      (∀ X : Mat ℂ, IsSpecial X → P (X * reflectionMatrix ℂ) = P X * P (reflectionMatrix ℂ)) ∧
      (∀ X : Mat ℂ, IsSpecial X → P (reflectionMatrix ℂ * X) = P (reflectionMatrix ℂ) * P X) ∧
      (∀ X : Mat ℂ, P (X.map (starRingEnd ℂ)) = (P X).map (starRingEnd ℂ)) :=
  ⟨polynomialRep T, extend T, fun _ _ _ => rfl, extend_complexify T, extend_one T,
    fun _ _ => extend_mul T, fun _ => extend_mul_reflection T, fun _ => extend_reflection_mul T,
    extend_conj T⟩

end PhysProof.Spin

end

noncomputable section

open Matrix PhysProof.OSSchwartz

namespace PhysProof.Spin

variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure IsLorentz (Λ : Mat ℂ) : Prop where
  metric : Λᵀ * complexify minkowskiMetric * Λ = complexify minkowskiMetric
  det_eq_one : Λ.det = 1

theorem IsLorentz.one : IsLorentz 1 := ⟨by simp, by simp⟩

theorem IsLorentz.mul {Λ Λ' : Mat ℂ} (h : IsLorentz Λ) (h' : IsLorentz Λ') :
    IsLorentz (Λ * Λ') := by
  refine ⟨?_, by rw [det_mul, h.det_eq_one, h'.det_eq_one, one_mul]⟩
  calc (Λ * Λ')ᵀ * complexify minkowskiMetric * (Λ * Λ') =
      Λ'ᵀ * (Λᵀ * complexify minkowskiMetric * Λ) * Λ' := by
        simp only [transpose_mul, Matrix.mul_assoc]
    _ = _ := by rw [h.metric, h'.metric]

theorem IsLorentz.of_real {Λ : Mat ℝ} (h : Λᵀ * minkowskiMetric * Λ = minkowskiMetric)
    (hd : Λ.det = 1) : IsLorentz (complexify Λ) :=
  ⟨by rw [← complexify_transpose, ← complexify_mul, ← complexify_mul, h],
    by rw [complexify_det, hd, Complex.ofReal_one]⟩

theorem complexify_metric : complexify minkowskiMetric = reflectionMatrix ℂ :=
  complexify_reflection

def timeFactor : Fin 4 → ℂ := fun μ => if μ = 0 then Complex.I else 1

def wickMatrix : Mat ℂ := diagonal timeFactor

def TensorWick (T : TensorType ι) : Matrix ι ι ℂ := diagonal T.wick

theorem inv_diagonal_of_conj {κ : Type} [Fintype κ] [DecidableEq κ] {d : κ → ℂ}
    (h : ∀ i, starRingEnd ℂ (d i) * d i = 1) :
    (diagonal d)⁻¹ = diagonal fun i => starRingEnd ℂ (d i) := by
  refine Matrix.inv_eq_left_inv ?_
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  ext i
  exact h i

theorem conj_timeFactor_mul (μ : Fin 4) : starRingEnd ℂ (timeFactor μ) * timeFactor μ = 1 := by
  rw [timeFactor]; split_ifs <;> simp

theorem conj_wick_mul (T : TensorType ι) (i : ι) : starRingEnd ℂ (T.wick i) * T.wick i = 1 := by
  rw [TensorType.wick]; split_ifs <;> simp

theorem wickMatrix_inv : wickMatrix⁻¹ = diagonal fun μ => starRingEnd ℂ (timeFactor μ) :=
  inv_diagonal_of_conj conj_timeFactor_mul

theorem tensorWick_inv (T : TensorType ι) :
    (TensorWick T)⁻¹ = diagonal fun i => starRingEnd ℂ (T.wick i) :=
  inv_diagonal_of_conj (conj_wick_mul T)

theorem wickMatrix_mul_inv : wickMatrix * wickMatrix⁻¹ = 1 := by
  rw [wickMatrix_inv, wickMatrix, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  ext μ
  exact (mul_comm _ _).trans (conj_timeFactor_mul μ)

theorem wickMatrix_inv_mul : wickMatrix⁻¹ * wickMatrix = 1 :=
  mul_eq_one_comm.mp wickMatrix_mul_inv

theorem tensorWick_mul_inv (T : TensorType ι) : TensorWick T * (TensorWick T)⁻¹ = 1 := by
  rw [tensorWick_inv, TensorWick, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  ext i
  exact (mul_comm _ _).trans (conj_wick_mul T i)

theorem tensorWick_inv_mul (T : TensorType ι) : (TensorWick T)⁻¹ * TensorWick T = 1 :=
  mul_eq_one_comm.mp (tensorWick_mul_inv T)

theorem wickMatrix_mul_self : wickMatrix * wickMatrix = reflectionMatrix ℂ := by
  rw [wickMatrix, reflectionMatrix, diagonal_mul_diagonal]
  congr 1
  ext μ
  simp only [timeFactor]
  split_ifs <;> simp

def toEuclidean (Λ : Mat ℂ) : Mat ℂ := wickMatrix⁻¹ * Λ * wickMatrix

theorem toEuclidean_mul (Λ Λ' : Mat ℂ) : toEuclidean (Λ * Λ') = toEuclidean Λ * toEuclidean Λ' := by
  calc toEuclidean (Λ * Λ') = wickMatrix⁻¹ * Λ * 1 * Λ' * wickMatrix := by
        simp only [toEuclidean, Matrix.mul_assoc, Matrix.one_mul]
    _ = _ := by rw [← wickMatrix_mul_inv]; simp only [toEuclidean, Matrix.mul_assoc]

theorem toEuclidean_one : toEuclidean 1 = 1 := by
  rw [toEuclidean, Matrix.mul_one, wickMatrix_inv_mul]

theorem toEuclidean_wick (X : Mat ℂ) : toEuclidean (wickMatrix * X * wickMatrix⁻¹) = X := by
  calc toEuclidean (wickMatrix * X * wickMatrix⁻¹) =
      (wickMatrix⁻¹ * wickMatrix) * X * (wickMatrix⁻¹ * wickMatrix) := by
        simp only [toEuclidean, Matrix.mul_assoc]
    _ = X := by rw [wickMatrix_inv_mul, Matrix.one_mul, Matrix.mul_one]

theorem IsLorentz.toEuclidean {Λ : Mat ℂ} (h : IsLorentz Λ) : IsSpecial (toEuclidean Λ) := by
  have ht : wickMatrixᵀ = wickMatrix := diagonal_transpose _
  have hi : wickMatrix⁻¹ * wickMatrix⁻¹ = reflectionMatrix ℂ := by
    rw [← Matrix.mul_inv_rev, wickMatrix_mul_self]
    exact Matrix.inv_eq_right_inv reflectionMatrix_mul_self
  have hm := h.metric
  rw [complexify_metric] at hm
  refine ⟨?_, ?_⟩
  · calc (Spin.toEuclidean Λ)ᵀ * Spin.toEuclidean Λ =
        wickMatrix * (Λᵀ * (wickMatrix⁻¹ * wickMatrix⁻¹) * Λ) * wickMatrix := by
          simp only [Spin.toEuclidean, transpose_mul, transpose_nonsing_inv, ht, Matrix.mul_assoc]
      _ = (wickMatrix * wickMatrix) * (wickMatrix * wickMatrix) := by
          rw [hi, hm, ← wickMatrix_mul_self]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [wickMatrix_mul_self, reflectionMatrix_mul_self]
  · rw [Spin.toEuclidean, det_mul, det_mul, h.det_eq_one, mul_one, ← det_mul, wickMatrix_inv_mul,
      det_one]

def lorentzRep (T : TensorType ι) (Λ : Mat ℂ) : Matrix ι ι ℂ :=
  (TensorWick T)⁻¹ * extend T (wickMatrix⁻¹ * Λ * wickMatrix) * TensorWick T

theorem lorentzRep_apply (T : TensorType ι) (Λ : Mat ℂ) (i j : ι) :
    lorentzRep T Λ i j = starRingEnd ℂ (T.wick i) * extend T (toEuclidean Λ) i j * T.wick j := by
  rw [lorentzRep, tensorWick_inv, TensorWick, mul_diagonal, diagonal_mul]
  rfl

theorem lorentzRep_one (T : TensorType ι) : lorentzRep T 1 = 1 := by
  have h : wickMatrix⁻¹ * 1 * wickMatrix = 1 := toEuclidean_one
  rw [lorentzRep, h, extend_one, Matrix.mul_one, tensorWick_inv_mul]

theorem lorentzRep_mul (T : TensorType ι) {Λ Λ' : Mat ℂ} (h : IsLorentz Λ) (h' : IsLorentz Λ') :
    lorentzRep T (Λ * Λ') = lorentzRep T Λ * lorentzRep T Λ' := by
  change (TensorWick T)⁻¹ * extend T (toEuclidean (Λ * Λ')) * TensorWick T =
    ((TensorWick T)⁻¹ * extend T (toEuclidean Λ) * TensorWick T) *
      ((TensorWick T)⁻¹ * extend T (toEuclidean Λ') * TensorWick T)
  rw [toEuclidean_mul, extend_mul T h.toEuclidean h'.toEuclidean]
  calc _ = (TensorWick T)⁻¹ * extend T (toEuclidean Λ) * 1 * extend T (toEuclidean Λ') *
        TensorWick T := by simp only [Matrix.mul_assoc, Matrix.one_mul]
    _ = _ := by rw [← tensorWick_mul_inv T]; simp only [Matrix.mul_assoc]

theorem lorentzRep_polynomial (T : TensorType ι) :
    ∃ p : ι → ι → MvPolynomial Entry ℂ, ∀ Λ i j,
      lorentzRep T Λ i j = MvPolynomial.eval (fun e : Entry => Λ e.1 e.2) (p i j) := by
  refine ⟨fun i j => MvPolynomial.C (starRingEnd ℂ (T.wick i) * T.wick j) *
    precompose wickMatrix⁻¹ wickMatrix (MvPolynomial.map Complex.ofRealHom (polynomialRep T i j)), fun Λ i j => ?_⟩
  change _ = MvPolynomial.eval (entries Λ) _
  rw [map_mul, MvPolynomial.eval_C, eval_precompose, ← extend_eq_eval, lorentzRep_apply,
    toEuclidean]
  ring

theorem conj_wick (T : TensorType ι) (i : ι) :
    starRingEnd ℂ (T.wick i) = (T.sign i : ℂ) * T.wick i := by
  rcases T.sign_eq i with h | h
  · simp [TensorType.wick, h]
  · have : ¬ ((-1 : ℝ) = 1) := by norm_num
    simp [TensorType.wick, h, this]

theorem conj_toEuclidean (Λ : Mat ℝ) :
    (toEuclidean (complexify Λ)).map (starRingEnd ℂ) =
      reflectionMatrix ℂ * toEuclidean (complexify Λ) * reflectionMatrix ℂ := by
  have h : ∀ μ, starRingEnd ℂ (timeFactor μ) = (if μ = 0 then -1 else 1) * timeFactor μ := by
    intro μ
    simp only [timeFactor]
    split_ifs <;> simp
  ext μ ν
  rw [toEuclidean, wickMatrix_inv, wickMatrix, reflectionMatrix, Matrix.map_apply, mul_diagonal,
    mul_diagonal, diagonal_mul, diagonal_mul, mul_diagonal, diagonal_mul, map_mul, map_mul,
    Complex.conj_conj, h, h,
    show starRingEnd ℂ (complexify Λ μ ν) = complexify Λ μ ν from Complex.conj_ofReal _]
  have : (if μ = 0 then -1 else 1 : ℂ) * (if μ = 0 then -1 else 1) = 1 := by
    split_ifs <;> norm_num
  linear_combination (-(timeFactor μ * complexify Λ μ ν *
    ((if ν = 0 then -1 else 1) * timeFactor ν))) * this

theorem lorentzRep_conj (T : TensorType ι) {Λ : Mat ℝ} (h : IsLorentz (complexify Λ)) (i j : ι) :
    starRingEnd ℂ (lorentzRep T (complexify Λ) i j) = lorentzRep T (complexify Λ) i j := by
  have hX := h.toEuclidean
  have hP : (extend T (toEuclidean (complexify Λ))).map (starRingEnd ℂ) =
      extend T (reflectionMatrix ℂ) * extend T (toEuclidean (complexify Λ)) *
        extend T (reflectionMatrix ℂ) := by
    rw [← extend_conj, conj_toEuclidean, ← extend_reflection_mul T hX]
    have hθ : extend T (reflectionMatrix ℂ) * extend T (reflectionMatrix ℂ) = 1 := by
      rw [extend_reflection, diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      ext i
      rcases T.sign_eq i with h | h <;> simp [h]
    have hconj : IsSpecial (reflectionMatrix ℂ * toEuclidean (complexify Λ) * reflectionMatrix ℂ) := by
      rw [← conj_toEuclidean]
      refine ⟨?_, ?_⟩
      · rw [← Matrix.transpose_map, ← Matrix.map_mul, hX.orthogonal]; simp
      · rw [show ((toEuclidean (complexify Λ)).map (starRingEnd ℂ)).det =
          starRingEnd ℂ (toEuclidean (complexify Λ)).det from
            (RingHom.map_det (starRingEnd ℂ) _).symm, hX.det_eq_one, map_one]
    have h1 := extend_mul_reflection T hconj
    rw [Matrix.mul_assoc _ (reflectionMatrix ℂ), reflectionMatrix_mul_self, Matrix.mul_one] at h1
    rw [h1, Matrix.mul_assoc (extend T _) (extend T _) (extend T _), hθ, Matrix.mul_one]
  have hij := congrFun (congrFun hP i) j
  rw [extend_reflection, mul_diagonal, diagonal_mul, Matrix.map_apply] at hij
  rw [lorentzRep_apply, map_mul, map_mul, Complex.conj_conj, hij, conj_wick, conj_wick]
  have hs : ∀ i, (T.sign i : ℂ) * T.sign i = 1 := by
    intro i
    rcases T.sign_eq i with h | h <;> simp [h]
  linear_combination ((T.sign i : ℂ) * T.wick i * extend T (toEuclidean (complexify Λ)) i j *
    T.wick j) * hs j

theorem lorentzRep_real (T : TensorType ι) {Λ : Mat ℝ}
    (h : Λᵀ * minkowskiMetric * Λ = minkowskiMetric) (hd : Λ.det = 1) (i j : ι) :
    (lorentzRep T (complexify Λ) i j).im = 0 :=
  Complex.conj_eq_iff_im.mp (lorentzRep_conj T (IsLorentz.of_real h hd) i j)

theorem lorentzRep_rotation (T : TensorType ι) (R : Rotation) (i j : ι) :
    lorentzRep T (wickMatrix * complexify (R : Mat ℝ) * wickMatrix⁻¹) i j =
      starRingEnd ℂ (T.wick i) * (T.rep R i j : ℂ) * T.wick j := by
  rw [lorentzRep_apply, toEuclidean_wick, extend_complexify]
  rfl

end PhysProof.Spin

end

noncomputable section

open Matrix PhysProof.OSSchwartz

namespace PhysProof.Spin

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem isLorentz_restricted (Λ : RestrictedLorentzGroup) : IsLorentz (complexify Λ.val) :=
  IsLorentz.of_real Λ.prop.1 Λ.prop.2.1

def spin (T : TensorType ι) (A : SL2C) : Matrix ι ι ℂ :=
  lorentzRep T (complexify ((sl2c_to_lorentz A)⁻¹).val)

theorem spin_eq_inv (T : TensorType ι) (A : SL2C) :
    spin T A = lorentzRep T (complexify ((sl2c_to_lorentz A).val)⁻¹) := rfl

theorem spin_one (T : TensorType ι) : spin T 1 = 1 := by
  rw [spin, map_one, inv_one, RestrictedLorentzGroup.one_val, complexify_one, lorentzRep_one]

theorem spin_mul (T : TensorType ι) (A B : SL2C) : spin T (A * B) = spin T B * spin T A := by
  rw [spin, map_mul, _root_.mul_inv_rev, RestrictedLorentzGroup.mul_val, complexify_mul,
    lorentzRep_mul T (isLorentz_restricted _) (isLorentz_restricted _)]
  rfl

theorem spin_conj (T : TensorType ι) (A : SL2C) (i j : ι) :
    starRingEnd ℂ (spin T A i j) = spin T A i j :=
  lorentzRep_conj T (isLorentz_restricted _) i j

def boostMatrix (z : ℂ) : Mat ℂ :=
  !![Complex.cosh z, 0, 0, -Complex.sinh z;
     0, 1, 0, 0;
     0, 0, 1, 0;
     -Complex.sinh z, 0, 0, Complex.cosh z]

theorem zBoost_inv (t : ℝ) : (zBoost t)⁻¹ = zBoost (-t) := by
  apply inv_eq_of_mul_eq_one_left
  apply Subtype.ext
  change (zBoost (-t)).val * (zBoost t).val = 1
  simp only [zBoost, Matrix.mul_fin_two, ← Complex.ofReal_mul, ← Real.exp_add, mul_zero, zero_mul,
    add_zero, zero_add, Matrix.one_fin_two]
  congr 3 <;> ring_nf <;> simp

theorem lorentz_diagonal {A : SL2C} {a b : ℝ} (hA : A.val = !![(a : ℂ), 0; 0, (b : ℂ)]) :
    sl2cToLorentzMatrix A =
      !![(a * a + b * b) / 2, 0, 0, (a * a - b * b) / 2;
         0, a * b, 0, 0;
         0, 0, a * b, 0;
         (a * a - b * b) / 2, 0, 0, (a * a + b * b) / 2] := by
  ext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [sl2cToLorentzMatrix, fromHermitian2, toHermitian2, sl2cAct, hA, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.conjTranspose_apply] <;> ring

theorem lorentz_zBoost (t : ℝ) :
    complexify ((sl2c_to_lorentz (zBoost t))⁻¹).val = boostMatrix t := by
  rw [← map_inv, zBoost_inv]
  have h1 : Real.exp (-t / 2) * Real.exp (-t / 2) = Real.exp (-t) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp (-(-t / 2)) * Real.exp (-(-t / 2)) = Real.exp t := by
    rw [← Real.exp_add]; ring_nf
  have h3 : Real.exp (-t / 2) * Real.exp (-(-t / 2)) = 1 := by
    rw [← Real.exp_add]; simp
  change complexify (sl2cToLorentzMatrix (zBoost (-t))) = _
  rw [lorentz_diagonal (A := zBoost (-t)) rfl, h1, h2, h3]
  have hc : ((Real.exp (-t) + Real.exp t) / 2 : ℝ) = Real.cosh t := by rw [Real.cosh_eq]; ring
  have hs : ((Real.exp (-t) - Real.exp t) / 2 : ℝ) = -Real.sinh t := by rw [Real.sinh_eq]; ring
  rw [hc, hs]
  ext μ ν
  fin_cases μ <;> fin_cases ν <;> simp [complexify, boostMatrix]

theorem differentiable_boostMatrix (i j : Fin 4) : Differentiable ℂ fun z => boostMatrix z i j := by
  fin_cases i <;> fin_cases j <;> simp [boostMatrix]

def complexBoost (T : TensorType ι) (z : ℂ) : Matrix ι ι ℂ := lorentzRep T (boostMatrix z)

theorem complexBoost_ofReal (T : TensorType ι) (t : ℝ) :
    complexBoost T t = spin T (zBoost t) := by
  rw [complexBoost, spin, lorentz_zBoost]

theorem differentiable_complexBoost (T : TensorType ι) (i j : ι) :
    Differentiable ℂ fun z => complexBoost T z i j := by
  obtain ⟨p, hp⟩ := lorentzRep_polynomial T
  simp only [complexBoost, hp]
  exact fun z => differentiableAt_eval (fun i j => differentiable_boostMatrix i j z) (p i j)

theorem isLorentz_boostMatrix (z : ℂ) : IsLorentz (boostMatrix z) := by
  have h := Complex.cosh_sq_sub_sinh_sq z
  refine ⟨?_, ?_⟩
  · rw [complexify_metric]
    ext μ ν
    fin_cases μ <;> fin_cases ν <;>
      simp [boostMatrix, reflectionMatrix, Matrix.mul_apply, Fin.sum_univ_four, diagonal_apply] <;>
      first | linear_combination -h | linear_combination h | ring
  · simp [boostMatrix, det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    linear_combination h

theorem boostMatrix_add (z w : ℂ) : boostMatrix (z + w) = boostMatrix z * boostMatrix w := by
  ext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [boostMatrix, Matrix.mul_apply, Fin.sum_univ_four, Complex.cosh_add, Complex.sinh_add] <;>
    ring

theorem complexBoost_add (T : TensorType ι) (z w : ℂ) :
    complexBoost T (z + w) = complexBoost T z * complexBoost T w := by
  rw [complexBoost, boostMatrix_add, lorentzRep_mul T (isLorentz_boostMatrix z)
    (isLorentz_boostMatrix w)]
  rfl

theorem exists_entire_boost (T : TensorType ι) :
    ∃ B : ℂ → Matrix ι ι ℂ, (∀ i j, Differentiable ℂ fun z => B z i j) ∧
      ∀ t : ℝ, B t = spin T (zBoost t) :=
  ⟨complexBoost T, differentiable_complexBoost T, complexBoost_ofReal T⟩

end PhysProof.Spin

end
