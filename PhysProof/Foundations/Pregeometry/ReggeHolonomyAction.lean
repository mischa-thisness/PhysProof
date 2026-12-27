import PhysProof.Linter
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.UniformSpace.Matrix
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import PhysProof.Foundations.Pregeometry.ReggeCalculus

/-! Regge Action from Hinge Holonomies — Euclidean SO(4) rotations by given deficit angles in freely chosen planes: |ΣA sin ε − ΣA ε| ≤ Σ|A||ε|³/6. Dihedral angles are input, not computed from edge lengths. No continuum limit. -/

namespace PhysProof.Pregeometry.ReggeHolonomy

open Matrix Filter Topology Asymptotics

theorem exp_smul_of_cube_eq_neg {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (a : 𝔸) (ha : a * a * a = -a) (t : ℝ) :
    NormedSpace.exp (t • a) =
      1 + Real.sin t • a + (1 - Real.cos t) • (a * a) := by
  let S : ℝ → 𝔸 := fun u => 1 - Real.sin u • a + (1 - Real.cos u) • (a * a)
  have hS : ∀ u, HasDerivAt S (-(S u * a)) u := by
    intro u
    have h := (((Real.hasDerivAt_sin u).smul_const a).const_sub 1).add
      (((Real.hasDerivAt_cos u).const_sub 1).smul_const (a * a))
    have e : -(Real.cos u • a) + (- -Real.sin u) • (a * a) = -(S u * a) := by
      simp only [S, add_mul, sub_mul, smul_mul_assoc, ha, one_mul]
      module
    exact h.congr_deriv e
  have hprod : ∀ u, HasDerivAt (fun v => S v * NormedSpace.exp (v • a)) 0 u := by
    intro u
    refine ((hS u).mul (hasDerivAt_exp_smul_const' (𝕂 := ℝ) a u)).congr_deriv ?_
    change -(S u * a) * NormedSpace.exp (u • a) + S u * (a * NormedSpace.exp (u • a)) = 0
    rw [neg_mul, mul_assoc, neg_add_cancel]
  have hconst : S t * NormedSpace.exp (t • a) = 1 := by
    have h := is_const_of_deriv_eq_zero (fun u => (hprod u).differentiableAt)
      (fun u => (hprod u).deriv) t 0
    simpa [S] using h
  have ha3 : a * (a * a) = -a := by rw [← mul_assoc, ha]
  have ha4 : a * a * (a * a) = -(a * a) := by rw [← mul_assoc, ha, neg_mul]
  have hk : 2 * (1 - Real.cos t) - Real.sin t ^ 2 - (1 - Real.cos t) ^ 2 = 0 := by
    linarith [Real.sin_sq_add_cos_sq t]
  have hinv : (1 + Real.sin t • a + (1 - Real.cos t) • (a * a)) * S t = 1 := by
    calc (1 + Real.sin t • a + (1 - Real.cos t) • (a * a)) * S t
        = 1 + (2 * (1 - Real.cos t) - Real.sin t ^ 2 - (1 - Real.cos t) ^ 2) • (a * a) := by
          simp only [S, mul_add, add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul,
            mul_one, ha, ha3, ha4]
          module
      _ = 1 := by rw [hk, zero_smul, add_zero]
  calc NormedSpace.exp (t • a)
      = ((1 + Real.sin t • a + (1 - Real.cos t) • (a * a)) * S t) *
          NormedSpace.exp (t • a) := by rw [hinv, one_mul]
    _ = 1 + Real.sin t • a + (1 - Real.cos t) • (a * a) := by
          rw [mul_assoc, hconst, mul_one]

def planeGenerator : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

noncomputable def planeRotation (ε : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![Real.cos ε, -Real.sin ε, 0, 0; Real.sin ε, Real.cos ε, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

theorem planeGenerator_sq : planeGenerator * planeGenerator =
    !![-1, 0, 0, 0; 0, -1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [planeGenerator, Matrix.mul_apply, Fin.sum_univ_four]

theorem planeGenerator_cube :
    planeGenerator * planeGenerator * planeGenerator = -planeGenerator := by
  rw [planeGenerator_sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [planeGenerator, Matrix.mul_apply, Fin.sum_univ_four]

theorem planeGenerator_transpose : planeGeneratorᵀ = -planeGenerator := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [planeGenerator]

theorem planeRotation_eq (ε : ℝ) :
    planeRotation ε = 1 + Real.sin ε • planeGenerator +
      (1 - Real.cos ε) • (planeGenerator * planeGenerator) := by
  rw [planeGenerator_sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [planeGenerator, planeRotation]

theorem matrix_exp_smul_of_cube_eq_neg (B : Matrix (Fin 4) (Fin 4) ℝ)
    (hB : B * B * B = -B) (ε : ℝ) :
    NormedSpace.exp (ε • B) = 1 + Real.sin ε • B + (1 - Real.cos ε) • (B * B) := by
  open scoped Matrix.Norms.Operator in exact exp_smul_of_cube_eq_neg B hB ε

theorem exp_planeGenerator (ε : ℝ) :
    NormedSpace.exp (ε • planeGenerator) = planeRotation ε := by
  rw [matrix_exp_smul_of_cube_eq_neg _ planeGenerator_cube, planeRotation_eq]

abbrev Frame : Type := Matrix.orthogonalGroup (Fin 4) ℝ

theorem frame_mul_transpose (F : Frame) : F.1 * F.1ᵀ = 1 :=
  Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ |>.1 F.2

theorem frame_transpose_mul (F : Frame) : F.1ᵀ * F.1 = 1 :=
  Matrix.mem_orthogonalGroup_iff' (Fin 4) ℝ |>.1 F.2

theorem frame_conj_mul (F : Frame) (X Y : Matrix (Fin 4) (Fin 4) ℝ) :
    F.1 * X * F.1ᵀ * (F.1 * Y * F.1ᵀ) = F.1 * (X * Y) * F.1ᵀ := by
  calc F.1 * X * F.1ᵀ * (F.1 * Y * F.1ᵀ)
      = F.1 * X * (F.1ᵀ * F.1) * Y * F.1ᵀ := by simp only [Matrix.mul_assoc]
    _ = F.1 * (X * Y) * F.1ᵀ := by
        rw [frame_transpose_mul, Matrix.mul_one]
        simp only [Matrix.mul_assoc]

theorem frame_conj_trace (F : Frame) (X : Matrix (Fin 4) (Fin 4) ℝ) :
    (F.1 * X * F.1ᵀ).trace = X.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, frame_transpose_mul, Matrix.one_mul]

def hingeGenerator (F : Frame) : Matrix (Fin 4) (Fin 4) ℝ :=
  F.1 * planeGenerator * F.1ᵀ

noncomputable def holonomy (F : Frame) (ε : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  NormedSpace.exp (ε • hingeGenerator F)

theorem hingeGenerator_cube (F : Frame) :
    hingeGenerator F * hingeGenerator F * hingeGenerator F = -hingeGenerator F := by
  unfold hingeGenerator
  rw [frame_conj_mul, frame_conj_mul, planeGenerator_cube, Matrix.mul_neg, Matrix.neg_mul]

theorem hingeGenerator_transpose (F : Frame) : (hingeGenerator F)ᵀ = -hingeGenerator F := by
  unfold hingeGenerator
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    planeGenerator_transpose, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]

theorem holonomy_eq_conj (F : Frame) (ε : ℝ) :
    holonomy F ε = F.1 * planeRotation ε * F.1ᵀ := by
  unfold holonomy
  rw [matrix_exp_smul_of_cube_eq_neg _ (hingeGenerator_cube F), planeRotation_eq]
  unfold hingeGenerator
  rw [frame_conj_mul]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, frame_mul_transpose]

theorem holonomy_zero (F : Frame) : holonomy F 0 = 1 := by
  unfold holonomy
  rw [zero_smul, NormedSpace.exp_zero]

theorem holonomy_add (F : Frame) (a b : ℝ) :
    holonomy F (a + b) = holonomy F a * holonomy F b := by
  unfold holonomy
  rw [add_smul]
  exact Matrix.exp_add_of_commute _ _
    (((Commute.refl (hingeGenerator F)).smul_left a).smul_right b)

theorem holonomy_transpose (F : Frame) (ε : ℝ) :
    (holonomy F ε)ᵀ = holonomy F (-ε) := by
  unfold holonomy
  rw [← Matrix.exp_transpose, Matrix.transpose_smul, hingeGenerator_transpose, smul_neg,
    neg_smul]

theorem holonomy_mul_transpose (F : Frame) (ε : ℝ) :
    holonomy F ε * (holonomy F ε)ᵀ = 1 := by
  rw [holonomy_transpose, ← holonomy_add, add_neg_cancel, holonomy_zero]

theorem holonomy_det (F : Frame) (ε : ℝ) : (holonomy F ε).det = 1 := by
  have h1 := congrArg Matrix.det (holonomy_mul_transpose F (ε / 2))
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
  have h2 : holonomy F ε = holonomy F (ε / 2) * holonomy F (ε / 2) := by
    rw [← holonomy_add, add_halves]
  rw [h2, Matrix.det_mul, h1]

theorem holonomy_mem_specialOrthogonalGroup (F : Frame) (ε : ℝ) :
    holonomy F ε ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ :=
  Matrix.mem_specialOrthogonalGroup_iff.2
    ⟨(Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ).2 (holonomy_mul_transpose F ε),
      holonomy_det F ε⟩

theorem planeRotation_trace (ε : ℝ) : (planeRotation ε).trace = 2 + 2 * Real.cos ε := by
  simp [planeRotation, Matrix.trace, Fin.sum_univ_four]
  ring

theorem holonomy_trace (F : Frame) (ε : ℝ) :
    (holonomy F ε).trace = 2 + 2 * Real.cos ε := by
  rw [holonomy_eq_conj, frame_conj_trace, planeRotation_trace]

theorem holonomy_eq_of_cos_sin (F : Frame) {a b : ℝ} (hc : Real.cos a = Real.cos b)
    (hs : Real.sin a = Real.sin b) : holonomy F a = holonomy F b := by
  rw [holonomy_eq_conj, holonomy_eq_conj]
  unfold planeRotation
  rw [hc, hs]

theorem holonomy_eq_one_iff (F : Frame) (ε : ℝ) :
    holonomy F ε = 1 ↔ ∃ n : ℤ, (n : ℝ) * (2 * Real.pi) = ε := by
  rw [← Real.cos_eq_one_iff]
  constructor
  · intro h
    have ht := holonomy_trace F ε
    rw [h, Matrix.trace_one, Fintype.card_fin] at ht
    push_cast at ht
    linarith
  · intro hc
    have hs : Real.sin ε = 0 := by
      have h := Real.sin_sq_add_cos_sq ε
      rw [hc] at h
      exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    rw [← holonomy_zero F]
    exact holonomy_eq_of_cos_sin F (by rw [hc, Real.cos_zero]) (by rw [hs, Real.sin_zero])

noncomputable def wedgeLoop (F : Frame) (θ : List ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (θ.map (holonomy F)).prod

theorem wedgeLoop_eq (F : Frame) (θ : List ℝ) : wedgeLoop F θ = holonomy F θ.sum := by
  unfold wedgeLoop
  induction θ with
  | nil => rw [List.map_nil, List.prod_nil, List.sum_nil, holonomy_zero]
  | cons a l ih => rw [List.map_cons, List.prod_cons, List.sum_cons, ih, holonomy_add]

theorem wedgeLoop_eq_one_iff (F : Frame) (θ : List ℝ) :
    wedgeLoop F θ = 1 ↔ ∃ n : ℤ, (n : ℝ) * (2 * Real.pi) = θ.sum := by
  rw [wedgeLoop_eq, holonomy_eq_one_iff]

theorem wedgeLoop_transpose (F : Frame) (θ : List ℝ) :
    (wedgeLoop F θ)ᵀ = holonomy F (2 * Real.pi - θ.sum) := by
  rw [wedgeLoop_eq, holonomy_transpose]
  refine holonomy_eq_of_cos_sin F ?_ ?_
  · rw [Real.cos_two_pi_sub, Real.cos_neg]
  · rw [Real.sin_two_pi_sub, Real.sin_neg]

theorem four_right_angles_flat (F : Frame) :
    wedgeLoop F (List.replicate 4 (Real.pi / 2)) = 1 := by
  rw [wedgeLoop_eq_one_iff]
  refine ⟨1, ?_⟩
  rw [List.sum_replicate, nsmul_eq_mul]
  push_cast
  ring

theorem three_right_angles_curved (F : Frame) :
    wedgeLoop F (List.replicate 3 (Real.pi / 2)) ≠ 1 := by
  rw [Ne, wedgeLoop_eq_one_iff]
  rintro ⟨n, hn⟩
  rw [List.sum_replicate, nsmul_eq_mul] at hn
  push_cast at hn
  have h : (4 * n : ℝ) = 3 := by
    have hpi := Real.pi_ne_zero
    apply mul_right_cancel₀ hpi
    linarith
  have h' : 4 * n = 3 := by exact_mod_cast h
  omega

noncomputable def bivectorTerm (F : Frame) (U : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  (1 / 2) * ((hingeGenerator F)ᵀ * U).trace

noncomputable def traceTerm (U : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  1 - (1 / 4) * U.trace

theorem planeGenerator_trace_mul (ε : ℝ) :
    (planeGenerator * planeRotation ε).trace = -(2 * Real.sin ε) := by
  simp [planeGenerator, planeRotation, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_four]
  ring

theorem bivectorTerm_eq_neg (F : Frame) (U : Matrix (Fin 4) (Fin 4) ℝ) :
    bivectorTerm F U = -(1 / 2) * (hingeGenerator F * U).trace := by
  unfold bivectorTerm
  rw [hingeGenerator_transpose, Matrix.neg_mul, Matrix.trace_neg]
  ring

theorem bivectorTerm_holonomy (F : Frame) (ε : ℝ) :
    bivectorTerm F (holonomy F ε) = Real.sin ε := by
  rw [bivectorTerm_eq_neg, holonomy_eq_conj]
  unfold hingeGenerator
  rw [frame_conj_mul, frame_conj_trace, planeGenerator_trace_mul]
  ring

theorem traceTerm_holonomy (F : Frame) (ε : ℝ) :
    traceTerm (holonomy F ε) = (1 - Real.cos ε) / 2 := by
  unfold traceTerm
  rw [holonomy_trace]
  ring

section Actions

variable {ι : Type*}

noncomputable def bivectorAction (s : Finset ι) (A : ι → ℝ) (F : ι → Frame)
    (U : ι → Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  ∑ i ∈ s, A i * bivectorTerm (F i) (U i)

noncomputable def traceAction (s : Finset ι) (A : ι → ℝ)
    (U : ι → Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  ∑ i ∈ s, A i * traceTerm (U i)

noncomputable def deficitAction (s : Finset ι) (A ε : ι → ℝ) : ℝ :=
  ∑ i ∈ s, A i * ε i

theorem bivectorAction_holonomy (s : Finset ι) (A : ι → ℝ) (F : ι → Frame) (ε : ι → ℝ) :
    bivectorAction s A F (fun i => holonomy (F i) (ε i)) = ∑ i ∈ s, A i * Real.sin (ε i) := by
  unfold bivectorAction
  exact Finset.sum_congr rfl fun i _ => by rw [bivectorTerm_holonomy]

theorem traceAction_holonomy (s : Finset ι) (A : ι → ℝ) (F : ι → Frame) (ε : ι → ℝ) :
    traceAction s A (fun i => holonomy (F i) (ε i)) =
      ∑ i ∈ s, A i * ((1 - Real.cos (ε i)) / 2) := by
  unfold traceAction
  exact Finset.sum_congr rfl fun i _ => by rw [traceTerm_holonomy]

theorem abs_bivectorAction_sub_deficitAction_le (s : Finset ι) (A : ι → ℝ)
    (F : ι → Frame) (ε : ι → ℝ) :
    |bivectorAction s A F (fun i => holonomy (F i) (ε i)) - deficitAction s A ε| ≤
      ∑ i ∈ s, |A i| * (|ε i| ^ 3 / 6) := by
  rw [bivectorAction_holonomy]
  unfold deficitAction
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← mul_sub, abs_mul, abs_sub_comm]
  exact mul_le_mul_of_nonneg_left (Real.abs_sub_sin_le (ε i)) (abs_nonneg _)

theorem abs_scaled_bivectorAction_sub_le (s : Finset ι) (A : ι → ℝ)
    (F : ι → Frame) (ε : ι → ℝ) (t : ℝ) :
    |bivectorAction s A F (fun i => holonomy (F i) (t * ε i)) - t * deficitAction s A ε| ≤
      (∑ i ∈ s, |A i| * (|ε i| ^ 3 / 6)) * |t| ^ 3 := by
  have h := abs_bivectorAction_sub_deficitAction_le s A F (fun i => t * ε i)
  have h1 : deficitAction s A (fun i => t * ε i) = t * deficitAction s A ε := by
    unfold deficitAction
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ i ∈ s, |A i| * (|t * ε i| ^ 3 / 6) =
      (∑ i ∈ s, |A i| * (|ε i| ^ 3 / 6)) * |t| ^ 3 := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [abs_mul]; ring
  rw [h1, h2] at h
  exact h

theorem bivectorAction_sub_isBigO (s : Finset ι) (A : ι → ℝ) (F : ι → Frame) (ε : ι → ℝ) :
    (fun t : ℝ => bivectorAction s A F (fun i => holonomy (F i) (t * ε i)) -
      t * deficitAction s A ε) =O[𝓝 0] (fun t : ℝ => t ^ 3) := by
  refine IsBigO.of_bound (∑ i ∈ s, |A i| * (|ε i| ^ 3 / 6)) (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  exact abs_scaled_bivectorAction_sub_le s A F ε t

theorem sin_eq_mul_sinc (x : ℝ) : Real.sin x = x * Real.sinc x := by
  by_cases hx : x = 0
  · rw [hx, Real.sin_zero, zero_mul]
  · rw [Real.sinc_of_ne_zero hx, mul_div_cancel₀ _ hx]

theorem one_sub_cos_eq (x : ℝ) :
    1 - Real.cos x = x ^ 2 / 2 * Real.sinc (x / 2) ^ 2 := by
  have h1 := Real.cos_two_mul (x / 2)
  have h2 := Real.sin_sq_add_cos_sq (x / 2)
  rw [mul_div_cancel₀ x two_ne_zero] at h1
  rw [sin_eq_mul_sinc (x / 2)] at h2
  rw [h1]
  linarith

theorem mul_div_sq_eq {t : ℝ} (ht : t ≠ 0) (y : ℝ) : t * (y / t ^ 2) = y / t := by
  field_simp

theorem tendsto_one_sub_cos_div_sq :
    Tendsto (fun x : ℝ => (1 - Real.cos x) / x ^ 2) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
  have hc : Continuous fun x : ℝ => 1 / 2 * Real.sinc (x / 2) ^ 2 :=
    continuous_const.mul ((Real.continuous_sinc.comp (continuous_id.div_const 2)).pow 2)
  have h : Tendsto (fun x : ℝ => 1 / 2 * Real.sinc (x / 2) ^ 2) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
    have h0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    simpa using h0
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : x ≠ 0 := hx
  rw [one_sub_cos_eq, eq_div_iff (pow_ne_zero 2 hx')]
  ring

theorem tendsto_one_sub_cos_div :
    Tendsto (fun x : ℝ => (1 - Real.cos x) / x) (𝓝[≠] 0) (𝓝 0) := by
  have hid : Tendsto (fun x : ℝ => x) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h := hid.mul tendsto_one_sub_cos_div_sq
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact mul_div_sq_eq hx _

theorem tendsto_bivectorAction_div (s : Finset ι) (A : ι → ℝ) (F : ι → Frame) (ε : ι → ℝ) :
    Tendsto (fun t : ℝ => bivectorAction s A F (fun i => holonomy (F i) (t * ε i)) / t)
      (𝓝[≠] 0) (𝓝 (deficitAction s A ε)) := by
  have hc : Continuous fun t : ℝ => ∑ i ∈ s, A i * (ε i * Real.sinc (t * ε i)) :=
    continuous_finsetSum s fun i _ => continuous_const.mul
      (continuous_const.mul (Real.continuous_sinc.comp (continuous_id.mul continuous_const)))
  have h : Tendsto (fun t : ℝ => ∑ i ∈ s, A i * (ε i * Real.sinc (t * ε i)))
      (𝓝[≠] 0) (𝓝 (deficitAction s A ε)) := by
    have h0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    simpa [deficitAction] using h0
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  rw [bivectorAction_holonomy, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sin_eq_mul_sinc (t * ε i), eq_div_iff ht']
  ring

theorem tendsto_traceAction_div_sq (s : Finset ι) (A : ι → ℝ) (F : ι → Frame) (ε : ι → ℝ) :
    Tendsto (fun t : ℝ => traceAction s A (fun i => holonomy (F i) (t * ε i)) / t ^ 2)
      (𝓝[≠] 0) (𝓝 (∑ i ∈ s, A i * (ε i ^ 2 / 4))) := by
  have hc : Continuous fun t : ℝ =>
      ∑ i ∈ s, A i * (ε i ^ 2 / 4 * Real.sinc (t * ε i / 2) ^ 2) :=
    continuous_finsetSum s fun i _ => continuous_const.mul
      (continuous_const.mul ((Real.continuous_sinc.comp
        ((continuous_id.mul continuous_const).div_const 2)).pow 2))
  have h : Tendsto (fun t : ℝ => ∑ i ∈ s, A i * (ε i ^ 2 / 4 * Real.sinc (t * ε i / 2) ^ 2))
      (𝓝[≠] 0) (𝓝 (∑ i ∈ s, A i * (ε i ^ 2 / 4))) := by
    have h0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    simpa using h0
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  rw [traceAction_holonomy, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [one_sub_cos_eq (t * ε i), eq_div_iff (pow_ne_zero 2 ht')]
  ring

theorem tendsto_traceAction_div (s : Finset ι) (A : ι → ℝ) (F : ι → Frame) (ε : ι → ℝ) :
    Tendsto (fun t : ℝ => traceAction s A (fun i => holonomy (F i) (t * ε i)) / t)
      (𝓝[≠] 0) (𝓝 0) := by
  have hid : Tendsto (fun x : ℝ => x) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h := hid.mul (tendsto_traceAction_div_sq s A F ε)
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact mul_div_sq_eq ht _

theorem traceAction_not_regge_limit (s : Finset ι) (A : ι → ℝ) (F : ι → Frame) (ε : ι → ℝ)
    (hne : deficitAction s A ε ≠ 0) (c : ℝ) :
    ¬ Tendsto (fun t : ℝ => c * (traceAction s A (fun i => holonomy (F i) (t * ε i)) / t))
      (𝓝[≠] 0) (𝓝 (deficitAction s A ε)) := by
  intro h
  have h0 := (tendsto_traceAction_div s A F ε).const_mul c
  rw [mul_zero] at h0
  exact hne (tendsto_nhds_unique h h0)

end Actions

noncomputable def meshBivectorAction (mesh : SimplicialMesh 4) (hinges : Finset (Hinge 4 mesh))
    (F : Hinge 4 mesh → Frame) : ℝ :=
  bivectorAction hinges hingeArea F (fun h => (wedgeLoop (F h) h.dihedralAngles)ᵀ)

theorem hinge_wedgeLoop_transpose {mesh : SimplicialMesh 4} (h : Hinge 4 mesh) (F : Frame) :
    (wedgeLoop F h.dihedralAngles)ᵀ = holonomy F (deficitAngle h) :=
  wedgeLoop_transpose F h.dihedralAngles

theorem meshBivectorAction_eq (mesh : SimplicialMesh 4) (hinges : Finset (Hinge 4 mesh))
    (F : Hinge 4 mesh → Frame) :
    meshBivectorAction mesh hinges F =
      ∑ h ∈ hinges, hingeArea h * Real.sin (deficitAngle h) := by
  unfold meshBivectorAction
  simp only [hinge_wedgeLoop_transpose]
  exact bivectorAction_holonomy hinges hingeArea F deficitAngle

theorem abs_meshBivectorAction_sub_reggeAction_le (mesh : SimplicialMesh 4)
    (hinges : Finset (Hinge 4 mesh)) (F : Hinge 4 mesh → Frame) :
    |meshBivectorAction mesh hinges F - reggeAction mesh hinges| ≤
      ∑ h ∈ hinges, |hingeArea h| * (|deficitAngle h| ^ 3 / 6) := by
  unfold meshBivectorAction
  simp only [hinge_wedgeLoop_transpose]
  exact abs_bivectorAction_sub_deficitAction_le hinges hingeArea F deficitAngle

end PhysProof.Pregeometry.ReggeHolonomy

namespace PhysProof.Pregeometry.ReggeHolonomy
assert_no_sorry exp_planeGenerator
assert_pure_kernel exp_planeGenerator
assert_no_sorry holonomy_eq_conj
assert_pure_kernel holonomy_eq_conj
assert_no_sorry holonomy_mem_specialOrthogonalGroup
assert_pure_kernel holonomy_mem_specialOrthogonalGroup
assert_no_sorry wedgeLoop_eq_one_iff
assert_pure_kernel wedgeLoop_eq_one_iff
assert_no_sorry wedgeLoop_transpose
assert_pure_kernel wedgeLoop_transpose
assert_no_sorry bivectorTerm_holonomy
assert_pure_kernel bivectorTerm_holonomy
assert_no_sorry bivectorAction_sub_isBigO
assert_pure_kernel bivectorAction_sub_isBigO
assert_no_sorry tendsto_bivectorAction_div
assert_pure_kernel tendsto_bivectorAction_div
assert_no_sorry tendsto_traceAction_div_sq
assert_pure_kernel tendsto_traceAction_div_sq
assert_no_sorry traceAction_not_regge_limit
assert_pure_kernel traceAction_not_regge_limit
assert_no_sorry abs_meshBivectorAction_sub_reggeAction_le
assert_pure_kernel abs_meshBivectorAction_sub_reggeAction_le
end PhysProof.Pregeometry.ReggeHolonomy
