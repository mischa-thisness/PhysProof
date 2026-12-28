import PhysProof.Physics.QFT.Antiparticles.RingModes

/-! Mixtures of Fermi Modes — A square-summable mixture of anticommuting modes is a bounded operator, and it anticommutes with the adjoint of another mixture up to a number. -/

noncomputable section
open scoped ComplexConjugate

namespace PhysProof.Antiparticles

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure FermiModes (ι K : Type*) [DecidableEq ι] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] where
  mode : ι → K →L[ℂ] K
  weight : ι → ℝ
  weight_le (k : ι) : weight k ≤ 1
  mode_star (j k : ι) : mode j * star (mode k) + star (mode k) * mode j =
    if j = k then (weight k : ℂ) • 1 else 0
  mode_mode (j k : ι) : mode j * mode k + mode k * mode j = 0

namespace FermiModes

variable {ι K : Type*} [DecidableEq ι] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] (M : FermiModes ι K)

def part (a : ι → ℂ) (s : Finset ι) : K →L[ℂ] K := ∑ k ∈ s, conj (a k) • M.mode k

theorem star_part (a : ι → ℂ) (s : Finset ι) :
    star (M.part a s) = ∑ k ∈ s, a k • star (M.mode k) := by
  rw [part, star_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [star_smul, RCLike.star_def, Complex.conj_conj]

theorem part_exchange (a : ι → ℂ) (s : Finset ι) :
    M.part a s * star (M.part a s) + star (M.part a s) * M.part a s =
      ((∑ k ∈ s, ‖a k‖ ^ 2 * M.weight k : ℝ) : ℂ) • 1 := by
  rw [star_part, part, Finset.sum_mul_sum, Finset.sum_mul_sum,
    Finset.sum_comm (f := fun k j => (a k • star (M.mode k)) * (conj (a j) • M.mode j)),
    ← Finset.sum_add_distrib, Complex.ofReal_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← Finset.sum_add_distrib, Finset.sum_eq_single j]
  · rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (a j), ← smul_add, M.mode_star,
      ite_eq_left rfl, smul_smul, Complex.conj_mul']
    push_cast
    rfl
  · intro k _ hk
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (a k), ← smul_add, M.mode_star,
      ite_eq_right (Ne.symm hk), smul_zero]
  · exact fun h => absurd hj h

theorem norm_part_apply_sq_le (a : ι → ℂ) (s : Finset ι) (x : K) :
    ‖M.part a s x‖ ^ 2 ≤ (∑ k ∈ s, ‖a k‖ ^ 2) * ‖x‖ ^ 2 := by
  have h := congrArg (fun A : K →L[ℂ] K => (inner ℂ x (A x)).re) (M.part_exchange a s)
  have e1 : inner ℂ x ((star (M.part a s) * M.part a s) x) = ((‖M.part a s x‖ ^ 2 : ℝ) : ℂ) := by
    change inner ℂ x ((M.part a s).adjoint (M.part a s x)) = _
    rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    norm_cast
  have e2 : inner ℂ x ((M.part a s * star (M.part a s)) x) =
      ((‖star (M.part a s) x‖ ^ 2 : ℝ) : ℂ) := by
    change inner ℂ x (M.part a s ((M.part a s).adjoint x)) = _
    rw [← ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K]
    norm_cast
  have e3 : inner ℂ x ((((∑ k ∈ s, ‖a k‖ ^ 2 * M.weight k : ℝ) : ℂ) • (1 : K →L[ℂ] K)) x) =
      (((∑ k ∈ s, ‖a k‖ ^ 2 * M.weight k) * ‖x‖ ^ 2 : ℝ) : ℂ) := by
    change inner ℂ x (((∑ k ∈ s, ‖a k‖ ^ 2 * M.weight k : ℝ) : ℂ) • x) = _
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.ofReal_mul, Complex.ofReal_pow]
    rfl
  have h1 : (inner ℂ x ((M.part a s * star (M.part a s)) x) +
      inner ℂ x ((star (M.part a s) * M.part a s) x)).re =
        (inner ℂ x ((((∑ k ∈ s, ‖a k‖ ^ 2 * M.weight k : ℝ) : ℂ) • (1 : K →L[ℂ] K)) x)).re := by
    rw [← inner_add_right]
    exact h
  rw [e1, e2, e3, ← Complex.ofReal_add, Complex.ofReal_re, Complex.ofReal_re] at h1
  have h2 : ∑ k ∈ s, ‖a k‖ ^ 2 * M.weight k ≤ ∑ k ∈ s, ‖a k‖ ^ 2 :=
    Finset.sum_le_sum fun k _ => mul_le_of_le_one_right (sq_nonneg _) (M.weight_le k)
  nlinarith [sq_nonneg ‖star (M.part a s) x‖, mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖x‖)]

theorem norm_part_sq_le (a : ι → ℂ) (s : Finset ι) :
    ‖M.part a s‖ ^ 2 ≤ ∑ k ∈ s, ‖a k‖ ^ 2 := by
  have h0 : 0 ≤ ∑ k ∈ s, ‖a k‖ ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  refine (Real.le_sqrt (norm_nonneg _) h0).mp ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt h0]
  exact M.norm_part_apply_sq_le a s x

def smear (a : ι → ℂ) : K →L[ℂ] K := ∑' k, conj (a k) • M.mode k

theorem hasSum_smear {a : ι → ℂ} (ha : Summable fun k => ‖a k‖ ^ 2) :
    HasSum (fun k => conj (a k) • M.mode k) (M.smear a) := by
  refine Summable.hasSum (summable_iff_vanishing_norm.mpr fun ε hε => ?_)
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp ha (ε ^ 2) (by positivity)
  refine ⟨s, fun t ht => lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
  exact (M.norm_part_sq_le a t).trans_lt ((le_abs_self _).trans_lt (hs t ht))

theorem hasSum_star_smear {a : ι → ℂ} (ha : Summable fun k => ‖a k‖ ^ 2) :
    HasSum (fun k => a k • star (M.mode k)) (star (M.smear a)) := by
  convert (M.hasSum_smear ha).star using 2 with k
  rw [star_smul, RCLike.star_def, Complex.conj_conj]

theorem smear_mode {a : ι → ℂ} (ha : Summable fun k => ‖a k‖ ^ 2) (k : ι) :
    M.smear a * M.mode k + M.mode k * M.smear a = 0 := by
  have h := ((M.hasSum_smear ha).mul_right (M.mode k)).add
    ((M.hasSum_smear ha).mul_left (M.mode k))
  refine h.unique ?_
  convert hasSum_zero using 2 with j
  rw [smul_mul_assoc, mul_smul_comm, ← smul_add, M.mode_mode, smul_zero]

theorem smear_star_mode {a : ι → ℂ} (ha : Summable fun k => ‖a k‖ ^ 2) (k : ι) :
    M.smear a * star (M.mode k) + star (M.mode k) * M.smear a =
      (conj (a k) * M.weight k) • 1 := by
  have h := ((M.hasSum_smear ha).mul_right (star (M.mode k))).add
    ((M.hasSum_smear ha).mul_left (star (M.mode k)))
  refine h.unique ?_
  convert hasSum_ite_eq k ((conj (a k) * M.weight k) • (1 : K →L[ℂ] K)) using 2 with j
  rw [smul_mul_assoc, mul_smul_comm, ← smul_add, M.mode_star]
  by_cases hj : j = k
  · rw [ite_eq_left hj, ite_eq_left hj, hj, smul_smul]
  · rw [ite_eq_right hj, ite_eq_right hj, smul_zero]

theorem smear_smear {a b : ι → ℂ} (ha : Summable fun k => ‖a k‖ ^ 2)
    (hb : Summable fun k => ‖b k‖ ^ 2) :
    M.smear a * M.smear b + M.smear b * M.smear a = 0 := by
  have h := ((M.hasSum_smear hb).mul_left (M.smear a)).add
    ((M.hasSum_smear hb).mul_right (M.smear a))
  refine h.unique ?_
  convert hasSum_zero using 2 with j
  rw [smul_mul_assoc, mul_smul_comm, ← smul_add, M.smear_mode ha, smul_zero]

theorem smear_star_smear {a b : ι → ℂ} (ha : Summable fun k => ‖a k‖ ^ 2)
    (hb : Summable fun k => ‖b k‖ ^ 2) {z : ℂ}
    (hz : HasSum (fun k => conj (a k) * b k * M.weight k) z) :
    M.smear a * star (M.smear b) + star (M.smear b) * M.smear a = z • 1 := by
  have h := ((M.hasSum_star_smear hb).mul_left (M.smear a)).add
    ((M.hasSum_star_smear hb).mul_right (M.smear a))
  refine h.unique ?_
  convert hz.smul_const (1 : K →L[ℂ] K) using 2 with j
  rw [smul_mul_assoc, mul_smul_comm, ← smul_add, M.smear_star_mode ha, smul_smul]
  congr 1
  ring

theorem smear_scale (c : ℂ) (a : ι → ℂ) (ha : Summable fun k => ‖a k‖ ^ 2) :
    M.smear (fun k => c * a k) = conj c • M.smear a := by
  refine HasSum.tsum_eq ?_
  convert (M.hasSum_smear ha).const_smul (conj c) using 2 with k
  rw [map_mul, smul_smul]

theorem turn_smear {U V : K →L[ℂ] K} {c : ι → ℂ}
    (h : ∀ k, U * M.mode k * V = conj (c k) • M.mode k) {a : ι → ℂ}
    (ha : Summable fun k => ‖a k‖ ^ 2) :
    U * M.smear a * V = M.smear fun k => c k * a k := by
  refine (HasSum.tsum_eq ?_).symm
  convert ((M.hasSum_smear ha).mul_left U).mul_right V using 2 with k
  rw [mul_smul_comm, smul_mul_assoc, h, smul_smul, map_mul, mul_comm]

end FermiModes

assert_pure_kernel FermiModes.norm_part_sq_le
assert_pure_kernel FermiModes.smear_smear
assert_pure_kernel FermiModes.smear_star_smear
assert_pure_kernel FermiModes.turn_smear

end PhysProof.Antiparticles
