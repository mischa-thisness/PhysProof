import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic
import PhysProof.Util.AssertPureKernel

/-! GHZ fidelity — Schmidt and mixture witness — A finite Schmidt expansion is supplied, rather than a Schmidt-decomposition existence theorem. -/

set_option linter.style.longLine false

open scoped BigOperators TensorProduct

namespace PhysProof.GHZFidelityWitness

variable {ι E F H : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

noncomputable def pureFidelity (target state : H) : ℝ := ‖inner ℂ target state‖ ^ 2

noncomputable def schmidtState (s : ι → ℂ) (a : ι → E) (b : ι → F) : E ⊗[ℂ] F :=
  ∑ i, s i • (a i ⊗ₜ[ℂ] b i)

theorem schmidt_amplitude_bound (s a b : ι → ℂ) (ceiling : ℝ)
    (hc : 0 ≤ ceiling) (hs : ∀ i, ‖s i‖ ^ 2 ≤ ceiling)
    (ha : ∑ i, ‖a i‖ ^ 2 ≤ 1) (hb : ∑ i, ‖b i‖ ^ 2 ≤ 1) :
    ‖∑ i, star (s i) * a i * b i‖ ^ 2 ≤ ceiling := by
  have ht : ‖∑ i, star (s i) * a i * b i‖ ≤ ∑ i, (‖s i‖ * ‖a i‖) * ‖b i‖ := by
    simpa only [norm_mul, norm_star] using
      (norm_sum_le (Finset.univ : Finset ι) (fun i => star (s i) * a i * b i))
  have hsa : ∑ i, (‖s i‖ * ‖a i‖) ^ 2 ≤ ceiling := by
    calc
      _ = ∑ i, ‖s i‖ ^ 2 * ‖a i‖ ^ 2 := by simp only [mul_pow]
      _ ≤ ∑ i, ceiling * ‖a i‖ ^ 2 :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hs i) (sq_nonneg _))
      _ = ceiling * ∑ i, ‖a i‖ ^ 2 := by rw [Finset.mul_sum]
      _ ≤ ceiling * 1 := mul_le_mul_of_nonneg_left ha hc
      _ = ceiling := mul_one _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun i => ‖s i‖ * ‖a i‖) (fun i => ‖b i‖)
  have hprod : (∑ i, (‖s i‖ * ‖a i‖) ^ 2) * (∑ i, ‖b i‖ ^ 2) ≤ ceiling := by
    calc
      _ ≤ ceiling * 1 := mul_le_mul hsa hb (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hc
      _ = ceiling := mul_one _
  exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans (hcs.trans hprod)

theorem schmidt_product_inner (s : ι → ℂ) (a : ι → E) (b : ι → F) (x : E) (y : F) :
    inner ℂ (schmidtState s a b) (x ⊗ₜ[ℂ] y) =
      ∑ i, star (s i) * inner ℂ (a i) x * inner ℂ (b i) y := by
  simp [schmidtState, sum_inner, inner_smul_left, mul_assoc]

theorem schmidt_product_fidelity_le (s : ι → ℂ) (a : ι → E) (b : ι → F)
    (ha : Orthonormal ℂ a) (hb : Orthonormal ℂ b)
    (x : E) (y : F) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (ceiling : ℝ) (hc : 0 ≤ ceiling) (hs : ∀ i, ‖s i‖ ^ 2 ≤ ceiling) :
    pureFidelity (schmidtState s a b) (x ⊗ₜ[ℂ] y) ≤ ceiling := by
  unfold pureFidelity
  rw [schmidt_product_inner]
  apply schmidt_amplitude_bound s (fun i => inner ℂ (a i) x) (fun i => inner ℂ (b i) y) ceiling hc hs
  · simpa [hx] using (ha.sum_inner_products_le x (s := Finset.univ))
  · simpa [hy] using (hb.sum_inner_products_le y (s := Finset.univ))

noncomputable def ensembleFidelity {J : Type*} [Fintype J]
    (target : H) (weight : J → ℝ) (state : J → H) : ℝ :=
  ∑ j, weight j * pureFidelity target (state j)

theorem finite_biseparable_fidelity_le
    {J : Type*} [Fintype J] (L R : J → Type*)
    [∀ j, NormedAddCommGroup (L j)] [∀ j, InnerProductSpace ℂ (L j)]
    [∀ j, NormedAddCommGroup (R j)] [∀ j, InnerProductSpace ℂ (R j)]
    (target : H) (weight : J → ℝ) (state : J → H)
    (cut : ∀ j, H →ₗᵢ[ℂ] (L j ⊗[ℂ] R j))
    (s : J → ι → ℂ) (a : ∀ j, ι → L j) (b : ∀ j, ι → R j)
    (x : ∀ j, L j) (y : ∀ j, R j)
    (hweight : ∀ j, 0 ≤ weight j) (hsum : ∑ j, weight j = 1)
    (ha : ∀ j, Orthonormal ℂ (a j)) (hb : ∀ j, Orthonormal ℂ (b j))
    (hx : ∀ j, ‖x j‖ = 1) (hy : ∀ j, ‖y j‖ = 1)
    (htarget : ∀ j, cut j target = schmidtState (s j) (a j) (b j))
    (hstate : ∀ j, cut j (state j) = x j ⊗ₜ[ℂ] y j)
    (ceiling : ℝ) (hc : 0 ≤ ceiling) (hs : ∀ j i, ‖s j i‖ ^ 2 ≤ ceiling) :
    ensembleFidelity target weight state ≤ ceiling := by
  have hcomponent : ∀ j, pureFidelity target (state j) ≤ ceiling := by
    intro j
    have hi := (cut j).inner_map_map target (state j)
    unfold pureFidelity
    rw [← hi, htarget, hstate]
    exact schmidt_product_fidelity_le (s j) (a j) (b j) (ha j) (hb j)
      (x j) (y j) (hx j) (hy j) ceiling hc (hs j)
  calc
    ensembleFidelity target weight state ≤ ∑ j, weight j * ceiling :=
      Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hcomponent j) (hweight j))
    _ = ceiling := by rw [← Finset.sum_mul, hsum, one_mul]

theorem orthonormal_sum_norm_sq (s : ι → ℂ) (a : ι → E) (ha : Orthonormal ℂ a) :
    ‖∑ i, s i • a i‖ ^ 2 = ∑ i, ‖s i‖ ^ 2 := by
  have hi : inner ℂ (∑ i, s i • a i) (∑ i, s i • a i) = ∑ i, star (s i) * s i := by
    simpa using ha.inner_sum s s Finset.univ
  rw [@norm_sq_eq_re_inner ℂ, hi]
  simp [map_sum, Complex.sq_norm, Complex.normSq_apply]

theorem schmidt_norm_sq (s : ι → ℂ) (a : ι → E) (b : ι → F)
    (ha : Orthonormal ℂ a) (hb : Orthonormal ℂ b) :
    ‖schmidtState s a b‖ ^ 2 = ∑ i, ‖s i‖ ^ 2 := by
  exact orthonormal_sum_norm_sq s _
    ((ha.tmul hb).comp (fun i => (i, i)) (by intro i j h; exact congrArg Prod.fst h))

theorem schmidt_basis_fidelity (s : ι → ℂ) (a : ι → E) (b : ι → F)
    (ha : Orthonormal ℂ a) (hb : Orthonormal ℂ b) (i : ι) :
    pureFidelity (schmidtState s a b) (a i ⊗ₜ[ℂ] b i) = ‖s i‖ ^ 2 := by
  classical
  unfold pureFidelity
  rw [schmidt_product_inner]
  simp [orthonormal_iff_ite.mp ha, orthonormal_iff_ite.mp hb]

noncomputable def halfAmplitude : ℂ := (Real.sqrt (1 / 2 : ℝ) : ℂ)

theorem norm_real_sqrt_sq {p : ℝ} (hp : 0 ≤ p) : ‖(Real.sqrt p : ℂ)‖ ^ 2 = p := by
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hp]

theorem halfAmplitude_norm_sq : ‖halfAmplitude‖ ^ 2 = (1 : ℝ) / 2 := by
  exact norm_real_sqrt_sq (by norm_num)

noncomputable def balancedTarget (a : Fin 2 → E) (b : Fin 2 → F) : E ⊗[ℂ] F :=
  schmidtState (fun _ => halfAmplitude) a b

theorem balancedTarget_norm (a : Fin 2 → E) (b : Fin 2 → F)
    (ha : Orthonormal ℂ a) (hb : Orthonormal ℂ b) : ‖balancedTarget a b‖ = 1 := by
  have hs : ‖balancedTarget a b‖ ^ 2 = 1 := by
    rw [balancedTarget, schmidt_norm_sq _ _ _ ha hb]
    norm_num [halfAmplitude_norm_sq]
  nlinarith [norm_nonneg (balancedTarget a b)]

theorem balanced_product_fidelity_le (a : Fin 2 → E) (b : Fin 2 → F)
    (ha : Orthonormal ℂ a) (hb : Orthonormal ℂ b)
    (x : E) (y : F) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    pureFidelity (balancedTarget a b) (x ⊗ₜ[ℂ] y) ≤ 1 / 2 := by
  exact schmidt_product_fidelity_le _ a b ha hb x y hx hy (1 / 2) (by norm_num)
    (fun _ => le_of_eq halfAmplitude_norm_sq)

theorem balanced_branch_mixture_saturates (a : Fin 2 → E) (b : Fin 2 → F)
    (ha : Orthonormal ℂ a) (hb : Orthonormal ℂ b) (p : ℝ) :
    ensembleFidelity (balancedTarget a b) ![p, 1 - p]
      (fun i : Fin 2 => a i ⊗ₜ[ℂ] b i) = 1 / 2 := by
  unfold ensembleFidelity balancedTarget
  simp only [schmidt_basis_fidelity _ _ _ ha hb, halfAmplitude_norm_sq]
  simp [Fin.sum_univ_two]
  ring

theorem balanced_target_not_product (a : Fin 2 → E) (b : Fin 2 → F)
    (ha : Orthonormal ℂ a) (hb : Orthonormal ℂ b) :
    pureFidelity (balancedTarget a b) (balancedTarget a b) = 1 ∧
    ¬ ∃ (x : E) (y : F), ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ balancedTarget a b = x ⊗ₜ[ℂ] y := by
  have hf : pureFidelity (balancedTarget a b) (balancedTarget a b) = 1 := by
    simp [pureFidelity, inner_self_eq_norm_sq_to_K, balancedTarget_norm a b ha hb]
  refine ⟨hf, ?_⟩
  rintro ⟨x, y, hx, hy, heq⟩
  have hbnd := balanced_product_fidelity_le a b ha hb x y hx hy
  rw [← heq, hf] at hbnd
  norm_num at hbnd

theorem unbalanced_product_control (a : Fin 2 → E) (b : Fin 2 → F)
    (ha : Orthonormal ℂ a) (hb : Orthonormal ℂ b) :
    let s : Fin 2 → ℂ := ![(Real.sqrt (3 / 4 : ℝ) : ℂ), (1 / 2 : ℂ)]
    ‖schmidtState s a b‖ = 1 ∧
    pureFidelity (schmidtState s a b) (a 0 ⊗ₜ[ℂ] b 0) = 3 / 4 := by
  dsimp only
  constructor
  · have hs : ‖schmidtState ![(Real.sqrt (3 / 4 : ℝ) : ℂ), (1 / 2 : ℂ)] a b‖ ^ 2 = 1 := by
      rw [schmidt_norm_sq _ _ _ ha hb, Fin.sum_univ_two]
      change ‖(Real.sqrt (3 / 4 : ℝ) : ℂ)‖ ^ 2 + ‖(1 / 2 : ℂ)‖ ^ 2 = 1
      rw [norm_real_sqrt_sq (by norm_num)]
      norm_num
    nlinarith [norm_nonneg (schmidtState ![(Real.sqrt (3 / 4 : ℝ) : ℂ), (1 / 2 : ℂ)] a b)]
  · rw [schmidt_basis_fidelity _ _ _ ha hb]
    exact norm_real_sqrt_sq (by norm_num)

theorem nonorthogonal_branch_control (a : Fin 2 → E) (b : Fin 2 → F)
    (ha : Orthonormal ℂ a) (hb : Orthonormal ℂ b) :
    let right : F := ∑ i : Fin 2, halfAmplitude • b i
    let target := schmidtState (fun _ : Fin 2 => halfAmplitude) (fun _ => a 0) b
    ‖a 0‖ = 1 ∧ ‖right‖ = 1 ∧ target = a 0 ⊗ₜ[ℂ] right ∧
      pureFidelity target (a 0 ⊗ₜ[ℂ] right) = 1 := by
  dsimp only
  have hn : ‖∑ i : Fin 2, halfAmplitude • b i‖ = 1 := by
    have hs : ‖∑ i : Fin 2, halfAmplitude • b i‖ ^ 2 = 1 := by
      rw [orthonormal_sum_norm_sq _ _ hb]
      norm_num [halfAmplitude_norm_sq]
    nlinarith [norm_nonneg (∑ i : Fin 2, halfAmplitude • b i)]
  have heq : schmidtState (fun _ : Fin 2 => halfAmplitude) (fun _ => a 0) b =
      a 0 ⊗ₜ[ℂ] (∑ i : Fin 2, halfAmplitude • b i) := by
    simp only [schmidtState, TensorProduct.tmul_sum, TensorProduct.tmul_smul]
  refine ⟨ha.norm_eq_one 0, hn, heq, ?_⟩
  rw [heq]
  unfold pureFidelity
  rw [inner_self_eq_norm_sq_to_K, TensorProduct.norm_tmul, ha.norm_eq_one, hn]
  norm_num

example :
    let a := EuclideanSpace.basisFun (Fin 2) ℂ
    ensembleFidelity (balancedTarget a a) (fun _ : Fin 2 => (1 : ℝ) / 2)
      (fun i : Fin 2 => a i ⊗ₜ[ℂ] a i) = 1 / 2 := by
  dsimp only
  convert balanced_branch_mixture_saturates (EuclideanSpace.basisFun (Fin 2) ℂ)
    (EuclideanSpace.basisFun (Fin 2) ℂ) (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal
    (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal (1 / 2) using 1
  congr 1
  funext i
  fin_cases i <;> norm_num

example : (∑ _i : Fin 2, (1 : ℝ) / 2) = 1 ∧ (0 : ℝ) ≤ 1 / 2 := by norm_num

example :
    let a := EuclideanSpace.basisFun (Fin 2) ℂ
    pureFidelity (balancedTarget a a) (balancedTarget a a) = 1 ∧
    ¬ ∃ (x y : EuclideanSpace ℂ (Fin 2)),
      ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ balancedTarget a a = x ⊗ₜ[ℂ] y := by
  exact balanced_target_not_product _ _ (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal
    (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal

assert_pure_kernel schmidt_amplitude_bound
assert_pure_kernel schmidt_product_inner
assert_pure_kernel schmidt_product_fidelity_le
assert_pure_kernel finite_biseparable_fidelity_le
assert_pure_kernel schmidt_norm_sq
assert_pure_kernel orthonormal_sum_norm_sq
assert_pure_kernel schmidt_basis_fidelity
assert_pure_kernel halfAmplitude_norm_sq
assert_pure_kernel balancedTarget_norm
assert_pure_kernel balanced_product_fidelity_le
assert_pure_kernel balanced_branch_mixture_saturates
assert_pure_kernel balanced_target_not_product
assert_pure_kernel unbalanced_product_control
assert_pure_kernel nonorthogonal_branch_control

end PhysProof.GHZFidelityWitness
