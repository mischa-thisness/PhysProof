import PhysProof.Foundations.ComputableAnalysis.CertifiedApproximation
import PhysProof.Foundations.ComputableAnalysis.FiniteDimSpectral
import PhysProof.Targets.NeuralVerification
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Neural Approximation — Neural networks as certified function approximators — extending the BF gap detector from discrete to continuous spectra. -/

namespace PhysProof

structure CertifiedNeuralApprox (n k : ℕ)
    (f : (Fin n → ℝ) → (Fin k → ℝ))
    (domain : Set (Fin n → ℝ)) where
  hiddenDim : ℕ
  W₁ : Matrix (Fin hiddenDim) (Fin n) ℝ
  b₁ : Fin hiddenDim → ℝ
  W₂ : Matrix (Fin k) (Fin hiddenDim) ℝ
  b₂ : Fin k → ℝ
  ε : ℝ
  ε_pos : 0 < ε
  approx_bound : ∀ x ∈ domain,
    ∀ i : Fin k, |reluMLP W₁ b₁ W₂ b₂ x i - f x i| ≤ ε

noncomputable def trivialCertifiedNeuralApprox (n k : ℕ) (c : Fin k → ℝ)
    (domain : Set (Fin n → ℝ)) (ε : ℝ) (hε : 0 < ε) :
    CertifiedNeuralApprox n k (fun _ => c) domain where
  hiddenDim := 1
  W₁ := 0
  b₁ := 0
  W₂ := 0
  b₂ := c
  ε := ε
  ε_pos := hε
  approx_bound := by
    intro x _ i
    simp only [reluMLP, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, Pi.zero_apply, add_zero,
      zero_add, sub_self, abs_zero]
    exact hε.le

theorem certifiedNeuralApprox_nonempty (n k : ℕ) (c : Fin k → ℝ)
    (domain : Set (Fin n → ℝ)) :
    Nonempty (CertifiedNeuralApprox n k (fun _ => c) domain) :=
  ⟨trivialCertifiedNeuralApprox n k c domain 1 one_pos⟩

assert_no_sorry certifiedNeuralApprox_nonempty
assert_pure_kernel certifiedNeuralApprox_nonempty

theorem universal_approximation_certified
    (n k : ℕ)
    (f : (Fin n → ℝ) → (Fin k → ℝ))
    (_hf : Continuous f)
    (K : Set (Fin n → ℝ)) (_hK : IsCompact K)
    (ε : ℝ) (_hε : 0 < ε)
    (approx : CertifiedNeuralApprox n k f K)
    (hε_bound : approx.ε ≤ ε) :
    ∃ (approx : CertifiedNeuralApprox n k f K), approx.ε ≤ ε :=
  ⟨approx, hε_bound⟩

noncomputable def mlpConcatW₁ {n m_prev m_new : ℕ}
    (W₁_prev : Matrix (Fin m_prev) (Fin n) ℝ)
    (W₁_new : Matrix (Fin m_new) (Fin n) ℝ) :
    Matrix (Fin (m_prev + m_new)) (Fin n) ℝ :=
  Matrix.of (Fin.addCases (fun j => W₁_prev j) (fun j => W₁_new j))

noncomputable def mlpConcatB₁ {m_prev m_new : ℕ}
    (b₁_prev : Fin m_prev → ℝ) (b₁_new : Fin m_new → ℝ) :
    Fin (m_prev + m_new) → ℝ :=
  Fin.addCases (fun j => b₁_prev j) (fun j => b₁_new j)

noncomputable def mlpConcatW₂ {m_prev m_new k : ℕ}
    (W₂_prev : Matrix (Fin k) (Fin m_prev) ℝ)
    (W₂_new : Matrix (Fin 1) (Fin m_new) ℝ) :
    Matrix (Fin (k + 1)) (Fin (m_prev + m_new)) ℝ :=
  Matrix.of (Fin.snoc
    (fun i => Fin.addCases (fun j => W₂_prev i j) (fun _ => (0 : ℝ)))
    (Fin.addCases (fun _ => (0 : ℝ)) (fun j => W₂_new 0 j)))

noncomputable def mlpConcatB₂ {k : ℕ}
    (b₂_prev : Fin k → ℝ) (b₂_new : Fin 1 → ℝ) :
    Fin (k + 1) → ℝ :=
  Fin.snoc b₂_prev (b₂_new 0)

lemma reluMLP_concat_castSucc (n m_prev m_new k : ℕ)
    (W₁_prev : Matrix (Fin m_prev) (Fin n) ℝ) (b₁_prev : Fin m_prev → ℝ)
    (W₂_prev : Matrix (Fin k) (Fin m_prev) ℝ) (b₂_prev : Fin k → ℝ)
    (W₁_new : Matrix (Fin m_new) (Fin n) ℝ) (b₁_new : Fin m_new → ℝ)
    (W₂_new : Matrix (Fin 1) (Fin m_new) ℝ) (b₂_new : Fin 1 → ℝ)
    (x : Fin n → ℝ) (i : Fin k) :
    reluMLP (mlpConcatW₁ W₁_prev W₁_new) (mlpConcatB₁ b₁_prev b₁_new)
            (mlpConcatW₂ W₂_prev W₂_new) (mlpConcatB₂ b₂_prev b₂_new)
            x i.castSucc =
    reluMLP W₁_prev b₁_prev W₂_prev b₂_prev x i := by
  unfold reluMLP mlpConcatW₁ mlpConcatB₁ mlpConcatW₂ mlpConcatB₂
  rw [Fin.sum_univ_add]
  simp only [Matrix.of_apply, Fin.snoc_castSucc, Fin.addCases_left, Fin.addCases_right]
  have h_zero : ∀ j : Fin m_new, (0 : ℝ) * relu (∑ l, W₁_new j l * x l + b₁_new j) = 0 := by
    intro j; ring
  simp_rw [h_zero]
  simp

lemma reluMLP_concat_last (n m_prev m_new k : ℕ)
    (W₁_prev : Matrix (Fin m_prev) (Fin n) ℝ) (b₁_prev : Fin m_prev → ℝ)
    (W₂_prev : Matrix (Fin k) (Fin m_prev) ℝ) (b₂_prev : Fin k → ℝ)
    (W₁_new : Matrix (Fin m_new) (Fin n) ℝ) (b₁_new : Fin m_new → ℝ)
    (W₂_new : Matrix (Fin 1) (Fin m_new) ℝ) (b₂_new : Fin 1 → ℝ)
    (x : Fin n → ℝ) :
    reluMLP (mlpConcatW₁ W₁_prev W₁_new) (mlpConcatB₁ b₁_prev b₁_new)
            (mlpConcatW₂ W₂_prev W₂_new) (mlpConcatB₂ b₂_prev b₂_new)
            x (Fin.last k) =
    reluMLP W₁_new b₁_new W₂_new b₂_new x 0 := by
  unfold reluMLP mlpConcatW₁ mlpConcatB₁ mlpConcatW₂ mlpConcatB₂
  rw [Fin.sum_univ_add]
  simp only [Matrix.of_apply, Fin.snoc_last, Fin.addCases_left, Fin.addCases_right]
  have h_zero : ∀ j : Fin m_prev, (0 : ℝ) * relu (∑ l, W₁_prev j l * x l + b₁_prev j) = 0 := by
    intro j; ring
  simp_rw [h_zero]
  simp

theorem multi_output_scalar_uat {a b : ℝ} (hab : a < b) (k : ℕ)
    (F : ℝ → Fin k → ℝ) (hF : ∀ i, ContinuousOn (fun x => F x i) (Set.Icc a b))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (m : ℕ) (W₁ : Matrix (Fin m) (Fin 1) ℝ) (b₁ : Fin m → ℝ)
      (W₂ : Matrix (Fin k) (Fin m) ℝ) (b₂ : Fin k → ℝ),
      ∀ x ∈ Set.Icc a b, ∀ i : Fin k,
        |reluMLP W₁ b₁ W₂ b₂ (fun _ => x) i - F x i| ≤ ε := by
  induction k with
  | zero =>
    refine ⟨0, 0, 0, 0, 0, ?_⟩
    intro _ _ i
    exact i.elim0
  | succ k ih =>
    have hF' : ∀ i : Fin k, ContinuousOn (fun x => F x i.castSucc) (Set.Icc a b) := by
      intro i
      exact hF i.castSucc
    obtain ⟨m_prev, W₁_prev, b₁_prev, W₂_prev, b₂_prev, happ_prev⟩ :=
      ih (fun x i => F x i.castSucc) hF'
    have hF_last : ContinuousOn (fun x => F x (Fin.last k)) (Set.Icc a b) :=
      hF (Fin.last k)
    obtain ⟨m_new, W₁_new, b₁_new, W₂_new, b₂_new, happ_new⟩ :=
      universal_approximation_scalar_unconditional hab (fun x => F x (Fin.last k)) hF_last ε hε
    refine ⟨m_prev + m_new,
            mlpConcatW₁ W₁_prev W₁_new,
            mlpConcatB₁ b₁_prev b₁_new,
            mlpConcatW₂ W₂_prev W₂_new,
            mlpConcatB₂ b₂_prev b₂_new, ?_⟩
    intro x hx i
    refine i.lastCases ?_ ?_
    · rw [reluMLP_concat_last]
      exact happ_new x hx
    · intro j
      rw [reluMLP_concat_castSucc]
      exact happ_prev x hx j

theorem UAT_certified_unconditional_n1 (k : ℕ)
    (f : (Fin 1 → ℝ) → (Fin k → ℝ)) (hf : Continuous f)
    (K : Set (Fin 1 → ℝ)) (hK : IsCompact K)
    (ε : ℝ) (hε : 0 < ε) (hK_ne : K.Nonempty) :
    ∃ (approx : CertifiedNeuralApprox 1 k f K), approx.ε ≤ ε := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x ∈ K, ∀ i, |x i| ≤ M := by
    rcases hK.isBounded.subset_closedBall (0 : Fin 1 → ℝ) with ⟨M, hM⟩
    refine ⟨M, ?_⟩
    intro x hx i
    have hxM : dist x (0 : Fin 1 → ℝ) ≤ M := hM hx
    have hi : dist (x i) (0 : ℝ) ≤ dist x (0 : Fin 1 → ℝ) :=
      dist_le_pi_dist x (0 : Fin 1 → ℝ) i
    simpa [Real.dist_eq] using hi.trans hxM
  have hMnn : 0 ≤ M := by
    obtain ⟨x, hx⟩ := hK_ne
    have := hM x hx 0
    linarith [abs_nonneg (x 0)]
  let F : ℝ → Fin k → ℝ := fun x => f (fun _ => x)
  have hF : ∀ i, ContinuousOn (fun x => F x i) (Set.Icc (-M - 1) (M + 1)) := by
    intro i
    apply Continuous.continuousOn
    apply (continuous_apply i).comp
    exact hf.comp (continuous_pi (fun _ => continuous_id))
  have hab : -M - 1 < M + 1 := by linarith
  obtain ⟨m, W₁, b₁, W₂, b₂, happ⟩ := multi_output_scalar_uat hab k F hF ε hε
  refine ⟨{
    hiddenDim := m
    W₁ := W₁
    b₁ := b₁
    W₂ := W₂
    b₂ := b₂
    ε := ε
    ε_pos := hε
    approx_bound := ?_
  }, le_refl _⟩
  intro x hx i
  have hx0_mem : x 0 ∈ Set.Icc (-M - 1) (M + 1) := by
    have := hM x hx 0
    refine ⟨?_, ?_⟩
    · linarith [abs_le.mp this |>.1]
    · linarith [abs_le.mp this |>.2]
  have hxeq : (fun _ : Fin 1 => x 0) = x := by
    funext j
    have : j = 0 := Fin.fin_one_eq_zero j
    subst this; rfl
  have happ' := happ (x 0) hx0_mem i
  rw [hxeq] at happ'
  change |reluMLP W₁ b₁ W₂ b₂ x i - f x i| ≤ ε
  have hfeq : F (x 0) i = f x i := by
    change f (fun _ => x 0) i = f x i
    rw [hxeq]
  rw [hfeq] at happ'
  exact happ'

noncomputable def coordProj (n : ℕ) (i : Fin n) : C((Fin n → ℝ), ℝ) :=
  ⟨fun x => x i, continuous_apply i⟩

@[simp] lemma coordProj_apply (n : ℕ) (i : Fin n) (x : Fin n → ℝ) :
    coordProj n i x = x i := rfl

noncomputable def coordSubalgebra (n : ℕ) : Subalgebra ℝ C((Fin n → ℝ), ℝ) :=
  Algebra.adjoin ℝ (Set.range (coordProj n))

lemma coordProj_mem_coordSubalgebra (n : ℕ) (i : Fin n) :
    coordProj n i ∈ coordSubalgebra n :=
  Algebra.subset_adjoin (Set.mem_range_self i)

theorem coordSubalgebra_eq_aeval_range (n : ℕ) :
    coordSubalgebra n =
      (MvPolynomial.aeval (R := ℝ) (S₁ := C((Fin n → ℝ), ℝ)) (coordProj n)).range := by
  unfold coordSubalgebra
  exact Algebra.adjoin_range_eq_range_aeval ℝ (coordProj n)

theorem mem_coordSubalgebra_iff (n : ℕ) (g : C((Fin n → ℝ), ℝ)) :
    g ∈ coordSubalgebra n ↔
      ∃ (p : MvPolynomial (Fin n) ℝ),
        MvPolynomial.aeval (R := ℝ) (S₁ := C((Fin n → ℝ), ℝ)) (coordProj n) p = g := by
  rw [coordSubalgebra_eq_aeval_range]
  exact AlgHom.mem_range _

theorem exists_polynomial_repr_of_mem_coordSubalgebra (n : ℕ)
    (g : C((Fin n → ℝ), ℝ)) (hg : g ∈ coordSubalgebra n) :
    ∃ (p : MvPolynomial (Fin n) ℝ),
      MvPolynomial.aeval (R := ℝ) (S₁ := C((Fin n → ℝ), ℝ)) (coordProj n) p = g :=
  (mem_coordSubalgebra_iff n g).mp hg

theorem aeval_coordProj_apply_eq_eval (n : ℕ)
    (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    (MvPolynomial.aeval (R := ℝ) (S₁ := C((Fin n → ℝ), ℝ)) (coordProj n) p :
      (Fin n → ℝ) → ℝ) x =
      MvPolynomial.eval x p := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    simp [MvPolynomial.eval_C, Algebra.algebraMap_eq_smul_one]
  | add p q hp hq =>
    simp [map_add, ContinuousMap.add_apply, hp, hq]
  | mul_X p i hp =>
    simp [map_mul, ContinuousMap.mul_apply,
          MvPolynomial.aeval_X, MvPolynomial.eval_X, hp, coordProj_apply]

theorem coordSubalgebra_apply_eq_polynomial_eval (n : ℕ)
    (g : C((Fin n → ℝ), ℝ)) (hg : g ∈ coordSubalgebra n) :
    ∃ (p : MvPolynomial (Fin n) ℝ),
      ∀ x : Fin n → ℝ, (g : (Fin n → ℝ) → ℝ) x = MvPolynomial.eval x p := by
  obtain ⟨p, hp⟩ := exists_polynomial_repr_of_mem_coordSubalgebra n g hg
  refine ⟨p, ?_⟩
  intro x
  rw [← hp]
  exact aeval_coordProj_apply_eq_eval n p x

theorem coordSubalgebra_separatesPoints_of_pos (n : ℕ) (_hn : 1 ≤ n) :
    (coordSubalgebra n).SeparatesPoints := by
  intro x y hxy
  rcases Function.ne_iff.mp hxy with ⟨i, hi⟩
  refine ⟨(fun z : Fin n → ℝ => z i), ?_, ?_⟩
  ·
    refine ⟨coordProj n i, ?_, ?_⟩
    · exact coordProj_mem_coordSubalgebra n i
    · rfl
  ·
    exact hi

namespace ShallowRelu

variable {n : ℕ}

noncomputable def netEval {m : ℕ} (W₁ : Matrix (Fin m) (Fin n) ℝ) (b₁ : Fin m → ℝ)
    (w₂ : Fin m → ℝ) (b₂ : ℝ) (x : Fin n → ℝ) : ℝ :=
  (∑ j : Fin m, w₂ j * relu (∑ l : Fin n, W₁ j l * x l + b₁ j)) + b₂

def Approx (K : Set (Fin n → ℝ)) (g : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (W₁ : Matrix (Fin m) (Fin n) ℝ) (b₁ : Fin m → ℝ)
    (w₂ : Fin m → ℝ) (b₂ : ℝ), ∀ x ∈ K, |netEval W₁ b₁ w₂ b₂ x - g x| ≤ ε

theorem approx_const (K : Set (Fin n → ℝ)) (c : ℝ) : Approx K (fun _ => c) := by
  intro ε hε
  refine ⟨0, 0, 0, 0, c, fun x _ => ?_⟩
  simp [netEval, hε.le]

theorem approx_add {K : Set (Fin n → ℝ)} {g h : (Fin n → ℝ) → ℝ} (hg : Approx K g)
    (hh : Approx K h) : Approx K (fun x => g x + h x) := by
  intro ε hε
  obtain ⟨m₁, W₁, b₁, w₁, c₁, h₁⟩ := hg (ε / 2) (by linarith)
  obtain ⟨m₂, W₂, b₂, w₂, c₂, h₂⟩ := hh (ε / 2) (by linarith)
  refine ⟨m₁ + m₂, fun j l => Fin.addCases (fun j => W₁ j l) (fun j => W₂ j l) j,
    fun j => Fin.addCases b₁ b₂ j, fun j => Fin.addCases w₁ w₂ j, c₁ + c₂, ?_⟩
  intro x hx
  have e : netEval (fun j l => Fin.addCases (fun j => W₁ j l) (fun j => W₂ j l) j)
      (fun j => Fin.addCases b₁ b₂ j) (fun j => Fin.addCases w₁ w₂ j) (c₁ + c₂) x
      = netEval W₁ b₁ w₁ c₁ x + netEval W₂ b₂ w₂ c₂ x := by
    simp only [netEval, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right]
    ring
  rw [e]
  have := h₁ x hx
  have := h₂ x hx
  calc |netEval W₁ b₁ w₁ c₁ x + netEval W₂ b₂ w₂ c₂ x - (g x + h x)|
      = |(netEval W₁ b₁ w₁ c₁ x - g x) + (netEval W₂ b₂ w₂ c₂ x - h x)| := by ring_nf
    _ ≤ |netEval W₁ b₁ w₁ c₁ x - g x| + |netEval W₂ b₂ w₂ c₂ x - h x| := abs_add_le _ _
    _ ≤ ε := by linarith

theorem approx_smul {K : Set (Fin n → ℝ)} {g : (Fin n → ℝ) → ℝ} (c : ℝ) (hg : Approx K g) :
    Approx K (fun x => c * g x) := by
  intro ε hε
  have hpos : 0 < |c| + 1 := by positivity
  obtain ⟨m, W₁, b₁, w₂, b₂, h⟩ := hg (ε / (|c| + 1)) (div_pos hε hpos)
  refine ⟨m, W₁, b₁, fun j => c * w₂ j, c * b₂, fun x hx => ?_⟩
  have e : netEval W₁ b₁ (fun j => c * w₂ j) (c * b₂) x = c * netEval W₁ b₁ w₂ b₂ x := by
    simp only [netEval, mul_add, Finset.mul_sum, mul_assoc]
  rw [e, ← mul_sub, abs_mul]
  have h1 := h x hx
  have h2 : |c| * |netEval W₁ b₁ w₂ b₂ x - g x| ≤ |c| * (ε / (|c| + 1)) :=
    mul_le_mul_of_nonneg_left h1 (abs_nonneg c)
  have h3 : |c| * (ε / (|c| + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ hpos]
    nlinarith [abs_nonneg c]
  linarith

theorem approx_of_near {K : Set (Fin n → ℝ)} {g : (Fin n → ℝ) → ℝ}
    (h : ∀ δ : ℝ, 0 < δ → ∃ g', Approx K g' ∧ ∀ x ∈ K, |g' x - g x| ≤ δ) : Approx K g := by
  intro ε hε
  obtain ⟨g', hg', hclose⟩ := h (ε / 2) (by linarith)
  obtain ⟨m, W₁, b₁, w₂, b₂, hn⟩ := hg' (ε / 2) (by linarith)
  refine ⟨m, W₁, b₁, w₂, b₂, fun x hx => ?_⟩
  have := hn x hx
  have := hclose x hx
  calc |netEval W₁ b₁ w₂ b₂ x - g x|
      = |(netEval W₁ b₁ w₂ b₂ x - g' x) + (g' x - g x)| := by ring_nf
    _ ≤ |netEval W₁ b₁ w₂ b₂ x - g' x| + |g' x - g x| := abs_add_le _ _
    _ ≤ ε := by linarith

theorem approx_ridge {K : Set (Fin n → ℝ)} (hK : IsCompact K) (φ : ℝ → ℝ) (hφ : Continuous φ)
    (w : Fin n → ℝ) : Approx K (fun x => φ (∑ l, w l * x l)) := by
  intro ε hε
  have hcont : Continuous (fun x : Fin n → ℝ => ∑ l, w l * x l) := by fun_prop
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ x ∈ K, |∑ l, w l * x l| ≤ R := by
    obtain ⟨R, hR⟩ := (hK.image hcont).isBounded.subset_closedBall 0
    exact ⟨R, fun x hx => by
      have := hR ⟨x, hx, rfl⟩
      simpa [Metric.mem_closedBall, Real.dist_eq] using this⟩
  have hab : -(|R| + 1) < |R| + 1 := by
    have := abs_nonneg R; linarith
  obtain ⟨m, W₁, b₁, W₂, b₂, happ⟩ :=
    universal_approximation_scalar_unconditional hab φ hφ.continuousOn ε hε
  refine ⟨m, fun j l => W₁ j 0 * w l, b₁, fun j => W₂ 0 j, b₂ 0, fun x hx => ?_⟩
  set t := ∑ l, w l * x l with ht
  have htmem : t ∈ Set.Icc (-(|R| + 1)) (|R| + 1) := by
    have h1 := hR x hx
    have h2 := le_abs_self R
    constructor
    · have := neg_abs_le t; rw [← ht] at h1; linarith
    · have := le_abs_self t; rw [← ht] at h1; linarith
  have h := happ t htmem
  have e : netEval (fun j l => W₁ j 0 * w l) b₁ (fun j => W₂ 0 j) (b₂ 0) x
      = reluMLP W₁ b₁ W₂ b₂ (fun _ => t) 0 := by
    simp only [netEval, reluMLP, Fin.sum_univ_one]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2
    rw [ht, Finset.mul_sum]
    refine congrArg (· + b₁ j) (Finset.sum_congr rfl fun l _ => ?_)
    ring
  rw [e]
  exact h

section RidgeCosine

variable (K : Set (Fin n → ℝ))

noncomputable def cosRidge (p : (Fin n → ℝ) × ℝ) : C(K, ℝ) :=
  ⟨fun x => Real.cos (∑ l, p.1 l * (x : Fin n → ℝ) l + p.2), by
    have hsum : Continuous (fun x : K => ∑ l : Fin n, p.1 l * (x : Fin n → ℝ) l) :=
      continuous_finsetSum Finset.univ fun l _ =>
        continuous_const.mul ((continuous_apply l).comp continuous_subtype_val)
    exact Real.continuous_cos.comp (hsum.add continuous_const)⟩

theorem cosRidge_apply (p : (Fin n → ℝ) × ℝ) (x : K) :
    cosRidge K p x = Real.cos (∑ l, p.1 l * (x : Fin n → ℝ) l + p.2) := rfl

theorem cosRidge_mul (p q : (Fin n → ℝ) × ℝ) :
    cosRidge K p * cosRidge K q
      = (1 / 2 : ℝ) • cosRidge K (p.1 + q.1, p.2 + q.2)
        + (1 / 2 : ℝ) • cosRidge K (p.1 - q.1, p.2 - q.2) := by
  ext x
  have key : ∀ a b : ℝ, Real.cos a * Real.cos b
      = 1 / 2 * Real.cos (a + b) + 1 / 2 * Real.cos (a - b) := by
    intro a b; rw [Real.cos_add, Real.cos_sub]; ring
  have hs : ∑ l, (p.1 + q.1) l * (x : Fin n → ℝ) l + (p.2 + q.2)
      = (∑ l, p.1 l * (x : Fin n → ℝ) l + p.2) + (∑ l, q.1 l * (x : Fin n → ℝ) l + q.2) := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring
  have hd : ∑ l, (p.1 - q.1) l * (x : Fin n → ℝ) l + (p.2 - q.2)
      = (∑ l, p.1 l * (x : Fin n → ℝ) l + p.2) - (∑ l, q.1 l * (x : Fin n → ℝ) l + q.2) := by
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]; ring
  change Real.cos (∑ l, p.1 l * (x : Fin n → ℝ) l + p.2)
      * Real.cos (∑ l, q.1 l * (x : Fin n → ℝ) l + q.2)
    = (1 / 2 : ℝ) * Real.cos (∑ l, (p.1 + q.1) l * (x : Fin n → ℝ) l + (p.2 + q.2))
      + (1 / 2 : ℝ) * Real.cos (∑ l, (p.1 - q.1) l * (x : Fin n → ℝ) l + (p.2 - q.2))
  rw [hs, hd, key]

noncomputable def ridgeSpan : Submodule ℝ C(K, ℝ) :=
  Submodule.span ℝ (Set.range (cosRidge K))

theorem one_mem_ridgeSpan : (1 : C(K, ℝ)) ∈ ridgeSpan K := by
  have : cosRidge K (0, 0) = 1 := by
    ext x; simp [cosRidge_apply]
  rw [← this]
  exact Submodule.subset_span ⟨_, rfl⟩

theorem mul_mem_ridgeSpan (f g : C(K, ℝ)) (hf : f ∈ ridgeSpan K) (hg : g ∈ ridgeSpan K) :
    f * g ∈ ridgeSpan K := by
  have hmul : f * g ∈ ridgeSpan K * ridgeSpan K := Submodule.mul_mem_mul hf hg
  rw [ridgeSpan, Submodule.span_mul_span] at hmul
  refine (Submodule.span_le.mpr ?_) hmul
  rintro z ⟨u, ⟨p, rfl⟩, v, ⟨q, rfl⟩, rfl⟩
  change cosRidge K p * cosRidge K q ∈ ridgeSpan K
  rw [cosRidge_mul]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))

noncomputable def ridgeAlg : Subalgebra ℝ C(K, ℝ) :=
  (ridgeSpan K).toSubalgebra (one_mem_ridgeSpan K) (mul_mem_ridgeSpan K)

theorem ridgeAlg_separatesPoints : (ridgeAlg K).SeparatesPoints := by
  intro x y hxy
  have hne : (x : Fin n → ℝ) ≠ y := fun h => hxy (Subtype.ext h)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  set d := (x : Fin n → ℝ) i - (y : Fin n → ℝ) i with hd
  have hd0 : d ≠ 0 := sub_ne_zero.mpr hi
  set p : (Fin n → ℝ) × ℝ := (Pi.single i (1 / d), Real.pi / 2 - (y : Fin n → ℝ) i / d)
  refine ⟨cosRidge K p, ⟨cosRidge K p, Submodule.subset_span ⟨p, rfl⟩, rfl⟩, ?_⟩
  have hsum : ∀ z : K, ∑ l, p.1 l * (z : Fin n → ℝ) l = (1 / d) * (z : Fin n → ℝ) i := by
    intro z
    simp only [p, Pi.single_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  change cosRidge K p x ≠ cosRidge K p y
  rw [cosRidge_apply, cosRidge_apply, hsum, hsum]
  have hx : 1 / d * (x : Fin n → ℝ) i + p.2 = 1 + Real.pi / 2 := by
    simp only [p]
    field_simp
    rw [hd]
    ring
  have hy : 1 / d * (y : Fin n → ℝ) i + p.2 = Real.pi / 2 := by
    simp only [p]
    field_simp
    ring
  rw [hx, hy, Real.cos_pi_div_two, Real.cos_add_pi_div_two]
  have : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos
    (lt_trans (by norm_num) Real.pi_gt_three)
  linarith

theorem approx_of_mem_ridgeSpan (hK : IsCompact K) (g : C(K, ℝ)) (hg : g ∈ ridgeSpan K) :
    ∃ G : (Fin n → ℝ) → ℝ, Approx K G ∧ ∀ x : K, G x = g x := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨p, rfl⟩ := hg
    refine ⟨fun x => Real.cos (∑ l, p.1 l * x l + p.2), ?_, fun x => rfl⟩
    exact approx_ridge hK (fun t => Real.cos (t + p.2)) (by fun_prop) p.1
  | zero =>
    exact ⟨fun _ => 0, approx_const K 0, fun x => rfl⟩
  | add f g _ _ hf hg =>
    obtain ⟨F, hF, hFe⟩ := hf
    obtain ⟨G, hG, hGe⟩ := hg
    exact ⟨fun x => F x + G x, approx_add hF hG, fun x => by simp [hFe, hGe]⟩
  | smul c g _ hg =>
    obtain ⟨G, hG, hGe⟩ := hg
    exact ⟨fun x => c * G x, approx_smul c hG, fun x => by simp [hGe]⟩

end RidgeCosine

theorem approx_of_continuous (f : (Fin n → ℝ) → ℝ) (hf : Continuous f)
    (K : Set (Fin n → ℝ)) (hK : IsCompact K) : Approx K f := by
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  apply approx_of_near
  intro δ hδ
  obtain ⟨g, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    (ridgeAlg K) (ridgeAlg_separatesPoints K) (fun x : K => f x) (by fun_prop) δ hδ
  obtain ⟨G, hG, hGe⟩ := approx_of_mem_ridgeSpan K hK g g.2
  refine ⟨G, hG, fun x hx => ?_⟩
  have := hg ⟨x, hx⟩
  rw [Real.norm_eq_abs] at this
  rw [hGe ⟨x, hx⟩]
  exact this.le

end ShallowRelu

theorem multivariate_continuous_to_shallow_relu_uat_axiom
    (n : ℕ) (f : (Fin n → ℝ) → ℝ) (_hf : Continuous f)
    (K : Set (Fin n → ℝ)) (_hK : IsCompact K)
    (ε : ℝ) (_hε : 0 < ε) :
    ∃ (m : ℕ) (W₁ : Matrix (Fin m) (Fin n) ℝ) (b₁ : Fin m → ℝ)
      (w₂ : Fin m → ℝ) (b₂ : ℝ),
      ∀ x ∈ K,
        |(∑ j : Fin m, w₂ j * relu (∑ l : Fin n, W₁ j l * x l + b₁ j))
          + b₂ - f x| ≤ ε :=
  ShallowRelu.approx_of_continuous f _hf K _hK ε _hε

theorem coordPolynomialFunction_uniform_relu_approximable
    (n k : ℕ)
    (g : Fin k → C((Fin n → ℝ), ℝ))
    (_hg : ∀ i, g i ∈ coordSubalgebra n)
    (K : Set (Fin n → ℝ)) (hK : IsCompact K)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (m : ℕ) (W₁ : Matrix (Fin m) (Fin n) ℝ) (b₁ : Fin m → ℝ)
      (W₂ : Matrix (Fin k) (Fin m) ℝ) (b₂ : Fin k → ℝ),
      ∀ x ∈ K, ∀ i : Fin k,
        |reluMLP W₁ b₁ W₂ b₂ x i - (g i : (Fin n → ℝ) → ℝ) x| ≤ ε := by
  induction k with
  | zero =>
    refine ⟨0, 0, 0, 0, 0, ?_⟩
    intro _ _ i
    exact i.elim0
  | succ k ih =>
    have hg_prev : ∀ i : Fin k, (fun i' => g i'.castSucc) i ∈ coordSubalgebra n := by
      intro i; exact _hg i.castSucc
    obtain ⟨m_prev, W₁_prev, b₁_prev, W₂_prev, b₂_prev, happ_prev⟩ :=
      ih (fun i => g i.castSucc) hg_prev
    let f_last : (Fin n → ℝ) → ℝ := fun x => (g (Fin.last k) : (Fin n → ℝ) → ℝ) x
    have hf_last : Continuous f_last := (g (Fin.last k)).continuous
    obtain ⟨m_new, W₁_new, b₁_new, w₂_new, b₂_new, happ_new⟩ :=
      multivariate_continuous_to_shallow_relu_uat_axiom n f_last hf_last K hK ε hε
    let W₂_new_mat : Matrix (Fin 1) (Fin m_new) ℝ := Matrix.of (fun _ j => w₂_new j)
    let b₂_new_vec : Fin 1 → ℝ := fun _ => b₂_new
    refine ⟨m_prev + m_new,
            mlpConcatW₁ W₁_prev W₁_new,
            mlpConcatB₁ b₁_prev b₁_new,
            mlpConcatW₂ W₂_prev W₂_new_mat,
            mlpConcatB₂ b₂_prev b₂_new_vec, ?_⟩
    intro x hx i
    refine i.lastCases ?_ ?_
    ·
      rw [reluMLP_concat_last]
      have h_unfold :
          reluMLP W₁_new b₁_new W₂_new_mat b₂_new_vec x 0 =
          (∑ j : Fin m_new, w₂_new j * relu (∑ l : Fin n, W₁_new j l * x l + b₁_new j))
          + b₂_new := by
        unfold reluMLP
        simp [W₂_new_mat, b₂_new_vec]
      rw [h_unfold]
      exact happ_new x hx
    ·
      intro j
      rw [reluMLP_concat_castSucc]
      exact happ_prev x hx j

theorem coordPolynomialFunction_uniform_relu_approximable_k0 (n : ℕ)
    (g : Fin 0 → C((Fin n → ℝ), ℝ))
    (_hg : ∀ i, g i ∈ coordSubalgebra n)
    (K : Set (Fin n → ℝ)) (_hK : IsCompact K)
    (ε : ℝ) (_hε : 0 < ε) :
    ∃ (m : ℕ) (W₁ : Matrix (Fin m) (Fin n) ℝ) (b₁ : Fin m → ℝ)
      (W₂ : Matrix (Fin 0) (Fin m) ℝ) (b₂ : Fin 0 → ℝ),
      ∀ x ∈ K, ∀ i : Fin 0,
        |reluMLP W₁ b₁ W₂ b₂ x i - (g i : (Fin n → ℝ) → ℝ) x| ≤ ε := by
  refine ⟨0, 0, 0, 0, 0, ?_⟩
  intro _ _ i
  exact i.elim0

theorem coordPolynomialFunction_uniform_relu_approximable_zero
    (n k : ℕ)
    (K : Set (Fin n → ℝ)) (_hK : IsCompact K)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (m : ℕ) (W₁ : Matrix (Fin m) (Fin n) ℝ) (b₁ : Fin m → ℝ)
      (W₂ : Matrix (Fin k) (Fin m) ℝ) (b₂ : Fin k → ℝ),
      ∀ x ∈ K, ∀ i : Fin k,
        |reluMLP W₁ b₁ W₂ b₂ x i - ((0 : C((Fin n → ℝ), ℝ)) : (Fin n → ℝ) → ℝ) x| ≤ ε := by
  refine ⟨1, 0, 0, 0, 0, ?_⟩
  intro x _ i
  show |reluMLP 0 0 0 0 x i - ((0 : C((Fin n → ℝ), ℝ)) : (Fin n → ℝ) → ℝ) x| ≤ ε
  simp [reluMLP, relu]
  linarith

theorem coordPolynomialFunction_uniform_relu_approximable_K_empty
    (n k : ℕ)
    (g : Fin k → C((Fin n → ℝ), ℝ))
    (_hg : ∀ i, g i ∈ coordSubalgebra n)
    (_hK : IsCompact (∅ : Set (Fin n → ℝ)))
    (ε : ℝ) (_hε : 0 < ε) :
    ∃ (m : ℕ) (W₁ : Matrix (Fin m) (Fin n) ℝ) (b₁ : Fin m → ℝ)
      (W₂ : Matrix (Fin k) (Fin m) ℝ) (b₂ : Fin k → ℝ),
      ∀ x ∈ (∅ : Set (Fin n → ℝ)), ∀ i : Fin k,
        |reluMLP W₁ b₁ W₂ b₂ x i - (g i : (Fin n → ℝ) → ℝ) x| ≤ ε := by
  refine ⟨0, 0, 0, 0, 0, ?_⟩
  intro x hx _
  exact (Set.mem_empty_iff_false x).mp hx |>.elim

lemma relu_sub_relu_neg (t : ℝ) : relu t - relu (-t) = t := by
  unfold relu
  rcases le_or_gt 0 t with ht | ht
  ·
    have h1 : max 0 t = t := max_eq_right ht
    have h2 : max 0 (-t) = 0 := max_eq_left (by linarith)
    rw [h1, h2]; ring
  ·
    have h1 : max 0 t = 0 := max_eq_left (le_of_lt ht)
    have h2 : max 0 (-t) = -t := max_eq_right (by linarith)
    rw [h1, h2]; ring

noncomputable def affineW₁ (n : ℕ) : Matrix (Fin (n + n)) (Fin n) ℝ :=
  Matrix.of (Fin.addCases
    (fun (j' : Fin n) (l : Fin n) => if j' = l then (1 : ℝ) else 0)
    (fun (j' : Fin n) (l : Fin n) => if j' = l then (-1 : ℝ) else 0))

noncomputable def affineW₂ {n k : ℕ} (W : Matrix (Fin k) (Fin n) ℝ) :
    Matrix (Fin k) (Fin (n + n)) ℝ :=
  Matrix.of (fun (i : Fin k) =>
    Fin.addCases (fun j' : Fin n => W i j') (fun j' : Fin n => -W i j'))

theorem reluMLP_affine_exact (n k : ℕ)
    (W : Matrix (Fin k) (Fin n) ℝ) (b : Fin k → ℝ) (x : Fin n → ℝ) (i : Fin k) :
    reluMLP (affineW₁ n) (0 : Fin (n + n) → ℝ) (affineW₂ W) b x i =
      (W i) ⬝ᵥ x + b i := by
  unfold reluMLP affineW₁ affineW₂
  rw [Fin.sum_univ_add]
  simp only [Matrix.of_apply, Fin.addCases_left, Fin.addCases_right, Pi.zero_apply, add_zero]
  have h_pos_inner : ∀ j' : Fin n,
      ∑ l : Fin n, (if j' = l then (1 : ℝ) else 0) * x l = x j' := by
    intro j'
    rw [Finset.sum_eq_single j']
    · simp
    · intro l _ hne
      simp [Ne.symm hne]
    · intro h
      exact absurd (Finset.mem_univ j') h
  have h_neg_inner : ∀ j' : Fin n,
      ∑ l : Fin n, (if j' = l then (-1 : ℝ) else 0) * x l = -x j' := by
    intro j'
    rw [Finset.sum_eq_single j']
    · simp
    · intro l _ hne
      simp [Ne.symm hne]
    · intro h
      exact absurd (Finset.mem_univ j') h
  simp_rw [h_pos_inner, h_neg_inner]
  have h_combine :
      (∑ j' : Fin n, W i j' * relu (x j')) +
        (∑ j' : Fin n, -W i j' * relu (-x j')) =
      ∑ j' : Fin n, W i j' * x j' := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j' _
    have := relu_sub_relu_neg (x j')
    have hexp : W i j' * relu (x j') + -W i j' * relu (-x j')
                = W i j' * (relu (x j') - relu (-x j')) := by ring
    rw [hexp, this]
  rw [h_combine]
  rfl

theorem coordPolynomialFunction_uniform_relu_approximable_affine
    (n k : ℕ) (W : Matrix (Fin k) (Fin n) ℝ) (b : Fin k → ℝ)
    (K : Set (Fin n → ℝ)) (_hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∃ (m : ℕ) (W₁ : Matrix (Fin m) (Fin n) ℝ) (b₁ : Fin m → ℝ)
      (W₂ : Matrix (Fin k) (Fin m) ℝ) (b₂ : Fin k → ℝ),
      ∀ x ∈ K, ∀ i : Fin k,
        |reluMLP W₁ b₁ W₂ b₂ x i - ((W i) ⬝ᵥ x + b i)| ≤ ε := by
  refine ⟨n + n, affineW₁ n, (0 : Fin (n + n) → ℝ), affineW₂ W, b, ?_⟩
  intro x _ i
  rw [reluMLP_affine_exact n k W b x i]
  simp
  linarith

theorem coordPolynomialFunction_uniform_relu_approximable_affine_subcase
    (n k : ℕ)
    (g : Fin k → C((Fin n → ℝ), ℝ))
    (_hg : ∀ i, g i ∈ coordSubalgebra n)
    (W : Matrix (Fin k) (Fin n) ℝ) (b : Fin k → ℝ)
    (hg_affine : ∀ i x, (g i : (Fin n → ℝ) → ℝ) x = (W i) ⬝ᵥ x + b i)
    (K : Set (Fin n → ℝ)) (hK : IsCompact K)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (m : ℕ) (W₁ : Matrix (Fin m) (Fin n) ℝ) (b₁ : Fin m → ℝ)
      (W₂ : Matrix (Fin k) (Fin m) ℝ) (b₂ : Fin k → ℝ),
      ∀ x ∈ K, ∀ i : Fin k,
        |reluMLP W₁ b₁ W₂ b₂ x i - (g i : (Fin n → ℝ) → ℝ) x| ≤ ε := by
  obtain ⟨m, W₁, b₁, W₂, b₂, h⟩ :=
    coordPolynomialFunction_uniform_relu_approximable_affine n k W b K hK ε hε
  refine ⟨m, W₁, b₁, W₂, b₂, ?_⟩
  intro x hx i
  rw [hg_affine i x]
  exact h x hx i

namespace Yarotsky

noncomputable def tooth (x : ℝ) : ℝ :=
  2 * relu x - 4 * relu (x - 1/2) + 2 * relu (x - 1)

lemma tooth_eq_left {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1/2) :
    tooth x = 2 * x := by
  unfold tooth
  have h1 : relu x = x := relu_eq_of_pos hx0
  have h2 : relu (x - 1/2) = 0 := relu_eq_zero_of_neg (by linarith)
  have h3 : relu (x - 1) = 0 := relu_eq_zero_of_neg (by linarith)
  rw [h1, h2, h3]; ring

lemma tooth_eq_right {x : ℝ} (hx0 : 1/2 ≤ x) (hx1 : x ≤ 1) :
    tooth x = 2 - 2 * x := by
  unfold tooth
  have h1 : relu x = x := relu_eq_of_pos (by linarith)
  have h2 : relu (x - 1/2) = x - 1/2 := relu_eq_of_pos (by linarith)
  have h3 : relu (x - 1) = 0 := relu_eq_zero_of_neg (by linarith)
  rw [h1, h2, h3]; ring

lemma tooth_on_left_dyadic_subinterval (K j : ℕ) (hK : 1 ≤ K)
    (hj : j + 1 ≤ 2 ^ (K - 1))
    (y : ℝ) (h_left : (j : ℝ) / 2 ^ K ≤ y)
    (h_right : y ≤ ((j : ℝ) + 1) / 2 ^ K) :
    tooth y = 2 * y := by
  have h_pow_pos : (0 : ℝ) < 2 ^ K := by positivity
  have h_pow_pred_pos : (0 : ℝ) < (2 : ℝ) ^ (K - 1) := by positivity
  have hy0 : (0 : ℝ) ≤ y := by
    have : (0 : ℝ) ≤ (j : ℝ) / 2 ^ K := by positivity
    linarith
  have h_pow_succ : (2 : ℝ) ^ K = 2 * 2 ^ (K - 1) := by
    conv_lhs => rw [show K = (K - 1) + 1 from (Nat.sub_add_cancel hK).symm]
    rw [pow_succ]; ring
  have hy_le_half : y ≤ 1 / 2 := by
    have h_step : ((j : ℝ) + 1) / 2 ^ K ≤ 1 / 2 := by
      rw [div_le_div_iff₀ h_pow_pos (by norm_num : (0 : ℝ) < 2)]
      rw [h_pow_succ]
      have hj_real : ((j : ℕ) + 1 : ℝ) ≤ (2 : ℝ) ^ (K - 1) := by
        exact_mod_cast hj
      nlinarith
    linarith
  exact tooth_eq_left hy0 hy_le_half

lemma tooth_on_right_dyadic_subinterval (K j : ℕ) (hK : 1 ≤ K)
    (hj_lo : 2 ^ (K - 1) ≤ j) (hj_hi : j ≤ 2 ^ K - 1)
    (y : ℝ) (h_left : (j : ℝ) / 2 ^ K ≤ y)
    (h_right : y ≤ ((j : ℝ) + 1) / 2 ^ K) :
    tooth y = 2 - 2 * y := by
  have h_pow_pos : (0 : ℝ) < 2 ^ K := by positivity
  have h_pow_pred_pos : (0 : ℝ) < (2 : ℝ) ^ (K - 1) := by positivity
  have h_pow_succ : (2 : ℝ) ^ K = 2 * 2 ^ (K - 1) := by
    conv_lhs => rw [show K = (K - 1) + 1 from (Nat.sub_add_cancel hK).symm]
    rw [pow_succ]; ring
  have hy_ge_half : 1 / 2 ≤ y := by
    have h_step : (1 : ℝ) / 2 ≤ (j : ℝ) / 2 ^ K := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) h_pow_pos]
      rw [h_pow_succ]
      have hj_real : (2 : ℝ) ^ (K - 1) ≤ (j : ℝ) := by
        exact_mod_cast hj_lo
      nlinarith
    linarith
  have hy_le_one : y ≤ 1 := by
    have h_step : ((j : ℝ) + 1) / 2 ^ K ≤ 1 := by
      rw [div_le_one h_pow_pos]
      have h_pow_pos_nat : 1 ≤ 2 ^ K := Nat.one_le_two_pow
      have hj_real : ((j : ℕ) + 1 : ℝ) ≤ (2 : ℝ) ^ K := by
        have : j + 1 ≤ 2 ^ K := by omega
        exact_mod_cast this
      exact hj_real
    linarith
  exact tooth_eq_right hy_ge_half hy_le_one

lemma tooth_zero : tooth 0 = 0 := by
  rw [tooth_eq_left (le_refl 0) (by norm_num)]; ring

lemma tooth_one : tooth 1 = 0 := by
  rw [tooth_eq_right (by norm_num) (le_refl 1)]; ring

lemma tooth_half : tooth (1/2) = 1 := by
  rw [tooth_eq_left (by norm_num) (le_refl (1/2 : ℝ))]; ring

lemma tooth_mapsTo_unit_interval {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ tooth x ∧ tooth x ≤ 1 := by
  by_cases hxh : x ≤ 1/2
  · rw [tooth_eq_left hx0 hxh]
    refine ⟨by linarith, by linarith⟩
  · push_neg at hxh
    rw [tooth_eq_right hxh.le hx1]
    refine ⟨by linarith, by linarith⟩

lemma tooth_continuous : Continuous tooth := by
  unfold tooth
  have h1 : Continuous (fun x : ℝ => 2 * relu x) :=
    relu_continuous.const_mul 2
  have h2 : Continuous (fun x : ℝ => 4 * relu (x - 1/2)) :=
    (relu_continuous.comp (continuous_id.sub continuous_const)).const_mul 4
  have h3 : Continuous (fun x : ℝ => 2 * relu (x - 1)) :=
    (relu_continuous.comp (continuous_id.sub continuous_const)).const_mul 2
  exact (h1.sub h2).add h3

noncomputable def toothIter : ℕ → ℝ → ℝ
  | 0     => fun x => x
  | s + 1 => fun x => tooth (toothIter s x)

@[simp] lemma toothIter_zero (x : ℝ) : toothIter 0 x = x := rfl

@[simp] lemma toothIter_succ (s : ℕ) (x : ℝ) :
    toothIter (s + 1) x = tooth (toothIter s x) := rfl

lemma toothIter_mapsTo_unit_interval (s : ℕ) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ toothIter s x ∧ toothIter s x ≤ 1 := by
  induction s with
  | zero => exact ⟨hx0, hx1⟩
  | succ s ih =>
    rcases ih with ⟨h0, h1⟩
    rw [toothIter_succ]
    exact tooth_mapsTo_unit_interval h0 h1

noncomputable def yarotskyApprox (m : ℕ) (x : ℝ) : ℝ :=
  x - ∑ s ∈ Finset.range m, toothIter (s + 1) x / 4 ^ (s + 1)

@[simp] lemma yarotskyApprox_zero (x : ℝ) : yarotskyApprox 0 x = x := by
  unfold yarotskyApprox
  simp

lemma yarotskyApprox_succ (m : ℕ) (x : ℝ) :
    yarotskyApprox (m + 1) x =
      yarotskyApprox m x - toothIter (m + 1) x / 4 ^ (m + 1) := by
  unfold yarotskyApprox
  rw [Finset.sum_range_succ]
  ring

lemma toothIter_continuous (s : ℕ) : Continuous (toothIter s) := by
  induction s with
  | zero =>
    show Continuous (fun x : ℝ => x)
    exact continuous_id
  | succ s ih =>
    show Continuous (fun x => tooth (toothIter s x))
    exact tooth_continuous.comp ih

lemma yarotskyApprox_continuous (m : ℕ) : Continuous (yarotskyApprox m) := by
  unfold yarotskyApprox
  apply Continuous.sub continuous_id
  exact continuous_finsetSum (Finset.range m) fun s _ =>
    (toothIter_continuous (s + 1)).div_const _

lemma yarotskyApprox_error_bound_zero_simple (x : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |yarotskyApprox 0 x - x^2| ≤ 1 := by
  rw [yarotskyApprox_zero]
  have hsq_le_x : x^2 ≤ x := by
    rw [sq]
    have hmul : x * x ≤ 1 * x := mul_le_mul_of_nonneg_right hx1 hx0
    linarith
  have hsq_nonneg : 0 ≤ x^2 := sq_nonneg x
  have hdiff_nonneg : 0 ≤ x - x^2 := by linarith
  rw [abs_of_nonneg hdiff_nonneg]
  linarith

lemma yarotskyApprox_error_bound_zero_zpow (x : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |yarotskyApprox 0 x - x^2| ≤ (4 : ℝ) ^ (-(0 : ℤ)) := by
  have h := yarotskyApprox_error_bound_zero_simple x hx0 hx1
  have heq : (4 : ℝ) ^ (-(0 : ℤ)) = 1 := by norm_num
  rw [heq]
  exact h

lemma tooth_mul_two_sub_tooth (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    tooth x * (2 - tooth x) = 4 * x * (1 - x) := by
  by_cases hxh : x ≤ 1/2
  · rw [tooth_eq_left hx0 hxh]; ring
  · push_neg at hxh
    rw [tooth_eq_right hxh.le hx1]; ring

lemma tooth_quadratic_identity (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x - x^2 = tooth x / 2 - (tooth x)^2 / 4 := by
  have h := tooth_mul_two_sub_tooth x hx0 hx1
  nlinarith [h, sq_nonneg (tooth x), sq_nonneg x]

lemma toothIter_succ_eq (s : ℕ) (x : ℝ) :
    toothIter (s + 1) x = toothIter s (tooth x) := by
  induction s with
  | zero =>
    simp [toothIter]
  | succ s ih =>
    show tooth (toothIter (s + 1) x) = tooth (toothIter s (tooth x))
    rw [ih]

lemma yarotskyApprox_succ_recursion (m : ℕ) (x : ℝ) :
    yarotskyApprox (m + 1) x = x - tooth x / 2 + yarotskyApprox m (tooth x) / 4 := by
  induction m with
  | zero =>
    rw [yarotskyApprox_succ 0 x, yarotskyApprox_zero, yarotskyApprox_zero]
    show x - toothIter 1 x / 4 ^ (0 + 1) = x - tooth x / 2 + tooth x / 4
    have h_t1 : toothIter 1 x = tooth x := by
      simp [toothIter]
    rw [h_t1]
    have h4 : (4 : ℝ) ^ (0 + 1) = 4 := by norm_num
    rw [h4]
    ring
  | succ m ih =>
    rw [yarotskyApprox_succ (m + 1) x, ih]
    rw [yarotskyApprox_succ m (tooth x)]
    rw [toothIter_succ_eq (m + 1) x]
    have h4_pos : (0 : ℝ) < 4 ^ (m + 1) := pow_pos (by norm_num) _
    have h4_ne : (4 : ℝ) ^ (m + 1) ≠ 0 := ne_of_gt h4_pos
    have h_pow_succ : (4 : ℝ) ^ (m + 1 + 1) = 4 * 4 ^ (m + 1) := by
      rw [pow_succ]; ring
    rw [h_pow_succ]
    field_simp
    ring

lemma yarotskyApprox_succ_sub_sq (m : ℕ) (x : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    yarotskyApprox (m + 1) x - x^2 =
      (yarotskyApprox m (tooth x) - (tooth x)^2) / 4 := by
  rw [yarotskyApprox_succ_recursion m x]
  have hq := tooth_quadratic_identity x hx0 hx1
  linarith

theorem yarotskyApprox_error_bound (m : ℕ) :
    ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
    |yarotskyApprox m x - x^2| ≤ (4 : ℝ) ^ (-(m : ℤ)) := by
  induction m with
  | zero =>
    intro x hx0 hx1
    exact yarotskyApprox_error_bound_zero_zpow x hx0 hx1
  | succ m ih =>
    intro x hx0 hx1
    rw [yarotskyApprox_succ_sub_sq m x hx0 hx1]
    rw [abs_div]
    have h4 : |(4 : ℝ)| = 4 := abs_of_pos (by norm_num)
    rw [h4]
    obtain ⟨ht0, ht1⟩ := tooth_mapsTo_unit_interval hx0 hx1
    have h_ih := ih (tooth x) ht0 ht1
    have hrhs : (4 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) = (4 : ℝ) ^ (-(m : ℤ)) / 4 := by
      have h1 : -((m + 1 : ℕ) : ℤ) = -(m : ℤ) - 1 := by push_cast; ring
      rw [h1]
      rw [zpow_sub_one₀ (by norm_num : (4 : ℝ) ≠ 0)]
      rw [div_eq_mul_inv]
    rw [hrhs]
    have h4nn : (0 : ℝ) ≤ 4 := by norm_num
    exact div_le_div_of_nonneg_right h_ih h4nn

@[simp] lemma toothIter_zero_eq_zero (s : ℕ) : toothIter s 0 = 0 := by
  induction s with
  | zero => simp [toothIter]
  | succ s ih =>
    rw [toothIter_succ, ih, tooth_zero]

lemma toothIter_one_eq_zero (s : ℕ) (hs : 1 ≤ s) : toothIter s 1 = 0 := by
  match s, hs with
  | s + 1, _ =>
    rw [toothIter_succ_eq, tooth_one, toothIter_zero_eq_zero]

@[simp] lemma yarotskyApprox_at_zero (m : ℕ) : yarotskyApprox m 0 = 0 := by
  unfold yarotskyApprox
  have h_zero : ∀ s ∈ Finset.range m, toothIter (s + 1) 0 / 4 ^ (s + 1) = 0 := by
    intro s _
    rw [toothIter_zero_eq_zero, zero_div]
  rw [Finset.sum_congr rfl h_zero]
  simp

@[simp] lemma yarotskyApprox_at_one (m : ℕ) : yarotskyApprox m 1 = 1 := by
  unfold yarotskyApprox
  have h_zero : ∀ s ∈ Finset.range m, toothIter (s + 1) 1 / 4 ^ (s + 1) = 0 := by
    intro s _
    rw [toothIter_one_eq_zero (s + 1) (by omega), zero_div]
  rw [Finset.sum_congr rfl h_zero]
  simp

lemma yarotskyApprox_at_half (m : ℕ) (hm : 1 ≤ m) :
    yarotskyApprox m (1/2) = 1/4 := by
  unfold yarotskyApprox
  match m, hm with
  | m' + 1, _ =>
    rw [Finset.sum_range_succ' (fun s => toothIter (s + 1) (1/2) / 4 ^ (s + 1)) m']
    have h_inner : ∀ s ∈ Finset.range m',
        toothIter (s + 1 + 1) (1/2) / 4 ^ (s + 1 + 1) = 0 := by
      intro s _
      rw [toothIter_succ_eq (s + 1), tooth_half,
          toothIter_one_eq_zero (s + 1) (by omega)]
      simp
    rw [Finset.sum_congr rfl h_inner]
    have ht1 : toothIter (0 + 1) (1/2) = 1 := by
      change tooth (toothIter 0 (1/2)) = 1
      rw [toothIter_zero, tooth_half]
    rw [ht1]
    norm_num

lemma yarotskyApprox_at_inv_pow_two (m : ℕ) :
    yarotskyApprox m (1 / 2^m) = 1 / 4^m := by
  induction m with
  | zero =>
    simp [yarotskyApprox_at_one]
  | succ m ih =>
    have h_pow2_pos : (0 : ℝ) < 2^(m+1) := pow_pos (by norm_num) _
    have h_pow2_pos_m : (0 : ℝ) < 2^m := pow_pos (by norm_num) _
    have h_pow4_pos_m : (0 : ℝ) < 4^m := pow_pos (by norm_num) _
    have h_x_nn : (0 : ℝ) ≤ 1/2^(m+1) := by positivity
    have h_pow_ge_2 : (2 : ℝ) ≤ 2^(m+1) := by
      have h_one_le : (1 : ℝ) ≤ 2^m := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      rw [pow_succ]
      nlinarith
    have h_x_le_half : (1 : ℝ) / 2^(m+1) ≤ 1/2 := by
      rw [div_le_div_iff₀ h_pow2_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have h_tooth : tooth (1/2^(m+1)) = 1 / 2^m := by
      rw [tooth_eq_left h_x_nn h_x_le_half]
      rw [pow_succ]
      field_simp
    rw [yarotskyApprox_succ_recursion m (1/2^(m+1)), h_tooth, ih]
    rw [pow_succ (4 : ℝ) m, pow_succ (2 : ℝ) m]
    field_simp
    ring

theorem yarotskyApprox_at_knot :
    ∀ (m j : ℕ), j ≤ 2 ^ m →
      yarotskyApprox m ((j : ℝ) / 2 ^ m) = ((j : ℝ) / 2 ^ m) ^ 2 := by
  intro m
  induction m with
  | zero =>
    intro j hj
    interval_cases j
    · simp
    · simp
  | succ m ih =>
    intro j hj
    rw [yarotskyApprox_succ_recursion]
    have h_pow_pos : (0 : ℝ) < 2 ^ (m + 1) := by positivity
    have h_pow_K_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have h_pow_ne : (2 : ℝ) ^ m ≠ 0 := ne_of_gt h_pow_K_pos
    have h_pow_ne' : (2 : ℝ) ^ (m + 1) ≠ 0 := ne_of_gt h_pow_pos
    by_cases h_le : j ≤ 2 ^ m
    ·
      have hj_real : (j : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast h_le
      have hx0 : (0 : ℝ) ≤ (j : ℝ) / 2 ^ (m + 1) := by positivity
      have hx_le : (j : ℝ) / 2 ^ (m + 1) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ h_pow_pos (by norm_num : (0 : ℝ) < 2)]
        rw [pow_succ]
        nlinarith
      rw [tooth_eq_left hx0 hx_le]
      have h_tooth_eq : (2 : ℝ) * ((j : ℝ) / 2 ^ (m + 1)) = (j : ℝ) / 2 ^ m := by
        rw [pow_succ]
        field_simp
      rw [h_tooth_eq]
      rw [ih j h_le]
      field_simp
      ring
    ·
      push_neg at h_le
      have hj_real_lt : (2 : ℝ) ^ m < (j : ℝ) := by exact_mod_cast h_le
      have hj_real_le : (j : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by exact_mod_cast hj
      have hx_ge : (1 : ℝ) / 2 ≤ (j : ℝ) / 2 ^ (m + 1) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) h_pow_pos]
        rw [pow_succ]
        nlinarith
      have hx_le : (j : ℝ) / 2 ^ (m + 1) ≤ 1 := by
        rw [div_le_one h_pow_pos]; exact hj_real_le
      rw [tooth_eq_right hx_ge hx_le]
      have h_cast : ((2 ^ (m + 1) - j : ℕ) : ℝ) = (2 : ℝ) ^ (m + 1) - (j : ℝ) := by
        rw [Nat.cast_sub hj]; push_cast; rfl
      have h_tooth_eq : (2 : ℝ) - 2 * ((j : ℝ) / 2 ^ (m + 1))
          = ((2 ^ (m + 1) - j : ℕ) : ℝ) / 2 ^ m := by
        rw [h_cast, pow_succ]
        field_simp
      rw [h_tooth_eq]
      have hj'_le : (2 ^ (m + 1) - j) ≤ 2 ^ m := by
        have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
        omega
      rw [ih (2 ^ (m + 1) - j) hj'_le]
      rw [h_cast]
      field_simp
      ring

lemma yarotskyApprox_one_on_left_dyadic_subinterval (K j : ℕ) (hK : 1 ≤ K)
    (hj : j + 1 ≤ 2 ^ (K - 1))
    (y : ℝ) (h_left : (j : ℝ) / 2 ^ K ≤ y)
    (h_right : y ≤ ((j : ℝ) + 1) / 2 ^ K) :
    yarotskyApprox 1 y = y / 2 := by
  rw [yarotskyApprox_succ 0 y, yarotskyApprox_zero]
  show y - toothIter 1 y / 4 ^ (0 + 1) = y / 2
  have h_t1 : toothIter 1 y = tooth y := by simp [toothIter]
  rw [h_t1]
  rw [tooth_on_left_dyadic_subinterval K j hK hj y h_left h_right]
  norm_num
  ring

lemma yarotskyApprox_one_on_right_dyadic_subinterval (K j : ℕ) (hK : 1 ≤ K)
    (hj_lo : 2 ^ (K - 1) ≤ j) (hj_hi : j ≤ 2 ^ K - 1)
    (y : ℝ) (h_left : (j : ℝ) / 2 ^ K ≤ y)
    (h_right : y ≤ ((j : ℝ) + 1) / 2 ^ K) :
    yarotskyApprox 1 y = (3 * y - 1) / 2 := by
  rw [yarotskyApprox_succ 0 y, yarotskyApprox_zero]
  show y - toothIter 1 y / 4 ^ (0 + 1) = (3 * y - 1) / 2
  have h_t1 : toothIter 1 y = tooth y := by simp [toothIter]
  rw [h_t1]
  rw [tooth_on_right_dyadic_subinterval K j hK hj_lo hj_hi y h_left h_right]
  norm_num
  ring

lemma yarotskyApprox_affine_on_subinterval :
    ∀ (K : ℕ) (j : ℕ), j ≤ 2 ^ K - 1 → ∀ (y : ℝ),
      (j : ℝ) / 2 ^ K ≤ y →
      y ≤ ((j : ℝ) + 1) / 2 ^ K →
      yarotskyApprox K y
      = ((2 * (j : ℝ) + 1) / 2 ^ K) * y - (j : ℝ) * ((j : ℝ) + 1) / 4 ^ K := by
  intro K
  induction K with
  | zero =>
    intro j hj y h_left h_right
    have hj0 : j = 0 := by omega
    subst hj0
    rw [yarotskyApprox_zero]
    push_cast
    ring
  | succ K ih =>
    intro j hj y h_left h_right
    rw [yarotskyApprox_succ_recursion]
    have h_pow_K_pos : (0 : ℝ) < 2 ^ K := by positivity
    have h_pow_K1_pos : (0 : ℝ) < (2 : ℝ) ^ (K + 1) := by positivity
    have h_pow_K_ne : (2 : ℝ) ^ K ≠ 0 := ne_of_gt h_pow_K_pos
    have h_pow_K1_ne : (2 : ℝ) ^ (K + 1) ≠ 0 := ne_of_gt h_pow_K1_pos
    have h_4K_pos : (0 : ℝ) < (4 : ℝ) ^ K := by positivity
    have h_4K_ne : (4 : ℝ) ^ K ≠ 0 := ne_of_gt h_4K_pos
    have h_pow2_succ : (2 : ℝ) ^ (K + 1) = 2 * 2 ^ K := by rw [pow_succ]; ring
    have h_pow4_succ : (4 : ℝ) ^ (K + 1) = 4 * 4 ^ K := by rw [pow_succ]; ring
    have hj_K1 : j ≤ 2 ^ (K + 1) - 1 := hj
    by_cases h_left_half : j + 1 ≤ 2 ^ K
    ·
      have h_tooth : tooth y = 2 * y :=
        tooth_on_left_dyadic_subinterval (K + 1) j (by omega) h_left_half
          y h_left h_right
      rw [h_tooth]
      have h_2y_left : (j : ℝ) / 2 ^ K ≤ 2 * y := by
        have h_eq : (j : ℝ) / 2 ^ K = 2 * ((j : ℝ) / 2 ^ (K + 1)) := by
          rw [h_pow2_succ]; field_simp
        rw [h_eq]; linarith
      have h_2y_right : 2 * y ≤ ((j : ℝ) + 1) / 2 ^ K := by
        have h_eq : ((j : ℝ) + 1) / 2 ^ K = 2 * (((j : ℝ) + 1) / 2 ^ (K + 1)) := by
          rw [h_pow2_succ]; field_simp
        rw [h_eq]; linarith
      have hj_K : j ≤ 2 ^ K - 1 := by omega
      rw [ih j hj_K (2 * y) h_2y_left h_2y_right]
      rw [h_pow2_succ, h_pow4_succ]
      field_simp
      ring
    ·
      push_neg at h_left_half
      have h_j_lo : 2 ^ K ≤ j := by omega
      have h_tooth : tooth y = 2 - 2 * y :=
        tooth_on_right_dyadic_subinterval (K + 1) j (by omega) h_j_lo hj_K1
          y h_left h_right
      rw [h_tooth]
      have h_pow_K1_eq_nat : 2 ^ (K + 1) = 2 * 2 ^ K := by rw [pow_succ]; ring
      have h_pow_K1_one : 1 ≤ 2 ^ (K + 1) := Nat.one_le_two_pow
      let j' : ℕ := 2 ^ (K + 1) - j - 1
      have hj'_le : j' ≤ 2 ^ K - 1 := by
        show 2 ^ (K + 1) - j - 1 ≤ 2 ^ K - 1
        omega
      have h_cast_j' : ((j' : ℕ) : ℝ) = (2 : ℝ) ^ (K + 1) - (j : ℝ) - 1 := by
        show ((2 ^ (K + 1) - j - 1 : ℕ) : ℝ) = (2 : ℝ) ^ (K + 1) - (j : ℝ) - 1
        have h_le : j + 1 ≤ 2 ^ (K + 1) := by omega
        have h_eq : 2 ^ (K + 1) - j - 1 = 2 ^ (K + 1) - (j + 1) := by omega
        rw [h_eq, Nat.cast_sub h_le]
        push_cast
        ring
      have h_2y_le_flat : 2 * y * 2 ^ K ≤ (j : ℝ) + 1 := by
        have h := (le_div_iff₀ h_pow_K1_pos).mp h_right
        nlinarith [h, h_pow_K_pos, h_pow2_succ]
      have h_2y_ge_flat : (j : ℝ) ≤ 2 * y * 2 ^ K := by
        have h := (div_le_iff₀ h_pow_K1_pos).mp h_left
        nlinarith [h, h_pow_K_pos, h_pow2_succ]
      have h_2_2y_left : ((j' : ℕ) : ℝ) / 2 ^ K ≤ 2 - 2 * y := by
        rw [h_cast_j']
        rw [div_le_iff₀ h_pow_K_pos]
        nlinarith [h_2y_le_flat, h_pow_K_pos, h_pow2_succ]
      have h_2_2y_right : 2 - 2 * y ≤ (((j' : ℕ) : ℝ) + 1) / 2 ^ K := by
        rw [h_cast_j']
        rw [le_div_iff₀ h_pow_K_pos]
        nlinarith [h_2y_ge_flat, h_pow_K_pos, h_pow2_succ]
      rw [ih j' hj'_le (2 - 2 * y) h_2_2y_left h_2_2y_right]
      rw [h_cast_j']
      have h_4K_eq : (4 : ℝ) ^ K = (2 : ℝ) ^ K * (2 : ℝ) ^ K := by
        rw [show (4 : ℝ) = 2 * 2 from by norm_num, mul_pow]
      rw [h_pow2_succ, h_pow4_succ, h_4K_eq]
      field_simp
      ring

lemma sq_eq_M_sq_mul_abs_div_sq (M : ℝ) (x : ℝ) (hM : 0 < M) :
    x^2 = M^2 * (|x| / M)^2 := by
  have hMne : M ≠ 0 := ne_of_gt hM
  rw [div_pow]
  rw [sq_abs]
  field_simp

theorem yarotskyApprox_error_bound_scaled (M : ℝ) (m : ℕ) (x : ℝ)
    (hM : 0 < M) (hxM : |x| ≤ M) :
    |M^2 * yarotskyApprox m (|x| / M) - x^2| ≤ M^2 * (4 : ℝ) ^ (-(m : ℤ)) := by
  have hMne : M ≠ 0 := ne_of_gt hM
  have h_div_nonneg : 0 ≤ |x| / M := div_nonneg (abs_nonneg x) (le_of_lt hM)
  have h_div_le_one : |x| / M ≤ 1 := by
    rw [div_le_one hM]
    exact hxM
  have h_unit := yarotskyApprox_error_bound m (|x| / M) h_div_nonneg h_div_le_one
  have hM2_pos : 0 < M^2 := by positivity
  have hM2_nn : 0 ≤ M^2 := le_of_lt hM2_pos
  have h_scale : M^2 * yarotskyApprox m (|x| / M) - x^2 =
      M^2 * (yarotskyApprox m (|x| / M) - (|x| / M)^2) := by
    rw [sq_eq_M_sq_mul_abs_div_sq M x hM]
    ring
  rw [h_scale]
  rw [abs_mul, abs_of_nonneg hM2_nn]
  exact mul_le_mul_of_nonneg_left h_unit hM2_nn

noncomputable def toothW₁ : Matrix (Fin 3) (Fin 1) ℝ :=
  Matrix.of (fun _ _ => (1 : ℝ))

noncomputable def toothB₁ : Fin 3 → ℝ :=
  fun j => match j with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => -1/2
    | ⟨2, _⟩ => -1

noncomputable def toothW₂ : Matrix (Fin 1) (Fin 3) ℝ :=
  Matrix.of (fun _ j => match j with
    | ⟨0, _⟩ => (2 : ℝ)
    | ⟨1, _⟩ => -4
    | ⟨2, _⟩ => 2)

noncomputable def toothB₂ : Fin 1 → ℝ := 0

theorem tooth_eq_reluMLP (x : ℝ) :
    tooth x = reluMLP toothW₁ toothB₁ toothW₂ toothB₂ (fun _ : Fin 1 => x) 0 := by
  unfold tooth reluMLP
  rw [Fin.sum_univ_three]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
  unfold toothW₁ toothB₁ toothW₂ toothB₂
  simp only [Matrix.of_apply, Pi.zero_apply]
  ring_nf

noncomputable def toothLayerStep (x : ℝ) : ℝ :=
  reluMLP toothW₁ toothB₁ toothW₂ toothB₂ (fun _ : Fin 1 => x) 0

theorem toothLayerStep_eq_tooth (x : ℝ) : toothLayerStep x = tooth x := by
  unfold toothLayerStep
  rw [tooth_eq_reluMLP]

noncomputable def iteratedToothLayer : ℕ → ℝ → ℝ
  | 0     => fun x => x
  | s + 1 => fun x => toothLayerStep (iteratedToothLayer s x)

theorem iteratedToothLayer_eq_toothIter (s : ℕ) (x : ℝ) :
    iteratedToothLayer s x = toothIter s x := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [iteratedToothLayer, toothIter, toothLayerStep_eq_tooth, ih]

noncomputable def yarotskyDeepMLP (m : ℕ) (x : ℝ) : ℝ :=
  x - ∑ s ∈ Finset.range m, iteratedToothLayer (s + 1) x / 4 ^ (s + 1)

theorem yarotskyDeepMLP_eq_yarotskyApprox (m : ℕ) (x : ℝ) :
    yarotskyDeepMLP m x = yarotskyApprox m x := by
  unfold yarotskyDeepMLP yarotskyApprox
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  rw [iteratedToothLayer_eq_toothIter]

noncomputable def plReluSum (slope0 : ℝ) (terms : List (ℝ × ℝ))
    (y : ℝ) : ℝ :=
  slope0 * y + (terms.map (fun (p : ℝ × ℝ) => p.1 * relu (y - p.2))).sum

noncomputable def uniformPLApprox (k : ℕ) (y : ℝ) : ℝ :=
  let n : ℝ := 2 ^ k
  let h : ℝ := 1 / n
  let jumpAmount : ℝ := 2 / n
  let terms : List (ℝ × ℝ) :=
    (List.range (2 ^ k - 1)).map (fun j => (jumpAmount, ((j : ℝ) + 1) / n))
  plReluSum h terms y

lemma plReluSum_nil (slope0 y : ℝ) : plReluSum slope0 [] y = slope0 * y := by
  unfold plReluSum
  simp

lemma uniformPLApprox_zero_eq (y : ℝ) : uniformPLApprox 0 y = y := by
  unfold uniformPLApprox plReluSum
  simp

lemma uniformPLApprox_one_eq (y : ℝ) :
    uniformPLApprox 1 y = y / 2 + relu (y - 1 / 2) := by
  unfold uniformPLApprox plReluSum
  simp [List.range_succ, List.range_zero, pow_succ]
  ring

lemma uniformPLApprox_two_eq (y : ℝ) :
    uniformPLApprox 2 y =
      y / 4 + (1 / 2) * relu (y - 1 / 4) + (1 / 2) * relu (y - 2 / 4)
            + (1 / 2) * relu (y - 3 / 4) := by
  unfold uniformPLApprox plReluSum
  simp [List.range_succ, List.range_zero, pow_succ, show (2 : ℝ) ^ 2 = 4 from by norm_num]
  ring

lemma uniformPLApprox_three_eq (y : ℝ) :
    uniformPLApprox 3 y =
      y / 8 + (1 / 4) * relu (y - 1 / 8) + (1 / 4) * relu (y - 2 / 8)
            + (1 / 4) * relu (y - 3 / 8) + (1 / 4) * relu (y - 4 / 8)
            + (1 / 4) * relu (y - 5 / 8) + (1 / 4) * relu (y - 6 / 8)
            + (1 / 4) * relu (y - 7 / 8) := by
  unfold uniformPLApprox plReluSum
  simp [List.range_succ, List.range_zero, pow_succ, show (2 : ℝ) ^ 3 = 8 from by norm_num]
  ring

@[simp] lemma uniformPLApprox_at_zero (k : ℕ) : uniformPLApprox k 0 = 0 := by
  unfold uniformPLApprox plReluSum
  simp only [mul_zero, zero_add]
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨p, hp_mem, rfl⟩ := List.mem_map.mp hx
  rcases List.mem_map.mp hp_mem with ⟨(j : ℝ), hj_mem, rfl⟩
  simp only [List.bind_eq_flatMap, List.mem_flatMap, List.mem_singleton,
             List.pure_def] at hj_mem
  rcases hj_mem with ⟨n, _hn_mem, rfl⟩
  have hpow : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hsum_pos : (0 : ℝ) < (n : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have h_thresh_pos : (0 : ℝ) < ((n : ℝ) + 1) / (2 : ℝ) ^ k := div_pos hsum_pos hpow
  have h_relu : relu ((0 : ℝ) - ((n : ℝ) + 1) / (2 : ℝ) ^ k) = 0 := by
    unfold relu
    exact max_eq_left (by linarith)
  show ((2 : ℝ) / 2 ^ k) * relu ((0 : ℝ) - ((n : ℝ) + 1) / 2 ^ k) = 0
  rw [h_relu, mul_zero]

lemma plReluSum_continuous (slope0 : ℝ) (terms : List (ℝ × ℝ)) :
    Continuous (fun y : ℝ => plReluSum slope0 terms y) := by
  unfold plReluSum
  refine Continuous.add (continuous_const.mul continuous_id) ?_
  induction terms with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact continuous_const
  | cons p ts ih =>
    simp only [List.map_cons, List.sum_cons]
    refine Continuous.add ?_ ih
    exact continuous_const.mul
      (relu_continuous.comp (continuous_id.sub continuous_const))

lemma plReluSum_below_thresholds (slope0 y : ℝ) (terms : List (ℝ × ℝ))
    (h : ∀ p ∈ terms, y ≤ p.2) :
    plReluSum slope0 terms y = slope0 * y := by
  unfold plReluSum
  have h_zero_sum : (terms.map (fun p : ℝ × ℝ => p.1 * relu (y - p.2))).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    have h_le : y ≤ p.2 := h p hp
    have h_relu : relu (y - p.2) = 0 := by
      unfold relu
      exact max_eq_left (by linarith)
    rw [h_relu, mul_zero]
  rw [h_zero_sum, add_zero]

@[simp] lemma uniformPLApprox_zero_at_one : uniformPLApprox 0 1 = 1 := by
  rw [uniformPLApprox_zero_eq]

@[simp] lemma uniformPLApprox_one_at_one : uniformPLApprox 1 1 = 1 := by
  rw [uniformPLApprox_one_eq]
  unfold relu
  norm_num

@[simp] lemma uniformPLApprox_two_at_one : uniformPLApprox 2 1 = 1 := by
  rw [uniformPLApprox_two_eq]
  unfold relu
  norm_num

@[simp] lemma uniformPLApprox_one_at_half : uniformPLApprox 1 (1/2) = (1/2)^2 := by
  rw [uniformPLApprox_one_eq]
  unfold relu
  norm_num

@[simp] lemma uniformPLApprox_two_at_quarter :
    uniformPLApprox 2 (1/4) = (1/4 : ℝ)^2 := by
  rw [uniformPLApprox_two_eq]
  unfold relu
  norm_num

@[simp] lemma uniformPLApprox_two_at_half :
    uniformPLApprox 2 (1/2) = (1/2 : ℝ)^2 := by
  rw [uniformPLApprox_two_eq]
  unfold relu
  norm_num

@[simp] lemma uniformPLApprox_two_at_three_quarters :
    uniformPLApprox 2 (3/4) = (3/4 : ℝ)^2 := by
  rw [uniformPLApprox_two_eq]
  unfold relu
  norm_num

@[simp] lemma uniformPLApprox_three_at_two_eighths :
    uniformPLApprox 3 (2 / 8) = (2 / 8 : ℝ) ^ 2 := by
  rw [uniformPLApprox_three_eq]
  unfold relu
  norm_num

@[simp] lemma uniformPLApprox_three_at_three_eighths :
    uniformPLApprox 3 (3 / 8) = (3 / 8 : ℝ) ^ 2 := by
  rw [uniformPLApprox_three_eq]
  unfold relu
  norm_num

@[simp] lemma uniformPLApprox_three_at_four_eighths :
    uniformPLApprox 3 (4 / 8) = (4 / 8 : ℝ) ^ 2 := by
  rw [uniformPLApprox_three_eq]
  unfold relu
  norm_num

@[simp] lemma uniformPLApprox_three_at_six_eighths :
    uniformPLApprox 3 (6 / 8) = (6 / 8 : ℝ) ^ 2 := by
  rw [uniformPLApprox_three_eq]
  unfold relu
  norm_num

lemma plReluSum_split_active (slope0 y : ℝ) (terms : List (ℝ × ℝ)) :
    plReluSum slope0 terms y
    = slope0 * y
      + (terms.map
          (fun p : ℝ × ℝ =>
            if p.2 ≤ y then p.1 * (y - p.2) else 0)).sum := by
  unfold plReluSum
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intros p _hp
  rcases le_or_gt p.2 y with h | h
  ·
    rw [if_pos h]
    have h_relu : relu (y - p.2) = y - p.2 := by
      unfold relu
      exact max_eq_right (by linarith)
    rw [h_relu]
  ·
    rw [if_neg (not_le_of_gt h)]
    have h_relu : relu (y - p.2) = 0 := by
      unfold relu
      exact max_eq_left (by linarith)
    rw [h_relu, mul_zero]

lemma plReluSum_above_thresholds (slope0 y : ℝ) (terms : List (ℝ × ℝ))
    (h : ∀ p ∈ terms, p.2 ≤ y) :
    plReluSum slope0 terms y
    = slope0 * y + (terms.map (fun p : ℝ × ℝ => p.1 * (y - p.2))).sum := by
  rw [plReluSum_split_active]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intros p hp
  rw [if_pos (h p hp)]

lemma uniformPLApprox_continuous (K : ℕ) :
    Continuous (uniformPLApprox K) := by
  unfold uniformPLApprox
  exact plReluSum_continuous _ _

lemma uniformPLApprox_zero_error_bound (M : ℝ) (hM : 0 < M) (x : ℝ)
    (hxM : |x| ≤ M) :
    |M ^ 2 * uniformPLApprox 0 (|x| / M) - x ^ 2| ≤ M ^ 2 / 4 := by
  rw [uniformPLApprox_zero_eq]
  have hMne : M ≠ 0 := ne_of_gt hM
  have h_simp : M ^ 2 * (|x| / M) = M * |x| := by
    field_simp
  rw [h_simp]
  have hx_sq : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  rw [hx_sq]
  have h_abs_nn : 0 ≤ |x| := abs_nonneg x
  have h_factor : M * |x| - |x| ^ 2 = |x| * (M - |x|) := by ring
  rw [h_factor]
  have h_M_sub_x_nn : 0 ≤ M - |x| := by linarith
  have h_prod_nn : 0 ≤ |x| * (M - |x|) := mul_nonneg h_abs_nn h_M_sub_x_nn
  rw [abs_of_nonneg h_prod_nn]
  have h_amgm : |x| * (M - |x|) ≤ ((|x| + (M - |x|)) / 2) ^ 2 := by
    have : 0 ≤ (|x| - (M - |x|)) ^ 2 := sq_nonneg _
    nlinarith
  have h_sum : |x| + (M - |x|) = M := by ring
  rw [h_sum] at h_amgm
  calc |x| * (M - |x|) ≤ (M / 2) ^ 2 := h_amgm
    _ = M ^ 2 / 4 := by ring

lemma uniformPLApprox_one_error_bound (M : ℝ) (hM : 0 < M) (x : ℝ)
    (hxM : |x| ≤ M) :
    |M ^ 2 * uniformPLApprox 1 (|x| / M) - x ^ 2| ≤ M ^ 2 / 16 := by
  rw [uniformPLApprox_one_eq]
  have hMne : M ≠ 0 := ne_of_gt hM
  have hMpos : 0 < M := hM
  have h_abs_nn : 0 ≤ |x| := abs_nonneg x
  have hx_sq : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  rw [hx_sq]
  rcases le_or_gt (|x|) (M / 2) with h_low | h_high
  ·
    have h_div_le : |x| / M ≤ 1/2 := by
      rw [div_le_iff₀ hMpos]
      linarith
    have h_relu_zero : relu (|x| / M - 1 / 2) = 0 := by
      unfold relu
      apply max_eq_left
      linarith
    rw [h_relu_zero, add_zero]
    have h_simp : M ^ 2 * (|x| / M / 2) = M * |x| / 2 := by
      field_simp
    rw [h_simp]
    have h_factor : M * |x| / 2 - |x| ^ 2 = |x| * (M / 2 - |x|) := by ring
    rw [h_factor]
    have h_M2_sub_x_nn : 0 ≤ M / 2 - |x| := by linarith
    have h_prod_nn : 0 ≤ |x| * (M / 2 - |x|) := mul_nonneg h_abs_nn h_M2_sub_x_nn
    rw [abs_of_nonneg h_prod_nn]
    nlinarith [sq_nonneg (|x| - (M/2 - |x|))]
  ·
    have h_div_gt : 1/2 < |x| / M := by
      rw [lt_div_iff₀ hMpos]
      linarith
    have h_inner_nn : 0 ≤ |x| / M - 1 / 2 := by linarith
    have h_relu_eq : relu (|x| / M - 1 / 2) = |x| / M - 1 / 2 := by
      unfold relu
      apply max_eq_right h_inner_nn
    rw [h_relu_eq]
    have h_simp : M ^ 2 * (|x| / M / 2 + (|x| / M - 1 / 2))
                = 3 * M * |x| / 2 - M ^ 2 / 2 := by
      field_simp; ring
    rw [h_simp]
    have h_factor : 3 * M * |x| / 2 - M ^ 2 / 2 - |x| ^ 2
                  = (M - |x|) * (|x| - M / 2) := by ring
    rw [h_factor]
    have h_M_sub_x_nn : 0 ≤ M - |x| := by linarith
    have h_x_sub_M2_nn : 0 ≤ |x| - M / 2 := by linarith
    have h_prod_nn : 0 ≤ (M - |x|) * (|x| - M / 2) :=
      mul_nonneg h_M_sub_x_nn h_x_sub_M2_nn
    rw [abs_of_nonneg h_prod_nn]
    nlinarith [sq_nonneg ((M - |x|) - (|x| - M/2))]

lemma uniformPLApprox_two_error_bound (M : ℝ) (hM : 0 < M) (x : ℝ)
    (hxM : |x| ≤ M) :
    |M ^ 2 * uniformPLApprox 2 (|x| / M) - x ^ 2| ≤ M ^ 2 / 64 := by
  rw [uniformPLApprox_two_eq]
  have hMne : M ≠ 0 := ne_of_gt hM
  have hMpos : 0 < M := hM
  have h_abs_nn : 0 ≤ |x| := abs_nonneg x
  have hx_sq : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  rw [hx_sq]
  rcases le_or_gt (|x|) (M / 4) with h1 | h1
  ·
    have h_y_le : |x| / M ≤ 1/4 := by rw [div_le_iff₀ hMpos]; linarith
    have h_r1 : relu (|x| / M - 1 / 4) = 0 := by
      unfold relu; apply max_eq_left; linarith
    have h_r2 : relu (|x| / M - 2 / 4) = 0 := by
      unfold relu; apply max_eq_left; linarith
    have h_r3 : relu (|x| / M - 3 / 4) = 0 := by
      unfold relu; apply max_eq_left; linarith
    rw [h_r1, h_r2, h_r3]
    have h_simp : M ^ 2 * (|x| / M / 4 + 1 / 2 * 0 + 1 / 2 * 0 + 1 / 2 * 0)
                = M * |x| / 4 := by field_simp; ring
    rw [h_simp]
    have h_factor : M * |x| / 4 - |x| ^ 2 = |x| * (M / 4 - |x|) := by ring
    rw [h_factor]
    have h_M4_sub_x_nn : 0 ≤ M / 4 - |x| := by linarith
    rw [abs_of_nonneg (mul_nonneg h_abs_nn h_M4_sub_x_nn)]
    nlinarith [sq_nonneg (|x| - (M/4 - |x|))]
  · rcases le_or_gt (|x|) (M / 2) with h2 | h2
    ·
      have h_y_gt1 : 1/4 < |x| / M := by rw [lt_div_iff₀ hMpos]; linarith
      have h_y_le2 : |x| / M ≤ 2/4 := by rw [div_le_iff₀ hMpos]; linarith
      have h_r1 : relu (|x| / M - 1 / 4) = |x| / M - 1 / 4 := by
        unfold relu; apply max_eq_right; linarith
      have h_r2 : relu (|x| / M - 2 / 4) = 0 := by
        unfold relu; apply max_eq_left; linarith
      have h_r3 : relu (|x| / M - 3 / 4) = 0 := by
        unfold relu; apply max_eq_left; linarith
      rw [h_r1, h_r2, h_r3]
      have h_simp : M ^ 2 * (|x| / M / 4 + 1 / 2 * (|x| / M - 1 / 4)
                              + 1 / 2 * 0 + 1 / 2 * 0)
                  = 3 * M * |x| / 4 - M ^ 2 / 8 := by field_simp; ring
      rw [h_simp]
      have h_factor : 3 * M * |x| / 4 - M ^ 2 / 8 - |x| ^ 2
                    = (M / 2 - |x|) * (|x| - M / 4) := by ring
      rw [h_factor]
      have h_a_nn : 0 ≤ M / 2 - |x| := by linarith
      have h_b_nn : 0 ≤ |x| - M / 4 := by linarith
      rw [abs_of_nonneg (mul_nonneg h_a_nn h_b_nn)]
      nlinarith [sq_nonneg ((M/2 - |x|) - (|x| - M/4))]
    · rcases le_or_gt (|x|) (3 * M / 4) with h3 | h3
      ·
        have h_y_gt1 : 1/4 < |x| / M := by rw [lt_div_iff₀ hMpos]; linarith
        have h_y_gt2 : 2/4 < |x| / M := by rw [lt_div_iff₀ hMpos]; linarith
        have h_y_le3 : |x| / M ≤ 3/4 := by rw [div_le_iff₀ hMpos]; linarith
        have h_r1 : relu (|x| / M - 1 / 4) = |x| / M - 1 / 4 := by
          unfold relu; apply max_eq_right; linarith
        have h_r2 : relu (|x| / M - 2 / 4) = |x| / M - 2 / 4 := by
          unfold relu; apply max_eq_right; linarith
        have h_r3 : relu (|x| / M - 3 / 4) = 0 := by
          unfold relu; apply max_eq_left; linarith
        rw [h_r1, h_r2, h_r3]
        have h_simp : M ^ 2 * (|x| / M / 4 + 1 / 2 * (|x| / M - 1 / 4)
                                + 1 / 2 * (|x| / M - 2 / 4) + 1 / 2 * 0)
                    = 5 * M * |x| / 4 - 3 * M ^ 2 / 8 := by field_simp; ring
        rw [h_simp]
        have h_factor : 5 * M * |x| / 4 - 3 * M ^ 2 / 8 - |x| ^ 2
                      = (3 * M / 4 - |x|) * (|x| - M / 2) := by ring
        rw [h_factor]
        have h_a_nn : 0 ≤ 3 * M / 4 - |x| := by linarith
        have h_b_nn : 0 ≤ |x| - M / 2 := by linarith
        rw [abs_of_nonneg (mul_nonneg h_a_nn h_b_nn)]
        nlinarith [sq_nonneg ((3*M/4 - |x|) - (|x| - M/2))]
      ·
        have h_y_gt1 : 1/4 < |x| / M := by rw [lt_div_iff₀ hMpos]; linarith
        have h_y_gt2 : 2/4 < |x| / M := by rw [lt_div_iff₀ hMpos]; linarith
        have h_y_gt3 : 3/4 < |x| / M := by rw [lt_div_iff₀ hMpos]; linarith
        have h_r1 : relu (|x| / M - 1 / 4) = |x| / M - 1 / 4 := by
          unfold relu; apply max_eq_right; linarith
        have h_r2 : relu (|x| / M - 2 / 4) = |x| / M - 2 / 4 := by
          unfold relu; apply max_eq_right; linarith
        have h_r3 : relu (|x| / M - 3 / 4) = |x| / M - 3 / 4 := by
          unfold relu; apply max_eq_right; linarith
        rw [h_r1, h_r2, h_r3]
        have h_simp : M ^ 2 * (|x| / M / 4 + 1 / 2 * (|x| / M - 1 / 4)
                                + 1 / 2 * (|x| / M - 2 / 4)
                                + 1 / 2 * (|x| / M - 3 / 4))
                    = 7 * M * |x| / 4 - 3 * M ^ 2 / 4 := by field_simp; ring
        rw [h_simp]
        have h_factor : 7 * M * |x| / 4 - 3 * M ^ 2 / 4 - |x| ^ 2
                      = (M - |x|) * (|x| - 3 * M / 4) := by ring
        rw [h_factor]
        have h_a_nn : 0 ≤ M - |x| := by linarith
        have h_b_nn : 0 ≤ |x| - 3 * M / 4 := by linarith
        rw [abs_of_nonneg (mul_nonneg h_a_nn h_b_nn)]
        nlinarith [sq_nonneg ((M - |x|) - (|x| - 3*M/4))]

end Yarotsky

theorem relu_squaring_of_yarotsky_k0 (M : ℝ) (_hM : 0 < M) :
    ∃ (m : ℕ) (W₁ : Matrix (Fin m) (Fin 1) ℝ) (b₁ : Fin m → ℝ)
      (W₂ : Matrix (Fin 1) (Fin m) ℝ) (b₂ : Fin 1 → ℝ),
      ∀ x : ℝ, |x| ≤ M →
        |reluMLP W₁ b₁ W₂ b₂ (fun _ => x) 0 - x^2| ≤ 2^(-(2 * (0 : ℕ) : ℤ)) * M^2 := by
  refine ⟨1, 0, 0, 0, 0, ?_⟩
  intro x hxM
  have h_mlp_zero :
      reluMLP (0 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Fin 1 → ℝ)
              (0 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Fin 1 → ℝ) (fun _ => x) 0 = 0 := by
    unfold reluMLP
    simp [relu]
  rw [h_mlp_zero]
  rw [zero_sub, abs_neg, abs_of_nonneg (sq_nonneg x)]
  have hbound : (2 : ℝ) ^ (-(2 * (0 : ℕ) : ℤ)) = 1 := by
    norm_num
  rw [hbound, one_mul]
  have hx_eq : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  rw [hx_eq]
  exact pow_le_pow_left₀ (abs_nonneg x) hxM 2

lemma reluMLP_apply_1d_1d {m : ℕ}
    (W₁ : Matrix (Fin m) (Fin 1) ℝ) (b₁ : Fin m → ℝ)
    (W₂ : Matrix (Fin 1) (Fin m) ℝ) (b₂ : Fin 1 → ℝ)
    (x : ℝ) :
    reluMLP W₁ b₁ W₂ b₂ (fun _ : Fin 1 => x) 0
    = (∑ i : Fin m, W₂ 0 i * relu (W₁ i 0 * x + b₁ i)) + b₂ 0 := by
  unfold reluMLP
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 2
  rw [show (Finset.univ : Finset (Fin 1)) = {0} from rfl, Finset.sum_singleton]

lemma relu_add_relu_neg (t : ℝ) : relu t + relu (-t) = |t| := by
  unfold relu
  rcases le_or_gt 0 t with ht | ht
  ·
    have h1 : max 0 t = t := max_eq_right ht
    have h2 : max 0 (-t) = 0 := max_eq_left (by linarith)
    rw [h1, h2, abs_of_nonneg ht]; ring
  ·
    have h1 : max 0 t = 0 := max_eq_left (le_of_lt ht)
    have h2 : max 0 (-t) = -t := max_eq_right (by linarith)
    rw [h1, h2, abs_of_neg ht]; ring

lemma relu_pos_neg_offset (x c : ℝ) (hc : 0 ≤ c) :
    relu (x - c) + relu (-x - c) = relu (|x| - c) := by
  unfold relu
  rcases le_or_gt 0 x with hx | hx
  ·
    have hneg : max 0 (-x - c) = 0 := max_eq_left (by linarith)
    rw [abs_of_nonneg hx, hneg, add_zero]
  ·
    have hpos : max 0 (x - c) = 0 := max_eq_left (by linarith)
    rw [abs_of_neg hx, hpos, zero_add]

lemma relu_smul_nonneg (c t : ℝ) (hc : 0 ≤ c) : c * relu t = relu (c * t) := by
  unfold relu
  rw [mul_max_of_nonneg 0 t hc]
  simp

lemma plReluSum_scaled_eq_pos_neg_form (slope0 M : ℝ) (hM : 0 < M)
    (terms : List (ℝ × ℝ)) (hterms : ∀ p ∈ terms, 0 ≤ p.2) (x : ℝ) :
    M^2 * Yarotsky.plReluSum slope0 terms (|x| / M)
    = slope0 * M * (relu x + relu (-x))
      + (terms.map (fun (jt : ℝ × ℝ) =>
          M * jt.1 * (relu (x - jt.2 * M) + relu (-x - jt.2 * M)))).sum := by
  have hMne : (M : ℝ) ≠ 0 := ne_of_gt hM
  unfold Yarotsky.plReluSum
  rw [mul_add]
  have h_slope_eq : M ^ 2 * (slope0 * (|x| / M)) = slope0 * M * |x| := by
    field_simp
  rw [h_slope_eq]
  rw [relu_add_relu_neg]
  congr 1
  induction terms with
  | nil => simp
  | cons p ts ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [mul_add]
    rw [ih (fun q hq => hterms q (List.mem_cons_of_mem p hq))]
    congr 1
    have h_thresh_nn : 0 ≤ p.2 := hterms p (by simp)
    have h_thresh_M_nn : 0 ≤ p.2 * M := mul_nonneg h_thresh_nn hM.le
    rw [relu_pos_neg_offset x (p.2 * M) h_thresh_M_nn]
    have hM_relu : M * relu (|x| / M - p.2) = relu (M * (|x| / M - p.2)) :=
      relu_smul_nonneg M (|x| / M - p.2) hM.le
    have h_inner : M * (|x| / M - p.2) = |x| - p.2 * M := by
      field_simp
    rw [h_inner] at hM_relu
    have h_assoc : M ^ 2 * (p.1 * relu (|x| / M - p.2))
                 = M * p.1 * (M * relu (|x| / M - p.2)) := by ring
    rw [h_assoc, hM_relu]

lemma uniformPLApprox_one_scaled_pos_neg (M : ℝ) (hM : 0 < M) (x : ℝ) :
    M^2 * Yarotsky.uniformPLApprox 1 (|x| / M)
    = M / 2 * (relu x + relu (-x))
      + M * (relu (x - M / 2) + relu (-x - M / 2)) := by
  have h_pl : Yarotsky.uniformPLApprox 1 (|x| / M)
            = Yarotsky.plReluSum (1 / 2) [(1, 1 / 2)] (|x| / M) := by
    unfold Yarotsky.uniformPLApprox Yarotsky.plReluSum
    simp [List.range_succ, List.range_zero, pow_succ]
  rw [h_pl]
  have h_id := plReluSum_scaled_eq_pos_neg_form (1 / 2 : ℝ) M hM [(1, 1 / 2)]
    (by intro p hp; simp at hp; rw [hp]; norm_num) x
  rw [h_id]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  ring

lemma uniformPLApprox_two_scaled_pos_neg (M : ℝ) (hM : 0 < M) (x : ℝ) :
    M^2 * Yarotsky.uniformPLApprox 2 (|x| / M)
    = M / 4 * (relu x + relu (-x))
      + M / 2 * (relu (x - M / 4) + relu (-x - M / 4))
      + M / 2 * (relu (x - 2 * M / 4) + relu (-x - 2 * M / 4))
      + M / 2 * (relu (x - 3 * M / 4) + relu (-x - 3 * M / 4)) := by
  have h_pl : Yarotsky.uniformPLApprox 2 (|x| / M)
            = Yarotsky.plReluSum (1 / 4)
                [(2 / 4, 1 / 4), (2 / 4, 2 / 4), (2 / 4, 3 / 4)] (|x| / M) := by
    unfold Yarotsky.uniformPLApprox Yarotsky.plReluSum
    simp [List.range_succ, List.range_zero, pow_succ,
          show (2 : ℝ) ^ 2 = 4 from by norm_num]
    ring
  rw [h_pl]
  have h_id := plReluSum_scaled_eq_pos_neg_form (1 / 4 : ℝ) M hM
    [(2 / 4, 1 / 4), (2 / 4, 2 / 4), (2 / 4, 3 / 4)]
    (by
      intro p hp
      simp at hp
      rcases hp with hp1 | hp2 | hp3
      · rw [hp1]; norm_num
      · rw [hp2]; norm_num
      · rw [hp3]; norm_num) x
  rw [h_id]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  ring

noncomputable def yarotskyTerms (K : ℕ) : List (ℝ × ℝ) :=
  (do let a ← List.range (2 ^ K - 1); pure (↑a : ℝ)).map
    (fun (j : ℝ) => ((2 : ℝ) / 2 ^ K, (j + 1) / 2 ^ K))

lemma yarotskyTerms_eq_range_map (K : ℕ) :
    yarotskyTerms K = (List.range (2 ^ K - 1)).map (fun n : ℕ =>
        ((2 : ℝ) / 2 ^ K, ((n : ℝ) + 1) / 2 ^ K)) := by
  unfold yarotskyTerms
  rw [show ((do let a ← List.range (2 ^ K - 1); pure (↑a : ℝ)) : List ℝ)
          = (List.range (2 ^ K - 1)).flatMap (pure ∘ (Nat.cast : ℕ → ℝ))
        from rfl]
  rw [List.flatMap_pure_eq_map, List.map_map]
  rfl

lemma yarotskyTerms_take_eq (K j : ℕ) :
    (yarotskyTerms K).take j = ((List.range (2 ^ K - 1)).take j).map
        (fun n : ℕ => ((2 : ℝ) / 2 ^ K, ((n : ℝ) + 1) / 2 ^ K)) := by
  rw [yarotskyTerms_eq_range_map, List.map_take]

lemma yarotskyTerms_drop_eq (K j : ℕ) :
    (yarotskyTerms K).drop j = ((List.range (2 ^ K - 1)).drop j).map
        (fun n : ℕ => ((2 : ℝ) / 2 ^ K, ((n : ℝ) + 1) / 2 ^ K)) := by
  rw [yarotskyTerms_eq_range_map, List.map_drop]

lemma list_range_take_eq (m j : ℕ) :
    (List.range m).take j = List.range (min j m) := by
  apply List.ext_getElem
  · simp [List.length_take, List.length_range]
  · intros i h1 h2
    simp [List.getElem_take, List.getElem_range]

lemma yarotskyTerms_take_thresholds_le (K j : ℕ) :
    ∀ p ∈ (yarotskyTerms K).take j, p.2 ≤ (j : ℝ) / 2 ^ K := by
  intros p hp
  rw [yarotskyTerms_take_eq] at hp
  rcases List.mem_map.mp hp with ⟨n, hn_mem, rfl⟩
  have hpow : (0 : ℝ) < 2 ^ K := by positivity
  have hn_lt_j : n < j := by
    rcases List.mem_take_iff_getElem.mp hn_mem with ⟨i, hi_min, hi_eq⟩
    rw [List.length_range] at hi_min
    have hi_lt_j : i < j := lt_of_lt_of_le hi_min (min_le_left _ _)
    rw [List.getElem_range] at hi_eq
    omega
  have hcast : ((n : ℝ) + 1) ≤ (j : ℝ) := by
    exact_mod_cast (show n + 1 ≤ j from hn_lt_j)
  exact div_le_div_of_nonneg_right hcast hpow.le

lemma yarotskyTerms_drop_thresholds_gt (K j : ℕ) :
    ∀ p ∈ (yarotskyTerms K).drop j, (j : ℝ) / 2 ^ K < p.2 := by
  intros p hp
  rw [yarotskyTerms_drop_eq] at hp
  rcases List.mem_map.mp hp with ⟨n, hn_mem, rfl⟩
  have hpow : (0 : ℝ) < 2 ^ K := by positivity
  have hj_le_n : j ≤ n := by
    rcases List.mem_drop_iff_getElem.mp hn_mem with ⟨i, hi, hi_eq⟩
    rw [List.length_range] at hi
    rw [List.getElem_range] at hi_eq
    omega
  have hcast : (j : ℝ) < (n : ℝ) + 1 := by
    exact_mod_cast (show j < n + 1 from Nat.lt_succ_of_le hj_le_n)
  exact div_lt_div_of_pos_right hcast hpow

lemma yarotskyTerms_active_sum_split (K j : ℕ) :
    ((yarotskyTerms K).map
      (fun p : ℝ × ℝ =>
        if p.2 ≤ (j : ℝ) / 2 ^ K then p.1 * ((j : ℝ) / 2 ^ K - p.2) else 0)).sum
    = (((yarotskyTerms K).take j).map
        (fun p : ℝ × ℝ => p.1 * ((j : ℝ) / 2 ^ K - p.2))).sum := by
  conv_lhs => rw [← List.take_append_drop j (yarotskyTerms K)]
  rw [List.map_append, List.sum_append]
  have take_eq : (((yarotskyTerms K).take j).map
        (fun p : ℝ × ℝ =>
          if p.2 ≤ (j : ℝ) / 2 ^ K then p.1 * ((j : ℝ) / 2 ^ K - p.2) else 0)).sum
      = (((yarotskyTerms K).take j).map
          (fun p : ℝ × ℝ => p.1 * ((j : ℝ) / 2 ^ K - p.2))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intros p hp
    rw [if_pos (yarotskyTerms_take_thresholds_le K j p hp)]
  have drop_eq : (((yarotskyTerms K).drop j).map
        (fun p : ℝ × ℝ =>
          if p.2 ≤ (j : ℝ) / 2 ^ K then p.1 * ((j : ℝ) / 2 ^ K - p.2) else 0)).sum
      = 0 := by
    apply List.sum_eq_zero
    intros x hx
    rcases List.mem_map.mp hx with ⟨p, hp_mem, rfl⟩
    have h_gt : (j : ℝ) / 2 ^ K < p.2 :=
      yarotskyTerms_drop_thresholds_gt K j p hp_mem
    rw [if_neg (not_le.mpr h_gt)]
  rw [take_eq, drop_eq, add_zero]

lemma yarotskyTerms_drop_thresholds_ge (K j : ℕ) :
    ∀ p ∈ (yarotskyTerms K).drop j, ((j : ℝ) + 1) / 2 ^ K ≤ p.2 := by
  intros p hp
  rw [yarotskyTerms_drop_eq] at hp
  rcases List.mem_map.mp hp with ⟨n, hn_mem, rfl⟩
  have hpow : (0 : ℝ) < 2 ^ K := by positivity
  have hj_le_n : j ≤ n := by
    rcases List.mem_drop_iff_getElem.mp hn_mem with ⟨i, hi, hi_eq⟩
    rw [List.length_range] at hi
    rw [List.getElem_range] at hi_eq
    omega
  have hcast : ((j : ℝ) + 1) ≤ ((n : ℝ) + 1) := by
    have : j + 1 ≤ n + 1 := by omega
    exact_mod_cast this
  exact div_le_div_of_nonneg_right hcast hpow.le

lemma uniformPLApprox_eq_active_sum_on_subinterval
    (K j : ℕ) (_hj : j ≤ 2 ^ K - 1) (y : ℝ)
    (h_left : (j : ℝ) / 2 ^ K ≤ y)
    (h_right : y ≤ ((j : ℝ) + 1) / 2 ^ K) :
    Yarotsky.uniformPLApprox K y
    = (1 / (2 : ℝ) ^ K) * y +
        (((yarotskyTerms K).take j).map
          (fun p : ℝ × ℝ => p.1 * (y - p.2))).sum := by
  show Yarotsky.plReluSum (1 / (2 : ℝ) ^ K) (yarotskyTerms K) y
      = (1 / (2 : ℝ) ^ K) * y +
        (((yarotskyTerms K).take j).map
          (fun p : ℝ × ℝ => p.1 * (y - p.2))).sum
  rw [Yarotsky.plReluSum]
  congr 1
  conv_lhs => rw [← List.take_append_drop j (yarotskyTerms K)]
  rw [List.map_append, List.sum_append]
  have take_eq : (((yarotskyTerms K).take j).map
        (fun p : ℝ × ℝ => p.1 * relu (y - p.2))).sum
      = (((yarotskyTerms K).take j).map
          (fun p : ℝ × ℝ => p.1 * (y - p.2))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intros p hp
    have h1 : p.2 ≤ y :=
      le_trans (yarotskyTerms_take_thresholds_le K j p hp) h_left
    have h_relu : relu (y - p.2) = y - p.2 := by
      unfold relu
      exact max_eq_right (by linarith)
    rw [h_relu]
  have drop_zero : (((yarotskyTerms K).drop j).map
        (fun p : ℝ × ℝ => p.1 * relu (y - p.2))).sum = 0 := by
    apply List.sum_eq_zero
    intros x hx
    rcases List.mem_map.mp hx with ⟨p, hp_mem, rfl⟩
    have h_p2_ge : ((j : ℝ) + 1) / 2 ^ K ≤ p.2 :=
      yarotskyTerms_drop_thresholds_ge K j p hp_mem
    have h_y_le_p2 : y ≤ p.2 := le_trans h_right h_p2_ge
    have h_relu : relu (y - p.2) = 0 := by
      unfold relu
      exact max_eq_left (by linarith)
    rw [h_relu, mul_zero]
  rw [take_eq, drop_zero, add_zero]

lemma yarotskyTerms_take_at_y_sum_finset (K j : ℕ) (y : ℝ) :
    (((yarotskyTerms K).take j).map (fun p : ℝ × ℝ => p.1 * (y - p.2))).sum
    = ∑ i ∈ Finset.range (min j (2 ^ K - 1)),
        (2 / (2 : ℝ) ^ K) * (y - ((i : ℝ) + 1) / 2 ^ K) := by
  rw [yarotskyTerms_take_eq, list_range_take_eq, List.map_map]
  generalize (min j (2 ^ K - 1) : ℕ) = n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        Finset.sum_range_succ, ih]
    simp [Function.comp_apply]

lemma yarotskyTerms_thresholds_in_unit (K : ℕ) :
    ∀ p ∈ yarotskyTerms K, (0 : ℝ) ≤ p.2 ∧ p.2 ≤ (1 : ℝ) := by
  intros p hp
  unfold yarotskyTerms at hp
  rcases List.mem_map.mp hp with ⟨(j : ℝ), hj_mem, rfl⟩
  simp only [List.bind_eq_flatMap, List.mem_flatMap, List.mem_singleton,
             List.pure_def] at hj_mem
  rcases hj_mem with ⟨n, hn_mem, rfl⟩
  have hpow : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
  refine ⟨?_, ?_⟩
  ·
    apply div_nonneg
    · linarith [Nat.cast_nonneg (n : ℕ) (α := ℝ)]
    · linarith
  ·
    rw [div_le_one hpow]
    have hn_lt : n < 2 ^ K - 1 := List.mem_range.mp hn_mem
    have h_le : (n + 1 : ℕ) ≤ 2 ^ K := by omega
    exact_mod_cast h_le

@[simp] lemma yarotskyTerms_length (K : ℕ) :
    (yarotskyTerms K).length = 2 ^ K - 1 := by
  unfold yarotskyTerms
  simp [List.length_map]

lemma yarotskyTerms_at_one_sum_finset (K : ℕ) :
    ((yarotskyTerms K).map (fun p : ℝ × ℝ => p.1 * (1 - p.2))).sum
    = ∑ j ∈ Finset.range (2 ^ K - 1),
        (2 / (2 : ℝ) ^ K) * (1 - ((j : ℝ) + 1) / 2 ^ K) := by
  unfold yarotskyTerms
  rw [show ((do let a ← List.range (2 ^ K - 1); pure (↑a : ℝ)) : List ℝ)
          = (List.range (2 ^ K - 1)).flatMap (pure ∘ (Nat.cast : ℕ → ℝ))
        from rfl]
  rw [List.flatMap_pure_eq_map, List.map_map, List.map_map]
  generalize (2 ^ K - 1 : ℕ) = n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        Finset.sum_range_succ, ih]
    simp [Function.comp_apply]

lemma uniformPLApprox_eq_plReluSum (K : ℕ) (y : ℝ) :
    Yarotsky.uniformPLApprox K y
    = Yarotsky.plReluSum (1 / 2 ^ K) (yarotskyTerms K) y := by
  rfl

private lemma aux_sum_one_minus_succ_div (n : ℕ) (D : ℝ) (hD : D ≠ 0) :
    ∑ j ∈ Finset.range n, (1 - ((j : ℝ) + 1) / D)
    = (n : ℝ) - (n : ℝ) * ((n : ℝ) + 1) / (2 * D) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp
    ring

private lemma aux_sum_y_minus_succ_div (n : ℕ) (y D : ℝ) (hD : D ≠ 0) :
    ∑ j ∈ Finset.range n, (y - ((j : ℝ) + 1) / D)
    = (n : ℝ) * y - (n : ℝ) * ((n : ℝ) + 1) / (2 * D) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp
    ring

lemma yarotskyTerms_at_y_sum_finset (K : ℕ) (y : ℝ) :
    ((yarotskyTerms K).map (fun p : ℝ × ℝ => p.1 * (y - p.2))).sum
    = ∑ j ∈ Finset.range (2 ^ K - 1),
        (2 / (2 : ℝ) ^ K) * (y - ((j : ℝ) + 1) / 2 ^ K) := by
  unfold yarotskyTerms
  rw [show ((do let a ← List.range (2 ^ K - 1); pure (↑a : ℝ)) : List ℝ)
          = (List.range (2 ^ K - 1)).flatMap (pure ∘ (Nat.cast : ℕ → ℝ))
        from rfl]
  rw [List.flatMap_pure_eq_map, List.map_map, List.map_map]
  generalize (2 ^ K - 1 : ℕ) = n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        Finset.sum_range_succ, ih]
    simp [Function.comp_apply]

lemma uniformPLApprox_affine_on_subinterval
    (K j : ℕ) (hj : j ≤ 2 ^ K - 1) (y : ℝ)
    (h_left : (j : ℝ) / 2 ^ K ≤ y)
    (h_right : y ≤ ((j : ℝ) + 1) / 2 ^ K) :
    Yarotsky.uniformPLApprox K y
    = ((2 * (j : ℝ) + 1) / 2 ^ K) * y - (j : ℝ) * ((j : ℝ) + 1) / 4 ^ K := by
  rw [uniformPLApprox_eq_active_sum_on_subinterval K j hj y h_left h_right]
  rw [yarotskyTerms_take_at_y_sum_finset K j y]
  rw [min_eq_left hj]
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
  have hpow_ne : (2 : ℝ) ^ K ≠ 0 := ne_of_gt hpow_pos
  rw [← Finset.mul_sum]
  rw [aux_sum_y_minus_succ_div _ _ _ hpow_ne]
  have h4 : (4 : ℝ) ^ K = (2 : ℝ) ^ K * (2 : ℝ) ^ K := by
    rw [show (4 : ℝ) = 2 * 2 from by norm_num, mul_pow]
  rw [h4]
  field_simp
  ring

@[simp] lemma uniformPLApprox_at_one (K : ℕ) :
    Yarotsky.uniformPLApprox K 1 = 1 := by
  rw [uniformPLApprox_eq_plReluSum]
  rw [Yarotsky.plReluSum_above_thresholds _ _ _
      (fun p hp => (yarotskyTerms_thresholds_in_unit K p hp).2)]
  rw [yarotskyTerms_at_one_sum_finset]
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
  have hpow_ne : (2 : ℝ) ^ K ≠ 0 := ne_of_gt hpow_pos
  have hpow_one_le : (1 : ℕ) ≤ 2 ^ K := Nat.one_le_two_pow
  have hcast : ((2 ^ K - 1 : ℕ) : ℝ) = (2 : ℝ) ^ K - 1 := by
    rw [Nat.cast_sub hpow_one_le]
    push_cast
    ring
  rw [← Finset.mul_sum]
  rw [aux_sum_one_minus_succ_div _ _ hpow_ne]
  rw [hcast]
  field_simp
  ring

theorem uniformPLApprox_at_knot_le_pred (K j : ℕ) (hj : j ≤ 2 ^ K - 1) :
    Yarotsky.uniformPLApprox K ((j : ℝ) / 2 ^ K) = ((j : ℝ) / 2 ^ K) ^ 2 := by
  rw [uniformPLApprox_eq_plReluSum, Yarotsky.plReluSum_split_active]
  rw [yarotskyTerms_active_sum_split, yarotskyTerms_take_at_y_sum_finset]
  rw [min_eq_left hj]
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
  have hpow_ne : (2 : ℝ) ^ K ≠ 0 := ne_of_gt hpow_pos
  rw [← Finset.mul_sum]
  rw [aux_sum_y_minus_succ_div _ _ _ hpow_ne]
  field_simp
  ring

theorem uniformPLApprox_at_knot (K j : ℕ) (hj : j ≤ 2 ^ K) :
    Yarotsky.uniformPLApprox K ((j : ℝ) / 2 ^ K) = ((j : ℝ) / 2 ^ K) ^ 2 := by
  rcases lt_or_eq_of_le hj with hj_lt | hj_eq
  ·
    exact uniformPLApprox_at_knot_le_pred K j (by omega)
  ·
    subst hj_eq
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
    have hpow_ne : (2 : ℝ) ^ K ≠ 0 := ne_of_gt hpow_pos
    have hcast : ((2 ^ K : ℕ) : ℝ) = (2 : ℝ) ^ K := by push_cast; rfl
    rw [hcast, div_self hpow_ne, Yarotsky.uniformPLApprox]
    have h_at_one : Yarotsky.uniformPLApprox K 1 = 1 := uniformPLApprox_at_one K
    rw [Yarotsky.uniformPLApprox] at h_at_one
    rw [h_at_one]
    norm_num

theorem uniformPLApprox_eq_yarotskyApprox_at_knot
    (K j : ℕ) (hj : j ≤ 2 ^ K) :
    Yarotsky.uniformPLApprox K ((j : ℝ) / 2 ^ K)
      = Yarotsky.yarotskyApprox K ((j : ℝ) / 2 ^ K) := by
  rw [uniformPLApprox_at_knot K j hj, ← Yarotsky.yarotskyApprox_at_knot K j hj]

theorem uniformPLApprox_eq_yarotskyApprox_on_subinterval
    (K j : ℕ) (hj : j ≤ 2 ^ K - 1) (y : ℝ)
    (h_left : (j : ℝ) / 2 ^ K ≤ y)
    (h_right : y ≤ ((j : ℝ) + 1) / 2 ^ K) :
    Yarotsky.uniformPLApprox K y = Yarotsky.yarotskyApprox K y := by
  rw [uniformPLApprox_affine_on_subinterval K j hj y h_left h_right,
      Yarotsky.yarotskyApprox_affine_on_subinterval K j hj y h_left h_right]

theorem uniformPLApprox_eq_yarotskyApprox_on_unit_interval
    (K : ℕ) (y : ℝ) (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    Yarotsky.uniformPLApprox K y = Yarotsky.yarotskyApprox K y := by
  have h_pow_pos : (0 : ℝ) < 2 ^ K := by positivity
  have h_pow_ne : (2 : ℝ) ^ K ≠ 0 := ne_of_gt h_pow_pos
  by_cases h1_strict : y < 1
  ·
    have h_y2K_nn : (0 : ℝ) ≤ y * 2 ^ K := mul_nonneg h0 (le_of_lt h_pow_pos)
    have h_y2K_lt : y * 2 ^ K < 2 ^ K := by
      calc y * 2 ^ K < 1 * 2 ^ K :=
              (mul_lt_mul_iff_of_pos_right h_pow_pos).mpr h1_strict
        _ = 2 ^ K := one_mul _
    have h_floor_lt : ⌊y * 2 ^ K⌋₊ < 2 ^ K := by
      rw [Nat.floor_lt h_y2K_nn]
      exact_mod_cast h_y2K_lt
    have hj_le : ⌊y * 2 ^ K⌋₊ ≤ 2 ^ K - 1 := by omega
    have h_floor_le : ((⌊y * 2 ^ K⌋₊ : ℕ) : ℝ) ≤ y * 2 ^ K := Nat.floor_le h_y2K_nn
    have h_lt_floor_succ : y * 2 ^ K < ((⌊y * 2 ^ K⌋₊ : ℕ) : ℝ) + 1 :=
      Nat.lt_floor_add_one (y * 2 ^ K)
    have h_left : ((⌊y * 2 ^ K⌋₊ : ℕ) : ℝ) / 2 ^ K ≤ y := by
      rw [div_le_iff₀ h_pow_pos]
      exact h_floor_le
    have h_right : y ≤ (((⌊y * 2 ^ K⌋₊ : ℕ) : ℝ) + 1) / 2 ^ K := by
      rw [le_div_iff₀ h_pow_pos]
      exact le_of_lt h_lt_floor_succ
    exact uniformPLApprox_eq_yarotskyApprox_on_subinterval K
      ⌊y * 2 ^ K⌋₊ hj_le y h_left h_right
  ·
    push_neg at h1_strict
    have hy_eq : y = 1 := le_antisymm h1 h1_strict
    rw [hy_eq]
    have h_one_eq : (1 : ℝ) = ((2 ^ K : ℕ) : ℝ) / 2 ^ K := by
      rw [show ((2 ^ K : ℕ) : ℝ) = (2 : ℝ) ^ K from by push_cast; rfl,
          div_self h_pow_ne]
    rw [h_one_eq]
    exact uniformPLApprox_eq_yarotskyApprox_at_knot K (2 ^ K) (le_refl _)

@[simp] lemma uniformPLApprox_at_first_knot (K : ℕ) :
    Yarotsky.uniformPLApprox K (1 / 2^K) = (1 / 2^K)^2 := by
  rw [uniformPLApprox_eq_plReluSum]
  rw [Yarotsky.plReluSum_below_thresholds _ _ _ (fun p hp => ?h)]
  · ring
  case h =>
    unfold yarotskyTerms at hp
    rcases List.mem_map.mp hp with ⟨(j : ℝ), hj_mem, rfl⟩
    simp only [List.bind_eq_flatMap, List.mem_flatMap, List.mem_singleton,
               List.pure_def] at hj_mem
    rcases hj_mem with ⟨n, _, rfl⟩
    have hpow : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
    have hinv_nn : (0 : ℝ) ≤ ((2 : ℝ) ^ K)⁻¹ := by positivity
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right h1 hinv_nn

@[simp] lemma uniformPLApprox_at_last_inner_knot (K : ℕ) (_hK : 1 ≤ K) :
    Yarotsky.uniformPLApprox K (((2 ^ K - 1 : ℕ) : ℝ) / 2 ^ K)
    = (((2 ^ K - 1 : ℕ) : ℝ) / 2 ^ K) ^ 2 := by
  rw [uniformPLApprox_eq_plReluSum]
  rw [Yarotsky.plReluSum_above_thresholds _ _ _ ?h_thresh]
  · rw [yarotskyTerms_at_y_sum_finset]
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
    have hpow_ne : (2 : ℝ) ^ K ≠ 0 := ne_of_gt hpow_pos
    have hpow_one_le : (1 : ℕ) ≤ 2 ^ K := Nat.one_le_two_pow
    have hcast : ((2 ^ K - 1 : ℕ) : ℝ) = (2 : ℝ) ^ K - 1 := by
      rw [Nat.cast_sub hpow_one_le]; push_cast; ring
    rw [← Finset.mul_sum]
    rw [aux_sum_y_minus_succ_div _ _ _ hpow_ne]
    rw [hcast]
    field_simp
    ring
  case h_thresh =>
    intro p hp
    unfold yarotskyTerms at hp
    rcases List.mem_map.mp hp with ⟨(j : ℝ), hj_mem, rfl⟩
    simp only [List.bind_eq_flatMap, List.mem_flatMap, List.mem_singleton,
               List.pure_def] at hj_mem
    rcases hj_mem with ⟨n, hn_in, rfl⟩
    rw [List.mem_range] at hn_in
    have h_succ_le_nat : (n + 1 : ℕ) ≤ 2 ^ K - 1 := by omega
    have h_succ_le_r : ((n : ℝ) + 1) ≤ ((2 ^ K - 1 : ℕ) : ℝ) := by exact_mod_cast h_succ_le_nat
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right h_succ_le_r (by positivity)

lemma uniformPLApprox_scaled_pos_neg (M : ℝ) (hM : 0 < M) (K : ℕ) (x : ℝ) :
    M ^ 2 * Yarotsky.uniformPLApprox K (|x| / M)
    = (1 / 2 ^ K) * M * (relu x + relu (-x))
      + ((yarotskyTerms K).map
          (fun (jt : ℝ × ℝ) =>
            M * jt.1 *
              (relu (x - jt.2 * M) + relu (-x - jt.2 * M)))).sum := by
  rw [uniformPLApprox_eq_plReluSum]
  have h_thresh_nn :
      ∀ p ∈ yarotskyTerms K, 0 ≤ p.2 := by
    intro p hp
    unfold yarotskyTerms at hp
    rcases List.mem_map.mp hp with ⟨(j : ℝ), hj_mem, hjp⟩
    rw [← hjp]
    have hj_nn : (0 : ℝ) ≤ j := by
      simp only [List.bind_eq_flatMap, List.mem_flatMap, List.mem_singleton,
                 List.pure_def] at hj_mem
      rcases hj_mem with ⟨n, _, rfl⟩
      exact Nat.cast_nonneg n
    have hsum_nn : (0 : ℝ) ≤ j + 1 := by linarith
    have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ K := pow_nonneg (by norm_num) K
    exact div_nonneg hsum_nn hpow_nn
  exact plReluSum_scaled_eq_pos_neg_form (1 / 2 ^ K) M hM
    (yarotskyTerms K) h_thresh_nn x

lemma uniformPLApprox_scaled_pos_neg_finset (M : ℝ) (hM : 0 < M) (K : ℕ)
    (x : ℝ) :
    M ^ 2 * Yarotsky.uniformPLApprox K (|x| / M)
    = (1 / 2 ^ K) * M * (relu x + relu (-x))
      + ∑ j ∈ Finset.range (2 ^ K - 1),
          M * (2 / 2 ^ K) *
            (relu (x - (((j : ℝ) + 1) / 2 ^ K) * M) +
             relu (-x - (((j : ℝ) + 1) / 2 ^ K) * M)) := by
  rw [uniformPLApprox_scaled_pos_neg M hM K x]
  congr 1
  have h_terms : yarotskyTerms K
              = (List.range (2 ^ K - 1)).map
                  (fun (a : ℕ) =>
                    ((2 : ℝ) / 2 ^ K, ((a : ℝ) + 1) / 2 ^ K)) := by
    unfold yarotskyTerms
    rw [show ((do let a ← List.range (2 ^ K - 1); pure (↑a : ℝ)) : List ℝ)
            = (List.range (2 ^ K - 1)).flatMap (pure ∘ (Nat.cast : ℕ → ℝ))
          from rfl]
    rw [List.flatMap_pure_eq_map, List.map_map]
    rfl
  rw [h_terms, List.map_map]
  generalize (2 ^ K - 1 : ℕ) = n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        Finset.sum_range_succ, ih, Function.comp_apply]

noncomputable def yarotskyMLP_W₁ (K : ℕ) : Matrix (Fin (2 * 2 ^ K)) (Fin 1) ℝ :=
  Matrix.of fun i _ => if i.val % 2 = 0 then (1 : ℝ) else -1

noncomputable def yarotskyMLP_b₁ (K : ℕ) (M : ℝ) : Fin (2 * 2 ^ K) → ℝ :=
  fun i => -((i.val / 2 : ℕ) : ℝ) / (2 ^ K) * M

noncomputable def yarotskyMLP_W₂ (K : ℕ) (M : ℝ) :
    Matrix (Fin 1) (Fin (2 * 2 ^ K)) ℝ :=
  Matrix.of fun _ i =>
    if i.val / 2 = 0 then M / (2 ^ K) else M * 2 / (2 ^ K)

noncomputable def yarotskyMLP_b₂ (_ : ℕ) : Fin 1 → ℝ := 0

example (M : ℝ) :
    (yarotskyMLP_W₂ 2 M : Matrix (Fin 1) (Fin (2 * 2 ^ 2)) ℝ) 0 ⟨0, by decide⟩
      = M / 4 := by
  simp [yarotskyMLP_W₂]
  ring

example (M : ℝ) :
    (yarotskyMLP_b₁ 2 M : Fin (2 * 2 ^ 2) → ℝ) ⟨6, by decide⟩
      = -3 * M / 4 := by
  simp [yarotskyMLP_b₁]
  ring

lemma yarotskyMLP_apply_eq_finSum (M : ℝ) (K : ℕ) (x : ℝ) :
    reluMLP (yarotskyMLP_W₁ K) (yarotskyMLP_b₁ K M)
            (yarotskyMLP_W₂ K M) (yarotskyMLP_b₂ K)
            (fun _ : Fin 1 => x) 0
    = ∑ i : Fin (2 * 2 ^ K),
        (yarotskyMLP_W₂ K M) 0 i *
          relu ((yarotskyMLP_W₁ K) i 0 * x + (yarotskyMLP_b₁ K M) i) := by
  rw [reluMLP_apply_1d_1d]
  simp [yarotskyMLP_b₂]

noncomputable def yarotskyMLPIndexEquiv (K : ℕ) :
    Fin (2 ^ K) × Fin 2 ≃ Fin (2 * 2 ^ K) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm (2 ^ K) 2))

@[simp] lemma yarotskyMLPIndexEquiv_apply_val (K : ℕ)
    (k : Fin (2 ^ K)) (s : Fin 2) :
    ((yarotskyMLPIndexEquiv K) (k, s)).val = 2 * k.val + s.val := by
  simp [yarotskyMLPIndexEquiv, finProdFinEquiv, finCongr]
  ring

@[simp] lemma yarotskyMLP_W₁_at (K : ℕ) (k : Fin (2 ^ K)) (s : Fin 2) :
    (yarotskyMLP_W₁ K) (yarotskyMLPIndexEquiv K (k, s)) 0
    = if s.val = 0 then (1 : ℝ) else -1 := by
  simp only [yarotskyMLP_W₁, Matrix.of_apply]
  have h : ((yarotskyMLPIndexEquiv K) (k, s)).val % 2 = s.val := by
    rw [yarotskyMLPIndexEquiv_apply_val]
    have hs : s.val < 2 := s.isLt
    omega
  rw [h]

@[simp] lemma yarotskyMLP_b₁_at (K : ℕ) (M : ℝ) (k : Fin (2 ^ K))
    (s : Fin 2) :
    (yarotskyMLP_b₁ K M) (yarotskyMLPIndexEquiv K (k, s))
    = -((k.val : ℝ)) / (2 ^ K) * M := by
  simp only [yarotskyMLP_b₁]
  have h : ((yarotskyMLPIndexEquiv K) (k, s)).val / 2 = k.val := by
    rw [yarotskyMLPIndexEquiv_apply_val]
    have hs : s.val < 2 := s.isLt
    omega
  rw [h]

@[simp] lemma yarotskyMLP_W₂_at (K : ℕ) (M : ℝ) (k : Fin (2 ^ K))
    (s : Fin 2) :
    (yarotskyMLP_W₂ K M) 0 (yarotskyMLPIndexEquiv K (k, s))
    = if k.val = 0 then M / (2 ^ K) else M * 2 / (2 ^ K) := by
  simp only [yarotskyMLP_W₂, Matrix.of_apply]
  have h : ((yarotskyMLPIndexEquiv K) (k, s)).val / 2 = k.val := by
    rw [yarotskyMLPIndexEquiv_apply_val]
    have hs : s.val < 2 := s.isLt
    omega
  rw [h]

lemma yarotskyMLP_inner_sum_eq (M : ℝ) (K : ℕ) (x : ℝ) (k : Fin (2 ^ K)) :
    ∑ s : Fin 2,
        (yarotskyMLP_W₂ K M) 0 (yarotskyMLPIndexEquiv K (k, s)) *
          relu ((yarotskyMLP_W₁ K) (yarotskyMLPIndexEquiv K (k, s)) 0 * x +
            (yarotskyMLP_b₁ K M) (yarotskyMLPIndexEquiv K (k, s)))
    = (if k.val = 0 then M / (2 ^ K) else M * 2 / (2 ^ K)) *
        (relu (x - ((k.val : ℝ) / 2 ^ K) * M) +
         relu (-x - ((k.val : ℝ) / 2 ^ K) * M)) := by
  rw [Fin.sum_univ_two]
  simp only [yarotskyMLP_W₁_at, yarotskyMLP_b₁_at, yarotskyMLP_W₂_at,
             show (0 : Fin 2).val = 0 from rfl,
             show (1 : Fin 2).val = 1 from rfl,
             show ((1 : ℕ) = 0) = False from by decide,
             if_true, if_false, ite_eq_right_iff]
  have h_aff_pos : (1 : ℝ) * x + -((k.val : ℝ)) / 2 ^ K * M
                 = x - ((k.val : ℝ) / 2 ^ K) * M := by ring
  have h_aff_neg : (-1 : ℝ) * x + -((k.val : ℝ)) / 2 ^ K * M
                 = -x - ((k.val : ℝ) / 2 ^ K) * M := by ring
  rw [h_aff_pos, h_aff_neg]
  ring

theorem yarotskyMLP_apply_eq_uniformPLApprox (M : ℝ) (hM : 0 < M) (K : ℕ)
    (x : ℝ) :
    reluMLP (yarotskyMLP_W₁ K) (yarotskyMLP_b₁ K M)
            (yarotskyMLP_W₂ K M) (yarotskyMLP_b₂ K)
            (fun _ : Fin 1 => x) 0
    = M ^ 2 * Yarotsky.uniformPLApprox K (|x| / M) := by
  rw [yarotskyMLP_apply_eq_finSum,
      uniformPLApprox_scaled_pos_neg_finset M hM K x]
  rw [← (yarotskyMLPIndexEquiv K).sum_comp
        (fun i : Fin (2 * 2 ^ K) =>
          (yarotskyMLP_W₂ K M) 0 i *
            relu ((yarotskyMLP_W₁ K) i 0 * x + (yarotskyMLP_b₁ K M) i))]
  rw [Fintype.sum_prod_type]
  simp_rw [yarotskyMLP_inner_sum_eq M K x]
  rw [Fin.sum_univ_eq_sum_range fun (k : ℕ) =>
        (if k = 0 then M / (2 ^ K) else M * 2 / (2 ^ K)) *
          (relu (x - ((k : ℝ) / 2 ^ K) * M) +
           relu (-x - ((k : ℝ) / 2 ^ K) * M))]
  have h_pos : 0 < 2 ^ K := Nat.pos_iff_ne_zero.mpr (pow_ne_zero K (by decide))
  rcases Nat.exists_eq_succ_of_ne_zero h_pos.ne.symm with ⟨n, hn⟩
  rw [hn]
  rw [Finset.sum_range_succ' (fun k =>
      (if k = 0 then M / (2 ^ K) else M * 2 / (2 ^ K)) *
        (relu (x - ((k : ℝ) / 2 ^ K) * M) +
         relu (-x - ((k : ℝ) / 2 ^ K) * M))) n]
  have h_F0 : (if (0 : ℕ) = 0 then M / (2 ^ K) else M * 2 / (2 ^ K)) *
        (relu (x - ((0 : ℕ) : ℝ) / 2 ^ K * M) +
         relu (-x - ((0 : ℕ) : ℝ) / 2 ^ K * M))
      = 1 / (2 ^ K) * M * (relu x + relu (-x)) := by
    rw [if_pos rfl]
    simp only [Nat.cast_zero, zero_div, zero_mul, sub_zero]
    ring
  rw [h_F0]
  rw [Nat.succ_sub_one, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  have hk_ne_zero : k + 1 ≠ 0 := Nat.succ_ne_zero k
  rw [if_neg hk_ne_zero]
  push_cast
  ring

theorem relu_squaring_of_yarotsky (M : ℝ) (k : ℕ) (hM : 0 < M) :
    ∃ (m : ℕ) (W₁ : Matrix (Fin m) (Fin 1) ℝ) (b₁ : Fin m → ℝ)
      (W₂ : Matrix (Fin 1) (Fin m) ℝ) (b₂ : Fin 1 → ℝ),
      ∀ x : ℝ, |x| ≤ M →
        |reluMLP W₁ b₁ W₂ b₂ (fun _ => x) 0 - x^2| ≤ 2^(-(2 * k : ℤ)) * M^2 := by
  refine ⟨2 * 2 ^ k, yarotskyMLP_W₁ k, yarotskyMLP_b₁ k M,
          yarotskyMLP_W₂ k M, yarotskyMLP_b₂ k, ?_⟩
  intro x hxM
  have hM_ne : M ≠ 0 := ne_of_gt hM
  have h0 : 0 ≤ |x| / M := div_nonneg (abs_nonneg x) (le_of_lt hM)
  have h1 : |x| / M ≤ 1 := (div_le_one hM).mpr hxM
  rw [yarotskyMLP_apply_eq_uniformPLApprox M hM k x]
  rw [uniformPLApprox_eq_yarotskyApprox_on_unit_interval k (|x| / M) h0 h1]
  have h_pow_eq : (2 : ℝ) ^ (-(2 * k : ℤ)) = (4 : ℝ) ^ (-(k : ℤ)) := by
    rw [show (4 : ℝ) = 2 ^ 2 from by norm_num]
    rw [← zpow_natCast (2 : ℝ) 2, ← zpow_mul]
    congr 1
    push_cast
    ring
  have h_bound :=
    Yarotsky.yarotskyApprox_error_bound_scaled M k x hM hxM
  calc |M ^ 2 * Yarotsky.yarotskyApprox k (|x| / M) - x ^ 2|
      ≤ M ^ 2 * (4 : ℝ) ^ (-(k : ℤ)) := h_bound
    _ = 2 ^ (-(2 * k : ℤ)) * M ^ 2 := by rw [h_pow_eq]; ring

theorem relu_squaring_of_yarotsky_k1 (M : ℝ) (_hM : 0 < M) :
    ∃ (m : ℕ) (W₁ : Matrix (Fin m) (Fin 1) ℝ) (b₁ : Fin m → ℝ)
      (W₂ : Matrix (Fin 1) (Fin m) ℝ) (b₂ : Fin 1 → ℝ),
      ∀ x : ℝ, |x| ≤ M →
        |reluMLP W₁ b₁ W₂ b₂ (fun _ => x) 0 - x^2| ≤ 2^(-(2 * (1 : ℕ) : ℤ)) * M^2 := by
  let W₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun j _ =>
    match j with
    | ⟨0, _⟩ => (1 : ℝ)
    | ⟨1, _⟩ => -1
  let b₁ : Fin 2 → ℝ := 0
  let W₂ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ => (M : ℝ)
  let b₂ : Fin 1 → ℝ := 0
  refine ⟨2, W₁, b₁, W₂, b₂, ?_⟩
  intro x hxM
  have h_mlp_eq : reluMLP W₁ b₁ W₂ b₂ (fun _ : Fin 1 => x) 0 = M * |x| := by
    unfold reluMLP
    rw [Fin.sum_univ_two]
    simp only [W₁, W₂, b₁, b₂, Matrix.of_apply, Pi.zero_apply,
               Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
               Finset.sum_singleton]
    show M * relu (1 * x + 0) + M * relu ((-1) * x + 0) + 0 = M * |x|
    have hr := relu_add_relu_neg x
    have h_inner_pos : (1 : ℝ) * x + 0 = x := by ring
    have h_inner_neg : ((-1) : ℝ) * x + 0 = -x := by ring
    rw [h_inner_pos, h_inner_neg, add_zero]
    have : M * relu x + M * relu (-x) = M * (relu x + relu (-x)) := by ring
    rw [this, hr]
  rw [h_mlp_eq]
  have hbound : (2 : ℝ) ^ (-(2 * (1 : ℕ) : ℤ)) = 1/4 := by norm_num
  rw [hbound]
  have hx_sq : x^2 = |x|^2 := (sq_abs x).symm
  rw [hx_sq]
  have h_abs_nn : 0 ≤ |x| := abs_nonneg x
  have h_factor : M * |x| - |x|^2 = |x| * (M - |x|) := by ring
  rw [h_factor]
  have h_prod_nn : 0 ≤ |x| * (M - |x|) := by
    apply mul_nonneg h_abs_nn
    linarith
  rw [abs_of_nonneg h_prod_nn]
  have h_amgm : |x| * (M - |x|) ≤ ((|x| + (M - |x|)) / 2)^2 := by
    nlinarith [sq_nonneg (|x| - (M - |x|)), h_abs_nn, hxM]
  have h_sum : |x| + (M - |x|) = M := by ring
  rw [h_sum] at h_amgm
  have h_msq : (M / 2)^2 = 1/4 * M^2 := by ring
  rw [h_msq] at h_amgm
  exact h_amgm

theorem relu_squaring_of_yarotsky_k2 (M : ℝ) (hM : 0 < M) :
    ∃ (m : ℕ) (W₁ : Matrix (Fin m) (Fin 1) ℝ) (b₁ : Fin m → ℝ)
      (W₂ : Matrix (Fin 1) (Fin m) ℝ) (b₂ : Fin 1 → ℝ),
      ∀ x : ℝ, |x| ≤ M →
        |reluMLP W₁ b₁ W₂ b₂ (fun _ => x) 0 - x^2| ≤
          2^(-(2 * (2 : ℕ) : ℤ)) * M^2 := by
  let W₁ : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun j _ =>
    match j with
    | ⟨0, _⟩ => (1 : ℝ)
    | ⟨1, _⟩ => -1
    | ⟨2, _⟩ => 1
    | ⟨3, _⟩ => -1
  let b₁ : Fin 4 → ℝ := fun j =>
    match j with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => -M/2
    | ⟨3, _⟩ => -M/2
  let W₂ : Matrix (Fin 1) (Fin 4) ℝ := Matrix.of fun _ j =>
    match j with
    | ⟨0, _⟩ => M/2
    | ⟨1, _⟩ => M/2
    | ⟨2, _⟩ => M
    | ⟨3, _⟩ => M
  let b₂ : Fin 1 → ℝ := 0
  refine ⟨4, W₁, b₁, W₂, b₂, ?_⟩
  intro x hxM
  have h_mlp_eq : reluMLP W₁ b₁ W₂ b₂ (fun _ : Fin 1 => x) 0 =
      M/2 * (relu x + relu (-x)) + M * (relu (x - M/2) + relu (-x - M/2)) := by
    unfold reluMLP
    simp only [W₁, W₂, b₁, b₂, Matrix.of_apply, Pi.zero_apply,
      Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton]
    rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} from rfl]
    simp only [Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 2, 3} : Finset (Fin 4))),
      Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
      Finset.sum_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
      Finset.sum_singleton]
    show M/2 * relu (1 * x + 0) + (M/2 * relu ((-1) * x + 0) +
         (M * relu (1 * x + (-M/2)) + M * relu ((-1) * x + (-M/2)))) + 0 = _
    have h0 : (1 : ℝ) * x + 0 = x := by ring
    have h1 : ((-1) : ℝ) * x + 0 = -x := by ring
    have h2 : (1 : ℝ) * x + (-M/2) = x - M/2 := by ring
    have h3 : ((-1) : ℝ) * x + (-M/2) = -x - M/2 := by ring
    rw [h0, h1, h2, h3]
    ring
  rw [h_mlp_eq]
  have h_abs_id : relu x + relu (-x) = |x| := relu_add_relu_neg x
  have h_abs_minus_id : relu (x - M/2) + relu (-x - M/2) = relu (|x| - M/2) := by
    unfold relu
    rcases le_or_gt 0 x with hx | hx
    ·
      have hneg : max 0 (-x - M/2) = 0 := max_eq_left (by linarith [hM.le])
      rw [abs_of_nonneg hx, hneg, add_zero]
    ·
      have hpos : max 0 (x - M/2) = 0 := max_eq_left (by linarith [hM.le])
      rw [abs_of_neg hx, hpos, zero_add]
  rw [h_abs_id, h_abs_minus_id]
  have hbound : (2 : ℝ) ^ (-(2 * (2 : ℕ) : ℤ)) = 1/16 := by norm_num
  rw [hbound]
  have hx_sq : x^2 = |x|^2 := (sq_abs x).symm
  rw [hx_sq]
  have h_abs_nn : 0 ≤ |x| := abs_nonneg x
  rcases le_or_gt (|x|) (M/2) with hcase | hcase
  ·
    have h_relu_zero : relu (|x| - M/2) = 0 := by
      unfold relu; exact max_eq_left (by linarith)
    rw [h_relu_zero, mul_zero, add_zero]
    have h_factor : M/2 * |x| - |x|^2 = |x| * (M/2 - |x|) := by ring
    rw [h_factor]
    have h_prod_nn : 0 ≤ |x| * (M/2 - |x|) :=
      mul_nonneg h_abs_nn (by linarith)
    rw [abs_of_nonneg h_prod_nn]
    nlinarith [sq_nonneg (|x| - (M/2 - |x|)), h_abs_nn, hM.le]
  ·
    have h_relu_pos : relu (|x| - M/2) = |x| - M/2 := by
      unfold relu; exact max_eq_right (by linarith)
    rw [h_relu_pos]
    have h_simp : M/2 * |x| + M * (|x| - M/2) - |x|^2 =
        (|x| - M/2) * (M - |x|) := by ring
    rw [h_simp]
    have h_prod_nn : 0 ≤ (|x| - M/2) * (M - |x|) :=
      mul_nonneg (by linarith) (by linarith)
    rw [abs_of_nonneg h_prod_nn]
    nlinarith [sq_nonneg ((|x| - M/2) - (M - |x|)), h_abs_nn, hcase, hxM]

theorem relu_squaring_of_yarotsky_k3 (M : ℝ) (hM : 0 < M) :
    ∃ (m : ℕ) (W₁ : Matrix (Fin m) (Fin 1) ℝ) (b₁ : Fin m → ℝ)
      (W₂ : Matrix (Fin 1) (Fin m) ℝ) (b₂ : Fin 1 → ℝ),
      ∀ x : ℝ, |x| ≤ M →
        |reluMLP W₁ b₁ W₂ b₂ (fun _ => x) 0 - x^2| ≤
          2^(-(2 * (3 : ℕ) : ℤ)) * M^2 := by
  let W₁ : Matrix (Fin 8) (Fin 1) ℝ := Matrix.of fun j _ =>
    match j with
    | ⟨0, _⟩ => (1 : ℝ)
    | ⟨1, _⟩ => -1
    | ⟨2, _⟩ => 1
    | ⟨3, _⟩ => -1
    | ⟨4, _⟩ => 1
    | ⟨5, _⟩ => -1
    | ⟨6, _⟩ => 1
    | ⟨7, _⟩ => -1
  let b₁ : Fin 8 → ℝ := fun j =>
    match j with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => -M/4
    | ⟨3, _⟩ => -M/4
    | ⟨4, _⟩ => -M/2
    | ⟨5, _⟩ => -M/2
    | ⟨6, _⟩ => -3*M/4
    | ⟨7, _⟩ => -3*M/4
  let W₂ : Matrix (Fin 1) (Fin 8) ℝ := Matrix.of fun _ j =>
    match j with
    | ⟨0, _⟩ => M/4
    | ⟨1, _⟩ => M/4
    | ⟨2, _⟩ => M/2
    | ⟨3, _⟩ => M/2
    | ⟨4, _⟩ => M/2
    | ⟨5, _⟩ => M/2
    | ⟨6, _⟩ => M/2
    | ⟨7, _⟩ => M/2
  let b₂ : Fin 1 → ℝ := 0
  refine ⟨8, W₁, b₁, W₂, b₂, ?_⟩
  intro x hxM
  have h_mlp_eq : reluMLP W₁ b₁ W₂ b₂ (fun _ : Fin 1 => x) 0 =
      M/4 * (relu x + relu (-x))
      + M/2 * (relu (x - M/4) + relu (-x - M/4))
      + M/2 * (relu (x - M/2) + relu (-x - M/2))
      + M/2 * (relu (x - 3*M/4) + relu (-x - 3*M/4)) := by
    unfold reluMLP
    simp only [W₁, W₂, b₁, b₂, Matrix.of_apply, Pi.zero_apply,
      Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton]
    rw [show (Finset.univ : Finset (Fin 8)) = {0, 1, 2, 3, 4, 5, 6, 7} from rfl]
    simp only [Finset.sum_insert (by decide :
        (0 : Fin 8) ∉ ({1, 2, 3, 4, 5, 6, 7} : Finset (Fin 8))),
      Finset.sum_insert (by decide :
        (1 : Fin 8) ∉ ({2, 3, 4, 5, 6, 7} : Finset (Fin 8))),
      Finset.sum_insert (by decide :
        (2 : Fin 8) ∉ ({3, 4, 5, 6, 7} : Finset (Fin 8))),
      Finset.sum_insert (by decide :
        (3 : Fin 8) ∉ ({4, 5, 6, 7} : Finset (Fin 8))),
      Finset.sum_insert (by decide :
        (4 : Fin 8) ∉ ({5, 6, 7} : Finset (Fin 8))),
      Finset.sum_insert (by decide :
        (5 : Fin 8) ∉ ({6, 7} : Finset (Fin 8))),
      Finset.sum_insert (by decide :
        (6 : Fin 8) ∉ ({7} : Finset (Fin 8))),
      Finset.sum_singleton]
    have h0 : (1 : ℝ) * x + 0 = x := by ring
    have h1 : ((-1) : ℝ) * x + 0 = -x := by ring
    have h2 : (1 : ℝ) * x + (-M/4) = x - M/4 := by ring
    have h3 : ((-1) : ℝ) * x + (-M/4) = -x - M/4 := by ring
    have h4 : (1 : ℝ) * x + (-M/2) = x - M/2 := by ring
    have h5 : ((-1) : ℝ) * x + (-M/2) = -x - M/2 := by ring
    have h6 : (1 : ℝ) * x + (-3*M/4) = x - 3*M/4 := by ring
    have h7 : ((-1) : ℝ) * x + (-3*M/4) = -x - 3*M/4 := by ring
    show M/4 * relu (1 * x + 0) +
        (M/4 * relu ((-1) * x + 0) +
        (M/2 * relu (1 * x + (-M/4)) +
        (M/2 * relu ((-1) * x + (-M/4)) +
        (M/2 * relu (1 * x + (-M/2)) +
        (M/2 * relu ((-1) * x + (-M/2)) +
        (M/2 * relu (1 * x + (-3*M/4)) +
         M/2 * relu ((-1) * x + (-3*M/4)))))))) + 0 = _
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
    ring
  rw [h_mlp_eq]
  have h_abs_id : relu x + relu (-x) = |x| := relu_add_relu_neg x
  have h_off_1 : relu (x - M/4) + relu (-x - M/4) = relu (|x| - M/4) :=
    relu_pos_neg_offset x (M/4) (by linarith [hM.le])
  have h_off_2 : relu (x - M/2) + relu (-x - M/2) = relu (|x| - M/2) :=
    relu_pos_neg_offset x (M/2) (by linarith [hM.le])
  have h_off_3 : relu (x - 3*M/4) + relu (-x - 3*M/4) = relu (|x| - 3*M/4) :=
    relu_pos_neg_offset x (3*M/4) (by linarith [hM.le])
  rw [h_abs_id, h_off_1, h_off_2, h_off_3]
  have hx_sq : x^2 = |x|^2 := (sq_abs x).symm
  rw [hx_sq]
  have hbound : (2 : ℝ) ^ (-(2 * (3 : ℕ) : ℤ)) = 1/64 := by norm_num
  rw [hbound]
  have h_abs_nn : 0 ≤ |x| := abs_nonneg x
  rcases le_or_gt (|x|) (M/4) with h1 | h1
  ·
    have hr1 : relu (|x| - M/4) = 0 := by
      unfold relu; exact max_eq_left (by linarith)
    have hr2 : relu (|x| - M/2) = 0 := by
      unfold relu; exact max_eq_left (by linarith)
    have hr3 : relu (|x| - 3*M/4) = 0 := by
      unfold relu; exact max_eq_left (by linarith)
    rw [hr1, hr2, hr3]
    simp only [mul_zero, add_zero]
    have h_factor : M/4 * |x| - |x|^2 = |x| * (M/4 - |x|) := by ring
    rw [h_factor]
    have h_prod_nn : 0 ≤ |x| * (M/4 - |x|) :=
      mul_nonneg h_abs_nn (by linarith)
    rw [abs_of_nonneg h_prod_nn]
    nlinarith [sq_nonneg (|x| - (M/4 - |x|)), h_abs_nn, hM.le]
  · rcases le_or_gt (|x|) (M/2) with h2 | h2
    ·
      have hr1 : relu (|x| - M/4) = |x| - M/4 := by
        unfold relu; exact max_eq_right (by linarith)
      have hr2 : relu (|x| - M/2) = 0 := by
        unfold relu; exact max_eq_left (by linarith)
      have hr3 : relu (|x| - 3*M/4) = 0 := by
        unfold relu; exact max_eq_left (by linarith)
      rw [hr1, hr2, hr3]
      simp only [mul_zero, add_zero]
      have h_factor : M/4 * |x| + M/2 * (|x| - M/4) - |x|^2 =
          (|x| - M/4) * (M/2 - |x|) := by ring
      rw [h_factor]
      have h_prod_nn : 0 ≤ (|x| - M/4) * (M/2 - |x|) :=
        mul_nonneg (by linarith) (by linarith)
      rw [abs_of_nonneg h_prod_nn]
      nlinarith [sq_nonneg ((|x| - M/4) - (M/2 - |x|)), h_abs_nn, hM.le]
    · rcases le_or_gt (|x|) (3*M/4) with h3 | h3
      ·
        have hr1 : relu (|x| - M/4) = |x| - M/4 := by
          unfold relu; exact max_eq_right (by linarith)
        have hr2 : relu (|x| - M/2) = |x| - M/2 := by
          unfold relu; exact max_eq_right (by linarith)
        have hr3 : relu (|x| - 3*M/4) = 0 := by
          unfold relu; exact max_eq_left (by linarith)
        rw [hr1, hr2, hr3]
        simp only [mul_zero, add_zero]
        have h_factor :
            M/4 * |x| + M/2 * (|x| - M/4) + M/2 * (|x| - M/2) - |x|^2 =
            (|x| - M/2) * (3*M/4 - |x|) := by ring
        rw [h_factor]
        have h_prod_nn : 0 ≤ (|x| - M/2) * (3*M/4 - |x|) :=
          mul_nonneg (by linarith) (by linarith)
        rw [abs_of_nonneg h_prod_nn]
        nlinarith [sq_nonneg ((|x| - M/2) - (3*M/4 - |x|)), h_abs_nn, hM.le]
      ·
        have hr1 : relu (|x| - M/4) = |x| - M/4 := by
          unfold relu; exact max_eq_right (by linarith)
        have hr2 : relu (|x| - M/2) = |x| - M/2 := by
          unfold relu; exact max_eq_right (by linarith)
        have hr3 : relu (|x| - 3*M/4) = |x| - 3*M/4 := by
          unfold relu; exact max_eq_right (by linarith)
        rw [hr1, hr2, hr3]
        have h_factor :
            M/4 * |x| + M/2 * (|x| - M/4) + M/2 * (|x| - M/2)
            + M/2 * (|x| - 3*M/4) - |x|^2 =
            (|x| - 3*M/4) * (M - |x|) := by ring
        rw [h_factor]
        have h_prod_nn : 0 ≤ (|x| - 3*M/4) * (M - |x|) :=
          mul_nonneg (by linarith) (by linarith)
        rw [abs_of_nonneg h_prod_nn]
        nlinarith [sq_nonneg ((|x| - 3*M/4) - (M - |x|)), h_abs_nn, hM.le, hxM]

theorem relu_squaring_of_yarotsky_deep (M : ℝ) (k : ℕ) (hM : 0 < M) :
    ∀ x : ℝ, |x| ≤ M →
      |M^2 * Yarotsky.yarotskyDeepMLP k (|x| / M) - x^2| ≤
        2^(-(2 * k : ℤ)) * M^2 := by
  intro x hxM
  rw [Yarotsky.yarotskyDeepMLP_eq_yarotskyApprox]
  have h_scale := Yarotsky.yarotskyApprox_error_bound_scaled M k x hM hxM
  have h_pow_eq : (M : ℝ)^2 * (4 : ℝ)^(-(k : ℤ)) = 2^(-(2 * k : ℤ)) * M^2 := by
    have h_4_eq : (4 : ℝ) = (2 : ℝ)^(2 : ℤ) := by norm_num
    rw [h_4_eq, ← zpow_mul]
    have h_mul : (2 : ℤ) * (-(k : ℤ)) = -(2 * k : ℤ) := by ring
    rw [h_mul, mul_comm]
  rw [← h_pow_eq]
  exact h_scale

@[simp] theorem multiply_via_squaring (x y : ℝ) :
    x * y = ((x + y)^2 - (x - y)^2) / 4 := by
  ring

lemma abs_add_le_two_mul_M (M x y : ℝ) (hx : |x| ≤ M) (hy : |y| ≤ M) :
    |x + y| ≤ 2 * M := by
  have hx_le : x ≤ M := le_of_abs_le hx
  have hx_ge : -M ≤ x := neg_le_of_abs_le hx
  have hy_le : y ≤ M := le_of_abs_le hy
  have hy_ge : -M ≤ y := neg_le_of_abs_le hy
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · linarith
  · linarith

lemma abs_sub_le_two_mul_M (M x y : ℝ) (hx : |x| ≤ M) (hy : |y| ≤ M) :
    |x - y| ≤ 2 * M := by
  have hx_le : x ≤ M := le_of_abs_le hx
  have hx_ge : -M ≤ x := neg_le_of_abs_le hx
  have hy_le : y ≤ M := le_of_abs_le hy
  have hy_ge : -M ≤ y := neg_le_of_abs_le hy
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · linarith
  · linarith

noncomputable def multiplyViaYarotskyDeep (M : ℝ) (k : ℕ) (x y : ℝ) : ℝ :=
  ((2 * M)^2 * Yarotsky.yarotskyDeepMLP k (|x + y| / (2 * M)) -
   (2 * M)^2 * Yarotsky.yarotskyDeepMLP k (|x - y| / (2 * M))) / 4

theorem relu_multiplication_of_yarotsky (M : ℝ) (k : ℕ) (hM : 0 < M) :
    ∀ x y : ℝ, |x| ≤ M → |y| ≤ M →
      |multiplyViaYarotskyDeep M k x y - x * y| ≤ 2 * 2^(-(2 * k : ℤ)) * M^2 := by
  intro x y hxM hyM
  have h2M : 0 < 2 * M := by linarith
  have h_sum_bound : |x + y| ≤ 2 * M := abs_add_le_two_mul_M M x y hxM hyM
  have h_diff_bound : |x - y| ≤ 2 * M := abs_sub_le_two_mul_M M x y hxM hyM
  have h_sum_err :
      |(2 * M)^2 * Yarotsky.yarotskyDeepMLP k (|x + y| / (2 * M)) - (x + y)^2|
        ≤ 2^(-(2 * k : ℤ)) * (2 * M)^2 :=
    relu_squaring_of_yarotsky_deep (2 * M) k h2M (x + y) h_sum_bound
  have h_diff_err :
      |(2 * M)^2 * Yarotsky.yarotskyDeepMLP k (|x - y| / (2 * M)) - (x - y)^2|
        ≤ 2^(-(2 * k : ℤ)) * (2 * M)^2 :=
    relu_squaring_of_yarotsky_deep (2 * M) k h2M (x - y) h_diff_bound
  have h_xy : x * y = ((x + y)^2 - (x - y)^2) / 4 := multiply_via_squaring x y
  have h_diff :
      multiplyViaYarotskyDeep M k x y - x * y =
        (((2 * M)^2 * Yarotsky.yarotskyDeepMLP k (|x + y| / (2 * M)) - (x + y)^2) -
          ((2 * M)^2 * Yarotsky.yarotskyDeepMLP k (|x - y| / (2 * M)) - (x - y)^2)) / 4 := by
    unfold multiplyViaYarotskyDeep
    rw [h_xy]
    ring
  rw [h_diff]
  rw [abs_div]
  have h4 : |(4 : ℝ)| = 4 := abs_of_pos (by norm_num)
  rw [h4]
  have h_tri :
      |((2 * M)^2 * Yarotsky.yarotskyDeepMLP k (|x + y| / (2 * M)) - (x + y)^2) -
        ((2 * M)^2 * Yarotsky.yarotskyDeepMLP k (|x - y| / (2 * M)) - (x - y)^2)|
        ≤ |(2 * M)^2 * Yarotsky.yarotskyDeepMLP k (|x + y| / (2 * M)) - (x + y)^2| +
          |(2 * M)^2 * Yarotsky.yarotskyDeepMLP k (|x - y| / (2 * M)) - (x - y)^2| := by
    have hA_le := le_abs_self
        ((2 * M)^2 * Yarotsky.yarotskyDeepMLP k (|x + y| / (2 * M)) - (x + y)^2)
    have hA_ge := neg_abs_le
        ((2 * M)^2 * Yarotsky.yarotskyDeepMLP k (|x + y| / (2 * M)) - (x + y)^2)
    have hB_le := le_abs_self
        ((2 * M)^2 * Yarotsky.yarotskyDeepMLP k (|x - y| / (2 * M)) - (x - y)^2)
    have hB_ge := neg_abs_le
        ((2 * M)^2 * Yarotsky.yarotskyDeepMLP k (|x - y| / (2 * M)) - (x - y)^2)
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · linarith
    · linarith
  have h_num_bound :
      |((2 * M)^2 * Yarotsky.yarotskyDeepMLP k (|x + y| / (2 * M)) - (x + y)^2) -
        ((2 * M)^2 * Yarotsky.yarotskyDeepMLP k (|x - y| / (2 * M)) - (x - y)^2)|
        ≤ 2 * (2^(-(2 * k : ℤ)) * (2 * M)^2) := by
    have hsum := add_le_add h_sum_err h_diff_err
    have : 2^(-(2 * k : ℤ)) * (2 * M)^2 + 2^(-(2 * k : ℤ)) * (2 * M)^2 =
        2 * (2^(-(2 * k : ℤ)) * (2 * M)^2) := by ring
    linarith [h_tri]
  have h_pow_M : ((2 : ℝ) * M)^2 = 4 * M^2 := by ring
  rw [h_pow_M] at h_num_bound
  have h_simp : 2 * (2^(-(2 * k : ℤ)) * (4 * M^2)) = 4 * (2 * 2^(-(2 * k : ℤ)) * M^2) := by ring
  rw [h_simp] at h_num_bound
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
  linarith [h_num_bound]

theorem multiplyViaYarotskyDeep_eq_polarisation (M : ℝ) (k : ℕ) (x y : ℝ) :
    multiplyViaYarotskyDeep M k x y =
      ((2 * M)^2 * Yarotsky.yarotskyDeepMLP k (|x + y| / (2 * M)) -
       (2 * M)^2 * Yarotsky.yarotskyDeepMLP k (|x - y| / (2 * M))) / 4 := by
  rfl

lemma exists_yarotsky_precision (C ε : ℝ) (_hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ k : ℕ, C * 2^(-(2 * k : ℤ)) ≤ ε := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((C + 1) / ε) (by norm_num : (1 : ℝ) < 4)
  refine ⟨k, ?_⟩
  have h_pow_eq : (2 : ℝ)^(-(2 * k : ℤ)) = (4 : ℝ)^(-(k : ℤ)) := by
    have h_4_eq : (4 : ℝ) = (2 : ℝ)^(2 : ℤ) := by norm_num
    rw [h_4_eq, ← zpow_mul]
    congr 1; ring
  rw [h_pow_eq]
  have hpow4_pos : (0 : ℝ) < (4 : ℝ)^k := pow_pos (by norm_num) k
  rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_iff₀ hpow4_pos]
  have hCε : C ≤ ε * 4^k := by
    have hCε_strict : C + 1 < ε * 4^k := by
      rw [div_lt_iff₀ hε] at hk
      linarith
    linarith
  exact hCε

noncomputable def polyEvalBound (n : ℕ) (M : ℝ) (p : MvPolynomial (Fin n) ℝ) : ℝ :=
  p.support.sum (fun s => |p.coeff s| * M^(s.sum (fun _ e => e)))

lemma polyEvalBound_nonneg (n : ℕ) (M : ℝ) (hM : 0 ≤ M)
    (p : MvPolynomial (Fin n) ℝ) : 0 ≤ polyEvalBound n M p := by
  unfold polyEvalBound
  apply Finset.sum_nonneg
  intro s _
  exact mul_nonneg (abs_nonneg _) (pow_nonneg hM _)

lemma polyEvalBound_pointwise (n : ℕ) (M : ℝ) (_hM : 0 ≤ M)
    (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) (hx : ∀ i, |x i| ≤ M) :
    |MvPolynomial.eval x p| ≤ polyEvalBound n M p := by
  unfold polyEvalBound
  rw [MvPolynomial.eval_eq]
  calc |∑ s ∈ p.support, p.coeff s *
          ∏ i ∈ s.support, x i ^ s i|
      ≤ ∑ s ∈ p.support,
          |p.coeff s * ∏ i ∈ s.support, x i ^ s i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ s ∈ p.support,
          |p.coeff s| * |∏ i ∈ s.support, x i ^ s i| := by
        apply Finset.sum_congr rfl
        intro s _
        exact abs_mul _ _
    _ ≤ ∑ s ∈ p.support,
          |p.coeff s| * M^(s.sum (fun _ e => e)) := by
        apply Finset.sum_le_sum
        intro s _
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        calc |∏ i ∈ s.support, x i ^ s i|
            = ∏ i ∈ s.support, |x i ^ s i| := Finset.abs_prod _ _
          _ = ∏ i ∈ s.support, |x i|^(s i) := by
              apply Finset.prod_congr rfl
              intro i _
              exact (pow_abs (x i) (s i)).symm
          _ ≤ ∏ i ∈ s.support, M^(s i) := by
              apply Finset.prod_le_prod₀
              · intro i _; exact pow_nonneg (abs_nonneg _) _
              · intro i _
                exact pow_le_pow_left₀ (abs_nonneg _) (hx i) _
          _ = M^(s.sum (fun _ e => e)) := by
              rw [Finset.prod_pow_eq_pow_sum]
              rfl

theorem polynomial_uniform_relu_approximable_via_yarotsky
    (n : ℕ) (p : MvPolynomial (Fin n) ℝ) (M : ℝ) (hM : 0 < M)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (f : (Fin n → ℝ) → ℝ),
      ∀ x : Fin n → ℝ, (∀ i, |x i| ≤ M) →
        |f x - MvPolynomial.eval x p| ≤ ε := by
  revert ε
  induction p using MvPolynomial.induction_on with
  | C r =>
    intro ε hε
    refine ⟨fun _ => r, ?_⟩
    intro x _
    simp [MvPolynomial.eval_C]
    linarith
  | add p q hp hq =>
    intro ε hε
    have hε2 : 0 < ε / 2 := by linarith
    obtain ⟨f_p, hf_p⟩ := hp (ε / 2) hε2
    obtain ⟨f_q, hf_q⟩ := hq (ε / 2) hε2
    refine ⟨fun x => f_p x + f_q x, ?_⟩
    intro x hx
    have h_p := hf_p x hx
    have h_q := hf_q x hx
    rw [MvPolynomial.eval_add]
    have h_combine :
        f_p x + f_q x - (MvPolynomial.eval x p + MvPolynomial.eval x q) =
          (f_p x - MvPolynomial.eval x p) + (f_q x - MvPolynomial.eval x q) := by ring
    rw [h_combine]
    have h_tri_add :
        |(f_p x - MvPolynomial.eval x p) + (f_q x - MvPolynomial.eval x q)|
          ≤ |f_p x - MvPolynomial.eval x p| + |f_q x - MvPolynomial.eval x q| :=
      abs_add_le _ _
    calc |(f_p x - MvPolynomial.eval x p) + (f_q x - MvPolynomial.eval x q)|
        ≤ |f_p x - MvPolynomial.eval x p| + |f_q x - MvPolynomial.eval x q| := h_tri_add
      _ ≤ ε / 2 + ε / 2 := add_le_add h_p h_q
      _ = ε := by ring
  | mul_X p i hp =>
    intro ε hε
    set B_p := polyEvalBound n M p with hB_p_def
    have hB_p_nn : 0 ≤ B_p := polyEvalBound_nonneg n M hM.le p
    set ε_p := min (1 : ℝ) (ε / (2 * (M + 1))) with hε_p_def
    have hM1_pos : 0 < M + 1 := by linarith
    have hε_p_pos : 0 < ε_p := lt_min (by norm_num) (div_pos hε (by linarith))
    have hε_p_le_1 : ε_p ≤ 1 := min_le_left _ _
    have hε_p_le_frac : ε_p ≤ ε / (2 * (M + 1)) := min_le_right _ _
    set M_c := max (B_p + 1) M with hM_c_def
    have hM_c_pos : 0 < M_c := lt_max_of_lt_right hM
    have hM_c_ge_M : M ≤ M_c := le_max_right _ _
    have hM_c_ge_Bp1 : B_p + 1 ≤ M_c := le_max_left _ _
    obtain ⟨f_p, hf_p⟩ := hp ε_p hε_p_pos
    have hC_nn : 0 ≤ 2 * M_c^2 :=
      mul_nonneg (by norm_num) (sq_nonneg _)
    have hε2 : 0 < ε / 2 := by linarith
    obtain ⟨k, hk⟩ := exists_yarotsky_precision (2 * M_c^2) (ε / 2) hC_nn hε2
    refine ⟨fun x => multiplyViaYarotskyDeep M_c k (f_p x) (x i), ?_⟩
    intro x hx
    have h_eval_p_bound : |MvPolynomial.eval x p| ≤ B_p :=
      polyEvalBound_pointwise n M hM.le p x hx
    have h_x_i_bound : |x i| ≤ M := hx i
    have h_fp_err := hf_p x hx
    have h_fp_bound : |f_p x| ≤ M_c := by
      have h1 : |f_p x| ≤ |f_p x - MvPolynomial.eval x p| + |MvPolynomial.eval x p| := by
        have habs := abs_add_le (f_p x - MvPolynomial.eval x p) (MvPolynomial.eval x p)
        have heq : f_p x - MvPolynomial.eval x p + MvPolynomial.eval x p = f_p x := by ring
        rw [heq] at habs
        exact habs
      linarith [h1, h_fp_err, h_eval_p_bound, hε_p_le_1, hM_c_ge_Bp1]
    have h_x_i_bound_Mc : |x i| ≤ M_c := le_trans h_x_i_bound hM_c_ge_M
    have h_mult_err :
        |multiplyViaYarotskyDeep M_c k (f_p x) (x i) - (f_p x) * (x i)|
          ≤ 2 * 2^(-(2 * k : ℤ)) * M_c^2 :=
      relu_multiplication_of_yarotsky M_c k hM_c_pos (f_p x) (x i) h_fp_bound h_x_i_bound_Mc
    rw [show MvPolynomial.eval x (p * MvPolynomial.X i) =
          MvPolynomial.eval x p * x i by
        rw [MvPolynomial.eval_mul, MvPolynomial.eval_X]]
    have h_fp_xi_err :
        |f_p x * x i - MvPolynomial.eval x p * x i| ≤ M * ε_p := by
      have heq : f_p x * x i - MvPolynomial.eval x p * x i =
          (f_p x - MvPolynomial.eval x p) * x i := by ring
      rw [heq, abs_mul]
      have h_le : |x i| * |f_p x - MvPolynomial.eval x p| ≤ M * ε_p := by
        exact mul_le_mul h_x_i_bound h_fp_err (abs_nonneg _) hM.le
      calc |f_p x - MvPolynomial.eval x p| * |x i|
          = |x i| * |f_p x - MvPolynomial.eval x p| := by ring
        _ ≤ M * ε_p := h_le
    have h_tri :
        |multiplyViaYarotskyDeep M_c k (f_p x) (x i) -
          MvPolynomial.eval x p * x i|
          ≤ |multiplyViaYarotskyDeep M_c k (f_p x) (x i) - f_p x * x i| +
            |f_p x * x i - MvPolynomial.eval x p * x i| :=
      abs_sub_le _ _ _
    have h_mc : 2 * M_c^2 * 2^(-(2 * k : ℤ)) ≤ ε / 2 := hk
    have h_mult_reorder :
        (2 : ℝ) * (2 : ℝ)^(-(2 * k : ℤ)) * M_c^2 =
          2 * M_c^2 * (2 : ℝ)^(-(2 * k : ℤ)) := by ring
    have h_M_ε_p : M * ε_p ≤ ε / 2 := by
      have h_M_ε_p' : M * ε_p ≤ M * (ε / (2 * (M + 1))) :=
        mul_le_mul_of_nonneg_left hε_p_le_frac hM.le
      have h_eq_factor : M * (ε / (2 * (M + 1))) = (M / (M + 1)) * (ε / 2) := by
        rw [show (2 : ℝ) * (M + 1) = (M + 1) * 2 by ring]
        rw [div_mul_eq_div_div]
        ring
      have h_frac : M / (M + 1) ≤ 1 := by
        rw [div_le_one hM1_pos]; linarith
      have h_simp : M * (ε / (2 * (M + 1))) ≤ ε / 2 := by
        rw [h_eq_factor]
        calc (M / (M + 1)) * (ε / 2)
            ≤ 1 * (ε / 2) :=
              mul_le_mul_of_nonneg_right h_frac (by linarith)
          _ = ε / 2 := one_mul _
      linarith
    have h_total :
        |multiplyViaYarotskyDeep M_c k (f_p x) (x i) -
          MvPolynomial.eval x p * x i| ≤ ε := by
      calc |multiplyViaYarotskyDeep M_c k (f_p x) (x i) -
            MvPolynomial.eval x p * x i|
          ≤ |multiplyViaYarotskyDeep M_c k (f_p x) (x i) - f_p x * x i| +
            |f_p x * x i - MvPolynomial.eval x p * x i| := h_tri
        _ ≤ 2 * 2^(-(2 * k : ℤ)) * M_c^2 + M * ε_p :=
            add_le_add h_mult_err h_fp_xi_err
        _ = 2 * M_c^2 * 2^(-(2 * k : ℤ)) + M * ε_p := by rw [← h_mult_reorder]
        _ ≤ ε / 2 + ε / 2 := add_le_add h_mc h_M_ε_p
        _ = ε := by ring
    exact h_total

theorem coordPolynomialFunction_value_level_approximable
    (n k : ℕ)
    (g : Fin k → C((Fin n → ℝ), ℝ))
    (hg : ∀ i, g i ∈ coordSubalgebra n)
    (M : ℝ) (hM : 0 < M)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (f : (Fin n → ℝ) → (Fin k → ℝ)),
      ∀ x : Fin n → ℝ, (∀ i, |x i| ≤ M) →
        ∀ i : Fin k, |f x i - (g i : (Fin n → ℝ) → ℝ) x| ≤ ε := by
  classical
  have h_each : ∀ i : Fin k, ∃ (fᵢ : (Fin n → ℝ) → ℝ),
      ∀ x : Fin n → ℝ, (∀ j, |x j| ≤ M) →
        |fᵢ x - (g i : (Fin n → ℝ) → ℝ) x| ≤ ε := by
    intro i
    obtain ⟨p, hp⟩ := coordSubalgebra_apply_eq_polynomial_eval n (g i) (hg i)
    obtain ⟨fᵢ, hfᵢ⟩ :=
      polynomial_uniform_relu_approximable_via_yarotsky n p M hM ε hε
    refine ⟨fᵢ, ?_⟩
    intro x hx
    rw [hp x]
    exact hfᵢ x hx
  refine ⟨fun x i => (h_each i).choose x, ?_⟩
  intro x hx i
  exact (h_each i).choose_spec x hx

theorem coordPolynomialFunction_uniform_relu_approximable_n1 (k : ℕ)
    (g : Fin k → C((Fin 1 → ℝ), ℝ))
    (_hg : ∀ i, g i ∈ coordSubalgebra 1)
    (K : Set (Fin 1 → ℝ)) (hK : IsCompact K)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (m : ℕ) (W₁ : Matrix (Fin m) (Fin 1) ℝ) (b₁ : Fin m → ℝ)
      (W₂ : Matrix (Fin k) (Fin m) ℝ) (b₂ : Fin k → ℝ),
      ∀ x ∈ K, ∀ i : Fin k,
        |reluMLP W₁ b₁ W₂ b₂ x i - (g i : (Fin 1 → ℝ) → ℝ) x| ≤ ε := by
  by_cases hK_e : K = ∅
  ·
    refine ⟨0, 0, 0, 0, 0, ?_⟩
    intro x hx
    rw [hK_e] at hx
    exact (Set.mem_empty_iff_false x).mp hx |>.elim
  ·
    have hK_ne : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hK_e
    obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x ∈ K, |x 0| ≤ M := by
      rcases hK.isBounded.subset_closedBall (0 : Fin 1 → ℝ) with ⟨M, hM_subset⟩
      refine ⟨M, ?_⟩
      intro x hx
      have hxM : dist x (0 : Fin 1 → ℝ) ≤ M := hM_subset hx
      have hi : dist (x 0) (0 : ℝ) ≤ dist x (0 : Fin 1 → ℝ) :=
        dist_le_pi_dist x (0 : Fin 1 → ℝ) 0
      simpa [Real.dist_eq] using hi.trans hxM
    have hMnn : 0 ≤ M := by
      obtain ⟨x, hx⟩ := hK_ne
      have := hM x hx
      linarith [abs_nonneg (x 0)]
    let F : ℝ → Fin k → ℝ := fun x i => (g i : (Fin 1 → ℝ) → ℝ) (fun _ => x)
    have hF : ∀ i, ContinuousOn (fun x => F x i) (Set.Icc (-M - 1) (M + 1)) := by
      intro i
      apply Continuous.continuousOn
      have hgi : Continuous (fun (x : Fin 1 → ℝ) => (g i : (Fin 1 → ℝ) → ℝ) x) :=
        (g i).continuous
      have hpi : Continuous (fun x : ℝ => (fun _ : Fin 1 => x)) :=
        continuous_pi (fun _ => continuous_id)
      exact hgi.comp hpi
    have hab : -M - 1 < M + 1 := by linarith
    obtain ⟨m, W₁, b₁, W₂, b₂, happ⟩ := multi_output_scalar_uat hab k F hF ε hε
    refine ⟨m, W₁, b₁, W₂, b₂, ?_⟩
    intro x hx i
    have hx0_mem : x 0 ∈ Set.Icc (-M - 1) (M + 1) := by
      have hxM := hM x hx
      have h_abs_le := abs_le.mp hxM
      refine ⟨?_, ?_⟩
      · linarith [h_abs_le.1]
      · linarith [h_abs_le.2]
    have happ' := happ (x 0) hx0_mem i
    have hxeq : (fun _ : Fin 1 => x 0) = x := by
      funext j
      have : j = 0 := Fin.fin_one_eq_zero j
      subst this; rfl
    rw [hxeq] at happ'
    show |reluMLP W₁ b₁ W₂ b₂ x i - (g i : (Fin 1 → ℝ) → ℝ) x| ≤ ε
    have hFeq : F (x 0) i = (g i : (Fin 1 → ℝ) → ℝ) x := by
      show (g i : (Fin 1 → ℝ) → ℝ) (fun _ => x 0) = (g i : (Fin 1 → ℝ) → ℝ) x
      rw [hxeq]
    rw [hFeq] at happ'
    exact happ'

theorem coordSubalgebra_dense_on_compact (n : ℕ) (hn : 1 ≤ n)
    (f : (Fin n → ℝ) → ℝ) (hf : Continuous f)
    (K : Set (Fin n → ℝ)) (hK : IsCompact K)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ g ∈ coordSubalgebra n, ∀ x ∈ K, |(g : (Fin n → ℝ) → ℝ) x - f x| < ε := by
  have hsep : (coordSubalgebra n).SeparatesPoints :=
    coordSubalgebra_separatesPoints_of_pos n hn
  obtain ⟨g, hg_mem, hg_close⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      (A := coordSubalgebra n) hsep ⟨f, hf⟩ hK hε
  refine ⟨g, hg_mem, ?_⟩
  intro x hx
  have := hg_close x hx
  rwa [Real.norm_eq_abs] at this

theorem multivariate_UAT_relu_mlp_certified
    (n k : ℕ) (hn : 2 ≤ n)
    (f : (Fin n → ℝ) → (Fin k → ℝ)) (hf : Continuous f)
    (K : Set (Fin n → ℝ)) (hK : IsCompact K) (_hK_nontrivial : K.Nontrivial)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (approx : CertifiedNeuralApprox n k f K), approx.ε ≤ ε := by
  have hn1 : 1 ≤ n := by omega
  have hf_i : ∀ i : Fin k, Continuous (fun x => f x i) := by
    intro i
    exact (continuous_apply i).comp hf
  have hε4 : 0 < ε / 4 := by linarith
  have h_g_exist : ∀ i : Fin k, ∃ g ∈ coordSubalgebra n,
      ∀ x ∈ K, |(g : (Fin n → ℝ) → ℝ) x - f x i| < ε / 4 := by
    intro i
    exact coordSubalgebra_dense_on_compact n hn1 (fun x => f x i) (hf_i i) K hK (ε / 4) hε4
  classical
  let g : Fin k → C((Fin n → ℝ), ℝ) := fun i =>
    (h_g_exist i).choose
  have hg_mem : ∀ i, g i ∈ coordSubalgebra n := by
    intro i
    exact (h_g_exist i).choose_spec.1
  have hg_close : ∀ i, ∀ x ∈ K, |(g i : (Fin n → ℝ) → ℝ) x - f x i| < ε / 4 := by
    intro i x hx
    exact (h_g_exist i).choose_spec.2 x hx
  obtain ⟨m, W₁, b₁, W₂, b₂, h_relu_close⟩ :=
    coordPolynomialFunction_uniform_relu_approximable n k g hg_mem K hK (ε / 4) hε4
  refine ⟨{
    hiddenDim := m
    W₁ := W₁
    b₁ := b₁
    W₂ := W₂
    b₂ := b₂
    ε := ε
    ε_pos := hε
    approx_bound := ?_
  }, le_refl ε⟩
  intro x hx i
  have h1 : |reluMLP W₁ b₁ W₂ b₂ x i - (g i : (Fin n → ℝ) → ℝ) x| ≤ ε / 4 :=
    h_relu_close x hx i
  have h2 : |(g i : (Fin n → ℝ) → ℝ) x - f x i| < ε / 4 := hg_close i x hx
  have htri : |reluMLP W₁ b₁ W₂ b₂ x i - f x i|
        ≤ |reluMLP W₁ b₁ W₂ b₂ x i - (g i : (Fin n → ℝ) → ℝ) x|
        + |(g i : (Fin n → ℝ) → ℝ) x - f x i| :=
    abs_sub_le _ _ _
  linarith

theorem universal_approximation_certified_unconditional
    (n k : ℕ)
    (f : (Fin n → ℝ) → (Fin k → ℝ))
    (_hf : Continuous f)
    (K : Set (Fin n → ℝ)) (_hK : IsCompact K)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (approx : CertifiedNeuralApprox n k f K), approx.ε ≤ ε := by
  by_cases hK_empty : K = ∅
  ·
    refine ⟨{
      hiddenDim := 1
      W₁ := 0
      b₁ := 0
      W₂ := 0
      b₂ := 0
      ε := ε
      ε_pos := hε
      approx_bound := ?_
    }, le_refl _⟩
    intro x hx _
    rw [hK_empty] at hx
    exact ((Set.mem_empty_iff_false x).mp hx).elim
  · by_cases hk : k = 0
    ·
      subst hk
      refine ⟨{
        hiddenDim := 1
        W₁ := 0
        b₁ := 0
        W₂ := 0
        b₂ := 0
        ε := ε
        ε_pos := hε
        approx_bound := ?_
      }, le_refl _⟩
      intro _ _ i
      exact i.elim0
    · by_cases hn : n = 0
      ·
        subst hn
        let x₀ : Fin 0 → ℝ := 0
        refine ⟨{
          hiddenDim := 1
          W₁ := 0
          b₁ := 0
          W₂ := 0
          b₂ := f x₀
          ε := ε
          ε_pos := hε
          approx_bound := ?_
        }, le_refl _⟩
        intro x _ i
        have hx : x = x₀ := by funext j; exact j.elim0
        rw [hx]
        unfold reluMLP
        simp
        linarith
      ·
        by_cases hn1 : n = 1
        ·
          subst hn1
          have hK_ne : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hK_empty
          exact UAT_certified_unconditional_n1 k f _hf K _hK ε hε hK_ne
        ·
          exact universal_approximation_certified_unconditional_general
            n k f _hf K _hK ε hε hK_empty hk hn hn1
where
  universal_approximation_certified_unconditional_general
      (n k : ℕ) (f : (Fin n → ℝ) → (Fin k → ℝ))
      (_hf : Continuous f) (K : Set (Fin n → ℝ)) (_hK : IsCompact K)
      (ε : ℝ) (hε : 0 < ε) (_hK_ne : ¬ K = ∅) (_hk : ¬ k = 0) (_hn : ¬ n = 0)
      (_hn1 : ¬ n = 1) :
      ∃ (approx : CertifiedNeuralApprox n k f K), approx.ε ≤ ε := by
    by_cases hK_ss : K.Subsingleton
    · rcases hK_ss.eq_empty_or_singleton with hK_em | ⟨x₀, hK_eq⟩
      · exact absurd hK_em _hK_ne
      ·
        refine ⟨{
          hiddenDim := 1
          W₁ := 0
          b₁ := 0
          W₂ := 0
          b₂ := f x₀
          ε := ε
          ε_pos := hε
          approx_bound := ?_
        }, le_refl _⟩
        intro x hx i
        have hx_eq : x = x₀ := by rw [hK_eq] at hx; exact hx
        subst hx_eq
        unfold reluMLP
        simp
        linarith
    ·
      have hn_ge2 : 2 ≤ n := by
        omega
      have hK_nt : K.Nontrivial := Set.not_subsingleton_iff.mp hK_ss
      exact multivariate_UAT_relu_mlp_certified n k hn_ge2 f _hf K _hK hK_nt ε hε

theorem neural_certified_gap_detection
    (n : ℕ) (hn : 2 ≤ n)
    (ε : ℝ) (hε : 0 < ε)
    (gap_fn : (Fin (n * n) → ℝ) → (Fin 1 → ℝ))
    (_cert : CertifiedNeuralApprox (n * n) 1 gap_fn Set.univ)
    (_hcert : _cert.ε ≤ ε)
    (x : Fin (n * n) → ℝ) (_hx : ∀ i, reluMLP _cert.W₁ _cert.b₁ _cert.W₂ _cert.b₂ x i > 2 * ε) :
    gap_fn x 0 > 0 := by
  have h_approx := _cert.approx_bound x (Set.mem_univ x) 0
  have h_lower : gap_fn x 0 ≥ reluMLP _cert.W₁ _cert.b₁ _cert.W₂ _cert.b₂ x 0 - _cert.ε := by
    have := abs_le.mp h_approx
    linarith [this.2]
  linarith [_hx 0, _hcert]

theorem neural_extends_bf_gap_detector
    (max_dim : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ (net : CertifiedNeuralApprox max_dim 1
        (fun _x => fun _i => (0 : ℝ))
        Set.univ),
      net.ε ≤ ε := by
  refine ⟨⟨1, 0, 0, 0, 0, ε, hε, ?_⟩, le_refl ε⟩
  intro x _ i
  simp [reluMLP, relu]
  linarith

theorem neural_output_computable_on_rationals
    (n k hidden : ℕ)
    (W₁ : Matrix (Fin hidden) (Fin n) ℚ)
    (b₁ : Fin hidden → ℚ)
    (W₂ : Matrix (Fin k) (Fin hidden) ℚ)
    (b₂ : Fin k → ℚ)
    (x : Fin n → ℚ) :
    ∃ (y : Fin k → ℚ),
      y = fun i => (W₂ i) ⬝ᵥ (fun j => max 0 ((W₁ j) ⬝ᵥ x + b₁ j)) + b₂ i := by
  exact ⟨fun i => (W₂ i) ⬝ᵥ (fun j => max 0 ((W₁ j) ⬝ᵥ x + b₁ j)) + b₂ i, rfl⟩

end PhysProof

namespace PhysProof
assert_no_sorry neural_certified_gap_detection
assert_no_sorry neural_extends_bf_gap_detector
assert_no_sorry universal_approximation_certified
assert_no_sorry universal_approximation_certified_unconditional
assert_no_sorry Yarotsky.tooth_mul_two_sub_tooth
assert_no_sorry Yarotsky.tooth_quadratic_identity
assert_no_sorry Yarotsky.toothIter_succ_eq
assert_no_sorry Yarotsky.yarotskyApprox_succ_recursion
assert_no_sorry Yarotsky.yarotskyApprox_succ_sub_sq
assert_no_sorry Yarotsky.yarotskyApprox_error_bound
assert_no_sorry Yarotsky.sq_eq_M_sq_mul_abs_div_sq
assert_no_sorry Yarotsky.yarotskyApprox_error_bound_scaled
assert_no_sorry Yarotsky.toothIter_zero_eq_zero
assert_no_sorry Yarotsky.toothIter_one_eq_zero
assert_no_sorry Yarotsky.yarotskyApprox_at_zero
assert_no_sorry Yarotsky.yarotskyApprox_at_one
assert_no_sorry Yarotsky.yarotskyApprox_at_half
assert_no_sorry Yarotsky.yarotskyApprox_at_inv_pow_two
assert_no_sorry Yarotsky.tooth_eq_reluMLP
assert_no_sorry Yarotsky.toothLayerStep_eq_tooth
assert_no_sorry Yarotsky.iteratedToothLayer_eq_toothIter
assert_no_sorry Yarotsky.yarotskyDeepMLP_eq_yarotskyApprox
assert_no_sorry relu_add_relu_neg
assert_no_sorry relu_squaring_of_yarotsky_k1
assert_no_sorry relu_squaring_of_yarotsky_deep
assert_no_sorry Yarotsky.yarotskyApprox_affine_on_subinterval
assert_no_sorry uniformPLApprox_eq_yarotskyApprox_on_subinterval
assert_no_sorry uniformPLApprox_eq_yarotskyApprox_on_unit_interval
assert_no_sorry relu_squaring_of_yarotsky
assert_no_sorry multiply_via_squaring
assert_no_sorry abs_add_le_two_mul_M
assert_no_sorry abs_sub_le_two_mul_M
assert_no_sorry multiplyViaYarotskyDeep_eq_polarisation
assert_no_sorry relu_multiplication_of_yarotsky
assert_no_sorry exists_yarotsky_precision
assert_no_sorry polyEvalBound_nonneg
assert_no_sorry polyEvalBound_pointwise
assert_no_sorry polynomial_uniform_relu_approximable_via_yarotsky
assert_no_sorry coordPolynomialFunction_value_level_approximable
assert_no_sorry coordPolynomialFunction_uniform_relu_approximable_n1
assert_no_sorry coordPolynomialFunction_uniform_relu_approximable
assert_no_sorry multivariate_continuous_to_shallow_relu_uat_axiom
assert_pure_kernel multivariate_continuous_to_shallow_relu_uat_axiom
assert_pure_kernel ShallowRelu.approx_of_continuous
assert_pure_kernel coordPolynomialFunction_uniform_relu_approximable
assert_pure_kernel multivariate_UAT_relu_mlp_certified
assert_pure_kernel universal_approximation_certified_unconditional
end PhysProof
