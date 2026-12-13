import PhysProof.QuantumInfo.DPI

/-! Quantum Strong Subadditivity — SSA, subadditivity, Araki–Lieb, and mutual information. -/

set_option linter.style.longLine false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

noncomputable section

open scoped BigOperators ComplexOrder Matrix MatrixOrder Kronecker RealInnerProductSpace

section StrongSubadditivity

variable {a b c d₁ d₂ d₃ : Type*}
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
  [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂] [Fintype d₃] [DecidableEq d₃]

private theorem ker_uniform_prod_traceLeft_le [Nonempty a] (ρ : MState (a × b)) :
    ((MState.uniform : MState a).prod ρ.traceLeft).M.ker ≤ ρ.M.ker := by
  let n : ℝ := (Fintype.card a : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hker_of_re0 : ∀ (w : EuclideanSpace ℂ (a × b)),
      (star w.ofLp ⬝ᵥ ρ.m.mulVec w.ofLp).re = 0 → w ∈ ρ.M.ker := by
    intro w h0
    rw [HermitianMat.ker, LinearMap.mem_ker]
    have hge := posSemidef_dot_nonneg ρ.psd w.ofLp
    have hdot : star w.ofLp ⬝ᵥ ρ.m.mulVec w.ofLp = 0 :=
      Complex.ext h0 (Complex.le_def.mp hge).2.symm
    have hsqrt_sq : ρ.M.sqrt.mat * ρ.M.sqrt.mat = ρ.m := by
      simpa [HermitianMat.mat_pow, sq] using congrArg HermitianMat.mat (HermitianMat.sqrt_sq ρ.nonneg)
    have hsq_norm : star (ρ.M.sqrt.mat.mulVec w.ofLp) ⬝ᵥ ρ.M.sqrt.mat.mulVec w.ofLp = 0 := by
      calc star (ρ.M.sqrt.mat.mulVec w.ofLp) ⬝ᵥ ρ.M.sqrt.mat.mulVec w.ofLp
        _ = (star w.ofLp ᵥ* ρ.M.sqrt.matᴴ) ⬝ᵥ ρ.M.sqrt.mat.mulVec w.ofLp := by rw [Matrix.star_mulVec]
        _ = (star w.ofLp ᵥ* ρ.M.sqrt.mat) ⬝ᵥ ρ.M.sqrt.mat.mulVec w.ofLp := by rw [ρ.M.sqrt.H.eq]
        _ = star w.ofLp ⬝ᵥ ρ.M.sqrt.mat.mulVec (ρ.M.sqrt.mat.mulVec w.ofLp) :=
            (Matrix.dotProduct_mulVec _ _ _).symm
        _ = star w.ofLp ⬝ᵥ (ρ.M.sqrt.mat * ρ.M.sqrt.mat).mulVec w.ofLp := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hsqrt_sq, hdot]
    have hsv0 : ρ.M.sqrt.mat.mulVec w.ofLp = 0 := by
      funext p
      have hsum0 : ∑ q : a × b, ‖ρ.M.sqrt.mat.mulVec w.ofLp q‖ ^ 2 = 0 := by
        have hre := congrArg Complex.re hsq_norm
        simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.zero_re] at hre
        have ht : ∀ q : a × b, (star (ρ.M.sqrt.mat.mulVec w.ofLp q) * ρ.M.sqrt.mat.mulVec w.ofLp q).re =
            ‖ρ.M.sqrt.mat.mulVec w.ofLp q‖ ^ 2 := fun q => by
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
        simpa only [ht] using hre
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum0 p (Finset.mem_univ p)))
    apply WithLp.ofLp_injective 2
    change ρ.m.mulVec w.ofLp = 0
    rw [← hsqrt_sq, ← Matrix.mulVec_mulVec, hsv0, Matrix.mulVec_zero]
  intro v hv
  have hslice_ker : ∀ x : a, WithLp.toLp 2 (fun y : b => v.ofLp (x, y)) ∈ ρ.traceLeft.M.ker := by
    intro x
    rw [HermitianMat.ker, LinearMap.mem_ker]
    apply WithLp.ofLp_injective 2
    funext y
    have hxy := congrFun (congrArg WithLp.ofLp (LinearMap.mem_ker.mp hv)) (x, y)
    change (∑ p : a × b, ((MState.uniform : MState a).m ⊗ₖ ρ.traceLeft.m) (x, y) p * v.ofLp p) = 0 at hxy
    simp only [Fintype.sum_prod_type, Matrix.kronecker_apply] at hxy
    have hu : ∀ x' : a, (MState.uniform : MState a).m x x' = if x = x' then ((n⁻¹ : ℝ) : ℂ) else 0 := fun x' => by
      simp [MState.uniform, MState.ofClassical, MState.m, HermitianMat.diagonal_mat,
        Matrix.diagonal_apply, ProbDistribution.uniform_def, n]
    simp_rw [hu] at hxy
    have hsum : (∑ x' : a, ∑ y' : b, (if x = x' then ((n⁻¹ : ℝ) : ℂ) else 0) * ρ.traceLeft.m y y' * v.ofLp (x', y')) =
        ((n⁻¹ : ℝ) : ℂ) * (ρ.traceLeft.m.mulVec (fun y' => v.ofLp (x, y')) y) := by
      have hx' : ∀ x' : a,
          (∑ y' : b, (if x = x' then ((n⁻¹ : ℝ) : ℂ) else 0) * ρ.traceLeft.m y y' * v.ofLp (x', y')) =
          if x' = x then ((n⁻¹ : ℝ) : ℂ) * (ρ.traceLeft.m.mulVec (fun y' => v.ofLp (x, y')) y) else 0 := fun x' => by
        by_cases h : x' = x
        · subst h
          simp only [ite_true, Matrix.mulVec, dotProduct, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y' _ => by ring
        · simp [h, Ne.symm h]
      simp_rw [hx']; simp
    rw [hsum] at hxy
    exact (mul_eq_zero.mp hxy).resolve_left (Complex.ofReal_ne_zero.mpr (inv_ne_zero hn.ne'))
  have hpiece_ker : ∀ x : a,
      WithLp.toLp 2 (fun p : a × b => if p.1 = x then v.ofLp (x, p.2) else 0) ∈ ρ.M.ker := by
    intro x
    let u : b → ℂ := fun y => v.ofLp (x, y)
    have htr0 : star u ⬝ᵥ ρ.traceLeft.m.mulVec u = 0 := by
      have hu : ρ.traceLeft.m.mulVec u = 0 := congrArg WithLp.ofLp (LinearMap.mem_ker.mp (hslice_ker x))
      rw [hu, dotProduct_zero]
    have hsum : star u ⬝ᵥ ρ.traceLeft.m.mulVec u =
        ∑ k : a, star (fun p : a × b => if p.1 = k then u p.2 else 0) ⬝ᵥ
          ρ.m.mulVec (fun p : a × b => if p.1 = k then u p.2 else 0) := by
      have hL : star u ⬝ᵥ ρ.traceLeft.m.mulVec u =
          ∑ k : a, ∑ y : b, ∑ y' : b, star (u y) * ρ.m (k, y) (k, y') * u y' := by
        simp only [dotProduct, Matrix.mulVec, MState.m, MState.traceLeft_M, HermitianMat.traceLeft_mat,
          Matrix.traceLeft_apply, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
        calc (∑ y : b, ∑ y' : b, ∑ k : a, star (u y) * (ρ.m (k, y) (k, y') * u y'))
          _ = ∑ y : b, ∑ k : a, ∑ y' : b, star (u y) * ρ.m (k, y) (k, y') * u y' := by
              refine Finset.sum_congr rfl fun y _ => Finset.sum_comm.trans ?_
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun y' _ => by ring
          _ = ∑ k : a, ∑ y : b, ∑ y' : b, star (u y) * ρ.m (k, y) (k, y') * u y' := Finset.sum_comm
      rw [hL]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single k (fun x1 _ hx1 => Finset.sum_eq_zero fun y _ => by simp [hx1])
        (fun h => absurd (Finset.mem_univ k) h)]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [ite_true, Finset.mul_sum]
      rw [Finset.sum_eq_single k (fun x2 _ hx2 => Finset.sum_eq_zero fun y' _ => by simp [hx2])
        (fun h => absurd (Finset.mem_univ k) h)]
      refine Finset.sum_congr rfl fun y' _ => by simp only [ite_true]; ring
    have hre0 : ∑ k : a, (star (fun p : a × b => if p.1 = k then u p.2 else 0) ⬝ᵥ
        ρ.m.mulVec (fun p : a × b => if p.1 = k then u p.2 else 0)).re = 0 := by
      have hre := congrArg Complex.re (hsum.symm.trans htr0)
      simpa only [Complex.re_sum, Complex.zero_re] using hre
    have hx_re := (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
      (Complex.le_def.mp (posSemidef_dot_nonneg ρ.psd _)).1).mp hre0 x (Finset.mem_univ x)
    exact hker_of_re0 (WithLp.toLp 2 (fun p : a × b => if p.1 = x then u p.2 else 0)) hx_re
  have hv_sum : v = ∑ x : a, WithLp.toLp 2 (fun p : a × b => if p.1 = x then v.ofLp (x, p.2) else 0) := by
    apply WithLp.ofLp_injective 2
    funext ⟨x, y⟩
    simp only [WithLp.ofLp_sum, Finset.sum_apply]
    simp
  rw [hv_sum]
  exact Submodule.sum_mem _ fun x _ => hpiece_ker x

private theorem relative_inner_uniform_prod_traceLeft [Nonempty a] (ρ : MState (a × b)) :
    ⟪ρ.M, ρ.M.log - ((MState.uniform : MState a).prod ρ.traceLeft).M.log⟫ =
      Sᵥₙ ρ.traceLeft - Sᵥₙ ρ + Real.log (Fintype.card a : ℝ) := by
  let n : ℝ := (Fintype.card a : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  let Ia : HermitianMat a ℂ := n⁻¹ • 1
  have hIa : (MState.uniform : MState a).M = Ia := by
    apply HermitianMat.ext
    ext x y
    simp only [MState.uniform, MState.coe_ofClassical, HermitianMat.diagonal_mat,
      Matrix.diagonal_apply, Ia, HermitianMat.mat_smul, HermitianMat.mat_one,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, ProbDistribution.uniform_def, n]
    by_cases h : x = y <;> simp [h]
  have hlog_prod : ((MState.uniform : MState a).prod ρ.traceLeft).M.log =
      ((1 : HermitianMat a ℂ) ⊗ₖ ρ.traceLeft.M.log) +
      ((1 : HermitianMat a ℂ) ⊗ₖ (ρ.traceLeft.M.cfc (fun x => if x = 0 then 0 else Real.log n⁻¹))) := by
    change ((MState.uniform : MState a).M ⊗ₖ ρ.traceLeft.M).log = _
    rw [hIa]
    let UB := ρ.traceLeft.M.H.eigenvectorUnitary
    let W : 𝐔[a × b] := ⟨(1 : Matrix a a ℂ) ⊗ₖ UB.val,
      Matrix.kronecker_mem_unitary (one_mem _) UB.2⟩
    have hdiag : Ia ⊗ₖ ρ.traceLeft.M =
        (HermitianMat.diagonal ℂ (fun p : a × b => n⁻¹ * ρ.traceLeft.M.H.eigenvalues p.2)).conj W.val := by
      apply HermitianMat.ext
      rw [HermitianMat.kronecker_mat, HermitianMat.conj_apply_mat, HermitianMat.diagonal_mat]
      simp only [Ia, HermitianMat.mat_smul, HermitianMat.mat_one]
      have hsB : ρ.traceLeft.M.mat = UB.val * Matrix.diagonal (fun j => (ρ.traceLeft.M.H.eigenvalues j : ℂ)) * UB.valᴴ := by
        simpa [UB, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
          ρ.traceLeft.M.H.spectral_theorem
      have h1 : (1 : Matrix a a ℂ) = (1 : Matrix a a ℂ) * (1 : Matrix a a ℂ) * (1 : Matrix a a ℂ)ᴴ := by simp
      have hW : W.val = (1 : Matrix a a ℂ) ⊗ₖ UB.val := rfl
      rw [hW, Matrix.conjTranspose_kronecker, Matrix.smul_kronecker]
      conv_lhs => rw [h1]; rw [hsB]
      rw [Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul, ← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2
      ext ⟨i, x⟩ ⟨j, y⟩
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.kronecker_apply, Matrix.diagonal_apply,
        Matrix.one_apply, Prod.mk.injEq, Complex.ofReal_mul]
      by_cases h1' : i = j <;> by_cases h2' : x = y <;> simp [h1', h2']
    rw [hdiag, HermitianMat.log, HermitianMat.cfc_conj_unitary, HermitianMat.cfc_diagonal]
    apply HermitianMat.ext
    rw [HermitianMat.conj_apply_mat, HermitianMat.diagonal_mat, HermitianMat.mat_add,
      HermitianMat.kronecker_mat, HermitianMat.kronecker_mat, HermitianMat.log,
      HermitianMat.cfc_mat_eq, HermitianMat.cfc_mat_eq, HermitianMat.mat_one]
    have hW : W.val = (1 : Matrix a a ℂ) ⊗ₖ UB.val := rfl
    rw [hW, Matrix.conjTranspose_kronecker, ← Matrix.kronecker_add, ← Matrix.add_mul, ← Matrix.mul_add]
    have h1 : (1 : Matrix a a ℂ) = (1 : Matrix a a ℂ) * (1 : Matrix a a ℂ) * (1 : Matrix a a ℂ)ᴴ := by simp
    conv_rhs => rw [h1]
    rw [Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]
    congr 2
    ext ⟨i, x⟩ ⟨j, y⟩
    simp only [Matrix.kronecker_apply, Matrix.diagonal_apply, Matrix.add_apply, Matrix.one_apply,
      Prod.mk.injEq, Function.comp_apply]
    by_cases h1' : i = j <;> by_cases h2' : x = y
    · subst h1'; subst h2'
      simp only [true_and, ↓reduceIte, one_mul, ← Complex.ofReal_add]
      congr 1
      by_cases h0 : ρ.traceLeft.M.H.eigenvalues x = 0
      · rw [h0]; simp
      · simp only [h0, ↓reduceIte]
        rw [Real.log_mul (inv_ne_zero hn.ne') h0, add_comm]
    · simp [h1', h2']
    · simp [h1', h2']
    · simp [h1', h2']
  have htr_id : ∀ (X : HermitianMat b ℂ),
      ⟪ρ.M, (1 : HermitianMat a ℂ) ⊗ₖ X⟫ = ⟪ρ.traceLeft.M, X⟫ := fun X => by
    rw [HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace]
    apply congrArg Complex.re
    simp only [HermitianMat.kronecker_mat, HermitianMat.mat_one, MState.traceLeft_M,
      HermitianMat.traceLeft_mat, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.kronecker_apply, Matrix.one_apply, Matrix.traceLeft_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [Finset.sum_mul]
    calc (∑ i : a, ∑ i' : a, ∑ j' : b,
          ρ.M.mat (i, j) (i', j') * ((if i' = i then (1 : ℂ) else 0) * X.mat j' j))
      _ = ∑ i : a, ∑ j' : b, ρ.M.mat (i, j) (i, j') * X.mat j' j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i
            (fun i' _ hi' => Finset.sum_eq_zero fun j' _ => by simp [hi'])
            (fun h => absurd (Finset.mem_univ i) h)]
          simp only [↓reduceIte, one_mul]
      _ = ∑ j' : b, ∑ i : a, ρ.M.mat (i, j) (i, j') * X.mat j' j := Finset.sum_comm
  have hlog_self : ⟪ρ.M, ρ.M.log⟫ = -Sᵥₙ ρ := by
    rw [Sᵥₙ_eq_neg_trace_log, HermitianMat.inner_comm]; ring
  have hlog_left : ⟪ρ.traceLeft.M, ρ.traceLeft.M.log⟫ = -Sᵥₙ ρ.traceLeft := by
    rw [Sᵥₙ_eq_neg_trace_log, HermitianMat.inner_comm]; ring
  have hsupp : ⟪ρ.traceLeft.M, ρ.traceLeft.M.cfc (fun x => if x = 0 then 0 else Real.log n⁻¹)⟫ =
      Real.log n⁻¹ := by
    rw [HermitianMat.inner_eq_re_trace, HermitianMat.trace_mul_cfc]
    have ht : ∀ j : b, ρ.traceLeft.M.H.eigenvalues j *
        (if ρ.traceLeft.M.H.eigenvalues j = 0 then 0 else Real.log n⁻¹) =
        ρ.traceLeft.M.H.eigenvalues j * Real.log n⁻¹ := fun j => by
      by_cases h0 : ρ.traceLeft.M.H.eigenvalues j = 0
      · simp only [h0, ↓reduceIte, zero_mul]
      · simp only [h0, ↓reduceIte]
    simp_rw [ht, ← Finset.sum_mul, HermitianMat.sum_eigenvalues_eq_trace, ρ.traceLeft.tr, one_mul]
  rw [HermitianMat.inner_sub_left, hlog_prod, HermitianMat.inner_add_right, htr_id, htr_id,
    hlog_self, hlog_left, hsupp, Real.log_inv]
  ring

private theorem qRelativeEnt_relabel (ρ σ : MState a) (f : b ≃ a) :
    qRelativeEnt (ρ.relabel f) (σ.relabel f) = qRelativeEnt ρ σ := by
  let P : Matrix b a ℂ := Matrix.of fun i j => if f i = j then 1 else 0
  have hP : Pᴴ * P = 1 := by
    ext i j
    simp only [P, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    have h1 : ∀ k : b, star (if f k = i then (1 : ℂ) else 0) * (if f k = j then 1 else 0) =
        if k = f.symm i then (if i = j then 1 else 0) else 0 := fun k => by
      by_cases hk : k = f.symm i
      · subst hk
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      · have hne : f k ≠ i := fun h => hk (f.injective (by simp [h]))
        simp [hk, hne]
    simp_rw [h1]; simp
  have hconj : ∀ (τ : MState a), τ.relabel f = τ.conj_isometry P hP := fun τ => by
    apply MState.ext_m
    ext i j
    simp only [MState.relabel_m, Matrix.submatrix_apply, MState.conj_isometry, MState.m,
      HermitianMat.conj_apply_mat, Matrix.mul_apply, Matrix.conjTranspose_apply, P, Matrix.of_apply]
    have h1 : ∀ x : a,
        (∑ y : a, (if f i = y then (1 : ℂ) else 0) * τ.m y x) * star (if f j = x then (1 : ℂ) else 0) =
        if x = f j then τ.m (f i) (f j) else 0 := fun x => by
      have hy : ∀ y : a, (if f i = y then (1 : ℂ) else 0) * τ.m y x =
          if y = f i then τ.m (f i) x else 0 := fun y => by
        by_cases h : y = f i
        · subst h; simp
        · simp [h, Ne.symm h]
      simp_rw [hy]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      by_cases hx : x = f j
      · subst hx; simp
      · simp [hx, Ne.symm hx]
    simp_rw [h1]; simp
  rw [hconj ρ, hconj σ]
  exact qRelativeEnt_isometry ρ σ P hP

theorem Sᵥₙ_strong_subadditivity (ρ : MState (d₁ × d₂ × d₃)) :
    Sᵥₙ ρ + Sᵥₙ ρ.traceLeft.traceRight ≤ Sᵥₙ ρ.assoc'.traceRight + Sᵥₙ ρ.traceLeft := by
  have : Nonempty d₁ := by
    by_contra h
    rw [not_nonempty_iff] at h
    have htr := ρ.tr
    rw [← HermitianMat.sum_eigenvalues_eq_trace, Finset.univ_eq_empty, Finset.sum_empty] at htr
    norm_num at htr
  have : Nonempty d₃ := by
    by_contra h
    rw [not_nonempty_iff] at h
    have htr := ρ.tr
    rw [← HermitianMat.sum_eigenvalues_eq_trace, Finset.univ_eq_empty, Finset.sum_empty] at htr
    norm_num at htr
  let A : MState ((d₁ × d₂) × d₃) := ρ.assoc'
  let B : MState ((d₁ × d₂) × d₃) := ((MState.uniform : MState d₁).prod ρ.traceLeft).assoc'
  have hB_tr : B.traceRight = (MState.uniform : MState d₁).prod ρ.traceLeft.traceRight := by
    apply MState.ext_m
    ext ⟨i, j⟩ ⟨i', j'⟩
    simp only [B, MState.traceRight_M, MState.m, MState.assoc', MState.relabel_m, MState.prod,
      HermitianMat.traceRight_mat, HermitianMat.kronecker_mat, Matrix.traceRight_apply,
      Matrix.submatrix_apply, Equiv.prodAssoc_apply, Matrix.kronecker_apply]
    rw [← Finset.mul_sum]
  have hA_tr_left : A.traceRight.traceLeft = ρ.traceLeft.traceRight := MState.traceRight_left_assoc' ρ
  have hdpi := qRelativeEnt_traceRight_le A B
  have hR_eq : qRelativeEnt A B =
      ENNReal.ofReal (Sᵥₙ ρ.traceLeft - Sᵥₙ ρ + Real.log (Fintype.card d₁ : ℝ)) := by
    change qRelativeEnt (ρ.relabel (Equiv.prodAssoc d₁ d₂ d₃))
      (((MState.uniform : MState d₁).prod ρ.traceLeft).relabel (Equiv.prodAssoc d₁ d₂ d₃)) = _
    rw [qRelativeEnt_relabel ρ ((MState.uniform : MState d₁).prod ρ.traceLeft) (Equiv.prodAssoc d₁ d₂ d₃)]
    unfold qRelativeEnt
    have hk := ker_uniform_prod_traceLeft_le ρ
    simp only [hk, ↓reduceIte]
    rw [relative_inner_uniform_prod_traceLeft ρ]
  have hL_eq : qRelativeEnt A.traceRight B.traceRight =
      ENNReal.ofReal (Sᵥₙ ρ.traceLeft.traceRight - Sᵥₙ ρ.assoc'.traceRight + Real.log (Fintype.card d₁ : ℝ)) := by
    rw [hB_tr, ← hA_tr_left]
    unfold qRelativeEnt
    have hk := ker_uniform_prod_traceLeft_le A.traceRight
    simp only [hk, ↓reduceIte]
    rw [relative_inner_uniform_prod_traceLeft A.traceRight, hA_tr_left]
  rw [hL_eq, hR_eq] at hdpi
  have hR_nn : 0 ≤ Sᵥₙ ρ.traceLeft - Sᵥₙ ρ + Real.log (Fintype.card d₁ : ℝ) := by
    rw [← relative_inner_uniform_prod_traceLeft ρ]
    exact relative_inner_nonneg ρ _ (ker_uniform_prod_traceLeft_le ρ)
  have hle := (ENNReal.ofReal_le_ofReal_iff hR_nn).mp hdpi
  linarith

theorem qcmi_nonneg (ρ : MState (d₁ × d₂ × d₃)) : 0 ≤ qcmi ρ := by
  unfold qcmi
  linarith [Sᵥₙ_strong_subadditivity ρ]

theorem qMutualInfo_strong_subadditivity (ρ : MState (d₁ × d₂ × d₃)) :
    qMutualInfo ρ.assoc'.traceRight ≤ qMutualInfo ρ := by
  unfold qMutualInfo
  rw [MState.traceRight_left_assoc', MState.traceRight_right_assoc']
  linarith [Sᵥₙ_strong_subadditivity ρ]

theorem Sᵥₙ_subadditivity (ρ : MState (a × b)) :
    Sᵥₙ ρ ≤ Sᵥₙ ρ.traceRight + Sᵥₙ ρ.traceLeft := by
  have : Nonempty a := by
    by_contra h
    rw [not_nonempty_iff] at h
    have htr := ρ.tr
    rw [← HermitianMat.sum_eigenvalues_eq_trace, Finset.univ_eq_empty, Finset.sum_empty] at htr
    norm_num at htr
  let f : (a × Unit × b) ≃ (a × b) :=
    { toFun := fun p => (p.1, p.2.2)
      invFun := fun p => (p.1, (), p.2)
      left_inv := fun ⟨_, (), _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  let τ : MState (a × Unit × b) := ρ.relabel f
  have hssa := Sᵥₙ_strong_subadditivity τ
  have hSτ : Sᵥₙ τ = Sᵥₙ ρ := Sᵥₙ_relabel ρ f
  have hS_mid : Sᵥₙ τ.traceLeft.traceRight = 0 := by
    unfold Sᵥₙ Hₛ
    have htr : τ.traceLeft.traceRight.M.H.eigenvalues () = 1 := by
      have h := HermitianMat.sum_eigenvalues_eq_trace τ.traceLeft.traceRight.M
      rw [τ.traceLeft.traceRight.tr, Fintype.sum_unique] at h
      exact h
    rw [Fintype.sum_unique]
    change Real.negMulLog (τ.traceLeft.traceRight.M.H.eigenvalues ()) = 0
    rw [htr]
    simp [Real.negMulLog]
  have hS_left : Sᵥₙ τ.traceLeft = Sᵥₙ ρ.traceLeft := by
    let g : (Unit × b) ≃ b := Equiv.uniqueProd b Unit
    have heq : τ.traceLeft = ρ.traceLeft.relabel g := by
      apply MState.ext_m
      ext ⟨u, y⟩ ⟨u', y'⟩
      cases u; cases u'; rfl
    rw [heq]
    exact Sᵥₙ_relabel ρ.traceLeft g
  have hS_right : Sᵥₙ τ.assoc'.traceRight = Sᵥₙ ρ.traceRight := by
    let g : (a × Unit) ≃ a := Equiv.prodUnique a Unit
    have heq : τ.assoc'.traceRight = ρ.traceRight.relabel g := by
      apply MState.ext_m
      ext ⟨x, u⟩ ⟨x', u'⟩
      cases u; cases u'; rfl
    rw [heq]
    exact Sᵥₙ_relabel ρ.traceRight g
  linarith

theorem Sᵥₙ_triangle_ineq_one_way (ρ : MState (a × b)) :
    Sᵥₙ ρ.traceRight ≤ Sᵥₙ ρ.traceLeft + Sᵥₙ ρ := by
  let ψ : Ket ((a × b) × (a × b)) := ρ.purify
  let f : (a × (b × (a × b))) ≃ ((a × b) × (a × b)) := (Equiv.prodAssoc a b (a × b)).symm
  let ψ' : Ket (a × (b × (a × b))) :=
    ⟨fun p => ψ (f p), (f.sum_comp (fun x => ‖ψ x‖ ^ 2)).trans ψ.normalized'⟩
  have hpure_eq : MState.pure ψ' = (MState.pure ψ).relabel f := by
    apply MState.ext_m
    ext p q; rfl
  let σ : MState (b × (a × b)) := (MState.pure ψ').traceLeft
  have hSσ : Sᵥₙ σ = Sᵥₙ ρ.traceRight := by
    have hpart := Sᵥₙ_of_partial_eq ψ'
    have htrR : (MState.pure ψ').traceRight = ρ.traceRight := by
      apply MState.ext_m
      ext i j
      have hpur := congrArg (fun τ : MState (a × b) => τ.traceRight.m i j) ρ.purify_spec
      change (∑ p : b × (a × b), ψ' (i, p) * star (ψ' (j, p))) = ρ.traceRight.m i j
      rw [← hpur]
      change (∑ p : b × (a × b), ψ ((i, p.1), p.2) * star (ψ ((j, p.1), p.2))) =
        ∑ k : b, ∑ r : a × b, ψ ((i, k), r) * star (ψ ((j, k), r))
      exact Fintype.sum_prod_type _
    rw [← htrR]
    exact hpart
  have hσR : σ.traceRight = ρ.traceLeft := by
    apply MState.ext_m
    ext i j
    have hpur := congrArg (fun τ : MState (a × b) => τ.traceLeft.m i j) ρ.purify_spec
    rw [← hpur]
    change (∑ r : a × b, ∑ k : a, ψ ((k, i), r) * star (ψ ((k, j), r))) =
      ∑ k : a, ∑ r : a × b, ψ ((k, i), r) * star (ψ ((k, j), r))
    exact Finset.sum_comm
  have hσL : Sᵥₙ σ.traceLeft = Sᵥₙ ρ := by
    have hL : σ.traceLeft = (MState.pure ψ).traceLeft := by
      apply MState.ext_m
      ext r s
      change (∑ k : b, ∑ i : a, ψ ((i, k), r) * star (ψ ((i, k), s))) =
        ∑ p : a × b, ψ (p, r) * star (ψ (p, s))
      rw [Finset.sum_comm]
      exact (Fintype.sum_prod_type (fun p : a × b => ψ (p, r) * star (ψ (p, s)))).symm
    rw [hL, Sᵥₙ_of_partial_eq ψ, ρ.purify_spec]
  have hsub := Sᵥₙ_subadditivity σ
  rw [hSσ, hσR, hσL] at hsub
  exact hsub

end StrongSubadditivity
