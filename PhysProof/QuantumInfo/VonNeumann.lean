import PhysProof.QuantumInfo.MState

/-! Von Neumann Entropy and Mutual Information — Spectral definition, invariances, continuity. -/

set_option linter.style.longLine false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

noncomputable section

open scoped BigOperators ComplexOrder Matrix MatrixOrder RealInnerProductSpace

def Sᵥₙ {d : Type*} [Fintype d] [DecidableEq d] (ρ : MState d) : ℝ :=
  Hₛ ρ.spectrum

def qMutualInfo {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : MState (a × b)) : ℝ :=
  Sᵥₙ ρ.traceRight + Sᵥₙ ρ.traceLeft - Sᵥₙ ρ

def qcmi {a b c : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] (ρ : MState (a × b × c)) : ℝ :=
  Sᵥₙ ρ.assoc'.traceRight + Sᵥₙ ρ.traceLeft - Sᵥₙ ρ - Sᵥₙ ρ.traceLeft.traceRight

section VonNeumannProps

variable {d e a b c : Type*}
  [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c]

theorem Sᵥₙ_nonneg (ρ : MState d) : 0 ≤ Sᵥₙ ρ :=
  Hₛ_nonneg ρ.spectrum

theorem Sᵥₙ_le_log_d (ρ : MState d) : Sᵥₙ ρ ≤ Real.log (Finset.univ.card (α := d)) :=
  Hₛ_le_log_card ρ.spectrum

theorem Sᵥₙ_unit_zero (ρ : MState Unit) : Sᵥₙ ρ = 0 := by
  apply le_antisymm _ (Sᵥₙ_nonneg ρ)
  simpa using Sᵥₙ_le_log_d ρ

theorem Sᵥₙ_of_pure_zero (ψ : Ket d) : Sᵥₙ (MState.pure ψ) = 0 := by
  obtain ⟨i₀, hi₀⟩ := MState.spectrum_pure_eq_constant ψ
  rw [Sᵥₙ, hi₀, Hₛ_constant_eq_zero]

private theorem roots_prod_X_sub_C_fun {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∏ x ∈ s, (Polynomial.X - Polynomial.C (f x))).roots = s.val.map f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hne : (Polynomial.X - Polynomial.C (f a)) * ∏ x ∈ s, (Polynomial.X - Polynomial.C (f x)) ≠ 0 := by
      apply mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      exact Finset.prod_ne_zero_iff.mpr fun x _ => Polynomial.X_sub_C_ne_zero _
    rw [Polynomial.roots_mul hne, Polynomial.roots_X_sub_C, ih, Finset.insert_val_of_notMem ha,
      Multiset.map_cons, Multiset.singleton_add]

theorem Sᵥₙ_ofClassical (p : ProbDistribution d) : Sᵥₙ (MState.ofClassical p) = Hₛ p := by
  have hperm : Multiset.map (MState.ofClassical p).M.H.eigenvalues Finset.univ.val =
      Multiset.map (fun x : d => (p x : ℝ)) Finset.univ.val := by
    have hcp : (MState.ofClassical p).m.charpoly =
        ∏ x : d, (Polynomial.X - Polynomial.C ((p x : ℝ) : ℂ)) := by
      change (Matrix.diagonal (fun x : d => ((p x : ℝ) : ℂ))).charpoly = _
      exact Matrix.charpoly_diagonal _
    have hroots := (MState.ofClassical p).M.H.roots_charpoly_eq_eigenvalues
    rw [hcp, roots_prod_X_sub_C_fun] at hroots
    have h1 : Multiset.map Complex.ofReal (Multiset.map (MState.ofClassical p).M.H.eigenvalues Finset.univ.val) =
        Multiset.map Complex.ofReal (Multiset.map (fun x : d => (p x : ℝ)) Finset.univ.val) := by
      rw [Multiset.map_map, Multiset.map_map]
      exact hroots.symm
    exact Multiset.map_injective Complex.ofReal_injective h1
  change (∑ x : d, Real.negMulLog ((MState.ofClassical p).M.H.eigenvalues x)) =
    ∑ x : d, Real.negMulLog (p x : ℝ)
  rw [Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum]
  change (Multiset.map (Real.negMulLog ∘ (MState.ofClassical p).M.H.eigenvalues) Finset.univ.val).sum =
    (Multiset.map (Real.negMulLog ∘ fun x : d => (p x : ℝ)) Finset.univ.val).sum
  rw [← Multiset.map_map, ← Multiset.map_map, hperm]

theorem Sᵥₙ_eq_trace_cfc (ρ : MState d) :
    Sᵥₙ ρ = (ρ.M.cfc Real.negMulLog).trace := by
  rw [HermitianMat.trace_cfc_eq]
  rfl

theorem Sᵥₙ_eq_neg_trace_log (ρ : MState d) :
    Sᵥₙ ρ = -⟪ρ.M.log, ρ.M⟫ := by
  rw [HermitianMat.inner_comm, HermitianMat.inner_eq_re_trace, HermitianMat.log,
    HermitianMat.trace_mul_cfc]
  unfold Sᵥₙ Hₛ H₁ Real.negMulLog
  simp only [MState.spectrum, ProbDistribution.mk'_coe, neg_mul, Finset.sum_neg_distrib]

theorem Sᵥₙ_U_conj (ρ : MState d) (U : 𝐔[d]) : Sᵥₙ (ρ.U_conj U) = Sᵥₙ ρ := by
  rw [Sᵥₙ, Sᵥₙ, MState.U_conj_spectrum_eq]

theorem Sᵥₙ_relabel (ρ : MState d) (f : e ≃ d) : Sᵥₙ (ρ.relabel f) = Sᵥₙ ρ := by
  have hcp : (ρ.relabel f).m.charpoly = ρ.m.charpoly := by
    have hre : (ρ.relabel f).m = Matrix.reindex f.symm f.symm ρ.m := by
      ext i j; simp [Matrix.reindex_apply]
    rw [hre, Matrix.charpoly_reindex]
  have hperm : Multiset.map (ρ.relabel f).M.H.eigenvalues Finset.univ.val =
      Multiset.map ρ.M.H.eigenvalues Finset.univ.val := by
    have h1 := (ρ.relabel f).M.H.roots_charpoly_eq_eigenvalues
    have h2 := ρ.M.H.roots_charpoly_eq_eigenvalues
    rw [hcp] at h1
    have h12 : Multiset.map Complex.ofReal (Multiset.map (ρ.relabel f).M.H.eigenvalues Finset.univ.val) =
        Multiset.map Complex.ofReal (Multiset.map ρ.M.H.eigenvalues Finset.univ.val) := by
      rw [Multiset.map_map, Multiset.map_map]
      exact h1.symm.trans h2
    exact Multiset.map_injective Complex.ofReal_injective h12
  change (∑ x : e, Real.negMulLog ((ρ.relabel f).M.H.eigenvalues x)) =
    ∑ x : d, Real.negMulLog (ρ.M.H.eigenvalues x)
  rw [Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum]
  change (Multiset.map (Real.negMulLog ∘ (ρ.relabel f).M.H.eigenvalues) Finset.univ.val).sum =
    (Multiset.map (Real.negMulLog ∘ ρ.M.H.eigenvalues) Finset.univ.val).sum
  rw [← Multiset.map_map, ← Multiset.map_map, hperm]

theorem Sᵥₙ_of_SWAP_eq (ρ : MState (a × b)) : Sᵥₙ ρ.SWAP = Sᵥₙ ρ :=
  Sᵥₙ_relabel ρ (Equiv.prodComm b a)

theorem Sᵥₙ_of_assoc_eq (ρ : MState ((a × b) × c)) : Sᵥₙ ρ.assoc = Sᵥₙ ρ :=
  Sᵥₙ_relabel ρ (Equiv.prodAssoc a b c).symm

theorem Sᵥₙ_of_assoc'_eq (ρ : MState (a × b × c)) : Sᵥₙ ρ.assoc' = Sᵥₙ ρ :=
  Sᵥₙ_relabel ρ (Equiv.prodAssoc a b c)

theorem qMutualInfo_symm (ρ : MState (a × b)) : qMutualInfo ρ.SWAP = qMutualInfo ρ := by
  simp only [qMutualInfo, MState.traceRight_SWAP, MState.traceLeft_SWAP, Sᵥₙ_of_SWAP_eq]
  ring

private theorem filter_ne_zero_map_ofReal {n : Type*} [Fintype n] (f : n → ℝ) :
    Multiset.filter (· ≠ (0 : ℂ)) (Multiset.map (RCLike.ofReal ∘ f) Finset.univ.val) =
    Multiset.map Complex.ofReal (Multiset.filter (· ≠ (0 : ℝ)) (Multiset.map f Finset.univ.val)) := by
  have hcomp : Multiset.map (RCLike.ofReal ∘ f : n → ℂ) Finset.univ.val =
      Multiset.map Complex.ofReal (Multiset.map f Finset.univ.val) := by
    rw [Multiset.map_map]; rfl
  rw [hcomp, Multiset.filter_map]
  congr 1
  ext x
  simp

private theorem sum_negMulLog_eq_filter {n : Type*} [Fintype n] (f : n → ℝ) :
    ∑ i : n, Real.negMulLog (f i) =
      ((Multiset.filter (· ≠ (0 : ℝ)) (Multiset.map f Finset.univ.val)).map Real.negMulLog).sum := by
  rw [Finset.sum_eq_multiset_sum]
  change (Multiset.map (Real.negMulLog ∘ f) Finset.univ.val).sum = _
  rw [← Multiset.map_map]
  have hpart := (Multiset.filter_add_not (· ≠ (0 : ℝ)) (Multiset.map f Finset.univ.val)).symm
  conv_lhs => rw [hpart, Multiset.map_add, Multiset.sum_add]
  have hz : ((Multiset.filter (fun x => ¬ x ≠ (0 : ℝ)) (Multiset.map f Finset.univ.val)).map
      Real.negMulLog).sum = 0 := by
    apply Multiset.sum_eq_zero
    intro y hy
    rw [Multiset.mem_map] at hy
    rcases hy with ⟨x, hx, rfl⟩
    rw [Multiset.mem_filter] at hx
    have hx0 : x = 0 := not_not.mp hx.2
    rw [hx0, Real.negMulLog_zero]
  rw [hz, add_zero]

theorem Sᵥₙ_of_partial_eq (ψ : Ket (a × b)) :
    Sᵥₙ (MState.pure ψ).traceLeft = Sᵥₙ (MState.pure ψ).traceRight := by
  let M : Matrix a b ℂ := Matrix.of fun i j => ψ (i, j)
  have hR : (MState.pure ψ).traceRight.m = M * Mᴴ := by
    ext i j
    change (∑ k : b, ψ (i, k) * star (ψ (j, k))) = _
    simp [M, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hL : (MState.pure ψ).traceLeft.m = (Mᴴ * M)ᵀ := by
    ext i j
    change (∑ k : a, ψ (k, i) * star (ψ (k, j))) = _
    simp [M, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply, mul_comm]
  have hcp_tr : ∀ X : Matrix b b ℂ, Xᵀ.charpoly = X.charpoly := fun X => by
    exact Matrix.charpoly_transpose X
  have hcp_syl : (Polynomial.X ^ Fintype.card a) * (Mᴴ * M).charpoly =
      (Polynomial.X ^ Fintype.card b) * (M * Mᴴ).charpoly := by
    by_cases hle : Fintype.card a ≤ Fintype.card b
    · have h := Matrix.charpoly_mul_comm_of_le (A := Mᴴ) (B := M) hle
      have hmul := congrArg (fun p => (Polynomial.X : Polynomial ℂ) ^ Fintype.card a * p) h
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hle] at hmul
      exact hmul
    · have hle' : Fintype.card b ≤ Fintype.card a := le_of_not_ge hle
      have h := Matrix.charpoly_mul_comm_of_le (A := M) (B := Mᴴ) hle'
      have hmul := congrArg (fun p => (Polynomial.X : Polynomial ℂ) ^ Fintype.card b * p) h
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hle'] at hmul
      exact hmul.symm
  have hroots :
      (Finset.univ.val.map (MState.pure ψ).traceLeft.M.H.eigenvalues).filter (· ≠ 0) =
      (Finset.univ.val.map (MState.pure ψ).traceRight.M.H.eigenvalues).filter (· ≠ 0) := by
    have hLcp : (MState.pure ψ).traceLeft.m.charpoly = (Mᴴ * M).charpoly := by
      rw [hL, hcp_tr]
    have hRcp : (MState.pure ψ).traceRight.m.charpoly = (M * Mᴴ).charpoly := by
      rw [hR]
    have hLroots := (MState.pure ψ).traceLeft.M.H.roots_charpoly_eq_eigenvalues
    have hRroots := (MState.pure ψ).traceRight.M.H.roots_charpoly_eq_eigenvalues
    rw [hLcp] at hLroots
    rw [hRcp] at hRroots
    have hpoly : ((Polynomial.X : Polynomial ℂ) ^ Fintype.card a * (Mᴴ * M).charpoly).roots =
        ((Polynomial.X : Polynomial ℂ) ^ Fintype.card b * (M * Mᴴ).charpoly).roots := by
      rw [hcp_syl]
    have hnz1 : (Polynomial.X : Polynomial ℂ) ^ Fintype.card a * (Mᴴ * M).charpoly ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (Matrix.charpoly_monic _).ne_zero
    have hnz2 : (Polynomial.X : Polynomial ℂ) ^ Fintype.card b * (M * Mᴴ).charpoly ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (Matrix.charpoly_monic _).ne_zero
    rw [Polynomial.roots_mul hnz1, Polynomial.roots_mul hnz2,
      Polynomial.roots_X_pow, Polynomial.roots_X_pow, hLroots, hRroots] at hpoly
    have hfilt := congrArg (Multiset.filter (· ≠ (0 : ℂ))) hpoly
    have hzero_filt : ∀ k : ℕ, Multiset.filter (· ≠ (0 : ℂ)) (k • ({0} : Multiset ℂ)) = 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [succ_nsmul, Multiset.filter_add, ih, zero_add]
        simp
    rw [Multiset.filter_add, Multiset.filter_add, hzero_filt, hzero_filt, zero_add, zero_add] at hfilt
    rw [filter_ne_zero_map_ofReal, filter_ne_zero_map_ofReal] at hfilt
    exact Multiset.map_injective Complex.ofReal_injective hfilt
  change (∑ i : b, Real.negMulLog ((MState.pure ψ).traceLeft.M.H.eigenvalues i)) =
    ∑ i : a, Real.negMulLog ((MState.pure ψ).traceRight.M.H.eigenvalues i)
  rw [sum_negMulLog_eq_filter, sum_negMulLog_eq_filter, hroots]

private theorem rayleigh_abs_le_norm (A : HermitianMat d ℂ) (v : EuclideanSpace ℂ d)
    (hv : ‖v‖ = 1) :
    |(inner ℂ v (A.toLin v)).re| ≤ ‖A‖ := by
  have hsum : (inner ℂ v (A.toLin v)).re =
      ∑ i : d, A.H.eigenvalues i * ‖inner ℂ (A.H.eigenvectorBasis i) v‖ ^ 2 := by
    have hrepr := A.H.eigenvectorBasis.sum_repr v
    have hlin : A.toLin v = ∑ i : d, (A.H.eigenvalues i : ℂ) •
        (A.H.eigenvectorBasis.repr v i • A.H.eigenvectorBasis i) := by
      conv_lhs => rw [← hrepr]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]
      have heig : A.toLin (A.H.eigenvectorBasis i) =
          (A.H.eigenvalues i : ℂ) • A.H.eigenvectorBasis i := by
        apply WithLp.ofLp_injective 2
        exact A.H.mulVec_eigenvectorBasis i
      rw [heig, smul_comm]
    rw [hlin, inner_sum]
    have hterm : ∀ i : d, (inner ℂ v ((A.H.eigenvalues i : ℂ) •
        (A.H.eigenvectorBasis.repr v i • A.H.eigenvectorBasis i))).re =
        A.H.eigenvalues i * ‖inner ℂ (A.H.eigenvectorBasis i) v‖ ^ 2 := fun i => by
      rw [inner_smul_right, inner_smul_right, OrthonormalBasis.repr_apply_apply]
      have hc : inner ℂ v (A.H.eigenvectorBasis i) = star (inner ℂ (A.H.eigenvectorBasis i) v) :=
        (inner_conj_symm _ _).symm
      rw [hc]
      have hmul : inner ℂ (A.H.eigenvectorBasis i) v * star (inner ℂ (A.H.eigenvectorBasis i) v) =
          ((‖inner ℂ (A.H.eigenvectorBasis i) v‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hmul, ← Complex.ofReal_mul, Complex.ofReal_re]
    simp only [Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => hterm i
  have hnorm_sum : ∑ i : d, ‖inner ℂ (A.H.eigenvectorBasis i) v‖ ^ 2 = 1 := by
    have h1 := A.H.eigenvectorBasis.sum_sq_norm_inner_right v
    rw [hv, one_pow] at h1
    exact h1
  rw [hsum]
  have h1 : |∑ i : d, A.H.eigenvalues i * ‖inner ℂ (A.H.eigenvectorBasis i) v‖ ^ 2| ≤
      ∑ i : d, |A.H.eigenvalues i| * ‖inner ℂ (A.H.eigenvectorBasis i) v‖ ^ 2 := by
    calc |∑ i : d, A.H.eigenvalues i * ‖inner ℂ (A.H.eigenvectorBasis i) v‖ ^ 2|
      _ ≤ ∑ i : d, |A.H.eigenvalues i * ‖inner ℂ (A.H.eigenvectorBasis i) v‖ ^ 2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : d, |A.H.eigenvalues i| * ‖inner ℂ (A.H.eigenvectorBasis i) v‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [abs_mul, abs_of_nonneg (sq_nonneg ‖inner ℂ (A.H.eigenvectorBasis i) v‖)]
  have hle : ∀ i : d, |A.H.eigenvalues i| ≤ ‖A‖ := fun i => by
    have hsq : A.H.eigenvalues i ^ 2 ≤ ‖A‖ ^ 2 := by
      rw [HermitianMat.norm_eq_sum_eigenvalues_sq]
      exact Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    rw [← sq_abs] at hsq
    nlinarith [abs_nonneg (A.H.eigenvalues i), norm_nonneg A]
  calc |∑ i : d, A.H.eigenvalues i * ‖inner ℂ (A.H.eigenvectorBasis i) v‖ ^ 2|
    _ ≤ ∑ i : d, |A.H.eigenvalues i| * ‖inner ℂ (A.H.eigenvectorBasis i) v‖ ^ 2 := h1
    _ ≤ ∑ i : d, ‖A‖ * ‖inner ℂ (A.H.eigenvectorBasis i) v‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hle i) (sq_nonneg _)
    _ = ‖A‖ := by rw [← Finset.mul_sum, hnorm_sum, mul_one]

theorem weyl_eigenvalues₀_le (A B : HermitianMat d ℂ) (k : Fin (Fintype.card d)) :
    A.H.eigenvalues₀ k ≤ B.H.eigenvalues₀ k + ‖A - B‖ := by
  let e : Fin (Fintype.card d) ≃ d := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card d)))
  have hevA : ∀ j : Fin (Fintype.card d), A.H.eigenvalues (e j) = A.H.eigenvalues₀ j := fun j => by
    unfold Matrix.IsHermitian.eigenvalues
    simp [e]
  have hevB : ∀ j : Fin (Fintype.card d), B.H.eigenvalues (e j) = B.H.eigenvalues₀ j := fun j => by
    unfold Matrix.IsHermitian.eigenvalues
    simp [e]
  let S₁ : Submodule ℂ (EuclideanSpace ℂ d) :=
    Submodule.span ℂ ((fun j : Fin (Fintype.card d) => A.H.eigenvectorBasis (e j)) '' {j | j ≤ k})
  let S₂ : Submodule ℂ (EuclideanSpace ℂ d) :=
    Submodule.span ℂ ((fun j : Fin (Fintype.card d) => B.H.eigenvectorBasis (e j)) '' {j | k ≤ j})
  have hdim1 : Module.finrank ℂ S₁ = k.val + 1 := by
    have hli : LinearIndependent ℂ (fun j : {j : Fin (Fintype.card d) // j ≤ k} =>
        A.H.eigenvectorBasis (e j.val)) :=
      (A.H.eigenvectorBasis.orthonormal.linearIndependent.comp e e.injective).comp
        Subtype.val Subtype.val_injective
    have hsp : S₁ = Submodule.span ℂ (Set.range fun j : {j : Fin (Fintype.card d) // j ≤ k} =>
        A.H.eigenvectorBasis (e j.val)) :=
      congrArg (Submodule.span ℂ) (by
        ext x
        constructor
        · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j, hj⟩, rfl⟩
        · rintro ⟨⟨j, hj⟩, rfl⟩; exact ⟨j, hj, rfl⟩)
    rw [hsp, finrank_span_eq_card hli]
    have hcard : Fintype.card {j : Fin (Fintype.card d) // j ≤ k} = k.val + 1 := by
      rw [Fintype.card_subtype]
      have hset : (Finset.univ.filter fun j : Fin (Fintype.card d) => j ≤ k) = Finset.Iic k := by
        ext j; simp
      rw [hset, Fin.card_Iic]
    exact hcard
  have hdim2 : Module.finrank ℂ S₂ = Fintype.card d - k.val := by
    have hli : LinearIndependent ℂ (fun j : {j : Fin (Fintype.card d) // k ≤ j} =>
        B.H.eigenvectorBasis (e j.val)) :=
      (B.H.eigenvectorBasis.orthonormal.linearIndependent.comp e e.injective).comp
        Subtype.val Subtype.val_injective
    have hsp : S₂ = Submodule.span ℂ (Set.range fun j : {j : Fin (Fintype.card d) // k ≤ j} =>
        B.H.eigenvectorBasis (e j.val)) :=
      congrArg (Submodule.span ℂ) (by
        ext x
        constructor
        · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j, hj⟩, rfl⟩
        · rintro ⟨⟨j, hj⟩, rfl⟩; exact ⟨j, hj, rfl⟩)
    rw [hsp, finrank_span_eq_card hli]
    have hcard : Fintype.card {j : Fin (Fintype.card d) // k ≤ j} = Fintype.card d - k.val := by
      rw [Fintype.card_subtype]
      have hset : (Finset.univ.filter fun j : Fin (Fintype.card d) => k ≤ j) = Finset.Ici k := by
        ext j; simp
      rw [hset, Fin.card_Ici]
    exact hcard
  have hgt : Module.finrank ℂ (EuclideanSpace ℂ d) < Module.finrank ℂ S₁ + Module.finrank ℂ S₂ := by
    rw [hdim1, hdim2, finrank_euclideanSpace]
    omega
  have hne_bot : (S₁ ⊓ S₂ : Submodule ℂ (EuclideanSpace ℂ d)) ≠ ⊥ := by
    intro hbot
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq S₁ S₂
    rw [hbot, finrank_bot, add_zero] at hsum
    have hle : Module.finrank ℂ (S₁ ⊔ S₂ : Submodule ℂ (EuclideanSpace ℂ d)) ≤
        Module.finrank ℂ (EuclideanSpace ℂ d) := Submodule.finrank_le _
    omega
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  let v : EuclideanSpace ℂ d := (‖w‖⁻¹ : ℂ) • w
  have hv_norm : ‖v‖ = 1 := by
    simp only [v, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)
  have hv1 : v ∈ S₁ := Submodule.smul_mem S₁ _ hw.1
  have hv2 : v ∈ S₂ := Submodule.smul_mem S₂ _ hw.2
  have hlow : A.H.eigenvalues₀ k ≤ (inner ℂ v (A.toLin v)).re := by
    have hsum : (inner ℂ v (A.toLin v)).re =
        ∑ j : Fin (Fintype.card d), A.H.eigenvalues₀ j * ‖inner ℂ (A.H.eigenvectorBasis (e j)) v‖ ^ 2 := by
      have hrepr := A.H.eigenvectorBasis.sum_repr v
      have hlin : A.toLin v = ∑ i : d, (A.H.eigenvalues i : ℂ) •
          (A.H.eigenvectorBasis.repr v i • A.H.eigenvectorBasis i) := by
        conv_lhs => rw [← hrepr]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul]
        have heig : A.toLin (A.H.eigenvectorBasis i) =
            (A.H.eigenvalues i : ℂ) • A.H.eigenvectorBasis i := by
          apply WithLp.ofLp_injective 2
          exact A.H.mulVec_eigenvectorBasis i
        rw [heig, smul_comm]
      rw [hlin, inner_sum, Complex.re_sum, ← e.sum_comp]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_smul_right, inner_smul_right, OrthonormalBasis.repr_apply_apply, hevA]
      have hc : inner ℂ v (A.H.eigenvectorBasis (e j)) =
          star (inner ℂ (A.H.eigenvectorBasis (e j)) v) := (inner_conj_symm _ _).symm
      rw [hc]
      have hmul : inner ℂ (A.H.eigenvectorBasis (e j)) v *
          star (inner ℂ (A.H.eigenvectorBasis (e j)) v) =
          ((‖inner ℂ (A.H.eigenvectorBasis (e j)) v‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hmul, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hvanish : ∀ j : Fin (Fintype.card d), ¬ j ≤ k →
        inner ℂ (A.H.eigenvectorBasis (e j)) v = 0 := fun j hj => by
      have horth : A.H.eigenvectorBasis (e j) ∈ S₁ᗮ := by
        rw [Submodule.mem_orthogonal]
        intro u hu
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
        · rintro _ ⟨m, hm, rfl⟩
          have hne : e m ≠ e j := fun h => hj (by rw [← e.injective h]; exact hm)
          exact A.H.eigenvectorBasis.orthonormal.2 hne
        · simp
        · intro x y _ _ hx hy; rw [_root_.inner_add_left, hx, hy, add_zero]
        · intro c x _ hx; rw [_root_.inner_smul_left, hx, mul_zero]
      rw [← inner_conj_symm]
      simp [(Submodule.mem_orthogonal S₁ _).mp horth v hv1]
    have hnorm1 : ∑ j : Fin (Fintype.card d), ‖inner ℂ (A.H.eigenvectorBasis (e j)) v‖ ^ 2 = 1 := by
      rw [e.sum_comp (fun i => ‖inner ℂ (A.H.eigenvectorBasis i) v‖ ^ 2)]
      have h1 := A.H.eigenvectorBasis.sum_sq_norm_inner_right v
      rw [hv_norm, one_pow] at h1
      exact h1
    rw [hsum]
    calc A.H.eigenvalues₀ k
      _ = ∑ j : Fin (Fintype.card d), A.H.eigenvalues₀ k *
            ‖inner ℂ (A.H.eigenvectorBasis (e j)) v‖ ^ 2 := by
          rw [← Finset.mul_sum, hnorm1, mul_one]
      _ ≤ ∑ j : Fin (Fintype.card d), A.H.eigenvalues₀ j *
            ‖inner ℂ (A.H.eigenvectorBasis (e j)) v‖ ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          by_cases hj : j ≤ k
          · exact mul_le_mul_of_nonneg_right (A.H.eigenvalues₀_antitone hj) (sq_nonneg _)
          · simp [hvanish j hj]
  have hup : (inner ℂ v (B.toLin v)).re ≤ B.H.eigenvalues₀ k := by
    have hsum : (inner ℂ v (B.toLin v)).re =
        ∑ j : Fin (Fintype.card d), B.H.eigenvalues₀ j * ‖inner ℂ (B.H.eigenvectorBasis (e j)) v‖ ^ 2 := by
      have hrepr := B.H.eigenvectorBasis.sum_repr v
      have hlin : B.toLin v = ∑ i : d, (B.H.eigenvalues i : ℂ) •
          (B.H.eigenvectorBasis.repr v i • B.H.eigenvectorBasis i) := by
        conv_lhs => rw [← hrepr]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul]
        have heig : B.toLin (B.H.eigenvectorBasis i) =
            (B.H.eigenvalues i : ℂ) • B.H.eigenvectorBasis i := by
          apply WithLp.ofLp_injective 2
          exact B.H.mulVec_eigenvectorBasis i
        rw [heig, smul_comm]
      rw [hlin, inner_sum, Complex.re_sum, ← e.sum_comp]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_smul_right, inner_smul_right, OrthonormalBasis.repr_apply_apply, hevB]
      have hc : inner ℂ v (B.H.eigenvectorBasis (e j)) =
          star (inner ℂ (B.H.eigenvectorBasis (e j)) v) := (inner_conj_symm _ _).symm
      rw [hc]
      have hmul : inner ℂ (B.H.eigenvectorBasis (e j)) v *
          star (inner ℂ (B.H.eigenvectorBasis (e j)) v) =
          ((‖inner ℂ (B.H.eigenvectorBasis (e j)) v‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hmul, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hvanish : ∀ j : Fin (Fintype.card d), ¬ k ≤ j →
        inner ℂ (B.H.eigenvectorBasis (e j)) v = 0 := fun j hj => by
      have horth : B.H.eigenvectorBasis (e j) ∈ S₂ᗮ := by
        rw [Submodule.mem_orthogonal]
        intro u hu
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
        · rintro _ ⟨m, hm, rfl⟩
          have hne : e m ≠ e j := fun h => hj (by rw [← e.injective h]; exact hm)
          exact B.H.eigenvectorBasis.orthonormal.2 hne
        · simp
        · intro x y _ _ hx hy; rw [_root_.inner_add_left, hx, hy, add_zero]
        · intro c x _ hx; rw [_root_.inner_smul_left, hx, mul_zero]
      rw [← inner_conj_symm]
      simp [(Submodule.mem_orthogonal S₂ _).mp horth v hv2]
    have hnorm1 : ∑ j : Fin (Fintype.card d), ‖inner ℂ (B.H.eigenvectorBasis (e j)) v‖ ^ 2 = 1 := by
      rw [e.sum_comp (fun i => ‖inner ℂ (B.H.eigenvectorBasis i) v‖ ^ 2)]
      have h1 := B.H.eigenvectorBasis.sum_sq_norm_inner_right v
      rw [hv_norm, one_pow] at h1
      exact h1
    rw [hsum]
    calc ∑ j : Fin (Fintype.card d), B.H.eigenvalues₀ j *
            ‖inner ℂ (B.H.eigenvectorBasis (e j)) v‖ ^ 2
      _ ≤ ∑ j : Fin (Fintype.card d), B.H.eigenvalues₀ k *
            ‖inner ℂ (B.H.eigenvectorBasis (e j)) v‖ ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          by_cases hj : k ≤ j
          · exact mul_le_mul_of_nonneg_right (B.H.eigenvalues₀_antitone hj) (sq_nonneg _)
          · simp [hvanish j hj]
      _ = B.H.eigenvalues₀ k := by rw [← Finset.mul_sum, hnorm1, mul_one]
  have hdiff : (inner ℂ v (A.toLin v)).re - (inner ℂ v (B.toLin v)).re =
      (inner ℂ v ((A - B).toLin v)).re := by
    have hlin : (A - B).toLin v = A.toLin v - B.toLin v := by
      apply WithLp.ofLp_injective 2
      exact Matrix.sub_mulVec A.mat B.mat v.ofLp
    rw [hlin, _root_.inner_sub_right, Complex.sub_re]
  have hbound : (inner ℂ v ((A - B).toLin v)).re ≤ ‖A - B‖ :=
    (le_abs_self _).trans (rayleigh_abs_le_norm (A - B) v hv_norm)
  linarith

theorem Sᵥₙ_continuous : Continuous (Sᵥₙ (d := d)) := by
  have heig_cont : ∀ i : d, Continuous (fun A : HermitianMat d ℂ => A.H.eigenvalues i) := fun i => by
    rw [Metric.continuous_iff]
    intro A ε hε
    refine ⟨ε, hε, fun B hB => ?_⟩
    rw [Real.dist_eq]
    rw [dist_eq_norm] at hB
    let k : Fin (Fintype.card d) := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card d))).symm i
    have h1 := weyl_eigenvalues₀_le B A k
    have h2 := weyl_eigenvalues₀_le A B k
    rw [norm_sub_rev] at h2
    have habs : |B.H.eigenvalues₀ k - A.H.eigenvalues₀ k| ≤ ‖B - A‖ := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    exact lt_of_le_of_lt habs hB
  have hsum_cont : Continuous (fun A : HermitianMat d ℂ => ∑ i : d, Real.negMulLog (A.H.eigenvalues i)) := by
    have hrec : ∀ (s : Finset d), Continuous (fun A : HermitianMat d ℂ =>
        ∑ i ∈ s, Real.negMulLog (A.H.eigenvalues i)) := fun s => by
      classical
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert x s hx ih =>
        simp_rw [Finset.sum_insert hx]
        exact (Real.continuous_negMulLog.comp (heig_cont x)).add ih
    exact hrec Finset.univ
  exact hsum_cont.comp continuous_induced_dom

end VonNeumannProps
