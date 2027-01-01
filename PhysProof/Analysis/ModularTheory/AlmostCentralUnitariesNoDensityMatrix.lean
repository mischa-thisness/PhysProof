import PhysProof.Physics.QFT.FreeField.FreeScalarWedgeNoDensityMatrix

/-! Almost-Central Isometries Obstruct Type-I Density Matrices — If M admits almost-central isometries approaching c·1 (‖c‖ < 1) in a vector state, no *-isomorphism M ≃⋆ₐ B(K) has a representing density operator; double cones stay open. -/

namespace PhysProof.Analysis.ModularTheory.AlmostCentralUnitariesNoDensityMatrix

open Filter Topology
open PhysProof.Analysis.ModularTheory.FiniteGNSBridge
open PhysProof.Physics.QFT.FreeField.FreeScalarWedgeNoDensityMatrix

noncomputable section

universe u w

private theorem rankOneOp_operatorTrace {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (u v : K) :
    operatorTrace (PhysProof.ItFromBit.rankOneOp u v) = inner ℂ v u := by
  unfold operatorTrace
  have h := (canonicalHilbertBasis K).hasSum_inner_mul_inner v u
  have hfun : (fun i : canonicalHilbertIndex K =>
      inner ℂ (canonicalHilbertBasis K i)
        (PhysProof.ItFromBit.rankOneOp u v (canonicalHilbertBasis K i))) =
      fun i : canonicalHilbertIndex K =>
        inner ℂ v (canonicalHilbertBasis K i) * inner ℂ (canonicalHilbertBasis K i) u := by
    funext i
    rw [PhysProof.ItFromBit.rankOneOp_apply, inner_smul_right]
  rw [hfun, h.tsum_eq]

private theorem operatorTrace_mul_rankOneOp {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (A : K →L[ℂ] K) (u v : K) :
    operatorTrace (A * PhysProof.ItFromBit.rankOneOp u v) = inner ℂ v (A u) := by
  rw [PhysProof.ItFromBit.rankOneOp_comp_left, rankOneOp_operatorTrace]

private theorem operatorTrace_mul_rankOneOp_mul {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (A X : K →L[ℂ] K) (u v : K) :
    operatorTrace (A * (PhysProof.ItFromBit.rankOneOp u v * X)) = inner ℂ v (X (A u)) := by
  rw [PhysProof.ItFromBit.rankOneOp_comp_right, PhysProof.ItFromBit.rankOneOp_comp_left,
    rankOneOp_operatorTrace, ContinuousLinearMap.adjoint_inner_left]

private theorem hasSum_norm_sq_basis {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] {ι : Type u} (e : HilbertBasis ι ℂ K) (x : K) :
    HasSum (fun i => ‖inner ℂ (e i) x‖ ^ 2) (‖x‖ ^ 2) := by
  have h := Complex.hasSum_re (e.hasSum_inner_mul_inner x x)
  have hre : (inner ℂ x x).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
  rw [hre] at h
  refine h.congr_fun fun i => ?_
  rw [← inner_conj_symm (e i) x, RCLike.norm_conj, Complex.mul_conj',
    ← Complex.ofReal_pow, Complex.ofReal_re]

private theorem densityOp_symm_and_nonneg {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (ρ : DensityOperatorOn K) :
    (∀ x y : K, inner ℂ (ρ.op x) y = inner ℂ x (ρ.op y)) ∧
    (∀ x : K, 0 ≤ (inner ℂ x (ρ.op x)).re) := by
  have hsym : ∀ x y : K, inner ℂ (ρ.op x) y = inner ℂ x (ρ.op y) :=
    (IsSelfAdjoint.of_nonneg ρ.nonneg).isSymmetric
  refine ⟨hsym, fun x => ?_⟩
  let S : K →L[ℂ] K := CFC.sqrt ρ.op
  have hS_sym : ∀ u v : K, inner ℂ (S u) v = inner ℂ u (S v) :=
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg ρ.op)).isSymmetric
  have hmul : S * S = ρ.op := CFC.sqrt_mul_sqrt_self ρ.op ρ.nonneg
  have hEq : inner ℂ x (ρ.op x) = inner ℂ (S x) (S x) := by
    rw [← hmul]
    exact (hS_sym x (S x)).symm
  rw [hEq]
  change 0 ≤ RCLike.re (inner ℂ (S x) (S x))
  rw [inner_self_eq_norm_sq]
  exact sq_nonneg _

private theorem densityOp_spectral_gap {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (ρ : DensityOperatorOn K) :
    ∃ (ι : Type u) (D : PhysProof.Analysis.CompactSpectralDecomp ι ρ.op)
      (i₀ : ι) (S : Finset ι) (δ : ℝ),
      0 < D.eigenvalues i₀ ∧
      0 < δ ∧
      (∀ i, i ∈ S ↔ D.eigenvalues i = D.eigenvalues i₀) ∧
      (∀ i, i ∉ S → δ ≤ |D.eigenvalues i - D.eigenvalues i₀|) := by
  classical
  obtain ⟨A, B, hA, _, hAB⟩ := ρ.traceClass
  have hcomp : IsCompactOperator ρ.op := by
    have hEq : ρ.op = A.comp B := ContinuousLinearMap.ext hAB
    rw [hEq]
    exact (PhysProof.Analysis.hilbertSchmidt_isCompact A hA).comp_clm B
  obtain ⟨hsym, hnn⟩ := densityOp_symm_and_nonneg ρ
  obtain ⟨ι, ⟨D⟩⟩ := PhysProof.Analysis.compactSelfAdjoint_spectralDecomp ρ.op hcomp hsym
  have hlam_nonneg : ∀ i, 0 ≤ D.eigenvalues i := fun i => by
    have hi := hnn (D.eigenvectors i)
    rw [D.eigenvalue_eq i, inner_smul_right, inner_self_eq_norm_sq_to_K,
      D.eigenvectors.orthonormal.1 i] at hi
    simpa using hi
  have hlam_hasSum : HasSum D.eigenvalues 1 := by
    have htr := traceClass_hasSum_operatorTrace D.eigenvectors ρ.traceClass
    rw [ρ.trace_one] at htr
    have hre := Complex.hasSum_re htr
    simpa only [Complex.one_re] using hre.congr_fun fun i => by
      rw [D.eigenvalue_eq i, inner_smul_right, inner_self_eq_norm_sq_to_K,
        D.eigenvectors.orthonormal.1 i]
      simp
  have hex : ∃ i₀ : ι, 0 < D.eigenvalues i₀ := by
    by_contra hall
    push Not at hall
    have hzero : D.eigenvalues = fun _ => (0 : ℝ) := by
      funext i
      exact le_antisymm (hall i) (hlam_nonneg i)
    rw [hzero] at hlam_hasSum
    have h01 : (0 : ℝ) = 1 := hasSum_zero.unique hlam_hasSum
    norm_num at h01
  obtain ⟨i₀, hi₀⟩ := hex
  set μ : ℝ := D.eigenvalues i₀
  have hcof : ∀ᶠ i in Filter.cofinite, dist (D.eigenvalues i) 0 < μ / 2 :=
    Metric.tendsto_nhds.mp hlam_hasSum.summable.tendsto_cofinite_zero (μ / 2) (by positivity)
  have hfin : {i : ι | ¬ dist (D.eigenvalues i) 0 < μ / 2}.Finite :=
    Filter.eventually_cofinite.mp hcof
  let F : Finset ι := hfin.toFinset
  have hF_not : ∀ i, i ∉ F → D.eigenvalues i < μ / 2 := fun i hi => by
    have h1 : dist (D.eigenvalues i) 0 < μ / 2 := by
      by_contra hlt
      exact hi (hfin.mem_toFinset.mpr hlt)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hlam_nonneg i)] at h1
    exact h1
  let S : Finset ι := F.filter (fun i => D.eigenvalues i = μ)
  have hS_iff : ∀ i, i ∈ S ↔ D.eigenvalues i = μ := fun i => by
    simp only [S, Finset.mem_filter, and_iff_right_iff_imp]
    intro heq
    by_contra hni
    have hlt := hF_not i hni
    linarith
  let Tvals : Finset ℝ := insert (μ / 2) ((F \ S).image (fun i => |D.eigenvalues i - μ|))
  let δ : ℝ := Tvals.min' (Finset.insert_nonempty _ _)
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_min'_iff]
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · positivity
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr'
      have hne : D.eigenvalues i ≠ μ := fun heq =>
        (Finset.mem_sdiff.mp hi).2 ((hS_iff i).mpr heq)
      exact abs_pos.mpr (sub_ne_zero.mpr hne)
  have hgap : ∀ i, i ∉ S → δ ≤ |D.eigenvalues i - μ| := fun i hi => by
    by_cases hiF : i ∈ F
    · exact Finset.min'_le Tvals _
        (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_sdiff.mpr ⟨hiF, hi⟩, rfl⟩))
    · have hlt := hF_not i hiF
      have hδ_le : δ ≤ μ / 2 := Finset.min'_le Tvals _ (Finset.mem_insert_self _ _)
      have habs : μ / 2 ≤ |D.eigenvalues i - μ| := by
        rw [abs_of_neg (by linarith)]
        linarith
      exact hδ_le.trans habs
  exact ⟨ι, D, i₀, S, δ, hi₀, hδ_pos, hS_iff, hgap⟩

theorem no_density_operator_of_almost_central_unitaries
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : StarSubalgebra ℂ (H →L[ℂ] H)) (Ω : H) (c : ℂ) (hc : ‖c‖ < 1)
    (x : ℕ → H →L[ℂ] H) (hx_mem : ∀ n, x n ∈ M) (hx_iso : ∀ n, star (x n) * x n = 1)
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hcomm : ∀ (n : ℕ) (y : H →L[ℂ] H), y ∈ M →
      ‖inner ℂ Ω ((x n * y - y * x n) Ω)‖ ≤ ε n * ‖y‖)
    (hweak : ∀ y : H →L[ℂ] H, y ∈ M →
      Tendsto (fun n => inner ℂ Ω ((x n * y) Ω)) atTop (𝓝 (c * inner ℂ Ω (y Ω)))) :
    ¬ ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
        (_ : CompleteSpace K) (ρ : DensityOperatorOn K)
        (π : M ≃⋆ₐ[ℂ] (K →L[ℂ] K)),
        ∀ a : M,
          inner ℂ Ω ((a : H →L[ℂ] H) Ω) = operatorTrace (ρ.op * π a) := by
  rintro ⟨K, _, _, _, ρ, π, hrep⟩
  obtain ⟨ι, D, i₀, S, δ, hμ_pos, hδ_pos, hS_iff, hgap⟩ := densityOp_spectral_gap ρ
  let e : HilbertBasis ι ℂ K := D.eigenvectors
  let lam : ι → ℝ := D.eigenvalues
  let μ : ℝ := lam i₀
  have hsym : ∀ u v : K, inner ℂ (ρ.op u) v = inner ℂ u (ρ.op v) :=
    (densityOp_symm_and_nonneg ρ).1
  let φ : (K →L[ℂ] K) →⋆ₐ[ℂ] (H →L[ℂ] H) := M.subtype.comp π.symm.toStarAlgHom
  have hφ_norm : ∀ T : K →L[ℂ] K, ‖(π.symm T : H →L[ℂ] H)‖ ≤ ‖T‖ := fun T =>
    NonUnitalStarAlgHom.norm_apply_le φ T
  let a : ℕ → M := fun n => ⟨x n, hx_mem n⟩
  let u : ℕ → K →L[ℂ] K := fun n => π (a n)
  have hu_iso : ∀ n, star (u n) * u n = 1 := fun n => by
    have ha_iso : star (a n) * a n = 1 := Subtype.ext (hx_iso n)
    calc star (u n) * u n = π (star (a n) * a n) := by rw [map_mul, map_star]
      _ = 1 := by rw [ha_iso, map_one]
  have hu_norm_sq : ∀ n, ‖u n (e i₀)‖ ^ 2 = 1 := fun n => by
    have hinner : inner ℂ (u n (e i₀)) (u n (e i₀)) = (1 : ℂ) := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
      change inner ℂ (e i₀) ((star (u n) * u n) (e i₀)) = (1 : ℂ)
      rw [hu_iso n, _root_.one_apply_eq_self, inner_self_eq_norm_sq_to_K, e.orthonormal.1 i₀]
      simp
    have hre : RCLike.re (inner ℂ (u n (e i₀)) (u n (e i₀))) = 1 := by
      simpa using congrArg Complex.re hinner
    rwa [inner_self_eq_norm_sq] at hre
  let w : ℕ → K := fun n => ρ.op (u n (e i₀)) - (μ : ℂ) • u n (e i₀)
  have hcomm_eval : ∀ (n : ℕ) (v : K),
      inner ℂ Ω ((x n * (π.symm (PhysProof.ItFromBit.rankOneOp (e i₀) v) : H →L[ℂ] H) -
        (π.symm (PhysProof.ItFromBit.rankOneOp (e i₀) v) : H →L[ℂ] H) * x n) Ω) =
      inner ℂ v (w n) := fun n v => by
    let T : K →L[ℂ] K := PhysProof.ItFromBit.rankOneOp (e i₀) v
    let yM : M := π.symm T
    have h1 : inner ℂ Ω ((x n * (yM : H →L[ℂ] H)) Ω) = inner ℂ v (ρ.op (u n (e i₀))) := by
      have hr := hrep (a n * yM)
      rw [map_mul, π.apply_symm_apply] at hr
      change inner ℂ Ω ((x n * (yM : H →L[ℂ] H)) Ω) = operatorTrace (ρ.op * (u n * T)) at hr
      rw [hr, ← mul_assoc, operatorTrace_mul_rankOneOp]
      rfl
    have h2 : inner ℂ Ω (((yM : H →L[ℂ] H) * x n) Ω) = inner ℂ v ((μ : ℂ) • u n (e i₀)) := by
      have hr := hrep (yM * a n)
      rw [map_mul, π.apply_symm_apply] at hr
      change inner ℂ Ω (((yM : H →L[ℂ] H) * x n) Ω) = operatorTrace (ρ.op * (T * u n)) at hr
      rw [hr, operatorTrace_mul_rankOneOp_mul, D.eigenvalue_eq i₀, map_smul]
    rw [_root_.sub_apply, inner_sub_right, h1, h2, ← inner_sub_right]
  have hw_le : ∀ n, ‖w n‖ ≤ |ε n| := fun n => by
    by_cases hw0 : w n = 0
    · rw [hw0, norm_zero]
      exact abs_nonneg _
    · have hw_pos : 0 < ‖w n‖ := norm_pos_iff.mpr hw0
      let T : K →L[ℂ] K := PhysProof.ItFromBit.rankOneOp (e i₀) (w n)
      let yM : M := π.symm T
      have hbd := hcomm n (yM : H →L[ℂ] H) yM.property
      rw [hcomm_eval n (w n), inner_self_eq_norm_sq_to_K] at hbd
      simp only [norm_pow, RCLike.norm_ofReal, sq_abs] at hbd
      have hε_nonneg : 0 ≤ ε n := by
        by_contra hlt
        push Not at hlt
        have hprod : ε n * ‖(yM : H →L[ℂ] H)‖ ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hlt.le (norm_nonneg _)
        nlinarith [sq_pos_of_pos hw_pos]
      have hy_le : ‖(yM : H →L[ℂ] H)‖ ≤ ‖w n‖ := by
        calc ‖(yM : H →L[ℂ] H)‖ ≤ ‖T‖ := hφ_norm T
          _ ≤ ‖e i₀‖ * ‖w n‖ := PhysProof.ItFromBit.rankOneOp_norm_le (e i₀) (w n)
          _ = ‖w n‖ := by rw [e.orthonormal.1 i₀, one_mul]
      have hsq2 : ‖w n‖ ^ 2 ≤ ε n * ‖w n‖ :=
        hbd.trans (mul_le_mul_of_nonneg_left hy_le hε_nonneg)
      have hle_ε : ‖w n‖ ≤ ε n := by nlinarith
      exact hle_ε.trans (le_abs_self (ε n))
  have hw_tendsto : Tendsto (fun n => ‖w n‖) atTop (𝓝 0) :=
    squeeze_zero (fun n => norm_nonneg _) hw_le (by simpa using hε.abs)
  have hS_tendsto_one :
      Tendsto (fun n => ∑ i ∈ S, ‖inner ℂ (e i) (u n (e i₀))‖ ^ 2) atTop (𝓝 1) := by
    have hdiff_le : ∀ n, 1 - ∑ i ∈ S, ‖inner ℂ (e i) (u n (e i₀))‖ ^ 2 ≤ ‖w n‖ ^ 2 / δ ^ 2 := by
      intro n
      have hPu := hasSum_norm_sq_basis e (u n (e i₀))
      rw [hu_norm_sq n] at hPu
      have hsplit := hPu.summable.sum_add_tsum_subtype_compl S
      rw [hPu.tsum_eq] at hsplit
      have htail_eq : 1 - ∑ i ∈ S, ‖inner ℂ (e i) (u n (e i₀))‖ ^ 2 =
          ∑' i : {i : ι // i ∉ S}, ‖inner ℂ (e i.val) (u n (e i₀))‖ ^ 2 := by
        linarith
      have hPw : HasSum (fun i => (lam i - μ) ^ 2 * ‖inner ℂ (e i) (u n (e i₀))‖ ^ 2)
          (‖w n‖ ^ 2) := by
        refine (hasSum_norm_sq_basis e (w n)).congr_fun fun i => ?_
        have hinner_w : inner ℂ (e i) (w n) =
            ((lam i - μ : ℝ) : ℂ) * inner ℂ (e i) (u n (e i₀)) := by
          dsimp only [w]
          rw [inner_sub_right, ← hsym (e i) (u n (e i₀)), D.eigenvalue_eq i,
            inner_smul_left, Complex.conj_ofReal, inner_smul_right]
          push_cast
          ring
        rw [hinner_w, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hsub_u : Summable (fun i : {i : ι // i ∉ S} =>
          ‖inner ℂ (e i.val) (u n (e i₀))‖ ^ 2) :=
        hPu.summable.subtype _
      have hsub_w : Summable (fun i : {i : ι // i ∉ S} =>
          (lam i.val - μ) ^ 2 * ‖inner ℂ (e i.val) (u n (e i₀))‖ ^ 2) :=
        hPw.summable.subtype _
      have hmul_le : δ ^ 2 * (1 - ∑ i ∈ S, ‖inner ℂ (e i) (u n (e i₀))‖ ^ 2) ≤ ‖w n‖ ^ 2 := by
        rw [htail_eq, ← tsum_mul_left]
        calc ∑' i : {i : ι // i ∉ S}, δ ^ 2 * ‖inner ℂ (e i.val) (u n (e i₀))‖ ^ 2
            ≤ ∑' i : {i : ι // i ∉ S},
                (lam i.val - μ) ^ 2 * ‖inner ℂ (e i.val) (u n (e i₀))‖ ^ 2 := by
              refine (hsub_u.mul_left (δ ^ 2)).tsum_le_tsum (fun i => ?_) hsub_w
              have hgi : δ ^ 2 ≤ (lam i.val - μ) ^ 2 := by
                have hg := hgap i.val i.property
                have := pow_le_pow_left₀ hδ_pos.le hg 2
                rwa [sq_abs] at this
              exact mul_le_mul_of_nonneg_right hgi (sq_nonneg _)
          _ ≤ ∑' i : ι, (lam i - μ) ^ 2 * ‖inner ℂ (e i) (u n (e i₀))‖ ^ 2 := by
              have hsw := hPw.summable.sum_add_tsum_subtype_compl S
              have hnn : 0 ≤ ∑ i ∈ S, (lam i - μ) ^ 2 * ‖inner ℂ (e i) (u n (e i₀))‖ ^ 2 :=
                Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
              linarith
          _ = ‖w n‖ ^ 2 := hPw.tsum_eq
      rw [le_div_iff₀ (sq_pos_of_pos hδ_pos)]
      linarith
    have hdiff_nonneg : ∀ n, 0 ≤ 1 - ∑ i ∈ S, ‖inner ℂ (e i) (u n (e i₀))‖ ^ 2 := fun n => by
      have hPu := hasSum_norm_sq_basis e (u n (e i₀))
      rw [hu_norm_sq n] at hPu
      have hle := hPu.summable.sum_le_tsum S (fun _ _ => sq_nonneg _)
      rw [hPu.tsum_eq] at hle
      linarith
    have hbound_zero : Tendsto (fun n => ‖w n‖ ^ 2 / δ ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => ‖w n‖ ^ 2) atTop (𝓝 (0 ^ 2)) := hw_tendsto.pow 2
      simpa using h1.div_const (δ ^ 2)
    have hdiff_zero :
        Tendsto (fun n => 1 - ∑ i ∈ S, ‖inner ℂ (e i) (u n (e i₀))‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero hdiff_nonneg hdiff_le hbound_zero
    have hlim := tendsto_const_nhds (x := (1 : ℝ)).sub hdiff_zero
    simpa only [sub_sub_cancel, sub_zero] using hlim
  have hS_tendsto_c :
      Tendsto (fun n => ∑ i ∈ S, ‖inner ℂ (e i) (u n (e i₀))‖ ^ 2) atTop (𝓝 (‖c‖ ^ 2)) := by
    have hterm : ∀ j ∈ S,
        Tendsto (fun n => ‖inner ℂ (e j) (u n (e i₀))‖ ^ 2) atTop
          (𝓝 (‖c * inner ℂ (e j) (e i₀)‖ ^ 2)) := by
      intro j hj
      have hjμ : D.eigenvalues j = μ := (hS_iff j).mp hj
      let T : K →L[ℂ] K := PhysProof.ItFromBit.rankOneOp (e i₀) (e j)
      let yM : M := π.symm T
      have hwj := hweak (yM : H →L[ℂ] H) yM.property
      have hLHS : ∀ n, inner ℂ Ω ((x n * (yM : H →L[ℂ] H)) Ω) =
          (μ : ℂ) * inner ℂ (e j) (u n (e i₀)) := fun n => by
        have hr := hrep (a n * yM)
        rw [map_mul, π.apply_symm_apply] at hr
        change inner ℂ Ω ((x n * (yM : H →L[ℂ] H)) Ω) = operatorTrace (ρ.op * (u n * T)) at hr
        rw [hr, ← mul_assoc, operatorTrace_mul_rankOneOp]
        change inner ℂ (e j) (ρ.op (u n (e i₀))) = _
        rw [← hsym (e j) (u n (e i₀)), D.eigenvalue_eq j, inner_smul_left,
          Complex.conj_ofReal, hjμ]
      have hRHS : inner ℂ Ω ((yM : H →L[ℂ] H) Ω) = (μ : ℂ) * inner ℂ (e j) (e i₀) := by
        have hr := hrep yM
        rw [π.apply_symm_apply] at hr
        rw [hr, operatorTrace_mul_rankOneOp, D.eigenvalue_eq i₀, inner_smul_right]
      simp_rw [hLHS, hRHS] at hwj
      have hμ_ne : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ_pos.ne'
      have hscaled := hwj.const_mul (μ : ℂ)⁻¹
      have hlim_inner :
          Tendsto (fun n => inner ℂ (e j) (u n (e i₀))) atTop (𝓝 (c * inner ℂ (e j) (e i₀))) := by
        have hval : (μ : ℂ)⁻¹ * (c * ((μ : ℂ) * inner ℂ (e j) (e i₀))) =
            c * inner ℂ (e j) (e i₀) := by field_simp [hμ_ne]
        rw [hval] at hscaled
        refine hscaled.congr fun n => ?_
        field_simp [hμ_ne]
      exact (hlim_inner.norm).pow 2
    have hsum := tendsto_finsetSum S hterm
    have hsum_val : ∑ j ∈ S, ‖c * inner ℂ (e j) (e i₀)‖ ^ 2 = ‖c‖ ^ 2 := by
      have hi₀S : i₀ ∈ S := (hS_iff i₀).mpr rfl
      rw [Finset.sum_eq_single i₀]
      · rw [inner_self_eq_norm_sq_to_K, e.orthonormal.1 i₀]
        simp
      · intro j _ hji
        rw [e.orthonormal.2 hji, mul_zero, norm_zero, zero_pow two_ne_zero]
      · intro hni
        exact absurd hi₀S hni
    rwa [hsum_val] at hsum
  have heq : (1 : ℝ) = ‖c‖ ^ 2 := tendsto_nhds_unique hS_tendsto_one hS_tendsto_c
  nlinarith [norm_nonneg c]

private theorem exists_permOp_family {α : Type} [DecidableEq α] :
    ∃ permOp : (α ≃ α) → (lp (fun _ : α => ℂ) 2 →L[ℂ] lp (fun _ : α => ℂ) 2),
      (∀ σ f i, permOp σ f i = f (σ.symm i)) ∧
      (∀ σ i a, permOp σ (lp.single 2 i a) = lp.single 2 (σ i) a) ∧
      permOp (Equiv.refl α) = 1 ∧
      (∀ σ τ, permOp σ * permOp τ = permOp (τ.trans σ)) ∧
      (∀ σ, star (permOp σ) = permOp σ.symm) ∧
      (∀ σ, ‖permOp σ‖ ≤ 1) := by
  let permFun : (α ≃ α) → lp (fun _ : α => ℂ) 2 → lp (fun _ : α => ℂ) 2 := fun σ f =>
    ⟨fun i => f (σ.symm i), by
      have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
      rw [memℓp_gen_iff h2]
      exact σ.symm.summable_iff.mpr ((memℓp_gen_iff h2).mp (lp.memℓp f))⟩
  let permIso : (α ≃ α) → (lp (fun _ : α => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : α => ℂ) 2) := fun σ =>
    { toFun := permFun σ
      invFun := permFun σ.symm
      left_inv := fun f => by apply lp.ext; funext i; change f (σ.symm (σ i)) = f i; simp
      right_inv := fun f => by apply lp.ext; funext i; change f (σ (σ.symm i)) = f i; simp
      map_add' := fun _ _ => by apply lp.ext; funext _; rfl
      map_smul' := fun _ _ => by apply lp.ext; funext _; rfl
      norm_map' := fun f => by
        have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
        have hL : ‖permFun σ f‖ ^ 2 = ∑' i : α, ‖permFun σ f i‖ ^ 2 := by
          simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
            lp.norm_rpow_eq_tsum h2 (permFun σ f)
        have hR : ‖f‖ ^ 2 = ∑' i : α, ‖f i‖ ^ 2 := by
          simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using lp.norm_rpow_eq_tsum h2 f
        have hsq : ‖permFun σ f‖ ^ 2 = ‖f‖ ^ 2 := by
          rw [hL, hR]
          exact σ.symm.tsum_eq (fun i => ‖f i‖ ^ 2)
        change ‖permFun σ f‖ = ‖f‖
        nlinarith [norm_nonneg f, norm_nonneg (permFun σ f)] }
  let permOp : (α ≃ α) → (lp (fun _ : α => ℂ) 2 →L[ℂ] lp (fun _ : α => ℂ) 2) :=
    fun σ => (permIso σ).toLinearIsometry.toContinuousLinearMap
  refine ⟨permOp, fun _ _ _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro σ i a
    apply lp.ext
    funext j
    change (lp.single (E := fun _ : α => ℂ) 2 i a) (σ.symm j) =
      (lp.single (E := fun _ : α => ℂ) 2 (σ i) a) j
    rw [lp.single_apply, lp.single_apply, Pi.single_apply, Pi.single_apply]
    by_cases h : σ.symm j = i
    · have h' : j = σ i := by rw [← h, σ.apply_symm_apply]
      simp [h']
    · have h' : j ≠ σ i := fun heq => h (by rw [heq, σ.symm_apply_apply])
      simp [h, h']
  · ext f i; rfl
  · intro σ τ; ext f i; rfl
  · intro σ
    refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun u v => ?_).symm
    have h := (permIso σ).inner_map_map (permOp σ.symm u) v
    have hleft : permIso σ (permOp σ.symm u) = u := by
      apply lp.ext
      funext i
      change u (σ (σ.symm i)) = u i
      simp
    rw [hleft] at h
    exact h.symm
  · intro σ
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
    rw [one_mul]
    exact le_of_eq ((permIso σ).norm_map f)

private theorem lp_single_smul {α : Type} [DecidableEq α] (i : α) (a : ℂ) :
    lp.single (E := fun _ : α => ℂ) 2 i a = a • lp.single (E := fun _ : α => ℂ) 2 i (1 : ℂ) := by
  apply lp.ext
  funext j
  simp only [FunLike.coe_smul, Pi.smul_apply, lp.single_apply, Pi.single_apply, smul_eq_mul]
  split_ifs <;> simp

private theorem lp_tendsto_inner_of_basis {α : Type} [DecidableEq α]
    (T : ℕ → lp (fun _ : α => ℂ) 2 →L[ℂ] lp (fun _ : α => ℂ) 2)
    (C : ℝ) (hC : 0 ≤ C) (hnorm : ∀ n, ‖T n‖ ≤ C)
    (hbasis : ∀ i j : α,
      Tendsto (fun n => inner ℂ (lp.single 2 i (1 : ℂ)) (T n (lp.single 2 j (1 : ℂ))))
        atTop (𝓝 0))
    (u v : lp (fun _ : α => ℂ) 2) :
    Tendsto (fun n => inner ℂ u (T n v)) atTop (𝓝 0) := by
  let S : Submodule ℂ (lp (fun _ : α => ℂ) 2) :=
    Submodule.span ℂ (Set.range (fun i : α => lp.single 2 i (1 : ℂ)))
  have hD : Dense (S : Set (lp (fun _ : α => ℂ) 2)) := by
    intro f
    have hsum : HasSum (fun i : α => f i • lp.single 2 i (1 : ℂ)) f :=
      (lp.hasSum_single (by norm_num) f).congr_fun fun i => (lp_single_smul i (f i)).symm
    refine mem_closure_of_tendsto hsum (Eventually.of_forall fun s => ?_)
    exact Submodule.sum_mem S fun i _ =>
      S.smul_mem (f i) (Submodule.subset_span ⟨i, rfl⟩)
  have hSS : ∀ z ∈ S, ∀ w ∈ S,
      Tendsto (fun n => inner ℂ z (T n w)) atTop (𝓝 0) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      intro w hw
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨j, rfl⟩ := hw
        exact hbasis i j
      | zero =>
        simpa only [map_zero, inner_zero_right] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))
      | add w₁ w₂ _ _ h₁ h₂ =>
        simpa only [map_add, inner_add_right, add_zero] using h₁.add h₂
      | smul a w _ hw' =>
        simpa only [map_smul, inner_smul_right, mul_zero] using hw'.const_mul a
    | zero =>
      intro w _
      simpa only [inner_zero_left] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))
    | add z₁ z₂ _ _ h₁ h₂ =>
      intro w hw
      simpa only [inner_add_left, add_zero] using (h₁ w hw).add (h₂ w hw)
    | smul a z _ hz' =>
      intro w hw
      simpa only [inner_smul_left, mul_zero] using (hz' w hw).const_mul (starRingEnd ℂ a)
  have hright : ∀ w ∈ S, Tendsto (fun n => inner ℂ u (T n w)) atTop (𝓝 0) := fun w hw =>
    PhysProof.FockWeakMixing.tendsto_inner_of_dense_bounded atTop (S : Set _) hD
      (fun n => T n w) (C * ‖w‖) (mul_nonneg hC (norm_nonneg w))
      (fun n => ((T n).le_opNorm w).trans (mul_le_mul_of_nonneg_right (hnorm n) (norm_nonneg w)))
      (fun z hz => hSS z hz w hw) u
  have hadj : Tendsto (fun n => inner ℂ v ((T n).adjoint u)) atTop (𝓝 0) := by
    refine PhysProof.FockWeakMixing.tendsto_inner_of_dense_bounded atTop (S : Set _) hD
      (fun n => (T n).adjoint u) (C * ‖u‖) (mul_nonneg hC (norm_nonneg u)) (fun n => ?_)
      (fun w hw => ?_) v
    · calc ‖(T n).adjoint u‖ ≤ ‖(T n).adjoint‖ * ‖u‖ := (T n).adjoint.le_opNorm u
        _ = ‖T n‖ * ‖u‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
        _ ≤ C * ‖u‖ := mul_le_mul_of_nonneg_right (hnorm n) (norm_nonneg u)
    · have heq : (fun n => inner ℂ w ((T n).adjoint u)) =
          fun n => starRingEnd ℂ (inner ℂ u (T n w)) := by
        funext n
        rw [← inner_conj_symm, ContinuousLinearMap.adjoint_inner_left]
      rw [heq]
      have h1 := (Complex.continuous_conj.tendsto 0).comp (hright w hw)
      simpa only [Function.comp_def, map_zero] using h1
  have hfinal := (Complex.continuous_conj.tendsto 0).comp hadj
  refine hfinal.congr fun n => ?_
  change starRingEnd ℂ (inner ℂ v ((T n).adjoint u)) = inner ℂ u (T n v)
  rw [inner_conj_symm, ContinuousLinearMap.adjoint_inner_left]

private theorem exists_shift2Z_and_mat2Z :
    ∃ (shift2Z : ℤ → (lp (fun _ : Fin 2 × ℤ => ℂ) 2 →L[ℂ] lp (fun _ : Fin 2 × ℤ => ℂ) 2))
      (mat2Z : Matrix (Fin 2) (Fin 2) ℂ →
        (lp (fun _ : Fin 2 × ℤ => ℂ) 2 →L[ℂ] lp (fun _ : Fin 2 × ℤ => ℂ) 2)),
      shift2Z 0 = 1 ∧
      (∀ m₁ m₂, shift2Z m₁ * shift2Z m₂ = shift2Z (m₁ + m₂)) ∧
      (∀ m, star (shift2Z m) = shift2Z (-m)) ∧
      (∀ m, ‖shift2Z m‖ ≤ 1) ∧
      (∀ m i k a, shift2Z m (lp.single 2 (i, k) a) = lp.single 2 (i, k + m) a) ∧
      (∀ A f i k, mat2Z A f (i, k) = A i 0 * f (0, k) + A i 1 * f (1, k)) ∧
      mat2Z 1 = 1 ∧
      (∀ A B, mat2Z (A * B) = mat2Z A * mat2Z B) ∧
      (∀ A B, mat2Z (A - B) = mat2Z A - mat2Z B) ∧
      (∀ A, star (mat2Z A) = mat2Z A.conjTranspose) ∧
      (∀ A m, mat2Z A * shift2Z m = shift2Z m * mat2Z A) ∧
      (∀ A, ‖mat2Z A‖ ≤ 2 * (‖A 0 0‖ + ‖A 0 1‖ + ‖A 1 0‖ + ‖A 1 1‖)) := by
  obtain ⟨permOp, hp_app, hp_single, _, _, hp_star, hp_norm⟩ :=
    exists_permOp_family (α := Fin 2 × ℤ)
  let shift2Z : ℤ → (lp (fun _ : Fin 2 × ℤ => ℂ) 2 →L[ℂ] lp (fun _ : Fin 2 × ℤ => ℂ) 2) :=
    fun m => permOp (Equiv.prodCongrRight (fun _ : Fin 2 => Equiv.addRight m))
  let swap2Z : lp (fun _ : Fin 2 × ℤ => ℂ) 2 →L[ℂ] lp (fun _ : Fin 2 × ℤ => ℂ) 2 :=
    permOp (Equiv.prodCongrLeft (fun _ : ℤ => Equiv.swap (0 : Fin 2) 1))
  let diag0Fun : lp (fun _ : Fin 2 × ℤ => ℂ) 2 → lp (fun _ : Fin 2 × ℤ => ℂ) 2 := fun f =>
    ⟨fun p => if p.1 = 0 then f p else 0, by
      have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
      rw [memℓp_gen_iff h2]
      have hf := (memℓp_gen_iff h2).mp (lp.memℓp f)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hf ⊢
      refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun p => ?_) hf
      split_ifs
      · exact le_rfl
      · simp only [norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _⟩
  let diag0 : lp (fun _ : Fin 2 × ℤ => ℂ) 2 →L[ℂ] lp (fun _ : Fin 2 × ℤ => ℂ) 2 :=
    ({ toFun := diag0Fun
       map_add' := fun u v => by
         apply lp.ext; funext p
         change (if p.1 = 0 then u p + v p else 0) =
           (if p.1 = 0 then u p else 0) + (if p.1 = 0 then v p else 0)
         split_ifs <;> simp
       map_smul' := fun c u => by
         apply lp.ext; funext p
         change (if p.1 = 0 then c * u p else 0) = c * (if p.1 = 0 then u p else 0)
         split_ifs <;> simp } :
      lp (fun _ : Fin 2 × ℤ => ℂ) 2 →ₗ[ℂ] lp (fun _ : Fin 2 × ℤ => ℂ) 2).mkContinuous 1 fun f => by
        rw [one_mul]
        have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
        have hL : ‖diag0Fun f‖ ^ 2 = ∑' p : Fin 2 × ℤ, ‖diag0Fun f p‖ ^ 2 := by
          simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
            lp.norm_rpow_eq_tsum h2 (diag0Fun f)
        have hR : ‖f‖ ^ 2 = ∑' p : Fin 2 × ℤ, ‖f p‖ ^ 2 := by
          simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using lp.norm_rpow_eq_tsum h2 f
        have hsumL : Summable (fun p : Fin 2 × ℤ => ‖diag0Fun f p‖ ^ 2) := by
          simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
            (memℓp_gen_iff h2).mp (lp.memℓp (diag0Fun f))
        have hsumR : Summable (fun p : Fin 2 × ℤ => ‖f p‖ ^ 2) := by
          simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
            (memℓp_gen_iff h2).mp (lp.memℓp f)
        have hsq : ‖diag0Fun f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
          rw [hL, hR]
          refine hsumL.tsum_le_tsum (fun p => ?_) hsumR
          change ‖if p.1 = 0 then f p else 0‖ ^ 2 ≤ ‖f p‖ ^ 2
          split_ifs
          · exact le_rfl
          · simp only [norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _
        change ‖diag0Fun f‖ ≤ ‖f‖
        nlinarith [norm_nonneg (diag0Fun f), norm_nonneg f]
  have hdiag0_star : star diag0 = diag0 := by
    refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun u v => ?_).symm
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun p => ?_
    change inner ℂ (if p.1 = 0 then u p else 0) (v p) =
      inner ℂ (u p) (if p.1 = 0 then v p else 0)
    split_ifs <;> simp
  have hswap_star : star swap2Z = swap2Z := by
    dsimp only [swap2Z]
    rw [hp_star]
    ext f ⟨i, k⟩
    rw [hp_app, hp_app]
    rfl
  let mat2Z : Matrix (Fin 2) (Fin 2) ℂ →
      (lp (fun _ : Fin 2 × ℤ => ℂ) 2 →L[ℂ] lp (fun _ : Fin 2 × ℤ => ℂ) 2) := fun A =>
    A 0 0 • diag0 + A 0 1 • (diag0 * swap2Z) + A 1 0 • (swap2Z * diag0) + A 1 1 • (1 - diag0)
  have hmat_app : ∀ A f i k, mat2Z A f (i, k) = A i 0 * f (0, k) + A i 1 * f (1, k) := by
    intro A f i k
    fin_cases i
    · change A 0 0 * (if (0 : Fin 2) = 0 then f (0, k) else 0) +
        A 0 1 * (if (0 : Fin 2) = 0 then (swap2Z f) (0, k) else 0) +
        A 1 0 * (swap2Z (diag0 f)) (0, k) +
        A 1 1 * (f (0, k) - if (0 : Fin 2) = 0 then f (0, k) else 0) = _
      have hs1 : (swap2Z f) (0, k) = f (1, k) := by rw [hp_app]; rfl
      have hs2 : (swap2Z (diag0 f)) (0, k) = 0 := by
        rw [hp_app]
        change (if (1 : Fin 2) = 0 then f (1, k) else 0) = 0
        simp
      rw [hs1, hs2]; simp
    · change A 0 0 * (if (1 : Fin 2) = 0 then f (1, k) else 0) +
        A 0 1 * (if (1 : Fin 2) = 0 then (swap2Z f) (1, k) else 0) +
        A 1 0 * (swap2Z (diag0 f)) (1, k) +
        A 1 1 * (f (1, k) - if (1 : Fin 2) = 0 then f (1, k) else 0) = _
      have hs2 : (swap2Z (diag0 f)) (1, k) = f (0, k) := by
        rw [hp_app]; change (if (0 : Fin 2) = 0 then f (0, k) else 0) = f (0, k); simp
      rw [hs2]; simp
  refine ⟨shift2Z, mat2Z, ?_, ?_, ?_, fun m => hp_norm _, fun m i k a => hp_single _ (i, k) a,
    hmat_app, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext f ⟨i, k⟩; rw [hp_app]; change f (i, k - 0) = f (i, k); rw [sub_zero]
  · intro m₁ m₂; ext f ⟨i, k⟩
    change shift2Z m₁ (shift2Z m₂ f) (i, k) = shift2Z (m₁ + m₂) f (i, k)
    rw [hp_app, hp_app, hp_app]; change f (i, k - m₁ - m₂) = f (i, k - (m₁ + m₂)); rw [sub_sub]
  · intro m; dsimp only [shift2Z]; rw [hp_star]; ext f ⟨i, k⟩
    rw [hp_app, hp_app]; change f (i, k + m) = f (i, k - -m); rw [sub_neg_eq_add]
  · ext f ⟨i, k⟩; change mat2Z 1 f (i, k) = f (i, k); rw [hmat_app]
    fin_cases i
    · change (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * f (0, k) +
        (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * f (1, k) = f (0, k); simp
    · change (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * f (0, k) +
        (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1 * f (1, k) = f (1, k); simp
  · intro A B; ext f ⟨i, k⟩
    change mat2Z (A * B) f (i, k) = mat2Z A (mat2Z B f) (i, k)
    rw [hmat_app, hmat_app, hmat_app, hmat_app]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring
  · intro A B; ext f ⟨i, k⟩
    change mat2Z (A - B) f (i, k) = mat2Z A f (i, k) - mat2Z B f (i, k)
    rw [hmat_app, hmat_app, hmat_app]; simp only [Matrix.sub_apply]; ring
  · intro A; dsimp only [mat2Z]
    simp only [star_add, star_smul, star_mul, star_sub, star_one, hdiag0_star, hswap_star,
      Matrix.conjTranspose_apply, RCLike.star_def]
    abel
  · intro A m; ext f ⟨i, k⟩
    change mat2Z A (shift2Z m f) (i, k) = shift2Z m (mat2Z A f) (i, k)
    rw [hmat_app, hp_app, hp_app, hp_app, hmat_app]
    rfl
  · intro A
    have h1 : ‖(1 : lp (fun _ : Fin 2 × ℤ => ℂ) 2 →L[ℂ] lp (fun _ : Fin 2 × ℤ => ℂ) 2)‖ ≤ 1 :=
      ContinuousLinearMap.norm_id_le
    have hd : ‖diag0‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
    have hs : ‖swap2Z‖ ≤ 1 := hp_norm _
    have h01 : ‖diag0 * swap2Z‖ ≤ 1 :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (by nlinarith [norm_nonneg diag0, norm_nonneg swap2Z])
    have h10 : ‖swap2Z * diag0‖ ≤ 1 :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (by nlinarith [norm_nonneg diag0, norm_nonneg swap2Z])
    have h11 : ‖(1 : lp (fun _ : Fin 2 × ℤ => ℂ) 2 →L[ℂ] lp (fun _ : Fin 2 × ℤ => ℂ) 2) - diag0‖ ≤
        2 := (norm_sub_le _ _).trans (by linarith)
    dsimp only [mat2Z]
    have ht1 := norm_add_le
      (A 0 0 • diag0 + A 0 1 • (diag0 * swap2Z) + A 1 0 • (swap2Z * diag0)) (A 1 1 • (1 - diag0))
    have ht2 := norm_add_le
      (A 0 0 • diag0 + A 0 1 • (diag0 * swap2Z)) (A 1 0 • (swap2Z * diag0))
    have ht3 := norm_add_le (A 0 0 • diag0) (A 0 1 • (diag0 * swap2Z))
    simp only [norm_smul] at ht1 ht2 ht3
    nlinarith [norm_nonneg (A 0 0), norm_nonneg (A 0 1), norm_nonneg (A 1 0), norm_nonneg (A 1 1)]

private theorem exists_blaschke_of_shift2Z
    (shift2Z : ℤ → (lp (fun _ : Fin 2 × ℤ => ℂ) 2 →L[ℂ] lp (fun _ : Fin 2 × ℤ => ℂ) 2))
    (h0 : shift2Z 0 = 1)
    (hmul : ∀ m₁ m₂, shift2Z m₁ * shift2Z m₂ = shift2Z (m₁ + m₂))
    (hstar : ∀ m, star (shift2Z m) = shift2Z (-m))
    (hnorm : ∀ m, ‖shift2Z m‖ ≤ 1)
    (hsingle : ∀ m i k a, shift2Z m (lp.single 2 (i, k) a) = lp.single 2 (i, k + m) a) :
    ∃ blaschke : ℤ → (lp (fun _ : Fin 2 × ℤ => ℂ) 2 →L[ℂ] lp (fun _ : Fin 2 × ℤ => ℂ) 2),
      (∀ m, star (blaschke m) * blaschke m = 1) ∧
      (∀ m, blaschke m * star (blaschke m) = 1) ∧
      (∀ m, ‖blaschke m‖ ≤ 1) ∧
      (∀ (y : lp (fun _ : Fin 2 × ℤ => ℂ) 2 →L[ℂ] lp (fun _ : Fin 2 × ℤ => ℂ) 2) (n : ℕ),
        y * shift2Z 1 = shift2Z 1 * y →
        y * blaschke ((n : ℤ) + 1) = blaschke ((n : ℤ) + 1) * y) ∧
      (∀ (i j : Fin 2) (p q : ℤ) (n : ℕ), (p - q).natAbs ≤ n →
        inner ℂ (lp.single (E := fun _ : Fin 2 × ℤ => ℂ) 2 (i, p) (1 : ℂ))
          (blaschke ((n : ℤ) + 1)
            (lp.single (E := fun _ : Fin 2 × ℤ => ℂ) 2 (j, q) (1 : ℂ))) =
        (1 / 2 : ℂ) * inner ℂ (lp.single (E := fun _ : Fin 2 × ℤ => ℂ) 2 (i, p) (1 : ℂ))
          (lp.single (E := fun _ : Fin 2 × ℤ => ℂ) 2 (j, q) (1 : ℂ))) := by
  let blaschkeInv : ℤ → (lp (fun _ : Fin 2 × ℤ => ℂ) 2 →L[ℂ] lp (fun _ : Fin 2 × ℤ => ℂ) 2) :=
    fun m => ∑' k : ℕ, ((-1 / 2 : ℂ) ^ k) • shift2Z ((k : ℤ) * m)
  have hsum_inv : ∀ m : ℤ,
      Summable (fun k : ℕ => ((-1 / 2 : ℂ) ^ k) • shift2Z ((k : ℤ) * m)) := fun m => by
    refine Summable.of_norm_bounded (g := fun k : ℕ => (1 / 2 : ℝ) ^ k)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)) fun k => ?_
    rw [norm_smul, norm_pow]
    have hc : ‖(-1 / 2 : ℂ)‖ = 1 / 2 := by rw [neg_div, norm_neg, norm_div, norm_one]; norm_num
    rw [hc]
    exact (mul_le_mul_of_nonneg_left (hnorm _) (by positivity)).trans_eq (mul_one _)
  have hinv_left : ∀ m : ℤ, (1 + (1 / 2 : ℂ) • shift2Z m) * blaschkeInv m = 1 := fun m => by
    let f : ℕ → (lp (fun _ : Fin 2 × ℤ => ℂ) 2 →L[ℂ] lp (fun _ : Fin 2 × ℤ => ℂ) 2) :=
      fun k => ((-1 / 2 : ℂ) ^ k) • shift2Z ((k : ℤ) * m)
    have hf : HasSum f (blaschkeInv m) := (hsum_inv m).hasSum
    have hshift : HasSum (fun k => f (k + 1)) (blaschkeInv m - f 0) := by
      simpa [Finset.sum_range_one] using (hasSum_nat_add_iff' 1).mpr hf
    have hmul' := hf.mul_left ((1 / 2 : ℂ) • shift2Z m)
    have hterm : (fun k => ((1 / 2 : ℂ) • shift2Z m) * f k) = fun k => -f (k + 1) := by
      funext k; dsimp only [f]; rw [smul_mul_smul_comm, hmul, ← neg_smul]
      congr 1
      · rw [pow_succ']; ring
      · congr 1; push_cast; ring
    rw [hterm] at hmul'
    have heq := hmul'.unique hshift.neg
    have hf0 : f 0 = 1 := by dsimp only [f]; simp [h0]
    rw [add_mul, one_mul, heq, hf0]; abel
  have hinv_comm :
      ∀ {m : ℤ} {y : lp (fun _ : Fin 2 × ℤ => ℂ) 2 →L[ℂ] lp (fun _ : Fin 2 × ℤ => ℂ) 2},
      y * shift2Z m = shift2Z m * y → y * blaschkeInv m = blaschkeInv m * y := by
    intro m y hy
    have hpow : ∀ k : ℕ, y * shift2Z ((k : ℤ) * m) = shift2Z ((k : ℤ) * m) * y := fun k => by
      induction k with
      | zero => simp [h0]
      | succ k ih =>
        have hk : ((k + 1 : ℕ) : ℤ) * m = (k : ℤ) * m + m := by push_cast; ring
        rw [hk, ← hmul, ← mul_assoc, ih, mul_assoc, hy, ← mul_assoc]
    have hf := (hsum_inv m).hasSum
    have hL := hf.mul_left y
    have hfun : (fun k : ℕ => y * (((-1 / 2 : ℂ) ^ k) • shift2Z ((k : ℤ) * m))) =
        fun k : ℕ => (((-1 / 2 : ℂ) ^ k) • shift2Z ((k : ℤ) * m)) * y := by
      funext k; rw [mul_smul_comm, smul_mul_assoc, hpow k]
    rw [hfun] at hL
    exact hL.unique (hf.mul_right y)
  have hinv_star : ∀ m : ℤ, star (blaschkeInv m) = blaschkeInv (-m) := fun m => by
    have hst : HasSum (fun k : ℕ => star (((-1 / 2 : ℂ) ^ k) • shift2Z ((k : ℤ) * m)))
        (star (blaschkeInv m)) :=
      (hsum_inv m).hasSum.map
        (starAddEquiv : (lp (fun _ : Fin 2 × ℤ => ℂ) 2 →L[ℂ] lp (fun _ : Fin 2 × ℤ => ℂ) 2) ≃+ _)
        continuous_star
    have hfun : (fun k : ℕ => star (((-1 / 2 : ℂ) ^ k) • shift2Z ((k : ℤ) * m))) =
        fun k : ℕ => ((-1 / 2 : ℂ) ^ k) • shift2Z ((k : ℤ) * (-m)) := by
      funext k; rw [star_smul, hstar, star_pow]
      have hc : star (-1 / 2 : ℂ) = (-1 / 2 : ℂ) := by simp
      rw [hc, mul_neg]
    rw [hfun] at hst
    exact hst.unique (hsum_inv (-m)).hasSum
  let blaschke : ℤ → (lp (fun _ : Fin 2 × ℤ => ℂ) 2 →L[ℂ] lp (fun _ : Fin 2 × ℤ => ℂ) 2) :=
    fun m => (shift2Z m + (1 / 2 : ℂ) • 1) * blaschkeInv m
  have hB_star : ∀ m : ℤ, star (blaschke m) = blaschke (-m) := fun m => by
    dsimp only [blaschke]
    rw [star_mul, star_add, star_smul, star_one, hstar, hinv_star]
    have hc : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
    rw [hc]
    have hc' : (shift2Z (-m) + (1 / 2 : ℂ) • 1) * shift2Z (-m) =
        shift2Z (-m) * (shift2Z (-m) + (1 / 2 : ℂ) • 1) := by
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    exact (hinv_comm hc').symm
  have hB_iso : ∀ m : ℤ, star (blaschke m) * blaschke m = 1 := fun m => by
    rw [hB_star]; dsimp only [blaschke]
    have hc1 : (1 + (1 / 2 : ℂ) • shift2Z (-m)) * shift2Z (-m) =
        shift2Z (-m) * (1 + (1 / 2 : ℂ) • shift2Z (-m)) := by
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    have hinv_r : blaschkeInv (-m) * (1 + (1 / 2 : ℂ) • shift2Z (-m)) = 1 := by
      rw [← hinv_comm hc1, hinv_left]
    have hc2 : (shift2Z (-m) + (1 / 2 : ℂ) • 1) * shift2Z (-m) =
        shift2Z (-m) * (shift2Z (-m) + (1 / 2 : ℂ) • 1) := by
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    have hmid : (shift2Z (-m) + (1 / 2 : ℂ) • 1) * (shift2Z m + (1 / 2 : ℂ) • 1) =
        (1 + (1 / 2 : ℂ) • shift2Z (-m)) * (1 + (1 / 2 : ℂ) • shift2Z m) := by
      simp only [add_mul, mul_add, smul_add, smul_mul_assoc, mul_smul_comm, one_mul,
        mul_one, hmul, neg_add_cancel, h0]
      abel
    calc (shift2Z (-m) + (1 / 2 : ℂ) • 1) * blaschkeInv (-m) *
          ((shift2Z m + (1 / 2 : ℂ) • 1) * blaschkeInv m)
        = blaschkeInv (-m) * ((shift2Z (-m) + (1 / 2 : ℂ) • 1) *
          (shift2Z m + (1 / 2 : ℂ) • 1)) * blaschkeInv m := by
            rw [hinv_comm hc2]; simp only [mul_assoc]
      _ = (blaschkeInv (-m) * (1 + (1 / 2 : ℂ) • shift2Z (-m))) *
          ((1 + (1 / 2 : ℂ) • shift2Z m) * blaschkeInv m) := by
            rw [hmid]; simp only [mul_assoc]
      _ = 1 := by rw [hinv_r, hinv_left, one_mul]
  refine ⟨blaschke, hB_iso, fun m => by
      have h := hB_iso (-m); rwa [hB_star, neg_neg, ← hB_star] at h, ?_, ?_, ?_⟩
  · intro m
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul]
    have hinner : inner ℂ (blaschke m v) (blaschke m v) = inner ℂ v v := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
      change inner ℂ v ((star (blaschke m) * blaschke m) v) = inner ℂ v v
      rw [hB_iso m, _root_.one_apply_eq_self]
    have hre : RCLike.re (inner ℂ (blaschke m v) (blaschke m v)) = RCLike.re (inner ℂ v v) :=
      congrArg Complex.re hinner
    rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at hre
    nlinarith [norm_nonneg (blaschke m v), norm_nonneg v]
  · intro y n hy
    have hnat : ∀ m : ℕ, y * shift2Z (m : ℤ) = shift2Z (m : ℤ) * y := fun m => by
      induction m with
      | zero => simp [h0]
      | succ m ih =>
        have hm : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
        rw [hm, ← hmul, ← mul_assoc, ih, mul_assoc, hy, ← mul_assoc]
    have hsh : y * shift2Z ((n : ℤ) + 1) = shift2Z ((n : ℤ) + 1) * y := by
      simpa [Nat.cast_add, Nat.cast_one] using hnat (n + 1)
    have hinv := hinv_comm hsh
    dsimp only [blaschke]
    calc y * ((shift2Z ((n : ℤ) + 1) + (1 / 2 : ℂ) • 1) * blaschkeInv ((n : ℤ) + 1))
        = (y * shift2Z ((n : ℤ) + 1) + (1 / 2 : ℂ) • y) * blaschkeInv ((n : ℤ) + 1) := by
            rw [← mul_assoc, mul_add, mul_smul_comm, mul_one]
      _ = (shift2Z ((n : ℤ) + 1) * y + (1 / 2 : ℂ) • y) * blaschkeInv ((n : ℤ) + 1) := by rw [hsh]
      _ = (shift2Z ((n : ℤ) + 1) + (1 / 2 : ℂ) • 1) * (y * blaschkeInv ((n : ℤ) + 1)) := by
            simp only [add_mul, smul_mul_assoc, one_mul, mul_assoc]
      _ = (shift2Z ((n : ℤ) + 1) + (1 / 2 : ℂ) • 1) * blaschkeInv ((n : ℤ) + 1) * y := by
            rw [hinv, mul_assoc]
  · intro i j p q n hn
    have hdecomp : blaschke ((n : ℤ) + 1) =
        (1 / 2 : ℂ) • 1 + (3 / 4 : ℂ) • (shift2Z ((n : ℤ) + 1) * blaschkeInv ((n : ℤ) + 1)) := by
      have h1 : (1 / 2 : ℂ) •
          (1 : lp (fun _ : Fin 2 × ℤ => ℂ) 2 →L[ℂ] lp (fun _ : Fin 2 × ℤ => ℂ) 2) =
          ((1 / 2 : ℂ) • (1 + (1 / 2 : ℂ) • shift2Z ((n : ℤ) + 1))) *
            blaschkeInv ((n : ℤ) + 1) := by
        rw [smul_mul_assoc, hinv_left]
      rw [h1, ← smul_mul_assoc, ← add_mul]
      dsimp only [blaschke]
      congr 1
      rw [smul_add, smul_smul, add_assoc, ← add_smul]
      have hcoeff : (1 / 2 : ℂ) * (1 / 2 : ℂ) + (3 / 4 : ℂ) = 1 := by norm_num
      rw [hcoeff, one_smul, add_comm]
    rw [hdecomp, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
      _root_.one_apply_eq_self, inner_add_right, inner_smul_right, inner_smul_right]
    suffices hzero : inner ℂ (lp.single (E := fun _ : Fin 2 × ℤ => ℂ) 2 (i, p) (1 : ℂ))
        ((shift2Z ((n : ℤ) + 1) * blaschkeInv ((n : ℤ) + 1))
          (lp.single (E := fun _ : Fin 2 × ℤ => ℂ) 2 (j, q) (1 : ℂ))) = 0 by
      rw [hzero, mul_zero, add_zero]
    let L : (lp (fun _ : Fin 2 × ℤ => ℂ) 2 →L[ℂ] lp (fun _ : Fin 2 × ℤ => ℂ) 2) →L[ℂ] ℂ :=
      (innerSL ℂ (lp.single (E := fun _ : Fin 2 × ℤ => ℂ) 2 (i, p) (1 : ℂ))).comp
        ((shift2Z ((n : ℤ) + 1)).comp
          (ContinuousLinearMap.apply ℂ (lp (fun _ : Fin 2 × ℤ => ℂ) 2)
            (lp.single (E := fun _ : Fin 2 × ℤ => ℂ) 2 (j, q) (1 : ℂ))))
    have hsum := ((hsum_inv ((n : ℤ) + 1)).hasSum).mapL L
    have hterm : ∀ k : ℕ, L (((-1 / 2 : ℂ) ^ k) • shift2Z ((k : ℤ) * ((n : ℤ) + 1))) = 0 := by
      intro k
      change inner ℂ (lp.single 2 (i, p) (1 : ℂ))
        (shift2Z ((n : ℤ) + 1) ((((-1 / 2 : ℂ) ^ k) • shift2Z ((k : ℤ) * ((n : ℤ) + 1)))
          (lp.single 2 (j, q) (1 : ℂ)))) = 0
      rw [_root_.smul_apply, map_smul, inner_smul_right, hsingle, hsingle,
        lp.inner_single_left, lp.single_apply, Pi.single_apply]
      have hne : (i, p) ≠ (j, q + (k : ℤ) * ((n : ℤ) + 1) + ((n : ℤ) + 1)) := by
        intro heq
        have hp : p = q + (k : ℤ) * ((n : ℤ) + 1) + ((n : ℤ) + 1) := congrArg Prod.snd heq
        have hkn : (0 : ℤ) ≤ (k : ℤ) * ((n : ℤ) + 1) := by positivity
        omega
      simp [hne]
    simp_rw [hterm] at hsum
    exact hsum.unique hasSum_zero

private theorem exists_rotMat_family :
    ∃ rotMat : ℝ → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ θ, (rotMat θ).conjTranspose * rotMat θ = 1 ∧
        rotMat θ * (rotMat θ).conjTranspose = 1) ∧
      (∀ θ, ‖(rotMat θ - 1) 0 0‖ = |Real.cos θ - 1| ∧
        ‖(rotMat θ - 1) 0 1‖ = |Real.sin θ| ∧
        ‖(rotMat θ - 1) 1 0‖ = |Real.sin θ| ∧
        ‖(rotMat θ - 1) 1 1‖ = |Real.cos θ - 1|) ∧
      (∀ θ, (rotMat θ).conjTranspose 0 1 = (Real.sin θ : ℂ) ∧
        (rotMat θ).conjTranspose 1 1 = (Real.cos θ : ℂ)) := by
  let rotMat : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun θ =>
    ![![(Real.cos θ : ℂ), -(Real.sin θ : ℂ)], ![(Real.sin θ : ℂ), (Real.cos θ : ℂ)]]
  refine ⟨rotMat, fun θ => ?_, fun θ => ?_, fun θ => ?_⟩
  · have hcs : ((Real.cos θ : ℂ)) ^ 2 + ((Real.sin θ : ℂ)) ^ 2 = 1 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
        Real.cos_sq_add_sin_sq, Complex.ofReal_one]
    constructor <;>
    · ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp only [Matrix.conjTranspose_apply]
      fin_cases i <;> fin_cases j <;>
        simp [rotMat, -Complex.ofReal_cos, -Complex.ofReal_sin]
      · linear_combination hcs
      · ring
      · ring
      · linear_combination hcs
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Matrix.sub_apply, Matrix.one_apply_eq]
      change ‖(Real.cos θ : ℂ) - 1‖ = |Real.cos θ - 1|
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    · rw [Matrix.sub_apply, Matrix.one_apply_ne (by decide)]
      change ‖-(Real.sin θ : ℂ) - 0‖ = |Real.sin θ|
      rw [sub_zero, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    · rw [Matrix.sub_apply, Matrix.one_apply_ne (by decide)]
      change ‖(Real.sin θ : ℂ) - 0‖ = |Real.sin θ|
      rw [sub_zero, Complex.norm_real, Real.norm_eq_abs]
    · rw [Matrix.sub_apply, Matrix.one_apply_eq]
      change ‖(Real.cos θ : ℂ) - 1‖ = |Real.cos θ - 1|
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  · simp only [Matrix.conjTranspose_apply]
    simp [rotMat, -Complex.ofReal_cos, -Complex.ofReal_sin]

private theorem witness1_comm_ne_aux
    (shift2Z : ℤ → (lp (fun _ : Fin 2 × ℤ => ℂ) 2 →L[ℂ] lp (fun _ : Fin 2 × ℤ => ℂ) 2))
    (mat2Z : Matrix (Fin 2) (Fin 2) ℂ →
      (lp (fun _ : Fin 2 × ℤ => ℂ) 2 →L[ℂ] lp (fun _ : Fin 2 × ℤ => ℂ) 2))
    (blaschke : ℤ → (lp (fun _ : Fin 2 × ℤ => ℂ) 2 →L[ℂ] lp (fun _ : Fin 2 × ℤ => ℂ) 2))
    (rotMat : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hmat_app : ∀ A f i k, mat2Z A f (i, k) = A i 0 * f (0, k) + A i 1 * f (1, k))
    (hmat_star : ∀ A, star (mat2Z A) = mat2Z A.conjTranspose)
    (hmat_comm : ∀ A m, mat2Z A * shift2Z m = shift2Z m * mat2Z A)
    (hB_inner : ∀ (i j : Fin 2) (p q : ℤ) (n : ℕ), (p - q).natAbs ≤ n →
      inner ℂ (lp.single (E := fun _ : Fin 2 × ℤ => ℂ) 2 (i, p) (1 : ℂ))
        (blaschke ((n : ℤ) + 1)
          (lp.single (E := fun _ : Fin 2 × ℤ => ℂ) 2 (j, q) (1 : ℂ))) =
      (1 / 2 : ℂ) * inner ℂ (lp.single (E := fun _ : Fin 2 × ℤ => ℂ) 2 (i, p) (1 : ℂ))
        (lp.single (E := fun _ : Fin 2 × ℤ => ℂ) 2 (j, q) (1 : ℂ)))
    (hrot_ct : ∀ θ, (rotMat θ).conjTranspose 0 1 = (Real.sin θ : ℂ) ∧
      (rotMat θ).conjTranspose 1 1 = (Real.cos θ : ℂ))
    (n : ℕ) :
    ∃ y : lp (fun _ : Fin 2 × ℤ => ℂ) 2 →L[ℂ] lp (fun _ : Fin 2 × ℤ => ℂ) 2,
      y * shift2Z 1 = shift2Z 1 * y ∧
      inner ℂ (lp.single (E := fun _ : Fin 2 × ℤ => ℂ) 2 ((0 : Fin 2), (0 : ℤ)) (1 : ℂ))
        (((mat2Z (rotMat (1 / ((n : ℝ) + 2))) * blaschke ((n : ℤ) + 1)) * y -
          y * (mat2Z (rotMat (1 / ((n : ℝ) + 2))) * blaschke ((n : ℤ) + 1)))
          (lp.single (E := fun _ : Fin 2 × ℤ => ℂ) 2 ((0 : Fin 2), (0 : ℤ)) (1 : ℂ))) ≠ 0 := by
  let Ω : lp (fun _ : Fin 2 × ℤ => ℂ) 2 := lp.single 2 ((0 : Fin 2), (0 : ℤ)) (1 : ℂ)
  let θ : ℝ := 1 / ((n : ℝ) + 2)
  let x : lp (fun _ : Fin 2 × ℤ => ℂ) 2 →L[ℂ] lp (fun _ : Fin 2 × ℤ => ℂ) 2 :=
    mat2Z (rotMat θ) * blaschke ((n : ℤ) + 1)
  let E01 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
  let y : lp (fun _ : Fin 2 × ℤ => ℂ) 2 →L[ℂ] lp (fun _ : Fin 2 × ℤ => ℂ) 2 := mat2Z E01
  refine ⟨y, hmat_comm E01 1, ?_⟩
  have hyΩ : y Ω = 0 := by
    apply lp.ext; funext ⟨i, k⟩; rw [hmat_app]
    fin_cases i <;> simp [E01, Ω, lp.single_apply, Pi.single_apply]
  have hxy0 : (x * y) Ω = 0 := by change x (y Ω) = 0; rw [hyΩ, map_zero]
  have hstar_yΩ : (star y) Ω = lp.single 2 ((1 : Fin 2), (0 : ℤ)) (1 : ℂ) := by
    apply lp.ext; funext ⟨i, k⟩; dsimp only [y]; rw [hmat_star, hmat_app]
    fin_cases i <;> simp [E01, Ω, Matrix.conjTranspose_apply, lp.single_apply, Pi.single_apply]
  have hrot_adj :
      (star (mat2Z (rotMat θ))) (lp.single 2 ((1 : Fin 2), (0 : ℤ)) (1 : ℂ)) =
        (Real.sin θ : ℂ) • lp.single 2 ((0 : Fin 2), (0 : ℤ)) (1 : ℂ) +
        (Real.cos θ : ℂ) • lp.single 2 ((1 : Fin 2), (0 : ℤ)) (1 : ℂ) := by
    apply lp.ext; funext ⟨i, k⟩; rw [hmat_star, hmat_app]
    fin_cases i
    · change (rotMat θ).conjTranspose 0 0 * _ + (rotMat θ).conjTranspose 0 1 * _ = _
      rw [(hrot_ct θ).1]; simp [lp.single_apply, Pi.single_apply]
    · change (rotMat θ).conjTranspose 1 0 * _ + (rotMat θ).conjTranspose 1 1 * _ = _
      rw [(hrot_ct θ).2]; simp [lp.single_apply, Pi.single_apply]
  have hyx : inner ℂ Ω ((y * x) Ω) = (Real.sin θ : ℂ) * (1 / 2 : ℂ) := by
    change inner ℂ Ω (y (x Ω)) = _
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, hstar_yΩ]
    change inner ℂ (lp.single (E := fun _ : Fin 2 × ℤ => ℂ) 2 ((1 : Fin 2), (0 : ℤ)) (1 : ℂ))
      (mat2Z (rotMat θ) (blaschke ((n : ℤ) + 1) Ω)) = _
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, hrot_adj,
      inner_add_left, inner_smul_left, inner_smul_left]
    rw [hB_inner 0 0 0 0 n (by simp), hB_inner 1 0 0 0 n (by simp)]
    have h00 : inner ℂ
        (lp.single (E := fun _ : Fin 2 × ℤ => ℂ) 2 ((0 : Fin 2), (0 : ℤ)) (1 : ℂ))
        (lp.single (E := fun _ : Fin 2 × ℤ => ℂ) 2 ((0 : Fin 2), (0 : ℤ)) (1 : ℂ)) = 1 := by
      rw [lp.inner_single_left, lp.single_apply, Pi.single_apply]; simp
    have h10 : inner ℂ
        (lp.single (E := fun _ : Fin 2 × ℤ => ℂ) 2 ((1 : Fin 2), (0 : ℤ)) (1 : ℂ))
        (lp.single (E := fun _ : Fin 2 × ℤ => ℂ) 2 ((0 : Fin 2), (0 : ℤ)) (1 : ℂ)) = 0 := by
      rw [lp.inner_single_left, lp.single_apply, Pi.single_apply]; simp
    rw [h00, h10, mul_one, mul_zero, mul_zero, add_zero, Complex.conj_ofReal]
  change inner ℂ Ω ((x * y - y * x) Ω) ≠ 0
  rw [_root_.sub_apply, hxy0, zero_sub, inner_neg_right, hyx]
  have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
  have hθ_lt : θ < Real.pi := by
    have h1 : θ ≤ 1 / 2 := by
      dsimp only [θ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith [Real.pi_gt_three]
  have hsin_ne : (Real.sin θ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt).ne'
  exact neg_ne_zero.mpr (mul_ne_zero hsin_ne (by norm_num))

private theorem witness1_wot_aux
    (mat2Z : Matrix (Fin 2) (Fin 2) ℂ →
      (lp (fun _ : Fin 2 × ℤ => ℂ) 2 →L[ℂ] lp (fun _ : Fin 2 × ℤ => ℂ) 2))
    (blaschke : ℤ → (lp (fun _ : Fin 2 × ℤ => ℂ) 2 →L[ℂ] lp (fun _ : Fin 2 × ℤ => ℂ) 2))
    (rotMat : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hmat_one : mat2Z 1 = 1)
    (hmat_sub : ∀ A B, mat2Z (A - B) = mat2Z A - mat2Z B)
    (hB_norm : ∀ m, ‖blaschke m‖ ≤ 1)
    (hB_inner : ∀ (i j : Fin 2) (p q : ℤ) (n : ℕ), (p - q).natAbs ≤ n →
      inner ℂ (lp.single (E := fun _ : Fin 2 × ℤ => ℂ) 2 (i, p) (1 : ℂ))
        (blaschke ((n : ℤ) + 1)
          (lp.single (E := fun _ : Fin 2 × ℤ => ℂ) 2 (j, q) (1 : ℂ))) =
      (1 / 2 : ℂ) * inner ℂ (lp.single (E := fun _ : Fin 2 × ℤ => ℂ) 2 (i, p) (1 : ℂ))
        (lp.single (E := fun _ : Fin 2 × ℤ => ℂ) 2 (j, q) (1 : ℂ)))
    (ε : ℕ → ℝ) (hε_zero : Tendsto ε atTop (𝓝 0))
    (hmat_diff : ∀ n : ℕ, ‖mat2Z (rotMat (1 / ((n : ℝ) + 2)) - 1)‖ ≤ ε n / 2)
    (u v : lp (fun _ : Fin 2 × ℤ => ℂ) 2) :
    Tendsto (fun n : ℕ =>
        inner ℂ u ((mat2Z (rotMat (1 / ((n : ℝ) + 2))) * blaschke ((n : ℤ) + 1)) v))
      atTop (𝓝 ((1 / 2 : ℂ) * inner ℂ u v)) := by
  let c : ℂ := (1 / 2 : ℂ)
  have hB_wot : Tendsto (fun n : ℕ => inner ℂ u ((blaschke ((n : ℤ) + 1) - c • 1) v))
      atTop (𝓝 0) := by
    refine lp_tendsto_inner_of_basis (fun n : ℕ => blaschke ((n : ℤ) + 1) - c • 1) (3 / 2)
      (by norm_num) (fun n => ?_) (fun p q => ?_) u v
    · calc ‖blaschke ((n : ℤ) + 1) -
            c • (1 : lp (fun _ : Fin 2 × ℤ => ℂ) 2 →L[ℂ] lp (fun _ : Fin 2 × ℤ => ℂ) 2)‖
          ≤ ‖blaschke ((n : ℤ) + 1)‖ +
            ‖c • (1 : lp (fun _ : Fin 2 × ℤ => ℂ) 2 →L[ℂ] lp (fun _ : Fin 2 × ℤ => ℂ) 2)‖ :=
              norm_sub_le _ _
        _ ≤ 1 + ‖c‖ * 1 := by
            rw [norm_smul]
            exact add_le_add (hB_norm _)
              (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg c))
        _ = 3 / 2 := by dsimp only [c]; norm_num
    · apply tendsto_const_nhds.congr'
      filter_upwards [Filter.eventually_ge_atTop (p.2 - q.2).natAbs] with n hn
      symm
      rw [_root_.sub_apply, _root_.smul_apply, _root_.one_apply_eq_self, inner_sub_right,
        inner_smul_right, hB_inner p.1 q.1 p.2 q.2 n hn, sub_self]
  have hB_lim : Tendsto (fun n : ℕ => inner ℂ u (blaschke ((n : ℤ) + 1) v))
      atTop (𝓝 (c * inner ℂ u v)) := by
    have h := hB_wot.add (tendsto_const_nhds (x := c * inner ℂ u v))
    simpa only [_root_.sub_apply, _root_.smul_apply, _root_.one_apply_eq_self, inner_sub_right,
      inner_smul_right, sub_add_cancel, zero_add] using h
  have hR_zero : Tendsto (fun n : ℕ =>
      inner ℂ u (mat2Z (rotMat (1 / ((n : ℝ) + 2)) - 1) (blaschke ((n : ℤ) + 1) v)))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (by simpa using (hε_zero.div_const 2).mul_const (‖u‖ * ‖v‖))
    calc ‖inner ℂ u (mat2Z (rotMat (1 / ((n : ℝ) + 2)) - 1) (blaschke ((n : ℤ) + 1) v))‖
        ≤ ‖u‖ * ‖mat2Z (rotMat (1 / ((n : ℝ) + 2)) - 1) (blaschke ((n : ℤ) + 1) v)‖ :=
          norm_inner_le_norm _ _
      _ ≤ ‖u‖ * (‖mat2Z (rotMat (1 / ((n : ℝ) + 2)) - 1)‖ * ‖blaschke ((n : ℤ) + 1) v‖) :=
          mul_le_mul_of_nonneg_left ((mat2Z _).le_opNorm _) (norm_nonneg u)
      _ ≤ ‖u‖ * ((ε n / 2) * (1 * ‖v‖)) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul (hmat_diff n) ?_ (norm_nonneg _) ?_) (norm_nonneg u)
          · exact ((blaschke _).le_opNorm v).trans
              (mul_le_mul_of_nonneg_right (hB_norm _) (norm_nonneg v))
          · exact le_trans (norm_nonneg _) (hmat_diff n)
      _ = ε n / 2 * (‖u‖ * ‖v‖) := by ring
  have hsum := hR_zero.add hB_lim
  simpa only [zero_add] using hsum.congr fun n => by
    change inner ℂ u (mat2Z (rotMat (1 / ((n : ℝ) + 2)) - 1) (blaschke ((n : ℤ) + 1) v)) +
      inner ℂ u (blaschke ((n : ℤ) + 1) v) =
      inner ℂ u (mat2Z (rotMat (1 / ((n : ℝ) + 2))) (blaschke ((n : ℤ) + 1) v))
    rw [hmat_sub, hmat_one, _root_.sub_apply, _root_.one_apply_eq_self, inner_sub_right,
      sub_add_cancel]

private theorem witness1_positive :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (M : StarSubalgebra ℂ (H →L[ℂ] H)) (Ω : H) (c : ℂ)
      (x : ℕ → H →L[ℂ] H) (ε : ℕ → ℝ),
      ‖Ω‖ = 1 ∧
      (∃ a b : H →L[ℂ] H, a ∈ M ∧ b ∈ M ∧ a * b ≠ b * a) ∧
      c ≠ 0 ∧ ‖c‖ < 1 ∧
      (∀ n, x n ∈ M ∧ star (x n) * x n = 1 ∧ x n * star (x n) = 1) ∧
      Tendsto ε atTop (𝓝 0) ∧
      (∀ (n : ℕ) (y : H →L[ℂ] H), y ∈ M →
        ‖inner ℂ Ω ((x n * y - y * x n) Ω)‖ ≤ ε n * ‖y‖) ∧
      (∀ n, ∃ y : H →L[ℂ] H, y ∈ M ∧ inner ℂ Ω ((x n * y - y * x n) Ω) ≠ 0) ∧
      (∀ u v : H, Tendsto (fun n => inner ℂ u (x n v)) atTop (𝓝 (c * inner ℂ u v))) ∧
      (∀ y : H →L[ℂ] H, y ∈ M →
        Tendsto (fun n => inner ℂ Ω ((x n * y) Ω)) atTop (𝓝 (c * inner ℂ Ω (y Ω)))) := by
  obtain ⟨shift2Z, mat2Z, h0, hmul, hstar, hnorm, hsingle, hmat_app, hmat_one, hmat_mul,
    hmat_sub, hmat_star, hmat_comm, hmat_norm⟩ := exists_shift2Z_and_mat2Z
  obtain ⟨blaschke, hB_iso, hB_coiso, hB_norm, hB_comm, hB_inner⟩ :=
    exists_blaschke_of_shift2Z shift2Z h0 hmul hstar hnorm hsingle
  obtain ⟨rotMat, hrot_unit, hrot_diff, hrot_ct⟩ := exists_rotMat_family
  let H2Z := lp (fun _ : Fin 2 × ℤ => ℂ) 2
  let M : StarSubalgebra ℂ (H2Z →L[ℂ] H2Z) :=
    { carrier := { T : H2Z →L[ℂ] H2Z | T * shift2Z 1 = shift2Z 1 * T }
      mul_mem' := fun {a b} ha hb => by
        change (a * b) * shift2Z 1 = shift2Z 1 * (a * b)
        rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
      one_mem' := by change (1 : H2Z →L[ℂ] H2Z) * shift2Z 1 = shift2Z 1 * 1; rw [one_mul, mul_one]
      add_mem' := fun {a b} ha hb => by
        change (a + b) * shift2Z 1 = shift2Z 1 * (a + b); rw [add_mul, mul_add, ha, hb]
      zero_mem' := by
        change (0 : H2Z →L[ℂ] H2Z) * shift2Z 1 = shift2Z 1 * 0; rw [zero_mul, mul_zero]
      algebraMap_mem' := fun r => by
        change algebraMap ℂ (H2Z →L[ℂ] H2Z) r * shift2Z 1 =
          shift2Z 1 * algebraMap ℂ (H2Z →L[ℂ] H2Z) r
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
      star_mem' := fun {a} ha => by
        change star a * shift2Z 1 = shift2Z 1 * star a
        have hneg : shift2Z (-1) * a = a * shift2Z (-1) := by
          calc shift2Z (-1) * a
              = shift2Z (-1) * (a * shift2Z 1) * shift2Z (-1) := by
                  rw [mul_assoc, mul_assoc, hmul, add_neg_cancel, h0, mul_one]
            _ = shift2Z (-1) * (shift2Z 1 * a) * shift2Z (-1) := by rw [ha]
            _ = a * shift2Z (-1) := by rw [← mul_assoc, hmul, neg_add_cancel, h0, one_mul]
        have hst := congrArg star hneg
        rw [star_mul, star_mul, hstar, neg_neg] at hst
        exact hst }
  let Ω : H2Z := lp.single 2 ((0 : Fin 2), (0 : ℤ)) (1 : ℂ)
  let c : ℂ := (1 / 2 : ℂ)
  let θ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
  let x : ℕ → H2Z →L[ℂ] H2Z := fun n => mat2Z (rotMat (θ n)) * blaschke ((n : ℤ) + 1)
  let ε : ℕ → ℝ := fun n => 8 * (|Real.cos (θ n) - 1| + |Real.sin (θ n)|)
  have hΩ_norm : ‖Ω‖ = 1 := by dsimp only [Ω]; rw [lp.norm_single (by norm_num), norm_one]
  have hmat_diff : ∀ n, ‖mat2Z (rotMat (θ n) - 1)‖ ≤ ε n / 2 := fun n => by
    have hbd := hmat_norm (rotMat (θ n) - 1)
    obtain ⟨h00, h01, h10, h11⟩ := hrot_diff (θ n)
    rw [h00, h01, h10, h11] at hbd; dsimp only [ε]; linarith
  have hθ_zero : Tendsto θ atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa [θ, Function.comp_def] using tendsto_inv_atTop_zero.comp h1
  have hε_zero : Tendsto ε atTop (𝓝 0) := by
    have hcos : Tendsto (fun n => |Real.cos (θ n) - 1|) atTop (𝓝 0) := by
      have h1 := ((Real.continuous_cos.tendsto 0).comp hθ_zero).sub
        (tendsto_const_nhds (x := (1 : ℝ)))
      simpa [Real.cos_zero, Function.comp_def] using h1.abs
    have hsin : Tendsto (fun n => |Real.sin (θ n)|) atTop (𝓝 0) := by
      have h1 := (Real.continuous_sin.tendsto 0).comp hθ_zero
      simpa [Real.sin_zero, Function.comp_def] using h1.abs
    simpa [ε] using (hcos.add hsin).const_mul 8
  have hnoncomm : ∃ a b : H2Z →L[ℂ] H2Z, a ∈ M ∧ b ∈ M ∧ a * b ≠ b * a := by
    let E00 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 0 1
    let E01 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
    refine ⟨mat2Z E00, mat2Z E01, hmat_comm E00 1, hmat_comm E01 1, fun h => ?_⟩
    have hv := congrArg (fun T : H2Z →L[ℂ] H2Z =>
      T (lp.single (E := fun _ : Fin 2 × ℤ => ℂ) 2 ((1 : Fin 2), (0 : ℤ)) (1 : ℂ)) (0, 0)) h
    rw [← hmat_mul, ← hmat_mul, hmat_app, hmat_app] at hv
    simp [E00, E01, Matrix.mul_apply, Matrix.single_apply, lp.single_apply] at hv
  have hx_unit : ∀ n, x n ∈ M ∧ star (x n) * x n = 1 ∧ x n * star (x n) = 1 := fun n => by
    have hBmem : blaschke ((n : ℤ) + 1) ∈ M := (hB_comm (shift2Z 1) n rfl).symm
    have hRmem : mat2Z (rotMat (θ n)) ∈ M := hmat_comm (rotMat (θ n)) 1
    have hRu := hrot_unit (θ n)
    refine ⟨M.mul_mem hRmem hBmem, ?_, ?_⟩
    · dsimp only [x]; rw [star_mul, hmat_star]
      calc star (blaschke ((n : ℤ) + 1)) * mat2Z (rotMat (θ n)).conjTranspose *
            (mat2Z (rotMat (θ n)) * blaschke ((n : ℤ) + 1))
          = star (blaschke ((n : ℤ) + 1)) *
            (mat2Z (rotMat (θ n)).conjTranspose * mat2Z (rotMat (θ n))) *
            blaschke ((n : ℤ) + 1) := by simp only [mul_assoc]
        _ = star (blaschke ((n : ℤ) + 1)) * 1 * blaschke ((n : ℤ) + 1) := by
            rw [← hmat_mul, hRu.1, hmat_one]
        _ = 1 := by rw [mul_one, hB_iso]
    · dsimp only [x]; rw [star_mul, hmat_star]
      calc mat2Z (rotMat (θ n)) * blaschke ((n : ℤ) + 1) *
            (star (blaschke ((n : ℤ) + 1)) * mat2Z (rotMat (θ n)).conjTranspose)
          = mat2Z (rotMat (θ n)) * (blaschke ((n : ℤ) + 1) * star (blaschke ((n : ℤ) + 1))) *
            mat2Z (rotMat (θ n)).conjTranspose := by simp only [mul_assoc]
        _ = mat2Z (rotMat (θ n)) * 1 * mat2Z (rotMat (θ n)).conjTranspose := by rw [hB_coiso]
        _ = 1 := by rw [mul_one, ← hmat_mul, hRu.2, hmat_one]
  have hcomm_bd : ∀ (n : ℕ) (y : H2Z →L[ℂ] H2Z), y ∈ M →
      ‖inner ℂ Ω ((x n * y - y * x n) Ω)‖ ≤ ε n * ‖y‖ := fun n y hy => by
    let D : H2Z →L[ℂ] H2Z := mat2Z (rotMat (θ n) - 1)
    have hD_eq : mat2Z (rotMat (θ n)) = 1 + D := by
      dsimp only [D]; rw [hmat_sub, hmat_one]; abel
    have hcomm_eq : x n * y - y * x n = (D * y - y * D) * blaschke ((n : ℤ) + 1) := by
      dsimp only [x]
      rw [mul_assoc, ← hB_comm y n hy, ← mul_assoc, ← mul_assoc, ← sub_mul, hD_eq]
      simp only [add_mul, mul_add, one_mul, mul_one]; abel
    have hop : ‖x n * y - y * x n‖ ≤ ε n * ‖y‖ := by
      rw [hcomm_eq]
      calc ‖(D * y - y * D) * blaschke ((n : ℤ) + 1)‖
          ≤ ‖D * y - y * D‖ * ‖blaschke ((n : ℤ) + 1)‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (‖D * y‖ + ‖y * D‖) * 1 :=
            mul_le_mul (norm_sub_le _ _) (hB_norm _) (norm_nonneg _)
              (add_nonneg (norm_nonneg _) (norm_nonneg _))
        _ ≤ ‖D‖ * ‖y‖ + ‖y‖ * ‖D‖ := by
            rw [mul_one]
            exact add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
              (ContinuousLinearMap.opNorm_comp_le _ _)
        _ = 2 * ‖D‖ * ‖y‖ := by ring
        _ ≤ 2 * (ε n / 2) * ‖y‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hmat_diff n) zero_le_two) (norm_nonneg y)
        _ = ε n * ‖y‖ := by ring
    calc ‖inner ℂ Ω ((x n * y - y * x n) Ω)‖
        ≤ ‖Ω‖ * ‖(x n * y - y * x n) Ω‖ := norm_inner_le_norm _ _
      _ ≤ ‖Ω‖ * (‖x n * y - y * x n‖ * ‖Ω‖) :=
          mul_le_mul_of_nonneg_left ((x n * y - y * x n).le_opNorm Ω) (norm_nonneg Ω)
      _ = ‖x n * y - y * x n‖ := by rw [hΩ_norm]; ring
      _ ≤ ε n * ‖y‖ := hop
  have hwot : ∀ u v : H2Z, Tendsto (fun n => inner ℂ u (x n v)) atTop (𝓝 (c * inner ℂ u v)) :=
    fun u v => witness1_wot_aux mat2Z blaschke rotMat hmat_one hmat_sub hB_norm hB_inner
      ε hε_zero hmat_diff u v
  refine ⟨H2Z, inferInstance, inferInstance, inferInstance, M, Ω, c, x, ε,
    hΩ_norm, hnoncomm, by norm_num [c], by norm_num [c], hx_unit, hε_zero, hcomm_bd,
    fun n => witness1_comm_ne_aux shift2Z mat2Z blaschke rotMat hmat_app hmat_star
      hmat_comm hB_inner hrot_ct n,
    hwot, fun y _ => hwot Ω (y Ω)⟩

private theorem witness4_noncentral_control :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (M : StarSubalgebra ℂ (H →L[ℂ] H)) (Ω : H) (c : ℂ)
      (x : ℕ → H →L[ℂ] H) (ρ : DensityOperatorOn H) (π : M ≃⋆ₐ[ℂ] (H →L[ℂ] H)),
      ‖Ω‖ = 1 ∧ ‖c‖ < 1 ∧
      (∀ n, x n ∈ M ∧ star (x n) * x n = 1 ∧ x n * star (x n) = 1) ∧
      (∀ u v : H, Tendsto (fun n => inner ℂ u (x n v)) atTop (𝓝 (c * inner ℂ u v))) ∧
      (∀ y : H →L[ℂ] H, y ∈ M →
        Tendsto (fun n => inner ℂ Ω ((x n * y) Ω)) atTop (𝓝 (c * inner ℂ Ω (y Ω)))) ∧
      (¬ ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
        ∀ (n : ℕ) (y : H →L[ℂ] H), y ∈ M →
          ‖inner ℂ Ω ((x n * y - y * x n) Ω)‖ ≤ ε n * ‖y‖) ∧
      (∀ a : M, inner ℂ Ω ((a : H →L[ℂ] H) Ω) = operatorTrace (ρ.op * π a)) := by
  obtain ⟨permOp, _, hp_single, hp_refl, hp_mul, hp_star, hp_norm⟩ :=
    exists_permOp_family (α := ℤ)
  let HZ := lp (fun _ : ℤ => ℂ) 2
  let Ω : HZ := lp.single 2 (0 : ℤ) (1 : ℂ)
  have hΩ_norm : ‖Ω‖ = 1 := by dsimp only [Ω]; rw [lp.norm_single (by norm_num), norm_one]
  let ρOp : HZ →L[ℂ] HZ := PhysProof.ItFromBit.rankOneOp Ω Ω
  have hρ_nn : 0 ≤ ρOp := by
    have hfac : ρOp = star ρOp * ρOp := by
      dsimp only [ρOp]
      rw [ContinuousLinearMap.star_eq_adjoint, PhysProof.ItFromBit.rankOneOp_adjoint,
        PhysProof.ItFromBit.rankOneOp_comp_left, PhysProof.ItFromBit.rankOneOp_apply,
        inner_self_eq_norm_sq_to_K, hΩ_norm]
      simp
    rw [hfac]
    exact star_mul_self_nonneg ρOp
  have hρ_hs : PhysProof.Analysis.IsHilbertSchmidt ρOp := by
    refine ⟨canonicalHilbertIndex HZ, canonicalHilbertBasis HZ, ?_⟩
    have hfun : (fun i : canonicalHilbertIndex HZ => ‖ρOp (canonicalHilbertBasis HZ i)‖ ^ 2) =
        fun i : canonicalHilbertIndex HZ => ‖inner ℂ (canonicalHilbertBasis HZ i) Ω‖ ^ 2 := by
      funext i
      dsimp only [ρOp]
      rw [PhysProof.ItFromBit.rankOneOp_apply, norm_smul, hΩ_norm, mul_one, norm_inner_symm]
    rw [hfun]
    exact (hasSum_norm_sq_basis (canonicalHilbertBasis HZ) Ω).summable
  have hρ_tc : PhysProof.Analysis.IsTraceClass ρOp := by
    refine ⟨ρOp, ρOp, hρ_hs, hρ_hs, fun z => ?_⟩
    dsimp only [ρOp]
    rw [PhysProof.ItFromBit.rankOneOp_apply, PhysProof.ItFromBit.rankOneOp_apply,
      inner_smul_right, inner_self_eq_norm_sq_to_K, hΩ_norm]
    simp
  have hρ_tr : operatorTrace ρOp = 1 := by
    dsimp only [ρOp]
    rw [rankOneOp_operatorTrace, inner_self_eq_norm_sq_to_K, hΩ_norm]
    simp
  let ρ : DensityOperatorOn HZ :=
    { op := ρOp
      nonneg := hρ_nn
      traceClass := hρ_tc
      trace_one := hρ_tr }
  let π : (⊤ : StarSubalgebra ℂ (HZ →L[ℂ] HZ)) ≃⋆ₐ[ℂ] (HZ →L[ℂ] HZ) :=
    { toFun := Subtype.val
      invFun := fun T => ⟨T, trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      map_star' := fun _ => rfl }
  let x : ℕ → HZ →L[ℂ] HZ := fun n => permOp (Equiv.addRight ((n : ℤ) + 1))
  have hx_unit : ∀ n, x n ∈ (⊤ : StarSubalgebra ℂ (HZ →L[ℂ] HZ)) ∧
      star (x n) * x n = 1 ∧ x n * star (x n) = 1 := fun n => by
    refine ⟨trivial, ?_, ?_⟩
    · dsimp only [x]; rw [hp_star, hp_mul, Equiv.self_trans_symm, hp_refl]
    · dsimp only [x]; rw [hp_star, hp_mul, Equiv.symm_trans_self, hp_refl]
  have hwot : ∀ u v : HZ,
      Tendsto (fun n => inner ℂ u (x n v)) atTop (𝓝 ((0 : ℂ) * inner ℂ u v)) := by
    intro u v
    rw [zero_mul]
    refine lp_tendsto_inner_of_basis x 1 zero_le_one (fun n => hp_norm _) (fun p q => ?_) u v
    apply tendsto_const_nhds.congr'
    filter_upwards [Filter.eventually_ge_atTop (p - q).natAbs] with n hn
    symm
    dsimp only [x]
    rw [hp_single, lp.inner_single_left, lp.single_apply, Pi.single_apply, Equiv.coe_addRight]
    have hne : p ≠ q + ((n : ℤ) + 1) := by omega
    simp [hne]
  have hrep : ∀ a : (⊤ : StarSubalgebra ℂ (HZ →L[ℂ] HZ)),
      inner ℂ Ω ((a : HZ →L[ℂ] HZ) Ω) = operatorTrace (ρ.op * π a) := fun a => by
    change inner ℂ Ω (a.val Ω) = operatorTrace (PhysProof.ItFromBit.rankOneOp Ω Ω * a.val)
    rw [PhysProof.ItFromBit.rankOneOp_comp_right, rankOneOp_operatorTrace,
      ContinuousLinearMap.adjoint_inner_left]
  have hno_comm : ¬ ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ (n : ℕ) (y : HZ →L[ℂ] HZ), y ∈ (⊤ : StarSubalgebra ℂ (HZ →L[ℂ] HZ)) →
        ‖inner ℂ Ω ((x n * y - y * x n) Ω)‖ ≤ ε n * ‖y‖ := by
    rintro ⟨ε, hε, hcomm⟩
    exact no_density_operator_of_almost_central_unitaries
      (⊤ : StarSubalgebra ℂ (HZ →L[ℂ] HZ)) Ω 0 (by simp) x
      (fun n => (hx_unit n).1) (fun n => (hx_unit n).2.1) ε hε hcomm
      (fun y _ => hwot Ω (y Ω)) ⟨HZ, inferInstance, inferInstance, inferInstance, ρ, π, hrep⟩
  exact ⟨HZ, inferInstance, inferInstance, inferInstance, ⊤, Ω, 0, x, ρ, π,
    hΩ_norm, by simp, hx_unit, hwot, fun y _ => hwot Ω (y Ω), hno_comm, hrep⟩

theorem almost_central_unitaries_witnesses_and_controls :
    (∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (M : StarSubalgebra ℂ (H →L[ℂ] H)) (Ω : H) (c : ℂ)
        (x : ℕ → H →L[ℂ] H) (ε : ℕ → ℝ),
        ‖Ω‖ = 1 ∧
        (∃ a b : H →L[ℂ] H, a ∈ M ∧ b ∈ M ∧ a * b ≠ b * a) ∧
        c ≠ 0 ∧ ‖c‖ < 1 ∧
        (∀ n, x n ∈ M ∧ star (x n) * x n = 1 ∧ x n * star (x n) = 1) ∧
        Tendsto ε atTop (𝓝 0) ∧
        (∀ (n : ℕ) (y : H →L[ℂ] H), y ∈ M →
          ‖inner ℂ Ω ((x n * y - y * x n) Ω)‖ ≤ ε n * ‖y‖) ∧
        (∀ n, ∃ y : H →L[ℂ] H, y ∈ M ∧ inner ℂ Ω ((x n * y - y * x n) Ω) ≠ 0) ∧
        (∀ u v : H, Tendsto (fun n => inner ℂ u (x n v)) atTop (𝓝 (c * inner ℂ u v))) ∧
        (∀ y : H →L[ℂ] H, y ∈ M →
          Tendsto (fun n => inner ℂ Ω ((x n * y) Ω)) atTop (𝓝 (c * inner ℂ Ω (y Ω))))) ∧
    (∃ (x : ℕ → HS (Fin 2) →L[ℂ] HS (Fin 2)) (c : ℂ) (ε : ℕ → ℝ)
        (ρ : DensityOperatorOn (EuclideanSpace ℂ (Fin 2)))
        (π : twoLevelModularData.M.toStarSubalgebra ≃⋆ₐ[ℂ]
          (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))),
        ‖c‖ = 1 ∧
        (∀ n, x n ∈ twoLevelModularData.M.toStarSubalgebra ∧
          star (x n) * x n = 1 ∧ x n * star (x n) = 1) ∧
        Tendsto ε atTop (𝓝 0) ∧
        (∀ (n : ℕ) (y : HS (Fin 2) →L[ℂ] HS (Fin 2)),
          y ∈ twoLevelModularData.M.toStarSubalgebra →
          ‖inner ℂ twoLevelModularData.xi
            ((x n * y - y * x n) twoLevelModularData.xi)‖ ≤ ε n * ‖y‖) ∧
        (∀ y : HS (Fin 2) →L[ℂ] HS (Fin 2),
          y ∈ twoLevelModularData.M.toStarSubalgebra →
          Tendsto (fun n => inner ℂ twoLevelModularData.xi
            ((x n * y) twoLevelModularData.xi))
            atTop (𝓝 (c * inner ℂ twoLevelModularData.xi (y twoLevelModularData.xi)))) ∧
        (∀ a : twoLevelModularData.M.toStarSubalgebra,
          inner ℂ twoLevelModularData.xi
            ((a : HS (Fin 2) →L[ℂ] HS (Fin 2)) twoLevelModularData.xi) =
            operatorTrace (ρ.op * π a))) ∧
    (∃ (x : ℕ → HS (Fin 2) →L[ℂ] HS (Fin 2)) (c : ℂ) (ε : ℕ → ℝ)
        (ρ : DensityOperatorOn (EuclideanSpace ℂ (Fin 2)))
        (π : twoLevelModularData.M.toStarSubalgebra ≃⋆ₐ[ℂ]
          (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))),
        c ≠ 0 ∧ ‖c‖ < 1 ∧
        (∀ n, x n ∈ twoLevelModularData.M.toStarSubalgebra ∧
          star (x n) * x n ≠ 1) ∧
        Tendsto ε atTop (𝓝 0) ∧
        (∀ (n : ℕ) (y : HS (Fin 2) →L[ℂ] HS (Fin 2)),
          y ∈ twoLevelModularData.M.toStarSubalgebra →
          ‖inner ℂ twoLevelModularData.xi
            ((x n * y - y * x n) twoLevelModularData.xi)‖ ≤ ε n * ‖y‖) ∧
        (∀ y : HS (Fin 2) →L[ℂ] HS (Fin 2),
          y ∈ twoLevelModularData.M.toStarSubalgebra →
          Tendsto (fun n => inner ℂ twoLevelModularData.xi
            ((x n * y) twoLevelModularData.xi))
            atTop (𝓝 (c * inner ℂ twoLevelModularData.xi (y twoLevelModularData.xi)))) ∧
        (∀ a : twoLevelModularData.M.toStarSubalgebra,
          inner ℂ twoLevelModularData.xi
            ((a : HS (Fin 2) →L[ℂ] HS (Fin 2)) twoLevelModularData.xi) =
            operatorTrace (ρ.op * π a))) ∧
    (∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (M : StarSubalgebra ℂ (H →L[ℂ] H)) (Ω : H) (c : ℂ)
        (x : ℕ → H →L[ℂ] H) (ρ : DensityOperatorOn H) (π : M ≃⋆ₐ[ℂ] (H →L[ℂ] H)),
        ‖Ω‖ = 1 ∧ ‖c‖ < 1 ∧
        (∀ n, x n ∈ M ∧ star (x n) * x n = 1 ∧ x n * star (x n) = 1) ∧
        (∀ u v : H, Tendsto (fun n => inner ℂ u (x n v)) atTop (𝓝 (c * inner ℂ u v))) ∧
        (∀ y : H →L[ℂ] H, y ∈ M →
          Tendsto (fun n => inner ℂ Ω ((x n * y) Ω)) atTop (𝓝 (c * inner ℂ Ω (y Ω)))) ∧
        (¬ ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
          ∀ (n : ℕ) (y : H →L[ℂ] H), y ∈ M →
            ‖inner ℂ Ω ((x n * y - y * x n) Ω)‖ ≤ ε n * ‖y‖) ∧
        (∀ a : M, inner ℂ Ω ((a : H →L[ℂ] H) Ω) = operatorTrace (ρ.op * π a))) := by
  obtain ⟨ρ2, π2, hrep2⟩ := twoLevelModularData_has_density_matrix
  refine ⟨witness1_positive, ?_, ?_, witness4_noncentral_control⟩
  · refine ⟨fun _ => 1, 1, fun _ => 0, ρ2, π2, by simp, fun _ => ⟨one_mem _, by simp, by simp⟩,
      tendsto_const_nhds, fun _ y _ => by simp, fun y _ => by simp, hrep2⟩
  · refine ⟨fun _ => (1 / 2 : ℂ) • (1 : HS (Fin 2) →L[ℂ] HS (Fin 2)), (1 / 2 : ℂ), fun _ => 0,
      ρ2, π2, by norm_num, by norm_num, fun _ => ⟨?_, ?_⟩, tendsto_const_nhds,
      fun _ y _ => ?_, fun y _ => ?_, hrep2⟩
    · exact twoLevelModularData.M.toStarSubalgebra.smul_mem (one_mem _) (1 / 2 : ℂ)
    · intro h
      have hv := congrArg (fun T : HS (Fin 2) →L[ℂ] HS (Fin 2) =>
        toMat (T (ofMat (1 : Matrix (Fin 2) (Fin 2) ℂ))) 0 0) h
      have hc : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
      rw [star_smul, star_one, hc, smul_mul_smul_comm, one_mul, _root_.smul_apply,
        _root_.one_apply_eq_self] at hv
      have hL : toMat (((1 / 2 : ℂ) * (1 / 2 : ℂ)) • ofMat (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 0 =
          (1 / 4 : ℂ) := by
        change ((1 / 2 : ℂ) * (1 / 2 : ℂ)) * (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (1 / 4 : ℂ)
        norm_num
      have hR : toMat (ofMat (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 0 = (1 : ℂ) := by
        rw [toMat_ofMat]
        simp
      rw [hL, hR] at hv
      norm_num at hv
    · rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, sub_self,
        _root_.zero_apply, inner_zero_right, norm_zero, zero_mul]
    · have heq : ((1 / 2 : ℂ) • (1 : HS (Fin 2) →L[ℂ] HS (Fin 2)) * y) twoLevelModularData.xi =
          (1 / 2 : ℂ) • (y twoLevelModularData.xi) := by
        rw [smul_mul_assoc, one_mul, _root_.smul_apply]
      simp_rw [heq, inner_smul_right]
      exact tendsto_const_nhds

assert_no_sorry no_density_operator_of_almost_central_unitaries
assert_no_sorry almost_central_unitaries_witnesses_and_controls
assert_pure_kernel no_density_operator_of_almost_central_unitaries
assert_pure_kernel almost_central_unitaries_witnesses_and_controls
assert_statement_coupled no_density_operator_of_almost_central_unitaries
  [DensityOperatorOn, operatorTrace]
assert_statement_coupled almost_central_unitaries_witnesses_and_controls
  [twoLevelModularData, DensityOperatorOn, operatorTrace]

end

end PhysProof.Analysis.ModularTheory.AlmostCentralUnitariesNoDensityMatrix
