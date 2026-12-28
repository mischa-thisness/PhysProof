import PhysProof.Physics.QFT.FreeField.FockAntiunitaryCovariance
import PhysProof.Physics.QFT.FreeField.SegalFieldStrongCommutation
import PhysProof.Util.AssertPureKernel
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Coherent States and Weyl Action — Fock exponential vectors and Segal unitary Weyl shift. -/

namespace PhysProof.Physics.QFT.FreeField.CoherentStatesWeyl

open Filter MeasureTheory Set Topology
open PhysProof.BoseFockSpace PhysProof.FockAntiunitary
open scoped BigOperators ComplexConjugate NNReal

noncomputable section

private theorem lift_iteratedSegalField {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (Θ : AntiunitaryInvolution H)
    (f : H) {Ψ : BoseFockSpace H} (hΨ : Ψ ∈ finiteParticle H) (n : ℕ) :
    FockAntiunitary.lift H Θ (iteratedSegalField f Ψ n) =
      iteratedSegalField (Θ.toFun f) (FockAntiunitary.lift H Θ Ψ) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iteratedSegalField, FockAntiunitary.lift_segalField H Θ f
      (iteratedSegalField_mem f hΨ n), ih, iteratedSegalField]

theorem lift_segalUnitaryGroup {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (Θ : AntiunitaryInvolution H)
    (f : H) (t : ℝ) (Ψ : BoseFockSpace H) :
    FockAntiunitary.lift H Θ (((segalUnitaryGroup f).U t).toClm Ψ) =
      ((segalUnitaryGroup (Θ.toFun f)).U (-t)).toClm (FockAntiunitary.lift H Θ Ψ) := by
  have hlocal (s : ℝ) (hs : |s| < segalAnalyticRadius f / 2) (Φ : BoseFockSpace H) :
      FockAntiunitary.lift H Θ (((segalUnitaryGroup f).U s).toClm Φ) =
        ((segalUnitaryGroup (Θ.toFun f)).U (-s)).toClm (FockAntiunitary.lift H Θ Φ) := by
    have hr : segalAnalyticRadius (Θ.toFun f) = segalAnalyticRadius f := by
      simp only [segalAnalyticRadius, Θ.norm_map]
    have hcore (x : BoseFockSpace H) (hx : x ∈ finiteParticle H) :
        FockAntiunitary.lift H Θ (((segalUnitaryGroup f).U s).toClm x) =
          ((segalUnitaryGroup (Θ.toFun f)).U (-s)).toClm (FockAntiunitary.lift H Θ x) := by
      have h1 := (FockAntiunitary.lift H Θ).hasSum (segalUnitaryGroup_hasSum f x hx s hs)
      have hterm (n : ℕ) :
          FockAntiunitary.lift H Θ
            (((Complex.I * (s : ℂ)) ^ n / (n.factorial : ℂ)) • iteratedSegalField f x n) =
          ((Complex.I * ((-s : ℝ) : ℂ)) ^ n / (n.factorial : ℂ)) •
            iteratedSegalField (Θ.toFun f) (FockAntiunitary.lift H Θ x) n := by
        rw [map_smulₛₗ, lift_iteratedSegalField Θ f hx]
        congr 1
        simp only [map_div₀, map_pow, map_mul, Complex.conj_I, Complex.conj_ofReal,
          map_natCast, Complex.ofReal_neg, mul_neg, neg_mul]
      simp_rw [hterm] at h1
      have hs' : |-s| < segalAnalyticRadius (Θ.toFun f) / 2 := by rwa [abs_neg, hr]
      exact h1.unique (segalUnitaryGroup_hasSum (Θ.toFun f) (FockAntiunitary.lift H Θ x)
        (FockAntiunitary.lift_mem_finiteParticle H Θ hx) (-s) hs')
    let L₁ : BoseFockSpace H →L⋆[ℂ] BoseFockSpace H :=
      (FockAntiunitary.lift H Θ).comp ((segalUnitaryGroup f).U s).toClm
    let L₂ : BoseFockSpace H →L⋆[ℂ] BoseFockSpace H :=
      ((segalUnitaryGroup (Θ.toFun f)).U (-s)).toClm.comp (FockAntiunitary.lift H Θ)
    have hcl : IsClosed {x : BoseFockSpace H | L₁ x = L₂ x} :=
      isClosed_eq L₁.continuous L₂.continuous
    exact (finiteParticle_dense H).induction (fun x hx => hcore x hx) hcl Φ
  have hr := half_pos (segalAnalyticRadius_pos f)
  obtain ⟨n, hn⟩ := exists_nat_gt (|t| / (segalAnalyticRadius f / 2))
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg (abs_nonneg t) hr.le) hn
  have ht : |t / (n : ℝ)| < segalAnalyticRadius f / 2 := by
    rw [abs_div, abs_of_pos hn0, div_lt_iff₀ hn0]
    simpa only [mul_comm] using (div_lt_iff₀ hr).mp hn
  have hc : Function.Semiconj (FockAntiunitary.lift H Θ)
      (fun Φ => ((segalUnitaryGroup f).U (t / n)).toClm Φ)
      (fun Φ => ((segalUnitaryGroup (Θ.toFun f)).U (-(t / n))).toClm Φ) :=
    hlocal (t / n) ht
  have hit := hc.iterate_right n Ψ
  have h1 : (n : ℝ) * (t / n) = t := mul_div_cancel₀ _ hn0.ne'
  have h2 : (n : ℝ) * (-(t / n)) = -t := by rw [mul_neg, h1]
  simpa only [segalUnitaryGroup_iterate, h1, h2] using hit


section CoherentStatesWeyl

variable {h : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h] [CompleteSpace h]

private theorem inner_pureTensor_const (n : ℕ) (u v : h) :
    inner ℂ (pureTensor h n (fun _ => u)) (pureTensor h n (fun _ => v)) =
      (n.factorial : ℂ) * (inner ℂ u v) ^ n := by
  rw [inner_pureTensor]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.sum_const, Fintype.card_perm, nsmul_eq_mul]

private theorem norm_pureTensor_const_sq (n : ℕ) (w : h) :
    ‖pureTensor h n (fun _ => w)‖ ^ 2 = (n.factorial : ℝ) * (‖w‖ ^ 2) ^ n := by
  have h1 := inner_pureTensor_const n w w
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
  have h2 : ((‖pureTensor h n (fun _ => w)‖ ^ 2 : ℝ) : ℂ) =
      (((n.factorial : ℝ) * (‖w‖ ^ 2) ^ n : ℝ) : ℂ) := by
    push_cast
    exact h1
  exact Complex.ofReal_injective h2

private def expVecSector (n : ℕ) (w : h) : BosonNParticleSpace h n :=
  ((n.factorial : ℂ)⁻¹) • pureTensor h n (fun _ => w)

private theorem norm_expVecSector_sq (n : ℕ) (w : h) :
    ‖expVecSector n w‖ ^ 2 = (‖w‖ ^ 2) ^ n / (n.factorial : ℝ) := by
  unfold expVecSector
  rw [norm_smul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow, norm_pureTensor_const_sq]
  have hne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hne]

private theorem memLp_expVecSector (w : h) :
    Memℓp (fun n : ℕ => expVecSector n w) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_expVecSector_sq]
  exact Real.summable_pow_div_factorial (‖w‖ ^ 2)

def expVec (w : h) : BoseFockSpace h :=
  ⟨fun n => expVecSector n w, memLp_expVecSector w⟩

private theorem expVec_apply (w : h) (n : ℕ) :
    (expVec w).toFun n = ((n.factorial : ℂ)⁻¹) • pureTensor h n (fun _ => w) := rfl

omit [CompleteSpace h] in
private theorem lp_single_toFun_self (n : ℕ) (a : BosonNParticleSpace h n) :
    (lp.single 2 n a).toFun n = a :=
  lp.single_apply_self 2 n a

omit [CompleteSpace h] in
private theorem lp_single_toFun_ne {n k : ℕ} (a : BosonNParticleSpace h n) (hkn : k ≠ n) :
    (lp.single 2 n a).toFun k = 0 :=
  lp.single_apply_ne 2 n a hkn

private theorem lp_add_toFun (x y : BoseFockSpace h) (n : ℕ) :
    (x + y).toFun n = x.toFun n + y.toFun n := rfl

private theorem lp_smul_toFun (c : ℂ) (x : BoseFockSpace h) (n : ℕ) :
    (c • x).toFun n = c • x.toFun n := rfl

theorem expVec_zero : expVec (0 : h) = vacuum h := by
  apply lp.ext
  funext n
  cases n with
  | zero =>
    change (((0 : ℕ).factorial : ℂ)⁻¹) • pureTensor h 0 (fun _ => (0 : h)) = (vacuum h).toFun 0
    have hfun : (fun _ : Fin 0 => (0 : h)) = Fin.elim0 := funext fun i => i.elim0
    rw [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, hfun]
    have h0 := pureFock_zero h Fin.elim0
    have hv := congrArg (fun x : BoseFockSpace h => x.toFun 0) h0
    simpa only [pureFock_apply, lp_single_toFun_self] using hv
  | succ n =>
    have hv0 : (vacuum h).toFun (n + 1) = 0 := by
      have hv := congrArg (fun x : BoseFockSpace h => x.toFun (n + 1)) (pureFock_zero h Fin.elim0)
      simpa only [pureFock_apply, lp_single_toFun_ne _ (Nat.succ_ne_zero n)] using hv.symm
    change (expVec (0 : h)).toFun (n + 1) = (vacuum h).toFun (n + 1)
    rw [hv0]
    have hsq : ‖(expVec (0 : h)).toFun (n + 1)‖ ^ 2 = 0 := by
      change ‖expVecSector (n + 1) (0 : h)‖ ^ 2 = 0
      rw [norm_expVecSector_sq, norm_zero, zero_pow (by decide : 2 ≠ 0),
        zero_pow (Nat.succ_ne_zero n), zero_div]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

theorem inner_expVec (u v : h) :
    inner ℂ (expVec u) (expVec v) = Complex.exp (inner ℂ u v) := by
  have hsum : HasSum (fun n : ℕ => inner ℂ ((expVec u).toFun n) ((expVec v).toFun n))
      (inner ℂ (expVec u) (expVec v)) := lp.hasSum_inner (expVec u) (expVec v)
  have hterm (n : ℕ) : inner ℂ ((expVec u).toFun n) ((expVec v).toFun n) =
      (inner ℂ u v) ^ n / (n.factorial : ℂ) := by
    rw [expVec_apply, expVec_apply, inner_smul_left, inner_smul_right, inner_pureTensor_const,
      map_inv₀, map_natCast]
    have hne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hne]
  simp_rw [hterm] at hsum
  have hexp : HasSum (fun n : ℕ => (inner ℂ u v) ^ n / (n.factorial : ℂ))
      (Complex.exp (inner ℂ u v)) := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    exact (NormedSpace.expSeries_div_summable (𝔸 := ℂ) (inner ℂ u v)).hasSum
  exact hsum.unique hexp

theorem continuous_expVec : Continuous (expVec (h := h)) := by
  refine continuous_iff_continuousAt.mpr fun u => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun v : h => ‖expVec v - expVec u‖ ^ 2) (𝓝 u) (𝓝 0) := by
    have heq (v : h) : ‖expVec v - expVec u‖ ^ 2 =
        Real.exp (‖v‖ ^ 2) + Real.exp (‖u‖ ^ 2) - 2 * (Complex.exp (inner ℂ u v)).re := by
      have hre_sq (z : BoseFockSpace h) : (inner ℂ z z).re = ‖z‖ ^ 2 := by
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
        change ((‖z‖ : ℂ) ^ 2).re = ‖z‖ ^ 2
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
      have hre : ‖expVec v - expVec u‖ ^ 2 =
          ‖expVec v‖ ^ 2 - (inner ℂ (expVec v) (expVec u)).re -
            ((inner ℂ (expVec u) (expVec v)).re - ‖expVec u‖ ^ 2) := by
        rw [← hre_sq (expVec v - expVec u), inner_sub_left, inner_sub_right, inner_sub_right,
          Complex.sub_re, Complex.sub_re, Complex.sub_re, hre_sq, hre_sq]
      rw [hre]
      have hv : ‖expVec v‖ ^ 2 = Real.exp (‖v‖ ^ 2) := by
        have h1 := inner_expVec v v
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at h1
        change ((‖expVec v‖ : ℂ) ^ 2) = Complex.exp ((‖v‖ : ℂ) ^ 2) at h1
        rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_exp] at h1
        exact Complex.ofReal_injective h1
      have hu : ‖expVec u‖ ^ 2 = Real.exp (‖u‖ ^ 2) := by
        have h1 := inner_expVec u u
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at h1
        change ((‖expVec u‖ : ℂ) ^ 2) = Complex.exp ((‖u‖ : ℂ) ^ 2) at h1
        rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_exp] at h1
        exact Complex.ofReal_injective h1
      have hvu : (inner ℂ (expVec v) (expVec u)).re = (Complex.exp (inner ℂ u v)).re := by
        rw [inner_expVec, ← Complex.conj_re, ← Complex.exp_conj, inner_conj_symm]
      have huv : (inner ℂ (expVec u) (expVec v)).re = (Complex.exp (inner ℂ u v)).re := by
        rw [inner_expVec]
      rw [hv, hu, hvu, huv]
      ring
    simp_rw [heq]
    have hcont : Continuous (fun v : h =>
        Real.exp (‖v‖ ^ 2) + Real.exp (‖u‖ ^ 2) - 2 * (Complex.exp (inner ℂ u v)).re) :=
      ((Real.continuous_exp.comp (continuous_norm.pow 2)).add continuous_const).sub
        (continuous_const.mul (Complex.continuous_re.comp
          (Complex.continuous_exp.comp (continuous_const.inner continuous_id))))
    have h0 : Real.exp (‖u‖ ^ 2) + Real.exp (‖u‖ ^ 2) - 2 * (Complex.exp (inner ℂ u u)).re = 0 := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
      change Real.exp (‖u‖ ^ 2) + Real.exp (‖u‖ ^ 2) - 2 * (Complex.exp ((‖u‖ : ℂ) ^ 2)).re = 0
      rw [← Complex.ofReal_pow, ← Complex.ofReal_exp, Complex.ofReal_re]
      ring
    simpa only [h0] using hcont.tendsto u
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

theorem secondQuantization_expVec (T : h →ₗᵢ[ℂ] h) (w : h) :
    secondQuantization h T (expVec w) = expVec (T w) := by
  apply lp.ext
  funext n
  change (secondQuantization h T (expVec w)).toFun n = (expVec (T w)).toFun n
  rw [secondQuantization_apply, expVec_apply, expVec_apply, map_smul,
    secondQuantizationSector_pureTensor]

private def expVecTrunc (N : ℕ) (w : h) : BoseFockSpace h :=
  ∑ n ∈ Finset.range N, ((n.factorial : ℂ)⁻¹) • pureFock h n (fun _ => w)

private theorem expVecTrunc_apply (N : ℕ) (w : h) (k : ℕ) :
    (expVecTrunc N w).toFun k = if k < N then (expVec w).toFun k else 0 := by
  induction N with
  | zero =>
    simp only [expVecTrunc, Finset.range_zero, Finset.sum_empty, Nat.not_lt_zero, ite_false]
    rfl
  | succ N ih =>
    have hsucc : expVecTrunc (N + 1) w =
        expVecTrunc N w + ((N.factorial : ℂ)⁻¹) • pureFock h N (fun _ => w) := by
      unfold expVecTrunc
      rw [Finset.sum_range_succ]
    rw [hsucc, lp_add_toFun, ih, lp_smul_toFun, pureFock_apply]
    by_cases hkN : k = N
    · subst hkN
      rw [lp_single_toFun_self]
      simp only [lt_irrefl, Nat.lt_succ_self, ↓reduceIte, zero_add]
      rfl
    · rw [lp_single_toFun_ne _ hkN, smul_zero, add_zero]
      by_cases hk : k < N
      · simp only [hk, Nat.lt_succ_of_lt hk, ↓reduceIte]
      · simp only [hk, show ¬(k < N + 1) by omega, ↓reduceIte]

private theorem expVecTrunc_mem_finiteParticle (N : ℕ) (w : h) :
    expVecTrunc N w ∈ finiteParticle h :=
  ⟨N, fun k hk => by rw [expVecTrunc_apply]; simp only [show ¬(k < N) by omega, ↓reduceIte]⟩

private theorem tendsto_expVecTrunc (w : h) :
    Tendsto (fun N : ℕ => expVecTrunc N w) atTop (𝓝 (expVec w)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun N : ℕ => ‖expVecTrunc N w - expVec w‖ ^ 2) atTop (𝓝 0) := by
    have heq (N : ℕ) : ‖expVecTrunc N w - expVec w‖ ^ 2 =
        ∑' k : ℕ, if k < N then 0 else (‖w‖ ^ 2) ^ k / (k.factorial : ℝ) := by
      rw [norm_sq_eq_tsum_sector]
      congr 1
      funext k
      change ‖(expVecTrunc N w).toFun k - (expVec w).toFun k‖ ^ 2 = _
      rw [expVecTrunc_apply]
      by_cases hk : k < N
      · simp only [hk, ↓reduceIte, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)]
      · simp only [hk, ↓reduceIte, zero_sub, norm_neg]
        exact norm_expVecSector_sq k w
    simp_rw [heq]
    have ht := tendsto_tsum_of_dominated_convergence (Real.summable_pow_div_factorial (‖w‖ ^ 2))
      (f := fun N k => if k < N then (0 : ℝ) else (‖w‖ ^ 2) ^ k / (k.factorial : ℝ))
      (g := fun _ => (0 : ℝ))
      (fun k => by
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop (k + 1)] with N hN
        simp only [show k < N by omega, ↓reduceIte])
      (Eventually.of_forall fun N k => by
        by_cases hk : k < N
        · simp only [hk, ↓reduceIte, norm_zero]; positivity
        · simp only [hk, ↓reduceIte]; rw [Real.norm_of_nonneg (by positivity)])
    simpa only [tsum_zero] using ht
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

theorem lift_expVec (Θ : AntiunitaryInvolution h) (w : h) :
    FockAntiunitary.lift h Θ (expVec w) = expVec (Θ.toFun w) := by
  have h1 : Tendsto (fun N : ℕ => FockAntiunitary.lift h Θ (expVecTrunc N w)) atTop
      (𝓝 (FockAntiunitary.lift h Θ (expVec w))) :=
    ((FockAntiunitary.lift h Θ).continuous.tendsto (expVec w)).comp (tendsto_expVecTrunc w)
  have heq (N : ℕ) : FockAntiunitary.lift h Θ (expVecTrunc N w) = expVecTrunc N (Θ.toFun w) := by
    unfold expVecTrunc
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_smulₛₗ, FockAntiunitary.lift_pureFock]
    simp only [map_inv₀, map_natCast]
  simp_rw [heq] at h1
  exact tendsto_nhds_unique h1 (tendsto_expVecTrunc (Θ.toFun w))

private theorem creationH_add_left (f₁ f₂ : h) (n : ℕ) (x : BosonNParticleSpace h n) :
    creationH h (f₁ + f₂) n x = creationH h f₁ n x + creationH h f₂ n x := by
  have he : creationH h (f₁ + f₂) n = creationH h f₁ n + creationH h f₂ n := by
    apply continuousLinearMap_ext_pureTensor
    intro v
    have hfp := pureFock_mem_finiteParticle h n v
    have h1 := congrArg (fun Ψ : BoseFockSpace h => Ψ.toFun (n + 1))
      (creation_add_left f₁ f₂ hfp)
    have h2 (u : h) : (creation h u (pureFock h n v)).toFun (n + 1) =
        creationH h u n (pureTensor h n v) := by
      rw [DomainEscaper.creation_coe_succ u _ hfp, pureFock_apply, lp_single_toFun_self]
    rw [lp_add_toFun, h2, h2, h2] at h1
    exact h1
  exact DFunLike.congr_fun he x

private theorem creationH_smul_left (c : ℂ) (f : h) (n : ℕ) (x : BosonNParticleSpace h n) :
    creationH h (c • f) n x = c • creationH h f n x := by
  have he : creationH h (c • f) n = c • creationH h f n := by
    apply continuousLinearMap_ext_pureTensor
    intro v
    have hfp := pureFock_mem_finiteParticle h n v
    have h1 := congrArg (fun Ψ : BoseFockSpace h => Ψ.toFun (n + 1))
      (creation_smul_left c f hfp)
    have h2 (u : h) : (creation h u (pureFock h n v)).toFun (n + 1) =
        creationH h u n (pureTensor h n v) := by
      rw [DomainEscaper.creation_coe_succ u _ hfp, pureFock_apply, lp_single_toFun_self]
    rw [lp_smul_toFun, h2, h2] at h1
    exact h1
  exact DFunLike.congr_fun he x

private theorem creationH_comm (f g : h) (n : ℕ) (x : BosonNParticleSpace h n) :
    creationH h f (n + 1) (creationH h g n x) = creationH h g (n + 1) (creationH h f n x) := by
  have he : (creationH h f (n + 1)).comp (creationH h g n) =
      (creationH h g (n + 1)).comp (creationH h f n) := by
    apply continuousLinearMap_ext_pureTensor
    intro v
    have hfp := pureFock_mem_finiteParticle h n v
    have h1 := congrArg (fun Ψ : BoseFockSpace h => Ψ.toFun (n + 2))
      (creation_comm f g hfp)
    have h2 (u w : h) : (creation h u (creation h w (pureFock h n v))).toFun (n + 2) =
        creationH h u (n + 1) (creationH h w n (pureTensor h n v)) := by
      rw [DomainEscaper.creation_coe_succ u _ (creation_mem_finiteParticle h w hfp),
        DomainEscaper.creation_coe_succ w _ hfp, pureFock_apply, lp_single_toFun_self]
    simpa only [ContinuousLinearMap.comp_apply, h2] using h1
  exact DFunLike.congr_fun he x

private def creationHCLM (h : Type*) [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    [CompleteSpace h] (n : ℕ) :
    h →L[ℂ] (BosonNParticleSpace h n →L[ℂ] BosonNParticleSpace h (n + 1)) :=
  LinearMap.mkContinuous
    { toFun := fun f => creationH h f n
      map_add' := fun f₁ f₂ => ContinuousLinearMap.ext fun x => creationH_add_left f₁ f₂ n x
      map_smul' := fun c f => ContinuousLinearMap.ext fun x => creationH_smul_left c f n x }
    (Real.sqrt (n + 1 : ℝ))
    (fun f => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => by
      change ‖creationH h f n x‖ ≤ Real.sqrt (n + 1 : ℝ) * ‖f‖ * ‖x‖
      simpa only [mul_assoc] using creationH_norm_le f n x)

private theorem hasDerivAt_pureTensor_const {g : ℂ → h} {g' : h} {t : ℂ}
    (hg : HasDerivAt g g' t) :
    ∀ n : ℕ, HasDerivAt (fun s => pureTensor h (n + 1) (fun _ => g s))
      (((n + 1 : ℂ)) • creationH h g' n (pureTensor h n (fun _ => g t))) t := by
  intro n
  induction n with
  | zero =>
    have hfun : (fun s => pureTensor h 1 (fun _ => g s)) =
        fun s => creationHCLM h 0 (g s) (pureTensor h 0 Fin.elim0) := by
      funext s
      change pureTensor h 1 (fun _ => g s) = creationH h (g s) 0 (pureTensor h 0 Fin.elim0)
      rw [creationH_pureTensor]
      congr 1
      funext i
      fin_cases i
      rfl
    rw [hfun]
    let L0 : h →L[ℂ] BosonNParticleSpace h 1 :=
      (ContinuousLinearMap.apply ℂ (BosonNParticleSpace h 1)
        (pureTensor h 0 Fin.elim0)).comp (creationHCLM h 0)
    have hd := L0.hasFDerivAt.comp_hasDerivAt t hg
    refine hd.congr_deriv ?_
    have h0 : (fun _ : Fin 0 => g t) = Fin.elim0 := funext fun i => i.elim0
    rw [h0]
    change creationH h g' 0 (pureTensor h 0 Fin.elim0) =
      (((0 : ℕ) + 1 : ℂ)) • creationH h g' 0 (pureTensor h 0 Fin.elim0)
    simp
  | succ n ih =>
    have hfun : (fun s => pureTensor h (n + 2) (fun _ => g s)) =
        fun s => creationHCLM h (n + 1) (g s) (pureTensor h (n + 1) (fun _ => g s)) := by
      funext s
      change pureTensor h (n + 2) (fun _ => g s) =
        creationH h (g s) (n + 1) (pureTensor h (n + 1) (fun _ => g s))
      rw [creationH_pureTensor]
      congr 1
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    rw [hfun]
    have hA : HasDerivAt (fun s => creationHCLM h (n + 1) (g s))
        (creationHCLM h (n + 1) g') t :=
      (creationHCLM h (n + 1)).hasFDerivAt.comp_hasDerivAt t hg
    have hprod := hA.clm_apply ih
    refine hprod.congr_deriv ?_
    change creationH h g' (n + 1) (pureTensor h (n + 1) (fun _ => g t)) +
        creationH h (g t) (n + 1)
          (((n + 1 : ℂ)) • creationH h g' n (pureTensor h n (fun _ => g t))) =
      ((((n + 1 : ℕ) : ℂ) + 1)) • creationH h g' (n + 1) (pureTensor h (n + 1) (fun _ => g t))
    rw [map_smul, creationH_comm]
    have hstep : creationH h (g t) n (pureTensor h n (fun _ => g t)) =
        pureTensor h (n + 1) (fun _ => g t) := by
      rw [creationH_pureTensor]
      congr 1
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    rw [hstep, Nat.cast_succ, add_smul, add_smul, add_smul, one_smul]
    abel

private theorem inner_lp_single_right (v : BoseFockSpace h) (n : ℕ) (x : BosonNParticleSpace h n) :
    inner ℂ v (lp.single 2 n x) = inner ℂ (v.toFun n) x := by
  have hs := lp.hasSum_inner (𝕜 := ℂ) v (lp.single 2 n x)
  have h1 : HasSum (fun k : ℕ => inner ℂ (v.toFun k) ((lp.single 2 n x).toFun k))
      (inner ℂ (v.toFun n) x) := by
    have h2 : HasSum (fun k : ℕ => inner ℂ (v.toFun k) ((lp.single 2 n x).toFun k))
        (inner ℂ (v.toFun n) ((lp.single 2 n x).toFun n)) :=
      hasSum_single n fun k hk => by rw [lp_single_toFun_ne x hk, inner_zero_right]
    rwa [lp_single_toFun_self] at h2
  exact hs.unique h1

theorem differentiableAt_inner_expVec {g : ℂ → h} {z₀ : ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hz₀ : z₀ ∈ U) (hg : ∀ z ∈ U, DifferentiableAt ℂ g z)
    (v : BoseFockSpace h) :
    DifferentiableAt ℂ (fun z => inner ℂ v (expVec (g z))) z₀ := by
  have hgcont : ContinuousOn g U := fun z hz => (hg z hz).continuousAt.continuousWithinAt
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  let r' : ℝ := r / 2
  have hr' : 0 < r' := half_pos hr
  have hcb_sub : Metric.closedBall z₀ r' ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ r').exists_bound_of_continuousOn (hgcont.mono hcb_sub)
  let M' : ℝ := max M 0
  let Sn : ℕ → ℂ → ℂ := fun N z =>
    ∑ n ∈ Finset.range N, inner ℂ (v.toFun n) (expVecSector n (g z))
  have hSn_diff (N : ℕ) : DifferentiableOn ℂ (Sn N) (Metric.ball z₀ r') := by
    intro z hz
    have hterm (n : ℕ) :
        DifferentiableAt ℂ (fun w => inner ℂ (v.toFun n) (expVecSector n (g w))) z := by
      cases n with
      | zero =>
        have hconst : (fun w : ℂ => inner ℂ (v.toFun 0) (expVecSector 0 (g w))) =
            fun _ => inner ℂ (v.toFun 0) (pureTensor h 0 Fin.elim0) := by
          funext w
          have h0 : (fun _ : Fin 0 => g w) = Fin.elim0 := funext fun i => i.elim0
          simp only [expVecSector, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, h0]
        rw [hconst]
        exact differentiableAt_const _
      | succ n =>
        have hzU : z ∈ U := hcb_sub (Metric.ball_subset_closedBall hz)
        have hsec : DifferentiableAt ℂ (fun w => expVecSector (n + 1) (g w)) z :=
          ((hasDerivAt_pureTensor_const (hg z hzU).hasDerivAt n).const_smul
            (((n + 1).factorial : ℂ)⁻¹)).differentiableAt
        exact ((innerSL ℂ (v.toFun (n + 1))).differentiableAt).comp z hsec
    exact (DifferentiableAt.fun_sum fun n _ => hterm n).differentiableWithinAt
  have htail_zero : Tendsto (fun N : ℕ =>
      ‖v‖ * Real.sqrt (∑' n : ℕ, if n < N then 0 else (M' ^ 2) ^ n / (n.factorial : ℝ)))
      atTop (𝓝 0) := by
    have ht := tendsto_tsum_of_dominated_convergence (Real.summable_pow_div_factorial (M' ^ 2))
      (f := fun N n => if n < N then (0 : ℝ) else (M' ^ 2) ^ n / (n.factorial : ℝ))
      (g := fun _ => (0 : ℝ))
      (fun n => by
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop (n + 1)] with N hN
        simp only [show n < N by omega, ↓reduceIte])
      (Eventually.of_forall fun N n => by
        by_cases hn : n < N
        · simp only [hn, ↓reduceIte, norm_zero]; positivity
        · simp only [hn, ↓reduceIte]; rw [Real.norm_of_nonneg (by positivity)])
    rw [tsum_zero] at ht
    simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using
      tendsto_const_nhds.mul ((Real.continuous_sqrt.tendsto 0).comp ht)
  have hunif : TendstoUniformlyOn Sn (fun z => inner ℂ v (expVec (g z))) atTop
      (Metric.ball z₀ r') := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp htail_zero) ε hε
    filter_upwards [eventually_ge_atTop N₀] with N hN z hz
    rw [dist_eq_norm]
    have hdiff : inner ℂ v (expVec (g z)) - Sn N z =
        inner ℂ v (expVec (g z) - expVecTrunc N (g z)) := by
      rw [inner_sub_right]
      congr 1
      unfold Sn expVecTrunc
      rw [inner_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [inner_smul_right, pureFock_apply, inner_lp_single_right, expVecSector, inner_smul_right]
    rw [hdiff]
    have hgz : ‖g z‖ ≤ M' := (hM z (Metric.ball_subset_closedBall hz)).trans (le_max_left M 0)
    have hnorm_diff : ‖expVec (g z) - expVecTrunc N (g z)‖ ≤
        Real.sqrt (∑' n : ℕ, if n < N then 0 else (M' ^ 2) ^ n / (n.factorial : ℝ)) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      apply Real.sqrt_le_sqrt
      rw [norm_sq_eq_tsum_sector]
      have h1 (n : ℕ) : ‖(expVec (g z) - expVecTrunc N (g z)).toFun n‖ ^ 2 ≤
          if n < N then 0 else (M' ^ 2) ^ n / (n.factorial : ℝ) := by
        change ‖(expVec (g z)).toFun n - (expVecTrunc N (g z)).toFun n‖ ^ 2 ≤ _
        rw [expVecTrunc_apply]
        by_cases hn : n < N
        · simp only [hn, ↓reduceIte, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)]
          exact le_refl 0
        · simp only [hn, ↓reduceIte, sub_zero]
          change ‖expVecSector n (g z)‖ ^ 2 ≤ _
          rw [norm_expVecSector_sq]
          gcongr
      refine Summable.tsum_le_tsum h1 (summable_norm_sq_sector _) ?_
      exact (Real.summable_pow_div_factorial (M' ^ 2)).of_nonneg_of_le
        (fun n => by split_ifs <;> positivity)
        (fun n => by
          split_ifs
          · positivity
          · exact le_refl _)
    have hcs : ‖inner ℂ v (expVec (g z) - expVecTrunc N (g z))‖ ≤
        ‖v‖ * Real.sqrt (∑' n : ℕ, if n < N then 0 else (M' ^ 2) ^ n / (n.factorial : ℝ)) :=
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hnorm_diff (norm_nonneg v))
    have hlt := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg v)
      (Real.sqrt_nonneg _))] at hlt
    exact hcs.trans_lt hlt
  have hdiffOn : DifferentiableOn ℂ (fun z => inner ℂ v (expVec (g z))) (Metric.ball z₀ r') :=
    hunif.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall hSn_diff)
      Metric.isOpen_ball
  exact hdiffOn.differentiableAt (Metric.ball_mem_nhds z₀ hr')

private def expVecDerivSector (f w : h) : (n : ℕ) → BosonNParticleSpace h n
  | 0 => 0
  | n + 1 => ((n.factorial : ℂ)⁻¹) • creationH h f n (pureTensor h n (fun _ => w))

private theorem norm_expVecDerivSector_sq_le (f w : h) (n : ℕ) :
    ‖expVecDerivSector f w (n + 1)‖ ^ 2 ≤
      ‖f‖ ^ 2 * (((n + 1 : ℝ)) * (‖w‖ ^ 2) ^ n / (n.factorial : ℝ)) := by
  unfold expVecDerivSector
  rw [norm_smul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]
  have hc := creationH_norm_le f n (pureTensor h n (fun _ => w))
  have hc2 := pow_le_pow_left₀ (norm_nonneg _) hc 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n + 1 : ℝ)),
    norm_pureTensor_const_sq] at hc2
  have hne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  calc ((n.factorial : ℝ) ^ 2)⁻¹ * ‖creationH h f n (pureTensor h n (fun _ => w))‖ ^ 2
      ≤ ((n.factorial : ℝ) ^ 2)⁻¹ *
          ((n + 1 : ℝ) * ‖f‖ ^ 2 * ((n.factorial : ℝ) * (‖w‖ ^ 2) ^ n)) :=
        mul_le_mul_of_nonneg_left hc2 (by positivity)
    _ = ‖f‖ ^ 2 * ((n + 1 : ℝ) * (‖w‖ ^ 2) ^ n / (n.factorial : ℝ)) := by
        field_simp [hne]

private theorem summable_succ_mul_pow_div_factorial (x : ℝ) :
    Summable (fun n : ℕ => ((n + 1 : ℝ)) * x ^ n / (n.factorial : ℝ)) := by
  have h1 : Summable (fun n : ℕ => x ^ n / (n.factorial : ℝ)) :=
    Real.summable_pow_div_factorial x
  have h2 : Summable (fun n : ℕ => x * (x ^ n / (n.factorial : ℝ))) := h1.mul_left x
  have h3 : Summable (fun n : ℕ => (n : ℝ) * x ^ n / (n.factorial : ℝ)) := by
    rw [← summable_nat_add_iff 1]
    refine h2.congr fun n => ?_
    rw [Nat.factorial_succ, pow_succ]
    have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hne]
  refine (h3.add h1).congr fun n => ?_
  ring

private theorem memLp_expVecDerivSector (f w : h) :
    Memℓp (expVecDerivSector f w) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← summable_nat_add_iff 1]
  exact ((summable_succ_mul_pow_div_factorial (‖w‖ ^ 2)).mul_left (‖f‖ ^ 2)).of_nonneg_of_le
    (fun _ => sq_nonneg _) (fun n => norm_expVecDerivSector_sq_le f w n)

private def expVecDeriv (f w : h) : BoseFockSpace h :=
  ⟨expVecDerivSector f w, memLp_expVecDerivSector f w⟩

private theorem expVec_mem_segalClosure_domain (f w : h) :
    ∃ hmem : expVec w ∈ (UnboundedOperator.closure (segalOperator f)).domain,
      (UnboundedOperator.closure (segalOperator f)).toFun ⟨expVec w, hmem⟩ =
        (inner ℂ f w) • expVec w + expVecDeriv f w := by
  let A := UnboundedOperator.closure (segalOperator f)
  have hlim_x : Tendsto (fun N : ℕ => expVecTrunc (N + 1) w) atTop (𝓝 (expVec w)) :=
    (tendsto_expVecTrunc w).comp (tendsto_add_atTop_nat 1)
  have hann (N : ℕ) : annihilation h f (expVecTrunc (N + 1) w) =
      (inner ℂ f w) • expVecTrunc N w := by
    apply lp.ext
    funext k
    change (annihilation h f (expVecTrunc (N + 1) w)).toFun k =
      ((inner ℂ f w) • expVecTrunc N w).toFun k
    rw [DomainEscaper.annihilation_coe f _ (expVecTrunc_mem_finiteParticle (N + 1) w),
      expVecTrunc_apply, lp_smul_toFun, expVecTrunc_apply]
    by_cases hk : k < N
    · simp only [show k + 1 < N + 1 by omega, hk, ↓reduceIte]
      rw [expVec_apply, expVec_apply, map_smul, annihilationH_pureTensor]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [← Nat.cast_smul_eq_nsmul ℂ (k + 1), smul_smul, smul_smul, smul_smul]
      congr 1
      rw [Nat.factorial_succ]
      have hne : ((k + 1 : ℕ) : ℂ) ≠ 0 := by positivity
      have hfn : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      push_cast
      field_simp [hne, hfn]
    · simp only [show ¬(k + 1 < N + 1) by omega, hk, ↓reduceIte, map_zero, smul_zero]
  have hcre_tend : Tendsto (fun N : ℕ => creation h f (expVecTrunc (N + 1) w)) atTop
      (𝓝 (expVecDeriv f w)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto (fun N : ℕ => ‖creation h f (expVecTrunc (N + 1) w) - expVecDeriv f w‖ ^ 2)
        atTop (𝓝 0) := by
      have heq (N : ℕ) : ‖creation h f (expVecTrunc (N + 1) w) - expVecDeriv f w‖ ^ 2 =
          ∑' k : ℕ, if k < N + 2 then 0 else ‖expVecDerivSector f w k‖ ^ 2 := by
        rw [norm_sq_eq_tsum_sector]
        congr 1
        funext k
        cases k with
        | zero =>
          change ‖(creation h f (expVecTrunc (N + 1) w)).toFun 0 - expVecDerivSector f w 0‖ ^ 2 = _
          rw [creation_sector0]
          simp only [show 0 < N + 2 by omega, ↓reduceIte, expVecDerivSector, sub_self, norm_zero,
            zero_pow (by decide : 2 ≠ 0)]
        | succ k =>
          change ‖(creation h f (expVecTrunc (N + 1) w)).toFun (k + 1) -
            expVecDerivSector f w (k + 1)‖ ^ 2 = _
          rw [DomainEscaper.creation_coe_succ f _ (expVecTrunc_mem_finiteParticle (N + 1) w),
            expVecTrunc_apply]
          by_cases hk : k < N + 1
          · simp only [hk, show k + 1 < N + 2 by omega, ↓reduceIte]
            rw [expVec_apply, map_smul]
            simp [expVecDerivSector]
          · simp only [hk, show ¬(k + 1 < N + 2) by omega, ↓reduceIte, map_zero, zero_sub,
              norm_neg]
      simp_rw [heq]
      have hsum_d : Summable (fun k : ℕ => ‖expVecDerivSector f w k‖ ^ 2) :=
        summable_norm_sq_sector (expVecDeriv f w)
      have ht := tendsto_tsum_of_dominated_convergence hsum_d
        (f := fun N k => if k < N + 2 then (0 : ℝ) else ‖expVecDerivSector f w k‖ ^ 2)
        (g := fun _ => (0 : ℝ))
        (fun k => by
          apply tendsto_const_nhds.congr'
          filter_upwards [eventually_ge_atTop k] with N hN
          simp only [show k < N + 2 by omega, ↓reduceIte])
        (Eventually.of_forall fun N k => by
          by_cases hk : k < N + 2
          · simp only [hk, ↓reduceIte, norm_zero]; exact sq_nonneg _
          · simp only [hk, ↓reduceIte]; rw [Real.norm_of_nonneg (sq_nonneg _)])
      simpa only [tsum_zero] using ht
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  have hlim_y : Tendsto (fun N : ℕ => segalField f (expVecTrunc (N + 1) w)) atTop
      (𝓝 ((inner ℂ f w) • expVec w + expVecDeriv f w)) := by
    have hfun : (fun N : ℕ => segalField f (expVecTrunc (N + 1) w)) =
        fun N => (inner ℂ f w) • expVecTrunc N w + creation h f (expVecTrunc (N + 1) w) := by
      funext N; unfold segalField; rw [hann N]
    rw [hfun]
    exact ((tendsto_expVecTrunc w).const_smul (inner ℂ f w)).add hcre_tend
  have hgraph : (expVec w, (inner ℂ f w) • expVec w + expVecDeriv f w) ∈
      (A.graph : Set (BoseFockSpace h × BoseFockSpace h)) := by
    rw [segalOperator_closure_graph f]
    exact mem_closure_of_tendsto (hlim_x.prodMk_nhds hlim_y) (Eventually.of_forall fun N =>
      ⟨⟨expVecTrunc (N + 1) w, expVecTrunc_mem_finiteParticle (N + 1) w⟩, rfl⟩)
  rcases hgraph with ⟨⟨x, hx⟩, hpair⟩
  have hxeq : x = expVec w := congrArg Prod.fst hpair
  have hyeq : A.toFun ⟨x, hx⟩ = (inner ℂ f w) • expVec w + expVecDeriv f w :=
    congrArg Prod.snd hpair
  subst hxeq
  exact ⟨hx, hyeq⟩

private theorem hasDerivAt_expVec_line (f w : h) (t₀ : ℝ) :
    HasDerivAt (fun s : ℝ => expVec (w + (Complex.I * (s : ℂ)) • f))
      (Complex.I • expVecDeriv f (w + (Complex.I * (t₀ : ℂ)) • f)) t₀ := by
  let γℂ : ℂ → h := fun z => w + (Complex.I * z) • f
  let γ : ℝ → h := fun s => γℂ (s : ℂ)
  have hγℂ (z : ℂ) : HasDerivAt γℂ (Complex.I • f) z := by
    have h1 : HasDerivAt (fun u : ℂ => Complex.I * u) Complex.I z :=
      ((hasDerivAt_id z).const_mul Complex.I).congr_deriv (mul_one Complex.I)
    exact (h1.smul_const f).const_add w
  have hsec_deriv (n : ℕ) (s : ℝ) :
      HasDerivAt (fun r : ℝ => expVecSector n (γ r))
        (Complex.I • expVecDerivSector f (γ s) n) s := by
    cases n with
    | zero =>
      have hconst : (fun r : ℝ => expVecSector 0 (γ r)) =
          fun _ => pureTensor h 0 Fin.elim0 := by
        funext r
        have h0 : (fun _ : Fin 0 => γ r) = Fin.elim0 := funext fun i => i.elim0
        simp only [expVecSector, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, h0]
      rw [hconst]
      simpa [expVecDerivSector] using hasDerivAt_const s (pureTensor h 0 Fin.elim0)
    | succ n =>
      let _ : NormedSpace ℝ (BosonNParticleSpace h (n + 1)) := NormedSpace.restrictScalars ℝ ℂ _
      have hc := (hasDerivAt_pureTensor_const (hγℂ (s : ℂ)) n).hasFDerivAt.restrictScalars ℝ
      have hreal : HasDerivAt (fun r : ℝ => pureTensor h (n + 1) (fun _ => γ r))
          (((n + 1 : ℂ)) • creationH h (Complex.I • f) n (pureTensor h n (fun _ => γ s))) s := by
        refine (hc.comp_hasDerivAt s (Complex.ofRealCLM.hasDerivAt (x := s))).congr_deriv ?_
        simp [γ]
      have h1 := hreal.const_smul (((n + 1).factorial : ℂ)⁻¹)
      refine h1.congr_deriv ?_
      change (((n + 1).factorial : ℂ)⁻¹) •
          (((n + 1 : ℂ)) • creationH h (Complex.I • f) n (pureTensor h n (fun _ => γ s))) =
        Complex.I • (((n.factorial : ℂ)⁻¹) • creationH h f n (pureTensor h n (fun _ => γ s)))
      rw [creationH_smul_left, smul_smul, smul_smul, smul_smul]
      congr 1
      rw [Nat.factorial_succ]
      have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := by positivity
      have hfn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      push_cast
      field_simp [hne, hfn]
  let M : ℝ := ‖w‖ + (|t₀| + 1) * ‖f‖
  have hγ_le {s : ℝ} (hs : s ∈ Metric.ball t₀ 1) : ‖γ s‖ ≤ M := by
    have hd : |s - t₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hs
    have habs : |s| ≤ |t₀| + 1 := by
      have htri : |s| ≤ |s - t₀| + |t₀| := by simpa [sub_add_cancel] using abs_add_le (s - t₀) t₀
      linarith
    calc ‖w + (Complex.I * (s : ℂ)) • f‖
        ≤ ‖w‖ + ‖(Complex.I * (s : ℂ)) • f‖ := norm_add_le _ _
      _ = ‖w‖ + |s| * ‖f‖ := by
          rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ M := by dsimp [M]; gcongr
  rw [hasDerivAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  let dom : ℕ → ℝ := fun n =>
    match n with
    | 0 => 0
    | k + 1 => 4 * ‖f‖ ^ 2 * (((k + 1 : ℝ)) * (M ^ 2) ^ k / (k.factorial : ℝ))
  have hdom_sum : Summable dom := by
    rw [← summable_nat_add_iff 1]
    exact ((summable_succ_mul_pow_div_factorial (M ^ 2)).mul_left (4 * ‖f‖ ^ 2))
  have hsq : Tendsto (fun s : ℝ =>
      ‖slope (fun r => expVec (γ r)) t₀ s - Complex.I • expVecDeriv f (γ t₀)‖ ^ 2)
      (𝓝[≠] t₀) (𝓝 0) := by
    have heq (s : ℝ) : ‖slope (fun r => expVec (γ r)) t₀ s - Complex.I • expVecDeriv f (γ t₀)‖ ^ 2 =
        ∑' n : ℕ, ‖slope (fun r => expVecSector n (γ r)) t₀ s -
          Complex.I • expVecDerivSector f (γ t₀) n‖ ^ 2 := by
      rw [norm_sq_eq_tsum_sector]
      congr 1
    simp_rw [heq]
    have ht := tendsto_tsum_of_dominated_convergence hdom_sum
      (f := fun s n => ‖slope (fun r => expVecSector n (γ r)) t₀ s -
        Complex.I • expVecDerivSector f (γ t₀) n‖ ^ 2)
      (g := fun _ => (0 : ℝ))
      (fun n => by
        have hd := hasDerivAt_iff_tendsto_slope.mp (hsec_deriv n t₀)
        simpa only [zero_pow (by decide : 2 ≠ 0)] using
          (tendsto_iff_norm_sub_tendsto_zero.mp hd).pow 2)
      (by
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds t₀ zero_lt_one),
          self_mem_nhdsWithin] with s hsball hsne n
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        cases n with
        | zero =>
          have h0 (r : ℝ) : expVecSector 0 (γ r) = pureTensor h 0 Fin.elim0 := by
            have he : (fun _ : Fin 0 => γ r) = Fin.elim0 := funext fun i => i.elim0
            simp only [expVecSector, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, he]
          simp only [slope_def_module, h0, sub_self, smul_zero, expVecDerivSector,
            norm_zero, zero_pow (by decide : 2 ≠ 0), dom, le_refl]
        | succ k =>
          let Ck : ℝ := Real.sqrt (‖f‖ ^ 2 * (((k + 1 : ℝ)) * (M ^ 2) ^ k / (k.factorial : ℝ)))
          have hCk_le (u : ℝ) (hu : u ∈ Metric.ball t₀ 1) :
              ‖Complex.I • expVecDerivSector f (γ u) (k + 1)‖ ≤ Ck := by
            rw [norm_smul, Complex.norm_I, one_mul, ← Real.sqrt_sq (norm_nonneg _)]
            apply Real.sqrt_le_sqrt
            refine (norm_expVecDerivSector_sq_le f (γ u) k).trans ?_
            have hgu := hγ_le hu
            have hsq_le : ‖γ u‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hgu 2
            gcongr
          have hmv := (convex_ball t₀ 1).norm_image_sub_le_of_norm_hasDerivWithin_le
            (f := fun r => expVecSector (k + 1) (γ r))
            (f' := fun r => Complex.I • expVecDerivSector f (γ r) (k + 1))
            (C := Ck)
            (fun r _ => (hsec_deriv (k + 1) r).hasDerivWithinAt)
            (fun r hr => hCk_le r hr)
            (Metric.mem_ball_self zero_lt_one) hsball
          have hne : ‖s - t₀‖ ≠ 0 :=
            norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hsne))
          have hsl : ‖slope (fun r => expVecSector (k + 1) (γ r)) t₀ s‖ ≤ Ck := by
            rw [slope_def_module, norm_smul, norm_inv]
            calc ‖s - t₀‖⁻¹ * ‖expVecSector (k + 1) (γ s) - expVecSector (k + 1) (γ t₀)‖
                ≤ ‖s - t₀‖⁻¹ * (Ck * ‖s - t₀‖) :=
                  mul_le_mul_of_nonneg_left hmv (inv_nonneg.mpr (norm_nonneg _))
              _ = Ck := by field_simp [hne]
          have h0le := hCk_le t₀ (Metric.mem_ball_self zero_lt_one)
          have htri : ‖slope (fun r => expVecSector (k + 1) (γ r)) t₀ s -
              Complex.I • expVecDerivSector f (γ t₀) (k + 1)‖ ≤ 2 * Ck := by
            calc _ ≤ ‖slope (fun r => expVecSector (k + 1) (γ r)) t₀ s‖ +
                  ‖Complex.I • expVecDerivSector f (γ t₀) (k + 1)‖ := norm_sub_le _ _
              _ ≤ Ck + Ck := add_le_add hsl h0le
              _ = 2 * Ck := by ring
          calc _ ≤ (2 * Ck) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
            _ = 4 * Ck ^ 2 := by ring
            _ = dom (k + 1) := by
                dsimp [Ck, dom]
                rw [Real.sq_sqrt (by positivity)]
                ring)
    simpa only [tsum_zero] using ht
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

theorem segalUnitaryGroup_expVec (f w : h) (t : ℝ) :
    ((segalUnitaryGroup f).U t).toClm (expVec w) =
      Complex.exp ((-(t ^ 2 / 2 * ‖f‖ ^ 2) : ℝ) + Complex.I * (t : ℂ) * inner ℂ f w) •
        expVec (w + (Complex.I * (t : ℂ)) • f) := by
  let A := UnboundedOperator.closure (segalOperator f)
  let G := segalUnitaryGroup f
  have hGA : G.generator = A := segalUnitaryGroup_generator f
  have hsym : A.IsSymmetric := (segalOperator_closure_selfAdjoint f).isSymmetric
  obtain ⟨hmem0, _⟩ := expVec_mem_segalClosure_domain f w
  let x : A.domain := ⟨expVec w, hmem0⟩
  let u : ℝ → BoseFockSpace h := fun s => (G.U s).toClm (expVec w)
  let φ : ℝ → ℂ := fun s => (-(s ^ 2 / 2 * ‖f‖ ^ 2) : ℝ) + Complex.I * (s : ℂ) * inner ℂ f w
  let v : ℝ → BoseFockSpace h := fun s => Complex.exp (φ s) • expVec (w + (Complex.I * (s : ℂ)) • f)
  have hu_mem (s : ℝ) : u s ∈ A.domain := G.orbit_mem_domain A hGA x s
  have hu_deriv (s : ℝ) : HasDerivAt u (Complex.I • A.toFun ⟨u s, hu_mem s⟩) s := by
    rw [G.toFun_orbit A hGA x s]
    exact G.hasDerivAt_orbit_of_generator_eq A hGA x s
  have hv_ode (s : ℝ) :
      ∃ hm : v s ∈ A.domain, HasDerivAt v (Complex.I • A.toFun ⟨v s, hm⟩) s := by
    obtain ⟨hm_e, hA_e⟩ := expVec_mem_segalClosure_domain f (w + (Complex.I * (s : ℂ)) • f)
    have hmv : v s ∈ A.domain := A.domain.smul_mem (Complex.exp (φ s)) hm_e
    refine ⟨hmv, ?_⟩
    have hφ_d : HasDerivAt φ ((-(s * ‖f‖ ^ 2) : ℝ) + Complex.I * inner ℂ f w) s := by
      have h1 : HasDerivAt (fun r : ℝ => -(r ^ 2 / 2 * ‖f‖ ^ 2)) (-(s * ‖f‖ ^ 2)) s := by
        have hp := (((hasDerivAt_pow 2 s).div_const 2).mul_const (‖f‖ ^ 2)).neg
        refine hp.congr_deriv ?_
        push_cast; ring
      have h2 : HasDerivAt (fun r : ℝ => ((-(r ^ 2 / 2 * ‖f‖ ^ 2) : ℝ) : ℂ))
          ((-(s * ‖f‖ ^ 2) : ℝ) : ℂ) s :=
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h1).congr_deriv (by simp)
      have h3 : HasDerivAt (fun r : ℝ => Complex.I * (r : ℂ) * inner ℂ f w)
          (Complex.I * inner ℂ f w) s := by
        have hc := ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul Complex.I).mul_const
          (inner ℂ f w)
        refine hc.congr_deriv ?_
        simp
      exact h2.add h3
    have hd := (hφ_d.cexp).smul (hasDerivAt_expVec_line f w s)
    refine hd.congr_deriv ?_
    have hA_v : A.toFun ⟨v s, hmv⟩ =
        Complex.exp (φ s) • A.toFun ⟨expVec (w + (Complex.I * (s : ℂ)) • f), hm_e⟩ :=
      A.toFun.map_smul (Complex.exp (φ s)) ⟨expVec (w + (Complex.I * (s : ℂ)) • f), hm_e⟩
    rw [hA_v, hA_e, smul_add, smul_add, smul_smul, smul_smul, smul_smul, add_comm]
    congr 1
    · congr 1
      rw [inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
      push_cast
      linear_combination -(s : ℂ) * (‖f‖ : ℂ) ^ 2 * Complex.I_sq * Complex.exp (φ s)
    · rw [smul_smul]
      congr 1
      ring
  let d : ℝ → BoseFockSpace h := fun s => u s - v s
  have hd_mem (s : ℝ) : d s ∈ A.domain := A.domain.sub_mem (hu_mem s) (hv_ode s).choose
  have hd_deriv (s : ℝ) : HasDerivAt d (Complex.I • A.toFun ⟨d s, hd_mem s⟩) s := by
    have he : (⟨d s, hd_mem s⟩ : A.domain) = ⟨u s, hu_mem s⟩ - ⟨v s, (hv_ode s).choose⟩ := rfl
    rw [he, map_sub, smul_sub]
    exact (hu_deriv s).sub (hv_ode s).choose_spec
  have hnorm_deriv (s : ℝ) :
      HasDerivAt (fun r => @inner ℂ (BoseFockSpace h) _ (d r) (d r)) 0 s := by
    refine ((hd_deriv s).inner ℂ (hd_deriv s)).congr_deriv ?_
    rw [inner_smul_right, inner_smul_left, Complex.conj_I]
    have he := hsym ⟨d s, hd_mem s⟩ ⟨d s, hd_mem s⟩
    linear_combination -Complex.I * he
  have hconst : @inner ℂ (BoseFockSpace h) _ (d t) (d t) =
      @inner ℂ (BoseFockSpace h) _ (d 0) (d 0) :=
    is_const_of_deriv_eq_zero (fun s => (hnorm_deriv s).differentiableAt)
      (fun s => (hnorm_deriv s).deriv) t 0
  have hd0 : d 0 = 0 := by
    simp [d, u, v, φ, G, segalUnitaryGroup_zero]
  have hdt : d t = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    exact hconst.trans (by rw [hd0]; exact inner_zero_left (𝕜 := ℂ) (E := BoseFockSpace h) 0)
  exact sub_eq_zero.mp hdt

end CoherentStatesWeyl

assert_pure_kernel lift_segalUnitaryGroup
assert_pure_kernel expVec
assert_pure_kernel expVec_zero
assert_pure_kernel inner_expVec
assert_pure_kernel continuous_expVec
assert_pure_kernel secondQuantization_expVec
assert_pure_kernel lift_expVec
assert_pure_kernel differentiableAt_inner_expVec
assert_pure_kernel segalUnitaryGroup_expVec

end

end PhysProof.Physics.QFT.FreeField.CoherentStatesWeyl
