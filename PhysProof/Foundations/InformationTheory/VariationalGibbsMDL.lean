import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel
import PhysProof.Foundations.InformationTheory.VariationalMDLCode
import PhysProof.Analysis.ModularTheory.CrossedProductEntropyBridge

/-! Variational Gibbs-MDL Isomorphism — Exact `β = ln 2` Witten-CLPW generalized-entropy equivalence with ELBO variational MDL, pure-state two-part projection, and SAVI trace-shift invariance. -/

set_option linter.style.longLine false

namespace PhysProof.InformationTheory.VariationalGibbsMDL

open Real Finset PhysProof.InformationTheory PhysProof.InformationTheory.VariationalMDL
open PhysProof.QuantumLandauerErasure PhysProof.Analysis.ModularTheory.CrossedProductEntropyBridge
open scoped BigOperators RealInnerProductSpace Matrix ComplexOrder MatrixOrder

noncomputable section

variable {H : Type} [Fintype H] [DecidableEq H]

def finDistToProbDist (q : FinDist H) : ProbDistribution H where
  prob := fun h => ⟨q.prob h, q.nonneg h, q.prob_le_one h⟩
  normalized' := q.sum_one

def finDistToMState (q : FinDist H) : MState H :=
  MState.ofClassical (finDistToProbDist q)

def mdlModularHamiltonian (α lik : H → ℝ) : HermitianMat H ℂ :=
  HermitianMat.diagonal ℂ (fun h => - Real.logb 2 (α h) - Real.logb 2 (lik h))

def finiteVariationalELBO (α lik : H → ℝ) (q : FinDist H) : ℝ :=
  (∑ h : H, q.prob h * Real.logb 2 (q.prob h / α h)) +
    (∑ h : H, q.prob h * (- Real.logb 2 (lik h)))

private lemma exp_neg_log2_hamiltonian_entry {a l : ℝ} (ha : 0 < a) (hl : 0 < l) :
    Real.exp (-(Real.log 2) * (-Real.logb 2 a - Real.logb 2 l)) = a * l := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have hexp : -(Real.log 2) * (-Real.logb 2 a - Real.logb 2 l) = Real.log (a * l) := by
    rw [Real.logb, Real.logb, Real.log_mul ha.ne' hl.ne']
    field_simp [hlog2]
    ring
  rw [hexp, Real.exp_log (mul_pos ha hl)]

theorem mdl_exp_hamiltonian_eq_diagonal (α lik : H → ℝ)
    (hα : ∀ h, 0 < α h) (hlik : ∀ h, 0 < lik h) :
    ((-(Real.log 2)) • mdlModularHamiltonian α lik).exp =
      HermitianMat.diagonal ℂ (fun h => α h * lik h) := by
  have hsmul : (-(Real.log 2)) • mdlModularHamiltonian α lik =
      HermitianMat.diagonal ℂ
        (fun h => -(Real.log 2) * (-Real.logb 2 (α h) - Real.logb 2 (lik h))) := by
    unfold mdlModularHamiltonian
    rw [HermitianMat.diagonal_mul]
  rw [hsmul, HermitianMat.exp, HermitianMat.cfc_diagonal]
  congr 1
  funext h
  exact exp_neg_log2_hamiltonian_entry (hα h) (hlik h)

theorem mdl_partitionFunction_eq_marginal (α lik : H → ℝ)
    (hα : ∀ h, 0 < α h) (hlik : ∀ h, 0 < lik h) :
    partitionFunction (Real.log 2) (mdlModularHamiltonian α lik) = ∑ h : H, α h * lik h := by
  unfold partitionFunction
  rw [mdl_exp_hamiltonian_eq_diagonal α lik hα hlik, HermitianMat.trace_diagonal]

def finiteBayesPosterior [Nonempty H] (α lik : H → ℝ)
    (hα : ∀ h, 0 < α h) (hlik : ∀ h, 0 < lik h) : FinDist H where
  prob := fun h => α h * lik h / ∑ h' : H, α h' * lik h'
  nonneg := fun h => by
    have hZ : 0 < ∑ h' : H, α h' * lik h' :=
      Finset.sum_pos (fun h' _ => mul_pos (hα h') (hlik h')) Finset.univ_nonempty
    exact div_nonneg (mul_pos (hα h) (hlik h)).le hZ.le
  sum_one := by
    have hZ : 0 < ∑ h' : H, α h' * lik h' :=
      Finset.sum_pos (fun h' _ => mul_pos (hα h') (hlik h')) Finset.univ_nonempty
    rw [← Finset.sum_div]
    exact div_self hZ.ne'

theorem mdl_gibbsState_eq_posterior [Nonempty H] (α lik : H → ℝ)
    (hα : ∀ h, 0 < α h) (hlik : ∀ h, 0 < lik h) :
    gibbsState (Real.log 2) (mdlModularHamiltonian α lik) =
      finDistToMState (finiteBayesPosterior α lik hα hlik) := by
  apply MState.ext
  change (partitionFunction (Real.log 2) (mdlModularHamiltonian α lik))⁻¹ •
      ((-(Real.log 2)) • mdlModularHamiltonian α lik).exp =
    HermitianMat.diagonal ℂ (fun h => α h * lik h / ∑ h' : H, α h' * lik h')
  rw [mdl_partitionFunction_eq_marginal α lik hα hlik,
    mdl_exp_hamiltonian_eq_diagonal α lik hα hlik,
    HermitianMat.diagonal_mul]
  congr 1
  funext h
  rw [div_eq_inv_mul]

private theorem inner_diagonal_diagonal (f g : H → ℝ) :
    ⟪HermitianMat.diagonal ℂ f, HermitianMat.diagonal ℂ g⟫ = ∑ h : H, f h * g h := by
  rw [HermitianMat.inner_eq_re_trace, HermitianMat.diagonal_mat, HermitianMat.diagonal_mat,
    Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]

theorem finDistToMState_exp_val_diagonal (q : FinDist H) (f : H → ℝ) :
    (finDistToMState q).exp_val (HermitianMat.diagonal ℂ f) = ∑ h : H, q.prob h * f h := by
  unfold MState.exp_val finDistToMState
  rw [MState.coe_ofClassical]
  exact inner_diagonal_diagonal (fun h => q.prob h) f

theorem Sᵥₙ_finDistToMState (q : FinDist H) :
    Sᵥₙ (finDistToMState q) = PhysProof.InformationTheory.H q := by
  unfold finDistToMState
  rw [Sᵥₙ_ofClassical]
  rfl

theorem neg_generalizedEntropy_div_log2_eq_variationalELBO (α lik : H → ℝ)
    (hα : ∀ h, 0 < α h) (q : FinDist H) :
    - generalizedEntropy (Real.log 2) (mdlModularHamiltonian α lik) (finDistToMState q) /
        Real.log 2 =
      finiteVariationalELBO α lik q := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  unfold generalizedEntropy mdlModularHamiltonian
  rw [Sᵥₙ_finDistToMState, finDistToMState_exp_val_diagonal]
  have hH : PhysProof.InformationTheory.H q / Real.log 2 =
      ∑ h : H, q.prob h * (- Real.logb 2 (q.prob h)) := Hb_eq_sum q
  have hdiv :
      - (PhysProof.InformationTheory.H q -
          Real.log 2 * ∑ h : H, q.prob h * (- Real.logb 2 (α h) - Real.logb 2 (lik h))) /
        Real.log 2 =
      (∑ h : H, q.prob h * (- Real.logb 2 (α h) - Real.logb 2 (lik h))) -
        PhysProof.InformationTheory.H q / Real.log 2 := by
    field_simp [hlog2.ne']
    ring
  rw [hdiv, hH, ← Finset.sum_sub_distrib]
  unfold finiteVariationalELBO
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  rcases (q.nonneg h).eq_or_lt with hq0 | hqpos
  · rw [← hq0]
    simp
  · rw [Real.logb_div hqpos.ne' (hα h).ne']
    ring

theorem neg_generalizedEntropy_gibbs_div_log2_eq_bayesCodeLength [Nonempty H]
    (α lik : H → ℝ) (hα : ∀ h, 0 < α h) (hlik : ∀ h, 0 < lik h) :
    - generalizedEntropy (Real.log 2) (mdlModularHamiltonian α lik)
        (gibbsState (Real.log 2) (mdlModularHamiltonian α lik)) / Real.log 2 =
      - Real.logb 2 (∑ h : H, α h * lik h) := by
  set post := finiteBayesPosterior α lik hα hlik
  rw [mdl_gibbsState_eq_posterior α lik hα hlik,
    neg_generalizedEntropy_div_log2_eq_variationalELBO α lik hα post]
  have hZpos : 0 < ∑ h : H, α h * lik h :=
    Finset.sum_pos (fun h _ => mul_pos (hα h) (hlik h)) Finset.univ_nonempty
  unfold finiteVariationalELBO
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ h ∈ (Finset.univ : Finset H),
      post.prob h * Real.logb 2 (post.prob h / α h) +
        post.prob h * (- Real.logb 2 (lik h)) =
      post.prob h * (- Real.logb 2 (∑ h' : H, α h' * lik h')) := by
    intro h _
    have hdiv : post.prob h / α h = lik h / ∑ h' : H, α h' * lik h' := by
      change (α h * lik h / ∑ h' : H, α h' * lik h') / α h = _
      field_simp [(hα h).ne', hZpos.ne']
    rw [hdiv, Real.logb_div (hlik h).ne' hZpos.ne']
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, post.sum_one, one_mul]

theorem witten_clpw_deficit_eq_posterior_kl_bits [Nonempty H]
    (α lik : H → ℝ) (hα : ∀ h, 0 < α h) (hlik : ∀ h, 0 < lik h) (q : FinDist H) :
    let Hmod := mdlModularHamiltonian α lik
    let σ := gibbsState (Real.log 2) Hmod
    let post := finiteBayesPosterior α lik hα hlik
    (generalizedEntropy (Real.log 2) Hmod σ -
      generalizedEntropy (Real.log 2) Hmod (finDistToMState q)) / Real.log 2 =
      klDivD q post / Real.log 2 ∧
    0 ≤ klDivD q post / Real.log 2 ∧
    - Real.logb 2 (∑ h : H, α h * lik h) ≤ finiteVariationalELBO α lik q := by
  intro Hmod σ post
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hZpos : 0 < ∑ h : H, α h * lik h :=
    Finset.sum_pos (fun h _ => mul_pos (hα h) (hlik h)) Finset.univ_nonempty
  have hpost_pos : ∀ h, 0 < post.prob h := fun h =>
    div_pos (mul_pos (hα h) (hlik h)) hZpos
  have hkl_nn : 0 ≤ klDivD q post / Real.log 2 :=
    div_nonneg (klDivD_nonneg q post hpost_pos) hlog2.le
  have hdiff : (generalizedEntropy (Real.log 2) Hmod σ -
      generalizedEntropy (Real.log 2) Hmod (finDistToMState q)) / Real.log 2 =
      finiteVariationalELBO α lik q - (- Real.logb 2 (∑ h : H, α h * lik h)) := by
    have h1 := neg_generalizedEntropy_div_log2_eq_variationalELBO α lik hα q
    have h2 := neg_generalizedEntropy_gibbs_div_log2_eq_bayesCodeLength α lik hα hlik
    rw [neg_div] at h1 h2
    dsimp only [Hmod, σ]
    rw [sub_div]
    linarith
  have helbo_split : finiteVariationalELBO α lik q - (- Real.logb 2 (∑ h : H, α h * lik h)) =
      klDivD q post / Real.log 2 := by
    unfold finiteVariationalELBO klDivD
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    have hconst : - Real.logb 2 (∑ h : H, α h * lik h) =
        ∑ h : H, q.prob h * (- Real.logb 2 (∑ h' : H, α h' * lik h')) := by
      rw [← Finset.sum_mul, q.sum_one, one_mul]
    rw [hconst, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun h _ => ?_
    rcases (q.nonneg h).eq_or_lt with hq0 | hqpos
    · rw [← hq0]
      simp
    · rw [mul_div_assoc, ← Real.logb]
      rw [Real.logb_div hqpos.ne' (hα h).ne',
        Real.logb_div hqpos.ne' (hpost_pos h).ne']
      have hpost_val : post.prob h = α h * lik h / ∑ h' : H, α h' * lik h' := rfl
      rw [hpost_val,
        Real.logb_div (mul_pos (hα h) (hlik h)).ne' hZpos.ne',
        Real.logb_mul (hα h).ne' (hlik h).ne']
      ring
  have heq : (generalizedEntropy (Real.log 2) Hmod σ -
      generalizedEntropy (Real.log 2) Hmod (finDistToMState q)) / Real.log 2 =
      klDivD q post / Real.log 2 := hdiff.trans helbo_split
  exact ⟨heq, hkl_nn, by linarith⟩

theorem pure_state_projection_recovers_twoPart [Nonempty H]
    (α lik : H → ℝ) (hα : ∀ h, 0 < α h) (hlik : ∀ h, 0 < lik h) (h₀ : H) :
    - generalizedEntropy (Real.log 2) (mdlModularHamiltonian α lik)
        (finDistToMState (dirac h₀)) / Real.log 2 =
      - Real.logb 2 (α h₀) - Real.logb 2 (lik h₀) ∧
    - Real.logb 2 (∑ h : H, α h * lik h) ≤ - Real.logb 2 (α h₀) - Real.logb 2 (lik h₀) := by
  have h1 := neg_generalizedEntropy_div_log2_eq_variationalELBO α lik hα (dirac h₀)
  have h2 : finiteVariationalELBO α lik (dirac h₀) =
      - Real.logb 2 (α h₀) - Real.logb 2 (lik h₀) := by
    unfold finiteVariationalELBO
    have hs1 : (∑ h : H, (dirac h₀).prob h * Real.logb 2 ((dirac h₀).prob h / α h)) =
        - Real.logb 2 (α h₀) := by
      rw [Finset.sum_eq_single h₀]
      · simp [dirac_prob, one_div, Real.logb_inv]
      · intro h _ hne; simp [dirac_prob, hne]
      · intro hm; exact absurd (Finset.mem_univ h₀) hm
    have hs2 : (∑ h : H, (dirac h₀).prob h * (- Real.logb 2 (lik h))) =
        - Real.logb 2 (lik h₀) := by
      rw [Finset.sum_eq_single h₀]
      · simp [dirac_prob]
      · intro h _ hne; simp [dirac_prob, hne]
      · intro hm; exact absurd (Finset.mem_univ h₀) hm
    rw [hs1, hs2]
    ring
  have h3 := (witten_clpw_deficit_eq_posterior_kl_bits α lik hα hlik (dirac h₀)).2.2
  rw [h2] at h1 h3
  exact ⟨h1, h3⟩

theorem trace_shift_savi_log_evalue_isomorphism [Nonempty H]
    (α lik : H → ℝ) (hα : ∀ h, 0 < α h) (hlik : ∀ h, 0 < lik h)
    (L₀ : ℝ) (q : FinDist H) :
    let Hmod := mdlModularHamiltonian α lik
    let Hshift := Hmod + (-L₀) • (1 : HermitianMat H ℂ)
    let σ := gibbsState (Real.log 2) Hmod
    (-generalizedEntropy (Real.log 2) Hshift (finDistToMState q) / Real.log 2 =
      -(L₀ - finiteVariationalELBO α lik q)) ∧
    (generalizedEntropy (Real.log 2) Hshift σ -
        generalizedEntropy (Real.log 2) Hshift (finDistToMState q) =
      generalizedEntropy (Real.log 2) Hmod σ -
        generalizedEntropy (Real.log 2) Hmod (finDistToMState q)) ∧
    (-generalizedEntropy (Real.log 2) Hshift σ / Real.log 2 =
      -(L₀ - (-Real.logb 2 (∑ h : H, α h * lik h)))) := by
  intro Hmod Hshift σ
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hshift_gen : ∀ ρ : MState H,
      generalizedEntropy (Real.log 2) Hshift ρ =
        generalizedEntropy (Real.log 2) Hmod ρ + Real.log 2 * L₀ := by
    intro ρ
    unfold generalizedEntropy MState.exp_val Hshift
    rw [HermitianMat.inner_add_right, HermitianMat.inner_smul_right,
      HermitianMat.inner_one, ρ.tr]
    ring
  have hq : - generalizedEntropy (Real.log 2) Hshift (finDistToMState q) / Real.log 2 =
      - (L₀ - finiteVariationalELBO α lik q) := by
    rw [hshift_gen (finDistToMState q)]
    have hbase := neg_generalizedEntropy_div_log2_eq_variationalELBO α lik hα q
    have hsplit : - (generalizedEntropy (Real.log 2) Hmod (finDistToMState q) + Real.log 2 * L₀) /
        Real.log 2 =
        - generalizedEntropy (Real.log 2) Hmod (finDistToMState q) / Real.log 2 - L₀ := by
      field_simp [hlog2.ne']
      ring
    rw [hsplit, hbase]
    ring
  have hinv := crossed_product_trace_shift_invariance (Real.log 2) (-L₀) Hmod
    (finDistToMState q) σ
  have hσ : - generalizedEntropy (Real.log 2) Hshift σ / Real.log 2 =
      - (L₀ - (- Real.logb 2 (∑ h : H, α h * lik h))) := by
    rw [hshift_gen σ]
    have hbase := neg_generalizedEntropy_gibbs_div_log2_eq_bayesCodeLength α lik hα hlik
    have hsplit : - (generalizedEntropy (Real.log 2) Hmod σ + Real.log 2 * L₀) / Real.log 2 =
        - generalizedEntropy (Real.log 2) Hmod σ / Real.log 2 - L₀ := by
      field_simp [hlog2.ne']
      ring
    rw [hsplit, hbase]
    ring
  exact ⟨hq, hinv, hσ⟩

theorem mdl_gibbsState_shift_eq [Nonempty H]
    (α lik : H → ℝ) (hα : ∀ h, 0 < α h) (hlik : ∀ h, 0 < lik h) (L₀ : ℝ) :
    gibbsState (Real.log 2) (mdlModularHamiltonian α lik + (-L₀) • (1 : HermitianMat H ℂ)) =
      gibbsState (Real.log 2) (mdlModularHamiltonian α lik) := by
  have hdiag : mdlModularHamiltonian α lik + (-L₀) • (1 : HermitianMat H ℂ) =
      HermitianMat.diagonal ℂ (fun h => -Real.logb 2 (α h) - Real.logb 2 (lik h) + (-L₀)) := by
    unfold mdlModularHamiltonian
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    change (Matrix.diagonal (fun h => ((-Real.logb 2 (α h) - Real.logb 2 (lik h) : ℝ) : ℂ)) +
      ((-L₀ : ℝ) : ℂ) • (1 : Matrix H H ℂ)) i j =
      Matrix.diagonal (fun h => ((-Real.logb 2 (α h) - Real.logb 2 (lik h) + -L₀ : ℝ) : ℂ)) i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, Matrix.one_apply,
      smul_eq_mul]
    split_ifs <;> simp
  have hexp_shift : ((-(Real.log 2)) •
      (mdlModularHamiltonian α lik + (-L₀) • (1 : HermitianMat H ℂ))).exp =
      HermitianMat.diagonal ℂ (fun h => Real.exp (Real.log 2 * L₀) * (α h * lik h)) := by
    rw [hdiag, HermitianMat.diagonal_mul, HermitianMat.exp, HermitianMat.cfc_diagonal]
    congr 1
    funext h
    change Real.exp (-(Real.log 2) * (-Real.logb 2 (α h) - Real.logb 2 (lik h) + -L₀)) =
      Real.exp (Real.log 2 * L₀) * (α h * lik h)
    have harg : -(Real.log 2) * (-Real.logb 2 (α h) - Real.logb 2 (lik h) + -L₀) =
        Real.log 2 * L₀ + (-(Real.log 2) * (-Real.logb 2 (α h) - Real.logb 2 (lik h))) := by ring
    rw [harg, Real.exp_add, exp_neg_log2_hamiltonian_entry (hα h) (hlik h)]
  have hZ_shift : partitionFunction (Real.log 2)
      (mdlModularHamiltonian α lik + (-L₀) • (1 : HermitianMat H ℂ)) =
      Real.exp (Real.log 2 * L₀) * (∑ h : H, α h * lik h) := by
    unfold partitionFunction
    rw [hexp_shift, HermitianMat.trace_diagonal, Finset.mul_sum]
  have hscale_pos : 0 < Real.exp (Real.log 2 * L₀) := Real.exp_pos _
  have hZ_pos : 0 < ∑ h : H, α h * lik h :=
    Finset.sum_pos (fun h _ => mul_pos (hα h) (hlik h)) Finset.univ_nonempty
  rw [mdl_gibbsState_eq_posterior α lik hα hlik]
  apply MState.ext
  change (partitionFunction (Real.log 2)
      (mdlModularHamiltonian α lik + (-L₀) • (1 : HermitianMat H ℂ)))⁻¹ •
      ((-(Real.log 2)) • (mdlModularHamiltonian α lik + (-L₀) • (1 : HermitianMat H ℂ))).exp =
    HermitianMat.diagonal ℂ (fun h => α h * lik h / ∑ h' : H, α h' * lik h')
  rw [hZ_shift, hexp_shift, HermitianMat.diagonal_mul]
  congr 1
  funext h
  field_simp [hscale_pos.ne', hZ_pos.ne']

omit [DecidableEq H] in
theorem finiteVariationalELBO_eq_variationalELBO {F : Type*} [Nonempty H]
    (M : TwoPartCode H F) (f : H → F) (lik : F → ℝ)
    (hmap : ∀ h, M.map h = some (f h))
    (hα : ∀ h, 0 < M.prior h) (hlik : ∀ h, 0 < lik (f h)) (q : FinDist H) :
    bayesMarginalProb M lik = ∑ h : H, M.prior h * lik (f h) ∧
    (∀ h, bayesPosterior M lik h = (finiteBayesPosterior M.prior (fun h => lik (f h)) hα hlik).prob h) ∧
    variationalELBO M q.prob lik = finiteVariationalELBO M.prior (fun h => lik (f h)) q := by
  have hZ : bayesMarginalProb M lik = ∑ h : H, M.prior h * lik (f h) := by
    unfold bayesMarginalProb bayesTerm
    rw [tsum_fintype]
    refine Finset.sum_congr rfl fun h _ => by rw [hmap h]
  have hpost : ∀ h, bayesPosterior M lik h =
      (finiteBayesPosterior M.prior (fun h => lik (f h)) hα hlik).prob h := by
    intro h
    unfold bayesPosterior bayesTerm finiteBayesPosterior
    rw [hmap h, hZ]
  have helbo : variationalELBO M q.prob lik = finiteVariationalELBO M.prior (fun h => lik (f h)) q := by
    unfold variationalELBO klDivBits expectedNLLBits finiteVariationalELBO
    rw [tsum_fintype, tsum_fintype]
    congr 1
    · refine Finset.sum_congr rfl fun h _ => ?_
      by_cases hq0 : q.prob h = 0
      · simp [hq0]
      · simp [hq0]
    · refine Finset.sum_congr rfl fun h _ => ?_
      by_cases hq0 : q.prob h = 0
      · simp [hq0]
      · simp [hq0, hmap h]
  exact ⟨hZ, hpost, helbo⟩

theorem variational_gibbs_mdl_isomorphism [Nonempty H]
    (α lik : H → ℝ) (hα : ∀ h, 0 < α h) (hlik : ∀ h, 0 < lik h)
    (L₀ : ℝ) (q : FinDist H) (h₀ : H) :
    let Hmod := mdlModularHamiltonian α lik
    let Hshift := Hmod + (-L₀) • (1 : HermitianMat H ℂ)
    let σ := gibbsState (Real.log 2) Hmod
    partitionFunction (Real.log 2) Hmod = ∑ h : H, α h * lik h ∧
    σ = finDistToMState (finiteBayesPosterior α lik hα hlik) ∧
    -generalizedEntropy (Real.log 2) Hmod (finDistToMState q) / Real.log 2 =
      finiteVariationalELBO α lik q ∧
    (generalizedEntropy (Real.log 2) Hmod σ -
      generalizedEntropy (Real.log 2) Hmod (finDistToMState q)) / Real.log 2 =
      klDivD q (finiteBayesPosterior α lik hα hlik) / Real.log 2 ∧
    -generalizedEntropy (Real.log 2) Hmod (finDistToMState (dirac h₀)) / Real.log 2 =
      -Real.logb 2 (α h₀) - Real.logb 2 (lik h₀) ∧
    -generalizedEntropy (Real.log 2) Hshift (finDistToMState q) / Real.log 2 =
      -(L₀ - finiteVariationalELBO α lik q) ∧
    generalizedEntropy (Real.log 2) Hshift σ -
      generalizedEntropy (Real.log 2) Hshift (finDistToMState q) =
      generalizedEntropy (Real.log 2) Hmod σ -
      generalizedEntropy (Real.log 2) Hmod (finDistToMState q) ∧
    gibbsState (Real.log 2) Hshift = σ := by
  intro Hmod Hshift σ
  obtain ⟨hdef1, _, _⟩ := witten_clpw_deficit_eq_posterior_kl_bits α lik hα hlik q
  obtain ⟨hpur1, _⟩ := pure_state_projection_recovers_twoPart α lik hα hlik h₀
  obtain ⟨htr1, htr2, _⟩ := trace_shift_savi_log_evalue_isomorphism α lik hα hlik L₀ q
  exact ⟨mdl_partitionFunction_eq_marginal α lik hα hlik,
    mdl_gibbsState_eq_posterior α lik hα hlik,
    neg_generalizedEntropy_div_log2_eq_variationalELBO α lik hα q,
    hdef1,
    hpur1,
    htr1,
    htr2,
    mdl_gibbsState_shift_eq α lik hα hlik L₀⟩

assert_no_sorry mdl_partitionFunction_eq_marginal
assert_no_sorry mdl_gibbsState_eq_posterior
assert_no_sorry neg_generalizedEntropy_div_log2_eq_variationalELBO
assert_no_sorry neg_generalizedEntropy_gibbs_div_log2_eq_bayesCodeLength
assert_no_sorry witten_clpw_deficit_eq_posterior_kl_bits
assert_no_sorry pure_state_projection_recovers_twoPart
assert_no_sorry trace_shift_savi_log_evalue_isomorphism
assert_no_sorry mdl_gibbsState_shift_eq
assert_no_sorry finiteVariationalELBO_eq_variationalELBO
assert_no_sorry variational_gibbs_mdl_isomorphism

assert_pure_kernel mdl_partitionFunction_eq_marginal
assert_pure_kernel mdl_gibbsState_eq_posterior
assert_pure_kernel neg_generalizedEntropy_div_log2_eq_variationalELBO
assert_pure_kernel neg_generalizedEntropy_gibbs_div_log2_eq_bayesCodeLength
assert_pure_kernel witten_clpw_deficit_eq_posterior_kl_bits
assert_pure_kernel pure_state_projection_recovers_twoPart
assert_pure_kernel trace_shift_savi_log_evalue_isomorphism
assert_pure_kernel mdl_gibbsState_shift_eq
assert_pure_kernel finiteVariationalELBO_eq_variationalELBO
assert_pure_kernel variational_gibbs_mdl_isomorphism

end

end PhysProof.InformationTheory.VariationalGibbsMDL
