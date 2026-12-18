import PhysProof.Physics.QFT.Constructive.WilsonTransferL2SquareRoot
import PhysProof.Physics.QFT.Constructive.LoopObservableNondegenerate
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Wilson Transfer L2 Strict — `WilsonTransferL2` builds the bounded integral operator `transfer ν hβ` on complex L² of the half-link configurations of the four-dimensional side-four torus. -/

noncomputable section
set_option maxRecDepth 10000

namespace PhysProof.WilsonTransferL2Strict

open MeasureTheory WilsonConfiguration WilsonGibbs WilsonPlaquetteGraph LatticeRectangle
open WilsonLinkReflection WilsonLinkHaar WilsonOSTransferKernel WilsonTransferL2
open scoped ENNReal ComplexConjugate InnerProductSpace

def flipTwoDiag (N : ℕ) (i : Fin N) : ℂ := if i.val < 2 then -1 else 1

theorem star_flipTwoDiag_mul (N : ℕ) (i : Fin N) :
    star (flipTwoDiag N i) * flipTwoDiag N i = 1 := by
  unfold flipTwoDiag
  split_ifs <;> simp

theorem prod_flipTwoDiag {N : ℕ} (hN : 2 ≤ N) : ∏ i, flipTwoDiag N i = 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  have h : ∀ i : Fin n, flipTwoDiag (n + 2) i.succ.succ = 1 := by
    intro i
    simp [flipTwoDiag, Fin.val_succ]
  simp only [h, Finset.prod_const_one, mul_one]
  simp [flipTwoDiag]

theorem flipTwo_mem {N : ℕ} (hN : 2 ≤ N) :
    Matrix.diagonal (flipTwoDiag N) ∈ Matrix.specialUnitaryGroup (Fin N) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    have : (fun i => star (flipTwoDiag N) i * flipTwoDiag N i) = fun _ => (1 : ℂ) := by
      funext i
      exact star_flipTwoDiag_mul N i
    rw [this, Matrix.diagonal_one]
  · rw [Matrix.det_diagonal]
    exact prod_flipTwoDiag hN

def flipTwo {N : ℕ} (hN : 2 ≤ N) : GaugeGroup N := ⟨_, flipTwo_mem hN⟩

theorem re_trace_flipTwo_lt {N : ℕ} (hN : 2 ≤ N) :
    (((flipTwo hN : GaugeGroup N) : Matrix (Fin N) (Fin N) ℂ).trace).re < N := by
  change (Matrix.trace (Matrix.diagonal (flipTwoDiag N))).re < N
  rw [Matrix.trace_diagonal, Complex.re_sum]
  have h0 : (0 : ℕ) < N := by omega
  calc ∑ i, (flipTwoDiag N i).re < ∑ _i : Fin N, (1 : ℝ) := by
        apply Finset.sum_lt_sum
        · intro i _
          unfold flipTwoDiag
          split_ifs <;> norm_num
        · refine ⟨⟨0, h0⟩, Finset.mem_univ _, ?_⟩
          simp [flipTwoDiag]
    _ = N := by simp

theorem one_sub_normalized_flipTwo_pos {N : ℕ} (hN : 2 ≤ N) :
    0 < 1 - (1 / (N : ℝ)) *
      (((flipTwo hN : GaugeGroup N) : Matrix (Fin N) (Fin N) ℂ).trace).re := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h := re_trace_flipTwo_lt hN
  rw [sub_pos, one_div, inv_mul_lt_iff₀ hNpos, mul_one]
  exact h

theorem edgeFactor_update_self {N : ℕ} {E : Type*} [DecidableEq E]
    (U : ConfigSpace N E) (e : E) (b : Bool) (W : GaugeGroup N) :
    edgeFactor (Function.update U e (if b then W else W⁻¹)) (e, b) = W := by
  unfold edgeFactor
  cases b <;> simp

theorem edgeFactor_update_ne {N : ℕ} {E : Type*} [DecidableEq E]
    (U : ConfigSpace N E) (e : E) (V : GaugeGroup N) (eb : E × Bool) (h : eb.1 ≠ e) :
    edgeFactor (Function.update U e V) eb = edgeFactor U eb := by
  unfold edgeFactor
  simp [Function.update_of_ne h]

theorem exists_update_plaqHolonomy {N : ℕ} {E : Type*} [DecidableEq E]
    (U : ConfigSpace N E) (p : Fin 4 → E × Bool) (i₀ : Fin 4)
    (hne : ∀ j, j ≠ i₀ → (p j).1 ≠ (p i₀).1) (h : GaugeGroup N) :
    ∃ V, plaqHolonomy (Function.update U (p i₀).1 V) p = h := by
  have hfac : ∀ (W : GaugeGroup N) (j : Fin 4),
      edgeFactor (Function.update U (p i₀).1 (if (p i₀).2 then W else W⁻¹)) (p j) =
        if j = i₀ then W else edgeFactor U (p j) := by
    intro W j
    by_cases hj : j = i₀
    · subst hj
      rw [ite_eq_left rfl]
      exact edgeFactor_update_self U (p j).1 (p j).2 W
    · rw [ite_eq_right hj]
      exact edgeFactor_update_ne U _ _ (p j) (hne j hj)
  suffices hW : ∃ W : GaugeGroup N,
      plaqHolonomy (Function.update U (p i₀).1 (if (p i₀).2 then W else W⁻¹)) p = h by
    obtain ⟨W, hW⟩ := hW
    exact ⟨_, hW⟩
  set F : Fin 4 → GaugeGroup N := fun j => edgeFactor U (p j) with hF
  simp only [plaqHolonomy, hfac]
  obtain rfl | rfl | rfl | rfl : i₀ = 0 ∨ i₀ = 1 ∨ i₀ = 2 ∨ i₀ = 3 := by
    fin_cases i₀ <;> simp
  · refine ⟨h * (F 1 * F 2 * F 3)⁻¹, ?_⟩
    simp only [hF, show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
      show (3 : Fin 4) ≠ 0 by decide, ite_true, ite_false]
    group
  · refine ⟨(F 0)⁻¹ * h * (F 2 * F 3)⁻¹, ?_⟩
    simp only [hF, show (0 : Fin 4) ≠ 1 by decide, show (2 : Fin 4) ≠ 1 by decide,
      show (3 : Fin 4) ≠ 1 by decide, ite_true, ite_false]
    group
  · refine ⟨(F 0 * F 1)⁻¹ * h * (F 3)⁻¹, ?_⟩
    simp only [hF, show (0 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 2 by decide,
      show (3 : Fin 4) ≠ 2 by decide, ite_true, ite_false]
    group
  · refine ⟨(F 0 * F 1 * F 2)⁻¹ * h, ?_⟩
    simp only [hF, show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide,
      show (2 : Fin 4) ≠ 3 by decide, ite_true, ite_false]
    group

variable {N : ℕ} (ν : Fin 4)

theorem exists_glue_eq (X : HalfConfig N ν) (U : ConfigSpace N (Edge 4 4))
    (hU : ∀ e : InternalEdge ν, U e.1 = internal X e) : ∃ Y, glue ν X Y = U := by
  let Y : HalfConfig N ν := fun h => match h with
    | .inl e => linkReflectConfig ν U e.1
    | .inr p => if p.1 ν = 1 then boundary X p * (U (crossEdge ν p))⁻¹
        else boundary X p * U (crossEdge ν p)
  refine ⟨Y, ?_⟩
  apply (splitConfigEquiv ν).injective
  rw [glue, MeasurableEquiv.apply_symm_apply, splitConfigEquiv_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext p
    change crossingValue ν p (boundary X p) (Y (.inr p)) = U (crossEdge ν p)
    unfold crossingValue
    by_cases hp : p.1 ν = 1
    · simp only [Y, ite_eq_left hp]
      group
    · simp only [Y, ite_eq_right hp]
      group
  · funext e
    exact (hU e).symm
  · funext e
    rfl

theorem glue_surjective (U : ConfigSpace N (Edge 4 4)) : ∃ X Y, glue ν X Y = U := by
  let X : HalfConfig N ν := fun h => match h with
    | .inl e => U e.1
    | .inr _ => 1
  obtain ⟨Y, hY⟩ := exists_glue_eq ν X U (fun e => rfl)
  exact ⟨X, Y, hY⟩

theorem exists_plaq_crossing : ∃ (q : TorusPlaq 4 4) (i₀ : Fin 4),
    (plaqTuple q i₀).1 = ((0 : Site 4 4), ν) ∧
      ∀ j, j ≠ i₀ → (plaqTuple q j).1 ≠ (plaqTuple q i₀).1 := by
  fin_cases ν
  · exact ⟨(0, ⟨(0, 1), by decide⟩), 0, by decide, by decide⟩
  · exact ⟨(0, ⟨(0, 1), by decide⟩), 3, by decide, by decide⟩
  · exact ⟨(0, ⟨(0, 2), by decide⟩), 3, by decide, by decide⟩
  · exact ⟨(0, ⟨(0, 3), by decide⟩), 3, by decide, by decide⟩

theorem plaqTuple_mem_torusPlaquettes {d L : ℕ} [NeZero L] (q : TorusPlaq d L) :
    plaqTuple q ∈ torusPlaquettes d L :=
  (mem_torusPlaquettes _).mpr ⟨q, rfl⟩

theorem wilsonGibbsAction_pos_of_mem {E : Type*} (P : Finset (Fin 4 → E × Bool))
    (U : ConfigSpace N E) (t : Fin 4 → E × Bool) (ht : t ∈ P)
    (hpos : 0 < plaqAction (N := N) t U) : 0 < wilsonGibbsAction P U := by
  rw [wilsonGibbsAction_eq_sum_plaqAction]
  exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun t' _ => plaqAction_nonneg t' U) ht)

theorem crossing_zero : Crossing ν (((0 : Site 4 4), ν) : Edge 4 4) :=
  ⟨rfl, Or.inl rfl⟩

theorem exists_glue_action_pos_right (hN : 2 ≤ N) (X : HalfConfig N ν) :
    ∃ Y, 0 < wilsonGibbsAction (torusPlaquettes 4 4) (glue ν X Y) := by
  obtain ⟨q, i₀, hc, hne⟩ := exists_plaq_crossing ν
  obtain ⟨V, hV⟩ := exists_update_plaqHolonomy (glue ν X 1) (plaqTuple q) i₀ hne (flipTwo hN)
  have hcross : Crossing ν (plaqTuple q i₀).1 := hc ▸ crossing_zero ν
  have hint : ∀ e : InternalEdge ν,
      Function.update (glue ν X 1) (plaqTuple q i₀).1 V e.1 = internal X e := by
    intro e
    have hne' : e.1 ≠ (plaqTuple q i₀).1 := fun h =>
      crossing_not_internal ν _ hcross (h ▸ e.2)
    rw [Function.update_of_ne hne']
    exact glue_internal ν X 1 e
  obtain ⟨Y, hY⟩ := exists_glue_eq ν X _ hint
  refine ⟨Y, ?_⟩
  rw [hY]
  refine wilsonGibbsAction_pos_of_mem _ _ _ (plaqTuple_mem_torusPlaquettes q) ?_
  unfold plaqAction plaqObservable
  rw [hV]
  exact one_sub_normalized_flipTwo_pos hN

theorem exists_glue_action_pos (hN : 2 ≤ N) :
    ∃ X Y : HalfConfig N ν, 0 < wilsonGibbsAction (torusPlaquettes 4 4) (glue ν X Y) := by
  obtain ⟨Y, hY⟩ := exists_glue_action_pos_right ν hN 1
  exact ⟨1, Y, hY⟩

theorem exists_glue_action_zero (hN : 0 < N) :
    ∃ X Y : HalfConfig N ν, wilsonGibbsAction (torusPlaquettes 4 4) (glue ν X Y) = 0 := by
  obtain ⟨X, Y, hXY⟩ := glue_surjective (N := N) ν 1
  refine ⟨X, Y, ?_⟩
  rw [hXY, wilsonGibbsAction_eq_sum_plaqAction]
  refine Finset.sum_eq_zero fun t _ => ?_
  unfold plaqAction
  rw [plaqObservable_one hN, sub_self]

theorem kernel_lt_one {β : ℝ} (hβ : 0 < β) {X Y : HalfConfig N ν}
    (hS : 0 < wilsonGibbsAction (torusPlaquettes 4 4) (glue ν X Y)) :
    kernel ν β X Y < 1 := by
  unfold kernel
  rw [Real.exp_lt_one_iff]
  have := mul_pos hβ hS
  linarith

instance halfMeasure_isOpenPosMeasure : (halfMeasure N ν).IsOpenPosMeasure := by
  unfold halfMeasure
  infer_instance

theorem integrable_kernel_prod (β : ℝ) (hβ : 0 ≤ β) :
    Integrable (fun p : HalfConfig N ν × HalfConfig N ν => kernel ν β p.1 p.2)
      ((halfMeasure N ν).prod (halfMeasure N ν)) :=
  Integrable.mono' (integrable_const (1 : ℝ)) (continuous_kernel ν β).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_of_pos (kernel_pos ν β p.1 p.2)]
      exact kernel_le_one ν hβ p.1 p.2)

theorem integral_kernel_lt_one {β : ℝ} (hβ : 0 < β) (hN : 2 ≤ N) :
    ∫ p, kernel ν β p.1 p.2 ∂(halfMeasure N ν).prod (halfMeasure N ν) < 1 := by
  obtain ⟨X₀, Y₀, hS⟩ := exists_glue_action_pos ν hN
  set μ := (halfMeasure N ν).prod (halfMeasure N ν)
  have hint := integrable_kernel_prod (N := N) ν β hβ.le
  have hpos : 0 < ∫ p, (1 - kernel ν β p.1 p.2) ∂μ := by
    refine LatticeRectangle.integral_pos_of_continuous_nonneg μ
      (fun p => 1 - kernel ν β p.1 p.2) (continuous_const.sub (continuous_kernel ν β))
      (fun p => sub_nonneg.mpr (kernel_le_one ν hβ.le p.1 p.2))
      ((integrable_const (1 : ℝ)).sub hint) (X₀, Y₀) ?_
    exact sub_pos.mpr (kernel_lt_one ν hβ hS)
  rw [integral_sub (integrable_const _) hint, integral_const] at hpos
  simp only [probReal_univ, smul_eq_mul, one_mul] at hpos
  linarith

theorem inner_unitState_transfer_unitState {β : ℝ} (hβ : 0 ≤ β) :
    ⟪unitState (N := N) ν, transfer ν hβ (unitState ν)⟫_ℂ =
      ((∫ p, kernel ν β p.1 p.2 ∂(halfMeasure N ν).prod (halfMeasure N ν) : ℝ) : ℂ) := by
  rw [inner_transfer_eq_integral, ← integral_complex_ofReal]
  apply integral_congr_ae
  have hu : (unitState (N := N) ν : HalfConfig N ν → ℂ) =ᵐ[halfMeasure N ν] fun _ => 1 :=
    Lp.coeFn_const (μ := halfMeasure N ν) (p := 2) (c := (1 : ℂ))
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp hu,
    Measure.quasiMeasurePreserving_snd.ae_eq_comp hu] with p h1 h2
  simp only [Function.comp_apply] at h1 h2
  rw [h1, h2]
  simp

theorem re_inner_unitState_transfer_lt_one {β : ℝ} (hβ : 0 < β) (hN : 2 ≤ N) :
    (⟪unitState (N := N) ν, transfer ν hβ.le (unitState ν)⟫_ℂ).re < 1 := by
  rw [inner_unitState_transfer_unitState, Complex.ofReal_re]
  exact integral_kernel_lt_one ν hβ hN

theorem transfer_ne_vacuumProj {β : ℝ} (hβ : 0 < β) (hN : 2 ≤ N) :
    transfer (N := N) ν hβ.le ≠ vacuumProj ν := by
  intro h
  have hlt := re_inner_unitState_transfer_lt_one ν hβ hN
  rw [h, vacuumProj_unitState, inner_self_eq_norm_sq_to_K, norm_unitState] at hlt
  norm_num at hlt

def rowSq (β : ℝ) (X : HalfConfig N ν) : ℝ :=
  ∫ Y, kernel ν β X Y ^ 2 ∂halfMeasure N ν

theorem norm_row_sq {β : ℝ} (hβ : 0 ≤ β) (X : HalfConfig N ν) :
    ‖row ν hβ X‖ ^ 2 = rowSq ν β X := by
  have h : ⟪row ν hβ X, row ν hβ X⟫_ℂ = ((rowSq ν β X : ℝ) : ℂ) := by
    rw [L2.inner_def, rowSq, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [(row_memLp ν hβ X).coeFn_toLp] with Y hY
    change row ν hβ X Y = (kernel ν β X Y : ℂ) at hY
    rw [hY, RCLike.inner_apply']
    simp only [Complex.conj_ofReal]
    push_cast
    ring
  rw [@norm_sq_eq_re_inner ℂ, h]
  simp

theorem sq_kernel_le_one {β : ℝ} (hβ : 0 ≤ β) (X Y : HalfConfig N ν) :
    kernel ν β X Y ^ 2 ≤ 1 :=
  pow_le_one₀ (kernel_pos ν β X Y).le (kernel_le_one ν hβ X Y)

theorem continuous_rowSq {β : ℝ} (hβ : 0 ≤ β) : Continuous (rowSq (N := N) ν β) := by
  unfold rowSq
  apply continuous_of_dominated (bound := fun _ => (1 : ℝ))
  · intro X
    exact (((continuous_kernel ν β).comp
      (continuous_const.prodMk continuous_id)).pow 2).aestronglyMeasurable
  · intro X
    exact Filter.Eventually.of_forall fun Y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact sq_kernel_le_one ν hβ X Y
  · exact integrable_const 1
  · exact Filter.Eventually.of_forall fun Y =>
      ((continuous_kernel ν β).comp (continuous_id.prodMk continuous_const)).pow 2

theorem integrable_sq_kernel_row {β : ℝ} (hβ : 0 ≤ β) (X : HalfConfig N ν) :
    Integrable (fun Y => kernel ν β X Y ^ 2) (halfMeasure N ν) :=
  Integrable.mono' (integrable_const (1 : ℝ))
    (((continuous_kernel ν β).comp
      (continuous_const.prodMk continuous_id)).pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun Y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact sq_kernel_le_one ν hβ X Y)

theorem rowSq_lt_one {β : ℝ} (hβ : 0 < β) (hN : 2 ≤ N) (X : HalfConfig N ν) :
    rowSq ν β X < 1 := by
  obtain ⟨Y₀, hS⟩ := exists_glue_action_pos_right ν hN X
  have hint := integrable_sq_kernel_row ν hβ.le X
  have hpos : 0 < ∫ Y, (1 - kernel ν β X Y ^ 2) ∂halfMeasure N ν := by
    refine LatticeRectangle.integral_pos_of_continuous_nonneg (halfMeasure N ν)
      (fun Y => 1 - kernel ν β X Y ^ 2)
      (continuous_const.sub (((continuous_kernel ν β).comp
        (continuous_const.prodMk continuous_id)).pow 2))
      (fun Y => sub_nonneg.mpr (sq_kernel_le_one ν hβ.le X Y))
      ((integrable_const (1 : ℝ)).sub hint) Y₀ ?_
    exact sub_pos.mpr (pow_lt_one₀ (kernel_pos ν β X Y₀).le (kernel_lt_one ν hβ hS)
      two_ne_zero)
  rw [integral_sub (integrable_const _) hint, integral_const] at hpos
  simp only [probReal_univ, smul_eq_mul, one_mul] at hpos
  unfold rowSq
  linarith

theorem norm_transfer_le_sqrt_rowSq {β : ℝ} (hβ : 0 ≤ β) (X₀ : HalfConfig N ν)
    (hX₀ : ∀ X : HalfConfig N ν, rowSq ν β X ≤ rowSq ν β X₀) :
    ‖transfer (N := N) ν hβ‖ ≤ Real.sqrt (rowSq ν β X₀) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro f
  have hb : ∀ᵐ X ∂halfMeasure N ν,
      ‖transfer ν hβ f X‖ ≤ Real.sqrt (rowSq ν β X₀) * ‖f‖ := by
    filter_upwards [transfer_coeFn ν hβ f] with X hX
    rw [hX]
    unfold applyFn
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [← Real.sqrt_sq (norm_nonneg (row ν hβ X)), norm_row_sq]
    exact Real.sqrt_le_sqrt (hX₀ X)
  simpa [measureUnivNNReal] using
    Lp.norm_le_of_ae_bound (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg f)) hb

theorem norm_transfer_lt_one {β : ℝ} (hβ : 0 < β) (hN : 2 ≤ N) :
    ‖transfer (N := N) ν hβ.le‖ < 1 := by
  obtain ⟨X₀, -, hX₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (continuous_rowSq (N := N) ν hβ.le).continuousOn
  refine (norm_transfer_le_sqrt_rowSq ν hβ.le X₀ fun X => hX₀ (Set.mem_univ X)).trans_lt ?_
  rw [Real.sqrt_lt' one_pos, one_pow]
  exact rowSq_lt_one ν hβ hN X₀

theorem kernel_row_const_of_fluctuationTransfer_eq_zero {β : ℝ} (hβ : 0 ≤ β)
    (h0 : fluctuationTransfer (N := N) ν hβ = 0) (X Y Y' : HalfConfig N ν) :
    kernel ν β X Y = kernel ν β X Y' := by
  set r : State N ν := row ν hβ X with hr_def
  set g : State N ν := fluctuationProj ν r with hg_def
  have hTg : transfer ν hβ g = 0 :=
    (fluctuationTransfer_apply_eq_zero_iff_transfer_fluctuationProj_eq_zero ν hβ r).1
      (by rw [h0]; rfl)
  have hae : applyFn ν hβ g =ᵐ[halfMeasure N ν] fun _ => (0 : ℂ) := by
    have hz : ((transfer ν hβ g : State N ν) : HalfConfig N ν → ℂ) =ᵐ[halfMeasure N ν] 0 := by
      rw [hTg]
      exact Lp.coeFn_zero ℂ 2 (halfMeasure N ν)
    exact (transfer_coeFn ν hβ g).symm.trans hz
  have hcont : applyFn ν hβ g = fun _ => (0 : ℂ) :=
    (Continuous.ae_eq_iff_eq (halfMeasure N ν) (continuous_applyFn ν hβ g)
      continuous_const).1 hae
  have hX : ⟪r, g⟫_ℂ = 0 := congrFun hcont X
  have hr : ⟪r, g⟫_ℂ = (‖g‖ : ℂ) ^ 2 := by
    conv_lhs => rw [← vacuumProj_apply_add_fluctuationProj_apply ν r]
    rw [inner_add_left, inner_vacuumProj_fluctuationProj, zero_add,
      inner_self_eq_norm_sq_to_K]
    rfl
  have hg : g = 0 := by
    rw [hr] at hX
    have hn : ‖g‖ = 0 := by exact_mod_cast pow_eq_zero_iff (two_ne_zero) |>.1 hX
    exact norm_eq_zero.1 hn
  set c : ℂ := ⟪unitState ν, r⟫_ℂ with hc
  have hrP : r = c • unitState ν := by
    have h := vacuumProj_apply_add_fluctuationProj_apply ν r
    rw [← hg_def, hg, add_zero, vacuumProj_apply] at h
    exact h.symm
  have hcoe : ((r : State N ν) : HalfConfig N ν → ℂ) =
      ((c • unitState ν : State N ν) : HalfConfig N ν → ℂ) := by rw [hrP]
  have hae2 : (fun Y => (kernel ν β X Y : ℂ)) =ᵐ[halfMeasure N ν] fun _ => c := by
    filter_upwards [(row_memLp ν hβ X).coeFn_toLp, Lp.coeFn_smul c (unitState (N := N) ν),
      Lp.coeFn_const (μ := halfMeasure N ν) (p := 2) (c := (1 : ℂ))] with Z hZ hs hu
    change row ν hβ X Z = (kernel ν β X Z : ℂ) at hZ
    change unitState (N := N) ν Z = 1 at hu
    rw [← hZ, ← hr_def, congrFun hcoe Z, hs, Pi.smul_apply, hu, smul_eq_mul, mul_one]
  have hall := (Continuous.ae_eq_iff_eq (halfMeasure N ν)
    (Complex.continuous_ofReal.comp ((continuous_kernel ν β).comp
      (continuous_const.prodMk continuous_id))) continuous_const).1 hae2
  have h1 := congrFun hall Y
  have h2 := congrFun hall Y'
  simp only [Function.comp_apply, id] at h1 h2
  exact Complex.ofReal_injective (h1.trans h2.symm)

theorem fluctuationTransfer_ne_zero {β : ℝ} (hβ : 0 < β) (hN : 2 ≤ N) :
    fluctuationTransfer (N := N) ν hβ.le ≠ 0 := by
  intro h0
  obtain ⟨X₁, Y₁, hS0⟩ := exists_glue_action_zero (N := N) ν (by omega)
  obtain ⟨Y, hS⟩ := exists_glue_action_pos_right ν hN X₁
  have h1 : kernel ν β X₁ Y₁ = 1 := by
    unfold kernel
    rw [hS0, mul_zero, Real.exp_zero]
  have h2 := kernel_lt_one ν hβ hS
  have h3 := kernel_row_const_of_fluctuationTransfer_eq_zero ν hβ.le h0 X₁ Y₁ Y
  linarith

theorem transfer_ne_smul_vacuumProj {β : ℝ} (hβ : 0 < β) (hN : 2 ≤ N) (c : ℂ) :
    transfer (N := N) ν hβ.le ≠ c • vacuumProj ν := by
  intro h
  apply fluctuationTransfer_ne_zero ν hβ hN
  unfold fluctuationTransfer
  rw [h, mul_smul_comm, smul_mul_assoc, fluctuationProj_mul_vacuumProj, zero_mul, smul_zero]

theorem smul_transfer_ne_vacuumProj {β : ℝ} (hβ : 0 < β) (hN : 2 ≤ N) (c : ℂ) :
    c • transfer (N := N) ν hβ.le ≠ vacuumProj ν := by
  intro h
  by_cases hc : c = 0
  · subst hc
    have h1 := congrArg (fun A : State N ν →L[ℂ] State N ν => A (unitState ν)) h
    simp only [zero_smul, zero_apply, vacuumProj_unitState] at h1
    have hn := norm_unitState (N := N) ν
    rw [← h1, norm_zero] at hn
    exact zero_ne_one hn
  · apply transfer_ne_smul_vacuumProj ν hβ hN c⁻¹
    rw [← h, smul_smul, inv_mul_cancel₀ hc, one_smul]

def kernelMean (β : ℝ) : ℝ :=
  ∫ p, kernel ν β p.1 p.2 ∂(halfMeasure N ν).prod (halfMeasure N ν)

theorem kernelMean_pos {β : ℝ} (hβ : 0 ≤ β) : 0 < kernelMean (N := N) ν β := by
  unfold kernelMean
  set μ := (halfMeasure N ν).prod (halfMeasure N ν)
  refine LatticeRectangle.integral_pos_of_continuous_nonneg μ
    (fun p => kernel ν β p.1 p.2) (continuous_kernel ν β)
    (fun p => (kernel_pos ν β p.1 p.2).le) (integrable_kernel_prod (N := N) ν β hβ)
    ((1 : HalfConfig N ν), (1 : HalfConfig N ν)) ?_
  exact kernel_pos ν β _ _

def meanNormalized {β : ℝ} (hβ : 0 ≤ β) : State N ν →L[ℂ] State N ν :=
  ((kernelMean (N := N) ν β : ℂ))⁻¹ • transfer ν hβ

theorem inner_unitState_meanNormalized {β : ℝ} (hβ : 0 ≤ β) :
    ⟪unitState (N := N) ν, meanNormalized ν hβ (unitState ν)⟫_ℂ = 1 := by
  have hZ : ((kernelMean (N := N) ν β : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (kernelMean_pos ν hβ).ne'
  unfold meanNormalized
  rw [smul_apply, inner_smul_right, inner_unitState_transfer_unitState]
  exact inv_mul_cancel₀ hZ

theorem one_le_norm_meanNormalized {β : ℝ} (hβ : 0 ≤ β) :
    1 ≤ ‖meanNormalized (N := N) ν hβ‖ := by
  set A := meanNormalized (N := N) ν hβ
  have h := inner_unitState_meanNormalized (N := N) ν hβ
  calc (1 : ℝ) = ‖⟪unitState (N := N) ν, A (unitState ν)⟫_ℂ‖ := by rw [h, norm_one]
    _ ≤ ‖unitState (N := N) ν‖ * ‖A (unitState ν)‖ := norm_inner_le_norm _ _
    _ ≤ ‖unitState (N := N) ν‖ * (‖A‖ * ‖unitState (N := N) ν‖) :=
        mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
    _ = ‖A‖ := by rw [norm_unitState]; ring

theorem re_inner_unitState_transfer_zero :
    (⟪unitState (N := N) ν, transfer ν (le_refl (0 : ℝ)) (unitState ν)⟫_ℂ).re = 1 := by
  change (⟪unitState (N := N) ν, vacuumProj ν (unitState ν)⟫_ℂ).re = 1
  rw [vacuumProj_unitState, inner_self_eq_norm_sq_to_K, norm_unitState]
  norm_num

theorem wilsonGibbsAction_N_one {E : Type*} (P : Finset (Fin 4 → E × Bool))
    (U : ConfigSpace 1 E) : wilsonGibbsAction P U = 0 := by
  have hU : U = 1 := funext fun e => PhysProof.WilsonFiniteTorusSign.su1_eq_one (U e)
  rw [hU, wilsonGibbsAction_eq_sum_plaqAction]
  refine Finset.sum_eq_zero fun t _ => ?_
  unfold plaqAction
  rw [plaqObservable_one (by norm_num), sub_self]

theorem kernel_N_one (β : ℝ) (X Y : HalfConfig 1 ν) : kernel ν β X Y = 1 := by
  unfold kernel
  rw [wilsonGibbsAction_N_one, mul_zero, Real.exp_zero]

theorem transfer_eq_vacuumProj_of_N_eq_one {β : ℝ} (hβ : 0 ≤ β) :
    transfer (N := 1) ν hβ = vacuumProj ν := by
  unfold vacuumProj
  ext1 f
  apply Lp.ext
  filter_upwards [transfer_coeFn ν hβ f, transfer_coeFn ν (le_refl (0 : ℝ)) f] with X h1 h2
  rw [h1, h2, applyFn_eq_integral, applyFn_eq_integral]
  simp only [kernel_N_one]

theorem wilsonGibbsAction_N_zero {E : Type*} (P : Finset (Fin 4 → E × Bool))
    (U : ConfigSpace 0 E) : wilsonGibbsAction P U = P.card := by
  rw [wilsonGibbsAction_eq_sum_plaqAction]
  simp [plaqAction_N_zero]

theorem transfer_N_zero_eq_smul {β : ℝ} (hβ : 0 ≤ β) :
    transfer (N := 0) ν hβ =
      ((Real.exp (-β * (torusPlaquettes 4 4).card) : ℝ) : ℂ) • vacuumProj ν := by
  unfold vacuumProj
  ext1 f
  rw [smul_apply]
  apply Lp.ext
  filter_upwards [transfer_coeFn ν hβ f, transfer_coeFn ν (le_refl (0 : ℝ)) f,
    Lp.coeFn_smul (((Real.exp (-β * (torusPlaquettes 4 4).card) : ℝ) : ℂ))
      (transfer ν (le_refl (0 : ℝ)) f)] with X h1 h2 h3
  rw [h1, h3, Pi.smul_apply, h2, applyFn_eq_integral, applyFn_eq_integral, smul_eq_mul,
    ← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun Y => by
    simp only [kernel, wilsonGibbsAction_N_zero, neg_zero, zero_mul, Real.exp_zero,
      Complex.ofReal_one, one_mul]

theorem fluctuationTransfer_N_zero {β : ℝ} (hβ : 0 ≤ β) :
    fluctuationTransfer (N := 0) ν hβ = 0 := by
  unfold fluctuationTransfer
  rw [transfer_N_zero_eq_smul, mul_smul_comm, smul_mul_assoc, fluctuationProj_mul_vacuumProj,
    zero_mul, smul_zero]

theorem card_torusPlaquettes_four_pos : 0 < (torusPlaquettes 4 4).card := by
  rw [card_torusPlaquettes_eq]
  exact Nat.mul_pos (by norm_num) (Nat.choose_pos (by norm_num))

theorem exp_neg_card_lt_one {β : ℝ} (hβ : 0 < β) :
    Real.exp (-β * (torusPlaquettes 4 4).card) < 1 := by
  rw [Real.exp_lt_one_iff]
  have hc : (0 : ℝ) < (torusPlaquettes 4 4).card := by
    exact_mod_cast card_torusPlaquettes_four_pos
  have := mul_pos hβ hc
  linarith

theorem re_inner_unitState_transfer_N_zero_lt_one {β : ℝ} (hβ : 0 < β) :
    (⟪unitState (N := 0) ν, transfer ν hβ.le (unitState ν)⟫_ℂ).re < 1 := by
  have hlt := exp_neg_card_lt_one hβ
  set c : ℝ := Real.exp (-β * (torusPlaquettes 4 4).card) with hc
  rw [transfer_N_zero_eq_smul, ← hc, smul_apply, vacuumProj_unitState, inner_smul_right,
    inner_self_eq_norm_sq_to_K, norm_unitState]
  simpa using hlt

theorem transfer_N_zero_ne_vacuumProj {β : ℝ} (hβ : 0 < β) :
    transfer (N := 0) ν hβ.le ≠ vacuumProj ν := by
  intro h
  have hlt := re_inner_unitState_transfer_N_zero_lt_one ν hβ
  rw [h, vacuumProj_unitState, inner_self_eq_norm_sq_to_K, norm_unitState] at hlt
  norm_num at hlt

theorem norm_transfer_N_zero_lt_one {β : ℝ} (hβ : 0 < β) :
    ‖transfer (N := 0) ν hβ.le‖ < 1 := by
  rw [transfer_N_zero_eq_smul, norm_smul, vacuumProj, norm_transfer_zero, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact exp_neg_card_lt_one hβ

example : (⟪unitState (N := 2) (0 : Fin 4),
    transfer (0 : Fin 4) (show (0 : ℝ) ≤ 1 by norm_num) (unitState _)⟫_ℂ).re < 1 :=
  re_inner_unitState_transfer_lt_one (0 : Fin 4) one_pos le_rfl

example : ‖transfer (N := 2) (0 : Fin 4) (show (0 : ℝ) ≤ 1 by norm_num)‖ < 1 :=
  norm_transfer_lt_one (0 : Fin 4) one_pos le_rfl

example : transfer (N := 3) (3 : Fin 4) (show (0 : ℝ) ≤ 1 / 2 by norm_num) ≠
    vacuumProj (3 : Fin 4) :=
  transfer_ne_vacuumProj (3 : Fin 4) (by norm_num) (by norm_num)

example : fluctuationTransfer (N := 3) (1 : Fin 4) (show (0 : ℝ) ≤ 1 / 2 by norm_num) ≠ 0 :=
  fluctuationTransfer_ne_zero (1 : Fin 4) (by norm_num) (by norm_num)

example : ¬ (⟪unitState (N := 2) (0 : Fin 4),
    transfer (0 : Fin 4) (le_refl (0 : ℝ)) (unitState _)⟫_ℂ).re < 1 := by
  rw [re_inner_unitState_transfer_zero]
  exact lt_irrefl 1

example : ¬ ‖transfer (N := 2) (0 : Fin 4) (le_refl (0 : ℝ))‖ < 1 := by
  rw [norm_transfer_zero]
  exact lt_irrefl 1

example : ¬ transfer (N := 1) (0 : Fin 4) (show (0 : ℝ) ≤ 1 by norm_num) ≠
    vacuumProj (0 : Fin 4) :=
  not_not.mpr (transfer_eq_vacuumProj_of_N_eq_one (0 : Fin 4) _)

example : ¬ fluctuationTransfer (N := 0) (0 : Fin 4) (show (0 : ℝ) ≤ 1 by norm_num) ≠ 0 :=
  not_not.mpr (fluctuationTransfer_N_zero (0 : Fin 4) _)

example (c : ℂ) : c • transfer (N := 2) (2 : Fin 4) (show (0 : ℝ) ≤ 1 by norm_num) ≠
    vacuumProj (2 : Fin 4) :=
  smul_transfer_ne_vacuumProj (2 : Fin 4) one_pos le_rfl c

example : ¬ ∀ c : ℂ, transfer (N := 0) (0 : Fin 4) (show (0 : ℝ) ≤ 1 by norm_num) ≠
    c • vacuumProj (0 : Fin 4) :=
  fun h => h _ (transfer_N_zero_eq_smul (0 : Fin 4) _)

example : ¬ ‖meanNormalized (N := 2) (0 : Fin 4) (show (0 : ℝ) ≤ 1 by norm_num)‖ < 1 :=
  not_lt.mpr (one_le_norm_meanNormalized (0 : Fin 4) _)

example : ¬ (⟪unitState (N := 2) (0 : Fin 4),
    meanNormalized (0 : Fin 4) (show (0 : ℝ) ≤ 1 by norm_num) (unitState _)⟫_ℂ).re < 1 := by
  rw [inner_unitState_meanNormalized]
  simp

assert_no_sorry exists_glue_action_pos
assert_no_sorry re_inner_unitState_transfer_lt_one
assert_no_sorry transfer_ne_vacuumProj
assert_no_sorry norm_transfer_lt_one
assert_no_sorry fluctuationTransfer_ne_zero
assert_no_sorry transfer_ne_smul_vacuumProj
assert_no_sorry smul_transfer_ne_vacuumProj
assert_no_sorry inner_unitState_meanNormalized
assert_no_sorry one_le_norm_meanNormalized

assert_pure_kernel flipTwo
assert_pure_kernel re_trace_flipTwo_lt
assert_pure_kernel exists_update_plaqHolonomy
assert_pure_kernel exists_glue_eq
assert_pure_kernel glue_surjective
assert_pure_kernel exists_glue_action_pos_right
assert_pure_kernel exists_glue_action_pos
assert_pure_kernel exists_glue_action_zero
assert_pure_kernel kernel_lt_one
assert_pure_kernel integral_kernel_lt_one
assert_pure_kernel inner_unitState_transfer_unitState
assert_pure_kernel re_inner_unitState_transfer_lt_one
assert_pure_kernel transfer_ne_vacuumProj
assert_pure_kernel norm_row_sq
assert_pure_kernel continuous_rowSq
assert_pure_kernel rowSq_lt_one
assert_pure_kernel norm_transfer_le_sqrt_rowSq
assert_pure_kernel norm_transfer_lt_one
assert_pure_kernel kernel_row_const_of_fluctuationTransfer_eq_zero
assert_pure_kernel fluctuationTransfer_ne_zero
assert_pure_kernel re_inner_unitState_transfer_zero
assert_pure_kernel transfer_ne_smul_vacuumProj
assert_pure_kernel smul_transfer_ne_vacuumProj
assert_pure_kernel kernelMean_pos
assert_pure_kernel inner_unitState_meanNormalized
assert_pure_kernel one_le_norm_meanNormalized
assert_pure_kernel wilsonGibbsAction_N_one
assert_pure_kernel transfer_eq_vacuumProj_of_N_eq_one
assert_pure_kernel transfer_N_zero_eq_smul
assert_pure_kernel fluctuationTransfer_N_zero
assert_pure_kernel re_inner_unitState_transfer_N_zero_lt_one
assert_pure_kernel transfer_N_zero_ne_vacuumProj
assert_pure_kernel norm_transfer_N_zero_lt_one

end PhysProof.WilsonTransferL2Strict
