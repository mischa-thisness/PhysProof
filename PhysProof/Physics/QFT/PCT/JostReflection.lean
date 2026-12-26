import PhysProof.Physics.QFT.PCT.FieldCorrelations

/-! Reflection of Vacuum Expectation Values — A quarter-turn complex boost and locality at spacelike points show that each correlation equals its reflected and reversed counterpart. -/

noncomputable section
open scoped SchwartzMap ComplexConjugate InnerProductSpace
open Set Filter Topology MeasureTheory

namespace PhysProof.PCT
open Gap OSSchwartz Sys
open GNS hiding Pt

theorem lorentz_diagonal {A : SL2C} {a d : ℂ} (hA : A.val = !![a, 0; 0, d]) :
    sl2cToLorentzMatrix A =
      !![(Complex.normSq a + Complex.normSq d) / 2, 0, 0,
          (Complex.normSq a - Complex.normSq d) / 2;
        0, (a * (starRingEnd ℂ) d).re, (a * (starRingEnd ℂ) d).im, 0;
        0, -(a * (starRingEnd ℂ) d).im, (a * (starRingEnd ℂ) d).re, 0;
        (Complex.normSq a - Complex.normSq d) / 2, 0, 0,
          (Complex.normSq a + Complex.normSq d) / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2cToLorentzMatrix, fromHermitian2, sl2cAct, toHermitian2, hA, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.conjTranspose_apply, Complex.normSq_apply, Fin.ext_iff] <;>
    ring

theorem mat_boost (t : ℝ) : mat (zBoost t) =
    !![Real.cosh t, 0, 0, Real.sinh t; 0, 1, 0, 0; 0, 0, 1, 0;
      Real.sinh t, 0, 0, Real.cosh t] := by
  have h1 : Real.exp (t / 2) * Real.exp (t / 2) = Real.exp t := by
    rw [← Real.exp_add, add_halves]
  have h2 : Real.exp (-(t / 2)) * Real.exp (-(t / 2)) = Real.exp (-t) := by
    rw [← Real.exp_add, ← neg_add, add_halves]
  have h3 : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  refine (lorentz_diagonal (zBoost_val t)).trans ?_
  simp only [Complex.normSq_ofReal, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Complex.ofReal_re, Complex.ofReal_im, h1, h2, h3, neg_zero, Real.cosh_eq, Real.sinh_eq]

theorem mat_rot : mat (zRotation Real.pi) =
    !![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, -1, 0; 0, 0, 0, 1] := by
  refine (lorentz_diagonal zRot_pi).trans ?_
  norm_num [Complex.normSq_neg, Complex.normSq_I]

theorem open_iff {v : Pt} : v ∈ openCone ↔ 0 < v 0 ∧ v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 < v 0 ^ 2 := by
  rw [← sp_sq]
  refine and_congr_right fun _ => ?_
  rw [lorentz_self, sub_neg]

theorem closed_iff {v : Pt} :
    v ∈ forwardLightCone ↔ 0 ≤ v 0 ∧ v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 ≤ v 0 ^ 2 := by
  rw [← sp_sq]
  refine and_congr_right fun _ => ?_
  rw [lorentz_self, sub_nonpos]

theorem cone_boost (t : ℝ) : ConePreserving (mat (zBoost t)) := by
  have hc := Real.cosh_sq_sub_sinh_sq t
  have hp := Real.cosh_pos t
  have hs : |Real.sinh t| < Real.cosh t := abs_lt_of_sq_lt_sq (by linarith) hp.le
  have hs' := abs_lt.mp hs
  refine ⟨fun p h => ?_, fun p h => ?_⟩
  · obtain ⟨h0, h1⟩ := open_iff.mp h
    refine open_iff.mpr ?_
    simp only [mat_boost, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val]
    have h3 := abs_lt.mp (abs_lt_of_sq_lt_sq (show p 3 ^ 2 < p 0 ^ 2 by nlinarith) h0.le)
    constructor
    · nlinarith [mul_pos (sub_pos.mpr hs'.2) (neg_lt_iff_pos_add.mp h3.1),
        mul_pos (neg_lt_iff_pos_add.mp hs'.1) (sub_pos.mpr h3.2)]
    · nlinarith
  · obtain ⟨h0, h1⟩ := closed_iff.mp h
    refine closed_iff.mpr ?_
    simp only [mat_boost, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val]
    have h3 := abs_le.mp (abs_le_of_sq_le_sq (show p 3 ^ 2 ≤ p 0 ^ 2 by nlinarith) h0)
    constructor
    · nlinarith [mul_nonneg (sub_pos.mpr hs'.2).le (neg_le_iff_add_nonneg.mp h3.1),
        mul_nonneg (neg_lt_iff_pos_add.mp hs'.1).le (sub_nonneg.mpr h3.2)]
    · nlinarith

theorem cone_rot : ConePreserving (mat (zRotation Real.pi)) := by
  refine ⟨fun p h => ?_, fun p h => ?_⟩
  · have h := open_iff.mp h
    refine open_iff.mpr ?_
    simpa [mat_rot, Fin.sum_univ_four] using h
  · have h := closed_iff.mp h
    refine closed_iff.mpr ?_
    simpa [mat_rot, Fin.sum_univ_four] using h

def bst (s : ℂ) {n : ℕ} (z : Fin n → CPt) : Fin n → CPt := fun i =>
  ![Complex.cosh s * z i 0 + Complex.sinh s * z i 3, z i 1, z i 2,
    Complex.sinh s * z i 0 + Complex.cosh s * z i 3]

theorem bst_real (t : ℝ) {n : ℕ} (z : Fin n → CPt) : bst t z = move (mat (zBoost t)) z := by
  funext i μ
  simp only [move, mat_boost, Fin.sum_univ_four]
  fin_cases μ <;> simp [bst]

theorem bst_zero {n : ℕ} (z : Fin n → CPt) : bst 0 z = z := by
  funext i μ
  fin_cases μ <;> simp [bst]

theorem bst_diff_left {n : ℕ} (w : Fin n → CPt) : Differentiable ℂ fun s : ℂ => bst s w := by
  refine differentiable_pi.mpr fun i => differentiable_pi.mpr fun μ => ?_
  fin_cases μ <;> simp only [bst, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
    fun_prop

theorem bst_diff_right {n : ℕ} (s : ℂ) : Differentiable ℂ fun w : Fin n → CPt => bst s w := by
  refine differentiable_pi.mpr fun i => differentiable_pi.mpr fun μ => ?_
  fin_cases μ <;> simp only [bst, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
    fun_prop

def wedge (σ : ℝ) (n : ℕ) : Set (Fin n → Pt) :=
  {x | ∀ i j, i < j → |x j 0 - x i 0| < σ * (x j 3 - x i 3)}

theorem isOpen_wedge (σ : ℝ) (n : ℕ) : IsOpen (wedge σ n) := by
  have h : wedge σ n = ⋂ i, ⋂ j, ⋂ (_ : i < j),
      {x : Fin n → Pt | |x j 0 - x i 0| < σ * (x j 3 - x i 3)} := by
    ext x
    simp only [mem_iInter]
    rfl
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_lt (by fun_prop) (by fun_prop)

abbrev quarter (σ : ℝ) : ℂ := (σ * (Real.pi / 2) : ℝ) * Complex.I

theorem bst_mem {n : ℕ} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {x : Fin n → Pt} (hx : x ∈ wedge σ n) {ε τ : ℝ}
    (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (hε : 0 < ε ∨ τ = 1) :
    bst ((τ : ℂ) * quarter σ) (cplx x (ε • ladder n)) ∈ orderedTube n := by
  have hτ : (τ : ℂ) * quarter σ = ((σ * (τ * (Real.pi / 2)) : ℝ) : ℂ) * Complex.I := by
    simp only [quarter]
    push_cast
    ring
  rw [Bridge.mem_orderedTube_iff]
  intro i j hij
  have h2 := hx i j hij
  have hc : 0 ≤ Real.cos (τ * (Real.pi / 2)) := Real.cos_nonneg_of_mem_Icc
    ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hs : 0 ≤ Real.sin (τ * (Real.pi / 2)) := Real.sin_nonneg_of_nonneg_of_le_pi
    (by positivity) (by nlinarith [Real.pi_pos])
  have hcs := Real.sin_sq_add_cos_sq (τ * (Real.pi / 2))
  have hcc : Real.cos (σ * (τ * (Real.pi / 2))) = Real.cos (τ * (Real.pi / 2)) := by
    rcases hσ with rfl | rfl <;> simp
  have hss : Real.sin (σ * (τ * (Real.pi / 2))) = σ * Real.sin (τ * (Real.pi / 2)) := by
    rcases hσ with rfl | rfl <;> simp
  have hlt : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hij
  have hεc : 0 ≤ ε * Real.cos (τ * (Real.pi / 2)) := by
    rcases hε with h | rfl
    · positivity
    · simp
  set c := Real.cos (τ * (Real.pi / 2))
  set s := Real.sin (τ * (Real.pi / 2))
  have hpos : 0 < s ∨ 0 < ε * c := by
    rcases hs.lt_or_eq with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      have hc1 : c = 1 := by nlinarith
      rcases hε with h3 | rfl
      · rw [hc1, mul_one]; exact h3
      · simp [s] at h
  have e0 : (bst ((τ : ℂ) * quarter σ) (cplx x (ε • ladder n)) j 0).im -
      (bst ((τ : ℂ) * quarter σ) (cplx x (ε • ladder n)) i 0).im =
        ε * c * ((j : ℕ) - (i : ℕ)) + s * (σ * (x j 3 - x i 3)) := by
    rw [hτ]
    simp only [bst, cplx, Matrix.cons_val, Complex.cosh_mul_I, Complex.sinh_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcc, hss]
    simp [ladder, timeVec]
    ring
  have e1 : ∀ μ : Fin 4, μ = 1 ∨ μ = 2 → (bst ((τ : ℂ) * quarter σ) (cplx x (ε • ladder n)) j μ).im -
      (bst ((τ : ℂ) * quarter σ) (cplx x (ε • ladder n)) i μ).im = 0 := by
    rintro μ (rfl | rfl) <;> simp [bst, cplx, ladder, timeVec]
  have e3 : (bst ((τ : ℂ) * quarter σ) (cplx x (ε • ladder n)) j 3).im -
      (bst ((τ : ℂ) * quarter σ) (cplx x (ε • ladder n)) i 3).im =
        s * (σ * (x j 0 - x i 0)) := by
    rw [hτ]
    simp only [bst, cplx, Matrix.cons_val, Complex.cosh_mul_I, Complex.sinh_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcc, hss]
    simp [ladder, timeVec]
    ring
  have h3 : |σ * (x j 0 - x i 0)| = |x j 0 - x i 0| := by
    rcases hσ with rfl | rfl <;> simp [abs_sub_comm]
  have h4 := abs_lt.mp (h3 ▸ h2)
  have h5 : ε * c ≤ ε * c * ((j : ℕ) - (i : ℕ)) := by nlinarith
  refine open_iff.mpr ?_
  simp only [e0, e1 1 (Or.inl rfl), e1 2 (Or.inr rfl), e3]
  set A := σ * (x j 3 - x i 3)
  set B := σ * (x j 0 - x i 0)
  have hA : 0 < A := (abs_nonneg _).trans_lt h2
  have h6 : |s * B| < ε * c * ((j : ℕ) - (i : ℕ)) + s * A := by
    rw [abs_mul, abs_of_nonneg hs]
    have h7 : |B| < A := h3 ▸ h2
    rcases hpos with h | h <;> nlinarith
  refine ⟨(abs_nonneg _).trans_lt h6, ?_⟩
  have := sq_lt_sq' (abs_lt.mp h6).1 (abs_lt.mp h6).2
  linarith

variable {ι : Type*} [Fintype ι] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

namespace Sys

variable (S : Sys ι H) {k : ℕ}

theorem G_curve_diff (v : Fin (k + 1) → Vec ι) (w : Fin (k + 1) → CPt) :
    DifferentiableOn ℂ (fun s => S.G k (fun i => S.b s (v i)) (bst s w))
      {s | bst s w ∈ orderedTube (k + 1)} := by
  classical
  have h : (fun s => S.G k (fun i => S.b s (v i)) (bst s w)) = fun s =>
      ∑ α : Fin (k + 1) → ι, (∏ i, S.b s (v i) (α i)) * S.G k (fun i => Pi.single (α i) 1) (bst s w) :=
    funext fun s => S.G_expand _ _
  rw [h]
  refine DifferentiableOn.fun_sum fun α _ => DifferentiableOn.mul ?_ ?_
  · refine Differentiable.differentiableOn ?_
    refine Differentiable.fun_finsetProd fun i _ => ?_
    exact differentiable_pi.mp (S.b_diff.clm_apply (differentiable_const (v i))) (α i)
  · exact (S.G_holo _).comp (bst_diff_left w).differentiableOn fun s hs => hs

theorem G_boost (v : Fin (k + 1) → Vec ι) (w : Fin (k + 1) → CPt) (s : ℂ)
    (h : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 → bst ((τ : ℂ) * s) w ∈ orderedTube (k + 1)) :
    S.G k (fun i => S.b s (v i)) (bst s w) = S.G k v w := by
  let O : Set ℂ := {s | bst s w ∈ orderedTube (k + 1)}
  have hO : IsOpen O := (Bridge.isOpen_orderedTube _).preimage (bst_diff_left w).continuous
  let P : ℝ → ℂ := fun τ => (τ : ℂ) * s
  have hP : IsPreconnected (P '' Icc 0 1) :=
    isPreconnected_Icc.image _ (Continuous.continuousOn (by fun_prop))
  have h0 : (0 : ℂ) ∈ P '' Icc 0 1 := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [P]⟩
  have hs : s ∈ P '' Icc 0 1 := ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [P]⟩
  have hsub : P '' Icc 0 1 ⊆ O := by
    rintro _ ⟨τ, hτ, rfl⟩
    exact h τ hτ.1 hτ.2
  have h00 : (0 : ℂ) ∈ O := hsub h0
  have hw : w ∈ orderedTube (k + 1) := by
    have := h00
    rwa [mem_ofPred_eq, bst_zero] at this
  refine const_of_real (hO.connectedComponentIn (x := 0)) isPreconnected_connectedComponentIn
    (mem_connectedComponentIn h00)
    ((S.G_curve_diff v w).mono (connectedComponentIn_subset _ _)) (fun t _ => ?_) s
      (hP.subset_connectedComponentIn h0 hsub hs)
  rw [bst_real, S.b_real, ← S.G_lorentz _ (cone_boost t) v hw]

def E (σ : ℝ) (v : Fin (k + 1) → Vec ι) (x : Fin (k + 1) → Pt) : ℂ :=
  S.G k (fun i => S.b (quarter σ) (v i)) (bst (quarter σ) (Bridge.embed x))

theorem embed_eq {n : ℕ} (x : Fin n → Pt) : Bridge.embed x = cplx x ((0 : ℝ) • ladder n) := by
  funext i μ
  simp [cplx, Bridge.embed]

theorem quarter_mem {n : ℕ} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {x : Fin n → Pt} (hx : x ∈ wedge σ n)
    (ε : ℝ) : bst (quarter σ) (cplx x (ε • ladder n)) ∈ orderedTube n := by
  have h := bst_mem hσ hx (ε := ε) zero_le_one le_rfl (Or.inr rfl)
  rwa [Complex.ofReal_one, one_mul] at h

theorem E_continuousOn {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (v : Fin (k + 1) → Vec ι) :
    ContinuousOn (S.E σ v) (wedge σ (k + 1)) := by
  refine (S.G_holo _).continuousOn.comp (Continuous.continuousOn ?_) fun x hx => ?_
  · refine (bst_diff_right (quarter σ)).continuous.comp (?_ : Continuous Bridge.embed)
    unfold Bridge.embed
    fun_prop
  · rw [embed_eq]
    exact quarter_mem hσ hx 0

theorem W_wedge {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (v : Fin (k + 1) → Vec ι) (f : NTest (k + 1))
    (hf : HasCompactSupport f) (hs : tsupport f ⊆ wedge σ (k + 1)) :
    S.W (k + 1) v f = ∫ x, S.E σ v x * f x := by
  let Φ : ℝ → (Fin (k + 1) → Pt) → ℂ := fun ε x =>
    S.G k (fun i => S.b (quarter σ) (v i)) (bst (quarter σ) (cplx x (ε • ladder (k + 1)))) * f x
  have hcont : Continuous (Function.uncurry Φ) := by
    let V : Set (ℝ × (Fin (k + 1) → Pt)) := Prod.snd ⁻¹' wedge σ (k + 1)
    have hV : IsOpen V := (isOpen_wedge _ _).preimage continuous_snd
    have h1 : ContinuousOn (Function.uncurry Φ) V := by
      refine ContinuousOn.mul ?_ (f.continuous.comp continuous_snd).continuousOn
      refine (S.G_holo _).continuousOn.comp (Continuous.continuousOn ?_)
        fun p hp => quarter_mem hσ hp p.1
      refine (bst_diff_right (quarter σ)).continuous.comp (?_ :
        Continuous fun p : ℝ × (Fin (k + 1) → Pt) => cplx p.2 (p.1 • ladder (k + 1)))
      unfold cplx
      fun_prop
    refine continuous_iff_continuousAt.mpr fun p => ?_
    by_cases hp : p.2 ∈ tsupport f
    · exact h1.continuousAt (hV.mem_nhds (hs hp))
    · have h2 : ∀ᶠ q in 𝓝 p, Function.uncurry Φ q = 0 := by
        have h3 : (Prod.snd ⁻¹' (tsupport f)ᶜ : Set (ℝ × (Fin (k + 1) → Pt))) ∈ 𝓝 p :=
          ((isClosed_tsupport f).isOpen_compl.preimage continuous_snd).mem_nhds hp
        filter_upwards [h3] with q hq
        exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport hq)
      exact (continuousAt_const (y := (0 : ℂ))).congr (h2.mono fun q hq => hq.symm)
  have h1 : Continuous fun ε => ∫ x, Φ ε x := by
    rw [← continuousOn_univ]
    exact continuousOn_integral_of_compact_support hf hcont.continuousOn fun ε x _ hx =>
      mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport hx)
  have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have h3 : Tendsto (fun ε => ∫ x, Φ ε x) (𝓝[>] 0) (𝓝 (S.W (k + 1) v f)) := by
    refine (S.G_boundary v f).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Φ]
    by_cases hx : x ∈ tsupport f
    · rw [S.G_boost v _ _ fun τ h0 h1 => bst_mem hσ (hs hx) h0 h1 (Or.inl hε)]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, mul_zero]
  rw [tendsto_nhds_unique h3 h2]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Φ, E, embed_eq]

end Sys

end PhysProof.PCT

end

noncomputable section
open scoped SchwartzMap ComplexConjugate InnerProductSpace ContDiff
open Set Filter Topology MeasureTheory

namespace PhysProof.PCT
open Gap OSSchwartz Sys
open GNS hiding Pt

theorem exists_test (c : Pt) {δ : ℝ} (hδ : 0 < δ) : ∃ (f : 𝓢(Pt, ℂ)) (r : Pt → ℝ),
    (∀ x, f x = (r x : ℂ)) ∧ (∀ x, 0 ≤ r x) ∧ 0 < r c ∧ (∀ x, f x ≠ 0 → x ∈ Metric.ball c δ) := by
  let g : ContDiffBump c := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  have hc : HasCompactSupport (Complex.ofRealCLM ∘ g) := g.hasCompactSupport.comp_left rfl
  have hd : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := Complex.ofRealCLM.contDiff.comp g.contDiff
  refine ⟨hc.toSchwartzMap hd, g, fun x => rfl, fun x => g.nonneg, g.pos_of_mem_ball
    (Metric.mem_ball_self hδ), fun x hx => ?_⟩
  have h1 : g x ≠ 0 := fun h => hx (congrArg Complex.ofReal h)
  have h2 : x ∈ Function.support g := h1
  rwa [g.support_eq] at h2

theorem eq_of_product_tests {n : ℕ} {V : Set (Fin n → Pt)} (hV : IsOpen V)
    {g h : (Fin n → Pt) → ℂ} (hg : ContinuousOn g V) (hh : ContinuousOn h V) {c : Fin n → Pt}
    (hc : c ∈ V) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (H : ∀ f : Fin n → 𝓢(Pt, ℂ),
      (∀ i x, f i x ≠ 0 → x ∈ Metric.ball (c i) δ₀) →
        ∫ x, g x * SchwartzMap.productTensor f x = ∫ x, h x * SchwartzMap.productTensor f x) :
    g c = h c := by
  by_contra hne
  have hpos : 0 < ‖g c - h c‖ / 2 := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hcont : ContinuousAt (fun x => g x - h x) c :=
    (hg.continuousAt (hV.mem_nhds hc)).sub (hh.continuousAt (hV.mem_nhds hc))
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousAt_iff.mp hcont _ hpos
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.isOpen_iff.mp hV c hc
  set δ := min δ₀ (min δ₁ (δ₂ / 2)) with hδdef
  have hδ : 0 < δ := lt_min hδ₀ (lt_min hδ₁ (half_pos hδ₂))
  choose f r hf hr hrc hs using fun i => exists_test (c i) hδ
  let P : (Fin n → Pt) → ℝ := fun x => ∏ i, r i (x i)
  have hP : ∀ x, SchwartzMap.productTensor f x = (P x : ℂ) := fun x => by
    rw [SchwartzMap.productTensor_apply]
    simp only [P, Complex.ofReal_prod, hf]
  have hP0 : ∀ x, 0 ≤ P x := fun x => Finset.prod_nonneg fun i _ => hr i _
  have hball : ∀ x, P x ≠ 0 → x ∈ Metric.ball c δ := fun x hx => by
    rw [ball_pi _ hδ]
    intro i _
    exact hs i _ fun h => hx (Finset.prod_eq_zero (Finset.mem_univ i)
      (Complex.ofReal_eq_zero.mp ((hf i _).symm.trans h)))
  have hPc : Continuous P := by
    have : P = fun x => (SchwartzMap.productTensor f x).re := funext fun x => by
      rw [hP, Complex.ofReal_re]
    rw [this]
    exact Complex.continuous_re.comp (SchwartzMap.productTensor f).continuous
  have hsupp : tsupport P ⊆ Metric.closedBall c δ :=
    closure_minimal (fun x hx => Metric.ball_subset_closedBall (hball x hx)) Metric.isClosed_closedBall
  have hPs : HasCompactSupport P := (isCompact_closedBall c δ).of_isClosed_subset
    (isClosed_tsupport P) hsupp
  have hPV : tsupport P ⊆ V := hsupp.trans ((Metric.closedBall_subset_ball (by
    have : δ ≤ δ₂ / 2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith)).trans h2)
  have hint : ∀ u : (Fin n → Pt) → ℂ, ContinuousOn u V → Integrable fun x => u x * (P x : ℂ) :=
    fun u hu => by
      have hcP : HasCompactSupport fun x => (P x : ℂ) := hPs.comp_left (g := Complex.ofReal) rfl
      refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.mul_left hcP)
      refine ContinuousOn.continuous_of_tsupport_subset (s := V) (hu.mul
        (Complex.continuous_ofReal.comp hPc).continuousOn) hV ((tsupport_mul_subset_right).trans ?_)
      exact (closure_mono (Function.support_comp_subset Complex.ofReal_zero P)).trans hPV
  have hPi : Integrable P := hPc.integrable_of_hasCompactSupport hPs
  have hPpos : 0 < ∫ x, P x := by
    refine hPc.integral_pos_of_hasCompactSupport_nonneg_ne_zero hPs hP0 (x := c) ?_
    exact (Finset.prod_pos fun i _ => hrc i).ne'
  have h3 : ∫ x, (g x - h x) * (P x : ℂ) = 0 := by
    have h4 := H f fun i x hx => Metric.ball_subset_ball (min_le_left _ _) (hs i x hx)
    simp only [hP] at h4
    simp only [sub_mul]
    rw [integral_sub (hint g hg) (hint h hh), h4, sub_self]
  have h5 : ∫ x, ((g c - h c) - (g x - h x)) * (P x : ℂ) = (g c - h c) * (∫ x, P x : ℝ) := by
    simp only [sub_mul (g c - h c)]
    rw [integral_sub (hint _ continuousOn_const) (hint (fun x => g x - h x) (hg.sub hh)), h3, sub_zero,
      integral_const_mul, integral_complex_ofReal]
  have h6 : ‖∫ x, ((g c - h c) - (g x - h x)) * (P x : ℂ)‖ ≤ ∫ x, ‖g c - h c‖ / 2 * P x := by
    refine norm_integral_le_of_norm_le (hPi.const_mul _) (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hP0 x)]
    by_cases hx : P x = 0
    · rw [hx, mul_zero, mul_zero]
    · refine mul_le_mul_of_nonneg_right ?_ (hP0 x)
      have h7 := h1 (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) (hball x hx))
      rw [dist_eq_norm, norm_sub_rev] at h7
      exact h7.le
  rw [h5, norm_mul, Complex.norm_real, Real.norm_of_nonneg hPpos.le, integral_const_mul] at h6
  nlinarith

theorem wedge_rev {n : ℕ} {σ : ℝ} {x : Fin n → Pt} (hx : x ∈ wedge σ n) :
    (fun i => x (Fin.rev i)) ∈ wedge (-σ) n := fun i j hij => by
  have h := hx _ _ (Fin.rev_lt_rev.mpr hij)
  rw [abs_sub_comm] at h
  refine h.trans_eq ?_
  ring

theorem wedge_spacelike {n : ℕ} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {x : Fin n → Pt}
    (hx : x ∈ wedge σ n) {i j : Fin n} (hij : i ≠ j) : Spacelike (x i) (x j) := by
  have key : ∀ i j, i < j → 0 < lorentzInner (x i - x j) (x i - x j) := fun i j hij => by
    have h := hx i j hij
    have h1 : |x j 0 - x i 0| < |x j 3 - x i 3| := by
      rcases hσ with rfl | rfl
      · exact h.trans_le (by rw [one_mul]; exact le_abs_self _)
      · exact h.trans_le (by rw [neg_one_mul]; exact neg_le_abs _)
    have h2 := sq_lt_sq.mpr h1
    rw [lorentz_self, sp_sq]
    simp only [Pi.sub_apply]
    nlinarith [sq_nonneg (x i 1 - x j 1), sq_nonneg (x i 2 - x j 2)]
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h
  · exact Bridge.spacelike_comm.mp (key j i h)

theorem exists_radius {n : ℕ} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {c : Fin n → Pt}
    (hc : c ∈ wedge σ n) : ∃ δ > 0, Metric.closedBall c δ ⊆ wedge σ n ∧
      ∀ i j, i ≠ j → ∀ x ∈ Metric.ball (c i) δ, ∀ y ∈ Metric.ball (c j) δ, Spacelike x y := by
  obtain ⟨δ, hδ, h⟩ := Metric.isOpen_iff.mp (isOpen_wedge σ n) c hc
  refine ⟨δ / 2, half_pos hδ, (Metric.closedBall_subset_ball (half_lt_self hδ)).trans h,
    fun i j hij x hx y hy => ?_⟩
  have h1 : Function.update (Function.update c i x) j y ∈ wedge σ n := by
    refine h ?_
    rw [ball_pi _ hδ]
    intro l _
    by_cases hl : l = j
    · subst hl
      rw [Function.update_self]
      exact Metric.ball_subset_ball (half_le_self hδ.le) hy
    · rw [Function.update_of_ne hl]
      by_cases hl' : l = i
      · subst hl'
        rw [Function.update_self]
        exact Metric.ball_subset_ball (half_le_self hδ.le) hx
      · rw [Function.update_of_ne hl']
        exact Metric.mem_ball_self hδ
  have h2 := wedge_spacelike hσ h1 hij
  rwa [Function.update_self, Function.update_of_ne hij, Function.update_self] at h2

theorem product_support {n : ℕ} {c : Fin n → Pt} {δ : ℝ} (hδ : 0 < δ) {f : Fin n → 𝓢(Pt, ℂ)}
    (hf : ∀ i x, f i x ≠ 0 → x ∈ Metric.ball (c i) δ) :
    HasCompactSupport (SchwartzMap.productTensor f) ∧
      tsupport (SchwartzMap.productTensor f) ⊆ Metric.closedBall c δ := by
  have h : tsupport (SchwartzMap.productTensor f) ⊆ Metric.closedBall c δ := by
    refine closure_minimal (fun x hx => Metric.ball_subset_closedBall ?_) Metric.isClosed_closedBall
    rw [ball_pi _ hδ]
    intro i _
    refine hf i _ fun h0 => hx ?_
    rw [SchwartzMap.productTensor_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ i) h0
  exact ⟨(isCompact_closedBall c δ).of_isClosed_subset (isClosed_tsupport _) h, h⟩

variable {ι : Type*} [Fintype ι] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

namespace Sys

variable (S : Sys ι H) {k : ℕ}

theorem E_rev (v : Fin (k + 1) → Vec ι) {x : Fin (k + 1) → Pt} (hx : x ∈ wedge 1 (k + 1)) :
    S.E 1 v x = S.E (-1) (fun i => v (Fin.rev i)) fun i => x (Fin.rev i) := by
  obtain ⟨δ, hδ, h1, h2⟩ := exists_radius (Or.inl rfl) hx
  have hrev : Continuous fun (x : Fin (k + 1) → Pt) i => x (Fin.rev i) := by fun_prop
  refine eq_of_product_tests (isOpen_wedge 1 (k + 1)) (S.E_continuousOn (Or.inl rfl) v)
    (h := fun x => S.E (-1) (fun i => v (Fin.rev i)) fun i => x (Fin.rev i))
    ((S.E_continuousOn (Or.inr rfl) _).comp hrev.continuousOn fun x hx => wedge_rev hx)
    hx hδ fun f hf => ?_
  obtain ⟨h3, h4⟩ := product_support hδ hf
  have hf' : ∀ i x', f (Fin.rev i) x' ≠ 0 → x' ∈ Metric.ball (x (Fin.rev i)) δ := fun i => hf _
  obtain ⟨h5, h6⟩ := product_support (c := fun i => x (Fin.rev i)) hδ hf'
  have h7 : Metric.closedBall (fun i => x (Fin.rev i)) δ ⊆ wedge (-1) (k + 1) := fun y hy => by
    have h8 : (fun i => y (Fin.rev i)) ∈ Metric.closedBall x δ := by
      rw [closedBall_pi _ hδ.le] at hy ⊢
      intro i _
      have h9 : y (Fin.rev i) ∈ Metric.closedBall (x (Fin.rev (Fin.rev i))) δ :=
        hy (Fin.rev i) (Set.mem_univ _)
      rwa [Fin.rev_rev] at h9
    have h9 := wedge_rev (h1 h8)
    simpa only [Fin.rev_rev] using h9
  rw [← S.W_wedge (Or.inl rfl) v _ h3 (h4.trans h1), W_prod,
    ← S.wd_perm (k + 1) Fin.revPerm v f fun i j hij x' y' hx' hy' =>
      h2 i j hij _ (hf i _ hx') _ (hf j _ hy'), ← W_prod]
  refine (S.W_wedge (Or.inr rfl) _ _ h5 (h6.trans h7)).trans ?_
  rw [← (Bridge.permute_measurePreserving (n := k + 1) Fin.revPerm).integral_comp
    (Bridge.permute Fin.revPerm).toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  refine congrArg₂ (· * ·) rfl ?_
  rw [SchwartzMap.productTensor_apply, SchwartzMap.productTensor_apply]
  exact Equiv.prod_comp Fin.revPerm fun i => f i (y i)

def refl {n : ℕ} (z : Fin n → CPt) : Fin n → CPt := fun i μ => -z (Fin.rev i) μ

theorem refl_mem {n : ℕ} {z : Fin n → CPt} (hz : z ∈ orderedTube n) : refl z ∈ orderedTube n := by
  rw [Bridge.mem_orderedTube_iff] at hz ⊢
  intro i j hij
  convert hz _ _ (Fin.rev_lt_rev.mpr hij) using 2 with μ
  simp [refl]
  ring

theorem b_add (s u : ℂ) (v : Vec ι) : S.b s (S.b u v) = S.b (s + u) v := by
  rw [boost_add S.b_diff S.b_real]
  rfl

theorem b_zero (v : Vec ι) : S.b 0 v = v := by
  rw [boost_zero S.b_real]
  rfl

def turn (v : Vec ι) : Vec ι := S.ρ (zRotation Real.pi) (S.b (-(Real.pi * Complex.I)) v)

theorem quarter_bst (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) {n : ℕ} (z : Fin n → CPt) :
    bst (quarter σ) z = fun i => ![σ * Complex.I * z i 3, z i 1, z i 2, σ * Complex.I * z i 0] := by
  have h1 : Complex.cosh (quarter σ) = 0 := by
    rw [Complex.cosh_mul_I, ← Complex.ofReal_cos]
    rcases hσ with rfl | rfl <;> simp
  have h2 : Complex.sinh (quarter σ) = σ * Complex.I := by
    rw [Complex.sinh_mul_I, ← Complex.ofReal_sin]
    rcases hσ with rfl | rfl <;> simp
  funext i
  simp only [bst, h1, h2, zero_mul, zero_add, add_zero]

theorem refl_bst {n : ℕ} (z : Fin n → CPt) : refl (bst (quarter 1) z) =
    move (mat (zRotation Real.pi)) (bst (quarter (-1)) fun i => z (Fin.rev i)) := by
  rw [quarter_bst 1 (Or.inl rfl), quarter_bst (-1) (Or.inr rfl)]
  funext i μ
  simp only [refl, move, mat_rot, Fin.sum_univ_four]
  fin_cases μ <;> simp

theorem G_real (v : Fin (k + 1) → Vec ι) {x : Fin (k + 1) → Pt} (hx : x ∈ wedge 1 (k + 1)) :
    S.G k v (bst (quarter 1) (Bridge.embed x)) =
      S.G k (fun i => S.turn (v (Fin.rev i))) (refl (bst (quarter 1) (Bridge.embed x))) := by
  have h1 := S.E_rev (fun i => S.b (quarter (-1)) (v i)) hx
  have h2 : (fun i => S.b (quarter 1) (S.b (quarter (-1)) (v i))) = v := funext fun i => by
    rw [b_add, show quarter 1 + quarter (-1) = 0 by simp [quarter], b_zero]
  have h3 : ∀ w, S.b (quarter (-1)) (S.b (quarter (-1)) w) = S.b (-(Real.pi * Complex.I)) w :=
    fun w => by
      rw [b_add]
      congr 2
      simp only [quarter]
      push_cast
      ring
  rw [E, h2, E] at h1
  simp only [h3] at h1
  rw [h1, refl_bst]
  refine S.G_lorentz _ cone_rot _ ?_
  have h4 := quarter_mem (Or.inr rfl) (wedge_rev hx) 0
  rwa [← embed_eq] at h4

theorem bst_inv {n : ℕ} (z : Fin n → CPt) : bst (quarter 1) (bst (quarter (-1)) z) = z := by
  rw [quarter_bst 1 (Or.inl rfl), quarter_bst (-1) (Or.inr rfl)]
  funext i μ
  fin_cases μ <;> simp [← mul_assoc]

theorem bst_comb (s : ℂ) {n : ℕ} (w u : Fin n → CPt) (a b : ℝ) :
    a • bst s w + b • bst s u = bst s (a • w + b • u) := by
  funext i μ
  show (a : ℂ) * bst s w i μ + (b : ℂ) * bst s u i μ = _
  have h : ∀ ν, (a • w + b • u) i ν = (a : ℂ) * w i ν + (b : ℂ) * u i ν := fun ν => rfl
  fin_cases μ <;> simp only [bst, h, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
    ring

theorem convex_bst (n : ℕ) : Convex ℝ (bst (quarter 1) ⁻¹' orderedTube n) := by
  intro w hw u hu a b ha hb hab
  rw [mem_preimage, ← bst_comb]
  exact Bridge.convex_orderedTube _ hw hu ha hb hab

theorem refl_diff (n : ℕ) : Differentiable ℂ (refl (n := n)) := by
  unfold refl
  fun_prop

theorem mem_wedge_of_bst {n : ℕ} {x : Fin n → Pt}
    (hx : bst (quarter 1) (Bridge.embed x) ∈ orderedTube n) : x ∈ wedge 1 n := by
  rw [quarter_bst 1 (Or.inl rfl), Bridge.mem_orderedTube_iff] at hx
  intro i j hij
  obtain ⟨h1, h2⟩ := open_iff.mp (hx i j hij)
  simp [Bridge.embed] at h1 h2
  rw [one_mul]
  exact abs_lt_of_sq_lt_sq h2 (sub_pos.mpr h1).le

theorem mem_bst_of_wedge {n : ℕ} {x : Fin n → Pt} (hx : x ∈ wedge 1 n) :
    bst (quarter 1) (Bridge.embed x) ∈ orderedTube n := by
  have h4 := quarter_mem (Or.inl rfl) hx 0
  rwa [← embed_eq] at h4

theorem exists_wedge (n : ℕ) : ∃ x, x ∈ wedge 1 n :=
  ⟨fun i μ => if μ = 3 then (i : ℕ) else 0, fun i j hij => by
    have : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast hij
    simpa using this⟩

theorem eqOn_of_wedge {n : ℕ} {A B : (Fin n → CPt) → ℂ}
    (hA : DifferentiableOn ℂ A (orderedTube n)) (hB : DifferentiableOn ℂ B (orderedTube n))
    (h : ∀ x ∈ wedge 1 n, A (bst (quarter 1) (Bridge.embed x)) =
      B (bst (quarter 1) (Bridge.embed x))) {z : Fin n → CPt} (hz : z ∈ orderedTube n) :
    A z = B z := by
  have hd := bst_diff_right (n := n) (quarter 1)
  have hD := (Bridge.isOpen_orderedTube n).preimage hd.continuous
  have hzD : bst (quarter (-1)) z ∈ bst (quarter 1) ⁻¹' orderedTube n := by
    rw [mem_preimage, bst_inv]
    exact hz
  obtain ⟨x₀, hx₀⟩ := exists_wedge n
  have hA' := hA.comp hd.differentiableOn (mapsTo_preimage _ _)
  have hB' := hB.comp hd.differentiableOn (mapsTo_preimage _ _)
  have hc : IsConnected (bst (quarter 1) ⁻¹' orderedTube n) := ⟨⟨_, hzD⟩, (convex_bst n).isPreconnected⟩
  have key := SCV.holomorphic_eq_of_eq_on_real_of_connected_finite_product hD hc hA' hB'
    (x₀ := x₀) (mem_bst_of_wedge hx₀) (fun x hx => h x (mem_wedge_of_bst hx)) _ hzD
  rw [Function.comp_apply, Function.comp_apply, bst_inv] at key
  exact key

theorem G_refl (v : Fin (k + 1) → Vec ι) {z : Fin (k + 1) → CPt} (hz : z ∈ orderedTube (k + 1)) :
    S.G k v z = S.G k (fun i => S.turn (v (Fin.rev i))) (refl z) :=
  eqOn_of_wedge (B := S.G k (fun i => S.turn (v (Fin.rev i))) ∘ refl) (S.G_holo v)
    ((S.G_holo _).comp (refl_diff _).differentiableOn fun _ hw => refl_mem hw)
    (fun _ hx => S.G_real v hx) hz

def reflMap (n : ℕ) : (Fin n → Pt) ≃L[ℝ] (Fin n → Pt) :=
  (Bridge.permute Fin.revPerm).trans (ContinuousLinearEquiv.neg ℝ)

theorem reflMap_apply {n : ℕ} (x : Fin n → Pt) (i : Fin n) (μ : Fin 4) :
    reflMap n x i μ = -x (Fin.rev i) μ := rfl

theorem reflMap_preserving (n : ℕ) : MeasurePreserving (reflMap n) :=
  (Measure.measurePreserving_neg volume).comp (Bridge.permute_measurePreserving Fin.revPerm)

def reflTest (n : ℕ) : NTest n →L[ℂ] NTest n :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (reflMap n)

theorem reflTest_apply {n : ℕ} (f : NTest n) (x : Fin n → Pt) :
    reflTest n f x = f (reflMap n x) := rfl

theorem W_refl (n : ℕ) (v : Fin n → Vec ι) (f : NTest n) :
    S.W n v f = S.W n (fun i => S.turn (v (Fin.rev i))) (reflTest n f) := by
  cases n with
  | zero =>
    have h1 : (fun i => S.turn (v (Fin.rev i))) = v := Subsingleton.elim _ _
    have h2 : reflTest 0 f = f := SchwartzMap.ext fun x => by
      rw [reflTest_apply]
      exact congrArg f (Subsingleton.elim _ _)
    rw [h1, h2]
  | succ k =>
    refine tendsto_nhds_unique (S.G_boundary v f) ((S.G_boundary _ _).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [← (reflMap_preserving (k + 1)).integral_comp
      (reflMap (k + 1)).toHomeomorph.measurableEmbedding]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have h1 : refl (cplx x (ε • ladder (k + 1))) = fun i μ =>
        cplx (reflMap (k + 1) x) (ε • ladder (k + 1)) i μ +
          (-(ε * ((k : ℝ) + 2) * timeVec μ : ℝ) : ℂ) * Complex.I := by
      funext i μ
      have h2 : (((Fin.rev i : Fin (k + 1)) : ℕ) : ℝ) = k - (i : ℕ) := by
        have := i.2
        rw [Fin.val_rev, Nat.cast_sub (by omega)]
        push_cast
        ring
      simp only [refl, cplx, reflMap_apply, ladder, Pi.smul_apply, smul_eq_mul, h2]
      push_cast
      ring
    have h3 : reflTest (k + 1) f (reflMap (k + 1) x) = f x := by
      rw [reflTest_apply]
      refine congrArg f (funext fun i => funext fun μ => ?_)
      rw [reflMap_apply, reflMap_apply, Fin.rev_rev, neg_neg]
    refine congrArg₂ (· * ·) ?_ h3
    rw [S.G_refl v (tube_ordered (ladder_tube x hε)), h1, G_add]

end Sys

end PhysProof.PCT
