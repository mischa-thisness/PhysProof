import PhysProof.Analysis.UnboundedOperator.Spectrum
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Spectral Measures — Projection-valued measures for self-adjoint operators; the mathematical foundation for quantum measurement. -/

noncomputable section

namespace PhysProof

open MeasureTheory Set Function

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

structure OrthogonalProjection (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] where
  toClm : H →L[ℂ] H
  idempotent : toClm.comp toClm = toClm
  self_adjoint : ∀ (x y : H), @inner ℂ H _ (toClm x) y = @inner ℂ H _ x (toClm y)

namespace OrthogonalProjection

def zero : OrthogonalProjection H where
  toClm := 0
  idempotent := by simp [ContinuousLinearMap.comp_zero]
  self_adjoint := by simp [inner_zero_left, inner_zero_right]

def id : OrthogonalProjection H where
  toClm := ContinuousLinearMap.id ℂ H
  idempotent := by ext x; simp
  self_adjoint := by intro x y; simp

def le (E F : OrthogonalProjection H) : Prop :=
  E.toClm.comp F.toClm = E.toClm

lemma apply_apply (P : OrthogonalProjection H) (x : H) :
    P.toClm (P.toClm x) = P.toClm x := by
  have h := P.idempotent
  have : (P.toClm.comp P.toClm) x = P.toClm x := by rw [h]
  rwa [ContinuousLinearMap.comp_apply] at this

theorem norm_apply_le (P : OrthogonalProjection H) (x : H) :
    ‖P.toClm x‖ ≤ ‖x‖ := by
  by_cases hPx : P.toClm x = 0
  · simp [hPx]
  · have hpos : (0 : ℝ) < ‖P.toClm x‖ := norm_pos_iff.mpr hPx
    have key : ‖P.toClm x‖ * ‖P.toClm x‖ ≤ ‖x‖ * ‖P.toClm x‖ :=
      calc ‖P.toClm x‖ * ‖P.toClm x‖
          = RCLike.re (@inner ℂ H _ (P.toClm x) (P.toClm x)) := by
            rw [inner_self_eq_norm_mul_norm]
        _ = RCLike.re (@inner ℂ H _ x (P.toClm (P.toClm x))) := by
            rw [P.self_adjoint]
        _ = RCLike.re (@inner ℂ H _ x (P.toClm x)) := by
            rw [P.apply_apply]
        _ ≤ ‖@inner ℂ H _ x (P.toClm x)‖ := RCLike.re_le_norm _
        _ ≤ ‖x‖ * ‖P.toClm x‖ := norm_inner_le_norm x (P.toClm x)
    exact le_of_mul_le_mul_of_pos_right key hpos

theorem opNorm_le_one (P : OrthogonalProjection H) :
    ‖P.toClm‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by
    simp only [one_mul]; exact P.norm_apply_le x)

end OrthogonalProjection

structure ProjectionValuedMeasure (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] where
  proj : Set ℝ → OrthogonalProjection H
  proj_empty : proj ∅ = OrthogonalProjection.zero
  proj_univ : proj univ = OrthogonalProjection.id
  proj_inter : ∀ (S T : Set ℝ), (proj (S ∩ T)).toClm =
    (proj S).toClm.comp (proj T).toClm
  proj_iUnion_disjoint : ∀ (f : ℕ → Set ℝ), Pairwise (Disjoint on f) →
    ∀ (x : H), Filter.Tendsto
      (fun n => Finset.sum (Finset.range n) (fun i => (proj (f i)).toClm x))
      Filter.atTop (nhds ((proj (⋃ i, f i)).toClm x))

namespace ProjectionValuedMeasure

variable (E : ProjectionValuedMeasure H)

def scalarMeasure (E : ProjectionValuedMeasure H) (x y : H) : Set ℝ → ℂ :=
  fun S => @inner ℂ H _ x ((E.proj S).toClm y)

theorem inner_proj_disjoint (E : ProjectionValuedMeasure H)
    (S T : Set ℝ) (hST : Disjoint S T) (x y : H) :
    @inner ℂ H _ ((E.proj S).toClm x) ((E.proj T).toClm y) = 0 := by
  have hinter : S ∩ T = ∅ := Set.disjoint_iff_inter_eq_empty.mp hST
  calc @inner ℂ H _ ((E.proj S).toClm x) ((E.proj T).toClm y)
      = @inner ℂ H _ x ((E.proj S).toClm ((E.proj T).toClm y)) := by
        rw [(E.proj S).self_adjoint]
    _ = @inner ℂ H _ x ((E.proj (S ∩ T)).toClm y) := by
        rw [E.proj_inter]; rfl
    _ = @inner ℂ H _ x ((E.proj ∅).toClm y) := by
        rw [hinter]
    _ = @inner ℂ H _ x (0 : H) := by
        rw [E.proj_empty]; simp [OrthogonalProjection.zero]
    _ = 0 := inner_zero_right x

omit [CompleteSpace H] in
theorem norm_sq_sum_orthogonal
    {ι : Type*} (s : Finset ι) (v : ι → H)
    (hortho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → @inner ℂ H _ (v i) (v j) = 0) :
    ‖Finset.sum s v‖ * ‖Finset.sum s v‖ = Finset.sum s (fun i => ‖v i‖ * ‖v i‖) := by
  classical
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons a s' hna ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    have : @inner ℂ H _ (v a) (Finset.sum s' v) = 0 := by
      rw [inner_sum]; apply Finset.sum_eq_zero
      intro j hj; exact hortho a (Finset.mem_cons_self a s') j (Finset.mem_cons_of_mem hj)
        (fun h => hna (h ▸ hj))
    rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ this]; congr 1
    exact ih (fun i hi j hj hij => hortho i (Finset.mem_cons_of_mem hi)
      j (Finset.mem_cons_of_mem hj) hij)

noncomputable def diagMass (E : ProjectionValuedMeasure H) (x : H) (S : Set ℝ) : ℝ :=
  ‖(E.proj S).toClm x‖ * ‖(E.proj S).toClm x‖

lemma diagMass_nonneg (E : ProjectionValuedMeasure H) (x : H) (S : Set ℝ) :
    0 ≤ diagMass E x S := mul_nonneg (norm_nonneg _) (norm_nonneg _)

lemma diagMass_empty (E : ProjectionValuedMeasure H) (x : H) :
    diagMass E x ∅ = 0 := by
  unfold diagMass
  rw [E.proj_empty]
  simp [OrthogonalProjection.zero]

lemma diagMass_univ (E : ProjectionValuedMeasure H) (x : H) :
    diagMass E x Set.univ = ‖x‖ * ‖x‖ := by
  unfold diagMass
  rw [E.proj_univ]
  rfl

theorem diagMass_tendsto_of_disjoint (E : ProjectionValuedMeasure H) (x : H)
    (f : ℕ → Set ℝ) (hdisj : Pairwise (Disjoint on f)) :
    Filter.Tendsto (fun n => (Finset.range n).sum (fun i => diagMass E x (f i)))
      Filter.atTop (nhds (diagMass E x (⋃ i, f i))) := by
  have hortho : ∀ n : ℕ, (Finset.range n).sum (fun i => diagMass E x (f i))
      = ‖(Finset.range n).sum (fun i => (E.proj (f i)).toClm x)‖
        * ‖(Finset.range n).sum (fun i => (E.proj (f i)).toClm x)‖ := by
    intro n
    refine (norm_sq_sum_orthogonal (Finset.range n)
      (fun i => (E.proj (f i)).toClm x) ?_).symm
    intro i _ j _ hij
    exact E.inner_proj_disjoint (f i) (f j) (hdisj hij) x x
  simp only [hortho]
  have hvec := E.proj_iUnion_disjoint f hdisj x
  exact (hvec.norm.mul hvec.norm)

omit [CompleteSpace H] in
theorem ico_dyadic_disjoint (n : ℕ) (j k : ℤ) (hjk : j ≠ k) :
    Disjoint (Ico ((j : ℝ) / (2^n : ℝ)) ((j + 1 : ℝ) / (2^n : ℝ)))
             (Ico ((k : ℝ) / (2^n : ℝ)) ((k + 1 : ℝ) / (2^n : ℝ))) := by
  rw [Set.Ico_disjoint_Ico]
  have h2n : (0 : ℝ) < 2^n := pow_pos two_pos n
  rcases ne_iff_lt_or_gt.mp hjk with hjk | hjk
  ·
    have hle : (j + 1 : ℤ) ≤ k := hjk
    have : (j + 1 : ℝ) / 2^n ≤ (k : ℝ) / 2^n := by
      apply div_le_div_of_nonneg_right _ h2n.le
      exact_mod_cast hle
    calc min ((j + 1 : ℝ) / 2^n) ((k + 1 : ℝ) / 2^n)
        ≤ (j + 1 : ℝ) / 2^n := min_le_left _ _
      _ ≤ (k : ℝ) / 2^n := this
      _ ≤ max ((j : ℝ) / 2^n) ((k : ℝ) / 2^n) := le_max_right _ _
  ·
    have hle : (k + 1 : ℤ) ≤ j := hjk
    have : (k + 1 : ℝ) / 2^n ≤ (j : ℝ) / 2^n := by
      apply div_le_div_of_nonneg_right _ h2n.le
      exact_mod_cast hle
    calc min ((j + 1 : ℝ) / 2^n) ((k + 1 : ℝ) / 2^n)
        ≤ (k + 1 : ℝ) / 2^n := min_le_right _ _
      _ ≤ (j : ℝ) / 2^n := this
      _ ≤ max ((j : ℝ) / 2^n) ((k : ℝ) / 2^n) := le_max_left _ _

theorem sum_norm_sq_proj_le (E : ProjectionValuedMeasure H) (n : ℕ) (x : H) :
    Finset.sum (Finset.range (2 * n * 2^n))
      (fun k => let ik := (-(n : ℤ) * 2^n + k : ℤ)
                let int := Ico ((ik : ℝ) / 2^n) ((ik + 1 : ℝ) / 2^n)
                ‖(E.proj int).toClm x‖ * ‖(E.proj int).toClm x‖)
    ≤ ‖x‖ * ‖x‖ := by
  set S := Finset.range (2 * n * 2^n)
  set v : ℕ → H := fun k =>
    let ik := (-(n : ℤ) * 2^n + k : ℤ)
    (E.proj (Ico ((ik : ℝ) / 2^n) ((ik + 1 : ℝ) / 2^n))).toClm x
  have hortho : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      @inner ℂ H _ (v i) (v j) = 0 := by
    intro i _ j _ hij
    apply E.inner_proj_disjoint
    apply ico_dyadic_disjoint n
    omega
  have hpyth := norm_sq_sum_orthogonal S v hortho
  set w := Finset.sum S v
  have hinner_eq : ∀ k, @inner ℂ H _ (v k) (v k) = @inner ℂ H _ x (v k) := by
    intro k
    simp only [v]
    set ik := (-(n : ℤ) * 2^n + k : ℤ)
    set I := Ico ((ik : ℝ) / 2^n) ((ik + 1 : ℝ) / 2^n)
    set P := E.proj I
    calc @inner ℂ H _ (P.toClm x) (P.toClm x)
        = @inner ℂ H _ x (P.toClm (P.toClm x)) := by rw [P.self_adjoint]
      _ = @inner ℂ H _ x (P.toClm x) := by rw [P.apply_apply]
  have hwnorm_eq : ‖w‖ * ‖w‖ = RCLike.re (@inner ℂ H _ x w) := by
    rw [hpyth]
    have : Finset.sum S (fun k => ‖v k‖ * ‖v k‖) =
        Finset.sum S (fun k => RCLike.re (@inner ℂ H _ x (v k))) := by
      congr 1; ext k
      rw [show ‖v k‖ * ‖v k‖ = RCLike.re (@inner ℂ H _ (v k) (v k)) from
        (inner_self_eq_norm_mul_norm (𝕜 := ℂ) (v k)).symm, hinner_eq]
    rw [this]
    rw [← map_sum, inner_sum]
  have hCS : RCLike.re (@inner ℂ H _ x w) ≤ ‖x‖ * ‖w‖ :=
    le_trans (RCLike.re_le_norm _) (norm_inner_le_norm x w)
  have hw_le : ‖w‖ ≤ ‖x‖ := by
    by_cases hw : ‖w‖ = 0
    · rw [hw]; exact norm_nonneg x
    · have hwpos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw)
      nlinarith
  calc Finset.sum S (fun k => ‖v k‖ * ‖v k‖)
      = ‖w‖ * ‖w‖ := hpyth.symm
    _ ≤ ‖x‖ * ‖x‖ := mul_le_mul hw_le hw_le (norm_nonneg w) (norm_nonneg x)

def stepApprox (E : ProjectionValuedMeasure H)
    (f : ℝ → ℂ) (n : ℕ) : H →L[ℂ] H :=
  let N := 2^n
  Finset.sum (Finset.range (2 * n * N)) (fun k =>
    let ik := (-(n : ℤ) * N + k : ℤ)
    let val := (ik : ℝ) / N
    (f val) • (E.proj (Ico val (val + 1/N))).toClm)

@[simp]
theorem stepApprox_zero (E : ProjectionValuedMeasure H) (n : ℕ) :
    stepApprox E (fun _ => (0 : ℂ)) n = 0 := by
  simp [stepApprox]

theorem stepApprox_congr (E : ProjectionValuedMeasure H)
    (f g : ℝ → ℂ) (n : ℕ)
    (h : ∀ k ∈ Finset.range (2 * n * 2^n),
      f ((↑(-(n : ℤ) * (2 : ℤ)^n + ↑k) : ℝ) / (2 : ℝ)^n) =
      g ((↑(-(n : ℤ) * (2 : ℤ)^n + ↑k) : ℝ) / (2 : ℝ)^n)) :
    stepApprox E f n = stepApprox E g n := by
  simp only [stepApprox]
  apply Finset.sum_congr rfl
  intro k hk
  have hfg := h k hk
  congr 1
  convert hfg using 2 <;> push_cast <;> ring

theorem stepApprox_add (E : ProjectionValuedMeasure H)
    (f g : ℝ → ℂ) (n : ℕ) :
    stepApprox E (f + g) n = stepApprox E f n + stepApprox E g n := by
  simp only [stepApprox, Pi.add_apply, add_smul, ← Finset.sum_add_distrib]

theorem stepApprox_smul (E : ProjectionValuedMeasure H)
    (c : ℂ) (f : ℝ → ℂ) (n : ℕ) :
    stepApprox E (c • f) n = c • stepApprox E f n := by
  simp only [stepApprox, Pi.smul_apply, smul_eq_mul, mul_smul,
    Finset.smul_sum]

theorem stepApprox_neg (E : ProjectionValuedMeasure H)
    (f : ℝ → ℂ) (n : ℕ) :
    stepApprox E (-f) n = -stepApprox E f n := by
  simp only [stepApprox, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]

theorem stepApprox_sub' (E : ProjectionValuedMeasure H)
    (f g : ℝ → ℂ) (n : ℕ) :
    stepApprox E (f - g) n = stepApprox E f n - stepApprox E g n := by
  simp only [sub_eq_add_neg, stepApprox_add, stepApprox_neg]

theorem ico_interval_eq (n : ℕ) (ik : ℤ) :
    Ico ((ik : ℝ) / (2 : ℝ)^n) ((ik : ℝ) / (2 : ℝ)^n + 1 / (2 : ℝ)^n)
    = Ico ((ik : ℝ) / (2 : ℝ)^n) ((ik + 1 : ℝ) / (2 : ℝ)^n) := by
  congr 1
  field_simp

theorem norm_stepApprox_le (E : ProjectionValuedMeasure H)
    (f : ℝ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ t, ‖f t‖ ≤ C) (n : ℕ) (x : H) :
    ‖(stepApprox E f n) x‖ ≤ C * ‖x‖ := by
  have happly : (stepApprox E f n) x = Finset.sum (Finset.range (2 * n * 2^n)) (fun k =>
      let ik := (-(n : ℤ) * (2 : ℤ)^n + k : ℤ)
      let val := (ik : ℝ) / (2 : ℝ)^n
      f val • (E.proj (Ico val (val + 1/(2 : ℝ)^n))).toClm x) := by
    simp only [stepApprox, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
    congr 1; ext k; push_cast; ring_nf
  rw [happly]
  set S := Finset.range (2 * n * 2^n)
  set pv : ℕ → H := fun k =>
    let ik := (-(n : ℤ) * (2 : ℤ)^n + k : ℤ)
    let val := (ik : ℝ) / (2 : ℝ)^n
    (E.proj (Ico val (val + 1/(2 : ℝ)^n))).toClm x
  set w : ℕ → H := fun k =>
    let ik := (-(n : ℤ) * (2 : ℤ)^n + k : ℤ)
    let val := (ik : ℝ) / (2 : ℝ)^n
    f val • pv k
  have hortho_pv : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      @inner ℂ H _ (pv i) (pv j) = 0 := by
    intro i _ j _ hij
    simp only [pv]
    rw [ico_interval_eq, ico_interval_eq]
    apply E.inner_proj_disjoint
    apply ico_dyadic_disjoint n
    omega
  have hortho : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      @inner ℂ H _ (w i) (w j) = 0 := by
    intro i hi j hj hij
    simp only [w, inner_smul_left, inner_smul_right]
    rw [hortho_pv i hi j hj hij]; ring
  have hpyth := norm_sq_sum_orthogonal S w hortho
  suffices hsq : ‖Finset.sum S w‖ * ‖Finset.sum S w‖ ≤
      C * C * (‖x‖ * ‖x‖) by
    have h1 := norm_nonneg (Finset.sum S w)
    have h2 := mul_nonneg hC (norm_nonneg x)
    by_contra h
    push_neg at h
    have : C * ‖x‖ < ‖Finset.sum S w‖ := h
    have : C * C * (‖x‖ * ‖x‖) < ‖Finset.sum S w‖ * ‖Finset.sum S w‖ := by nlinarith
    linarith
  rw [hpyth]
  have hbound : ∀ k, ‖w k‖ * ‖w k‖ ≤
      C * C * (‖pv k‖ * ‖pv k‖) := by
    intro k
    simp only [w, norm_smul]
    set a := ‖f ((↑(-(↑n : ℤ) * (2 : ℤ) ^ n + ↑k) : ℝ) / (2 : ℝ) ^ n)‖
    set b := ‖pv k‖
    have ha : a ≤ C := hf _
    have hab : 0 ≤ a := norm_nonneg _
    have hb : 0 ≤ b := norm_nonneg _
    have : a * b * (a * b) = a * a * (b * b) := by ring
    rw [this]
    exact mul_le_mul (mul_le_mul ha ha hab hC) le_rfl (mul_self_nonneg _) (mul_self_nonneg _)
  have hsum : Finset.sum S (fun i => ‖w i‖ * ‖w i‖) ≤
      C * C * Finset.sum S (fun i => ‖pv i‖ * ‖pv i‖) := by
    calc Finset.sum S (fun i => ‖w i‖ * ‖w i‖)
        ≤ Finset.sum S (fun i => C * C * (‖pv i‖ * ‖pv i‖)) :=
          Finset.sum_le_sum (fun k _ => hbound k)
      _ = C * C * Finset.sum S (fun i => ‖pv i‖ * ‖pv i‖) := by
          rw [← Finset.mul_sum]
  have hbessel : Finset.sum S (fun i => ‖pv i‖ * ‖pv i‖) ≤ ‖x‖ * ‖x‖ := by
    have := sum_norm_sq_proj_le E n x
    convert this using 1
    congr 1; ext k; simp only [pv]
    rw [ico_interval_eq]
  linarith [mul_le_mul_of_nonneg_left hbessel (mul_self_nonneg (a := C))]

theorem proj_subset (E : ProjectionValuedMeasure H) (S T : Set ℝ) (h : S ⊆ T) :
    (E.proj S).toClm.comp (E.proj T).toClm = (E.proj S).toClm := by
  have := E.proj_inter S T
  rw [Set.inter_eq_left.mpr h] at this
  exact this.symm

theorem proj_commute (E : ProjectionValuedMeasure H) (S T : Set ℝ) :
    (E.proj S).toClm.comp (E.proj T).toClm =
      (E.proj T).toClm.comp (E.proj S).toClm := by
  rw [← E.proj_inter S T, ← E.proj_inter T S, Set.inter_comm]

theorem proj_subset_zero (E : ProjectionValuedMeasure H) (S T : Set ℝ)
    (h : S ⊆ T) (hzero : E.proj T = OrthogonalProjection.zero) :
    E.proj S = OrthogonalProjection.zero := by
  have hcomp : (E.proj S).toClm.comp (E.proj T).toClm = (E.proj S).toClm :=
    E.proj_subset S T h
  rw [hzero] at hcomp
  simp only [OrthogonalProjection.zero, ContinuousLinearMap.comp_zero] at hcomp
  have hclm_zero : (E.proj S).toClm = 0 := hcomp.symm
  cases h_eq : E.proj S
  simp only [OrthogonalProjection.zero, OrthogonalProjection.mk.injEq]
  rw [h_eq] at hclm_zero
  exact hclm_zero

theorem norm_proj_mono (E : ProjectionValuedMeasure H) (S T : Set ℝ)
    (h : S ⊆ T) (x : H) :
    ‖(E.proj S).toClm x‖ ≤ ‖(E.proj T).toClm x‖ := by
  have hcomp := E.proj_subset S T h
  have : (E.proj S).toClm x = (E.proj S).toClm ((E.proj T).toClm x) := by
    rw [← ContinuousLinearMap.comp_apply, hcomp]
  rw [this]
  exact (E.proj S).norm_apply_le _

theorem norm_proj_Ico_mono (E : ProjectionValuedMeasure H) (n m : ℕ) (hnm : n ≤ m) (x : H) :
    ‖(E.proj (Ico (-(n : ℝ)) n)).toClm x‖ ≤ ‖(E.proj (Ico (-(m : ℝ)) m)).toClm x‖ := by
  apply E.norm_proj_mono
  apply Ico_subset_Ico
  · exact neg_le_neg (Nat.cast_le.mpr hnm)
  · exact Nat.cast_le.mpr hnm

theorem norm_sq_proj_Ico_mono (E : ProjectionValuedMeasure H) (n m : ℕ)
    (hnm : n ≤ m) (x : H) :
    ‖(E.proj (Ico (-(n : ℝ)) n)).toClm x‖^2 ≤
    ‖(E.proj (Ico (-(m : ℝ)) m)).toClm x‖^2 := by
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_proj_Ico_mono E n m hnm x)

theorem proj_finite_sum (E : ProjectionValuedMeasure H) (N : ℕ) (f : ℕ → Set ℝ)
    (hf_disj : Pairwise (Disjoint on f))
    (hf_tail : ∀ k, N ≤ k → f k = ∅)
    (x : H) :
    Finset.sum (Finset.range N) (fun i => (E.proj (f i)).toClm x) =
    (E.proj (⋃ i, f i)).toClm x := by
  have htend := E.proj_iUnion_disjoint f hf_disj x
  have hstab : ∀ n, N ≤ n →
      Finset.sum (Finset.range n) (fun i => (E.proj (f i)).toClm x) =
      Finset.sum (Finset.range N) (fun i => (E.proj (f i)).toClm x) := by
    intro n hn
    rw [← Finset.sum_range_add_sum_Ico (h := hn)]
    suffices Finset.sum (Finset.Ico N n) (fun i => (E.proj (f i)).toClm x) = 0 by
      rw [this, add_zero]
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_Ico] at hk
    rw [hf_tail k hk.1, E.proj_empty]
    simp [OrthogonalProjection.zero]
  set target := Finset.sum (Finset.range N) (fun i => (E.proj (f i)).toClm x)
  have hconv : Filter.Tendsto (fun n => Finset.sum (Finset.range n)
      (fun i => (E.proj (f i)).toClm x)) Filter.atTop (nhds target) :=
    tendsto_atTop_of_eventually_const hstab
  exact tendsto_nhds_unique hconv htend

theorem proj_pair_add (E : ProjectionValuedMeasure H) {S T : Set ℝ}
    (hST : Disjoint S T) (x : H) :
    (E.proj (S ∪ T)).toClm x = (E.proj S).toClm x + (E.proj T).toClm x := by
  classical
  set f : ℕ → Set ℝ := fun k => if k = 0 then S else if k = 1 then T else ∅ with hf
  have hf0 : f 0 = S := by simp [hf]
  have hf1 : f 1 = T := by simp [hf]
  have hf_tail : ∀ k, 2 ≤ k → f k = ∅ := by
    intro k hk
    have h0 : k ≠ 0 := by omega
    have h1 : k ≠ 1 := by omega
    simp [hf, h0, h1]
  have hf_disj : Pairwise (Disjoint on f) := by
    intro i j hij
    simp only [Function.onFun, hf]
    rcases lt_or_ge i 2 with hi | hi
    · rcases lt_or_ge j 2 with hj | hj
      · interval_cases i <;> interval_cases j <;> simp_all [hST, hST.symm]
      · have hje : (if j = 0 then S else if j = 1 then T else ∅) = ∅ := by
          have h0 : j ≠ 0 := by omega
          have h1 : j ≠ 1 := by omega
          simp [h0, h1]
        rw [hje]
        exact Set.disjoint_iff_inter_eq_empty.mpr (Set.inter_empty _)
    · have hie : (if i = 0 then S else if i = 1 then T else ∅) = ∅ := by
        have h0 : i ≠ 0 := by omega
        have h1 : i ≠ 1 := by omega
        simp [h0, h1]
      rw [hie]
      exact Set.disjoint_iff_inter_eq_empty.mpr (Set.empty_inter _)
  have hunion : (⋃ i, f i) = S ∪ T := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_union, hf]
    constructor
    · rintro ⟨i, hi⟩
      split_ifs at hi with h0 h1
      · exact Or.inl hi
      · exact Or.inr hi
      · exact absurd hi (Set.notMem_empty y)
    · rintro (hS | hT)
      · exact ⟨0, by simp [hS]⟩
      · exact ⟨1, by simp [hT]⟩
  have hsum := proj_finite_sum E 2 f hf_disj hf_tail x
  rw [hunion] at hsum
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hf0, hf1] at hsum
  exact hsum.symm

theorem proj_compl (E : ProjectionValuedMeasure H) (S : Set ℝ) (x : H) :
    (E.proj Sᶜ).toClm x = x - (E.proj S).toClm x := by
  have hpair := proj_pair_add E (S := S) (T := Sᶜ) disjoint_compl_right x
  rw [Set.union_compl_self, E.proj_univ] at hpair
  simp only [OrthogonalProjection.id, ContinuousLinearMap.id_apply] at hpair
  rw [eq_comm, add_comm] at hpair
  exact eq_sub_of_add_eq hpair

theorem biUnion_range_disjointed_of_monotone {A : ℕ → Set ℝ} (h : Monotone A) (n : ℕ) :
    (⋃ k ∈ Finset.range (n + 1), disjointed A k) = A n := by
  have h1 : partialSups (disjointed A) n = partialSups A n := by
    rw [partialSups_disjointed]
  rw [h.partialSups_eq] at h1
  rw [← h1]
  simp only [partialSups_eq_biSup]
  ext x
  simp [Finset.mem_range]

theorem tendsto_proj_iUnion_of_monotone (E : ProjectionValuedMeasure H)
    {A : ℕ → Set ℝ} (hmono : Monotone A) (x : H) :
    Filter.Tendsto (fun n => (E.proj (A n)).toClm x) Filter.atTop
      (nhds ((E.proj (⋃ n, A n)).toClm x)) := by
  classical
  set B : ℕ → Set ℝ := disjointed A with hB
  have hBdisj : Pairwise (Disjoint on B) := disjoint_disjointed A
  have htend := E.proj_iUnion_disjoint B hBdisj x
  rw [show (⋃ i, B i) = ⋃ i, A i from iUnion_disjointed] at htend
  have hpart : ∀ n : ℕ, Finset.sum (Finset.range (n + 1))
      (fun i => (E.proj (B i)).toClm x) = (E.proj (A n)).toClm x := by
    intro n
    set g : ℕ → Set ℝ := fun k => if k < n + 1 then B k else ∅ with hg
    have hgdisj : Pairwise (Disjoint on g) := by
      intro i j hij
      simp only [Function.onFun, hg]
      split_ifs with hi hj hj
      · exact hBdisj hij
      · exact disjoint_empty _
      · exact Set.empty_disjoint _
      · exact disjoint_empty _
    have hgtail : ∀ k, n + 1 ≤ k → g k = ∅ := by
      intro k hk
      simp only [hg]
      rw [if_neg (by omega : ¬ k < n + 1)]
    have hgunion : (⋃ k, g k) = A n := by
      rw [← biUnion_range_disjointed_of_monotone hmono n]
      ext t
      simp only [Set.mem_iUnion, hg, Finset.mem_range]
      constructor
      · rintro ⟨k, hk⟩
        by_cases hlt : k < n + 1
        · rw [if_pos hlt] at hk
          exact ⟨k, hlt, hk⟩
        · rw [if_neg hlt] at hk
          exact absurd hk (Set.notMem_empty t)
      · rintro ⟨k, hlt, hk⟩
        exact ⟨k, by rw [if_pos hlt]; exact hk⟩
    have hfin := proj_finite_sum E (n + 1) g hgdisj hgtail x
    rw [hgunion] at hfin
    rw [← hfin]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [Finset.mem_range] at hk
    simp only [hg]
    rw [if_pos hk]
  have hshift : (fun n : ℕ => (E.proj (A n)).toClm x)
      = (fun n : ℕ => Finset.sum (Finset.range (n + 1))
          (fun i => (E.proj (B i)).toClm x)) := by
    funext n; exact (hpart n).symm
  rw [hshift]
  exact htend.comp (Filter.tendsto_atTop_atTop_of_monotone
    (fun a b h => by omega) (fun b => ⟨b, by omega⟩))

theorem tendsto_proj_iInter_of_antitone (E : ProjectionValuedMeasure H)
    {C : ℕ → Set ℝ} (hanti : Antitone C) (x : H) :
    Filter.Tendsto (fun n => (E.proj (C n)).toClm x) Filter.atTop
      (nhds ((E.proj (⋂ n, C n)).toClm x)) := by
  classical
  set A : ℕ → Set ℝ := fun n => C 0 \ C n with hA
  have hAmono : Monotone A := by
    intro i j hij
    simp only [hA]
    exact Set.diff_subset_diff_right (hanti hij)
  have hAunion : (⋃ n, A n) = C 0 \ (⋂ n, C n) := by
    simp only [hA, Set.diff_iInter]
  have hsplit : ∀ n : ℕ, (E.proj (C 0)).toClm x
      = (E.proj (C n)).toClm x + (E.proj (A n)).toClm x := by
    intro n
    have hsub : C n ⊆ C 0 := hanti (Nat.zero_le n)
    have hdisj : Disjoint (C n) (A n) := by
      simp only [hA]; exact Set.disjoint_sdiff_right
    have hun : C n ∪ A n = C 0 := by
      simp only [hA]; exact Set.union_diff_cancel' subset_rfl hsub
    have := proj_pair_add E hdisj x
    rw [hun] at this
    exact this
  have hsplit_lim : (E.proj (C 0)).toClm x
      = (E.proj (⋂ n, C n)).toClm x + (E.proj (⋃ n, A n)).toClm x := by
    have hsub : (⋂ n, C n) ⊆ C 0 := Set.iInter_subset _ 0
    have hdisj : Disjoint (⋂ n, C n) (C 0 \ (⋂ n, C n)) := Set.disjoint_sdiff_right
    have hun : (⋂ n, C n) ∪ (C 0 \ (⋂ n, C n)) = C 0 :=
      Set.union_diff_cancel' subset_rfl hsub
    have := proj_pair_add E hdisj x
    rw [hun] at this
    rw [hAunion]
    exact this
  have hbelow := tendsto_proj_iUnion_of_monotone E hAmono x
  have hrw : (fun n : ℕ => (E.proj (C n)).toClm x)
      = fun n : ℕ => (E.proj (C 0)).toClm x - (E.proj (A n)).toClm x := by
    funext n; rw [hsplit n]; abel
  have hlim : (E.proj (⋂ n, C n)).toClm x
      = (E.proj (C 0)).toClm x - (E.proj (⋃ n, A n)).toClm x := by
    rw [hsplit_lim]; abel
  rw [hrw, hlim]
  exact tendsto_const_nhds.sub hbelow

theorem norm_sq_proj_eq_sum (E : ProjectionValuedMeasure H) (N : ℕ) (f : ℕ → Set ℝ)
    (hf_disj : Pairwise (Disjoint on f))
    (hf_tail : ∀ k, N ≤ k → f k = ∅)
    (x : H) :
    ‖(E.proj (⋃ i, f i)).toClm x‖ * ‖(E.proj (⋃ i, f i)).toClm x‖ =
    Finset.sum (Finset.range N)
      (fun i => ‖(E.proj (f i)).toClm x‖ * ‖(E.proj (f i)).toClm x‖) := by
  rw [← proj_finite_sum E N f hf_disj hf_tail x]
  apply norm_sq_sum_orthogonal
  intro i hi j hj hij
  apply E.inner_proj_disjoint
  exact hf_disj hij

theorem dyadic_family_disjoint (n : ℕ) :
    Pairwise (Disjoint on (fun k : ℕ =>
      let ik := (-(n : ℤ) * 2^n + k : ℤ)
      Ico ((ik : ℝ) / (2^n : ℝ)) ((ik + 1 : ℝ) / (2^n : ℝ)))) := by
  intro i j hij
  simp only [Function.onFun]
  apply ico_dyadic_disjoint n
  omega

theorem dyadic_interval_subset (n : ℕ) (k : ℕ) (hk : k < 2 * n * 2^n) :
    Ico ((-(n : ℤ) * 2^n + k : ℤ) / (2^n : ℝ))
        (((-(n : ℤ) * 2^n + k : ℤ) + 1) / (2^n : ℝ)) ⊆
    Ico (-(n : ℝ)) (n : ℝ) := by
  intro t ⟨ht_lo, ht_hi⟩
  have h2n : (0 : ℝ) < 2^n := pow_pos two_pos n
  have hk_int : (k : ℤ) < 2 * (n : ℤ) * 2^n := by exact_mod_cast hk
  constructor
  · calc -(n : ℝ) = (-(n : ℤ) * 2^n : ℤ) / (2^n : ℝ) := by push_cast; field_simp
      _ ≤ (-(n : ℤ) * 2^n + k : ℤ) / (2^n : ℝ) := by
          apply div_le_div_of_nonneg_right _ h2n.le; push_cast; linarith
      _ ≤ t := ht_lo
  · have hk_bound : (-(n : ℤ) * 2^n + (k : ℤ) + 1 : ℤ) ≤ (n : ℤ) * 2^n := by
      have : (k : ℤ) + 1 ≤ 2 * (n : ℤ) * 2^n := by exact_mod_cast Nat.lt_iff_add_one_le.mp hk
      linarith
    calc t < ((-(n : ℤ) * 2^n + k : ℤ) + 1) / (2^n : ℝ) := ht_hi
      _ ≤ ((n : ℤ) * 2^n) / (2^n : ℝ) := by
          apply div_le_div_of_nonneg_right _ h2n.le; push_cast; exact_mod_cast hk_bound
      _ = (n : ℝ) := by push_cast; field_simp

def dyadicFamily (n : ℕ) (k : ℕ) : Set ℝ :=
  if k < 2 * n * 2^n then
    let ik := (-(n : ℤ) * 2^n + k : ℤ)
    Ico ((ik : ℝ) / (2^n : ℝ)) ((ik + 1 : ℝ) / (2^n : ℝ))
  else ∅

theorem dyadicFamily_tail (n : ℕ) (k : ℕ) (hk : 2 * n * 2^n ≤ k) :
    dyadicFamily n k = ∅ := by
  simp [dyadicFamily, not_lt.mpr hk]

theorem dyadicFamily_eq (n : ℕ) (k : ℕ) (hk : k < 2 * n * 2^n) :
    dyadicFamily n k =
      let ik := (-(n : ℤ) * 2^n + k : ℤ)
      Ico ((ik : ℝ) / (2^n : ℝ)) ((ik + 1 : ℝ) / (2^n : ℝ)) := by
  simp [dyadicFamily, hk]

theorem dyadicFamily_disjoint (n : ℕ) :
    Pairwise (Disjoint on dyadicFamily n) := by
  intro i j hij
  simp only [Function.onFun, dyadicFamily]
  split_ifs with hi hj hj
  · exact ico_dyadic_disjoint n _ _ (by omega)
  · exact disjoint_empty _
  · exact Set.empty_disjoint _
  · exact disjoint_empty _

theorem dyadicFamily_iUnion_eq (n : ℕ) :
    ⋃ k, dyadicFamily n k = Ico (-(n : ℝ)) (n : ℝ) := by
  ext t
  simp only [Set.mem_iUnion, Set.mem_Ico]
  constructor
  · rintro ⟨k, hk_mem⟩
    simp only [dyadicFamily] at hk_mem
    split_ifs at hk_mem with hk
    · exact dyadic_interval_subset n k hk hk_mem
    · simp at hk_mem
  · rintro ⟨ht_lo, ht_hi⟩
    have h2n : (0 : ℝ) < 2^n := pow_pos two_pos n
    set j := ⌊t * (2^n : ℝ)⌋ with hj_def
    have hj_lo : (j : ℝ) ≤ t * 2^n := Int.floor_le _
    have hj_hi : t * 2^n < j + 1 := Int.lt_floor_add_one _
    have hj_range_lo : -(n : ℤ) * 2^n ≤ j := by
      rw [hj_def]
      apply Int.le_floor.mpr
      have : (↑(-(n : ℤ) * (2 : ℤ)^n) : ℝ) = -(n : ℝ) * 2^n := by push_cast; ring
      rw [this]
      exact mul_le_mul_of_nonneg_right ht_lo h2n.le
    have hj_range_hi : j < (n : ℤ) * 2^n := by
      rw [hj_def]
      apply Int.floor_lt.mpr
      have : (↑((n : ℤ) * (2 : ℤ)^n) : ℝ) = (n : ℝ) * 2^n := by push_cast; ring
      rw [this]
      exact mul_lt_mul_of_pos_right ht_hi h2n
    have hk_nn : 0 ≤ j + (n : ℤ) * 2^n := by linarith
    set k := (j + (n : ℤ) * 2^n).toNat
    have hk_eq : (k : ℤ) = j + (n : ℤ) * 2^n := Int.toNat_of_nonneg hk_nn
    have hk_lt : k < 2 * n * 2^n := by
      have : (k : ℤ) < 2 * (n : ℤ) * 2^n := by rw [hk_eq]; linarith
      exact_mod_cast this
    refine ⟨k, ?_⟩
    rw [dyadicFamily_eq n k hk_lt]
    simp only
    have hik_eq : (-(n : ℤ) * 2^n + (k : ℤ)) = j := by rw [hk_eq]; ring
    constructor
    ·
      have ht_ge : (j : ℝ) / 2^n ≤ t := (div_le_iff₀ h2n).mpr hj_lo
      calc ((-(n : ℤ) * 2^n + (k : ℤ) : ℤ) : ℝ) / (2 : ℝ)^n
          = (j : ℝ) / 2^n := by congr 1; exact_mod_cast hik_eq
        _ ≤ t := ht_ge
    ·
      have ht_lt : t < ((j : ℝ) + 1) / 2^n := (lt_div_iff₀ h2n).mpr hj_hi
      calc t < ((j : ℝ) + 1) / 2^n := ht_lt
        _ = (((-(n : ℤ) * 2^n + (k : ℤ) : ℤ) : ℝ) + 1) / (2 : ℝ)^n := by
            congr 1; exact_mod_cast (show (j : ℤ) + 1 = -(n : ℤ) * 2^n + (k : ℤ) + 1 by omega)

theorem sum_norm_sq_eq_proj_norm_sq (E : ProjectionValuedMeasure H) (n : ℕ) (x : H) :
    Finset.sum (Finset.range (2 * n * 2^n))
      (fun k => let ik := (-(n : ℤ) * 2^n + k : ℤ)
                let int := Ico ((ik : ℝ) / 2^n) ((ik + 1 : ℝ) / 2^n)
                ‖(E.proj int).toClm x‖ * ‖(E.proj int).toClm x‖)
    = ‖(E.proj (Ico (-(n : ℝ)) n)).toClm x‖ * ‖(E.proj (Ico (-(n : ℝ)) n)).toClm x‖ := by
  have hkey := norm_sq_proj_eq_sum E (2 * n * 2^n) (dyadicFamily n)
    (dyadicFamily_disjoint n) (dyadicFamily_tail n) x
  rw [dyadicFamily_iUnion_eq n] at hkey
  suffices hsums : Finset.sum (Finset.range (2 * n * 2^n))
      (fun k => ‖(E.proj (dyadicFamily n k)).toClm x‖ *
                ‖(E.proj (dyadicFamily n k)).toClm x‖) =
    Finset.sum (Finset.range (2 * n * 2^n))
      (fun k => let ik := (-(n : ℤ) * 2^n + k : ℤ)
                let int := Ico ((ik : ℝ) / 2^n) ((ik + 1 : ℝ) / 2^n)
                ‖(E.proj int).toClm x‖ * ‖(E.proj int).toClm x‖) by
    rw [← hsums]; exact hkey.symm
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [dyadicFamily_eq n k hk]

theorem hasSum_norm_sq_proj (E : ProjectionValuedMeasure H) (f : ℕ → Set ℝ)
    (hf_disj : Pairwise (Disjoint on f)) (x : H) :
    HasSum (fun i => ‖(E.proj (f i)).toClm x‖ * ‖(E.proj (f i)).toClm x‖)
      (‖(E.proj (⋃ i, f i)).toClm x‖ * ‖(E.proj (⋃ i, f i)).toClm x‖) := by
  have htend := E.proj_iUnion_disjoint f hf_disj x
  have hcont : Continuous (fun v : H => ‖v‖ * ‖v‖) :=
    continuous_norm.mul continuous_norm
  have hnorm_tend : Filter.Tendsto
      (fun n => ‖Finset.sum (Finset.range n) (fun i => (E.proj (f i)).toClm x)‖ *
                ‖Finset.sum (Finset.range n) (fun i => (E.proj (f i)).toClm x)‖)
      Filter.atTop
      (nhds (‖(E.proj (⋃ i, f i)).toClm x‖ * ‖(E.proj (⋃ i, f i)).toClm x‖)) :=
    hcont.continuousAt.tendsto.comp htend
  have hpyth : ∀ n, ‖Finset.sum (Finset.range n) (fun i => (E.proj (f i)).toClm x)‖ *
      ‖Finset.sum (Finset.range n) (fun i => (E.proj (f i)).toClm x)‖ =
      Finset.sum (Finset.range n) (fun i => ‖(E.proj (f i)).toClm x‖ * ‖(E.proj (f i)).toClm x‖) := by
    intro n
    apply norm_sq_sum_orthogonal
    intro i _ j _ hij
    exact E.inner_proj_disjoint _ _ (hf_disj hij) x x
  have htend_sum : Filter.Tendsto
      (fun n => Finset.sum (Finset.range n)
        (fun i => ‖(E.proj (f i)).toClm x‖ * ‖(E.proj (f i)).toClm x‖))
      Filter.atTop
      (nhds (‖(E.proj (⋃ i, f i)).toClm x‖ * ‖(E.proj (⋃ i, f i)).toClm x‖)) := by
    have : (fun n => Finset.sum (Finset.range n)
        (fun i => ‖(E.proj (f i)).toClm x‖ * ‖(E.proj (f i)).toClm x‖)) =
      (fun n => ‖Finset.sum (Finset.range n) (fun i => (E.proj (f i)).toClm x)‖ *
                ‖Finset.sum (Finset.range n) (fun i => (E.proj (f i)).toClm x)‖) :=
      funext (fun n => (hpyth n).symm)
    rw [this]
    exact hnorm_tend
  exact (hasSum_iff_tendsto_nat_of_nonneg
    (fun i => mul_self_nonneg _) _).mpr htend_sum

private def scalarPVMSetFn (E : ProjectionValuedMeasure H) (x : H) :
    ∀ (S : Set ℝ), MeasurableSet S → ENNReal :=
  fun S _ => ENNReal.ofReal (‖(E.proj S).toClm x‖ * ‖(E.proj S).toClm x‖)

private theorem scalarPVMSetFn_empty (E : ProjectionValuedMeasure H) (x : H) :
    scalarPVMSetFn E x ∅ MeasurableSet.empty = 0 := by
  simp only [scalarPVMSetFn]
  rw [E.proj_empty]
  simp [OrthogonalProjection.zero, ENNReal.ofReal_eq_zero]

private theorem scalarPVMSetFn_iUnion (E : ProjectionValuedMeasure H) (x : H) :
    ∀ ⦃f : ℕ → Set ℝ⦄ (hf : ∀ i, MeasurableSet (f i)),
      Pairwise (Disjoint on f) →
      scalarPVMSetFn E x (⋃ i, f i) (MeasurableSet.iUnion hf) =
      ∑' i, scalarPVMSetFn E x (f i) (hf i) := by
  intro g hg hg_disj
  simp only [scalarPVMSetFn]
  have hhas := hasSum_norm_sq_proj E g hg_disj x
  set F : ℕ → ℝ := fun i =>
    ‖(E.proj (g i)).toClm x‖ * ‖(E.proj (g i)).toClm x‖ with hF_def
  calc ENNReal.ofReal (‖(E.proj (⋃ i, g i)).toClm x‖ *
        ‖(E.proj (⋃ i, g i)).toClm x‖)
      = ENNReal.ofReal (∑' i, F i) := by rw [hhas.tsum_eq]
    _ = ∑' i, ENNReal.ofReal (F i) :=
        ENNReal.ofReal_tsum_of_nonneg (fun n => mul_self_nonneg _) hhas.summable

noncomputable def scalarPVMMeasure (E : ProjectionValuedMeasure H) (x : H) :
    MeasureTheory.Measure ℝ :=
  Measure.ofMeasurable (scalarPVMSetFn E x)
    (scalarPVMSetFn_empty E x) (scalarPVMSetFn_iUnion E x)

theorem scalarPVMMeasure_apply (E : ProjectionValuedMeasure H) (x : H)
    (S : Set ℝ) (hS : MeasurableSet S) :
    scalarPVMMeasure E x S =
    ENNReal.ofReal (‖(E.proj S).toClm x‖ * ‖(E.proj S).toClm x‖) := by
  unfold scalarPVMMeasure
  rw [Measure.ofMeasurable_apply S hS]
  rfl

theorem scalarPVMMeasure_eq_re_inner (E : ProjectionValuedMeasure H) (x : H)
    (S : Set ℝ) (hS : MeasurableSet S) :
    scalarPVMMeasure E x S =
    ENNReal.ofReal (RCLike.re (@inner ℂ H _ x ((E.proj S).toClm x))) := by
  rw [scalarPVMMeasure_apply E x S hS]
  congr 1
  calc ‖(E.proj S).toClm x‖ * ‖(E.proj S).toClm x‖
      = RCLike.re (@inner ℂ H _ ((E.proj S).toClm x) ((E.proj S).toClm x)) := by
        rw [inner_self_eq_norm_mul_norm]
    _ = RCLike.re (@inner ℂ H _ x ((E.proj S).toClm ((E.proj S).toClm x))) := by
        rw [(E.proj S).self_adjoint]
    _ = RCLike.re (@inner ℂ H _ x ((E.proj S).toClm x)) := by
        rw [(E.proj S).apply_apply]

theorem scalarPVMMeasure_smul (E : ProjectionValuedMeasure H) (c : ℂ) (x : H)
    (S : Set ℝ) (hS : MeasurableSet S) :
    scalarPVMMeasure E (c • x) S =
    ENNReal.ofReal (‖c‖ * ‖c‖) * scalarPVMMeasure E x S := by
  rw [scalarPVMMeasure_apply E (c • x) S hS, scalarPVMMeasure_apply E x S hS,
    ← ENNReal.ofReal_mul (mul_nonneg (norm_nonneg c) (norm_nonneg c))]
  congr 1
  simp only [map_smul, norm_smul]
  ring

theorem scalarPVMMeasure_parallelogram (E : ProjectionValuedMeasure H) (x y : H)
    (S : Set ℝ) (hS : MeasurableSet S) :
    scalarPVMMeasure E (x + y) S + scalarPVMMeasure E (x - y) S =
    2 * (scalarPVMMeasure E x S + scalarPVMMeasure E y S) := by
  rw [scalarPVMMeasure_apply E (x + y) S hS, scalarPVMMeasure_apply E (x - y) S hS,
      scalarPVMMeasure_apply E x S hS, scalarPVMMeasure_apply E y S hS]
  simp only [map_add, map_sub]
  rw [← ENNReal.ofReal_add (mul_self_nonneg _) (mul_self_nonneg _),
      parallelogram_law_with_norm_mul ℂ,
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
      ENNReal.ofReal_ofNat,
      ENNReal.ofReal_add (mul_self_nonneg _) (mul_self_nonneg _)]

theorem inner_proj_collapse (E : ProjectionValuedMeasure H) (x y : H) (S : Set ℝ) :
    @inner ℂ H _ x ((E.proj S).toClm y) =
    @inner ℂ H _ ((E.proj S).toClm x) ((E.proj S).toClm y) := by
  rw [(E.proj S).self_adjoint x ((E.proj S).toClm y), (E.proj S).apply_apply y]

theorem inner_proj_eq_polarization (E : ProjectionValuedMeasure H) (x y : H)
    (S : Set ℝ) :
    @inner ℂ H _ x ((E.proj S).toClm y) =
    ((‖(E.proj S).toClm (x + y)‖ : ℂ) ^ 2 - (‖(E.proj S).toClm (x - y)‖ : ℂ) ^ 2 +
      ((‖(E.proj S).toClm (x - Complex.I • y)‖ : ℂ) ^ 2 -
        (‖(E.proj S).toClm (x + Complex.I • y)‖ : ℂ) ^ 2) * Complex.I) / 4 := by
  rw [inner_proj_collapse E x y S,
      inner_eq_sum_norm_sq_div_four ((E.proj S).toClm x) ((E.proj S).toClm y)]
  simp only [map_add, map_sub, map_smul]
  rfl

theorem scalarPVMMeasure_polarization (E : ProjectionValuedMeasure H) (x y : H)
    (S : Set ℝ) (hS : MeasurableSet S) :
    @inner ℂ H _ x ((E.proj S).toClm y) =
    (((scalarPVMMeasure E (x + y) S).toReal : ℂ) -
        ((scalarPVMMeasure E (x - y) S).toReal : ℂ) +
      (((scalarPVMMeasure E (x - Complex.I • y) S).toReal : ℂ) -
        ((scalarPVMMeasure E (x + Complex.I • y) S).toReal : ℂ)) * Complex.I) / 4 := by
  have hμ : ∀ v : H, (scalarPVMMeasure E v S).toReal = ‖(E.proj S).toClm v‖ ^ 2 := by
    intro v
    rw [scalarPVMMeasure_apply E v S hS, ENNReal.toReal_ofReal (mul_self_nonneg _)]
    ring
  rw [inner_proj_eq_polarization E x y S, hμ (x + y), hμ (x - y),
      hμ (x - Complex.I • y), hμ (x + Complex.I • y)]
  push_cast
  ring

theorem inner_proj_conj_symm (E : ProjectionValuedMeasure H) (x y : H) (S : Set ℝ) :
    @inner ℂ H _ y ((E.proj S).toClm x) =
    (starRingEnd ℂ) (@inner ℂ H _ x ((E.proj S).toClm y)) := by
  rw [inner_conj_symm ((E.proj S).toClm y) x, (E.proj S).self_adjoint y x]

theorem inner_proj_pair_add (E : ProjectionValuedMeasure H) {S T : Set ℝ}
    (hST : Disjoint S T) (x y : H) :
    @inner ℂ H _ x ((E.proj (S ∪ T)).toClm y) =
    @inner ℂ H _ x ((E.proj S).toClm y) + @inner ℂ H _ x ((E.proj T).toClm y) := by
  rw [proj_pair_add E hST y, inner_add_right]

theorem hasSum_inner_proj (E : ProjectionValuedMeasure H) (f : ℕ → Set ℝ)
    (hf_disj : Pairwise (Disjoint on f)) (x y : H) :
    HasSum (fun i => @inner ℂ H _ x ((E.proj (f i)).toClm y))
      (@inner ℂ H _ x ((E.proj (⋃ i, f i)).toClm y)) := by
  have hA := Complex.hasSum_ofReal.mpr (hasSum_norm_sq_proj E f hf_disj (x + y))
  have hB := Complex.hasSum_ofReal.mpr (hasSum_norm_sq_proj E f hf_disj (x - y))
  have hC := Complex.hasSum_ofReal.mpr
    (hasSum_norm_sq_proj E f hf_disj (x - Complex.I • y))
  have hD := Complex.hasSum_ofReal.mpr
    (hasSum_norm_sq_proj E f hf_disj (x + Complex.I • y))
  have hcomb := (((hA.sub hB).add ((hC.sub hD).mul_right Complex.I)).div_const 4)
  convert hcomb using 2 with i
  · rw [inner_proj_eq_polarization E x y (f i)]; push_cast; ring
  · rw [inner_proj_eq_polarization E x y (⋃ i, f i)]; push_cast; ring

private noncomputable def offDiagSetFn (E : ProjectionValuedMeasure H) (x y : H) :
    Set ℝ → ℂ :=
  fun S =>
    letI := Classical.propDecidable (MeasurableSet S)
    if MeasurableSet S then @inner ℂ H _ x ((E.proj S).toClm y) else 0

private theorem offDiagSetFn_empty (E : ProjectionValuedMeasure H) (x y : H) :
    offDiagSetFn E x y ∅ = 0 := by
  unfold offDiagSetFn
  rw [if_pos MeasurableSet.empty, E.proj_empty]
  simp [OrthogonalProjection.zero, inner_zero_right]

private theorem offDiagSetFn_not_measurable (E : ProjectionValuedMeasure H) (x y : H)
    {S : Set ℝ} (hS : ¬ MeasurableSet S) : offDiagSetFn E x y S = 0 := by
  unfold offDiagSetFn
  rw [if_neg hS]

private theorem offDiagSetFn_apply (E : ProjectionValuedMeasure H) (x y : H)
    {S : Set ℝ} (hS : MeasurableSet S) :
    offDiagSetFn E x y S = @inner ℂ H _ x ((E.proj S).toClm y) := by
  unfold offDiagSetFn
  rw [if_pos hS]

private theorem offDiagSetFn_iUnion (E : ProjectionValuedMeasure H) (x y : H)
    {f : ℕ → Set ℝ} (hf : ∀ i, MeasurableSet (f i)) (hf_disj : Pairwise (Disjoint on f)) :
    HasSum (fun i => offDiagSetFn E x y (f i)) (offDiagSetFn E x y (⋃ i, f i)) := by
  rw [offDiagSetFn_apply E x y (MeasurableSet.iUnion hf)]
  have hfun : (fun i => offDiagSetFn E x y (f i))
            = (fun i => @inner ℂ H _ x ((E.proj (f i)).toClm y)) := by
    funext i
    exact offDiagSetFn_apply E x y (hf i)
  rw [hfun]
  exact hasSum_inner_proj E f hf_disj x y

noncomputable def offDiagComplexMeasure (E : ProjectionValuedMeasure H) (x y : H) :
    MeasureTheory.ComplexMeasure ℝ where
  measureOf' := offDiagSetFn E x y
  empty' := offDiagSetFn_empty E x y
  not_measurable' _ hS := offDiagSetFn_not_measurable E x y hS
  m_iUnion' _ hf hf_disj := offDiagSetFn_iUnion E x y hf hf_disj

theorem offDiagComplexMeasure_apply (E : ProjectionValuedMeasure H) (x y : H)
    {S : Set ℝ} (hS : MeasurableSet S) :
    offDiagComplexMeasure E x y S = @inner ℂ H _ x ((E.proj S).toClm y) :=
  offDiagSetFn_apply E x y hS

theorem offDiagComplexMeasure_apply_eq_scalarMeasure (E : ProjectionValuedMeasure H)
    (x y : H) {S : Set ℝ} (hS : MeasurableSet S) :
    offDiagComplexMeasure E x y S = scalarMeasure E x y S :=
  offDiagComplexMeasure_apply E x y hS

theorem scalarPVMMeasure_empty (E : ProjectionValuedMeasure H) (x : H) :
    scalarPVMMeasure E x ∅ = 0 :=
  measure_empty

theorem scalarPVMMeasure_univ (E : ProjectionValuedMeasure H) (x : H) :
    scalarPVMMeasure E x univ = ENNReal.ofReal (‖x‖ * ‖x‖) := by
  rw [scalarPVMMeasure_apply E x univ MeasurableSet.univ]
  congr 1
  have : E.proj univ = OrthogonalProjection.id := E.proj_univ
  rw [this]
  simp [OrthogonalProjection.id]

instance scalarPVMMeasure_isFiniteMeasure (E : ProjectionValuedMeasure H) (x : H) :
    IsFiniteMeasure (scalarPVMMeasure E x) where
  measure_univ_lt_top := by
    rw [scalarPVMMeasure_univ]
    exact ENNReal.ofReal_lt_top

noncomputable def offDiagIntegral (E : ProjectionValuedMeasure H) (f : ℝ → ℂ) (x y : H) :
    ℂ :=
  ((∫ t, f t ∂(scalarPVMMeasure E (x + y))) - (∫ t, f t ∂(scalarPVMMeasure E (x - y)))
      + ((∫ t, f t ∂(scalarPVMMeasure E (x - Complex.I • y)))
          - (∫ t, f t ∂(scalarPVMMeasure E (x + Complex.I • y)))) * Complex.I) / 4

theorem offDiagIntegral_indicator (E : ProjectionValuedMeasure H) (x y : H)
    {S : Set ℝ} (hS : MeasurableSet S) :
    offDiagIntegral E (fun t => S.indicator (fun _ => (1 : ℂ)) t) x y =
    @inner ℂ H _ x ((E.proj S).toClm y) := by
  have hint : ∀ v : H,
      (∫ t, S.indicator (fun _ => (1 : ℂ)) t ∂(scalarPVMMeasure E v))
        = ((scalarPVMMeasure E v S).toReal : ℂ) := by
    intro v
    rw [integral_indicator_const (1 : ℂ) hS, MeasureTheory.measureReal_def]
    show (((scalarPVMMeasure E v) S).toReal • (1 : ℂ)) =
      (((scalarPVMMeasure E v) S).toReal : ℂ)
    simp [RCLike.real_smul_eq_coe_mul]
  simp only [offDiagIntegral, hint]
  exact (scalarPVMMeasure_polarization E x y S hS).symm

theorem offDiagIntegral_indicator_eq_measure (E : ProjectionValuedMeasure H) (x y : H)
    {S : Set ℝ} (hS : MeasurableSet S) :
    offDiagIntegral E (fun t => S.indicator (fun _ => (1 : ℂ)) t) x y =
    offDiagComplexMeasure E x y S := by
  rw [offDiagIntegral_indicator E x y hS, offDiagComplexMeasure_apply E x y hS]

theorem offDiagIntegral_smul (E : ProjectionValuedMeasure H) (c : ℂ) (f : ℝ → ℂ)
    (x y : H) :
    offDiagIntegral E (fun t => c • f t) x y = c • offDiagIntegral E f x y := by
  simp only [offDiagIntegral]
  rw [integral_smul c f, integral_smul c f, integral_smul c f, integral_smul c f]
  simp only [smul_eq_mul]
  ring

theorem offDiagIntegral_zero (E : ProjectionValuedMeasure H) (x y : H) :
    offDiagIntegral E (fun _ => (0 : ℂ)) x y = 0 := by
  unfold offDiagIntegral
  simp [integral_zero]

theorem offDiagIntegral_indicator_add_right (E : ProjectionValuedMeasure H)
    (x y₁ y₂ : H) {S : Set ℝ} (hS : MeasurableSet S) :
    offDiagIntegral E (fun t => S.indicator (fun _ => (1 : ℂ)) t) x (y₁ + y₂) =
    offDiagIntegral E (fun t => S.indicator (fun _ => (1 : ℂ)) t) x y₁ +
    offDiagIntegral E (fun t => S.indicator (fun _ => (1 : ℂ)) t) x y₂ := by
  rw [offDiagIntegral_indicator E x (y₁ + y₂) hS, offDiagIntegral_indicator E x y₁ hS,
      offDiagIntegral_indicator E x y₂ hS, map_add, inner_add_right]

theorem offDiagIntegral_indicator_smul_right (E : ProjectionValuedMeasure H)
    (c : ℂ) (x y : H) {S : Set ℝ} (hS : MeasurableSet S) :
    offDiagIntegral E (fun t => S.indicator (fun _ => (1 : ℂ)) t) x (c • y) =
    c • offDiagIntegral E (fun t => S.indicator (fun _ => (1 : ℂ)) t) x y := by
  rw [offDiagIntegral_indicator E x (c • y) hS, offDiagIntegral_indicator E x y hS,
      map_smul, inner_smul_right, smul_eq_mul]

theorem offDiagIntegral_indicator_conj_symm (E : ProjectionValuedMeasure H) (x y : H)
    {S : Set ℝ} (hS : MeasurableSet S) :
    offDiagIntegral E (fun t => S.indicator (fun _ => (1 : ℂ)) t) y x =
    (starRingEnd ℂ) (offDiagIntegral E (fun t => S.indicator (fun _ => (1 : ℂ)) t) x y) := by
  rw [offDiagIntegral_indicator E y x hS, offDiagIntegral_indicator E x y hS]
  exact inner_proj_conj_symm E x y S

theorem offDiagIntegral_indicator_add_left (E : ProjectionValuedMeasure H)
    (x₁ x₂ y : H) {S : Set ℝ} (hS : MeasurableSet S) :
    offDiagIntegral E (fun t => S.indicator (fun _ => (1 : ℂ)) t) (x₁ + x₂) y =
    offDiagIntegral E (fun t => S.indicator (fun _ => (1 : ℂ)) t) x₁ y +
    offDiagIntegral E (fun t => S.indicator (fun _ => (1 : ℂ)) t) x₂ y := by
  rw [offDiagIntegral_indicator E (x₁ + x₂) y hS, offDiagIntegral_indicator E x₁ y hS,
      offDiagIntegral_indicator E x₂ y hS, inner_add_left]

theorem offDiagIntegral_indicator_smul_left (E : ProjectionValuedMeasure H)
    (c : ℂ) (x y : H) {S : Set ℝ} (hS : MeasurableSet S) :
    offDiagIntegral E (fun t => S.indicator (fun _ => (1 : ℂ)) t) (c • x) y =
    (starRingEnd ℂ) c • offDiagIntegral E (fun t => S.indicator (fun _ => (1 : ℂ)) t) x y := by
  rw [offDiagIntegral_indicator E (c • x) y hS, offDiagIntegral_indicator E x y hS,
      inner_smul_left, smul_eq_mul]

theorem scalarPVMMeasure_smul_measure (E : ProjectionValuedMeasure H) (c : ℂ) (x : H) :
    scalarPVMMeasure E (c • x) =
    (ENNReal.ofReal (‖c‖ * ‖c‖)) • scalarPVMMeasure E x := by
  ext S hS
  rw [Measure.smul_apply, smul_eq_mul, scalarPVMMeasure_smul E c x S hS]

theorem integral_scalarPVMMeasure_smul (E : ProjectionValuedMeasure H) (c : ℂ) (x : H)
    (f : ℝ → ℂ) :
    ∫ t, f t ∂(scalarPVMMeasure E (c • x)) =
      (‖c‖ * ‖c‖ : ℝ) • ∫ t, f t ∂(scalarPVMMeasure E x) := by
  rw [scalarPVMMeasure_smul_measure E c x, integral_smul_measure]
  congr 1
  exact ENNReal.toReal_ofReal (by positivity)

theorem scalarPVMMeasure_integrable_of_bounded (E : ProjectionValuedMeasure H) (v : H)
    {f : ℝ → ℂ} {C : ℝ} (hf_meas : AEStronglyMeasurable f (scalarPVMMeasure E v))
    (hf_bdd : ∀ t, ‖f t‖ ≤ C) :
    Integrable f (scalarPVMMeasure E v) :=
  (integrable_const C).mono' hf_meas (Filter.Eventually.of_forall hf_bdd)

theorem scalarPVMMeasure_parallelogram_measure (E : ProjectionValuedMeasure H) (x y : H) :
    scalarPVMMeasure E (x + y) + scalarPVMMeasure E (x - y) =
    (2 : ENNReal) • (scalarPVMMeasure E x + scalarPVMMeasure E y) := by
  ext S hS
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  exact scalarPVMMeasure_parallelogram E x y S hS

theorem integral_scalarPVMMeasure_parallelogram (E : ProjectionValuedMeasure H)
    (x y : H) (f : ℝ → ℂ)
    (h₁ : Integrable f (scalarPVMMeasure E (x + y)))
    (h₂ : Integrable f (scalarPVMMeasure E (x - y)))
    (h₃ : Integrable f (scalarPVMMeasure E x))
    (h₄ : Integrable f (scalarPVMMeasure E y)) :
    (∫ t, f t ∂(scalarPVMMeasure E (x + y))) + (∫ t, f t ∂(scalarPVMMeasure E (x - y))) =
    2 * ((∫ t, f t ∂(scalarPVMMeasure E x)) + (∫ t, f t ∂(scalarPVMMeasure E y))) := by
  rw [← integral_add_measure h₁ h₂, scalarPVMMeasure_parallelogram_measure E x y,
      integral_smul_measure, ← integral_add_measure h₃ h₄, ENNReal.toReal_ofNat]
  rw [two_smul (R := ℝ), two_mul]

theorem integral_scalarPVMMeasure_parallelogram_of_bounded (E : ProjectionValuedMeasure H)
    (x y : H) {f : ℝ → ℂ} {C : ℝ} (hf_meas : Measurable f) (hf_bdd : ∀ t, ‖f t‖ ≤ C) :
    (∫ t, f t ∂(scalarPVMMeasure E (x + y))) + (∫ t, f t ∂(scalarPVMMeasure E (x - y))) =
    2 * ((∫ t, f t ∂(scalarPVMMeasure E x)) + (∫ t, f t ∂(scalarPVMMeasure E y))) :=
  integral_scalarPVMMeasure_parallelogram E x y f
    (scalarPVMMeasure_integrable_of_bounded E _ hf_meas.aestronglyMeasurable hf_bdd)
    (scalarPVMMeasure_integrable_of_bounded E _ hf_meas.aestronglyMeasurable hf_bdd)
    (scalarPVMMeasure_integrable_of_bounded E _ hf_meas.aestronglyMeasurable hf_bdd)
    (scalarPVMMeasure_integrable_of_bounded E _ hf_meas.aestronglyMeasurable hf_bdd)

theorem offDiagIntegral_add (E : ProjectionValuedMeasure H) (f g : ℝ → ℂ) (x y : H)
    (hf₁ : Integrable f (scalarPVMMeasure E (x + y)))
    (hg₁ : Integrable g (scalarPVMMeasure E (x + y)))
    (hf₂ : Integrable f (scalarPVMMeasure E (x - y)))
    (hg₂ : Integrable g (scalarPVMMeasure E (x - y)))
    (hf₃ : Integrable f (scalarPVMMeasure E (x - Complex.I • y)))
    (hg₃ : Integrable g (scalarPVMMeasure E (x - Complex.I • y)))
    (hf₄ : Integrable f (scalarPVMMeasure E (x + Complex.I • y)))
    (hg₄ : Integrable g (scalarPVMMeasure E (x + Complex.I • y))) :
    offDiagIntegral E (fun t => f t + g t) x y =
    offDiagIntegral E f x y + offDiagIntegral E g x y := by
  simp only [offDiagIntegral]
  rw [integral_add hf₁ hg₁, integral_add hf₂ hg₂, integral_add hf₃ hg₃,
      integral_add hf₄ hg₄]
  ring

theorem offDiagIntegral_sub (E : ProjectionValuedMeasure H) (f g : ℝ → ℂ) (x y : H)
    (hf₁ : Integrable f (scalarPVMMeasure E (x + y)))
    (hg₁ : Integrable g (scalarPVMMeasure E (x + y)))
    (hf₂ : Integrable f (scalarPVMMeasure E (x - y)))
    (hg₂ : Integrable g (scalarPVMMeasure E (x - y)))
    (hf₃ : Integrable f (scalarPVMMeasure E (x - Complex.I • y)))
    (hg₃ : Integrable g (scalarPVMMeasure E (x - Complex.I • y)))
    (hf₄ : Integrable f (scalarPVMMeasure E (x + Complex.I • y)))
    (hg₄ : Integrable g (scalarPVMMeasure E (x + Complex.I • y))) :
    offDiagIntegral E (fun t => f t - g t) x y =
    offDiagIntegral E f x y - offDiagIntegral E g x y := by
  simp only [offDiagIntegral]
  rw [integral_sub hf₁ hg₁, integral_sub hf₂ hg₂, integral_sub hf₃ hg₃,
      integral_sub hf₄ hg₄]
  ring

theorem offDiagIntegral_add_of_bounded (E : ProjectionValuedMeasure H) (f g : ℝ → ℂ)
    (x y : H) {Cf Cg : ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_bdd : ∀ t, ‖f t‖ ≤ Cf) (hg_bdd : ∀ t, ‖g t‖ ≤ Cg) :
    offDiagIntegral E (fun t => f t + g t) x y =
    offDiagIntegral E f x y + offDiagIntegral E g x y :=
  offDiagIntegral_add E f g x y
    (scalarPVMMeasure_integrable_of_bounded E _ hf_meas.aestronglyMeasurable hf_bdd)
    (scalarPVMMeasure_integrable_of_bounded E _ hg_meas.aestronglyMeasurable hg_bdd)
    (scalarPVMMeasure_integrable_of_bounded E _ hf_meas.aestronglyMeasurable hf_bdd)
    (scalarPVMMeasure_integrable_of_bounded E _ hg_meas.aestronglyMeasurable hg_bdd)
    (scalarPVMMeasure_integrable_of_bounded E _ hf_meas.aestronglyMeasurable hf_bdd)
    (scalarPVMMeasure_integrable_of_bounded E _ hg_meas.aestronglyMeasurable hg_bdd)
    (scalarPVMMeasure_integrable_of_bounded E _ hf_meas.aestronglyMeasurable hf_bdd)
    (scalarPVMMeasure_integrable_of_bounded E _ hg_meas.aestronglyMeasurable hg_bdd)

theorem offDiagIntegral_sub_of_bounded (E : ProjectionValuedMeasure H) (f g : ℝ → ℂ)
    (x y : H) {Cf Cg : ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_bdd : ∀ t, ‖f t‖ ≤ Cf) (hg_bdd : ∀ t, ‖g t‖ ≤ Cg) :
    offDiagIntegral E (fun t => f t - g t) x y =
    offDiagIntegral E f x y - offDiagIntegral E g x y :=
  offDiagIntegral_sub E f g x y
    (scalarPVMMeasure_integrable_of_bounded E _ hf_meas.aestronglyMeasurable hf_bdd)
    (scalarPVMMeasure_integrable_of_bounded E _ hg_meas.aestronglyMeasurable hg_bdd)
    (scalarPVMMeasure_integrable_of_bounded E _ hf_meas.aestronglyMeasurable hf_bdd)
    (scalarPVMMeasure_integrable_of_bounded E _ hg_meas.aestronglyMeasurable hg_bdd)
    (scalarPVMMeasure_integrable_of_bounded E _ hf_meas.aestronglyMeasurable hf_bdd)
    (scalarPVMMeasure_integrable_of_bounded E _ hg_meas.aestronglyMeasurable hg_bdd)
    (scalarPVMMeasure_integrable_of_bounded E _ hf_meas.aestronglyMeasurable hf_bdd)
    (scalarPVMMeasure_integrable_of_bounded E _ hg_meas.aestronglyMeasurable hg_bdd)

omit [CompleteSpace H] in
theorem norm_sq_polarization_add (u v w : H) :
    ‖u + v + w‖ ^ 2 + ‖u - w‖ ^ 2 + ‖v - w‖ ^ 2
      = ‖u + v - w‖ ^ 2 + ‖u + w‖ ^ 2 + ‖v + w‖ ^ 2 := by
  have key : ∀ p q : H, ‖p + q‖ ^ 2 - ‖p - q‖ ^ 2 = 4 * RCLike.re (inner ℂ p q) := by
    intro p q
    rw [norm_add_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ)]; ring
  have h1 := key (u + v) w
  have h2 := key u w
  have h3 := key v w
  have hlin : RCLike.re (inner ℂ (u + v) w)
      = RCLike.re (inner ℂ u w) + RCLike.re (inner ℂ v w) := by
    rw [inner_add_left]; simp
  linarith

theorem scalarPVMMeasure_neg (E : ProjectionValuedMeasure H) (v : H) :
    scalarPVMMeasure E (-v) = scalarPVMMeasure E v := by
  ext S hS
  simp only [scalarPVMMeasure_apply E _ S hS, map_neg, norm_neg]

theorem scalarPVMMeasure_hexagon (E : ProjectionValuedMeasure H) (a b c : H) :
    scalarPVMMeasure E (a + b + c) + scalarPVMMeasure E (a - c)
        + scalarPVMMeasure E (b - c)
      = scalarPVMMeasure E (a + b - c) + scalarPVMMeasure E (a + c)
        + scalarPVMMeasure E (b + c) := by
  ext S hS
  simp only [Measure.add_apply, scalarPVMMeasure_apply E _ S hS]
  have hsq : ∀ z : H, ‖(E.proj S).toClm z‖ * ‖(E.proj S).toClm z‖
      = ‖(E.proj S).toClm z‖ ^ 2 := fun z => (sq _).symm
  simp only [hsq]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  simp only [map_add, map_sub]
  exact norm_sq_polarization_add ((E.proj S).toClm a) ((E.proj S).toClm b)
    ((E.proj S).toClm c)

theorem scalarPVMMeasure_shift_add (E : ProjectionValuedMeasure H) (x u v : H) :
    scalarPVMMeasure E (x + u + v) + scalarPVMMeasure E (x - u)
        + scalarPVMMeasure E (x - v)
      = scalarPVMMeasure E (x - u - v) + scalarPVMMeasure E (x + u)
        + scalarPVMMeasure E (x + v) := by
  have h := scalarPVMMeasure_hexagon E u v x
  have e1 : u + v + x = x + u + v := by abel
  have e2 : u - x = -(x - u) := by abel
  have e3 : v - x = -(x - v) := by abel
  have e4 : u + v - x = -(x - u - v) := by abel
  have e5 : u + x = x + u := by abel
  have e6 : v + x = x + v := by abel
  rw [e1, e2, e3, e4, e5, e6, scalarPVMMeasure_neg, scalarPVMMeasure_neg,
      scalarPVMMeasure_neg] at h
  exact h

private theorem integral_triple_of_measure_eq {f : ℝ → ℂ} {C : ℝ}
    (E : ProjectionValuedMeasure H) (hf_meas : Measurable f) (hf_bdd : ∀ t, ‖f t‖ ≤ C)
    {p q r p' q' r' : H}
    (hm : scalarPVMMeasure E p + scalarPVMMeasure E q + scalarPVMMeasure E r
        = scalarPVMMeasure E p' + scalarPVMMeasure E q' + scalarPVMMeasure E r') :
    (∫ t, f t ∂(scalarPVMMeasure E p)) + (∫ t, f t ∂(scalarPVMMeasure E q))
        + (∫ t, f t ∂(scalarPVMMeasure E r))
      = (∫ t, f t ∂(scalarPVMMeasure E p')) + (∫ t, f t ∂(scalarPVMMeasure E q'))
        + (∫ t, f t ∂(scalarPVMMeasure E r')) := by
  have I : ∀ v : H, Integrable f (scalarPVMMeasure E v) := fun v =>
    scalarPVMMeasure_integrable_of_bounded E v hf_meas.aestronglyMeasurable hf_bdd
  have three : ∀ μ ν ρ : Measure ℝ, Integrable f μ → Integrable f ν → Integrable f ρ →
      (∫ t, f t ∂μ) + (∫ t, f t ∂ν) + (∫ t, f t ∂ρ) = ∫ t, f t ∂(μ + ν + ρ) := by
    intro μ ν ρ h1 h2 h3
    rw [integral_add_measure (h1.add_measure h2) h3, integral_add_measure h1 h2]
  rw [three _ _ _ (I p) (I q) (I r), three _ _ _ (I p') (I q') (I r'), hm]

theorem offDiagIntegral_add_right_of_bounded (E : ProjectionValuedMeasure H)
    (x y₁ y₂ : H) {f : ℝ → ℂ} {C : ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ t, ‖f t‖ ≤ C) :
    offDiagIntegral E f x (y₁ + y₂)
      = offDiagIntegral E f x y₁ + offDiagIntegral E f x y₂ := by
  have hre := integral_triple_of_measure_eq E hf_meas hf_bdd
    (scalarPVMMeasure_shift_add E x y₁ y₂)
  have him := integral_triple_of_measure_eq E hf_meas hf_bdd
    (scalarPVMMeasure_shift_add E x (-(Complex.I • y₁)) (-(Complex.I • y₂)))
  have a1 : x + y₁ + y₂ = x + (y₁ + y₂) := by abel
  have a2 : x - y₁ - y₂ = x - (y₁ + y₂) := by abel
  have b1 : x + -(Complex.I • y₁) + -(Complex.I • y₂) = x - Complex.I • (y₁ + y₂) := by
    rw [smul_add]; abel
  have b2 : x - -(Complex.I • y₁) = x + Complex.I • y₁ := by abel
  have b3 : x - -(Complex.I • y₂) = x + Complex.I • y₂ := by abel
  have b4 : x - -(Complex.I • y₁) - -(Complex.I • y₂) = x + Complex.I • (y₁ + y₂) := by
    rw [smul_add]; abel
  have b5 : x + -(Complex.I • y₁) = x - Complex.I • y₁ := by abel
  have b6 : x + -(Complex.I • y₂) = x - Complex.I • y₂ := by abel
  rw [a1, a2] at hre
  rw [b1, b4, b2, b3, b5, b6] at him
  simp only [offDiagIntegral]
  linear_combination hre / 4 + Complex.I * him / 4

theorem offDiagIntegral_add_left_of_bounded (E : ProjectionValuedMeasure H)
    (x₁ x₂ y : H) {f : ℝ → ℂ} {C : ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∀ t, ‖f t‖ ≤ C) :
    offDiagIntegral E f (x₁ + x₂) y
      = offDiagIntegral E f x₁ y + offDiagIntegral E f x₂ y := by
  have hre := integral_triple_of_measure_eq E hf_meas hf_bdd
    (scalarPVMMeasure_hexagon E x₁ x₂ y)
  have him := integral_triple_of_measure_eq E hf_meas hf_bdd
    (scalarPVMMeasure_hexagon E x₁ x₂ (-(Complex.I • y)))
  have c1 : x₁ + x₂ + -(Complex.I • y) = x₁ + x₂ - Complex.I • y := by abel
  have c4 : x₁ + x₂ - -(Complex.I • y) = x₁ + x₂ + Complex.I • y := by abel
  have c2 : x₁ - -(Complex.I • y) = x₁ + Complex.I • y := by abel
  have c3 : x₂ - -(Complex.I • y) = x₂ + Complex.I • y := by abel
  have c5 : x₁ + -(Complex.I • y) = x₁ - Complex.I • y := by abel
  have c6 : x₂ + -(Complex.I • y) = x₂ - Complex.I • y := by abel
  rw [c1, c4, c2, c3, c5, c6] at him
  simp only [offDiagIntegral]
  linear_combination hre / 4 + Complex.I * him / 4

theorem offDiagIntegral_zero_right (E : ProjectionValuedMeasure H) (f : ℝ → ℂ) (x : H) :
    offDiagIntegral E f x 0 = 0 := by
  simp only [offDiagIntegral, add_zero, sub_zero, smul_zero]
  ring

theorem offDiagIntegral_zero_left (E : ProjectionValuedMeasure H) (f : ℝ → ℂ) (y : H) :
    offDiagIntegral E f 0 y = 0 := by
  simp only [offDiagIntegral, zero_add, zero_sub, scalarPVMMeasure_neg]
  ring

theorem offDiagIntegral_neg_right (E : ProjectionValuedMeasure H) (f : ℝ → ℂ)
    (x y : H) :
    offDiagIntegral E f x (-y) = -offDiagIntegral E f x y := by
  have h1 : x + -y = x - y := by abel
  have h2 : x - -y = x + y := by abel
  have h3 : x - Complex.I • -y = x + Complex.I • y := by rw [smul_neg]; abel
  have h4 : x + Complex.I • -y = x - Complex.I • y := by rw [smul_neg]; abel
  simp only [offDiagIntegral, h1, h2, h3, h4]
  ring

theorem offDiagIntegral_neg_left (E : ProjectionValuedMeasure H) (f : ℝ → ℂ)
    (x y : H) :
    offDiagIntegral E f (-x) y = -offDiagIntegral E f x y := by
  have h1 : -x + y = -(x - y) := by abel
  have h2 : -x - y = -(x + y) := by abel
  have h3 : -x - Complex.I • y = -(x + Complex.I • y) := by abel
  have h4 : -x + Complex.I • y = -(x - Complex.I • y) := by abel
  simp only [offDiagIntegral, h1, h2, h3, h4, scalarPVMMeasure_neg]
  ring

theorem offDiagIntegral_I_smul_right (E : ProjectionValuedMeasure H) (f : ℝ → ℂ)
    (x y : H) :
    offDiagIntegral E f x (Complex.I • y) = Complex.I * offDiagIntegral E f x y := by
  have h1 : x - Complex.I • (Complex.I • y) = x + y := by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]; abel
  have h2 : x + Complex.I • (Complex.I • y) = x - y := by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]; abel
  simp only [offDiagIntegral, h1, h2]
  linear_combination (((∫ t, f t ∂(scalarPVMMeasure E (x + Complex.I • y)))
      - (∫ t, f t ∂(scalarPVMMeasure E (x - Complex.I • y)))) / 4) * Complex.I_sq

theorem scalarPVMMeasure_real_univ (E : ProjectionValuedMeasure H) (v : H) :
    (scalarPVMMeasure E v).real Set.univ = ‖v‖ ^ 2 := by
  rw [MeasureTheory.measureReal_def, scalarPVMMeasure_univ,
      ENNReal.toReal_ofReal (mul_self_nonneg _)]
  ring

theorem norm_integral_scalarPVMMeasure_le (E : ProjectionValuedMeasure H) (v : H)
    {f : ℝ → ℂ} {C : ℝ} (hf_bdd : ∀ t, ‖f t‖ ≤ C) :
    ‖∫ t, f t ∂(scalarPVMMeasure E v)‖ ≤ C * ‖v‖ ^ 2 := by
  have := MeasureTheory.norm_integral_le_of_norm_le_const
    (μ := scalarPVMMeasure E v) (f := f) (C := C) (Filter.Eventually.of_forall hf_bdd)
  rwa [scalarPVMMeasure_real_univ] at this

theorem norm_offDiagIntegral_le (E : ProjectionValuedMeasure H) (x y : H)
    {f : ℝ → ℂ} {C : ℝ} (hf_bdd : ∀ t, ‖f t‖ ≤ C) :
    ‖offDiagIntegral E f x y‖ ≤ C * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  have hIy : ‖Complex.I • y‖ = ‖y‖ := by
    rw [norm_smul, Complex.norm_I, one_mul]
  have hb := fun v : H => norm_integral_scalarPVMMeasure_le E v hf_bdd
  have hpar1 := parallelogram_law_with_norm ℂ x y
  have hpar2 := parallelogram_law_with_norm ℂ x (Complex.I • y)
  rw [hIy] at hpar2
  set A := ∫ t, f t ∂(scalarPVMMeasure E (x + y))
  set B := ∫ t, f t ∂(scalarPVMMeasure E (x - y))
  set D := ∫ t, f t ∂(scalarPVMMeasure E (x - Complex.I • y))
  set F := ∫ t, f t ∂(scalarPVMMeasure E (x + Complex.I • y))
  have hstep : ‖(A - B + (D - F) * Complex.I) / 4‖
      ≤ (‖A‖ + ‖B‖ + ‖D‖ + ‖F‖) / 4 := by
    rw [norm_div]
    have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [h4]
    gcongr
    calc ‖A - B + (D - F) * Complex.I‖
        ≤ ‖A - B‖ + ‖(D - F) * Complex.I‖ := norm_add_le _ _
      _ ≤ (‖A‖ + ‖B‖) + (‖D‖ + ‖F‖) := by
          gcongr
          · exact norm_sub_le _ _
          · rw [norm_mul, Complex.norm_I, mul_one]; exact norm_sub_le _ _
      _ = ‖A‖ + ‖B‖ + ‖D‖ + ‖F‖ := by ring
  refine le_trans (le_trans (le_of_eq (by rw [offDiagIntegral])) hstep) ?_
  have e1 : C * ‖x + y‖ ^ 2 + C * ‖x - y‖ ^ 2 = C * (2 * (‖x‖ ^ 2 + ‖y‖ ^ 2)) := by
    rw [← mul_add, hpar1]
  have e2 : C * ‖x + Complex.I • y‖ ^ 2 + C * ‖x - Complex.I • y‖ ^ 2
      = C * (2 * (‖x‖ ^ 2 + ‖y‖ ^ 2)) := by
    rw [← mul_add, hpar2]
  linarith [hb (x + y), hb (x - y), hb (x - Complex.I • y), hb (x + Complex.I • y)]

theorem offDiagIntegral_add_right_indicator_agrees (E : ProjectionValuedMeasure H)
    (x y₁ y₂ : H) {S : Set ℝ} (hS : MeasurableSet S) :
    offDiagIntegral E (fun t => S.indicator (fun _ => (1 : ℂ)) t) x (y₁ + y₂)
      = offDiagIntegral E (fun t => S.indicator (fun _ => (1 : ℂ)) t) x y₁
        + offDiagIntegral E (fun t => S.indicator (fun _ => (1 : ℂ)) t) x y₂ := by
  refine offDiagIntegral_add_right_of_bounded E x y₁ y₂ (C := 1)
    ((measurable_const.indicator hS)) (fun t => ?_)
  by_cases h : t ∈ S <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, h]

noncomputable def offDiagRightHom (E : ProjectionValuedMeasure H) (x : H) (f : ℝ → ℂ)
    {C : ℝ} (hf_meas : Measurable f) (hf_bdd : ∀ t, ‖f t‖ ≤ C) : H →+ ℂ :=
  AddMonoidHom.mk' (fun y => offDiagIntegral E f x y)
    (fun y₁ y₂ => offDiagIntegral_add_right_of_bounded E x y₁ y₂ hf_meas hf_bdd)

theorem offDiagRightHom_apply (E : ProjectionValuedMeasure H) (x y : H) (f : ℝ → ℂ)
    {C : ℝ} (hf_meas : Measurable f) (hf_bdd : ∀ t, ‖f t‖ ≤ C) :
    offDiagRightHom E x f hf_meas hf_bdd y = offDiagIntegral E f x y := rfl

theorem offDiagIntegral_nsmul_right (E : ProjectionValuedMeasure H) (x y : H) (n : ℕ)
    {f : ℝ → ℂ} {C : ℝ} (hf_meas : Measurable f) (hf_bdd : ∀ t, ‖f t‖ ≤ C) :
    offDiagIntegral E f x (n • y) = n • offDiagIntegral E f x y :=
  map_nsmul (offDiagRightHom E x f hf_meas hf_bdd) n y

theorem norm_offDiagIntegral_le_of_norm_le_inv (E : ProjectionValuedMeasure H) (x : H)
    {f : ℝ → ℂ} {C : ℝ} (hf_meas : Measurable f) (hf_bdd : ∀ t, ‖f t‖ ≤ C)
    (n : ℕ) (hn : 0 < n) (w : H) (hw : ‖w‖ ≤ 1 / n) :
    ‖offDiagIntegral E f x w‖ ≤ C * (‖x‖ ^ 2 + 1) / n := by
  have hC : 0 ≤ C := le_trans (norm_nonneg (f 0)) (hf_bdd 0)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hnorm_nsmul : ‖(n : ℕ) • w‖ = n * ‖w‖ := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul]; simp
  have hnw : ‖(n : ℕ) • w‖ ≤ 1 := by
    rw [hnorm_nsmul]
    calc (n : ℝ) * ‖w‖ ≤ (n : ℝ) * (1 / n) := by gcongr
      _ = 1 := by field_simp
  have hbig := norm_offDiagIntegral_le E x ((n : ℕ) • w) hf_bdd
  rw [offDiagIntegral_nsmul_right E x w n hf_meas hf_bdd] at hbig
  have hns : ‖(n : ℕ) • offDiagIntegral E f x w‖ = n * ‖offDiagIntegral E f x w‖ := by
    rw [nsmul_eq_mul, norm_mul]; simp
  rw [hns] at hbig
  have hsq : C * (‖x‖ ^ 2 + ‖(n : ℕ) • w‖ ^ 2) ≤ C * (‖x‖ ^ 2 + 1) := by
    have h1 : ‖(n : ℕ) • w‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg ((n : ℕ) • w)]
    nlinarith
  rw [le_div_iff₀ hnR]
  linarith

theorem continuous_offDiagIntegral_right (E : ProjectionValuedMeasure H) (x : H)
    {f : ℝ → ℂ} {C : ℝ} (hf_meas : Measurable f) (hf_bdd : ∀ t, ‖f t‖ ≤ C) :
    Continuous (fun y => offDiagIntegral E f x y) := by
  have hC : 0 ≤ C := le_trans (norm_nonneg (f 0)) (hf_bdd 0)
  refine continuous_of_continuousAt_zero (offDiagRightHom E x f hf_meas hf_bdd) ?_
  show ContinuousAt (fun y => offDiagIntegral E f x y) 0
  rw [ContinuousAt, offDiagIntegral_zero_right, NormedAddGroup.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (C * (‖x‖ ^ 2 + 1) / ε)
  have hnn : (0 : ℝ) ≤ C * (‖x‖ ^ 2 + 1) / ε := by positivity
  have hnR : (0 : ℝ) < n := lt_of_le_of_lt hnn hn
  have hnpos : 0 < n := by exact_mod_cast hnR
  filter_upwards [Metric.ball_mem_nhds (0 : H) (show (0 : ℝ) < 1 / n by positivity)] with w hw
  have hwle : ‖w‖ ≤ 1 / n := by
    have : dist w (0 : H) < 1 / n := hw
    rw [dist_eq_norm, sub_zero] at this
    exact this.le
  calc ‖offDiagIntegral E f x w‖
      ≤ C * (‖x‖ ^ 2 + 1) / n :=
        norm_offDiagIntegral_le_of_norm_le_inv E x hf_meas hf_bdd n hnpos w hwle
    _ < ε := by
        rw [div_lt_iff₀ hnR]
        rw [div_lt_iff₀ hε] at hn
        linarith

theorem offDiagIntegral_real_smul_right (E : ProjectionValuedMeasure H) (r : ℝ) (x y : H)
    {f : ℝ → ℂ} {C : ℝ} (hf_meas : Measurable f) (hf_bdd : ∀ t, ‖f t‖ ≤ C) :
    offDiagIntegral E f x (r • y) = (r : ℂ) * offDiagIntegral E f x y := by
  have hcont : Continuous ⇑(offDiagRightHom E x f hf_meas hf_bdd) :=
    continuous_offDiagIntegral_right E x hf_meas hf_bdd
  have hmap := ((offDiagRightHom E x f hf_meas hf_bdd).toRealLinearMap hcont).map_smul r y
  have hco : ∀ z : H,
      ((offDiagRightHom E x f hf_meas hf_bdd).toRealLinearMap hcont) z
        = offDiagIntegral E f x z := fun _ => rfl
  rw [← hco (r • y), hmap, hco y]
  rw [← Complex.coe_smul, smul_eq_mul]

theorem offDiagIntegral_smul_right_of_bounded (E : ProjectionValuedMeasure H) (c : ℂ)
    (x y : H) {f : ℝ → ℂ} {C : ℝ} (hf_meas : Measurable f) (hf_bdd : ∀ t, ‖f t‖ ≤ C) :
    offDiagIntegral E f x (c • y) = c * offDiagIntegral E f x y := by
  have hdec : c • y = (c.re : ℝ) • y + (c.im : ℝ) • (Complex.I • y) := by
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, Complex.re_add_im]
  rw [hdec, offDiagIntegral_add_right_of_bounded E _ _ _ hf_meas hf_bdd,
      offDiagIntegral_real_smul_right E _ _ _ hf_meas hf_bdd,
      offDiagIntegral_real_smul_right E _ _ _ hf_meas hf_bdd,
      offDiagIntegral_I_smul_right]
  linear_combination (offDiagIntegral E f x y) * Complex.re_add_im c

theorem norm_offDiagIntegral_le_mul (E : ProjectionValuedMeasure H) (x y : H)
    {f : ℝ → ℂ} {C : ℝ} (hf_meas : Measurable f) (hf_bdd : ∀ t, ‖f t‖ ≤ C) :
    ‖offDiagIntegral E f x y‖ ≤ 2 * C * (‖x‖ * ‖y‖) := by
  have hC : 0 ≤ C := le_trans (norm_nonneg (f 0)) (hf_bdd 0)
  rcases eq_or_ne y 0 with rfl | hy
  · rw [offDiagIntegral_zero_right]; simp
  rcases eq_or_ne x 0 with rfl | hx
  · rw [offDiagIntegral_zero_left]; simp
  have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set t : ℝ := ‖x‖ / ‖y‖ with ht_def
  have ht : 0 < t := div_pos hx0 hy0
  have hbd := norm_offDiagIntegral_le E x (t • y) hf_bdd
  rw [offDiagIntegral_real_smul_right E t x y hf_meas hf_bdd, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] at hbd
  have hty : ‖t • y‖ = ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, ht_def]; field_simp
  rw [hty] at hbd
  have key : t * ‖offDiagIntegral E f x y‖ ≤ t * (2 * C * (‖x‖ * ‖y‖)) := by
    have ht_eq : t * (2 * C * (‖x‖ * ‖y‖)) = C * (‖x‖ ^ 2 + ‖x‖ ^ 2) := by
      rw [ht_def]; field_simp; ring
    rw [ht_eq]; exact hbd
  exact le_of_mul_le_mul_left key ht

theorem scalarPVMMeasure_I_smul (E : ProjectionValuedMeasure H) (v : H) :
    scalarPVMMeasure E (Complex.I • v) = scalarPVMMeasure E v := by
  ext S hS
  simp only [scalarPVMMeasure_apply E _ S hS, map_smul, norm_smul, Complex.norm_I, one_mul]

theorem offDiagIntegral_I_smul_left (E : ProjectionValuedMeasure H) (f : ℝ → ℂ) (x y : H) :
    offDiagIntegral E f (Complex.I • x) y = -Complex.I * offDiagIntegral E f x y := by
  have e1 : Complex.I • x + y = Complex.I • (x - Complex.I • y) := by
    rw [smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul]; abel
  have e2 : Complex.I • x - y = Complex.I • (x + Complex.I • y) := by
    rw [smul_add, smul_smul, Complex.I_mul_I, neg_one_smul]; abel
  have e3 : Complex.I • x - Complex.I • y = Complex.I • (x - y) := (smul_sub _ _ _).symm
  have e4 : Complex.I • x + Complex.I • y = Complex.I • (x + y) := (smul_add _ _ _).symm
  simp only [offDiagIntegral, e1, e2, e3, e4, scalarPVMMeasure_I_smul]
  linear_combination (((∫ t, f t ∂(scalarPVMMeasure E (x - Complex.I • y)))
      - (∫ t, f t ∂(scalarPVMMeasure E (x + Complex.I • y)))) / 4) * Complex.I_sq

noncomputable def offDiagLeftHom (E : ProjectionValuedMeasure H) (y : H) (f : ℝ → ℂ)
    {C : ℝ} (hf_meas : Measurable f) (hf_bdd : ∀ t, ‖f t‖ ≤ C) : H →+ ℂ :=
  AddMonoidHom.mk' (fun x => offDiagIntegral E f x y)
    (fun x₁ x₂ => offDiagIntegral_add_left_of_bounded E x₁ x₂ y hf_meas hf_bdd)

theorem norm_offDiagIntegral_left_le_of_norm_le_inv (E : ProjectionValuedMeasure H) (y : H)
    {f : ℝ → ℂ} {C : ℝ} (hf_meas : Measurable f) (hf_bdd : ∀ t, ‖f t‖ ≤ C)
    (n : ℕ) (hn : 0 < n) (w : H) (hw : ‖w‖ ≤ 1 / n) :
    ‖offDiagIntegral E f w y‖ ≤ C * (‖y‖ ^ 2 + 1) / n := by
  have hC : 0 ≤ C := le_trans (norm_nonneg (f 0)) (hf_bdd 0)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hnorm_nsmul : ‖(n : ℕ) • w‖ = n * ‖w‖ := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul]; simp
  have hnw : ‖(n : ℕ) • w‖ ≤ 1 := by
    rw [hnorm_nsmul]
    calc (n : ℝ) * ‖w‖ ≤ (n : ℝ) * (1 / n) := by gcongr
      _ = 1 := by field_simp
  have hbig := norm_offDiagIntegral_le E ((n : ℕ) • w) y hf_bdd
  have hns0 : offDiagIntegral E f ((n : ℕ) • w) y = n • offDiagIntegral E f w y :=
    map_nsmul (offDiagLeftHom E y f hf_meas hf_bdd) n w
  rw [hns0] at hbig
  have hns : ‖(n : ℕ) • offDiagIntegral E f w y‖ = n * ‖offDiagIntegral E f w y‖ := by
    rw [nsmul_eq_mul, norm_mul]; simp
  rw [hns] at hbig
  have hsq : C * (‖(n : ℕ) • w‖ ^ 2 + ‖y‖ ^ 2) ≤ C * (‖y‖ ^ 2 + 1) := by
    have h1 : ‖(n : ℕ) • w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ((n : ℕ) • w)]
    nlinarith
  rw [le_div_iff₀ hnR]
  linarith

theorem continuous_offDiagIntegral_left (E : ProjectionValuedMeasure H) (y : H)
    {f : ℝ → ℂ} {C : ℝ} (hf_meas : Measurable f) (hf_bdd : ∀ t, ‖f t‖ ≤ C) :
    Continuous (fun x => offDiagIntegral E f x y) := by
  have hC : 0 ≤ C := le_trans (norm_nonneg (f 0)) (hf_bdd 0)
  refine continuous_of_continuousAt_zero (offDiagLeftHom E y f hf_meas hf_bdd) ?_
  show ContinuousAt (fun x => offDiagIntegral E f x y) 0
  rw [ContinuousAt, offDiagIntegral_zero_left, NormedAddGroup.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (C * (‖y‖ ^ 2 + 1) / ε)
  have hnn : (0 : ℝ) ≤ C * (‖y‖ ^ 2 + 1) / ε := by positivity
  have hnR : (0 : ℝ) < n := lt_of_le_of_lt hnn hn
  have hnpos : 0 < n := by exact_mod_cast hnR
  filter_upwards [Metric.ball_mem_nhds (0 : H) (show (0 : ℝ) < 1 / n by positivity)] with w hw
  have hwle : ‖w‖ ≤ 1 / n := by
    have hd : dist w (0 : H) < 1 / n := hw
    rw [dist_eq_norm, sub_zero] at hd
    exact hd.le
  calc ‖offDiagIntegral E f w y‖
      ≤ C * (‖y‖ ^ 2 + 1) / n :=
        norm_offDiagIntegral_left_le_of_norm_le_inv E y hf_meas hf_bdd n hnpos w hwle
    _ < ε := by
        rw [div_lt_iff₀ hnR]
        rw [div_lt_iff₀ hε] at hn
        linarith

theorem offDiagIntegral_real_smul_left (E : ProjectionValuedMeasure H) (r : ℝ) (x y : H)
    {f : ℝ → ℂ} {C : ℝ} (hf_meas : Measurable f) (hf_bdd : ∀ t, ‖f t‖ ≤ C) :
    offDiagIntegral E f (r • x) y = (r : ℂ) * offDiagIntegral E f x y := by
  have hcont : Continuous ⇑(offDiagLeftHom E y f hf_meas hf_bdd) :=
    continuous_offDiagIntegral_left E y hf_meas hf_bdd
  have hmap := ((offDiagLeftHom E y f hf_meas hf_bdd).toRealLinearMap hcont).map_smul r x
  have hco : ∀ z : H,
      ((offDiagLeftHom E y f hf_meas hf_bdd).toRealLinearMap hcont) z
        = offDiagIntegral E f z y := fun _ => rfl
  rw [← hco (r • x), hmap, hco x]
  rw [← Complex.coe_smul, smul_eq_mul]

theorem offDiagIntegral_conj_smul_left (E : ProjectionValuedMeasure H) (c : ℂ) (x y : H)
    {f : ℝ → ℂ} {C : ℝ} (hf_meas : Measurable f) (hf_bdd : ∀ t, ‖f t‖ ≤ C) :
    offDiagIntegral E f (c • x) y = (starRingEnd ℂ) c * offDiagIntegral E f x y := by
  have hdec : c • x = (c.re : ℝ) • x + (c.im : ℝ) • (Complex.I • x) := by
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, Complex.re_add_im]
  rw [hdec, offDiagIntegral_add_left_of_bounded E _ _ _ hf_meas hf_bdd,
      offDiagIntegral_real_smul_left E _ _ _ hf_meas hf_bdd,
      offDiagIntegral_real_smul_left E _ _ _ hf_meas hf_bdd,
      offDiagIntegral_I_smul_left]
  have hconj : (starRingEnd ℂ) c = (c.re : ℂ) - (c.im : ℂ) * Complex.I := by
    simp [Complex.ext_iff]
  rw [hconj]; ring

noncomputable def offDiagRightCLM (E : ProjectionValuedMeasure H) (x : H) (f : ℝ → ℂ)
    {C : ℝ} (hf_meas : Measurable f) (hf_bdd : ∀ t, ‖f t‖ ≤ C) : H →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun y => offDiagIntegral E f x y
      map_add' := fun y₁ y₂ => offDiagIntegral_add_right_of_bounded E x y₁ y₂ hf_meas hf_bdd
      map_smul' := fun c y => by
        simpa [smul_eq_mul] using
          offDiagIntegral_smul_right_of_bounded E c x y hf_meas hf_bdd }
    (2 * C * ‖x‖)
    (fun y => by
      have := norm_offDiagIntegral_le_mul E x y hf_meas hf_bdd
      calc ‖offDiagIntegral E f x y‖ ≤ 2 * C * (‖x‖ * ‖y‖) := this
        _ = 2 * C * ‖x‖ * ‖y‖ := by ring)

theorem offDiagRightCLM_apply (E : ProjectionValuedMeasure H) (x y : H) (f : ℝ → ℂ)
    {C : ℝ} (hf_meas : Measurable f) (hf_bdd : ∀ t, ‖f t‖ ≤ C) :
    offDiagRightCLM E x f hf_meas hf_bdd y = offDiagIntegral E f x y := rfl

noncomputable def offDiagSesq (E : ProjectionValuedMeasure H) (f : ℝ → ℂ)
    {C : ℝ} (hf_meas : Measurable f) (hf_bdd : ∀ t, ‖f t‖ ≤ C) : H →L⋆[ℂ] H →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun x => offDiagRightCLM E x f hf_meas hf_bdd
      map_add' := fun x₁ x₂ => by
        ext y
        exact offDiagIntegral_add_left_of_bounded E x₁ x₂ y hf_meas hf_bdd
      map_smul' := fun c x => by
        ext y
        change offDiagIntegral E f (c • x) y =
          (starRingEnd ℂ) c * offDiagIntegral E f x y
        exact offDiagIntegral_conj_smul_left E c x y hf_meas hf_bdd }
    (2 * C)
    (fun x => by
      have hC : 0 ≤ C := le_trans (norm_nonneg (f 0)) (hf_bdd 0)
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun y => ?_)
      calc ‖offDiagRightCLM E x f hf_meas hf_bdd y‖
          = ‖offDiagIntegral E f x y‖ := rfl
        _ ≤ 2 * C * (‖x‖ * ‖y‖) := norm_offDiagIntegral_le_mul E x y hf_meas hf_bdd
        _ = 2 * C * ‖x‖ * ‖y‖ := by ring)

noncomputable def pvmBorelOp (E : ProjectionValuedMeasure H) (f : ℝ → ℂ)
    {C : ℝ} (hf_meas : Measurable f) (hf_bdd : ∀ t, ‖f t‖ ≤ C) : H →L[ℂ] H :=
  ContinuousLinearMap.adjoint
    (InnerProductSpace.continuousLinearMapOfBilin (offDiagSesq E f hf_meas hf_bdd))

theorem inner_pvmBorelOp (E : ProjectionValuedMeasure H) (f : ℝ → ℂ)
    {C : ℝ} (hf_meas : Measurable f) (hf_bdd : ∀ t, ‖f t‖ ≤ C) (x y : H) :
    @inner ℂ H _ x (pvmBorelOp E f hf_meas hf_bdd y) = offDiagIntegral E f x y := by
  rw [pvmBorelOp, ContinuousLinearMap.adjoint_inner_right,
      InnerProductSpace.continuousLinearMapOfBilin_apply]
  rfl

theorem norm_pvmBorelOp_apply_le (E : ProjectionValuedMeasure H) (f : ℝ → ℂ)
    {C : ℝ} (hf_meas : Measurable f) (hf_bdd : ∀ t, ‖f t‖ ≤ C) (y : H) :
    ‖pvmBorelOp E f hf_meas hf_bdd y‖ ≤ 2 * C * ‖y‖ := by
  have hC : 0 ≤ C := le_trans (norm_nonneg (f 0)) (hf_bdd 0)
  set T := pvmBorelOp E f hf_meas hf_bdd with hT
  rcases eq_or_ne (T y) 0 with h | h
  · rw [h, norm_zero]; positivity
  · have hnz : 0 < ‖T y‖ := norm_pos_iff.mpr h
    have h1 : @inner ℂ H _ (T y) (T y) = offDiagIntegral E f (T y) y :=
      inner_pvmBorelOp E f hf_meas hf_bdd (T y) y
    have h2 : ‖offDiagIntegral E f (T y) y‖ ≤ 2 * C * (‖T y‖ * ‖y‖) :=
      norm_offDiagIntegral_le_mul E (T y) y hf_meas hf_bdd
    have h3 : ‖(@inner ℂ H _ (T y) (T y))‖ = ‖T y‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      simp
    rw [h1] at h3
    nlinarith

theorem norm_pvmBorelOp_le (E : ProjectionValuedMeasure H) (f : ℝ → ℂ)
    {C : ℝ} (hf_meas : Measurable f) (hf_bdd : ∀ t, ‖f t‖ ≤ C) :
    ‖pvmBorelOp E f hf_meas hf_bdd‖ ≤ 2 * C := by
  have hC : 0 ≤ C := le_trans (norm_nonneg (f 0)) (hf_bdd 0)
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    (fun y => norm_pvmBorelOp_apply_le E f hf_meas hf_bdd y)

noncomputable def pvmBorelOpB (E : ProjectionValuedMeasure H) (f : ℝ → ℂ)
    (hf_bdd : ∃ C : ℝ, ∀ t, ‖f t‖ ≤ C) (hf_meas : Measurable f) : H →L[ℂ] H :=
  pvmBorelOp E f hf_meas hf_bdd.choose_spec

theorem pvmBorelOp_indicator (E : ProjectionValuedMeasure H) {S : Set ℝ} {C : ℝ}
    (hS : MeasurableSet S)
    (hf_meas : Measurable (fun t => S.indicator (fun _ => (1 : ℂ)) t))
    (hf_bdd : ∀ t, ‖S.indicator (fun _ => (1 : ℂ)) t‖ ≤ C) :
    pvmBorelOp E (fun t => S.indicator (fun _ => (1 : ℂ)) t) hf_meas hf_bdd
      = (E.proj S).toClm := by
  ext y
  refine ext_inner_left ℂ (fun x => ?_)
  rw [inner_pvmBorelOp, offDiagIntegral_indicator E x y hS]

theorem scalarPVMMeasure_zero (E : ProjectionValuedMeasure H) :
    scalarPVMMeasure E (0 : H) = 0 := by
  ext S hS
  simp [scalarPVMMeasure_apply E _ S hS]

theorem offDiagIntegral_self (E : ProjectionValuedMeasure H) (f : ℝ → ℂ) (x : H) :
    offDiagIntegral E f x x = ∫ t, f t ∂(scalarPVMMeasure E x) := by
  have e2 : x + x = (2 : ℂ) • x := by
    rw [two_smul]
  have e0 : x - x = (0 : H) := sub_self x
  have em : x - Complex.I • x = ((1 : ℂ) - Complex.I) • x := by
    rw [sub_smul, one_smul]
  have ep : x + Complex.I • x = ((1 : ℂ) + Complex.I) • x := by
    rw [add_smul, one_smul]
  simp only [offDiagIntegral, e2, e0, em, ep, scalarPVMMeasure_zero,
    integral_scalarPVMMeasure_smul, integral_zero_measure]
  have n2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  have nmp : ‖(1 : ℂ) - Complex.I‖ = ‖(1 : ℂ) + Complex.I‖ := by
    have hc : (1 : ℂ) - Complex.I = (starRingEnd ℂ) ((1 : ℂ) + Complex.I) := by
      simp [sub_eq_add_neg]
    rw [hc, RCLike.norm_conj]
  rw [n2, nmp]
  simp only [Complex.real_smul]
  push_cast
  ring

theorem scalarPVMMeasure_smul_of_norm_one (E : ProjectionValuedMeasure H) {c : ℂ}
    (hc : ‖c‖ = 1) (v : H) :
    scalarPVMMeasure E (c • v) = scalarPVMMeasure E v := by
  rw [scalarPVMMeasure_smul_measure E c v, hc]
  simp

theorem offDiagIntegral_conj_swap (E : ProjectionValuedMeasure H) (f : ℝ → ℂ) (x y : H) :
    offDiagIntegral E (fun t => (starRingEnd ℂ) (f t)) y x
      = (starRingEnd ℂ) (offDiagIntegral E f x y) := by
  have hI : ‖Complex.I‖ = 1 := Complex.norm_I
  have hnI : ‖-Complex.I‖ = 1 := by rw [norm_neg]; exact Complex.norm_I
  have hn1 : ‖(-1 : ℂ)‖ = 1 := by norm_num
  have e1 : y + x = x + y := add_comm y x
  have e2 : y - x = (-1 : ℂ) • (x - y) := by
    rw [neg_one_smul]; abel
  have e3 : y - Complex.I • x = (-Complex.I) • (x + Complex.I • y) := by
    rw [smul_add, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, neg_smul]
    abel
  have e4 : y + Complex.I • x = Complex.I • (x - Complex.I • y) := by
    rw [smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add]
    abel
  have hconj : ∀ v : H, (∫ t, (starRingEnd ℂ) (f t) ∂(scalarPVMMeasure E v))
      = (starRingEnd ℂ) (∫ t, f t ∂(scalarPVMMeasure E v)) := fun _ => integral_conj
  have hc4 : (starRingEnd ℂ) (4 : ℂ) = 4 := by simp [Complex.ext_iff]
  simp only [offDiagIntegral, e1, e2, e3, e4,
    scalarPVMMeasure_smul_of_norm_one E hn1, scalarPVMMeasure_smul_of_norm_one E hI,
    scalarPVMMeasure_smul_of_norm_one E hnI, hconj, map_div₀, map_add, map_sub,
    map_mul, Complex.conj_I, hc4]
  ring

theorem offDiagIntegral_one (E : ProjectionValuedMeasure H) (x y : H) :
    offDiagIntegral E (fun _ => (1 : ℂ)) x y = @inner ℂ H _ x y := by
  have h := offDiagIntegral_indicator E x y (MeasurableSet.univ (α := ℝ))
  simp only [Set.indicator_univ] at h
  rw [h, E.proj_univ]
  rfl

theorem pvmBorelOp_one (E : ProjectionValuedMeasure H) {C : ℝ}
    (hm : Measurable (fun _ : ℝ => (1 : ℂ))) (hb : ∀ _t : ℝ, ‖(1 : ℂ)‖ ≤ C) :
    pvmBorelOp E (fun _ => (1 : ℂ)) hm hb = ContinuousLinearMap.id ℂ H := by
  ext y
  refine ext_inner_left ℂ (fun x => ?_)
  rw [inner_pvmBorelOp, offDiagIntegral_one]
  rfl

theorem adjoint_pvmBorelOp (E : ProjectionValuedMeasure H) (f : ℝ → ℂ) {C : ℝ}
    (hm : Measurable f) (hb : ∀ t, ‖f t‖ ≤ C)
    (hmc : Measurable (fun t => (starRingEnd ℂ) (f t)))
    (hbc : ∀ t, ‖(starRingEnd ℂ) (f t)‖ ≤ C) :
    ContinuousLinearMap.adjoint (pvmBorelOp E f hm hb)
      = pvmBorelOp E (fun t => (starRingEnd ℂ) (f t)) hmc hbc := by
  ext y
  refine ext_inner_left ℂ (fun x => ?_)
  rw [ContinuousLinearMap.adjoint_inner_right, inner_pvmBorelOp,
      ← inner_conj_symm, inner_pvmBorelOp]
  exact (offDiagIntegral_conj_swap E f y x).symm

theorem pvmBorelOp_isSelfAdjoint (E : ProjectionValuedMeasure H) (f : ℝ → ℂ) {C : ℝ}
    (hm : Measurable f) (hb : ∀ t, ‖f t‖ ≤ C)
    (hreal : ∀ t, (starRingEnd ℂ) (f t) = f t) :
    IsSelfAdjoint (pvmBorelOp E f hm hb) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  ext y
  refine ext_inner_left ℂ (fun x => ?_)
  have h1 : @inner ℂ H _ x ((ContinuousLinearMap.adjoint (pvmBorelOp E f hm hb)) y)
      = @inner ℂ H _ ((pvmBorelOp E f hm hb) x) y :=
    ContinuousLinearMap.adjoint_inner_right _ x y
  have h2 : @inner ℂ H _ ((pvmBorelOp E f hm hb) x) y
      = (starRingEnd ℂ) (@inner ℂ H _ y ((pvmBorelOp E f hm hb) x)) :=
    (inner_conj_symm _ _).symm
  have h3 := inner_pvmBorelOp E f hm hb y x
  have h4 := offDiagIntegral_conj_swap E f y x
  have hfe : (fun t => (starRingEnd ℂ) (f t)) = f := funext hreal
  rw [h1, h2, h3, ← h4, hfe, inner_pvmBorelOp]

theorem inner_pvmBorelOp_self (E : ProjectionValuedMeasure H) (f : ℝ → ℂ) {C : ℝ}
    (hm : Measurable f) (hb : ∀ t, ‖f t‖ ≤ C) (x : H) :
    @inner ℂ H _ x (pvmBorelOp E f hm hb x) = ∫ t, f t ∂(scalarPVMMeasure E x) := by
  rw [inner_pvmBorelOp, offDiagIntegral_self]

theorem inner_pvmBorelOp_self_ofReal (E : ProjectionValuedMeasure H) (g : ℝ → ℝ) {C : ℝ}
    (hm : Measurable (fun t => ((g t : ℝ) : ℂ))) (hb : ∀ t, ‖((g t : ℝ) : ℂ)‖ ≤ C) (x : H) :
    @inner ℂ H _ x (pvmBorelOp E (fun t => ((g t : ℝ) : ℂ)) hm hb x)
      = ((∫ t, g t ∂(scalarPVMMeasure E x) : ℝ) : ℂ) := by
  rw [inner_pvmBorelOp_self]
  exact integral_ofReal

theorem inner_pvmBorelOp_self_nonneg (E : ProjectionValuedMeasure H) (g : ℝ → ℝ) {C : ℝ}
    (hm : Measurable (fun t => ((g t : ℝ) : ℂ))) (hb : ∀ t, ‖((g t : ℝ) : ℂ)‖ ≤ C)
    (hg : ∀ t, 0 ≤ g t) (x : H) :
    0 ≤ (@inner ℂ H _ x (pvmBorelOp E (fun t => ((g t : ℝ) : ℂ)) hm hb x)).re := by
  rw [inner_pvmBorelOp_self_ofReal, Complex.ofReal_re]
  exact integral_nonneg hg

theorem pvmBorelOp_add (E : ProjectionValuedMeasure H) (f g : ℝ → ℂ) {Cf Cg Cs : ℝ}
    (hmf : Measurable f) (hbf : ∀ t, ‖f t‖ ≤ Cf)
    (hmg : Measurable g) (hbg : ∀ t, ‖g t‖ ≤ Cg)
    (hms : Measurable (fun t => f t + g t)) (hbs : ∀ t, ‖f t + g t‖ ≤ Cs) :
    pvmBorelOp E (fun t => f t + g t) hms hbs
      = pvmBorelOp E f hmf hbf + pvmBorelOp E g hmg hbg := by
  ext y
  refine ext_inner_left ℂ (fun x => ?_)
  rw [inner_pvmBorelOp, offDiagIntegral_add_of_bounded E f g x y hmf hmg hbf hbg,
      ContinuousLinearMap.add_apply, inner_add_right, inner_pvmBorelOp, inner_pvmBorelOp]

theorem pvmBorelOp_const_smul (E : ProjectionValuedMeasure H) (c : ℂ) (f : ℝ → ℂ)
    {C Cs : ℝ} (hm : Measurable f) (hb : ∀ t, ‖f t‖ ≤ C)
    (hms : Measurable (fun t => c • f t)) (hbs : ∀ t, ‖c • f t‖ ≤ Cs) :
    pvmBorelOp E (fun t => c • f t) hms hbs = c • pvmBorelOp E f hm hb := by
  ext y
  refine ext_inner_left ℂ (fun x => ?_)
  rw [inner_pvmBorelOp, ContinuousLinearMap.smul_apply, inner_smul_right,
      inner_pvmBorelOp, offDiagIntegral_smul, smul_eq_mul]

theorem scalarPVMMeasure_proj (E : ProjectionValuedMeasure H) {S : Set ℝ}
    (hS : MeasurableSet S) (x : H) :
    scalarPVMMeasure E ((E.proj S).toClm x) = (scalarPVMMeasure E x).restrict S := by
  ext T hT
  rw [Measure.restrict_apply hT, scalarPVMMeasure_apply E _ T hT,
      scalarPVMMeasure_apply E x (T ∩ S) (hT.inter hS)]
  have hcomp : (E.proj T).toClm ((E.proj S).toClm x) = (E.proj (T ∩ S)).toClm x := by
    rw [E.proj_inter]; rfl
  rw [hcomp]

theorem indicator_mul_eq (S : Set ℝ) (g : ℝ → ℂ) :
    (fun t => S.indicator (fun _ => (1 : ℂ)) t * g t) = S.indicator g := by
  funext t
  by_cases h : t ∈ S <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, h]

theorem pvmBorelOp_proj_sandwich (E : ProjectionValuedMeasure H) (g : ℝ → ℂ) {C : ℝ}
    (hm : Measurable g) (hb : ∀ t, ‖g t‖ ≤ C) {S : Set ℝ} (hS : MeasurableSet S)
    (hms : Measurable (fun t => S.indicator (fun _ => (1 : ℂ)) t * g t))
    (hbs : ∀ t, ‖S.indicator (fun _ => (1 : ℂ)) t * g t‖ ≤ C) :
    ((E.proj S).toClm).comp ((pvmBorelOp E g hm hb).comp ((E.proj S).toClm))
      = pvmBorelOp E (fun t => S.indicator (fun _ => (1 : ℂ)) t * g t) hms hbs := by
  set A : H →L[ℂ] H :=
    ((E.proj S).toClm).comp ((pvmBorelOp E g hm hb).comp ((E.proj S).toClm)) with hA
  set B : H →L[ℂ] H :=
    pvmBorelOp E (fun t => S.indicator (fun _ => (1 : ℂ)) t * g t) hms hbs with hB
  have hzero : ∀ x : H, @inner ℂ H _ ((A - B) x) x = 0 := by
    intro x
    have hAx : @inner ℂ H _ (A x) x
        = (starRingEnd ℂ) (∫ t, S.indicator g t ∂(scalarPVMMeasure E x)) := by
      have h1 : @inner ℂ H _ (A x) x
          = @inner ℂ H _ ((pvmBorelOp E g hm hb) ((E.proj S).toClm x)) ((E.proj S).toClm x) := by
        rw [hA]
        simp only [ContinuousLinearMap.coe_comp', Function.comp_apply]
        rw [(E.proj S).self_adjoint]
      rw [h1, ← inner_conj_symm, inner_pvmBorelOp_self,
          scalarPVMMeasure_proj E hS x, ← integral_indicator hS]
    have hBx : @inner ℂ H _ (B x) x
        = (starRingEnd ℂ) (∫ t, S.indicator g t ∂(scalarPVMMeasure E x)) := by
      rw [hB, ← inner_conj_symm, inner_pvmBorelOp_self, indicator_mul_eq]
    rw [ContinuousLinearMap.sub_apply, inner_sub_left, hAx, hBx, sub_self]
  have hlin := (inner_map_self_eq_zero ((A - B).toLinearMap)).mp hzero
  have hv : ∀ v : H, (A - B) v = 0 := fun v => LinearMap.ext_iff.mp hlin v
  ext v
  have hvv := hv v
  rw [ContinuousLinearMap.sub_apply, sub_eq_zero] at hvv
  exact hvv

theorem proj_mul_compl (E : ProjectionValuedMeasure H) (S : Set ℝ) (v : H) :
    (E.proj S).toClm ((E.proj Sᶜ).toClm v) = 0 := by
  have h := E.proj_inter S Sᶜ
  rw [Set.inter_compl_self, E.proj_empty] at h
  have := congrArg (fun T : H →L[ℂ] H => T v) h
  simp only [ContinuousLinearMap.coe_comp', Function.comp_apply] at this
  rw [← this]
  simp [OrthogonalProjection.zero]

theorem proj_idem (E : ProjectionValuedMeasure H) (S : Set ℝ) (v : H) :
    (E.proj S).toClm ((E.proj S).toClm v) = (E.proj S).toClm v := by
  have h := E.proj_inter S S
  rw [Set.inter_self] at h
  have := congrArg (fun T : H →L[ℂ] H => T v) h
  simp only [ContinuousLinearMap.coe_comp', Function.comp_apply] at this
  exact this.symm

theorem pvmBorelOp_congr (E : ProjectionValuedMeasure H) {f₁ f₂ : ℝ → ℂ} (h : f₁ = f₂)
    {C : ℝ} (m₁ : Measurable f₁) (b₁ : ∀ t, ‖f₁ t‖ ≤ C)
    (m₂ : Measurable f₂) (b₂ : ∀ t, ‖f₂ t‖ ≤ C) :
    pvmBorelOp E f₁ m₁ b₁ = pvmBorelOp E f₂ m₂ b₂ := by
  subst h; rfl

theorem pvmBorelOp_proj_left (E : ProjectionValuedMeasure H) (g : ℝ → ℂ) {C : ℝ}
    (hm : Measurable g) (hb : ∀ t, ‖g t‖ ≤ C) {S : Set ℝ} (hS : MeasurableSet S)
    (hms : Measurable (fun t => S.indicator (fun _ => (1 : ℂ)) t * g t))
    (hbs : ∀ t, ‖S.indicator (fun _ => (1 : ℂ)) t * g t‖ ≤ C)
    (hmc : Measurable (fun t => Sᶜ.indicator (fun _ => (1 : ℂ)) t * g t))
    (hbc : ∀ t, ‖Sᶜ.indicator (fun _ => (1 : ℂ)) t * g t‖ ≤ C)
    (hmsum : Measurable (fun t => S.indicator (fun _ => (1 : ℂ)) t * g t
        + Sᶜ.indicator (fun _ => (1 : ℂ)) t * g t))
    (hbsum : ∀ t, ‖S.indicator (fun _ => (1 : ℂ)) t * g t
        + Sᶜ.indicator (fun _ => (1 : ℂ)) t * g t‖ ≤ C) :
    ((E.proj S).toClm).comp (pvmBorelOp E g hm hb)
      = pvmBorelOp E (fun t => S.indicator (fun _ => (1 : ℂ)) t * g t) hms hbs := by
  have hsplit : (fun t => S.indicator (fun _ => (1 : ℂ)) t * g t
      + Sᶜ.indicator (fun _ => (1 : ℂ)) t * g t) = g := by
    funext t
    by_cases h : t ∈ S <;>
      simp [Set.indicator_of_mem, Set.indicator_of_notMem, h]
  have hsS := pvmBorelOp_proj_sandwich E g hm hb hS hms hbs
  have hsC := pvmBorelOp_proj_sandwich E g hm hb hS.compl hmc hbc
  have hTsum : pvmBorelOp E g hm hb
      = pvmBorelOp E (fun t => S.indicator (fun _ => (1 : ℂ)) t * g t) hms hbs
        + pvmBorelOp E (fun t => Sᶜ.indicator (fun _ => (1 : ℂ)) t * g t) hmc hbc := by
    rw [pvmBorelOp_congr E hsplit.symm hm hb hmsum hbsum]
    exact pvmBorelOp_add E _ _ hms hbs hmc hbc hmsum hbsum
  ext x
  have hAx : pvmBorelOp E (fun t => S.indicator (fun _ => (1 : ℂ)) t * g t) hms hbs x
      = (E.proj S).toClm ((pvmBorelOp E g hm hb) ((E.proj S).toClm x)) := by
    conv_lhs => rw [← hsS]
    rfl
  have hBx : pvmBorelOp E (fun t => Sᶜ.indicator (fun _ => (1 : ℂ)) t * g t) hmc hbc x
      = (E.proj Sᶜ).toClm ((pvmBorelOp E g hm hb) ((E.proj Sᶜ).toClm x)) := by
    conv_lhs => rw [← hsC]
    rfl
  have hPA : (E.proj S).toClm
      (pvmBorelOp E (fun t => S.indicator (fun _ => (1 : ℂ)) t * g t) hms hbs x)
      = pvmBorelOp E (fun t => S.indicator (fun _ => (1 : ℂ)) t * g t) hms hbs x := by
    rw [hAx, proj_idem]
  have hPB : (E.proj S).toClm
      (pvmBorelOp E (fun t => Sᶜ.indicator (fun _ => (1 : ℂ)) t * g t) hmc hbc x) = 0 := by
    rw [hBx, proj_mul_compl]
  simp only [ContinuousLinearMap.coe_comp', Function.comp_apply]
  rw [hTsum]
  simp only [ContinuousLinearMap.add_apply, map_add, hPA, hPB, add_zero]

theorem proj_compl_mul (E : ProjectionValuedMeasure H) (S : Set ℝ) (v : H) :
    (E.proj Sᶜ).toClm ((E.proj S).toClm v) = 0 := by
  have h := E.proj_inter Sᶜ S
  rw [Set.compl_inter_self, E.proj_empty] at h
  have hv := congrArg (fun T : H →L[ℂ] H => T v) h
  simp only [ContinuousLinearMap.coe_comp', Function.comp_apply] at hv
  rw [← hv]
  simp [OrthogonalProjection.zero]

theorem pvmBorelOp_proj_right (E : ProjectionValuedMeasure H) (g : ℝ → ℂ) {C : ℝ}
    (hm : Measurable g) (hb : ∀ t, ‖g t‖ ≤ C) {S : Set ℝ} (hS : MeasurableSet S)
    (hms : Measurable (fun t => S.indicator (fun _ => (1 : ℂ)) t * g t))
    (hbs : ∀ t, ‖S.indicator (fun _ => (1 : ℂ)) t * g t‖ ≤ C)
    (hmc : Measurable (fun t => Sᶜ.indicator (fun _ => (1 : ℂ)) t * g t))
    (hbc : ∀ t, ‖Sᶜ.indicator (fun _ => (1 : ℂ)) t * g t‖ ≤ C)
    (hmsum : Measurable (fun t => S.indicator (fun _ => (1 : ℂ)) t * g t
        + Sᶜ.indicator (fun _ => (1 : ℂ)) t * g t))
    (hbsum : ∀ t, ‖S.indicator (fun _ => (1 : ℂ)) t * g t
        + Sᶜ.indicator (fun _ => (1 : ℂ)) t * g t‖ ≤ C) :
    (pvmBorelOp E g hm hb).comp ((E.proj S).toClm)
      = pvmBorelOp E (fun t => S.indicator (fun _ => (1 : ℂ)) t * g t) hms hbs := by
  have hsplit : (fun t => S.indicator (fun _ => (1 : ℂ)) t * g t
      + Sᶜ.indicator (fun _ => (1 : ℂ)) t * g t) = g := by
    funext t
    by_cases h : t ∈ S <;>
      simp [Set.indicator_of_mem, Set.indicator_of_notMem, h]
  have hsS := pvmBorelOp_proj_sandwich E g hm hb hS hms hbs
  have hsC := pvmBorelOp_proj_sandwich E g hm hb hS.compl hmc hbc
  have hTsum : pvmBorelOp E g hm hb
      = pvmBorelOp E (fun t => S.indicator (fun _ => (1 : ℂ)) t * g t) hms hbs
        + pvmBorelOp E (fun t => Sᶜ.indicator (fun _ => (1 : ℂ)) t * g t) hmc hbc := by
    rw [pvmBorelOp_congr E hsplit.symm hm hb hmsum hbsum]
    exact pvmBorelOp_add E _ _ hms hbs hmc hbc hmsum hbsum
  ext x
  have hAP : pvmBorelOp E (fun t => S.indicator (fun _ => (1 : ℂ)) t * g t) hms hbs
        ((E.proj S).toClm x)
      = pvmBorelOp E (fun t => S.indicator (fun _ => (1 : ℂ)) t * g t) hms hbs x := by
    have h1 : ∀ v : H,
        pvmBorelOp E (fun t => S.indicator (fun _ => (1 : ℂ)) t * g t) hms hbs v
          = (E.proj S).toClm ((pvmBorelOp E g hm hb) ((E.proj S).toClm v)) := by
      intro v
      conv_lhs => rw [← hsS]
      rfl
    rw [h1, h1 x, proj_idem]
  have hBP : pvmBorelOp E (fun t => Sᶜ.indicator (fun _ => (1 : ℂ)) t * g t) hmc hbc
      ((E.proj S).toClm x) = 0 := by
    have h2 : ∀ v : H,
        pvmBorelOp E (fun t => Sᶜ.indicator (fun _ => (1 : ℂ)) t * g t) hmc hbc v
          = (E.proj Sᶜ).toClm ((pvmBorelOp E g hm hb) ((E.proj Sᶜ).toClm v)) := by
      intro v
      conv_lhs => rw [← hsC]
      rfl
    rw [h2, proj_compl_mul]
    simp
  simp only [ContinuousLinearMap.coe_comp', Function.comp_apply]
  rw [hTsum]
  simp only [ContinuousLinearMap.add_apply, hAP, hBP, add_zero]

theorem pvmBorelOp_commutes_proj (E : ProjectionValuedMeasure H) (g : ℝ → ℂ) {C : ℝ}
    (hm : Measurable g) (hb : ∀ t, ‖g t‖ ≤ C) {S : Set ℝ} (hS : MeasurableSet S)
    (hms : Measurable (fun t => S.indicator (fun _ => (1 : ℂ)) t * g t))
    (hbs : ∀ t, ‖S.indicator (fun _ => (1 : ℂ)) t * g t‖ ≤ C)
    (hmc : Measurable (fun t => Sᶜ.indicator (fun _ => (1 : ℂ)) t * g t))
    (hbc : ∀ t, ‖Sᶜ.indicator (fun _ => (1 : ℂ)) t * g t‖ ≤ C)
    (hmsum : Measurable (fun t => S.indicator (fun _ => (1 : ℂ)) t * g t
        + Sᶜ.indicator (fun _ => (1 : ℂ)) t * g t))
    (hbsum : ∀ t, ‖S.indicator (fun _ => (1 : ℂ)) t * g t
        + Sᶜ.indicator (fun _ => (1 : ℂ)) t * g t‖ ≤ C) :
    ((E.proj S).toClm).comp (pvmBorelOp E g hm hb)
      = (pvmBorelOp E g hm hb).comp ((E.proj S).toClm) := by
  rw [pvmBorelOp_proj_left E g hm hb hS hms hbs hmc hbc hmsum hbsum,
      pvmBorelOp_proj_right E g hm hb hS hms hbs hmc hbc hmsum hbsum]

theorem norm_pvmBorelOp_le_of_real (E : ProjectionValuedMeasure H) (f : ℝ → ℂ) {C : ℝ}
    (hm : Measurable f) (hb : ∀ t, ‖f t‖ ≤ C)
    (hreal : ∀ t, (starRingEnd ℂ) (f t) = f t) :
    ‖pvmBorelOp E f hm hb‖ ≤ C := by
  have hC : 0 ≤ C := le_trans (norm_nonneg (f 0)) (hb 0)
  have hsa : IsSelfAdjoint (pvmBorelOp E f hm hb) :=
    pvmBorelOp_isSelfAdjoint E f hm hb hreal
  rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient _ hsa.isSymmetric]
  refine ciSup_le (fun x => ?_)
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [ContinuousLinearMap.rayleighQuotient,
      ContinuousLinearMap.reApplyInnerSelf_apply]
    simpa using hC
  · have hx0 : (0 : ℝ) < ‖x‖ ^ 2 := by positivity
    have hdiag : @inner ℂ H _ ((pvmBorelOp E f hm hb) x) x
        = (starRingEnd ℂ) (∫ t, f t ∂(scalarPVMMeasure E x)) := by
      rw [← inner_conj_symm, inner_pvmBorelOp_self]
    have hle : ‖(∫ t, f t ∂(scalarPVMMeasure E x))‖ ≤ C * ‖x‖ ^ 2 :=
      norm_integral_scalarPVMMeasure_le E x hb
    have hre : |RCLike.re (@inner ℂ H _ ((pvmBorelOp E f hm hb) x) x)| ≤ C * ‖x‖ ^ 2 := by
      rw [hdiag]
      calc |RCLike.re ((starRingEnd ℂ) (∫ t, f t ∂(scalarPVMMeasure E x)))|
          = |RCLike.re (∫ t, f t ∂(scalarPVMMeasure E x))| := by simp
        _ ≤ ‖(∫ t, f t ∂(scalarPVMMeasure E x))‖ := RCLike.abs_re_le_norm _
        _ ≤ C * ‖x‖ ^ 2 := hle
    simp only [ContinuousLinearMap.rayleighQuotient,
      ContinuousLinearMap.reApplyInnerSelf_apply, abs_div, abs_sq]
    rw [div_le_iff₀ hx0]
    exact hre

theorem norm_pvmBorelOp_apply_le_of_real (E : ProjectionValuedMeasure H) (f : ℝ → ℂ)
    {C : ℝ} (hm : Measurable f) (hb : ∀ t, ‖f t‖ ≤ C)
    (hreal : ∀ t, (starRingEnd ℂ) (f t) = f t) (x : H) :
    ‖(pvmBorelOp E f hm hb) x‖ ≤ C * ‖x‖ :=
  (pvmBorelOp E f hm hb).le_of_opNorm_le (norm_pvmBorelOp_le_of_real E f hm hb hreal) x

theorem pvmBorelOp_mul_indicator (E : ProjectionValuedMeasure H) (f : ℝ → ℂ)
    {C C₁ : ℝ} (hm : Measurable f) (hb : ∀ t, ‖f t‖ ≤ C) {S : Set ℝ}
    (hS : MeasurableSet S)
    (hm1 : Measurable (fun t => S.indicator (fun _ => (1 : ℂ)) t))
    (hb1 : ∀ t, ‖S.indicator (fun _ => (1 : ℂ)) t‖ ≤ C₁)
    (hms : Measurable (fun t => S.indicator (fun _ => (1 : ℂ)) t * f t))
    (hbs : ∀ t, ‖S.indicator (fun _ => (1 : ℂ)) t * f t‖ ≤ C)
    (hmc : Measurable (fun t => Sᶜ.indicator (fun _ => (1 : ℂ)) t * f t))
    (hbc : ∀ t, ‖Sᶜ.indicator (fun _ => (1 : ℂ)) t * f t‖ ≤ C)
    (hmsum : Measurable (fun t => S.indicator (fun _ => (1 : ℂ)) t * f t
        + Sᶜ.indicator (fun _ => (1 : ℂ)) t * f t))
    (hbsum : ∀ t, ‖S.indicator (fun _ => (1 : ℂ)) t * f t
        + Sᶜ.indicator (fun _ => (1 : ℂ)) t * f t‖ ≤ C) :
    (pvmBorelOp E f hm hb).comp
        (pvmBorelOp E (fun t => S.indicator (fun _ => (1 : ℂ)) t) hm1 hb1)
      = pvmBorelOp E (fun t => S.indicator (fun _ => (1 : ℂ)) t * f t) hms hbs := by
  rw [pvmBorelOp_indicator E hS hm1 hb1]
  exact pvmBorelOp_proj_right E f hm hb hS hms hbs hmc hbc hmsum hbsum

theorem integral_scalarPVMMeasure_tendsto_of_dominated (E : ProjectionValuedMeasure H)
    (v : H) {g : ℕ → ℝ → ℂ} {G : ℝ → ℂ} {C : ℝ}
    (hmeas : ∀ n, Measurable (g n)) (hbdd : ∀ n t, ‖g n t‖ ≤ C)
    (hlim : ∀ t, Filter.Tendsto (fun n => g n t) Filter.atTop (nhds (G t))) :
    Filter.Tendsto (fun n => ∫ t, g n t ∂(scalarPVMMeasure E v)) Filter.atTop
      (nhds (∫ t, G t ∂(scalarPVMMeasure E v))) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => (hmeas n).aestronglyMeasurable) (integrable_const C)
    (fun n => Filter.Eventually.of_forall (fun t => hbdd n t))
    (Filter.Eventually.of_forall hlim)

theorem offDiagIntegral_tendsto_of_dominated (E : ProjectionValuedMeasure H)
    {g : ℕ → ℝ → ℂ} {G : ℝ → ℂ} {C : ℝ}
    (hmeas : ∀ n, Measurable (g n)) (hbdd : ∀ n t, ‖g n t‖ ≤ C)
    (hlim : ∀ t, Filter.Tendsto (fun n => g n t) Filter.atTop (nhds (G t))) (x y : H) :
    Filter.Tendsto (fun n => offDiagIntegral E (g n) x y) Filter.atTop
      (nhds (offDiagIntegral E G x y)) := by
  simp only [offDiagIntegral]
  have h₁ := integral_scalarPVMMeasure_tendsto_of_dominated E (x + y) hmeas hbdd hlim
  have h₂ := integral_scalarPVMMeasure_tendsto_of_dominated E (x - y) hmeas hbdd hlim
  have h₃ := integral_scalarPVMMeasure_tendsto_of_dominated E (x - Complex.I • y)
    hmeas hbdd hlim
  have h₄ := integral_scalarPVMMeasure_tendsto_of_dominated E (x + Complex.I • y)
    hmeas hbdd hlim
  exact (((h₁.sub h₂).add (((h₃.sub h₄)).mul tendsto_const_nhds)).div_const 4)

theorem pvmBorelOp_tendsto_weak (E : ProjectionValuedMeasure H)
    {g : ℕ → ℝ → ℂ} {G : ℝ → ℂ} {C : ℝ}
    (hmeas : ∀ n, Measurable (g n)) (hbdd : ∀ n t, ‖g n t‖ ≤ C)
    (hmG : Measurable G) (hbG : ∀ t, ‖G t‖ ≤ C)
    (hlim : ∀ t, Filter.Tendsto (fun n => g n t) Filter.atTop (nhds (G t))) (x y : H) :
    Filter.Tendsto (fun n => @inner ℂ H _ x ((pvmBorelOp E (g n) (hmeas n) (fun t => hbdd n t)) y))
      Filter.atTop (nhds (@inner ℂ H _ x ((pvmBorelOp E G hmG hbG) y))) := by
  simp only [inner_pvmBorelOp]
  exact offDiagIntegral_tendsto_of_dominated E hmeas hbdd hlim x y

private theorem indicator_mul_bound {S : Set ℝ} {g : ℝ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ t, ‖g t‖ ≤ C) (t : ℝ) :
    ‖S.indicator (fun _ => (1 : ℂ)) t * g t‖ ≤ C := by
  by_cases h : t ∈ S
  · rw [Set.indicator_of_mem h, one_mul]; exact hb t
  · rw [Set.indicator_of_notMem h, zero_mul, norm_zero]; exact hC

private theorem indicator_mul_meas {S : Set ℝ} (hS : MeasurableSet S) {g : ℝ → ℂ}
    (hm : Measurable g) :
    Measurable (fun t => S.indicator (fun _ => (1 : ℂ)) t * g t) :=
  (measurable_const.indicator hS).mul hm

private theorem indicator_split (S : Set ℝ) (g : ℝ → ℂ) :
    (fun t => S.indicator (fun _ => (1 : ℂ)) t * g t
      + Sᶜ.indicator (fun _ => (1 : ℂ)) t * g t) = g := by
  funext t
  by_cases h : t ∈ S <;>
    simp [Set.indicator_of_mem, Set.indicator_of_notMem, h]

theorem pvmBorelOp_proj_right_of (E : ProjectionValuedMeasure H) (g : ℝ → ℂ) {C : ℝ}
    (hm : Measurable g) (hb : ∀ t, ‖g t‖ ≤ C) {S : Set ℝ} (hS : MeasurableSet S)
    (hms : Measurable (fun t => S.indicator (fun _ => (1 : ℂ)) t * g t))
    (hbs : ∀ t, ‖S.indicator (fun _ => (1 : ℂ)) t * g t‖ ≤ C) :
    (pvmBorelOp E g hm hb).comp ((E.proj S).toClm)
      = pvmBorelOp E (fun t => S.indicator (fun _ => (1 : ℂ)) t * g t) hms hbs := by
  have hC : 0 ≤ C := le_trans (norm_nonneg (g 0)) (hb 0)
  have hsum := indicator_split S g
  refine pvmBorelOp_proj_right E g hm hb hS hms hbs
    (indicator_mul_meas hS.compl hm) (indicator_mul_bound hC hb) ?_ ?_
  · rw [hsum]; exact hm
  · intro t; rw [congrFun hsum t]; exact hb t

theorem pvmBorelOp_proj_left_of (E : ProjectionValuedMeasure H) (g : ℝ → ℂ) {C : ℝ}
    (hm : Measurable g) (hb : ∀ t, ‖g t‖ ≤ C) {S : Set ℝ} (hS : MeasurableSet S)
    (hms : Measurable (fun t => S.indicator (fun _ => (1 : ℂ)) t * g t))
    (hbs : ∀ t, ‖S.indicator (fun _ => (1 : ℂ)) t * g t‖ ≤ C) :
    ((E.proj S).toClm).comp (pvmBorelOp E g hm hb)
      = pvmBorelOp E (fun t => S.indicator (fun _ => (1 : ℂ)) t * g t) hms hbs := by
  have hC : 0 ≤ C := le_trans (norm_nonneg (g 0)) (hb 0)
  have hsum := indicator_split S g
  refine pvmBorelOp_proj_left E g hm hb hS hms hbs
    (indicator_mul_meas hS.compl hm) (indicator_mul_bound hC hb) ?_ ?_
  · rw [hsum]; exact hm
  · intro t; rw [congrFun hsum t]; exact hb t

theorem pvmBorelOp_congr' (E : ProjectionValuedMeasure H) {f₁ f₂ : ℝ → ℂ} (h : f₁ = f₂)
    {C₁ C₂ : ℝ} (m₁ : Measurable f₁) (b₁ : ∀ t, ‖f₁ t‖ ≤ C₁)
    (m₂ : Measurable f₂) (b₂ : ∀ t, ‖f₂ t‖ ≤ C₂) :
    pvmBorelOp E f₁ m₁ b₁ = pvmBorelOp E f₂ m₂ b₂ := by
  subst h; rfl

private theorem indicator_const_eq_smul (S : Set ℝ) (c : ℂ) :
    (fun t => S.indicator (fun _ => c) t)
      = fun t => c • (S.indicator (fun _ => (1 : ℂ)) t) := by
  funext t
  by_cases h : t ∈ S <;>
    simp [Set.indicator_of_mem, Set.indicator_of_notMem, h]

private theorem one_indicator_meas {S : Set ℝ} (hS : MeasurableSet S) :
    Measurable (fun t => S.indicator (fun _ => (1 : ℂ)) t) :=
  measurable_const.indicator hS

private theorem one_indicator_bound (S : Set ℝ) (t : ℝ) :
    ‖S.indicator (fun _ => (1 : ℂ)) t‖ ≤ 1 := by
  by_cases h : t ∈ S <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, h]

theorem pvmBorelOp_mul_const_indicator (E : ProjectionValuedMeasure H) (f : ℝ → ℂ)
    (c : ℂ) {S : Set ℝ} (hS : MeasurableSet S) {Cf Cg Cp : ℝ}
    (hmf : Measurable f) (hbf : ∀ t, ‖f t‖ ≤ Cf)
    (hmg : Measurable (fun t => S.indicator (fun _ => c) t))
    (hbg : ∀ t, ‖S.indicator (fun _ => c) t‖ ≤ Cg)
    (hmp : Measurable (fun t => S.indicator (fun _ => c) t * f t))
    (hbp : ∀ t, ‖S.indicator (fun _ => c) t * f t‖ ≤ Cp) :
    (pvmBorelOp E f hmf hbf).comp
        (pvmBorelOp E (fun t => S.indicator (fun _ => c) t) hmg hbg)
      = pvmBorelOp E (fun t => S.indicator (fun _ => c) t * f t) hmp hbp := by
  have hCf : 0 ≤ Cf := le_trans (norm_nonneg (f 0)) (hbf 0)
  have hm1 := one_indicator_meas hS
  have hb1 := one_indicator_bound S
  have hmsf : Measurable (fun t => S.indicator (fun _ => (1 : ℂ)) t * f t) :=
    indicator_mul_meas hS hmf
  have hbsf : ∀ t, ‖S.indicator (fun _ => (1 : ℂ)) t * f t‖ ≤ Cf :=
    indicator_mul_bound hCf hbf
  have hmcsf : Measurable (fun t => c • (S.indicator (fun _ => (1 : ℂ)) t * f t)) :=
    hmsf.const_smul c
  have hbcsf : ∀ t, ‖c • (S.indicator (fun _ => (1 : ℂ)) t * f t)‖ ≤ ‖c‖ * Cf := by
    intro t
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hbsf t) (norm_nonneg c)
  have hgc : pvmBorelOp E (fun t => S.indicator (fun _ => c) t) hmg hbg
      = c • ((E.proj S).toClm) := by
    rw [pvmBorelOp_congr' E (indicator_const_eq_smul S c) hmg hbg
      (hm1.const_smul c) (fun t => by
        rw [← congrFun (indicator_const_eq_smul S c) t]; exact hbg t)]
    rw [pvmBorelOp_const_smul E c _ hm1 hb1, pvmBorelOp_indicator E hS hm1 hb1]
  rw [hgc, ContinuousLinearMap.comp_smul, pvmBorelOp_proj_right_of E f hmf hbf hS hmsf hbsf,
      ← pvmBorelOp_const_smul E c _ hmsf hbsf hmcsf hbcsf]
  refine pvmBorelOp_congr' E ?_ hmcsf hbcsf hmp hbp
  funext t
  by_cases h : t ∈ S <;>
    simp [Set.indicator_of_mem, Set.indicator_of_notMem, h]

private theorem simpleFunc_bounded (s : MeasureTheory.SimpleFunc ℝ ℂ) :
    ∃ C : ℝ, ∀ t : ℝ, ‖s t‖ ≤ C := by
  obtain ⟨C, hC⟩ := (s.map (fun z : ℂ => ‖z‖)).exists_forall_le
  exact ⟨C, fun t => hC t⟩

private theorem mul_bound {a b : ℝ → ℂ} {Ca Cb : ℝ}
    (hCa : 0 ≤ Ca) (ha : ∀ t, ‖a t‖ ≤ Ca) (hb : ∀ t, ‖b t‖ ≤ Cb) (t : ℝ) :
    ‖a t * b t‖ ≤ Ca * Cb := by
  rw [norm_mul]
  exact mul_le_mul (ha t) (hb t) (norm_nonneg _) hCa

private def MulThrough (E : ProjectionValuedMeasure H)
    (s : MeasureTheory.SimpleFunc ℝ ℂ) : Prop :=
  ∀ (f : ℝ → ℂ) {Cf Cg Cp : ℝ}
    (hmf : Measurable f) (hbf : ∀ t, ‖f t‖ ≤ Cf)
    (hmg : Measurable (⇑s)) (hbg : ∀ t, ‖s t‖ ≤ Cg)
    (hmp : Measurable (fun t => s t * f t)) (hbp : ∀ t, ‖s t * f t‖ ≤ Cp),
    (pvmBorelOp E f hmf hbf).comp (pvmBorelOp E (⇑s) hmg hbg)
      = pvmBorelOp E (fun t => s t * f t) hmp hbp

private theorem mulThrough_all (E : ProjectionValuedMeasure H)
    (s : MeasureTheory.SimpleFunc ℝ ℂ) : MulThrough E s := by
  induction s using MeasureTheory.SimpleFunc.induction with
  | @const c S hS =>
      intro f Cf Cg Cp hmf hbf hmg hbg hmp hbp
      have hcoe : ⇑(MeasureTheory.SimpleFunc.piecewise S hS
          (MeasureTheory.SimpleFunc.const ℝ c) (MeasureTheory.SimpleFunc.const ℝ 0))
          = fun t => S.indicator (fun _ => c) t := by
        funext t
        by_cases h : t ∈ S <;>
          simp [MeasureTheory.SimpleFunc.coe_piecewise, Set.piecewise, h,
            Set.indicator_of_mem, Set.indicator_of_notMem]
      have hmg' : Measurable (fun t => S.indicator (fun _ => c) t) := hcoe ▸ hmg
      have hbg' : ∀ t, ‖S.indicator (fun _ => c) t‖ ≤ Cg := by
        intro t; rw [← congrFun hcoe t]; exact hbg t
      have hmp' : Measurable (fun t => S.indicator (fun _ => c) t * f t) := hmg'.mul hmf
      have hbp' : ∀ t, ‖S.indicator (fun _ => c) t * f t‖ ≤ Cp := by
        intro t; rw [← congrFun hcoe t]; exact hbp t
      rw [pvmBorelOp_congr' E hcoe hmg hbg hmg' hbg',
          pvmBorelOp_congr' E (by rw [hcoe] :
            (fun t => (MeasureTheory.SimpleFunc.piecewise S hS
              (MeasureTheory.SimpleFunc.const ℝ c)
              (MeasureTheory.SimpleFunc.const ℝ 0)) t * f t)
              = fun t => S.indicator (fun _ => c) t * f t) hmp hbp hmp' hbp']
      exact pvmBorelOp_mul_const_indicator E f c hS hmf hbf hmg' hbg' hmp' hbp'
  | @add s₁ s₂ _hdisj ih₁ ih₂ =>
      intro f Cf Cg Cp hmf hbf hmg hbg hmp hbp
      have hCf : 0 ≤ Cf := le_trans (norm_nonneg (f 0)) (hbf 0)
      obtain ⟨C₁, hC₁⟩ := simpleFunc_bounded s₁
      obtain ⟨C₂, hC₂⟩ := simpleFunc_bounded s₂
      have hC₁0 : 0 ≤ C₁ := le_trans (norm_nonneg _) (hC₁ 0)
      have hC₂0 : 0 ≤ C₂ := le_trans (norm_nonneg _) (hC₂ 0)
      have hm₁ : Measurable (⇑s₁) := s₁.measurable
      have hm₂ : Measurable (⇑s₂) := s₂.measurable
      have hmp₁ : Measurable (fun t => s₁ t * f t) := hm₁.mul hmf
      have hmp₂ : Measurable (fun t => s₂ t * f t) := hm₂.mul hmf
      have hbp₁ : ∀ t, ‖s₁ t * f t‖ ≤ C₁ * Cf := mul_bound hC₁0 hC₁ hbf
      have hbp₂ : ∀ t, ‖s₂ t * f t‖ ≤ C₂ * Cf := mul_bound hC₂0 hC₂ hbf
      have hcoe : ⇑(s₁ + s₂) = fun t => s₁ t + s₂ t := by
        funext t; simp [MeasureTheory.SimpleFunc.coe_add]
      have hsplit : (fun t => (s₁ + s₂) t * f t)
          = fun t => s₁ t * f t + s₂ t * f t := by
        funext t; rw [congrFun hcoe t]; ring
      have hAdd : pvmBorelOp E (⇑(s₁ + s₂)) hmg hbg
          = pvmBorelOp E (⇑s₁) hm₁ hC₁ + pvmBorelOp E (⇑s₂) hm₂ hC₂ := by
        rw [pvmBorelOp_congr' E hcoe hmg hbg (hm₁.add hm₂)
          (fun t => by rw [← congrFun hcoe t]; exact hbg t)]
        exact pvmBorelOp_add E _ _ hm₁ hC₁ hm₂ hC₂ _ _
      rw [hAdd, ContinuousLinearMap.comp_add,
          ih₁ f hmf hbf hm₁ hC₁ hmp₁ hbp₁, ih₂ f hmf hbf hm₂ hC₂ hmp₂ hbp₂,
          pvmBorelOp_congr' E hsplit hmp hbp (hmp₁.add hmp₂)
            (fun t => by rw [← congrFun hsplit t]; exact hbp t)]
      exact (pvmBorelOp_add E _ _ hmp₁ hbp₁ hmp₂ hbp₂ _ _).symm

theorem pvmBorelOp_mul (E : ProjectionValuedMeasure H) (f g : ℝ → ℂ) {Cf Cg Cp : ℝ}
    (hmf : Measurable f) (hbf : ∀ t, ‖f t‖ ≤ Cf)
    (hmg : Measurable g) (hbg : ∀ t, ‖g t‖ ≤ Cg)
    (hmp : Measurable (fun t => g t * f t)) (hbp : ∀ t, ‖g t * f t‖ ≤ Cp) :
    (pvmBorelOp E f hmf hbf).comp (pvmBorelOp E g hmg hbg)
      = pvmBorelOp E (fun t => g t * f t) hmp hbp := by
  have hCf : 0 ≤ Cf := le_trans (norm_nonneg (f 0)) (hbf 0)
  have hCg : 0 ≤ Cg := le_trans (norm_nonneg (g 0)) (hbg 0)
  set sq : ℕ → MeasureTheory.SimpleFunc ℝ ℂ :=
    fun n => MeasureTheory.SimpleFunc.approxOn g hmg Set.univ 0 (Set.mem_univ 0) n with hsq
  have hs_meas : ∀ n, Measurable (⇑(sq n)) := fun n => (sq n).measurable
  have hs_bdd : ∀ n t, ‖(sq n) t‖ ≤ 2 * Cg := by
    intro n t
    have h := MeasureTheory.SimpleFunc.norm_approxOn_y₀_le hmg (Set.mem_univ (0 : ℂ)) t n
    simp only [sub_zero] at h
    calc ‖(sq n) t‖ ≤ ‖g t‖ + ‖g t‖ := h
      _ ≤ Cg + Cg := by gcongr <;> exact hbg t
      _ = 2 * Cg := by ring
  have hs_lim : ∀ t, Filter.Tendsto (fun n => (sq n) t) Filter.atTop (nhds (g t)) := by
    intro t
    exact MeasureTheory.SimpleFunc.tendsto_approxOn hmg (Set.mem_univ (0 : ℂ)) (by simp)
  have hp_meas : ∀ n, Measurable (fun t => (sq n) t * f t) := fun n => (hs_meas n).mul hmf
  have hp_bdd : ∀ n t, ‖(sq n) t * f t‖ ≤ (2 * Cg) * Cf := by
    intro n t
    exact mul_bound (by positivity) (hs_bdd n) hbf t
  have hp_lim : ∀ t, Filter.Tendsto (fun n => (sq n) t * f t) Filter.atTop
      (nhds (g t * f t)) := fun t => (hs_lim t).mul tendsto_const_nhds
  have hbg2 : ∀ t, ‖g t‖ ≤ 2 * Cg := fun t => le_trans (hbg t) (by linarith)
  have hbp2 : ∀ t, ‖g t * f t‖ ≤ (2 * Cg) * Cf := mul_bound (by positivity) hbg2 hbf
  set Tf := pvmBorelOp E f hmf hbf with hTf
  refine ContinuousLinearMap.ext (fun y => ?_)
  refine ext_inner_left ℂ (fun x => ?_)
  have hadj : ∀ v : H, @inner ℂ H _ x (Tf v)
      = @inner ℂ H _ ((ContinuousLinearMap.adjoint Tf) x) v :=
    fun v => (ContinuousLinearMap.adjoint_inner_left Tf v x).symm
  have key : ∀ n : ℕ,
      @inner ℂ H _ ((ContinuousLinearMap.adjoint Tf) x)
        ((pvmBorelOp E (⇑(sq n)) (hs_meas n) (hs_bdd n)) y)
      = @inner ℂ H _ x
        ((pvmBorelOp E (fun t => (sq n) t * f t) (hp_meas n) (hp_bdd n)) y) := by
    intro n
    rw [← hadj]
    have := mulThrough_all E (sq n) f hmf hbf (hs_meas n) (hs_bdd n)
      (hp_meas n) (hp_bdd n)
    rw [← this]
    rfl
  have hL := pvmBorelOp_tendsto_weak E hs_meas hs_bdd hmg hbg2 hs_lim
    ((ContinuousLinearMap.adjoint Tf) x) y
  have hR := pvmBorelOp_tendsto_weak E hp_meas hp_bdd hmp hbp2 hp_lim x y
  simp only [key] at hL
  have hlimeq := tendsto_nhds_unique hL hR
  simp only [ContinuousLinearMap.coe_comp', Function.comp_apply]
  rw [pvmBorelOp_congr' E rfl hmg hbg hmg hbg2,
      pvmBorelOp_congr' E rfl hmp hbp hmp hbp2, hadj, hlimeq]

theorem norm_pvmBorelOp_apply_le_sharp (E : ProjectionValuedMeasure H) (f : ℝ → ℂ)
    {C : ℝ} (hm : Measurable f) (hb : ∀ t, ‖f t‖ ≤ C) (x : H) :
    ‖(pvmBorelOp E f hm hb) x‖ ≤ C * ‖x‖ := by
  have hC : 0 ≤ C := le_trans (norm_nonneg (f 0)) (hb 0)
  have hmc : Measurable (fun t => (starRingEnd ℂ) (f t)) :=
    continuous_star.measurable.comp hm
  have hbc : ∀ t, ‖(starRingEnd ℂ) (f t)‖ ≤ C := by
    intro t; rw [RCLike.norm_conj]; exact hb t
  have hmp : Measurable (fun t => f t * (starRingEnd ℂ) (f t)) := hm.mul hmc
  have hbp : ∀ t, ‖f t * (starRingEnd ℂ) (f t)‖ ≤ C * C := by
    intro t
    rw [norm_mul]
    exact mul_le_mul (hb t) (hbc t) (norm_nonneg _) hC
  set T := pvmBorelOp E f hm hb with hT
  have hadj : ContinuousLinearMap.adjoint T = pvmBorelOp E (fun t => (starRingEnd ℂ) (f t)) hmc hbc :=
    adjoint_pvmBorelOp E f hm hb hmc hbc
  have hmul := pvmBorelOp_mul E (fun t => (starRingEnd ℂ) (f t)) f hmc hbc hm hb hmp hbp
  have hstep : @inner ℂ H _ (T x) (T x)
      = ∫ t, f t * (starRingEnd ℂ) (f t) ∂(scalarPVMMeasure E x) := by
    rw [← ContinuousLinearMap.adjoint_inner_right T x (T x), hadj]
    have : (pvmBorelOp E (fun t => (starRingEnd ℂ) (f t)) hmc hbc) (T x)
        = (pvmBorelOp E (fun t => f t * (starRingEnd ℂ) (f t)) hmp hbp) x := by
      rw [← hmul]; rfl
    rw [this, inner_pvmBorelOp_self]
  have hnormsq : ‖T x‖ ^ 2 = ‖(∫ t, f t * (starRingEnd ℂ) (f t) ∂(scalarPVMMeasure E x))‖ := by
    rw [← hstep, inner_self_eq_norm_sq_to_K]
    simp
  have hle : ‖(∫ t, f t * (starRingEnd ℂ) (f t) ∂(scalarPVMMeasure E x))‖ ≤ (C * C) * ‖x‖ ^ 2 :=
    norm_integral_scalarPVMMeasure_le E x hbp
  have hfinal : ‖T x‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
    rw [hnormsq]
    calc ‖(∫ t, f t * (starRingEnd ℂ) (f t) ∂(scalarPVMMeasure E x))‖
        ≤ (C * C) * ‖x‖ ^ 2 := hle
      _ = (C * ‖x‖) ^ 2 := by ring
  nlinarith [norm_nonneg (T x), norm_nonneg x, mul_nonneg hC (norm_nonneg x)]

theorem norm_pvmBorelOp_le_sharp (E : ProjectionValuedMeasure H) (f : ℝ → ℂ)
    {C : ℝ} (hm : Measurable f) (hb : ∀ t, ‖f t‖ ≤ C) :
    ‖pvmBorelOp E f hm hb‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ (le_trans (norm_nonneg (f 0)) (hb 0))
    (fun x => norm_pvmBorelOp_apply_le_sharp E f hm hb x)

theorem norm_pvmBorelOp_apply_sq (E : ProjectionValuedMeasure H) (f : ℝ → ℂ)
    {C : ℝ} (hm : Measurable f) (hb : ∀ t, ‖f t‖ ≤ C) (x : H) :
    ‖(pvmBorelOp E f hm hb) x‖ ^ 2 = ∫ t, ‖f t‖ ^ 2 ∂(scalarPVMMeasure E x) := by
  have hC : 0 ≤ C := le_trans (norm_nonneg (f 0)) (hb 0)
  have hmc : Measurable (fun t => (starRingEnd ℂ) (f t)) :=
    continuous_star.measurable.comp hm
  have hbc : ∀ t, ‖(starRingEnd ℂ) (f t)‖ ≤ C := by
    intro t; rw [RCLike.norm_conj]; exact hb t
  have hmp : Measurable (fun t => f t * (starRingEnd ℂ) (f t)) := hm.mul hmc
  have hbp : ∀ t, ‖f t * (starRingEnd ℂ) (f t)‖ ≤ C * C := by
    intro t
    rw [norm_mul]
    exact mul_le_mul (hb t) (hbc t) (norm_nonneg _) hC
  set T := pvmBorelOp E f hm hb with hT
  have hadj : ContinuousLinearMap.adjoint T
      = pvmBorelOp E (fun t => (starRingEnd ℂ) (f t)) hmc hbc :=
    adjoint_pvmBorelOp E f hm hb hmc hbc
  have hmul := pvmBorelOp_mul E (fun t => (starRingEnd ℂ) (f t)) f hmc hbc hm hb hmp hbp
  have hstep : @inner ℂ H _ (T x) (T x)
      = ∫ t, f t * (starRingEnd ℂ) (f t) ∂(scalarPVMMeasure E x) := by
    rw [← ContinuousLinearMap.adjoint_inner_right T x (T x), hadj]
    have hcomp : (pvmBorelOp E (fun t => (starRingEnd ℂ) (f t)) hmc hbc) (T x)
        = (pvmBorelOp E (fun t => f t * (starRingEnd ℂ) (f t)) hmp hbp) x := by
      rw [← hmul]; rfl
    rw [hcomp, inner_pvmBorelOp_self]
  have hmodulus : (fun t => f t * (starRingEnd ℂ) (f t))
      = fun t => ((‖f t‖ ^ 2 : ℝ) : ℂ) := by
    funext t
    rw [Complex.mul_conj]
    norm_cast
    rw [Complex.normSq_eq_norm_sq]
  rw [hmodulus] at hstep
  have hof : (∫ t, ((‖f t‖ ^ 2 : ℝ) : ℂ) ∂(scalarPVMMeasure E x))
      = ((∫ t, ‖f t‖ ^ 2 ∂(scalarPVMMeasure E x) : ℝ) : ℂ) := integral_ofReal
  rw [hof] at hstep
  have hlhs : @inner ℂ H _ (T x) (T x) = ((‖T x‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [hlhs] at hstep
  exact_mod_cast hstep

noncomputable def symTrunc (f : ℝ → ℂ) (n : ℕ) : ℝ → ℂ :=
  fun t => if ‖f t‖ ≤ (n : ℝ) then f t else 0

theorem symTrunc_measurable {f : ℝ → ℂ} (hf : Measurable f) (n : ℕ) :
    Measurable (symTrunc f n) := by
  unfold symTrunc
  exact Measurable.ite (measurableSet_le hf.norm measurable_const) hf measurable_const

theorem symTrunc_norm_le (f : ℝ → ℂ) (n : ℕ) (t : ℝ) : ‖symTrunc f n t‖ ≤ (n : ℝ) := by
  unfold symTrunc
  split_ifs with h
  · exact h
  · simp

theorem symTrunc_eq_of_le {f : ℝ → ℂ} {n : ℕ} {t : ℝ} (h : ‖f t‖ ≤ (n : ℝ)) :
    symTrunc f n t = f t := if_pos h

theorem symTrunc_tendsto (f : ℝ → ℂ) (t : ℝ) :
    Filter.Tendsto (fun n => symTrunc f n t) Filter.atTop (nhds (f t)) := by
  obtain ⟨N, hN⟩ := exists_nat_ge ‖f t‖
  refine tendsto_atTop_of_eventually_const (i₀ := N) (fun n hn => ?_)
  exact symTrunc_eq_of_le (le_trans hN (Nat.cast_le.mpr hn))

theorem pvmBorelOp_sub (E : ProjectionValuedMeasure H) (f g : ℝ → ℂ) {Cf Cg Cs : ℝ}
    (hmf : Measurable f) (hbf : ∀ t, ‖f t‖ ≤ Cf)
    (hmg : Measurable g) (hbg : ∀ t, ‖g t‖ ≤ Cg)
    (hms : Measurable (fun t => f t - g t)) (hbs : ∀ t, ‖f t - g t‖ ≤ Cs) :
    pvmBorelOp E (fun t => f t - g t) hms hbs
      = pvmBorelOp E f hmf hbf - pvmBorelOp E g hmg hbg := by
  ext y
  refine ext_inner_left ℂ (fun x => ?_)
  rw [inner_pvmBorelOp, offDiagIntegral_sub_of_bounded E f g x y hmf hmg hbf hbg,
      ContinuousLinearMap.sub_apply, inner_sub_right, inner_pvmBorelOp, inner_pvmBorelOp]

theorem tendsto_tail_integral (E : ProjectionValuedMeasure H) (f : ℝ → ℂ)
    (hf : Measurable f) (x : H)
    (hint : Integrable (fun t => ‖f t‖ ^ 2) (scalarPVMMeasure E x)) :
    Filter.Tendsto
      (fun N : ℕ => ∫ t, ({s : ℝ | (N : ℝ) < ‖f s‖}.indicator (fun s => ‖f s‖ ^ 2)) t
        ∂(scalarPVMMeasure E x))
      Filter.atTop (nhds 0) := by
  have hmeasN : ∀ N : ℕ, MeasurableSet {s : ℝ | (N : ℝ) < ‖f s‖} := fun N =>
    measurableSet_lt measurable_const hf.norm
  have hAE : ∀ N : ℕ, AEStronglyMeasurable
      (fun t => ({s : ℝ | (N : ℝ) < ‖f s‖}.indicator (fun s => ‖f s‖ ^ 2)) t)
      (scalarPVMMeasure E x) := fun N =>
    ((hf.norm.pow_const 2).indicator (hmeasN N)).aestronglyMeasurable
  have hdom : ∀ N : ℕ, ∀ᵐ t ∂(scalarPVMMeasure E x),
      ‖({s : ℝ | (N : ℝ) < ‖f s‖}.indicator (fun s => ‖f s‖ ^ 2)) t‖ ≤ ‖f t‖ ^ 2 := by
    intro N
    refine Filter.Eventually.of_forall (fun t => ?_)
    by_cases h : t ∈ {s : ℝ | (N : ℝ) < ‖f s‖}
    · rw [Set.indicator_of_mem h]
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    · rw [Set.indicator_of_notMem h, norm_zero]
      positivity
  have hlim : ∀ᵐ t ∂(scalarPVMMeasure E x), Filter.Tendsto
      (fun N : ℕ => ({s : ℝ | (N : ℝ) < ‖f s‖}.indicator (fun s => ‖f s‖ ^ 2)) t)
      Filter.atTop (nhds 0) := by
    refine Filter.Eventually.of_forall (fun t => ?_)
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge ‖f t‖
    refine tendsto_atTop_of_eventually_const (i₀ := N₀) (fun N hN => ?_)
    have : t ∉ {s : ℝ | (N : ℝ) < ‖f s‖} := by
      simp only [Set.mem_setOf_eq, not_lt]
      exact le_trans hN₀ (Nat.cast_le.mpr hN)
    rw [Set.indicator_of_notMem this]
  have := tendsto_integral_of_dominated_convergence (fun t => ‖f t‖ ^ 2) hAE hint hdom hlim
  simpa using this

theorem norm_symTrunc_sub_le_of_ge (f : ℝ → ℂ) {N n m : ℕ} (hn : N ≤ n) (hm : N ≤ m)
    (t : ℝ) :
    ‖symTrunc f n t - symTrunc f m t‖
      ≤ {s : ℝ | (N : ℝ) < ‖f s‖}.indicator (fun s => ‖f s‖) t := by
  by_cases hN : ‖f t‖ ≤ (N : ℝ)
  · have h1 : ‖f t‖ ≤ (n : ℝ) := le_trans hN (Nat.cast_le.mpr hn)
    have h2 : ‖f t‖ ≤ (m : ℝ) := le_trans hN (Nat.cast_le.mpr hm)
    rw [symTrunc_eq_of_le h1, symTrunc_eq_of_le h2, sub_self, norm_zero]
    exact Set.indicator_apply_nonneg (fun _ => norm_nonneg _)
  · rw [not_le] at hN
    rw [Set.indicator_of_mem (show t ∈ {s : ℝ | (N : ℝ) < ‖f s‖} from hN)]
    unfold symTrunc
    split_ifs <;> simp

theorem cauchySeq_pvmBorelOp_symTrunc (E : ProjectionValuedMeasure H) (f : ℝ → ℂ)
    (hf : Measurable f) (x : H)
    (hint : Integrable (fun t => ‖f t‖ ^ 2) (scalarPVMMeasure E x)) :
    CauchySeq (fun n : ℕ => (pvmBorelOp E (symTrunc f n) (symTrunc_measurable hf n)
      (symTrunc_norm_le f n)) x) := by
  have hmeasN : ∀ N : ℕ, MeasurableSet {s : ℝ | (N : ℝ) < ‖f s‖} := fun N =>
    measurableSet_lt measurable_const hf.norm
  set tail : ℕ → ℝ := fun N =>
    ∫ t, ({s : ℝ | (N : ℝ) < ‖f s‖}.indicator (fun s => ‖f s‖ ^ 2)) t
      ∂(scalarPVMMeasure E x) with htail
  have htail0 : Filter.Tendsto tail Filter.atTop (nhds 0) :=
    tendsto_tail_integral E f hf x hint
  have htail_nonneg : ∀ N, 0 ≤ tail N := by
    intro N
    refine integral_nonneg (fun t => ?_)
    exact Set.indicator_apply_nonneg (fun _ => by positivity)
  refine cauchySeq_of_le_tendsto_0 (fun N => Real.sqrt (tail N)) (fun n m N hn hm => ?_) ?_
  ·
    set Tn := pvmBorelOp E (symTrunc f n) (symTrunc_measurable hf n) (symTrunc_norm_le f n)
    set Tm := pvmBorelOp E (symTrunc f m) (symTrunc_measurable hf m) (symTrunc_norm_le f m)
    have hmd : Measurable (fun t => symTrunc f n t - symTrunc f m t) :=
      (symTrunc_measurable hf n).sub (symTrunc_measurable hf m)
    have hbd : ∀ t, ‖symTrunc f n t - symTrunc f m t‖ ≤ (n : ℝ) + (m : ℝ) := by
      intro t
      calc ‖symTrunc f n t - symTrunc f m t‖
          ≤ ‖symTrunc f n t‖ + ‖symTrunc f m t‖ := norm_sub_le _ _
        _ ≤ (n : ℝ) + (m : ℝ) := by
            gcongr
            · exact symTrunc_norm_le f n t
            · exact symTrunc_norm_le f m t
    have hsub := pvmBorelOp_sub E (symTrunc f n) (symTrunc f m)
      (symTrunc_measurable hf n) (symTrunc_norm_le f n)
      (symTrunc_measurable hf m) (symTrunc_norm_le f m) hmd hbd
    have hsq : ‖Tn x - Tm x‖ ^ 2
        = ∫ t, ‖symTrunc f n t - symTrunc f m t‖ ^ 2 ∂(scalarPVMMeasure E x) := by
      have := norm_pvmBorelOp_apply_sq E (fun t => symTrunc f n t - symTrunc f m t) hmd hbd x
      rw [← this, hsub]
      rfl
    have hptwise : ∀ t, ‖symTrunc f n t - symTrunc f m t‖ ^ 2
        ≤ ({s : ℝ | (N : ℝ) < ‖f s‖}.indicator (fun s => ‖f s‖ ^ 2)) t := by
      intro t
      have h := norm_symTrunc_sub_le_of_ge f hn hm t
      by_cases hmem : t ∈ {s : ℝ | (N : ℝ) < ‖f s‖}
      · rw [Set.indicator_of_mem hmem] at h ⊢
        exact pow_le_pow_left₀ (norm_nonneg _) h 2
      · rw [Set.indicator_of_notMem hmem] at h ⊢
        have : ‖symTrunc f n t - symTrunc f m t‖ = 0 := le_antisymm h (norm_nonneg _)
        rw [this]; norm_num
    have hint1 : Integrable (fun t => ‖symTrunc f n t - symTrunc f m t‖ ^ 2)
        (scalarPVMMeasure E x) := by
      refine (integrable_const (((n : ℝ) + m) ^ 2)).mono'
        ((hmd.norm.pow_const 2).aestronglyMeasurable)
        (Filter.Eventually.of_forall (fun t => ?_))
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hbd t) 2
    have hint2 : Integrable
        (fun t => ({s : ℝ | (N : ℝ) < ‖f s‖}.indicator (fun s => ‖f s‖ ^ 2)) t)
        (scalarPVMMeasure E x) := hint.indicator (hmeasN N)
    have hle : ‖Tn x - Tm x‖ ^ 2 ≤ tail N := by
      rw [hsq, htail]
      exact integral_mono hint1 hint2 hptwise
    rw [dist_eq_norm]
    calc ‖Tn x - Tm x‖ = Real.sqrt (‖Tn x - Tm x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (tail N) := Real.sqrt_le_sqrt hle
  · have : Filter.Tendsto (fun N => Real.sqrt (tail N)) Filter.atTop (nhds (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp htail0
    simpa using this

theorem scalarPVMMeasure_add_le (E : ProjectionValuedMeasure H) (x y : H) :
    scalarPVMMeasure E (x + y) ≤ (2 : ENNReal) • (scalarPVMMeasure E x + scalarPVMMeasure E y) := by
  rw [← scalarPVMMeasure_parallelogram_measure E x y]
  exact MeasureTheory.Measure.le_add_right le_rfl

noncomputable def pvmUnbDomain (E : ProjectionValuedMeasure H) (f : ℝ → ℂ) :
    Submodule ℂ H where
  carrier := {x : H | Integrable (fun t => ‖f t‖ ^ 2) (scalarPVMMeasure E x)}
  zero_mem' := by
    show Integrable _ (scalarPVMMeasure E 0)
    rw [scalarPVMMeasure_zero]
    exact integrable_zero_measure
  add_mem' := by
    intro x y hx hy
    show Integrable _ (scalarPVMMeasure E (x + y))
    refine Integrable.mono_measure ?_ (scalarPVMMeasure_add_le E x y)
    exact ((hx.add_measure hy)).smul_measure (by simp)
  smul_mem' := by
    intro c x hx
    show Integrable _ (scalarPVMMeasure E (c • x))
    rw [scalarPVMMeasure_smul_measure]
    exact hx.smul_measure ENNReal.ofReal_ne_top

theorem mem_pvmUnbDomain (E : ProjectionValuedMeasure H) (f : ℝ → ℂ) (x : H) :
    x ∈ pvmUnbDomain E f ↔ Integrable (fun t => ‖f t‖ ^ 2) (scalarPVMMeasure E x) :=
  Iff.rfl

theorem exists_tendsto_pvmBorelOp_symTrunc (E : ProjectionValuedMeasure H) (f : ℝ → ℂ)
    (hf : Measurable f) {x : H} (hx : x ∈ pvmUnbDomain E f) :
    ∃ l : H, Filter.Tendsto
      (fun n : ℕ => (pvmBorelOp E (symTrunc f n) (symTrunc_measurable hf n)
        (symTrunc_norm_le f n)) x) Filter.atTop (nhds l) :=
  cauchySeq_tendsto_of_complete (cauchySeq_pvmBorelOp_symTrunc E f hf x hx)

noncomputable def pvmUnbOp (E : ProjectionValuedMeasure H) (f : ℝ → ℂ)
    (hf : Measurable f) (x : H) : H :=
  Filter.limUnder Filter.atTop (fun n : ℕ => (pvmBorelOp E (symTrunc f n)
    (symTrunc_measurable hf n) (symTrunc_norm_le f n)) x)

theorem tendsto_pvmUnbOp (E : ProjectionValuedMeasure H) (f : ℝ → ℂ)
    (hf : Measurable f) {x : H} (hx : x ∈ pvmUnbDomain E f) :
    Filter.Tendsto (fun n : ℕ => (pvmBorelOp E (symTrunc f n)
      (symTrunc_measurable hf n) (symTrunc_norm_le f n)) x) Filter.atTop
      (nhds (pvmUnbOp E f hf x)) := by
  obtain ⟨l, hl⟩ := exists_tendsto_pvmBorelOp_symTrunc E f hf hx
  rw [pvmUnbOp, hl.limUnder_eq]
  exact hl

theorem pvmUnbOp_add (E : ProjectionValuedMeasure H) (f : ℝ → ℂ) (hf : Measurable f)
    {x y : H} (hx : x ∈ pvmUnbDomain E f) (hy : y ∈ pvmUnbDomain E f) :
    pvmUnbOp E f hf (x + y) = pvmUnbOp E f hf x + pvmUnbOp E f hf y := by
  have hxy : x + y ∈ pvmUnbDomain E f := (pvmUnbDomain E f).add_mem hx hy
  refine tendsto_nhds_unique (tendsto_pvmUnbOp E f hf hxy) ?_
  have := (tendsto_pvmUnbOp E f hf hx).add (tendsto_pvmUnbOp E f hf hy)
  simpa using this

theorem pvmUnbOp_smul (E : ProjectionValuedMeasure H) (f : ℝ → ℂ) (hf : Measurable f)
    (c : ℂ) {x : H} (hx : x ∈ pvmUnbDomain E f) :
    pvmUnbOp E f hf (c • x) = c • pvmUnbOp E f hf x := by
  have hcx : c • x ∈ pvmUnbDomain E f := (pvmUnbDomain E f).smul_mem c hx
  refine tendsto_nhds_unique (tendsto_pvmUnbOp E f hf hcx) ?_
  have := (tendsto_pvmUnbOp E f hf hx).const_smul c
  simpa using this

theorem mem_pvmUnbDomain_of_bounded (E : ProjectionValuedMeasure H) {f : ℝ → ℂ} {C : ℝ}
    (hf : Measurable f) (hb : ∀ t, ‖f t‖ ≤ C) (x : H) : x ∈ pvmUnbDomain E f := by
  refine (integrable_const (C ^ 2)).mono'
    (hf.norm.pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun t => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hb t) 2

theorem pvmUnbOp_eq_pvmBorelOp (E : ProjectionValuedMeasure H) (f : ℝ → ℂ) {C : ℝ}
    (hf : Measurable f) (hb : ∀ t, ‖f t‖ ≤ C) (x : H) :
    pvmUnbOp E f hf x = (pvmBorelOp E f hf hb) x := by
  obtain ⟨N, hN⟩ := exists_nat_ge C
  refine tendsto_nhds_unique
    (tendsto_pvmUnbOp E f hf (mem_pvmUnbDomain_of_bounded E hf hb x)) ?_
  refine tendsto_atTop_of_eventually_const (i₀ := N) (fun n hn => ?_)
  have heq : symTrunc f n = f := by
    funext t
    exact symTrunc_eq_of_le (le_trans (hb t) (le_trans hN (Nat.cast_le.mpr hn)))
  rw [pvmBorelOp_congr' E heq (symTrunc_measurable hf n) (symTrunc_norm_le f n) hf hb]

theorem norm_symTrunc_le (f : ℝ → ℂ) (n : ℕ) (t : ℝ) : ‖symTrunc f n t‖ ≤ ‖f t‖ := by
  unfold symTrunc
  split_ifs
  · exact le_rfl
  · simp

theorem integrable_of_mem_pvmUnbDomain (E : ProjectionValuedMeasure H) (f : ℝ → ℂ)
    (hf : Measurable f) {x : H} (hx : x ∈ pvmUnbDomain E f) :
    Integrable f (scalarPVMMeasure E x) := by
  have hsq : Integrable (fun t => ‖f t‖ ^ 2) (scalarPVMMeasure E x) := hx
  have hdom : Integrable (fun t => 1 + ‖f t‖ ^ 2) (scalarPVMMeasure E x) :=
    (integrable_const (1 : ℝ)).add hsq
  have hnorm : Integrable (fun t => ‖f t‖) (scalarPVMMeasure E x) := by
    refine hdom.mono' hf.norm.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun t => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    nlinarith [norm_nonneg (f t), sq_nonneg (‖f t‖ - 1)]
  exact (integrable_norm_iff hf.aestronglyMeasurable).mp hnorm

theorem inner_pvmUnbOp_self (E : ProjectionValuedMeasure H) (f : ℝ → ℂ)
    (hf : Measurable f) {x : H} (hx : x ∈ pvmUnbDomain E f) :
    @inner ℂ H _ x (pvmUnbOp E f hf x) = ∫ t, f t ∂(scalarPVMMeasure E x) := by
  have hint : Integrable f (scalarPVMMeasure E x) :=
    integrable_of_mem_pvmUnbDomain E f hf hx
  have hL : Filter.Tendsto (fun n : ℕ => @inner ℂ H _ x
      ((pvmBorelOp E (symTrunc f n) (symTrunc_measurable hf n)
        (symTrunc_norm_le f n)) x)) Filter.atTop
      (nhds (@inner ℂ H _ x (pvmUnbOp E f hf x))) :=
    tendsto_const_nhds.inner (tendsto_pvmUnbOp E f hf hx)
  have hR : Filter.Tendsto (fun n : ℕ =>
      ∫ t, symTrunc f n t ∂(scalarPVMMeasure E x)) Filter.atTop
      (nhds (∫ t, f t ∂(scalarPVMMeasure E x))) := by
    refine tendsto_integral_of_dominated_convergence (fun t => ‖f t‖)
      (fun n => (symTrunc_measurable hf n).aestronglyMeasurable)
      ((integrable_norm_iff hf.aestronglyMeasurable).mpr hint)
      (fun n => Filter.Eventually.of_forall (fun t => norm_symTrunc_le f n t))
      (Filter.Eventually.of_forall (fun t => symTrunc_tendsto f t))
  refine tendsto_nhds_unique hL ?_
  have hEq : ∀ n : ℕ, @inner ℂ H _ x
      ((pvmBorelOp E (symTrunc f n) (symTrunc_measurable hf n)
        (symTrunc_norm_le f n)) x) = ∫ t, symTrunc f n t ∂(scalarPVMMeasure E x) :=
    fun n => inner_pvmBorelOp_self E _ _ _ x
  simpa only [hEq] using hR

theorem symTrunc_conj {f : ℝ → ℂ} (hreal : ∀ t, (starRingEnd ℂ) (f t) = f t) (n : ℕ)
    (t : ℝ) : (starRingEnd ℂ) (symTrunc f n t) = symTrunc f n t := by
  unfold symTrunc
  split_ifs
  · exact hreal t
  · simp

theorem pvmUnbOp_symmetric (E : ProjectionValuedMeasure H) (f : ℝ → ℂ)
    (hf : Measurable f) (hreal : ∀ t, (starRingEnd ℂ) (f t) = f t)
    {x y : H} (hx : x ∈ pvmUnbDomain E f) (hy : y ∈ pvmUnbDomain E f) :
    @inner ℂ H _ (pvmUnbOp E f hf x) y = @inner ℂ H _ x (pvmUnbOp E f hf y) := by
  have hstep : ∀ n : ℕ,
      @inner ℂ H _ ((pvmBorelOp E (symTrunc f n) (symTrunc_measurable hf n)
        (symTrunc_norm_le f n)) x) y
      = @inner ℂ H _ x ((pvmBorelOp E (symTrunc f n) (symTrunc_measurable hf n)
        (symTrunc_norm_le f n)) y) := by
    intro n
    have hsa : IsSelfAdjoint (pvmBorelOp E (symTrunc f n) (symTrunc_measurable hf n)
        (symTrunc_norm_le f n)) :=
      pvmBorelOp_isSelfAdjoint E _ (symTrunc_measurable hf n) (symTrunc_norm_le f n)
        (symTrunc_conj hreal n)
    have := ContinuousLinearMap.adjoint_inner_left
      (pvmBorelOp E (symTrunc f n) (symTrunc_measurable hf n) (symTrunc_norm_le f n)) y x
    rw [ContinuousLinearMap.isSelfAdjoint_iff'.mp hsa] at this
    exact this
  have hA : Filter.Tendsto (fun n : ℕ => @inner ℂ H _
      ((pvmBorelOp E (symTrunc f n) (symTrunc_measurable hf n)
        (symTrunc_norm_le f n)) x) y) Filter.atTop
      (nhds (@inner ℂ H _ (pvmUnbOp E f hf x) y)) :=
    (tendsto_pvmUnbOp E f hf hx).inner tendsto_const_nhds
  have hB : Filter.Tendsto (fun n : ℕ => @inner ℂ H _
      ((pvmBorelOp E (symTrunc f n) (symTrunc_measurable hf n)
        (symTrunc_norm_le f n)) x) y) Filter.atTop
      (nhds (@inner ℂ H _ x (pvmUnbOp E f hf y))) := by
    simpa only [hstep] using tendsto_const_nhds.inner (tendsto_pvmUnbOp E f hf hy)
  exact tendsto_nhds_unique hA hB

theorem inner_pvmUnbOp_self_nonneg (E : ProjectionValuedMeasure H) (g : ℝ → ℝ)
    (hg : Measurable (fun t => ((g t : ℝ) : ℂ))) (hpos : ∀ t, 0 ≤ g t)
    {x : H} (hx : x ∈ pvmUnbDomain E (fun t => ((g t : ℝ) : ℂ))) :
    0 ≤ (@inner ℂ H _ x (pvmUnbOp E (fun t => ((g t : ℝ) : ℂ)) hg x)).re := by
  rw [inner_pvmUnbOp_self E _ hg hx]
  have hof : (∫ t, ((g t : ℝ) : ℂ) ∂(scalarPVMMeasure E x))
      = ((∫ t, g t ∂(scalarPVMMeasure E x) : ℝ) : ℂ) := integral_ofReal
  rw [hof, Complex.ofReal_re]
  exact integral_nonneg hpos

def symBddSet (f : ℝ → ℂ) (n : ℕ) : Set ℝ := {t : ℝ | ‖f t‖ ≤ (n : ℝ)}

theorem symBddSet_measurable {f : ℝ → ℂ} (hf : Measurable f) (n : ℕ) :
    MeasurableSet (symBddSet f n) :=
  measurableSet_le hf.norm measurable_const

theorem symBddSet_monotone (f : ℝ → ℂ) : Monotone (symBddSet f) := by
  intro n m hnm t ht
  simp only [symBddSet, Set.mem_setOf_eq] at ht ⊢
  exact le_trans ht (Nat.cast_le.mpr hnm)

theorem symBddSet_iUnion (f : ℝ → ℂ) : (⋃ n : ℕ, symBddSet f n) = Set.univ := by
  ext t
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true, symBddSet, Set.mem_setOf_eq]
  exact exists_nat_ge ‖f t‖

theorem proj_mem_pvmUnbDomain (E : ProjectionValuedMeasure H) (f : ℝ → ℂ)
    (hf : Measurable f) (n : ℕ) (x : H) :
    (E.proj (symBddSet f n)).toClm x ∈ pvmUnbDomain E f := by
  show Integrable _ (scalarPVMMeasure E ((E.proj (symBddSet f n)).toClm x))
  rw [scalarPVMMeasure_proj E (symBddSet_measurable hf n) x]
  refine (integrable_const ((n : ℝ) ^ 2)).mono'
    (hf.norm.pow_const 2).aestronglyMeasurable ?_
  refine (ae_restrict_iff' (symBddSet_measurable hf n)).mpr ?_
  refine Filter.Eventually.of_forall (fun t ht => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) ht 2

theorem pvmUnbDomain_dense (E : ProjectionValuedMeasure H) (f : ℝ → ℂ)
    (hf : Measurable f) : Dense ((pvmUnbDomain E f : Submodule ℂ H) : Set H) := by
  intro x
  have hlim : Filter.Tendsto (fun n : ℕ => (E.proj (symBddSet f n)).toClm x)
      Filter.atTop (nhds x) := by
    have h := tendsto_proj_iUnion_of_monotone E (symBddSet_monotone f) x
    rw [symBddSet_iUnion, E.proj_univ] at h
    simpa [OrthogonalProjection.id] using h
  have hmem : ∀ᶠ n : ℕ in Filter.atTop,
      (E.proj (symBddSet f n)).toClm x ∈ ((pvmUnbDomain E f : Submodule ℂ H) : Set H) :=
    Filter.Eventually.of_forall (fun n => proj_mem_pvmUnbDomain E f hf n x)
  exact mem_closure_of_tendsto hlim hmem

noncomputable def pvmUnbOperator (E : ProjectionValuedMeasure H) (f : ℝ → ℂ)
    (hf : Measurable f) : UnboundedOperator H where
  domain := pvmUnbDomain E f
  domain_dense := pvmUnbDomain_dense E f hf
  toFun :=
    { toFun := fun x => pvmUnbOp E f hf (x : H)
      map_add' := fun x y => pvmUnbOp_add E f hf x.2 y.2
      map_smul' := fun c x => pvmUnbOp_smul E f hf c x.2 }

@[simp] theorem pvmUnbOperator_domain (E : ProjectionValuedMeasure H) (f : ℝ → ℂ)
    (hf : Measurable f) : (pvmUnbOperator E f hf).domain = pvmUnbDomain E f := rfl

@[simp] theorem pvmUnbOperator_apply (E : ProjectionValuedMeasure H) (f : ℝ → ℂ)
    (hf : Measurable f) (x : (pvmUnbOperator E f hf).domain) :
    (pvmUnbOperator E f hf).toFun x = pvmUnbOp E f hf (x : H) := rfl

noncomputable def simpleSymbol {ι : Type*} (s : Finset ι) (c : ι → ℂ) (S : ι → Set ℝ) :
    ℝ → ℂ :=
  fun t => ∑ i ∈ s, c i * (S i).indicator (fun _ => (1 : ℂ)) t

theorem simpleSymbol_measurable {ι : Type*} (s : Finset ι) (c : ι → ℂ) (S : ι → Set ℝ)
    (hS : ∀ i, MeasurableSet (S i)) : Measurable (simpleSymbol s c S) := by
  unfold simpleSymbol
  exact Finset.measurable_sum s (fun i _ => measurable_const.mul
    (measurable_const.indicator (hS i)))

theorem simpleSymbol_norm_le {ι : Type*} (s : Finset ι) (c : ι → ℂ) (S : ι → Set ℝ)
    (t : ℝ) : ‖simpleSymbol s c S t‖ ≤ ∑ i ∈ s, ‖c i‖ := by
  unfold simpleSymbol
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun i _ => ?_))
  rw [norm_mul]
  by_cases h : t ∈ S i
  · simp [Set.indicator_of_mem, h]
  · simp [Set.indicator_of_notMem, h]

theorem pvmBorelOp_simpleSymbol {ι : Type*} [DecidableEq ι] (E : ProjectionValuedMeasure H)
    (s : Finset ι) (c : ι → ℂ) (S : ι → Set ℝ) (hS : ∀ i, MeasurableSet (S i)) :
    pvmBorelOp E (simpleSymbol s c S) (simpleSymbol_measurable s c S hS)
        (simpleSymbol_norm_le s c S)
      = ∑ i ∈ s, c i • (E.proj (S i)).toClm := by
  classical
  induction s using Finset.induction with
  | empty =>
      simp only [Finset.sum_empty]
      have hz : simpleSymbol (∅ : Finset ι) c S = fun _ => (0 : ℂ) := by
        funext t; simp [simpleSymbol]
      rw [pvmBorelOp_congr' E hz _ _ (measurable_const)
        (fun t => by simp : ∀ t : ℝ, ‖(0 : ℂ)‖ ≤ (0 : ℝ))]
      ext y
      refine ext_inner_left ℂ (fun x => ?_)
      rw [inner_pvmBorelOp]
      have : offDiagIntegral E (fun _ => (0 : ℂ)) x y = 0 := offDiagIntegral_zero E x y
      rw [this]
      simp
  | insert a s ha ih =>
      have hmI : Measurable (fun t => (S a).indicator (fun _ => (1 : ℂ)) t) :=
        measurable_const.indicator (hS a)
      have hbI : ∀ t : ℝ, ‖(S a).indicator (fun _ => (1 : ℂ)) t‖ ≤ 1 := by
        intro t
        by_cases h : t ∈ S a <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, h]
      have hm1 : Measurable (fun t => c a * (S a).indicator (fun _ => (1 : ℂ)) t) :=
        measurable_const.mul hmI
      have hb1 : ∀ t : ℝ, ‖c a * (S a).indicator (fun _ => (1 : ℂ)) t‖ ≤ ‖c a‖ := by
        intro t
        rw [norm_mul]
        by_cases h : t ∈ S a <;>
          simp [Set.indicator_of_mem, Set.indicator_of_notMem, h]
      have hsplit : simpleSymbol (insert a s) c S
          = fun t => c a * (S a).indicator (fun _ => (1 : ℂ)) t + simpleSymbol s c S t := by
        funext t
        simp [simpleSymbol, Finset.sum_insert ha]
      have hone : pvmBorelOp E (fun t => c a * (S a).indicator (fun _ => (1 : ℂ)) t) hm1 hb1
          = c a • (E.proj (S a)).toClm := by
        have hsm : (fun t => c a * (S a).indicator (fun _ => (1 : ℂ)) t)
            = fun t => c a • ((S a).indicator (fun _ => (1 : ℂ)) t) := by
          funext t; rw [smul_eq_mul]
        rw [pvmBorelOp_congr' E hsm hm1 hb1 (hmI.const_smul (c a))
          (fun t => by rw [← congrFun hsm t]; exact hb1 t)]
        rw [pvmBorelOp_const_smul E (c a) _ hmI hbI, pvmBorelOp_indicator E (hS a) hmI hbI]
      have hmS : Measurable (simpleSymbol s c S) := simpleSymbol_measurable s c S hS
      have hbS := simpleSymbol_norm_le s c S
      have hmSum : Measurable (fun t =>
          c a * (S a).indicator (fun _ => (1 : ℂ)) t + simpleSymbol s c S t) := hm1.add hmS
      have hbSum : ∀ t : ℝ, ‖c a * (S a).indicator (fun _ => (1 : ℂ)) t
          + simpleSymbol s c S t‖ ≤ ‖c a‖ + ∑ i ∈ s, ‖c i‖ := fun t =>
        le_trans (norm_add_le _ _) (add_le_add (hb1 t) (hbS t))
      calc pvmBorelOp E (simpleSymbol (insert a s) c S)
              (simpleSymbol_measurable (insert a s) c S hS)
              (simpleSymbol_norm_le (insert a s) c S)
          = pvmBorelOp E (fun t => c a * (S a).indicator (fun _ => (1 : ℂ)) t
              + simpleSymbol s c S t) hmSum hbSum :=
            pvmBorelOp_congr' E hsplit _ _ hmSum hbSum
        _ = pvmBorelOp E (fun t => c a * (S a).indicator (fun _ => (1 : ℂ)) t) hm1 hb1
              + pvmBorelOp E (simpleSymbol s c S) hmS hbS :=
            pvmBorelOp_add E _ _ hm1 hb1 hmS hbS hmSum hbSum
        _ = c a • (E.proj (S a)).toClm + ∑ i ∈ s, c i • (E.proj (S i)).toClm := by
            rw [hone, ih]
        _ = ∑ i ∈ insert a s, c i • (E.proj (S i)).toClm :=
            (Finset.sum_insert (f := fun i => c i • (E.proj (S i)).toClm) ha).symm

noncomputable def stepSymbol (f : ℝ → ℂ) (n : ℕ) : ℝ → ℂ :=
  simpleSymbol (Finset.range (2 * n * 2 ^ n))
    (fun k => f (((-(n : ℤ) * 2 ^ n + k : ℤ) : ℝ) / (2 ^ n : ℕ)))
    (fun k => Set.Ico (((-(n : ℤ) * 2 ^ n + k : ℤ) : ℝ) / (2 ^ n : ℕ))
      ((((-(n : ℤ) * 2 ^ n + k : ℤ) : ℝ) / (2 ^ n : ℕ)) + 1 / (2 ^ n : ℕ)))

theorem pvmBorelOp_stepSymbol (E : ProjectionValuedMeasure H) (f : ℝ → ℂ) (n : ℕ) :
    pvmBorelOp E (stepSymbol f n)
        (simpleSymbol_measurable _ _ _ (fun _ => measurableSet_Ico))
        (simpleSymbol_norm_le _ _ _)
      = stepApprox E f n := by
  exact (pvmBorelOp_simpleSymbol E _ _ _ (fun _ => measurableSet_Ico)).trans rfl

noncomputable def cellL (n : ℕ) (k : ℕ) : ℝ :=
  (((-(n : ℤ) * 2 ^ n + k : ℤ) : ℝ)) / (2 ^ n : ℕ)

theorem stepSymbol_apply (f : ℝ → ℂ) (n : ℕ) (t : ℝ) :
    stepSymbol f n t = ∑ k ∈ Finset.range (2 * n * 2 ^ n),
        f (cellL n k) * (Set.Ico (cellL n k) (cellL n k + 1 / (2 ^ n : ℕ))).indicator
          (fun _ => (1 : ℂ)) t := rfl

theorem cell_disjoint (n : ℕ) {j k : ℕ} (hjk : j ≠ k) :
    Disjoint (Set.Ico (cellL n j) (cellL n j + 1 / (2 ^ n : ℕ)))
             (Set.Ico (cellL n k) (cellL n k + 1 / (2 ^ n : ℕ))) := by
  have hpow : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by push_cast; ring
  have hrw : ∀ m : ℕ, Set.Ico (cellL n m) (cellL n m + 1 / (2 ^ n : ℕ))
      = Set.Ico (((-(n : ℤ) * 2 ^ n + m : ℤ) : ℝ) / (2 : ℝ) ^ n)
                ((((-(n : ℤ) * 2 ^ n + m : ℤ) : ℝ) + 1) / (2 : ℝ) ^ n) := by
    intro m
    have hend : cellL n m + 1 / (2 ^ n : ℕ)
        = (((-(n : ℤ) * 2 ^ n + m : ℤ) : ℝ) + 1) / (2 : ℝ) ^ n := by
      rw [cellL, hpow]
      field_simp
    rw [hend, cellL, hpow]
  rw [hrw j, hrw k]
  have hne : ((-(n : ℤ) * 2 ^ n + j : ℤ)) ≠ ((-(n : ℤ) * 2 ^ n + k : ℤ)) := by
    intro h
    exact hjk (by omega)
  exact ico_dyadic_disjoint n _ _ hne

theorem stepSymbol_eq_of_mem (f : ℝ → ℂ) (n : ℕ) {k : ℕ}
    (hk : k ∈ Finset.range (2 * n * 2 ^ n)) {t : ℝ}
    (ht : t ∈ Set.Ico (cellL n k) (cellL n k + 1 / (2 ^ n : ℕ))) :
    stepSymbol f n t = f (cellL n k) := by
  rw [stepSymbol_apply, Finset.sum_eq_single_of_mem k hk]
  · rw [Set.indicator_of_mem ht, mul_one]
  · intro j _ hjk
    have hnot : t ∉ Set.Ico (cellL n j) (cellL n j + 1 / (2 ^ n : ℕ)) := by
      intro hmem
      exact (Set.disjoint_left.mp (cell_disjoint n hjk)) hmem ht
    rw [Set.indicator_of_notMem hnot, mul_zero]

theorem exists_cell (n : ℕ) {t : ℝ} (ht : t ∈ Set.Ico (-(n : ℝ)) (n : ℝ)) :
    ∃ k ∈ Finset.range (2 * n * 2 ^ n),
      t ∈ Set.Ico (cellL n k) (cellL n k + 1 / (2 ^ n : ℕ)) := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos two_pos n
  have hcast : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by push_cast; ring
  set u : ℝ := (t + (n : ℝ)) * (2 : ℝ) ^ n with hu
  have hu0 : 0 ≤ u := by
    have : 0 ≤ t + (n : ℝ) := by linarith [ht.1]
    positivity
  have hulr : u < 2 * (n : ℝ) * (2 : ℝ) ^ n := by
    rw [hu]
    have h1 : t + (n : ℝ) < 2 * (n : ℝ) := by linarith [ht.2]
    calc (t + (n : ℝ)) * (2 : ℝ) ^ n < (2 * (n : ℝ)) * (2 : ℝ) ^ n := by
          exact mul_lt_mul_of_pos_right h1 hpow
      _ = 2 * (n : ℝ) * (2 : ℝ) ^ n := by ring
  refine ⟨⌊u⌋₊, ?_, ?_, ?_⟩
  · rw [Finset.mem_range]
    have := (Nat.floor_lt hu0).mpr (by push_cast; exact hulr :
      u < ((2 * n * 2 ^ n : ℕ) : ℝ))
    exact this
  ·
    rw [cellL, hcast, div_le_iff₀ hpow]
    have hfl : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu0
    push_cast
    rw [hu] at hfl
    nlinarith [hfl]
  ·
    rw [cellL, hcast, ← add_div, lt_div_iff₀ hpow]
    have hfl : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
    push_cast
    rw [hu] at hfl
    nlinarith [hfl]

theorem stepSymbol_tendsto (f : ℝ → ℂ) (hc : Continuous f) (t : ℝ) :
    Filter.Tendsto (fun n => stepSymbol f n t) Filter.atTop (nhds (f t)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hcont⟩ :=
    Metric.continuousAt_iff.mp (hc.continuousAt (x := t)) ε hε
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (|t| + 1)
  obtain ⟨N₂, hN₂⟩ := pow_unbounded_of_one_lt (1 / δ) (by norm_num : (1 : ℝ) < 2)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have hnN₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hnN₂ : N₂ ≤ n := le_trans (le_max_right _ _) hn
  have hpow : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos two_pos n
  have hcast : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by push_cast; ring
  have htn : t ∈ Set.Ico (-(n : ℝ)) (n : ℝ) := by
    have h1 : |t| + 1 < (n : ℝ) := lt_of_lt_of_le hN₁ (Nat.cast_le.mpr hnN₁)
    constructor
    · linarith [neg_abs_le t]
    · linarith [le_abs_self t]
  obtain ⟨k, hk, hmem⟩ := exists_cell n htn
  rw [stepSymbol_eq_of_mem f n hk hmem]
  have hd : |cellL n k - t| < δ := by
    rw [abs_lt]
    have h1 := hmem.1
    have h2 := hmem.2
    rw [hcast] at h2
    have hsmall : (1 : ℝ) / (2 : ℝ) ^ n < δ := by
      have hmono : (2 : ℝ) ^ N₂ ≤ (2 : ℝ) ^ n :=
        pow_le_pow_right₀ (by norm_num) hnN₂
      have hlt : (1 : ℝ) / δ < (2 : ℝ) ^ n := lt_of_lt_of_le hN₂ hmono
      rw [div_lt_iff₀ hδ] at hlt
      rw [div_lt_iff₀ hpow]
      linarith
    constructor <;> [linarith; linarith]
  exact hcont (show dist (cellL n k) t < δ by rw [Real.dist_eq]; exact hd)

theorem stepSymbol_norm_le {f : ℝ → ℂ} {C : ℝ} (hC : 0 ≤ C) (hb : ∀ t, ‖f t‖ ≤ C)
    (n : ℕ) (t : ℝ) : ‖stepSymbol f n t‖ ≤ C := by
  by_cases h : ∃ k ∈ Finset.range (2 * n * 2 ^ n),
      t ∈ Set.Ico (cellL n k) (cellL n k + 1 / (2 ^ n : ℕ))
  · obtain ⟨k, hk, hmem⟩ := h
    rw [stepSymbol_eq_of_mem f n hk hmem]
    exact hb _
  · push_neg at h
    have hz : stepSymbol f n t = 0 := by
      rw [stepSymbol_apply]
      refine Finset.sum_eq_zero (fun k hk => ?_)
      rw [Set.indicator_of_notMem (h k hk), mul_zero]
    rw [hz, norm_zero]
    exact hC

theorem sum_norm_sq_proj_mono (E : ProjectionValuedMeasure H)
    (n m : ℕ) (hnm : n ≤ m) (x : H) :
    Finset.sum (Finset.range (2 * n * 2^n))
      (fun k => let ik := (-(n : ℤ) * 2^n + k : ℤ)
                let int := Ico ((ik : ℝ) / 2^n) ((ik + 1 : ℝ) / 2^n)
                ‖(E.proj int).toClm x‖^2) ≤
    Finset.sum (Finset.range (2 * m * 2^m))
      (fun k => let ik := (-(m : ℤ) * 2^m + k : ℤ)
                let int := Ico ((ik : ℝ) / 2^m) ((ik + 1 : ℝ) / 2^m)
                ‖(E.proj int).toClm x‖^2) := by
  simp_rw [sq]
  rw [sum_norm_sq_eq_proj_norm_sq E n x]
  rw [sum_norm_sq_eq_proj_norm_sq E m x]
  exact mul_le_mul (norm_proj_Ico_mono E n m hnm x) (norm_proj_Ico_mono E n m hnm x)
    (norm_nonneg _) (norm_nonneg _)

theorem stepApprox_factored (E : ProjectionValuedMeasure H)
    (f : ℝ → ℂ) (n : ℕ) (x : H) :
    (stepApprox E f n) x =
    (stepApprox E f n) ((E.proj (Ico (-(n : ℝ)) n)).toClm x) := by
  have hfact : ∀ (S : Set ℝ), S ⊆ Ico (-(n : ℝ)) n →
      (E.proj S).toClm x = (E.proj S).toClm ((E.proj (Ico (-(n : ℝ)) n)).toClm x) := by
    intro S hS
    have hcomp := proj_subset E S (Ico (-(n : ℝ)) n) hS
    rw [show (E.proj S).toClm ((E.proj (Ico (-(n : ℝ)) n)).toClm x) =
        ((E.proj S).toClm.comp (E.proj (Ico (-(n : ℝ)) n)).toClm) x from rfl, hcomp]
  simp only [stepApprox, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  congr 1
  apply hfact
  show Ico _ _ ⊆ Ico (-(n : ℝ)) n
  have h2n : (0 : ℝ) < ↑(2^n : ℕ) := by positivity
  intro t ⟨ht_lo, ht_hi⟩
  refine ⟨?_, ?_⟩
  ·
    have hle : (-(n : ℤ) * ↑(2^n : ℕ) : ℤ) ≤ (-(n : ℤ) * ↑(2^n : ℕ) + k : ℤ) := by omega
    have : -(n : ℝ) ≤ ↑(-(n : ℤ) * ↑(2^n : ℕ) + k : ℤ) / ↑(2^n : ℕ) := by
      rw [le_div_iff₀ h2n]
      calc -(n : ℝ) * ↑(2^n : ℕ) = ↑(-(n : ℤ) * ↑(2^n : ℕ) : ℤ) := by push_cast; ring
        _ ≤ ↑(-(n : ℤ) * ↑(2^n : ℕ) + k : ℤ) := by exact_mod_cast hle
    linarith
  ·
    have hle : (-(n : ℤ) * ↑(2^n : ℕ) + k : ℤ) + 1 ≤ (n : ℤ) * ↑(2^n : ℕ) := by
      have : (k : ℤ) + 1 ≤ 2 * (n : ℤ) * ↑(2^n : ℕ) := by exact_mod_cast hk
      linarith
    have hup : ↑(-(n : ℤ) * ↑(2^n : ℕ) + k : ℤ) / ↑(2^n : ℕ) + 1 / ↑(2^n : ℕ) ≤ (n : ℝ) := by
      rw [← add_div, div_le_iff₀ h2n]
      calc (↑(-(n : ℤ) * ↑(2^n : ℕ) + k : ℤ) + 1 : ℝ)
          = ↑((-(n : ℤ) * ↑(2^n : ℕ) + k + 1 : ℤ)) := by push_cast; ring
        _ ≤ ↑((n : ℤ) * ↑(2^n : ℕ) : ℤ) := by exact_mod_cast hle
        _ = (n : ℝ) * ↑(2^n : ℕ) := by push_cast; ring
    linarith

theorem norm_stepApprox_outer_le (E : ProjectionValuedMeasure H)
    (f : ℝ → ℂ) (C : ℝ) (hC : 0 ≤ C) (hf : ∀ t, ‖f t‖ ≤ C) (n m : ℕ) (x : H) :
    ‖(stepApprox E f m) x - (stepApprox E f m) ((E.proj (Ico (-(n : ℝ)) n)).toClm x)‖ ≤
    C * ‖x - (E.proj (Ico (-(n : ℝ)) n)).toClm x‖ := by
  rw [← map_sub]
  exact norm_stepApprox_le E f C hC hf m _

theorem norm_stepApprox_diff_le (E : ProjectionValuedMeasure H)
    (f : ℝ → ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ t, ‖f t‖ ≤ C) (n m : ℕ) (x : H) :
    ‖(stepApprox E f m) x - (stepApprox E f n) x‖ ≤
    C * ‖x - (E.proj (Ico (-(n : ℝ)) n)).toClm x‖ +
    ‖(stepApprox E f m) ((E.proj (Ico (-(n : ℝ)) n)).toClm x) -
     (stepApprox E f n) x‖ := by
  have hdecomp : (stepApprox E f m) x - (stepApprox E f n) x =
      ((stepApprox E f m) x -
       (stepApprox E f m) ((E.proj (Ico (-(n : ℝ)) n)).toClm x)) +
      ((stepApprox E f m) ((E.proj (Ico (-(n : ℝ)) n)).toClm x) -
       (stepApprox E f n) x) := by
    abel
  rw [hdecomp]
  calc ‖_ + _‖
      ≤ ‖(stepApprox E f m) x -
         (stepApprox E f m) ((E.proj (Ico (-(n : ℝ)) n)).toClm x)‖ +
        ‖(stepApprox E f m) ((E.proj (Ico (-(n : ℝ)) n)).toClm x) -
         (stepApprox E f n) x‖ := norm_add_le _ _
    _ ≤ C * ‖x - (E.proj (Ico (-(n : ℝ)) n)).toClm x‖ +
        ‖(stepApprox E f m) ((E.proj (Ico (-(n : ℝ)) n)).toClm x) -
         (stepApprox E f n) x‖ := by
      gcongr
      exact norm_stepApprox_outer_le E f C hC hf n m x

end ProjectionValuedMeasure

end PhysProof

namespace PhysProof
assert_no_sorry OrthogonalProjection.apply_apply
assert_no_sorry OrthogonalProjection.norm_apply_le
assert_no_sorry OrthogonalProjection.opNorm_le_one
assert_no_sorry ProjectionValuedMeasure.ico_dyadic_disjoint
assert_no_sorry ProjectionValuedMeasure.inner_proj_disjoint
assert_no_sorry ProjectionValuedMeasure.norm_stepApprox_le
assert_no_sorry ProjectionValuedMeasure.sum_norm_sq_proj_le
assert_no_sorry ProjectionValuedMeasure.proj_subset
assert_no_sorry ProjectionValuedMeasure.proj_commute
assert_no_sorry ProjectionValuedMeasure.proj_pair_add
assert_no_sorry ProjectionValuedMeasure.proj_compl
assert_no_sorry ProjectionValuedMeasure.proj_subset_zero
assert_no_sorry ProjectionValuedMeasure.norm_proj_mono
assert_no_sorry ProjectionValuedMeasure.norm_proj_Ico_mono
assert_no_sorry ProjectionValuedMeasure.norm_sq_proj_Ico_mono
assert_no_sorry ProjectionValuedMeasure.proj_finite_sum
assert_no_sorry ProjectionValuedMeasure.norm_sq_proj_eq_sum
assert_no_sorry ProjectionValuedMeasure.sum_norm_sq_eq_proj_norm_sq
assert_no_sorry ProjectionValuedMeasure.stepApprox_factored
assert_no_sorry ProjectionValuedMeasure.norm_stepApprox_outer_le
assert_no_sorry ProjectionValuedMeasure.norm_stepApprox_diff_le
assert_no_sorry ProjectionValuedMeasure.sum_norm_sq_proj_mono
assert_no_sorry ProjectionValuedMeasure.scalarPVMMeasure_eq_re_inner
assert_no_sorry ProjectionValuedMeasure.scalarPVMMeasure_smul
assert_no_sorry ProjectionValuedMeasure.scalarPVMMeasure_parallelogram
assert_no_sorry ProjectionValuedMeasure.inner_proj_collapse
assert_no_sorry ProjectionValuedMeasure.inner_proj_eq_polarization
assert_no_sorry ProjectionValuedMeasure.scalarPVMMeasure_polarization
assert_no_sorry ProjectionValuedMeasure.inner_proj_conj_symm
assert_no_sorry ProjectionValuedMeasure.inner_proj_pair_add
assert_no_sorry ProjectionValuedMeasure.hasSum_inner_proj
assert_no_sorry ProjectionValuedMeasure.offDiagComplexMeasure
assert_no_sorry ProjectionValuedMeasure.offDiagComplexMeasure_apply
assert_no_sorry ProjectionValuedMeasure.offDiagComplexMeasure_apply_eq_scalarMeasure
assert_no_sorry ProjectionValuedMeasure.offDiagIntegral_indicator
assert_no_sorry ProjectionValuedMeasure.offDiagIntegral_indicator_eq_measure
assert_no_sorry ProjectionValuedMeasure.offDiagIntegral_smul
assert_no_sorry ProjectionValuedMeasure.offDiagIntegral_zero
assert_no_sorry ProjectionValuedMeasure.offDiagIntegral_indicator_add_right
assert_no_sorry ProjectionValuedMeasure.offDiagIntegral_indicator_smul_right
assert_no_sorry ProjectionValuedMeasure.offDiagIntegral_indicator_conj_symm
assert_no_sorry ProjectionValuedMeasure.scalarPVMMeasure_smul_measure
assert_no_sorry ProjectionValuedMeasure.integral_scalarPVMMeasure_smul
assert_no_sorry ProjectionValuedMeasure.offDiagIntegral_add
assert_no_sorry ProjectionValuedMeasure.offDiagIntegral_sub
assert_no_sorry ProjectionValuedMeasure.offDiagIntegral_indicator_add_left
assert_no_sorry ProjectionValuedMeasure.offDiagIntegral_indicator_smul_left
assert_no_sorry ProjectionValuedMeasure.scalarPVMMeasure_integrable_of_bounded
assert_no_sorry ProjectionValuedMeasure.scalarPVMMeasure_parallelogram_measure
assert_no_sorry ProjectionValuedMeasure.integral_scalarPVMMeasure_parallelogram
assert_no_sorry ProjectionValuedMeasure.integral_scalarPVMMeasure_parallelogram_of_bounded
assert_no_sorry ProjectionValuedMeasure.offDiagIntegral_add_of_bounded
assert_no_sorry ProjectionValuedMeasure.offDiagIntegral_sub_of_bounded
assert_no_sorry ProjectionValuedMeasure.diagMass_empty
assert_no_sorry ProjectionValuedMeasure.diagMass_univ
assert_no_sorry ProjectionValuedMeasure.diagMass_nonneg
assert_no_sorry ProjectionValuedMeasure.diagMass_tendsto_of_disjoint

assert_pure_kernel ProjectionValuedMeasure.norm_sq_polarization_add
assert_pure_kernel ProjectionValuedMeasure.scalarPVMMeasure_neg
assert_pure_kernel ProjectionValuedMeasure.scalarPVMMeasure_hexagon
assert_pure_kernel ProjectionValuedMeasure.scalarPVMMeasure_shift_add
assert_pure_kernel ProjectionValuedMeasure.offDiagIntegral_add_right_of_bounded
assert_pure_kernel ProjectionValuedMeasure.offDiagIntegral_add_left_of_bounded
assert_pure_kernel ProjectionValuedMeasure.offDiagIntegral_zero_right
assert_pure_kernel ProjectionValuedMeasure.offDiagIntegral_zero_left
assert_pure_kernel ProjectionValuedMeasure.offDiagIntegral_neg_right
assert_pure_kernel ProjectionValuedMeasure.offDiagIntegral_neg_left
assert_pure_kernel ProjectionValuedMeasure.offDiagIntegral_I_smul_right
assert_pure_kernel ProjectionValuedMeasure.scalarPVMMeasure_real_univ
assert_pure_kernel ProjectionValuedMeasure.norm_integral_scalarPVMMeasure_le
assert_pure_kernel ProjectionValuedMeasure.norm_offDiagIntegral_le
assert_pure_kernel ProjectionValuedMeasure.offDiagIntegral_add_right_indicator_agrees
assert_pure_kernel ProjectionValuedMeasure.offDiagRightHom
assert_pure_kernel ProjectionValuedMeasure.offDiagIntegral_nsmul_right
assert_pure_kernel ProjectionValuedMeasure.norm_offDiagIntegral_le_of_norm_le_inv
assert_pure_kernel ProjectionValuedMeasure.continuous_offDiagIntegral_right
assert_pure_kernel ProjectionValuedMeasure.offDiagIntegral_real_smul_right
assert_pure_kernel ProjectionValuedMeasure.offDiagIntegral_smul_right_of_bounded
assert_pure_kernel ProjectionValuedMeasure.norm_offDiagIntegral_le_mul
assert_pure_kernel ProjectionValuedMeasure.scalarPVMMeasure_I_smul
assert_pure_kernel ProjectionValuedMeasure.offDiagIntegral_I_smul_left
assert_pure_kernel ProjectionValuedMeasure.offDiagLeftHom
assert_pure_kernel ProjectionValuedMeasure.norm_offDiagIntegral_left_le_of_norm_le_inv
assert_pure_kernel ProjectionValuedMeasure.continuous_offDiagIntegral_left
assert_pure_kernel ProjectionValuedMeasure.offDiagIntegral_real_smul_left
assert_pure_kernel ProjectionValuedMeasure.offDiagIntegral_conj_smul_left
assert_pure_kernel ProjectionValuedMeasure.offDiagRightCLM
assert_pure_kernel ProjectionValuedMeasure.offDiagSesq
assert_pure_kernel ProjectionValuedMeasure.pvmBorelOp
assert_pure_kernel ProjectionValuedMeasure.inner_pvmBorelOp
assert_pure_kernel ProjectionValuedMeasure.norm_pvmBorelOp_apply_le
assert_pure_kernel ProjectionValuedMeasure.norm_pvmBorelOp_le
assert_pure_kernel ProjectionValuedMeasure.pvmBorelOpB
assert_pure_kernel ProjectionValuedMeasure.pvmBorelOp_indicator
assert_pure_kernel ProjectionValuedMeasure.scalarPVMMeasure_zero
assert_pure_kernel ProjectionValuedMeasure.offDiagIntegral_self
assert_pure_kernel ProjectionValuedMeasure.scalarPVMMeasure_smul_of_norm_one
assert_pure_kernel ProjectionValuedMeasure.offDiagIntegral_conj_swap
assert_pure_kernel ProjectionValuedMeasure.offDiagIntegral_one
assert_pure_kernel ProjectionValuedMeasure.pvmBorelOp_one
assert_pure_kernel ProjectionValuedMeasure.adjoint_pvmBorelOp
assert_pure_kernel ProjectionValuedMeasure.pvmBorelOp_isSelfAdjoint
assert_pure_kernel ProjectionValuedMeasure.inner_pvmBorelOp_self
assert_pure_kernel ProjectionValuedMeasure.inner_pvmBorelOp_self_ofReal
assert_pure_kernel ProjectionValuedMeasure.inner_pvmBorelOp_self_nonneg
assert_pure_kernel ProjectionValuedMeasure.pvmBorelOp_add
assert_pure_kernel ProjectionValuedMeasure.pvmBorelOp_const_smul
assert_pure_kernel ProjectionValuedMeasure.scalarPVMMeasure_proj
assert_pure_kernel ProjectionValuedMeasure.indicator_mul_eq
assert_pure_kernel ProjectionValuedMeasure.pvmBorelOp_proj_sandwich
assert_pure_kernel ProjectionValuedMeasure.proj_mul_compl
assert_pure_kernel ProjectionValuedMeasure.proj_idem
assert_pure_kernel ProjectionValuedMeasure.pvmBorelOp_congr
assert_pure_kernel ProjectionValuedMeasure.pvmBorelOp_proj_left
assert_pure_kernel ProjectionValuedMeasure.proj_compl_mul
assert_pure_kernel ProjectionValuedMeasure.pvmBorelOp_proj_right
assert_pure_kernel ProjectionValuedMeasure.pvmBorelOp_commutes_proj
assert_pure_kernel ProjectionValuedMeasure.norm_pvmBorelOp_le_of_real
assert_pure_kernel ProjectionValuedMeasure.norm_pvmBorelOp_apply_le_of_real
assert_pure_kernel ProjectionValuedMeasure.pvmBorelOp_mul_indicator
assert_pure_kernel ProjectionValuedMeasure.integral_scalarPVMMeasure_tendsto_of_dominated
assert_pure_kernel ProjectionValuedMeasure.offDiagIntegral_tendsto_of_dominated
assert_pure_kernel ProjectionValuedMeasure.pvmBorelOp_tendsto_weak
assert_pure_kernel ProjectionValuedMeasure.pvmBorelOp_proj_right_of
assert_pure_kernel ProjectionValuedMeasure.pvmBorelOp_proj_left_of
assert_pure_kernel ProjectionValuedMeasure.pvmBorelOp_congr'
assert_pure_kernel ProjectionValuedMeasure.pvmBorelOp_mul_const_indicator
assert_pure_kernel ProjectionValuedMeasure.pvmBorelOp_mul
assert_pure_kernel ProjectionValuedMeasure.norm_pvmBorelOp_apply_le_sharp
assert_pure_kernel ProjectionValuedMeasure.norm_pvmBorelOp_le_sharp
assert_pure_kernel ProjectionValuedMeasure.norm_pvmBorelOp_apply_sq
assert_pure_kernel ProjectionValuedMeasure.symTrunc
assert_pure_kernel ProjectionValuedMeasure.symTrunc_measurable
assert_pure_kernel ProjectionValuedMeasure.symTrunc_norm_le
assert_pure_kernel ProjectionValuedMeasure.symTrunc_tendsto
assert_pure_kernel ProjectionValuedMeasure.pvmBorelOp_sub
assert_pure_kernel ProjectionValuedMeasure.tendsto_tail_integral
assert_pure_kernel ProjectionValuedMeasure.norm_symTrunc_sub_le_of_ge
assert_pure_kernel ProjectionValuedMeasure.cauchySeq_pvmBorelOp_symTrunc
assert_pure_kernel ProjectionValuedMeasure.scalarPVMMeasure_add_le
assert_pure_kernel ProjectionValuedMeasure.pvmUnbDomain
assert_pure_kernel ProjectionValuedMeasure.exists_tendsto_pvmBorelOp_symTrunc
assert_pure_kernel ProjectionValuedMeasure.pvmUnbOp
assert_pure_kernel ProjectionValuedMeasure.tendsto_pvmUnbOp
assert_pure_kernel ProjectionValuedMeasure.pvmUnbOp_add
assert_pure_kernel ProjectionValuedMeasure.pvmUnbOp_smul
assert_pure_kernel ProjectionValuedMeasure.mem_pvmUnbDomain_of_bounded
assert_pure_kernel ProjectionValuedMeasure.pvmUnbOp_eq_pvmBorelOp
assert_pure_kernel ProjectionValuedMeasure.norm_symTrunc_le
assert_pure_kernel ProjectionValuedMeasure.integrable_of_mem_pvmUnbDomain
assert_pure_kernel ProjectionValuedMeasure.inner_pvmUnbOp_self
assert_pure_kernel ProjectionValuedMeasure.symTrunc_conj
assert_pure_kernel ProjectionValuedMeasure.pvmUnbOp_symmetric
assert_pure_kernel ProjectionValuedMeasure.inner_pvmUnbOp_self_nonneg
assert_pure_kernel ProjectionValuedMeasure.symBddSet
assert_pure_kernel ProjectionValuedMeasure.symBddSet_measurable
assert_pure_kernel ProjectionValuedMeasure.symBddSet_monotone
assert_pure_kernel ProjectionValuedMeasure.symBddSet_iUnion
assert_pure_kernel ProjectionValuedMeasure.proj_mem_pvmUnbDomain
assert_pure_kernel ProjectionValuedMeasure.pvmUnbDomain_dense
assert_pure_kernel ProjectionValuedMeasure.pvmUnbOperator
assert_pure_kernel ProjectionValuedMeasure.simpleSymbol
assert_pure_kernel ProjectionValuedMeasure.simpleSymbol_measurable
assert_pure_kernel ProjectionValuedMeasure.simpleSymbol_norm_le
assert_pure_kernel ProjectionValuedMeasure.pvmBorelOp_simpleSymbol
assert_pure_kernel ProjectionValuedMeasure.stepSymbol
assert_pure_kernel ProjectionValuedMeasure.pvmBorelOp_stepSymbol
assert_pure_kernel ProjectionValuedMeasure.cellL
assert_pure_kernel ProjectionValuedMeasure.stepSymbol_apply
assert_pure_kernel ProjectionValuedMeasure.cell_disjoint
assert_pure_kernel ProjectionValuedMeasure.stepSymbol_eq_of_mem
assert_pure_kernel ProjectionValuedMeasure.exists_cell
assert_pure_kernel ProjectionValuedMeasure.stepSymbol_tendsto
assert_pure_kernel ProjectionValuedMeasure.stepSymbol_norm_le
end PhysProof
