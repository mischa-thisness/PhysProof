import PhysProof.Geometry.FiberBundle.UnitaryBundleLiftStatementAudit
import PhysProof.Geometry.FiberBundle.PlanarConnectionC1
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! The −ε²·F identification for the constant connection — road-002 U6a — the identification theorem, For a constant planar connection the rectangle holonomy satisfies ‖rectHolonomy. -/

namespace PhysProof
namespace UnitaryBundleLift
namespace Identification

open Set

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
  [StarRing 𝔸] [StarModule ℝ 𝔸] [ContinuousStar 𝔸]

private theorem expCurve_hasDeriv (x : 𝔸) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun u : ℝ => NormedSpace.exp (-(u • (-x))))
        (-((-x) * NormedSpace.exp (-(t • (-x))))) (Icc (0 : ℝ) 1) t :=
  hasDerivWithinAt_exp_neg_smul (-x) 1

private theorem expCurve_start (x : 𝔸) :
    (fun u : ℝ => NormedSpace.exp (-(u • (-x)))) 0 = 1 := by simp

private theorem expCurve_coeff (x : 𝔸) :
    ∀ t ∈ Icc (0 : ℝ) 1, ‖(-x)‖ ≤ ‖x‖ := by
  intro _ _; rw [norm_neg]

theorem norm_exp_le (x : 𝔸) :
    ‖NormedSpace.exp x‖ ≤ ‖(1 : 𝔸)‖ * Real.exp ‖x‖ := by
  have h := norm_transport_le_exp (T := 1) (C := ‖x‖) (A := fun _ => (-x))
    (g := fun u : ℝ => NormedSpace.exp (-(u • (-x))))
    (expCurve_coeff x) (expCurve_hasDeriv x) 1 ⟨zero_le_one, le_rfl⟩
  simp only [one_smul, neg_neg, mul_one] at h
  simpa [expCurve_start x] using h

theorem norm_exp_sub_one_le (x : 𝔸) :
    ‖NormedSpace.exp x - 1‖ ≤ ‖x‖ * (‖(1 : 𝔸)‖ * Real.exp ‖x‖) := by
  have h := norm_transport_sub_one_le_of_coefficient (T := 1) (C := ‖x‖)
    zero_le_one (norm_nonneg x) (A := fun _ => (-x))
    (g := fun u : ℝ => NormedSpace.exp (-(u • (-x))))
    (expCurve_coeff x) (expCurve_start x) (expCurve_hasDeriv x)
  simp only [one_smul, neg_neg, mul_one] at h
  exact h

theorem norm_exp_sub_one_add_le (x : 𝔸) :
    ‖NormedSpace.exp x - (1 + x)‖ ≤ ‖x‖ ^ 2 * (‖(1 : 𝔸)‖ * Real.exp ‖x‖) := by
  have h := norm_transport_sub_first_order_le (T := 1) (C := ‖x‖) zero_le_one
    (norm_nonneg x) (A := fun _ => (-x))
    (g := fun u : ℝ => NormedSpace.exp (-(u • (-x))))
    continuousOn_const (expCurve_coeff x) (expCurve_start x)
    (expCurve_hasDeriv x)
  have hint : (∫ _t in (0 : ℝ)..1, (-x)) = -x := by
    rw [intervalIntegral.integral_const]; simp
  rw [hint] at h
  simp only [one_smul, neg_neg, sub_neg_eq_add, mul_one] at h
  calc ‖NormedSpace.exp x - (1 + x)‖
      ≤ ‖x‖ * (‖x‖ * (‖(1 : 𝔸)‖ * Real.exp ‖x‖)) := h
    _ = ‖x‖ ^ 2 * (‖(1 : 𝔸)‖ * Real.exp ‖x‖) := by ring

theorem rectHolonomy_sub_one_eq (a b : 𝔸) (S T : ℝ) :
    rectHolonomy a b S T - 1
      = (NormedSpace.exp (T • b) * NormedSpace.exp (S • a)
          - NormedSpace.exp (S • a) * NormedSpace.exp (T • b))
        * (NormedSpace.exp (-(T • b)) * NormedSpace.exp (-(S • a))) := by
  have hX : NormedSpace.exp (T • b) * NormedSpace.exp (-(T • b)) = 1 :=
    exp_mul_exp_neg (T • b)
  have hY : NormedSpace.exp (S • a) * NormedSpace.exp (-(S • a)) = 1 :=
    exp_mul_exp_neg (S • a)
  have hcollapse : NormedSpace.exp (S • a) * NormedSpace.exp (T • b)
      * (NormedSpace.exp (-(T • b)) * NormedSpace.exp (-(S • a))) = 1 := by
    calc NormedSpace.exp (S • a) * NormedSpace.exp (T • b)
          * (NormedSpace.exp (-(T • b)) * NormedSpace.exp (-(S • a)))
        = NormedSpace.exp (S • a)
            * (NormedSpace.exp (T • b) * NormedSpace.exp (-(T • b)))
            * NormedSpace.exp (-(S • a)) := by noncomm_ring
      _ = NormedSpace.exp (S • a) * 1 * NormedSpace.exp (-(S • a)) := by rw [hX]
      _ = 1 := by rw [mul_one]; exact hY
  rw [sub_mul, hcollapse]
  unfold rectHolonomy
  noncomm_ring

theorem prod_swap_sub_bracket (X Y U V : 𝔸) :
    (1 + X + U) * (1 + Y + V) - (1 + Y + V) * (1 + X + U) - (X * Y - Y * X)
      = (X * V - Y * U) + (U * Y - V * X) + (U * V - V * U) := by
  noncomm_ring

theorem exp_swap_sub_bracket_eq (X Y : 𝔸) :
    NormedSpace.exp X * NormedSpace.exp Y - NormedSpace.exp Y * NormedSpace.exp X
        - (X * Y - Y * X)
      = (X * (NormedSpace.exp Y - (1 + Y)) - Y * (NormedSpace.exp X - (1 + X)))
        + ((NormedSpace.exp X - (1 + X)) * Y
            - (NormedSpace.exp Y - (1 + Y)) * X)
        + ((NormedSpace.exp X - (1 + X)) * (NormedSpace.exp Y - (1 + Y))
            - (NormedSpace.exp Y - (1 + Y)) * (NormedSpace.exp X - (1 + X))) := by
  have hX : 1 + X + (NormedSpace.exp X - (1 + X)) = NormedSpace.exp X := by abel
  have hY : 1 + Y + (NormedSpace.exp Y - (1 + Y)) = NormedSpace.exp Y := by abel
  have := prod_swap_sub_bracket X Y (NormedSpace.exp X - (1 + X))
    (NormedSpace.exp Y - (1 + Y))
  rwa [hX, hY] at this

theorem norm_exp_swap_sub_bracket_le {X Y : 𝔸} {cX cY E : ℝ}
    (hcX : 0 ≤ cX) (hcY : 0 ≤ cY) (hXc : ‖X‖ ≤ cX) (hYc : ‖Y‖ ≤ cY)
    (hXE : ‖NormedSpace.exp X - (1 + X)‖ ≤ cX ^ 2 * E)
    (hYE : ‖NormedSpace.exp Y - (1 + Y)‖ ≤ cY ^ 2 * E) (hE : 0 ≤ E) :
    ‖NormedSpace.exp X * NormedSpace.exp Y
        - NormedSpace.exp Y * NormedSpace.exp X - (X * Y - Y * X)‖
      ≤ 2 * cX * cY * (cX + cY) * E + 2 * cX ^ 2 * cY ^ 2 * E ^ 2 := by
  set U : 𝔸 := NormedSpace.exp X - (1 + X) with hU
  set V : 𝔸 := NormedSpace.exp Y - (1 + Y) with hV
  have hX2E : 0 ≤ cX ^ 2 * E := by positivity
  have hY2E : 0 ≤ cY ^ 2 * E := by positivity
  have hmul : ∀ (p q : 𝔸) (mp mq : ℝ), ‖p‖ ≤ mp → ‖q‖ ≤ mq → 0 ≤ mq →
      ‖p * q‖ ≤ mp * mq := by
    intro p q mp mq hp hq hmq
    exact (norm_mul_le p q).trans
      (mul_le_mul hp hq (norm_nonneg q) ((norm_nonneg p).trans hp))
  have h1 : ‖X * V‖ ≤ cX * (cY ^ 2 * E) := hmul X V cX (cY ^ 2 * E) hXc hYE hY2E
  have h2 : ‖Y * U‖ ≤ cY * (cX ^ 2 * E) := hmul Y U cY (cX ^ 2 * E) hYc hXE hX2E
  have h3 : ‖U * Y‖ ≤ (cX ^ 2 * E) * cY := hmul U Y (cX ^ 2 * E) cY hXE hYc hcY
  have h4 : ‖V * X‖ ≤ (cY ^ 2 * E) * cX := hmul V X (cY ^ 2 * E) cX hYE hXc hcX
  have h5 : ‖U * V‖ ≤ (cX ^ 2 * E) * (cY ^ 2 * E) :=
    hmul U V (cX ^ 2 * E) (cY ^ 2 * E) hXE hYE hY2E
  have h6 : ‖V * U‖ ≤ (cY ^ 2 * E) * (cX ^ 2 * E) :=
    hmul V U (cY ^ 2 * E) (cX ^ 2 * E) hYE hXE hX2E
  rw [exp_swap_sub_bracket_eq X Y, ← hU, ← hV]
  calc ‖X * V - Y * U + (U * Y - V * X) + (U * V - V * U)‖
      ≤ ‖X * V - Y * U + (U * Y - V * X)‖ + ‖U * V - V * U‖ := norm_add_le _ _
    _ ≤ (‖X * V - Y * U‖ + ‖U * Y - V * X‖) + ‖U * V - V * U‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ ((‖X * V‖ + ‖Y * U‖) + (‖U * Y‖ + ‖V * X‖)) + (‖U * V‖ + ‖V * U‖) := by
        gcongr <;> exact norm_sub_le _ _
    _ ≤ ((cX * (cY ^ 2 * E) + cY * (cX ^ 2 * E))
          + ((cX ^ 2 * E) * cY + (cY ^ 2 * E) * cX))
        + ((cX ^ 2 * E) * (cY ^ 2 * E) + (cY ^ 2 * E) * (cX ^ 2 * E)) := by gcongr
    _ = 2 * cX * cY * (cX + cY) * E + 2 * cX ^ 2 * cY ^ 2 * E ^ 2 := by ring

noncomputable def thirdOrderConst (N m : ℝ) : ℝ :=
  (4 * m ^ 3 * (N * Real.exp m) + 2 * m ^ 4 * (N * Real.exp m) ^ 2)
      * (N * Real.exp m) ^ 2
    + 2 * m ^ 3 * ((N * Real.exp m) ^ 2 + N * Real.exp m)

theorem norm_rectHolonomy_sub_identification_le {a b : 𝔸} {m ε : ℝ}
    (hm : 0 ≤ m) (ha : ‖a‖ ≤ m) (hb : ‖b‖ ≤ m)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ‖rectHolonomy a b ε ε - (1 - (ε ^ 2) • (a * b - b * a))‖
      ≤ thirdOrderConst ‖(1 : 𝔸)‖ m * ε ^ 3 := by
  set N : ℝ := ‖(1 : 𝔸)‖ with hN
  set E : ℝ := N * Real.exp m with hEdef
  have hNnn : 0 ≤ N := by rw [hN]; exact norm_nonneg _
  have hEnn : 0 ≤ E := by positivity
  set X : 𝔸 := ε • b with hXdef
  set Y : 𝔸 := ε • a with hYdef
  have hXc : ‖X‖ ≤ ε * m := by
    rw [hXdef, norm_smul, Real.norm_eq_abs, abs_of_nonneg hε0]
    exact mul_le_mul_of_nonneg_left hb hε0
  have hYc : ‖Y‖ ≤ ε * m := by
    rw [hYdef, norm_smul, Real.norm_eq_abs, abs_of_nonneg hε0]
    exact mul_le_mul_of_nonneg_left ha hε0
  have hεm : 0 ≤ ε * m := mul_nonneg hε0 hm
  have hXm : ‖X‖ ≤ m := hXc.trans (by nlinarith)
  have hYm : ‖Y‖ ≤ m := hYc.trans (by nlinarith)
  have hexpX : ‖NormedSpace.exp X‖ ≤ E := by
    refine (norm_exp_le X).trans ?_
    rw [hEdef]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hXm) hNnn
  have hexpnX : ‖NormedSpace.exp (-X)‖ ≤ E := by
    refine (norm_exp_le (-X)).trans ?_
    rw [hEdef, norm_neg]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hXm) hNnn
  have hexpnY : ‖NormedSpace.exp (-Y)‖ ≤ E := by
    refine (norm_exp_le (-Y)).trans ?_
    rw [hEdef, norm_neg]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hYm) hNnn
  have hremX : ‖NormedSpace.exp X - (1 + X)‖ ≤ (ε * m) ^ 2 * E := by
    refine (norm_exp_sub_one_add_le X).trans ?_
    have h1 : ‖X‖ ^ 2 ≤ (ε * m) ^ 2 := by
      nlinarith [norm_nonneg X, hXc]
    have h2 : N * Real.exp ‖X‖ ≤ E := by
      rw [hEdef]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hXm) hNnn
    have hpos : (0 : ℝ) ≤ N * Real.exp ‖X‖ := by positivity
    calc ‖X‖ ^ 2 * (N * Real.exp ‖X‖) ≤ (ε * m) ^ 2 * (N * Real.exp ‖X‖) := by
          gcongr
      _ ≤ (ε * m) ^ 2 * E := by gcongr
  have hremY : ‖NormedSpace.exp Y - (1 + Y)‖ ≤ (ε * m) ^ 2 * E := by
    refine (norm_exp_sub_one_add_le Y).trans ?_
    have h1 : ‖Y‖ ^ 2 ≤ (ε * m) ^ 2 := by
      nlinarith [norm_nonneg Y, hYc]
    have h2 : N * Real.exp ‖Y‖ ≤ E := by
      rw [hEdef]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hYm) hNnn
    calc ‖Y‖ ^ 2 * (N * Real.exp ‖Y‖) ≤ (ε * m) ^ 2 * (N * Real.exp ‖Y‖) := by
          gcongr
      _ ≤ (ε * m) ^ 2 * E := by gcongr
  have hD : ‖NormedSpace.exp X * NormedSpace.exp Y
      - NormedSpace.exp Y * NormedSpace.exp X - (X * Y - Y * X)‖
      ≤ 4 * (ε * m) ^ 3 * E + 2 * (ε * m) ^ 4 * E ^ 2 := by
    have h := norm_exp_swap_sub_bracket_le hεm hεm hXc hYc hremX hremY hEnn
    calc ‖NormedSpace.exp X * NormedSpace.exp Y
          - NormedSpace.exp Y * NormedSpace.exp X - (X * Y - Y * X)‖
        ≤ 2 * (ε * m) * (ε * m) * ((ε * m) + (ε * m)) * E
            + 2 * (ε * m) ^ 2 * (ε * m) ^ 2 * E ^ 2 := h
      _ = 4 * (ε * m) ^ 3 * E + 2 * (ε * m) ^ 4 * E ^ 2 := by ring
  set W : 𝔸 := NormedSpace.exp (-X) * NormedSpace.exp (-Y) with hWdef
  have hWnorm : ‖W‖ ≤ E ^ 2 := by
    refine (norm_mul_le _ _).trans ?_
    calc ‖NormedSpace.exp (-X)‖ * ‖NormedSpace.exp (-Y)‖ ≤ E * E := by
          gcongr
      _ = E ^ 2 := by ring
  have hWsub : ‖W - 1‖ ≤ ε * m * (E ^ 2 + E) := by
    have hsplit : W - 1
        = (NormedSpace.exp (-X) - 1) * NormedSpace.exp (-Y)
          + (NormedSpace.exp (-Y) - 1) := by
      rw [hWdef]; noncomm_ring
    have hnX : ‖NormedSpace.exp (-X) - 1‖ ≤ ε * m * E := by
      refine (norm_exp_sub_one_le (-X)).trans ?_
      rw [norm_neg]
      have h2 : N * Real.exp ‖X‖ ≤ E := by
        rw [hEdef]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hXm) hNnn
      calc ‖X‖ * (N * Real.exp ‖X‖) ≤ (ε * m) * (N * Real.exp ‖X‖) := by gcongr
        _ ≤ (ε * m) * E := by gcongr
    have hnY : ‖NormedSpace.exp (-Y) - 1‖ ≤ ε * m * E := by
      refine (norm_exp_sub_one_le (-Y)).trans ?_
      rw [norm_neg]
      have h2 : N * Real.exp ‖Y‖ ≤ E := by
        rw [hEdef]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hYm) hNnn
      calc ‖Y‖ * (N * Real.exp ‖Y‖) ≤ (ε * m) * (N * Real.exp ‖Y‖) := by gcongr
        _ ≤ (ε * m) * E := by gcongr
    rw [hsplit]
    calc ‖(NormedSpace.exp (-X) - 1) * NormedSpace.exp (-Y)
            + (NormedSpace.exp (-Y) - 1)‖
        ≤ ‖(NormedSpace.exp (-X) - 1) * NormedSpace.exp (-Y)‖
          + ‖NormedSpace.exp (-Y) - 1‖ := norm_add_le _ _
      _ ≤ (ε * m * E) * E + ε * m * E := by
          gcongr
          exact (norm_mul_le _ _).trans
            (mul_le_mul hnX hexpnY (norm_nonneg _)
              (le_trans (norm_nonneg _) hnX))
      _ = ε * m * (E ^ 2 + E) := by ring
  have hbr : ‖X * Y - Y * X‖ ≤ 2 * (ε * m) ^ 2 := by
    have h1 : ‖X * Y‖ ≤ (ε * m) * (ε * m) :=
      (norm_mul_le _ _).trans (mul_le_mul hXc hYc (norm_nonneg _) hεm)
    have h2 : ‖Y * X‖ ≤ (ε * m) * (ε * m) :=
      (norm_mul_le _ _).trans (mul_le_mul hYc hXc (norm_nonneg _) hεm)
    calc ‖X * Y - Y * X‖ ≤ ‖X * Y‖ + ‖Y * X‖ := norm_sub_le _ _
      _ ≤ (ε * m) * (ε * m) + (ε * m) * (ε * m) := add_le_add h1 h2
      _ = 2 * (ε * m) ^ 2 := by ring
  have hbracket : X * Y - Y * X = -((ε ^ 2) • (a * b - b * a)) := by
    have h1 : X * Y = (ε ^ 2) • (b * a) := by
      rw [hXdef, hYdef, smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_two]
    have h2 : Y * X = (ε ^ 2) • (a * b) := by
      rw [hXdef, hYdef, smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_two]
    rw [h1, h2, ← smul_sub, ← neg_sub (a * b) (b * a), smul_neg]
  have hsplit : rectHolonomy a b ε ε - (1 - (ε ^ 2) • (a * b - b * a))
      = (NormedSpace.exp X * NormedSpace.exp Y
            - NormedSpace.exp Y * NormedSpace.exp X - (X * Y - Y * X)) * W
        + (X * Y - Y * X) * (W - 1) := by
    have hbase := rectHolonomy_sub_one_eq a b ε ε
    rw [← hXdef, ← hYdef, ← hWdef] at hbase
    have hgoal : rectHolonomy a b ε ε - (1 - (ε ^ 2) • (a * b - b * a))
        = (rectHolonomy a b ε ε - 1) - (X * Y - Y * X) := by
      rw [hbracket]; abel
    rw [hgoal, hbase]
    noncomm_ring
  rw [hsplit]
  have hstep : ‖(NormedSpace.exp X * NormedSpace.exp Y
        - NormedSpace.exp Y * NormedSpace.exp X - (X * Y - Y * X)) * W
      + (X * Y - Y * X) * (W - 1)‖
      ≤ (4 * (ε * m) ^ 3 * E + 2 * (ε * m) ^ 4 * E ^ 2) * E ^ 2
        + 2 * (ε * m) ^ 2 * (ε * m * (E ^ 2 + E)) := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_mul_le _ _).trans ?_
      have hDnn : (0 : ℝ) ≤ 4 * (ε * m) ^ 3 * E + 2 * (ε * m) ^ 4 * E ^ 2 := by
        positivity
      exact mul_le_mul hD hWnorm (norm_nonneg _) hDnn
    · refine (norm_mul_le _ _).trans ?_
      have hbrnn : (0 : ℝ) ≤ 2 * (ε * m) ^ 2 := by positivity
      exact mul_le_mul hbr hWsub (norm_nonneg _) hbrnn
  refine hstep.trans ?_
  rw [thirdOrderConst, ← hEdef]
  have hdiff : ((4 * m ^ 3 * E + 2 * m ^ 4 * E ^ 2) * E ^ 2
          + 2 * m ^ 3 * (E ^ 2 + E)) * ε ^ 3
        - ((4 * (ε * m) ^ 3 * E + 2 * (ε * m) ^ 4 * E ^ 2) * E ^ 2
          + 2 * (ε * m) ^ 2 * (ε * m * (E ^ 2 + E)))
      = 2 * m ^ 4 * E ^ 4 * (ε ^ 3 - ε ^ 4) := by ring
  have hcoef : (0 : ℝ) ≤ 2 * m ^ 4 * E ^ 4 := by positivity
  have hgap : (0 : ℝ) ≤ ε ^ 3 - ε ^ 4 := by nlinarith [pow_nonneg hε0 3]
  have hprod : (0 : ℝ) ≤ 2 * m ^ 4 * E ^ 4 * (ε ^ 3 - ε ^ 4) :=
    mul_nonneg hcoef hgap
  linarith [hdiff, hprod]

theorem constIdentification_holds {a b : 𝔸} {m : ℝ} (hm : 0 ≤ m)
    (ha : ‖a‖ ≤ m) (hb : ‖b‖ ≤ m) :
    StatementAudit.ConstIdentification a b (StatementAudit.constF a b)
      (thirdOrderConst ‖(1 : 𝔸)‖ m) := by
  intro ε hε0 hε1
  rw [StatementAudit.constF]
  exact norm_rectHolonomy_sub_identification_le hm ha hb hε0 hε1

theorem norm_rectHolonomy_sub_fieldStrength_le {a b : 𝔸}
    (ha : star a = -a) (hb : star b = -b) {m ε : ℝ}
    (hm : 0 ≤ m) (ha' : ‖a‖ ≤ m) (hb' : ‖b‖ ≤ m)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ‖rectHolonomy a b ε ε
        - (1 - (ε ^ 2) • (constPlanarC1 a b ha hb).F 0 0)‖
      ≤ thirdOrderConst ‖(1 : 𝔸)‖ m * ε ^ 3 := by
  rw [constPlanarC1_F]
  exact norm_rectHolonomy_sub_identification_le hm ha' hb' hε0 hε1

theorem thirdOrderDemand_holds : StatementAudit.ThirdOrderDemand :=
  ⟨thirdOrderConst ‖(1 : Quaternion ℝ)‖ 1,
    constIdentification_holds zero_le_one (le_of_eq norm_quatI)
      (le_of_eq norm_quatJ)⟩

theorem identification_sign_refuted :
    ¬ ∃ K : ℝ, StatementAudit.ConstIdentification quatI quatJ
        (-(StatementAudit.constF quatI quatJ)) K := by
  rintro ⟨K', hK'⟩
  obtain ⟨K, hK⟩ := thirdOrderDemand_holds
  exact StatementAudit.sign_dichotomy ⟨K, K', hK, hK'⟩

theorem identification_coefficient_ne_zero :
    StatementAudit.constF quatI quatJ ≠ 0 := quat_curvature_ne_zero

def IsEdgeTransport (A : ℝ → 𝔸) (L : ℝ) (g : ℝ → 𝔸) : Prop :=
  g 0 = 1 ∧ ∀ t ∈ Icc (0 : ℝ) L,
    HasDerivWithinAt g (-(A t * g t)) (Icc (0 : ℝ) L) t

def GeneralC1Identification (P : PlanarConnectionC1 𝔸) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ δ →
    ∀ gb gr gt gl : ℝ → 𝔸,
      IsEdgeTransport P.toPlanarConnection.bottom ε gb →
      IsEdgeTransport (P.toPlanarConnection.right ε) ε gr →
      IsEdgeTransport (P.toPlanarConnection.top ε) ε gt →
      IsEdgeTransport P.toPlanarConnection.left ε gl →
      ‖star (gl ε) * star (gt ε) * gr ε * gb ε
          - (1 - (ε ^ 2) • P.F 0 0)‖ ≤ η * ε ^ 2

theorem edgeTransports_exist (P : PlanarConnection 𝔸) {ε : ℝ} (hε : 0 < ε) :
    ∃ gb gr gt gl : ℝ → 𝔸,
      IsEdgeTransport P.bottom ε gb ∧ IsEdgeTransport (P.right ε) ε gr ∧
        IsEdgeTransport (P.top ε) ε gt ∧ IsEdgeTransport P.left ε gl := by
  obtain ⟨gb, gr, gt, gl, hb, hr, ht, hl, _⟩ := P.exists_rectangleHolonomy hε hε
  exact ⟨gb, gr, gt, gl, hb, hr, ht, hl⟩

theorem unconstrained_square_refuted [Nontrivial 𝔸] (P : PlanarConnectionC1 𝔸)
    {m : ℝ} (hm : 0 ≤ m) :
    ¬ ∃ K : ℝ, ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
        ∀ gb gr gt gl : ℝ → 𝔸,
          (∀ u : ℝ, ‖gb u‖ ≤ m) → (∀ u : ℝ, ‖gr u‖ ≤ m) →
          (∀ u : ℝ, ‖gt u‖ ≤ m) → (∀ u : ℝ, ‖gl u‖ ≤ m) →
          ‖star (gl ε) * star (gt ε) * gr ε * gb ε
              - (1 - (ε ^ 2) • P.F 0 0)‖ ≤ K * ε ^ 3 := by
  rintro ⟨K, hK⟩
  have hz : ∀ _u : ℝ, ‖(0 : 𝔸)‖ ≤ m := fun _ => by rw [norm_zero]; exact hm
  have h := hK 0 le_rfl zero_le_one (fun _ => (0 : 𝔸)) (fun _ => (0 : 𝔸))
    (fun _ => (0 : 𝔸)) (fun _ => (0 : 𝔸)) hz hz hz hz
  norm_num at h

theorem constPlanarC1_generalC1Identification (a b : 𝔸)
    (ha : star a = -a) (hb : star b = -b) :
    GeneralC1Identification (constPlanarC1 a b ha hb) := by
  set m : ℝ := max ‖a‖ ‖b‖ with hm
  have hmnn : 0 ≤ m := le_trans (norm_nonneg a) (le_max_left _ _)
  set K : ℝ := thirdOrderConst ‖(1 : 𝔸)‖ m with hKdef
  have hKnn : 0 ≤ K := by
    rw [hKdef, thirdOrderConst]
    have : (0 : ℝ) ≤ ‖(1 : 𝔸)‖ := norm_nonneg _
    positivity
  intro η hη
  refine ⟨min 1 (η / (K + 1)), lt_min one_pos (div_pos hη (by linarith)), ?_⟩
  intro ε hε0 hεδ gb gr gt gl hgb hgr hgt hgl
  have hε1 : ε ≤ 1 := hεδ.trans (min_le_left _ _)
  have hεη : ε ≤ η / (K + 1) := hεδ.trans (min_le_right _ _)
  have hprod : star (gl ε) * star (gt ε) * gr ε * gb ε = rectHolonomy a b ε ε :=
    PlanarConnection.constPlanar_rectangleHolonomy a b ha hb hε0 hε0
      hgb.1 hgb.2 hgr.1 hgr.2 hgt.1 hgt.2 hgl.1 hgl.2
  rw [hprod]
  have hbound := norm_rectHolonomy_sub_fieldStrength_le (a := a) (b := b) ha hb
    hmnn (le_max_left _ _) (le_max_right _ _) hε0 hε1
  refine hbound.trans ?_
  have hε2 : (0 : ℝ) ≤ ε ^ 2 := sq_nonneg ε
  have hKε : K * ε ≤ η := by
    have h1 : K * ε ≤ K * (η / (K + 1)) := by
      exact mul_le_mul_of_nonneg_left hεη hKnn
    have h2 : K * (η / (K + 1)) ≤ η := by
      rw [mul_div_assoc'] at h1 ⊢
      rw [div_le_iff₀ (by linarith : (0:ℝ) < K + 1)]
      nlinarith [hη.le]
    linarith
  calc K * ε ^ 3 = (K * ε) * ε ^ 2 := by ring
    _ ≤ η * ε ^ 2 := mul_le_mul_of_nonneg_right hKε hε2

noncomputable def areaConst (N m : ℝ) : ℝ :=
  2 * m ^ 3 * (N * Real.exp m) ^ 3 + 2 * m ^ 4 * (N * Real.exp m) ^ 4
    + 2 * m ^ 3 * (N * Real.exp m) * ((N * Real.exp m) + 1)

theorem norm_rectHolonomy_sub_area_le {a b : 𝔸} {m S T : ℝ}
    (hm : 0 ≤ m) (ha : ‖a‖ ≤ m) (hb : ‖b‖ ≤ m)
    (hS0 : 0 ≤ S) (hS1 : S ≤ 1) (hT0 : 0 ≤ T) (hT1 : T ≤ 1) :
    ‖rectHolonomy a b S T - (1 - (S * T) • (a * b - b * a))‖
      ≤ areaConst ‖(1 : 𝔸)‖ m * (S * T * (S + T)) := by
  set N : ℝ := ‖(1 : 𝔸)‖ with hN
  set E : ℝ := N * Real.exp m with hEdef
  have hNnn : 0 ≤ N := by rw [hN]; exact norm_nonneg _
  have hEnn : 0 ≤ E := by positivity
  set X : 𝔸 := T • b with hXdef
  set Y : 𝔸 := S • a with hYdef
  have hTm : 0 ≤ T * m := mul_nonneg hT0 hm
  have hSm : 0 ≤ S * m := mul_nonneg hS0 hm
  have hXc : ‖X‖ ≤ T * m := by
    rw [hXdef, norm_smul, Real.norm_eq_abs, abs_of_nonneg hT0]
    exact mul_le_mul_of_nonneg_left hb hT0
  have hYc : ‖Y‖ ≤ S * m := by
    rw [hYdef, norm_smul, Real.norm_eq_abs, abs_of_nonneg hS0]
    exact mul_le_mul_of_nonneg_left ha hS0
  have hXm : ‖X‖ ≤ m := hXc.trans (by nlinarith)
  have hYm : ‖Y‖ ≤ m := hYc.trans (by nlinarith)
  have hbudget : ∀ Z : 𝔸, ‖Z‖ ≤ m → N * Real.exp ‖Z‖ ≤ E := by
    intro Z hZ
    rw [hEdef]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hZ) hNnn
  have hexpnX : ‖NormedSpace.exp (-X)‖ ≤ E := by
    refine (norm_exp_le (-X)).trans ?_
    rw [hEdef, norm_neg]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hXm) hNnn
  have hexpnY : ‖NormedSpace.exp (-Y)‖ ≤ E := by
    refine (norm_exp_le (-Y)).trans ?_
    rw [hEdef, norm_neg]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hYm) hNnn
  have hremX : ‖NormedSpace.exp X - (1 + X)‖ ≤ (T * m) ^ 2 * E := by
    refine (norm_exp_sub_one_add_le X).trans ?_
    have h1 : ‖X‖ ^ 2 ≤ (T * m) ^ 2 := by nlinarith [norm_nonneg X, hXc]
    calc ‖X‖ ^ 2 * (N * Real.exp ‖X‖) ≤ (T * m) ^ 2 * (N * Real.exp ‖X‖) := by
          gcongr
      _ ≤ (T * m) ^ 2 * E := by gcongr; exact hbudget X hXm
  have hremY : ‖NormedSpace.exp Y - (1 + Y)‖ ≤ (S * m) ^ 2 * E := by
    refine (norm_exp_sub_one_add_le Y).trans ?_
    have h1 : ‖Y‖ ^ 2 ≤ (S * m) ^ 2 := by nlinarith [norm_nonneg Y, hYc]
    calc ‖Y‖ ^ 2 * (N * Real.exp ‖Y‖) ≤ (S * m) ^ 2 * (N * Real.exp ‖Y‖) := by
          gcongr
      _ ≤ (S * m) ^ 2 * E := by gcongr; exact hbudget Y hYm
  have hD : ‖NormedSpace.exp X * NormedSpace.exp Y
      - NormedSpace.exp Y * NormedSpace.exp X - (X * Y - Y * X)‖
      ≤ 2 * (T * m) * (S * m) * ((T * m) + (S * m)) * E
        + 2 * (T * m) ^ 2 * (S * m) ^ 2 * E ^ 2 :=
    norm_exp_swap_sub_bracket_le hTm hSm hXc hYc hremX hremY hEnn
  set W : 𝔸 := NormedSpace.exp (-X) * NormedSpace.exp (-Y) with hWdef
  have hWnorm : ‖W‖ ≤ E ^ 2 := by
    refine (norm_mul_le _ _).trans ?_
    calc ‖NormedSpace.exp (-X)‖ * ‖NormedSpace.exp (-Y)‖ ≤ E * E := by gcongr
      _ = E ^ 2 := by ring
  have hWsub : ‖W - 1‖ ≤ (T * m) * E * E + (S * m) * E := by
    have hsplit : W - 1
        = (NormedSpace.exp (-X) - 1) * NormedSpace.exp (-Y)
          + (NormedSpace.exp (-Y) - 1) := by
      rw [hWdef]; noncomm_ring
    have hnX : ‖NormedSpace.exp (-X) - 1‖ ≤ (T * m) * E := by
      refine (norm_exp_sub_one_le (-X)).trans ?_
      rw [norm_neg]
      calc ‖X‖ * (N * Real.exp ‖X‖) ≤ (T * m) * (N * Real.exp ‖X‖) := by gcongr
        _ ≤ (T * m) * E := by gcongr; exact hbudget X hXm
    have hnY : ‖NormedSpace.exp (-Y) - 1‖ ≤ (S * m) * E := by
      refine (norm_exp_sub_one_le (-Y)).trans ?_
      rw [norm_neg]
      calc ‖Y‖ * (N * Real.exp ‖Y‖) ≤ (S * m) * (N * Real.exp ‖Y‖) := by gcongr
        _ ≤ (S * m) * E := by gcongr; exact hbudget Y hYm
    rw [hsplit]
    calc ‖(NormedSpace.exp (-X) - 1) * NormedSpace.exp (-Y)
            + (NormedSpace.exp (-Y) - 1)‖
        ≤ ‖(NormedSpace.exp (-X) - 1) * NormedSpace.exp (-Y)‖
          + ‖NormedSpace.exp (-Y) - 1‖ := norm_add_le _ _
      _ ≤ ((T * m) * E) * E + (S * m) * E := by
          gcongr
          exact (norm_mul_le _ _).trans
            (mul_le_mul hnX hexpnY (norm_nonneg _)
              (le_trans (norm_nonneg _) hnX))
  have hbr : ‖X * Y - Y * X‖ ≤ 2 * ((T * m) * (S * m)) := by
    have h1 : ‖X * Y‖ ≤ (T * m) * (S * m) :=
      (norm_mul_le _ _).trans (mul_le_mul hXc hYc (norm_nonneg _) hTm)
    have h2 : ‖Y * X‖ ≤ (T * m) * (S * m) := by
      refine (norm_mul_le _ _).trans ?_
      calc ‖Y‖ * ‖X‖ ≤ (S * m) * (T * m) :=
            mul_le_mul hYc hXc (norm_nonneg _) hSm
        _ = (T * m) * (S * m) := by ring
    calc ‖X * Y - Y * X‖ ≤ ‖X * Y‖ + ‖Y * X‖ := norm_sub_le _ _
      _ ≤ (T * m) * (S * m) + (T * m) * (S * m) := add_le_add h1 h2
      _ = 2 * ((T * m) * (S * m)) := by ring
  have hbracket : X * Y - Y * X = -((S * T) • (a * b - b * a)) := by
    have h1 : X * Y = (S * T) • (b * a) := by
      rw [hXdef, hYdef, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm T S]
    have h2 : Y * X = (S * T) • (a * b) := by
      rw [hXdef, hYdef, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [h1, h2, ← smul_sub, ← neg_sub (a * b) (b * a), smul_neg]
  have hsplit : rectHolonomy a b S T - (1 - (S * T) • (a * b - b * a))
      = (NormedSpace.exp X * NormedSpace.exp Y
            - NormedSpace.exp Y * NormedSpace.exp X - (X * Y - Y * X)) * W
        + (X * Y - Y * X) * (W - 1) := by
    have hbase := rectHolonomy_sub_one_eq a b S T
    rw [← hXdef, ← hYdef, ← hWdef] at hbase
    have hgoal : rectHolonomy a b S T - (1 - (S * T) • (a * b - b * a))
        = (rectHolonomy a b S T - 1) - (X * Y - Y * X) := by
      rw [hbracket]; abel
    rw [hgoal, hbase]
    noncomm_ring
  rw [hsplit]
  have hstep : ‖(NormedSpace.exp X * NormedSpace.exp Y
        - NormedSpace.exp Y * NormedSpace.exp X - (X * Y - Y * X)) * W
      + (X * Y - Y * X) * (W - 1)‖
      ≤ (2 * (T * m) * (S * m) * ((T * m) + (S * m)) * E
          + 2 * (T * m) ^ 2 * (S * m) ^ 2 * E ^ 2) * E ^ 2
        + 2 * ((T * m) * (S * m)) * ((T * m) * E * E + (S * m) * E) := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_mul_le _ _).trans ?_
      have hDnn : (0 : ℝ) ≤ 2 * (T * m) * (S * m) * ((T * m) + (S * m)) * E
          + 2 * (T * m) ^ 2 * (S * m) ^ 2 * E ^ 2 := by positivity
      exact mul_le_mul hD hWnorm (norm_nonneg _) hDnn
    · refine (norm_mul_le _ _).trans ?_
      have hbrnn : (0 : ℝ) ≤ 2 * ((T * m) * (S * m)) := by positivity
      exact mul_le_mul hbr hWsub (norm_nonneg _) hbrnn
  refine hstep.trans ?_
  rw [areaConst, ← hEdef]
  have hSTnn : (0 : ℝ) ≤ S * T := mul_nonneg hS0 hT0
  have hST : S * T ≤ S + T := by nlinarith
  have hgap : (2 * m ^ 3 * E ^ 3 + 2 * m ^ 4 * E ^ 4 + 2 * m ^ 3 * E * (E + 1))
        * (S * T * (S + T))
      - ((2 * (T * m) * (S * m) * ((T * m) + (S * m)) * E
          + 2 * (T * m) ^ 2 * (S * m) ^ 2 * E ^ 2) * E ^ 2
        + 2 * ((T * m) * (S * m)) * ((T * m) * E * E + (S * m) * E))
      = 2 * m ^ 4 * E ^ 4 * (S * T * ((S + T) - S * T))
        + 2 * m ^ 3 * (S * T) * (S * E ^ 2 + T * E) := by ring
  have hm3 : (0 : ℝ) ≤ m ^ 3 := pow_nonneg hm 3
  have hm4 : (0 : ℝ) ≤ m ^ 4 := pow_nonneg hm 4
  have hE2 : (0 : ℝ) ≤ E ^ 2 := pow_nonneg hEnn 2
  have hE4 : (0 : ℝ) ≤ E ^ 4 := pow_nonneg hEnn 4
  have hp1 : (0 : ℝ) ≤ 2 * m ^ 4 * E ^ 4 * (S * T * ((S + T) - S * T)) :=
    mul_nonneg (by nlinarith) (mul_nonneg hSTnn (by linarith))
  have hp2 : (0 : ℝ) ≤ 2 * m ^ 3 * (S * T) * (S * E ^ 2 + T * E) :=
    mul_nonneg (mul_nonneg (by linarith) hSTnn)
      (add_nonneg (mul_nonneg hS0 hE2) (mul_nonneg hT0 hEnn))
  linarith [hgap, hp1, hp2]

example : StatementAudit.ConstIdentification (1 : Quaternion ℝ) 1 0 0 :=
  StatementAudit.constIdentification_flat (Commute.refl 1)

end Identification
end UnitaryBundleLift
end PhysProof

namespace PhysProof.UnitaryBundleLift.Identification
assert_no_sorry norm_exp_le
assert_no_sorry norm_exp_sub_one_le
assert_no_sorry norm_exp_sub_one_add_le
assert_no_sorry rectHolonomy_sub_one_eq
assert_no_sorry prod_swap_sub_bracket
assert_no_sorry exp_swap_sub_bracket_eq
assert_no_sorry norm_exp_swap_sub_bracket_le
assert_no_sorry norm_rectHolonomy_sub_identification_le
assert_no_sorry constIdentification_holds
assert_no_sorry norm_rectHolonomy_sub_fieldStrength_le
assert_no_sorry thirdOrderDemand_holds
assert_no_sorry identification_sign_refuted
assert_no_sorry identification_coefficient_ne_zero
assert_no_sorry norm_rectHolonomy_sub_area_le
assert_no_sorry edgeTransports_exist
assert_no_sorry unconstrained_square_refuted
assert_no_sorry constPlanarC1_generalC1Identification
end PhysProof.UnitaryBundleLift.Identification

namespace PhysProof.UnitaryBundleLift.Identification
assert_pure_kernel norm_exp_le
assert_pure_kernel norm_exp_sub_one_le
assert_pure_kernel norm_exp_sub_one_add_le
assert_pure_kernel rectHolonomy_sub_one_eq
assert_pure_kernel prod_swap_sub_bracket
assert_pure_kernel exp_swap_sub_bracket_eq
assert_pure_kernel norm_exp_swap_sub_bracket_le
assert_pure_kernel norm_rectHolonomy_sub_identification_le
assert_pure_kernel constIdentification_holds
assert_pure_kernel norm_rectHolonomy_sub_fieldStrength_le
assert_pure_kernel thirdOrderDemand_holds
assert_pure_kernel identification_sign_refuted
assert_pure_kernel identification_coefficient_ne_zero
assert_pure_kernel norm_rectHolonomy_sub_area_le
assert_pure_kernel edgeTransports_exist
assert_pure_kernel unconstrained_square_refuted
assert_pure_kernel constPlanarC1_generalC1Identification
end PhysProof.UnitaryBundleLift.Identification
