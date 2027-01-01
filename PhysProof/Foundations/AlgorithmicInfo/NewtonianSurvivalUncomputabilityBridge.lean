import Mathlib.Analysis.ODE.Gronwall
import OAI.MathematicalPhysics.NewtonianGravity.One.NewtonianEscapeThreshold
import PhysProof.Foundations.AlgorithmicInfo.NewtonianGravityHaltingBridge
import PhysProof.Foundations.AlgorithmicInfo.UniversalHaltingUncomputability
import PhysProof.Physics.Gravity.SoftenedNewtonianCompleteness
import PhysProof.Util.AssertPureKernel

/-! Newtonian Cutoff Cliff — For assumed G=1 Plummer/1/r^2 ODEs, m_i>0 softened orbits converge uniformly on surviving [0,1] orbits as r_min->0+; if n>=2, d in {2,3}, m_i=1/n, i.i.d. stdGaussian [0,1] survival misses singular iff n>=6. -/

set_option linter.style.longLine false

namespace PhysProof.AlgorithmicInfo.NewtonianSurvivalUncomputability

open Set Filter Topology MeasureTheory
open scoped NNReal
open OAI.MathematicalPhysics.NewtonianGravity (V)
open OAI.MathematicalPhysics.NewtonianMotion (IsNewtonianMotion PrefixMachine)
open PhysProof.AlgorithmicInfo (PrefixFreeREMachine IsComputableReal isComputableReal_of_rat)
open PhysProof.Physics.Gravity.SoftenedNewtonianCompleteness
  (Config Phase softenedDist softenedPairAccel softenedAccel softenedVectorField
    IsSoftenedNewtonianMotion softened_newtonian_unit_survival_prob_eq_one)

noncomputable section

def toPrefixFreeREMachine (U : PrefixMachine) : PrefixFreeREMachine where
  outputs := U.outputs
  enumerable := U.enumerable
  prefix_free := U.prefix_free

def ofPrefixFreeREMachine (V : PrefixFreeREMachine) : PrefixMachine where
  outputs := V.outputs
  enumerable := V.enumerable
  prefix_free := V.prefix_free

private theorem toPrefixFreeREMachine_universal {U : PrefixMachine} (hU : U.Universal) :
    (toPrefixFreeREMachine U).IsUniversal := by
  intro V
  exact hU (ofPrefixFreeREMachine V)

def gaussianPhaseMeasure (n d : ℕ) : Measure (Phase n d) :=
  let g := Measure.pi fun _ : Fin n => ProbabilityTheory.stdGaussian (V d)
  g.prod g

def singularEqualMassSurvivalProb (n d : ℕ) : ℝ :=
  (gaussianPhaseMeasure n d).real
    {z | ∃ f, IsNewtonianMotion (fun _ : Fin n => 1 / (n : ℝ)) (d := d) z (Icc 0 1) f}

def softenedEqualMassSurvivalProb (n d : ℕ) (r_min : ℝ) : ℝ :=
  (gaussianPhaseMeasure n d).real
    {z | ∃ f, IsSoftenedNewtonianMotion 1 (fun _ : Fin n => 1 / (n : ℝ)) r_min z (Icc 0 1) f}

private def newtonianPairAccel {n d : ℕ} (m : Fin n → ℝ) (q : Config n d) (i j : Fin n) :
    EuclideanSpace ℝ (Fin d) :=
  if i = j then 0
  else (m j / ‖q j - q i‖ ^ 3) • (q j - q i)

private def newtonianVectorField {n d : ℕ} (m : Fin n → ℝ) (z : Phase n d) : Phase n d :=
  (z.2, fun i => ∑ j : Fin n, newtonianPairAccel m z.1 i j)

private lemma norm_inv_cube_smul_sub_le {d : ℕ} {s : ℝ} (hs : 0 < s)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : s ≤ ‖x‖) (hy : s ≤ ‖y‖) :
    ‖(‖x‖ ^ 3)⁻¹ • x - (‖y‖ ^ 3)⁻¹ • y‖ ≤ (4 / s ^ 3) * ‖x - y‖ := by
  set ux := ‖x‖
  set uy := ‖y‖
  have hux : 0 < ux := lt_of_lt_of_le hs hx
  have huy : 0 < uy := lt_of_lt_of_le hs hy
  have hrew : (ux ^ 3)⁻¹ • x - (uy ^ 3)⁻¹ • y =
      (ux ^ 3)⁻¹ • (x - y) + ((ux ^ 3)⁻¹ - (uy ^ 3)⁻¹) • y := by
    simp only [smul_sub, sub_smul]
    abel
  rw [hrew]
  have h1 : ‖(ux ^ 3)⁻¹ • (x - y)‖ ≤ (1 / s ^ 3) * ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos hux 3)), ← one_div]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg (x - y))
    exact one_div_le_one_div_of_le (pow_pos hs 3) (pow_le_pow_left₀ hs.le hx 3)
  have hdiff_id : (ux ^ 3)⁻¹ - (uy ^ 3)⁻¹ =
      (uy - ux) * (ux ^ 2 + ux * uy + uy ^ 2) / (ux ^ 3 * uy ^ 3) := by
    field_simp [hux.ne', huy.ne']
    ring
  have hpoly_pos : 0 < ux ^ 2 + ux * uy + uy ^ 2 := by positivity
  have hden_pos : 0 < ux ^ 3 * uy ^ 3 := by positivity
  have hfrac_le : (ux ^ 2 + ux * uy + uy ^ 2) / (ux ^ 3 * uy ^ 2) ≤ 3 / s ^ 3 := by
    have hsplit : (ux ^ 2 + ux * uy + uy ^ 2) / (ux ^ 3 * uy ^ 2) =
        1 / (ux * uy ^ 2) + 1 / (ux ^ 2 * uy) + 1 / ux ^ 3 := by
      field_simp [hux.ne', huy.ne']
    rw [hsplit]
    have ha : 1 / (ux * uy ^ 2) ≤ 1 / s ^ 3 := by
      apply one_div_le_one_div_of_le (pow_pos hs 3)
      have huy2 : s ^ 2 ≤ uy ^ 2 := pow_le_pow_left₀ hs.le hy 2
      calc
        s ^ 3 = s * s ^ 2 := by ring
        _ ≤ ux * uy ^ 2 := mul_le_mul hx huy2 (pow_nonneg hs.le 2) hux.le
    have hb : 1 / (ux ^ 2 * uy) ≤ 1 / s ^ 3 := by
      apply one_div_le_one_div_of_le (pow_pos hs 3)
      have hux2 : s ^ 2 ≤ ux ^ 2 := pow_le_pow_left₀ hs.le hx 2
      calc
        s ^ 3 = s ^ 2 * s := by ring
        _ ≤ ux ^ 2 * uy := mul_le_mul hux2 hy hs.le (pow_nonneg hux.le 2)
    have hc : 1 / ux ^ 3 ≤ 1 / s ^ 3 :=
      one_div_le_one_div_of_le (pow_pos hs 3) (pow_le_pow_left₀ hs.le hx 3)
    calc
      1 / (ux * uy ^ 2) + 1 / (ux ^ 2 * uy) + 1 / ux ^ 3
        ≤ 1 / s ^ 3 + 1 / s ^ 3 + 1 / s ^ 3 := by linarith
      _ = 3 / s ^ 3 := by ring
  have h2 : ‖((ux ^ 3)⁻¹ - (uy ^ 3)⁻¹) • y‖ ≤ (3 / s ^ 3) * ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs, hdiff_id, abs_div, abs_mul, abs_of_pos hpoly_pos,
      abs_of_pos hden_pos, abs_sub_comm]
    change |ux - uy| * (ux ^ 2 + ux * uy + uy ^ 2) / (ux ^ 3 * uy ^ 3) * uy ≤
      (3 / s ^ 3) * ‖x - y‖
    calc
      |ux - uy| * (ux ^ 2 + ux * uy + uy ^ 2) / (ux ^ 3 * uy ^ 3) * uy
        ≤ ‖x - y‖ * (ux ^ 2 + ux * uy + uy ^ 2) / (ux ^ 3 * uy ^ 3) * uy := by
          apply mul_le_mul_of_nonneg_right _ huy.le
          apply div_le_div_of_nonneg_right _ hden_pos.le
          exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le x y) hpoly_pos.le
      _ = ((ux ^ 2 + ux * uy + uy ^ 2) / (ux ^ 3 * uy ^ 2)) * ‖x - y‖ := by
          field_simp [hux.ne', huy.ne']
      _ ≤ (3 / s ^ 3) * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right hfrac_le (norm_nonneg (x - y))
  calc
    ‖(ux ^ 3)⁻¹ • (x - y) + ((ux ^ 3)⁻¹ - (uy ^ 3)⁻¹) • y‖
      ≤ ‖(ux ^ 3)⁻¹ • (x - y)‖ + ‖((ux ^ 3)⁻¹ - (uy ^ 3)⁻¹) • y‖ := norm_add_le _ _
    _ ≤ (1 / s ^ 3) * ‖x - y‖ + (3 / s ^ 3) * ‖x - y‖ := add_le_add h1 h2
    _ = (4 / s ^ 3) * ‖x - y‖ := by ring

private lemma lipschitzOnWith_newtonianVectorField {n d : ℕ} {m : Fin n → ℝ} {s : ℝ}
    (hm : ∀ i, 0 < m i) (hs : 0 < s)
    (S : Set (Phase n d)) (hS : ∀ z ∈ S, ∀ i j : Fin n, i ≠ j → s ≤ ‖z.1 j - z.1 i‖) :
    LipschitzOnWith
      ⟨1 + (∑ j : Fin n, m j) * (8 / s ^ 3), by
        have hsum : 0 ≤ ∑ j : Fin n, m j := Finset.sum_nonneg fun j _ => (hm j).le
        positivity⟩
      (newtonianVectorField m) S := by
  set Kval : ℝ := 1 + (∑ j : Fin n, m j) * (8 / s ^ 3)
  have hsum_nonneg : 0 ≤ ∑ j : Fin n, m j := Finset.sum_nonneg fun j _ => (hm j).le
  have hK_nonneg : 0 ≤ Kval := by positivity
  refine LipschitzOnWith.of_dist_le_mul fun z hz w hw => ?_
  rw [dist_eq_norm, dist_eq_norm]
  change ‖(z.2 - w.2,
    (fun i => ∑ j : Fin n, newtonianPairAccel m z.1 i j) -
    (fun i => ∑ j : Fin n, newtonianPairAccel m w.1 i j))‖ ≤ Kval * ‖z - w‖
  rw [Prod.norm_def, max_le_iff]
  constructor
  · have h1 : ‖z.2 - w.2‖ ≤ ‖z - w‖ := norm_snd_le (z - w)
    have hK1 : 1 ≤ Kval := by
      dsimp only [Kval]
      have : 0 ≤ (∑ j : Fin n, m j) * (8 / s ^ 3) := by positivity
      linarith
    calc
      ‖z.2 - w.2‖ ≤ 1 * ‖z - w‖ := by simpa using h1
      _ ≤ Kval * ‖z - w‖ := mul_le_mul_of_nonneg_right hK1 (norm_nonneg (z - w))
  · refine (pi_norm_le_iff_of_nonneg (mul_nonneg hK_nonneg (norm_nonneg (z - w)))).mpr fun i => ?_
    change ‖(∑ j : Fin n, newtonianPairAccel m z.1 i j) -
        (∑ j : Fin n, newtonianPairAccel m w.1 i j)‖ ≤ Kval * ‖z - w‖
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ j : Fin n,
        ‖newtonianPairAccel m z.1 i j - newtonianPairAccel m w.1 i j‖ ≤
          m j * (8 / s ^ 3) * ‖z - w‖ := by
      intro j
      by_cases hij : i = j
      · unfold newtonianPairAccel
        rw [ite_eq_left hij, ite_eq_left hij, sub_self, norm_zero]
        have hmj := hm j
        positivity
      · unfold newtonianPairAccel
        rw [ite_eq_right hij, ite_eq_right hij]
        have hrew : (m j / ‖z.1 j - z.1 i‖ ^ 3) • (z.1 j - z.1 i) -
            (m j / ‖w.1 j - w.1 i‖ ^ 3) • (w.1 j - w.1 i) =
            m j • ((‖z.1 j - z.1 i‖ ^ 3)⁻¹ • (z.1 j - z.1 i) -
              (‖w.1 j - w.1 i‖ ^ 3)⁻¹ • (w.1 j - w.1 i)) := by
          simp only [div_eq_mul_inv, smul_sub, smul_smul]
        rw [hrew, norm_smul, Real.norm_eq_abs, abs_of_pos (hm j)]
        have hdiff_le : ‖(z.1 j - z.1 i) - (w.1 j - w.1 i)‖ ≤ 2 * ‖z - w‖ := by
          have hrw : (z.1 j - z.1 i) - (w.1 j - w.1 i) = (z.1 j - w.1 j) - (z.1 i - w.1 i) := by
            abel
          rw [hrw]
          have hj : ‖z.1 j - w.1 j‖ ≤ ‖z - w‖ :=
            (norm_le_pi_norm (z.1 - w.1) j).trans (norm_fst_le (z - w))
          have hi : ‖z.1 i - w.1 i‖ ≤ ‖z - w‖ :=
            (norm_le_pi_norm (z.1 - w.1) i).trans (norm_fst_le (z - w))
          calc
            ‖(z.1 j - w.1 j) - (z.1 i - w.1 i)‖
              ≤ ‖z.1 j - w.1 j‖ + ‖z.1 i - w.1 i‖ := norm_sub_le _ _
            _ ≤ ‖z - w‖ + ‖z - w‖ := add_le_add hj hi
            _ = 2 * ‖z - w‖ := by ring
        calc
          m j * ‖(‖z.1 j - z.1 i‖ ^ 3)⁻¹ • (z.1 j - z.1 i) -
              (‖w.1 j - w.1 i‖ ^ 3)⁻¹ • (w.1 j - w.1 i)‖
            ≤ m j * ((4 / s ^ 3) * ‖(z.1 j - z.1 i) - (w.1 j - w.1 i)‖) :=
              mul_le_mul_of_nonneg_left
                (norm_inv_cube_smul_sub_le hs (hS z hz i j hij) (hS w hw i j hij)) (hm j).le
          _ ≤ m j * ((4 / s ^ 3) * (2 * ‖z - w‖)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiff_le (by positivity)) (hm j).le
          _ = m j * (8 / s ^ 3) * ‖z - w‖ := by ring
    calc
      ‖∑ j : Fin n, (newtonianPairAccel m z.1 i j - newtonianPairAccel m w.1 i j)‖
        ≤ ∑ j : Fin n, ‖newtonianPairAccel m z.1 i j - newtonianPairAccel m w.1 i j‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j : Fin n, m j * (8 / s ^ 3) * ‖z - w‖ := Finset.sum_le_sum fun j _ => hterm j
      _ = (∑ j : Fin n, m j) * (8 / s ^ 3) * ‖z - w‖ := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
      _ ≤ Kval * ‖z - w‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg (z - w))
          dsimp only [Kval]
          linarith

private lemma dist_softened_newtonianVectorField_le {n d : ℕ} {m : Fin n → ℝ} {s r_min : ℝ}
    (hm : ∀ i, 0 < m i) (hs : 0 < s) (hr : 0 < r_min)
    {z : Phase n d} (hz : ∀ i j : Fin n, i ≠ j → s ≤ ‖z.1 j - z.1 i‖) :
    dist (softenedVectorField 1 m r_min z) (newtonianVectorField m z) ≤
      (∑ j : Fin n, m j) * (3 / (2 * s ^ 4)) * r_min ^ 2 := by
  have hsum_nonneg : 0 ≤ ∑ j : Fin n, m j := Finset.sum_nonneg fun j _ => (hm j).le
  have hC_nonneg : 0 ≤ (∑ j : Fin n, m j) * (3 / (2 * s ^ 4)) * r_min ^ 2 := by positivity
  rw [dist_eq_norm]
  change ‖(z.2 - z.2, softenedAccel 1 m r_min z.1 -
    fun i => ∑ j : Fin n, newtonianPairAccel m z.1 i j)‖ ≤ _
  rw [Prod.norm_def, sub_self, norm_zero, max_le_iff]
  refine ⟨hC_nonneg, (pi_norm_le_iff_of_nonneg hC_nonneg).mpr fun i => ?_⟩
  change ‖(∑ j : Fin n, softenedPairAccel 1 m r_min z.1 i j) -
      (∑ j : Fin n, newtonianPairAccel m z.1 i j)‖ ≤ _
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ j : Fin n,
      ‖softenedPairAccel 1 m r_min z.1 i j - newtonianPairAccel m z.1 i j‖ ≤
        m j * (3 / (2 * s ^ 4)) * r_min ^ 2 := by
    intro j
    by_cases hij : i = j
    · unfold softenedPairAccel newtonianPairAccel
      rw [ite_eq_left hij, ite_eq_left hij, sub_self, norm_zero]
      have hmj := hm j
      positivity
    · unfold softenedPairAccel newtonianPairAccel
      rw [ite_eq_right hij, ite_eq_right hij, one_mul]
      have hdist_symm : softenedDist r_min (z.1 i - z.1 j) = softenedDist r_min (z.1 j - z.1 i) := by
        unfold softenedDist
        rw [norm_sub_rev]
      have hrew : -((m j) / (softenedDist r_min (z.1 i - z.1 j)) ^ 3) • (z.1 i - z.1 j) -
          (m j / ‖z.1 j - z.1 i‖ ^ 3) • (z.1 j - z.1 i) =
          m j • (((softenedDist r_min (z.1 j - z.1 i)) ^ 3)⁻¹ • (z.1 j - z.1 i) -
            (‖z.1 j - z.1 i‖ ^ 3)⁻¹ • (z.1 j - z.1 i)) := by
        rw [hdist_symm, ← neg_sub (z.1 j) (z.1 i), smul_neg, neg_smul, neg_neg]
        simp only [div_eq_mul_inv, smul_sub, smul_smul]
      rw [hrew, norm_smul, Real.norm_eq_abs, abs_of_pos (hm j)]
      have hunit : ‖((softenedDist r_min (z.1 j - z.1 i)) ^ 3)⁻¹ • (z.1 j - z.1 i) -
          (‖z.1 j - z.1 i‖ ^ 3)⁻¹ • (z.1 j - z.1 i)‖ ≤ (3 / (2 * s ^ 4)) * r_min ^ 2 := by
        set x := z.1 j - z.1 i
        have hx : s ≤ ‖x‖ := hz i j hij
        set u := ‖x‖
        set v := softenedDist r_min x
        have hu : 0 < u := lt_of_lt_of_le hs hx
        have hv_sq : v ^ 2 = u ^ 2 + r_min ^ 2 := by
          unfold v softenedDist
          exact Real.sq_sqrt (by positivity)
        have hv_ge : u ≤ v := by
          unfold v softenedDist
          calc
            u = Real.sqrt (u ^ 2) := (Real.sqrt_sq hu.le).symm
            _ ≤ Real.sqrt (u ^ 2 + r_min ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith [sq_nonneg r_min])
        have hv : 0 < v := lt_of_lt_of_le hu hv_ge
        rw [← sub_smul, norm_smul, Real.norm_eq_abs]
        have hdiff_eq : (v ^ 3)⁻¹ - (u ^ 3)⁻¹ =
            -((v - u) * (u ^ 2 + u * v + v ^ 2) / (u ^ 3 * v ^ 3)) := by
          field_simp [hu.ne', hv.ne']
          ring
        have hvsub : v - u = r_min ^ 2 / (v + u) := by
          have hvu_pos : 0 < v + u := add_pos hv hu
          field_simp [hvu_pos.ne']
          nlinarith [hv_sq]
        have hvsub_le : v - u ≤ r_min ^ 2 / (2 * u) := by
          rw [hvsub]
          apply div_le_div_of_nonneg_left (sq_nonneg r_min) (by positivity)
          linarith
        have hpoly_le : (u ^ 2 + u * v + v ^ 2) / (u ^ 2 * v ^ 3) ≤ 3 / u ^ 3 := by
          have hsplit : (u ^ 2 + u * v + v ^ 2) / (u ^ 2 * v ^ 3) =
              1 / v ^ 3 + 1 / (u * v ^ 2) + 1 / (u ^ 2 * v) := by
            field_simp [hu.ne', hv.ne']
          rw [hsplit]
          have h1 : 1 / v ^ 3 ≤ 1 / u ^ 3 :=
            one_div_le_one_div_of_le (pow_pos hu 3) (pow_le_pow_left₀ hu.le hv_ge 3)
          have h2 : 1 / (u * v ^ 2) ≤ 1 / u ^ 3 := by
            apply one_div_le_one_div_of_le (pow_pos hu 3)
            have hv2 : u ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hu.le hv_ge 2
            calc
              u ^ 3 = u * u ^ 2 := by ring
              _ ≤ u * v ^ 2 := mul_le_mul_of_nonneg_left hv2 hu.le
          have h3 : 1 / (u ^ 2 * v) ≤ 1 / u ^ 3 := by
            apply one_div_le_one_div_of_le (pow_pos hu 3)
            calc
              u ^ 3 = u ^ 2 * u := by ring
              _ ≤ u ^ 2 * v := mul_le_mul_of_nonneg_left hv_ge (pow_nonneg hu.le 2)
          calc
            1 / v ^ 3 + 1 / (u * v ^ 2) + 1 / (u ^ 2 * v)
              ≤ 1 / u ^ 3 + 1 / u ^ 3 + 1 / u ^ 3 := by linarith
            _ = 3 / u ^ 3 := by ring
        have hvu_nonneg : 0 ≤ v - u := sub_nonneg.mpr hv_ge
        have hpoly_pos : 0 < u ^ 2 + u * v + v ^ 2 := by positivity
        have hden_pos : 0 < u ^ 3 * v ^ 3 := by positivity
        rw [hdiff_eq, abs_neg, abs_of_nonneg (by positivity)]
        calc
          (v - u) * (u ^ 2 + u * v + v ^ 2) / (u ^ 3 * v ^ 3) * u
            = (v - u) * ((u ^ 2 + u * v + v ^ 2) / (u ^ 2 * v ^ 3)) := by
                field_simp [hu.ne', hv.ne']
          _ ≤ (r_min ^ 2 / (2 * u)) * (3 / u ^ 3) := by
                apply mul_le_mul hvsub_le hpoly_le (by positivity) (by positivity)
          _ = (3 / (2 * u ^ 4)) * r_min ^ 2 := by
                field_simp [hu.ne']
          _ ≤ (3 / (2 * s ^ 4)) * r_min ^ 2 := by
                apply mul_le_mul_of_nonneg_right _ (sq_nonneg r_min)
                apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
                have hs4 : s ^ 4 ≤ u ^ 4 := pow_le_pow_left₀ hs.le hx 4
                linarith
      calc
        m j * ‖((softenedDist r_min (z.1 j - z.1 i)) ^ 3)⁻¹ • (z.1 j - z.1 i) -
            (‖z.1 j - z.1 i‖ ^ 3)⁻¹ • (z.1 j - z.1 i)‖
          ≤ m j * ((3 / (2 * s ^ 4)) * r_min ^ 2) :=
            mul_le_mul_of_nonneg_left hunit (hm j).le
        _ = m j * (3 / (2 * s ^ 4)) * r_min ^ 2 := by ring
  calc
    ‖∑ j : Fin n, (softenedPairAccel 1 m r_min z.1 i j - newtonianPairAccel m z.1 i j)‖
      ≤ ∑ j : Fin n, ‖softenedPairAccel 1 m r_min z.1 i j - newtonianPairAccel m z.1 i j‖ :=
        norm_sum_le _ _
    _ ≤ ∑ j : Fin n, m j * (3 / (2 * s ^ 4)) * r_min ^ 2 := Finset.sum_le_sum fun j _ => hterm j
    _ = (∑ j : Fin n, m j) * (3 / (2 * s ^ 4)) * r_min ^ 2 := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]

private lemma exists_min_pair_sep {n d : ℕ} (hn : 2 ≤ n)
    {f : ℝ → Phase n d} (hf_cont : ContinuousOn f (Icc (0 : ℝ) 1))
    (hinj : ∀ t ∈ Icc (0 : ℝ) 1, Function.Injective (f t).1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j : Fin n, i ≠ j →
      δ ≤ ‖(f t).1 j - (f t).1 i‖ := by
  let P : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 ≠ p.2
  have hPne : P.Nonempty := by
    refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩
    simp [P, Fin.ext_iff]
  have hpair : ∀ p ∈ P, ∃ δp : ℝ, 0 < δp ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      δp ≤ ‖(f t).1 p.2 - (f t).1 p.1‖ := by
    intro p hp
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    have hcont_p : ContinuousOn (fun t => ‖(f t).1 p.2 - (f t).1 p.1‖) (Icc (0 : ℝ) 1) := by
      have h1 : ContinuousOn (fun t => (f t).1 p.2) (Icc (0 : ℝ) 1) :=
        (continuous_apply p.2).comp_continuousOn (continuous_fst.comp_continuousOn hf_cont)
      have h2 : ContinuousOn (fun t => (f t).1 p.1) (Icc (0 : ℝ) 1) :=
        (continuous_apply p.1).comp_continuousOn (continuous_fst.comp_continuousOn hf_cont)
      exact (h1.sub h2).norm
    obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn
      ⟨(0 : ℝ), by norm_num, by norm_num⟩ hcont_p
    refine ⟨‖(f t₀).1 p.2 - (f t₀).1 p.1‖, ?_, fun t ht => hmin ht⟩
    exact norm_pos_iff.mpr (sub_ne_zero.mpr fun heq => hne ((hinj t₀ ht₀) heq).symm)
  choose δp hδp_pos hδp_le using fun p (hp : p ∈ P) => hpair p hp
  let δfn : Fin n × Fin n → ℝ := fun p => if hp : p ∈ P then δp p hp else 1
  refine ⟨P.inf' hPne δfn, ?_, ?_⟩
  · rw [Finset.lt_inf'_iff]
    intro p hp
    simp only [δfn, dite_eq_left hp]
    exact hδp_pos p hp
  · intro t ht i j hij
    have hp : (i, j) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
    have hle1 : P.inf' hPne δfn ≤ δfn (i, j) := Finset.inf'_le δfn hp
    have hle2 : δfn (i, j) = δp (i, j) hp := dite_eq_left hp
    exact hle1.trans (hle2 ▸ hδp_le (i, j) hp t ht)

private lemma softened_eq_newtonian_of_lt_two
    {n d : ℕ} (hn : ¬ 2 ≤ n) (m : Fin n → ℝ) (r_min : ℝ)
    (z₀ : Phase n d) (f f_r : ℝ → Phase n d)
    (hf0 : f 0 = z₀) (hf_cont : ContinuousOn f (Icc (0 : ℝ) 1))
    (hf_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (newtonianVectorField m (f t)) t)
    (hfr : IsSoftenedNewtonianMotion 1 m r_min z₀ Set.univ f_r) :
    ∀ t ∈ Icc (0 : ℝ) 1, ‖f_r t - f t‖ ≤ 0 := by
  have hsubsing : ∀ i j : Fin n, i = j := fun i j => Fin.ext (by omega)
  have hfield_eq : ∀ z : Phase n d, softenedVectorField 1 m r_min z = (z.2, 0) := by
    intro z
    refine Prod.ext rfl (funext fun i => ?_)
    change ∑ j : Fin n, softenedPairAccel 1 m r_min z.1 i j = 0
    have hzero : ∀ j : Fin n, softenedPairAccel 1 m r_min z.1 i j = 0 := by
      intro j
      unfold softenedPairAccel
      rw [ite_eq_left (hsubsing i j)]
    simp [hzero]
  have hnewt_eq : ∀ z : Phase n d, newtonianVectorField m z = (z.2, 0) := by
    intro z
    refine Prod.ext rfl (funext fun i => ?_)
    change ∑ j : Fin n, newtonianPairAccel m z.1 i j = 0
    have hzero : ∀ j : Fin n, newtonianPairAccel m z.1 i j = 0 := by
      intro j
      unfold newtonianPairAccel
      rw [ite_eq_left (hsubsing i j)]
    simp [hzero]
  have hlip : LipschitzWith 1 (fun z : Phase n d => (z.2, (0 : Config n d))) := by
    refine LipschitzWith.of_dist_le_mul fun z w => ?_
    rw [dist_eq_norm, dist_eq_norm]
    change ‖(z.2 - w.2, (0 : Config n d) - 0)‖ ≤ ((1 : ℝ≥0) : ℝ) * ‖z - w‖
    rw [Prod.norm_def, sub_self, norm_zero, max_eq_left (norm_nonneg _), NNReal.coe_one, one_mul]
    exact norm_snd_le (z - w)
  intro t ht
  have hdist0 := dist_le_of_trajectories_ODE
    (v := fun _ (z : Phase n d) => (z.2, (0 : Config n d))) (K := 1)
    (f := f_r) (g := f) (a := 0) (b := 1) (δ := 0)
    (fun _ => hlip)
    (fun s _ => (hfr.2 s trivial).continuousAt.continuousWithinAt)
    (fun s _ => by rw [← hfield_eq]; exact (hfr.2 s trivial).hasDerivWithinAt)
    hf_cont
    (fun s hs_mem => by
      rw [← hnewt_eq]
      exact (hf_deriv s ⟨hs_mem.1, hs_mem.2.le⟩).hasDerivWithinAt)
    (by rw [hfr.1, hf0, dist_self])
    t ht
  rwa [zero_mul, dist_eq_norm] at hdist0

theorem softened_converges_uniformly_to_newtonian_on_surviving
    {n d : ℕ} (m : Fin n → ℝ) (hm : ∀ i, 0 < m i)
    (z₀ : Phase n d) (f : ℝ → Phase n d)
    (hf : IsNewtonianMotion m z₀ (Icc 0 1) f) :
    ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (r_min : ℝ), 0 < r_min → r_min < r₀ →
        ∀ f_r : ℝ → Phase n d,
          IsSoftenedNewtonianMotion 1 m r_min z₀ Set.univ f_r →
            ∀ t ∈ Icc (0 : ℝ) 1, ‖f_r t - f t‖ < ε := by
  intro ε hε
  have hf_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (newtonianVectorField m (f t)) t := by
    intro t ht
    have hvf : newtonianVectorField m (f t) =
        ((f t).2, fun i => ∑ j : Fin n, m j • ((‖(f t).1 j - (f t).1 i‖ ^ 3)⁻¹ • ((f t).1 j - (f t).1 i))) := by
      refine Prod.ext rfl (funext fun i => ?_)
      dsimp only [newtonianVectorField]
      apply Finset.sum_congr rfl
      intro j _
      unfold newtonianPairAccel
      by_cases hij : i = j
      · subst hij
        simp
      · rw [ite_eq_right hij, smul_smul, div_eq_mul_inv]
    rw [hvf]
    exact (hf.2 t ht).2
  have hf_cont : ContinuousOn f (Icc (0 : ℝ) 1) :=
    fun t ht => (hf_deriv t ht).continuousAt.continuousWithinAt
  by_cases hn : 2 ≤ n
  · obtain ⟨δ, hδ_pos, hsep⟩ := exists_min_pair_sep hn hf_cont (fun t ht => (hf.2 t ht).1)
    set s : ℝ := δ / 2
    have hs : 0 < s := by positivity
    set ρ : ℝ := δ / 4
    have hρ : 0 < ρ := by positivity
    let S : ℝ → Set (Phase n d) := fun t => Metric.closedBall (f t) ρ
    have hS_sep : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ S t, ∀ i j : Fin n, i ≠ j →
        s ≤ ‖z.1 j - z.1 i‖ := by
      intro t ht z hz i j hij
      have hdist : ‖z - f t‖ ≤ ρ := by simpa [S, Metric.mem_closedBall, dist_eq_norm] using hz
      have hi : ‖z.1 i - (f t).1 i‖ ≤ ρ :=
        ((norm_le_pi_norm (z.1 - (f t).1) i).trans (norm_fst_le (z - f t))).trans hdist
      have hj : ‖z.1 j - (f t).1 j‖ ≤ ρ :=
        ((norm_le_pi_norm (z.1 - (f t).1) j).trans (norm_fst_le (z - f t))).trans hdist
      have htri : ‖(f t).1 j - (f t).1 i‖ ≤
          ‖z.1 j - z.1 i‖ + ‖z.1 j - (f t).1 j‖ + ‖z.1 i - (f t).1 i‖ := by
        have hrew : (f t).1 j - (f t).1 i =
            (z.1 j - z.1 i) - (z.1 j - (f t).1 j) + (z.1 i - (f t).1 i) := by abel
        rw [hrew]
        calc
          ‖(z.1 j - z.1 i) - (z.1 j - (f t).1 j) + (z.1 i - (f t).1 i)‖
            ≤ ‖(z.1 j - z.1 i) - (z.1 j - (f t).1 j)‖ + ‖z.1 i - (f t).1 i‖ := norm_add_le _ _
          _ ≤ (‖z.1 j - z.1 i‖ + ‖z.1 j - (f t).1 j‖) + ‖z.1 i - (f t).1 i‖ :=
            add_le_add (norm_sub_le _ _) le_rfl
      have hfg := hsep t ht i j hij
      dsimp only [s, ρ] at hi hj ⊢
      linarith
    have hsum_nonneg : 0 ≤ ∑ j : Fin n, m j := Finset.sum_nonneg fun j _ => (hm j).le
    set Kval : ℝ := 1 + (∑ j : Fin n, m j) * (8 / s ^ 3)
    have hK_pos : 0 < Kval := by
      dsimp only [Kval]
      have : 0 ≤ (∑ j : Fin n, m j) * (8 / s ^ 3) := by positivity
      linarith
    set K : ℝ≥0 := ⟨Kval, hK_pos.le⟩
    set C : ℝ := (∑ j : Fin n, m j) * (3 / (2 * s ^ 4))
    have hC_nonneg : 0 ≤ C := by positivity
    set η : ℝ := min ε ρ
    have hη : 0 < η := lt_min hε hρ
    set factor : ℝ := (Real.exp Kval - 1) / Kval
    have hfactor_pos : 0 < factor := by
      have hexp : 1 < Real.exp Kval := Real.one_lt_exp_iff.mpr hK_pos
      exact div_pos (sub_pos.mpr hexp) hK_pos
    set r₀ : ℝ := Real.sqrt (η / (2 * (C + 1) * factor))
    have hr₀ : 0 < r₀ := Real.sqrt_pos.mpr (by positivity)
    refine ⟨r₀, hr₀, fun r_min hr_pos hr_lt f_r hfr => ?_⟩
    have hfr_cont : ContinuousOn f_r (Icc (0 : ℝ) 1) :=
      fun t _ => (hfr.2 t trivial).continuousAt.continuousWithinAt
    have hK_coe : (K : ℝ) = Kval := rfl
    have hgron_lt : gronwallBound 0 (K : ℝ) (C * r_min ^ 2) 1 < η := by
      rw [hK_coe, gronwallBound_of_K_ne_0 hK_pos.ne']
      simp only [zero_mul, zero_add, mul_one]
      have hr2 : r_min ^ 2 < r₀ ^ 2 := by nlinarith
      have hr₀_sq : r₀ ^ 2 = η / (2 * (C + 1) * factor) := Real.sq_sqrt (by positivity)
      have hle1 : (C * r_min ^ 2) * factor ≤ (C + 1) * r₀ ^ 2 * factor := by
        have hC_lt : C * r_min ^ 2 ≤ (C + 1) * r₀ ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_right hC_lt hfactor_pos.le
      have hEq : (C + 1) * r₀ ^ 2 * factor = η / 2 := by
        rw [hr₀_sq]
        have hC1 : (C + 1 : ℝ) ≠ 0 := by linarith
        field_simp [hC1, hfactor_pos.ne']
      have hrew_f : C * r_min ^ 2 / Kval * (Real.exp Kval - 1) = (C * r_min ^ 2) * factor := by
        dsimp only [factor]
        ring
      rw [hrew_f]
      linarith
    have hstay : ∀ t ∈ Icc (0 : ℝ) 1, f_r t ∈ S t := by
      by_contra hnot
      push Not at hnot
      obtain ⟨t₁, ht₁, hfar⟩ := hnot
      have hfar_dist : ρ < dist (f_r t₁) (f t₁) := by
        simpa [S, Metric.mem_closedBall, not_le] using hfar
      let A : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | ρ ≤ dist (f_r t) (f t)}
      have hAne : A.Nonempty := ⟨t₁, ht₁, hfar_dist.le⟩
      have hAbdd : BddBelow A := ⟨0, fun t ht => ht.1.1⟩
      have hAclosed : IsClosed A := by
        have hcont_d : ContinuousOn (fun t => dist (f_r t) (f t)) (Icc (0 : ℝ) 1) := by
          have hnorm : ContinuousOn (fun t => ‖f_r t - f t‖) (Icc (0 : ℝ) 1) :=
            (hfr_cont.sub hf_cont).norm
          simpa only [dist_eq_norm] using hnorm
        have hcl : IsClosed ((Icc (0 : ℝ) 1) ∩ (fun t => dist (f_r t) (f t)) ⁻¹' Ici ρ) :=
          hcont_d.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
        exact hcl
      set t_star : ℝ := sInf A
      have ht_star_mem : t_star ∈ A := hAclosed.csInf_mem hAne hAbdd
      have ht_star_Icc : t_star ∈ Icc (0 : ℝ) 1 := ht_star_mem.1
      have ht_star_ge : ρ ≤ dist (f_r t_star) (f t_star) := ht_star_mem.2
      have hsub : Icc (0 : ℝ) t_star ⊆ Icc (0 : ℝ) 1 :=
        fun t ht => ⟨ht.1, ht.2.trans ht_star_Icc.2⟩
      have hbefore : ∀ t ∈ Ico (0 : ℝ) t_star, f_r t ∈ S t := by
        intro t ht
        have ht_Icc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le.trans ht_star_Icc.2⟩
        have ht_notA : t ∉ A := fun hmem => not_lt.mpr (csInf_le hAbdd hmem) ht.2
        have hlt : dist (f_r t) (f t) < ρ := by
          by_contra hge
          push Not at hge
          exact ht_notA ⟨ht_Icc, hge⟩
        simpa [S, Metric.mem_closedBall] using hlt.le
      have hdist_star := dist_le_of_approx_trajectories_ODE_of_mem
        (v := fun _ => newtonianVectorField m) (s := S) (K := K)
        (f := f_r) (g := f)
        (f' := fun t => softenedVectorField 1 m r_min (f_r t))
        (g' := fun t => newtonianVectorField m (f t))
        (a := 0) (b := t_star) (εf := C * r_min ^ 2) (εg := 0) (δ := 0)
        (fun t ht => lipschitzOnWith_newtonianVectorField hm hs (S t)
          (hS_sep t ⟨ht.1, ht.2.le.trans ht_star_Icc.2⟩))
        (hfr_cont.mono hsub)
        (fun t _ => (hfr.2 t trivial).hasDerivWithinAt)
        (fun t ht => dist_softened_newtonianVectorField_le hm hs hr_pos
          (hS_sep t ⟨ht.1, ht.2.le.trans ht_star_Icc.2⟩ (f_r t) (hbefore t ht)))
        hbefore
        (hf_cont.mono hsub)
        (fun t ht => (hf_deriv t ⟨ht.1, ht.2.le.trans ht_star_Icc.2⟩).hasDerivWithinAt)
        (fun t _ => by rw [dist_self])
        (fun t _ => by simp [S, Metric.mem_closedBall, hρ.le])
        (by rw [hfr.1, hf.1, dist_self])
        t_star ⟨ht_star_Icc.1, le_rfl⟩
      rw [add_zero, sub_zero] at hdist_star
      have hmono : gronwallBound 0 (K : ℝ) (C * r_min ^ 2) t_star ≤
          gronwallBound 0 (K : ℝ) (C * r_min ^ 2) 1 :=
        gronwallBound_mono (δ := 0) (K := (K : ℝ)) (ε := C * r_min ^ 2)
          le_rfl (by positivity) (hK_coe ▸ hK_pos.le) ht_star_Icc.2
      have hlt_ρ : dist (f_r t_star) (f t_star) < ρ :=
        lt_of_le_of_lt (hdist_star.trans hmono) (lt_of_lt_of_le hgron_lt (min_le_right _ _))
      linarith
    intro t ht
    have hdist_t := dist_le_of_approx_trajectories_ODE_of_mem
      (v := fun _ => newtonianVectorField m) (s := S) (K := K)
      (f := f_r) (g := f)
      (f' := fun s => softenedVectorField 1 m r_min (f_r s))
      (g' := fun s => newtonianVectorField m (f s))
      (a := 0) (b := 1) (εf := C * r_min ^ 2) (εg := 0) (δ := 0)
      (fun s hs_mem => lipschitzOnWith_newtonianVectorField hm hs (S s)
        (hS_sep s ⟨hs_mem.1, hs_mem.2.le⟩))
      hfr_cont
      (fun s _ => (hfr.2 s trivial).hasDerivWithinAt)
      (fun s hs_mem => dist_softened_newtonianVectorField_le hm hs hr_pos
        (hS_sep s ⟨hs_mem.1, hs_mem.2.le⟩ (f_r s) (hstay s ⟨hs_mem.1, hs_mem.2.le⟩)))
      (fun s hs_mem => hstay s ⟨hs_mem.1, hs_mem.2.le⟩)
      hf_cont
      (fun s hs_mem => (hf_deriv s ⟨hs_mem.1, hs_mem.2.le⟩).hasDerivWithinAt)
      (fun s _ => by rw [dist_self])
      (fun s _ => by simp [S, Metric.mem_closedBall, hρ.le])
      (by rw [hfr.1, hf.1, dist_self])
      t ht
    rw [add_zero, sub_zero, dist_eq_norm] at hdist_t
    have hmono : gronwallBound 0 (K : ℝ) (C * r_min ^ 2) t ≤
        gronwallBound 0 (K : ℝ) (C * r_min ^ 2) 1 :=
      gronwallBound_mono (δ := 0) (K := (K : ℝ)) (ε := C * r_min ^ 2)
        le_rfl (by positivity) (hK_coe ▸ hK_pos.le) ht.2
    exact lt_of_le_of_lt (hdist_t.trans hmono) (lt_of_lt_of_le hgron_lt (min_le_left _ _))
  · exact ⟨1, zero_lt_one, fun r_min _ _ f_r hfr t ht =>
      lt_of_le_of_lt (softened_eq_newtonian_of_lt_two hn m r_min z₀ f f_r hf.1 hf_cont hf_deriv hfr t ht) hε⟩

private lemma gaussianPhaseMeasure_eq_oai (n d : ℕ) :
    gaussianPhaseMeasure n d = OAI.MathematicalPhysics.NewtonianGravity.Four.gaussianLaunch n d :=
  rfl

private lemma gaussianPhaseMeasure_isProb (n d : ℕ) :
    IsProbabilityMeasure (gaussianPhaseMeasure n d) := by
  rw [gaussianPhaseMeasure_eq_oai]
  infer_instance

private lemma gaussianPhaseMeasure_ac_volume (n d : ℕ) :
    gaussianPhaseMeasure n d ≪ volume := by
  rw [gaussianPhaseMeasure_eq_oai]
  obtain ⟨f, hm, _, _, heq⟩ :=
    OAI.MathematicalPhysics.NewtonianGravity.Four.gaussianLaunch_density n d
  rw [heq]
  exact withDensity_absolutelyContinuous volume _

open Classical in
theorem newtonian_cutoff_cliff_sharp_threshold {n d : ℕ}
    (hn : 2 ≤ n) (hd : d = 2 ∨ d = 3) :
    (∀ r_min : ℝ, 0 < r_min →
      softenedEqualMassSurvivalProb n d r_min = 1 ∧
      IsComputableReal (softenedEqualMassSurvivalProb n d r_min)) ∧
    Filter.Tendsto (softenedEqualMassSurvivalProb n d) (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
    (n ≤ 5 →
      singularEqualMassSurvivalProb n d = 1 ∧
      IsComputableReal (singularEqualMassSurvivalProb n d) ∧
      Filter.Tendsto (softenedEqualMassSurvivalProb n d) (𝓝[>] (0 : ℝ))
        (𝓝 (singularEqualMassSurvivalProb n d))) ∧
    (6 ≤ n →
      0 < singularEqualMassSurvivalProb n d ∧
      singularEqualMassSurvivalProb n d < 1 ∧
      ¬ IsComputableReal (singularEqualMassSurvivalProb n d) ∧
      (∀ r_min : ℝ, 0 < r_min →
        singularEqualMassSurvivalProb n d < softenedEqualMassSurvivalProb n d r_min) ∧
      ¬ Filter.Tendsto (softenedEqualMassSurvivalProb n d) (𝓝[>] (0 : ℝ))
        (𝓝 (singularEqualMassSurvivalProb n d))) := by
  have : IsProbabilityMeasure (gaussianPhaseMeasure n d) := gaussianPhaseMeasure_isProb n d
  have hm_pos : ∀ _ : Fin n, (0 : ℝ) < 1 / (n : ℝ) := fun _ => by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    positivity
  have hsoft : ∀ r_min : ℝ, 0 < r_min →
      softenedEqualMassSurvivalProb n d r_min = 1 ∧
      IsComputableReal (softenedEqualMassSurvivalProb n d r_min) := by
    intro r_min hr
    have h1 : softenedEqualMassSurvivalProb n d r_min = 1 :=
      (softened_newtonian_unit_survival_prob_eq_one 1 r_min (fun _ : Fin n => 1 / (n : ℝ))
        zero_lt_one hr hm_pos (gaussianPhaseMeasure n d)).1
    refine ⟨h1, ?_⟩
    rw [h1]
    simpa using isComputableReal_of_rat 1 1 zero_lt_one
  have htend_one : Filter.Tendsto (softenedEqualMassSurvivalProb n d) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r_min hr
    exact (hsoft r_min hr).1.symm
  refine ⟨hsoft, htend_one, ?_, ?_⟩
  · intro hn5
    have hae_vol : ∀ᵐ z : Phase n d ∂volume,
        ∃ f, IsNewtonianMotion (fun _ : Fin n => 1 / (n : ℝ)) (d := d) z Set.univ f :=
      OAI.MathematicalPhysics.NewtonianMotion.almostEverywhereComplete hn hn5 hd
        (fun _ : Fin n => 1 / (n : ℝ)) hm_pos
    have hae_mu : ∀ᵐ z : Phase n d ∂(gaussianPhaseMeasure n d),
        ∃ f, IsNewtonianMotion (fun _ : Fin n => 1 / (n : ℝ)) (d := d) z (Icc 0 1) f :=
      (gaussianPhaseMeasure_ac_volume n d).ae_le
        (hae_vol.mono fun _ ⟨f, hf0, hfd⟩ => ⟨f, hf0, fun t _ => hfd t trivial⟩)
    have hmeas_one :
        gaussianPhaseMeasure n d
          {z | ∃ f, IsNewtonianMotion (fun _ : Fin n => 1 / (n : ℝ)) (d := d) z (Icc 0 1) f} = 1 := by
      have hcompl :
          gaussianPhaseMeasure n d
            ({z | ∃ f, IsNewtonianMotion (fun _ : Fin n => 1 / (n : ℝ)) (d := d) z (Icc 0 1) f}ᶜ) = 0 :=
        ae_iff.mp hae_mu
      have hle : (1 : ENNReal) ≤
          gaussianPhaseMeasure n d
            {z | ∃ f, IsNewtonianMotion (fun _ : Fin n => 1 / (n : ℝ)) (d := d) z (Icc 0 1) f} := by
        calc
          (1 : ENNReal) = gaussianPhaseMeasure n d Set.univ := measure_univ.symm
          _ = gaussianPhaseMeasure n d
                ({z | ∃ f, IsNewtonianMotion (fun _ : Fin n => 1 / (n : ℝ)) (d := d) z (Icc 0 1) f} ∪
                 {z | ∃ f, IsNewtonianMotion (fun _ : Fin n => 1 / (n : ℝ)) (d := d) z (Icc 0 1) f}ᶜ) := by
              rw [Set.union_compl_self]
          _ ≤ gaussianPhaseMeasure n d
                {z | ∃ f, IsNewtonianMotion (fun _ : Fin n => 1 / (n : ℝ)) (d := d) z (Icc 0 1) f} +
              gaussianPhaseMeasure n d
                ({z | ∃ f, IsNewtonianMotion (fun _ : Fin n => 1 / (n : ℝ)) (d := d) z (Icc 0 1) f}ᶜ) :=
              measure_union_le _ _
          _ = gaussianPhaseMeasure n d
                {z | ∃ f, IsNewtonianMotion (fun _ : Fin n => 1 / (n : ℝ)) (d := d) z (Icc 0 1) f} := by
              rw [hcompl, add_zero]
      exact le_antisymm (prob_le_one) hle
    have hsing_one : singularEqualMassSurvivalProb n d = 1 := by
      unfold singularEqualMassSurvivalProb Measure.real
      rw [hmeas_one, ENNReal.toReal_one]
    refine ⟨hsing_one, ?_, ?_⟩
    · rw [hsing_one]
      simpa using isComputableReal_of_rat 1 1 zero_lt_one
    · rw [hsing_one]
      exact htend_one
  · intro hn6
    have hi : 0 < n := by omega
    have hj : 0 < d := by rcases hd with rfl | rfl <;> omega
    obtain ⟨U, hU, hprob, _⟩ :=
      PhysProof.AlgorithmicInfo.NewtonianGravityHalting.newtonian_gravity_gaussian_halting_probability
        hn6 hd false ⟨0, hi⟩ ⟨0, hj⟩
    have huniv := toPrefixFreeREMachine_universal hU
    have hmain := PhysProof.AlgorithmicInfo.universal_prefix_halting_prob_uncomputable
      (toPrefixFreeREMachine U) huniv
    have heq : singularEqualMassSurvivalProb n d = (toPrefixFreeREMachine U).haltingProb := by
      simpa [singularEqualMassSurvivalProb, gaussianPhaseMeasure, toPrefixFreeREMachine,
        PrefixFreeREMachine.haltingProb, PrefixFreeREMachine.halts, PrefixMachine.halts] using hprob
    rw [heq]
    refine ⟨hmain.1, hmain.2.1, hmain.2.2, ?_, ?_⟩
    · intro r_min hr
      rw [(hsoft r_min hr).1]
      exact hmain.2.1
    · intro htend_sing
      have huniq := tendsto_nhds_unique htend_one htend_sing
      linarith [hmain.2.1]

assert_pure_kernel softened_converges_uniformly_to_newtonian_on_surviving
assert_pure_kernel newtonian_cutoff_cliff_sharp_threshold

end

end PhysProof.AlgorithmicInfo.NewtonianSurvivalUncomputability
