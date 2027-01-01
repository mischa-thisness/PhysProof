import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel

/-! Softened Newtonian Completeness — If G>0, m_i>0, r_min>0 in flat R^d (assumed Plummer force, not derived), each state has a unique global differentiable trajectory conserving softened energy and linear momentum. -/

namespace PhysProof.Physics.Gravity.SoftenedNewtonianCompleteness

open scoped RealInnerProductSpace NNReal Topology

noncomputable section

abbrev Config (n d : ℕ) := Fin n → EuclideanSpace ℝ (Fin d)

abbrev Phase (n d : ℕ) := Config n d × Config n d

def softenedDist {d : ℕ} (r_min : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (‖x‖ ^ 2 + r_min ^ 2)

def pairUnitForce {d : ℕ} (r_min : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  -((softenedDist r_min x) ^ 3)⁻¹ • x

def softenedPairAccel {n d : ℕ} (G : ℝ) (m : Fin n → ℝ) (r_min : ℝ)
    (q : Config n d) (i j : Fin n) : EuclideanSpace ℝ (Fin d) :=
  if i = j then 0
  else -((G * m j) / (softenedDist r_min (q i - q j)) ^ 3) • (q i - q j)

def softenedAccel {n d : ℕ} (G : ℝ) (m : Fin n → ℝ) (r_min : ℝ)
    (q : Config n d) (i : Fin n) : EuclideanSpace ℝ (Fin d) :=
  ∑ j : Fin n, softenedPairAccel G m r_min q i j

def softenedVectorField {n d : ℕ} (G : ℝ) (m : Fin n → ℝ) (r_min : ℝ)
    (z : Phase n d) : Phase n d :=
  (z.2, softenedAccel G m r_min z.1)

def softenedKineticEnergy {n d : ℕ} (m : Fin n → ℝ) (z : Phase n d) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n, m i * ‖z.2 i‖ ^ 2

def softenedPotentialEnergy {n d : ℕ} (G : ℝ) (m : Fin n → ℝ) (r_min : ℝ)
    (z : Phase n d) : ℝ :=
  -(1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
    if i = j then 0 else G * m i * m j / softenedDist r_min (z.1 i - z.1 j)

def softenedTotalEnergy {n d : ℕ} (G : ℝ) (m : Fin n → ℝ) (r_min : ℝ)
    (z : Phase n d) : ℝ :=
  softenedKineticEnergy m z + softenedPotentialEnergy G m r_min z

def totalMomentum {n d : ℕ} (m : Fin n → ℝ) (z : Phase n d) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ i : Fin n, m i • z.2 i

def IsSoftenedNewtonianMotion {n d : ℕ} (G : ℝ) (m : Fin n → ℝ) (r_min : ℝ)
    (z₀ : Phase n d) (I : Set ℝ) (f : ℝ → Phase n d) : Prop :=
  f 0 = z₀ ∧ ∀ t ∈ I, HasDerivAt f (softenedVectorField G m r_min (f t)) t

private lemma softenedDist_ge_rmin {d : ℕ} {r_min : ℝ} (hr : 0 < r_min)
    (x : EuclideanSpace ℝ (Fin d)) : r_min ≤ softenedDist r_min x := by
  unfold softenedDist
  calc
    r_min = Real.sqrt (r_min ^ 2) := (Real.sqrt_sq hr.le).symm
    _ ≤ Real.sqrt (‖x‖ ^ 2 + r_min ^ 2) := by
      apply Real.sqrt_le_sqrt
      nlinarith [sq_nonneg ‖x‖]

private lemma softenedDist_pos {d : ℕ} {r_min : ℝ} (hr : 0 < r_min)
    (x : EuclideanSpace ℝ (Fin d)) : 0 < softenedDist r_min x :=
  lt_of_lt_of_le hr (softenedDist_ge_rmin hr x)

private lemma norm_le_softenedDist {d : ℕ} (r_min : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ‖x‖ ≤ softenedDist r_min x := by
  unfold softenedDist
  calc
    ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
    _ ≤ Real.sqrt (‖x‖ ^ 2 + r_min ^ 2) := by
      apply Real.sqrt_le_sqrt
      nlinarith [sq_nonneg r_min]

private lemma softenedDist_sq {d : ℕ} (r_min : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (softenedDist r_min x) ^ 2 = ‖x‖ ^ 2 + r_min ^ 2 := by
  unfold softenedDist
  exact Real.sq_sqrt (by positivity)

private lemma softenedDist_sub_comm {d : ℕ} (r_min : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    softenedDist r_min (x - y) = softenedDist r_min (y - x) := by
  unfold softenedDist
  rw [norm_sub_rev]

private lemma abs_softenedDist_sub_le {d : ℕ} {r_min : ℝ} (hr : 0 < r_min)
    (x y : EuclideanSpace ℝ (Fin d)) :
    |softenedDist r_min x - softenedDist r_min y| ≤ ‖x - y‖ := by
  set sx := softenedDist r_min x
  set sy := softenedDist r_min y
  have hsx : 0 < sx := softenedDist_pos hr x
  have hsy : 0 < sy := softenedDist_pos hr y
  have hsum_pos : 0 < sx + sy := add_pos hsx hsy
  have hdiff_sq : (sx - sy) * (sx + sy) = (‖x‖ - ‖y‖) * (‖x‖ + ‖y‖) := by
    have hx2 : sx ^ 2 = ‖x‖ ^ 2 + r_min ^ 2 := softenedDist_sq r_min x
    have hy2 : sy ^ 2 = ‖y‖ ^ 2 + r_min ^ 2 := softenedDist_sq r_min y
    nlinarith
  have habs_eq : |sx - sy| * (sx + sy) = |‖x‖ - ‖y‖| * (‖x‖ + ‖y‖) := by
    have h1 := congrArg abs hdiff_sq
    rw [abs_mul, abs_mul, abs_of_pos hsum_pos,
      abs_of_nonneg (add_nonneg (norm_nonneg x) (norm_nonneg y))] at h1
    exact h1
  have hle : |sx - sy| * (sx + sy) ≤ ‖x - y‖ * (sx + sy) := by
    rw [habs_eq]
    exact mul_le_mul (abs_norm_sub_norm_le x y)
      (add_le_add (norm_le_softenedDist r_min x) (norm_le_softenedDist r_min y))
      (add_nonneg (norm_nonneg x) (norm_nonneg y)) (norm_nonneg (x - y))
  exact le_of_mul_le_mul_right hle hsum_pos

private lemma norm_pairUnitForce_le {d : ℕ} {r_min : ℝ} (hr : 0 < r_min)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖pairUnitForce r_min x‖ ≤ 1 / r_min ^ 2 := by
  unfold pairUnitForce
  set sx := softenedDist r_min x
  have hsx : 0 < sx := softenedDist_pos hr x
  have hge : r_min ≤ sx := softenedDist_ge_rmin hr x
  have hnx : ‖x‖ ≤ sx := norm_le_softenedDist r_min x
  rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr (pow_pos hsx 3))]
  calc
    (sx ^ 3)⁻¹ * ‖x‖ ≤ (sx ^ 3)⁻¹ * sx := by
      gcongr
    _ = 1 / sx ^ 2 := by
      field_simp [hsx.ne']
    _ ≤ 1 / r_min ^ 2 := by
      apply one_div_le_one_div_of_le (pow_pos hr 2)
      nlinarith

private lemma norm_pairUnitForce_sub_le {d : ℕ} {r_min : ℝ} (hr : 0 < r_min)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ‖pairUnitForce r_min x - pairUnitForce r_min y‖ ≤ (4 / r_min ^ 3) * ‖x - y‖ := by
  set sx := softenedDist r_min x
  set sy := softenedDist r_min y
  have hsx : 0 < sx := softenedDist_pos hr x
  have hsy : 0 < sy := softenedDist_pos hr y
  have hgx : r_min ≤ sx := softenedDist_ge_rmin hr x
  have hgy : r_min ≤ sy := softenedDist_ge_rmin hr y
  have hny : ‖y‖ ≤ sy := norm_le_softenedDist r_min y
  have hrew : pairUnitForce r_min x - pairUnitForce r_min y =
      -(((sx ^ 3)⁻¹ • (x - y)) + (((sx ^ 3)⁻¹ - (sy ^ 3)⁻¹) • y)) := by
    unfold pairUnitForce
    simp only [neg_smul, smul_sub, sub_smul, neg_add_rev]
    abel
  rw [hrew, norm_neg]
  have h1 : ‖(sx ^ 3)⁻¹ • (x - y)‖ ≤ (1 / r_min ^ 3) * ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos hsx 3)), ← one_div]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg (x - y))
    apply one_div_le_one_div_of_le (pow_pos hr 3)
    exact pow_le_pow_left₀ hr.le hgx 3
  have hdiff_id : (sx ^ 3)⁻¹ - (sy ^ 3)⁻¹ =
      (sy - sx) * (sx ^ 2 + sx * sy + sy ^ 2) / (sx ^ 3 * sy ^ 3) := by
    field_simp [hsx.ne', hsy.ne']
    ring
  have hpoly_pos : 0 < sx ^ 2 + sx * sy + sy ^ 2 := by positivity
  have hden_pos : 0 < sx ^ 3 * sy ^ 3 := by positivity
  have hfrac_le : (sx ^ 2 + sx * sy + sy ^ 2) / (sx ^ 3 * sy ^ 2) ≤ 3 / r_min ^ 3 := by
    have hsplit : (sx ^ 2 + sx * sy + sy ^ 2) / (sx ^ 3 * sy ^ 2) =
        1 / (sx * sy ^ 2) + 1 / (sx ^ 2 * sy) + 1 / sx ^ 3 := by
      field_simp [hsx.ne', hsy.ne']
    rw [hsplit]
    have ha : 1 / (sx * sy ^ 2) ≤ 1 / r_min ^ 3 := by
      apply one_div_le_one_div_of_le (pow_pos hr 3)
      have hsy2 : r_min ^ 2 ≤ sy ^ 2 := pow_le_pow_left₀ hr.le hgy 2
      calc
        r_min ^ 3 = r_min * r_min ^ 2 := by ring
        _ ≤ sx * sy ^ 2 := mul_le_mul hgx hsy2 (pow_nonneg hr.le 2) hsx.le
    have hb : 1 / (sx ^ 2 * sy) ≤ 1 / r_min ^ 3 := by
      apply one_div_le_one_div_of_le (pow_pos hr 3)
      have hsx2 : r_min ^ 2 ≤ sx ^ 2 := pow_le_pow_left₀ hr.le hgx 2
      calc
        r_min ^ 3 = r_min ^ 2 * r_min := by ring
        _ ≤ sx ^ 2 * sy := mul_le_mul hsx2 hgy hr.le (pow_nonneg hsx.le 2)
    have hc : 1 / sx ^ 3 ≤ 1 / r_min ^ 3 := by
      apply one_div_le_one_div_of_le (pow_pos hr 3)
      exact pow_le_pow_left₀ hr.le hgx 3
    calc
      1 / (sx * sy ^ 2) + 1 / (sx ^ 2 * sy) + 1 / sx ^ 3
        ≤ 1 / r_min ^ 3 + 1 / r_min ^ 3 + 1 / r_min ^ 3 := by linarith
      _ = 3 / r_min ^ 3 := by ring
  have h2 : ‖((sx ^ 3)⁻¹ - (sy ^ 3)⁻¹) • y‖ ≤ (3 / r_min ^ 3) * ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs, hdiff_id, abs_div, abs_mul, abs_of_pos hpoly_pos,
      abs_of_pos hden_pos, abs_sub_comm]
    calc
      |sx - sy| * (sx ^ 2 + sx * sy + sy ^ 2) / (sx ^ 3 * sy ^ 3) * ‖y‖
        ≤ ‖x - y‖ * (sx ^ 2 + sx * sy + sy ^ 2) / (sx ^ 3 * sy ^ 3) * sy := by
          apply mul_le_mul _ hny (norm_nonneg y) (by positivity)
          apply div_le_div_of_nonneg_right _ hden_pos.le
          exact mul_le_mul_of_nonneg_right (abs_softenedDist_sub_le hr x y) hpoly_pos.le
      _ = ((sx ^ 2 + sx * sy + sy ^ 2) / (sx ^ 3 * sy ^ 2)) * ‖x - y‖ := by
          field_simp [hsx.ne', hsy.ne']
      _ ≤ (3 / r_min ^ 3) * ‖x - y‖ := by
          exact mul_le_mul_of_nonneg_right hfrac_le (norm_nonneg (x - y))
  calc
    ‖(sx ^ 3)⁻¹ • (x - y) + ((sx ^ 3)⁻¹ - (sy ^ 3)⁻¹) • y‖
      ≤ ‖(sx ^ 3)⁻¹ • (x - y)‖ + ‖((sx ^ 3)⁻¹ - (sy ^ 3)⁻¹) • y‖ := norm_add_le _ _
    _ ≤ (1 / r_min ^ 3) * ‖x - y‖ + (3 / r_min ^ 3) * ‖x - y‖ := add_le_add h1 h2
    _ = (4 / r_min ^ 3) * ‖x - y‖ := by ring

private lemma softenedPairAccel_eq_smul_pairUnitForce {n d : ℕ}
    (G : ℝ) (m : Fin n → ℝ) (r_min : ℝ) (q : Config n d) {i j : Fin n} (hij : i ≠ j) :
    softenedPairAccel G m r_min q i j = (G * m j) • pairUnitForce r_min (q i - q j) := by
  unfold softenedPairAccel pairUnitForce
  rw [ite_eq_right hij, smul_smul, div_eq_mul_inv, mul_neg]

private lemma norm_softenedAccel_le {n d : ℕ} {G r_min : ℝ} {m : Fin n → ℝ}
    (hG : 0 < G) (hr : 0 < r_min) (hm : ∀ i, 0 < m i)
    (q : Config n d) (i : Fin n) :
    ‖softenedAccel G m r_min q i‖ ≤ ∑ j : Fin n, G * m j / r_min ^ 2 := by
  unfold softenedAccel
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro j _
  by_cases hij : i = j
  · unfold softenedPairAccel
    rw [ite_eq_left hij, norm_zero]
    have hmj : 0 < m j := hm j
    positivity
  · rw [softenedPairAccel_eq_smul_pairUnitForce G m r_min q hij, norm_smul,
      Real.norm_eq_abs, abs_of_pos (mul_pos hG (hm j))]
    calc
      G * m j * ‖pairUnitForce r_min (q i - q j)‖
        ≤ G * m j * (1 / r_min ^ 2) := by
          exact mul_le_mul_of_nonneg_left (norm_pairUnitForce_le hr _) (mul_pos hG (hm j)).le
      _ = G * m j / r_min ^ 2 := by ring

private lemma norm_softenedVectorField_le {n d : ℕ} {G r_min : ℝ} {m : Fin n → ℝ}
    (hG : 0 < G) (hr : 0 < r_min) (hm : ∀ i, 0 < m i)
    (z : Phase n d) :
    ‖softenedVectorField G m r_min z‖ ≤ ‖z‖ + ∑ j : Fin n, G * m j / r_min ^ 2 := by
  have hsum_nonneg : 0 ≤ ∑ j : Fin n, G * m j / r_min ^ 2 :=
    Finset.sum_nonneg fun j _ => div_nonneg (mul_pos hG (hm j)).le (sq_nonneg r_min)
  rw [softenedVectorField, Prod.norm_def, max_le_iff]
  constructor
  · exact (norm_snd_le z).trans (le_add_of_nonneg_right hsum_nonneg)
  · have ha : ‖softenedAccel G m r_min z.1‖ ≤ ∑ j : Fin n, G * m j / r_min ^ 2 :=
      (pi_norm_le_iff_of_nonneg hsum_nonneg).mpr (norm_softenedAccel_le hG hr hm z.1)
    exact ha.trans (le_add_of_nonneg_left (norm_nonneg z))

theorem lipschitzWith_softenedVectorField {n d : ℕ} {G r_min : ℝ} {m : Fin n → ℝ}
    (hG : 0 < G) (hr : 0 < r_min) (hm : ∀ i, 0 < m i) :
    ∃ K : ℝ≥0, LipschitzWith K (softenedVectorField G m r_min (d := d)) := by
  set Kval : ℝ := 1 + (∑ j : Fin n, G * m j) * (8 / r_min ^ 3)
  have hsum_nonneg : 0 ≤ ∑ j : Fin n, G * m j :=
    Finset.sum_nonneg fun j _ => (mul_pos hG (hm j)).le
  have hK_nonneg : 0 ≤ Kval := by positivity
  refine ⟨⟨Kval, hK_nonneg⟩, LipschitzWith.of_dist_le_mul fun z w => ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  change ‖(z.2 - w.2, softenedAccel G m r_min z.1 - softenedAccel G m r_min w.1)‖ ≤
    Kval * ‖z - w‖
  rw [Prod.norm_def, max_le_iff]
  constructor
  · have h1 : ‖z.2 - w.2‖ ≤ ‖z - w‖ := norm_snd_le (z - w)
    have hK1 : 1 ≤ Kval := by
      dsimp only [Kval]
      have : 0 ≤ (∑ j : Fin n, G * m j) * (8 / r_min ^ 3) := by positivity
      linarith
    calc
      ‖z.2 - w.2‖ ≤ 1 * ‖z - w‖ := by simpa using h1
      _ ≤ Kval * ‖z - w‖ := mul_le_mul_of_nonneg_right hK1 (norm_nonneg (z - w))
  · refine (pi_norm_le_iff_of_nonneg (mul_nonneg hK_nonneg (norm_nonneg (z - w)))).mpr fun i => ?_
    change ‖softenedAccel G m r_min z.1 i - softenedAccel G m r_min w.1 i‖ ≤ Kval * ‖z - w‖
    unfold softenedAccel
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ j : Fin n,
        ‖softenedPairAccel G m r_min z.1 i j - softenedPairAccel G m r_min w.1 i j‖ ≤
          (G * m j) * (8 / r_min ^ 3) * ‖z - w‖ := by
      intro j
      by_cases hij : i = j
      · unfold softenedPairAccel
        rw [ite_eq_left hij, ite_eq_left hij, sub_self, norm_zero]
        have hmj : 0 < m j := hm j
        positivity
      · rw [softenedPairAccel_eq_smul_pairUnitForce G m r_min z.1 hij,
          softenedPairAccel_eq_smul_pairUnitForce G m r_min w.1 hij,
          ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hG (hm j))]
        have hdiff_le : ‖(z.1 i - z.1 j) - (w.1 i - w.1 j)‖ ≤ 2 * ‖z - w‖ := by
          have hrew : (z.1 i - z.1 j) - (w.1 i - w.1 j) = (z.1 i - w.1 i) - (z.1 j - w.1 j) := by
            abel
          rw [hrew]
          have hi : ‖z.1 i - w.1 i‖ ≤ ‖z - w‖ :=
            (norm_le_pi_norm (z.1 - w.1) i).trans (norm_fst_le (z - w))
          have hj : ‖z.1 j - w.1 j‖ ≤ ‖z - w‖ :=
            (norm_le_pi_norm (z.1 - w.1) j).trans (norm_fst_le (z - w))
          calc
            ‖(z.1 i - w.1 i) - (z.1 j - w.1 j)‖
              ≤ ‖z.1 i - w.1 i‖ + ‖z.1 j - w.1 j‖ := norm_sub_le _ _
            _ ≤ ‖z - w‖ + ‖z - w‖ := add_le_add hi hj
            _ = 2 * ‖z - w‖ := by ring
        calc
          G * m j * ‖pairUnitForce r_min (z.1 i - z.1 j) - pairUnitForce r_min (w.1 i - w.1 j)‖
            ≤ G * m j * ((4 / r_min ^ 3) * ‖(z.1 i - z.1 j) - (w.1 i - w.1 j)‖) := by
              exact mul_le_mul_of_nonneg_left (norm_pairUnitForce_sub_le hr _ _)
                (mul_pos hG (hm j)).le
          _ ≤ G * m j * ((4 / r_min ^ 3) * (2 * ‖z - w‖)) := by
              apply mul_le_mul_of_nonneg_left _ (mul_pos hG (hm j)).le
              exact mul_le_mul_of_nonneg_left hdiff_le (by positivity)
          _ = G * m j * (8 / r_min ^ 3) * ‖z - w‖ := by ring
    calc
      ‖∑ j : Fin n,
          (softenedPairAccel G m r_min z.1 i j - softenedPairAccel G m r_min w.1 i j)‖
        ≤ ∑ j : Fin n,
            ‖softenedPairAccel G m r_min z.1 i j - softenedPairAccel G m r_min w.1 i j‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j : Fin n, (G * m j) * (8 / r_min ^ 3) * ‖z - w‖ :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = (∑ j : Fin n, G * m j) * (8 / r_min ^ 3) * ‖z - w‖ := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
      _ ≤ Kval * ‖z - w‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg (z - w))
          dsimp only [Kval]
          linarith

private lemma exists_local_ode_step
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {V : E → E} {K : ℝ≥0} {M : ℝ}
    (hK : LipschitzWith K V) (hM : 0 ≤ M) (hgrow : ∀ z : E, ‖V z‖ ≤ ‖z‖ + M)
    (t₀ : ℝ) (z₀ : E) :
    ∃ α : ℝ → E, α t₀ = z₀ ∧
      ∀ t ∈ Set.Ioo (t₀ - 1 / 2) (t₀ + 1 / 2), HasDerivAt α (V (α t)) t := by
  set aVal : ℝ := ‖z₀‖ + M + 1
  have ha_nonneg : 0 ≤ aVal := by positivity
  set a : ℝ≥0 := ⟨aVal, ha_nonneg⟩
  set L : ℝ≥0 := ⟨2 * aVal, by positivity⟩
  have ht₀ : t₀ ∈ Set.Icc (t₀ - 1 / 2) (t₀ + 1 / 2) := ⟨by linarith, by linarith⟩
  have hpl : IsPicardLindelof (fun _ => V) (⟨t₀, ht₀⟩ : Set.Icc (t₀ - 1 / 2) (t₀ + 1 / 2))
      z₀ a 0 L K := by
    apply IsPicardLindelof.of_time_independent
    · intro z hz
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      have hzn : ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_le_norm_sub_add z z₀
      have hza : ‖z - z₀‖ ≤ aVal := hz
      have hVz := hgrow z
      change ‖V z‖ ≤ 2 * aVal
      dsimp only [aVal] at hza ⊢
      linarith
    · exact hK.lipschitzOnWith
    · change (2 * aVal) * max ((t₀ + 1 / 2) - t₀) (t₀ - (t₀ - 1 / 2)) ≤ aVal - 0
      have hmax : max ((t₀ + 1 / 2) - t₀) (t₀ - (t₀ - 1 / 2)) = 1 / 2 := by
        have h1 : (t₀ + 1 / 2) - t₀ = 1 / 2 := by ring
        have h2 : t₀ - (t₀ - 1 / 2) = 1 / 2 := by ring
        rw [h1, h2, max_self]
      rw [hmax]
      linarith
  obtain ⟨α, hα0, hαd⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨α, hα0, fun t ht => ?_⟩
  exact (hαd t (Set.Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

private lemma exists_ode_solution_Ioo_nat
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {V : E → E} {K : ℝ≥0} {M : ℝ}
    (hK : LipschitzWith K V) (hM : 0 ≤ M) (hgrow : ∀ z : E, ‖V z‖ ≤ ‖z‖ + M)
    (z₀ : E) :
    ∀ N : ℕ, ∃ α : ℝ → E, α 0 = z₀ ∧
      ∀ t ∈ Set.Ioo (-((N : ℝ) / 4 + 1 / 2)) ((N : ℝ) / 4 + 1 / 2),
        HasDerivAt α (V (α t)) t := by
  intro N
  induction N with
  | zero =>
    simpa using exists_local_ode_step hK hM hgrow 0 z₀
  | succ N ih =>
    obtain ⟨α, hα0, hαd⟩ := ih
    set R : ℝ := (N : ℝ) / 4 + 1 / 2 with hR_def
    have hR : (1 / 2 : ℝ) ≤ R := by
      have hN0 : (0 : ℝ) ≤ (N : ℝ) / 4 := by positivity
      linarith [hR_def]
    set tR : ℝ := R - 1 / 4 with htR_def
    set tL : ℝ := -R + 1 / 4 with htL_def
    obtain ⟨βR, hβR0, hβRd⟩ := exists_local_ode_step hK hM hgrow tR (α tR)
    obtain ⟨βL, hβL0, hβLd⟩ := exists_local_ode_step hK hM hgrow tL (α tL)
    have hR_eq : Set.EqOn α βR (Set.Ioo (max (-R) (R - 3 / 4)) R) := by
      apply ODE_solution_unique_of_mem_Ioo (v := fun _ => V) (s := fun _ => Set.univ) (K := K)
        (t₀ := tR)
      · intro _ _
        exact hK.lipschitzOnWith
      · constructor
        · exact max_lt (by linarith [htR_def, hR]) (by linarith [htR_def])
        · linarith [htR_def]
      · intro t ht
        exact ⟨hαd t ⟨lt_of_le_of_lt (le_max_left _ _) ht.1, ht.2⟩, trivial⟩
      · intro t ht
        refine ⟨hβRd t ⟨?_, ?_⟩, trivial⟩
        · have : R - 3 / 4 < t := lt_of_le_of_lt (le_max_right _ _) ht.1
          linarith [htR_def]
        · linarith [htR_def, ht.2]
      · exact hβR0.symm
    have hL_eq : Set.EqOn α βL (Set.Ioo (-R) (min R (-R + 3 / 4))) := by
      apply ODE_solution_unique_of_mem_Ioo (v := fun _ => V) (s := fun _ => Set.univ) (K := K)
        (t₀ := tL)
      · intro _ _
        exact hK.lipschitzOnWith
      · constructor
        · linarith [htL_def]
        · exact lt_min (by linarith [htL_def, hR]) (by linarith [htL_def])
      · intro t ht
        exact ⟨hαd t ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩, trivial⟩
      · intro t ht
        refine ⟨hβLd t ⟨?_, ?_⟩, trivial⟩
        · linarith [htL_def, ht.1]
        · have : t < -R + 3 / 4 := lt_of_lt_of_le ht.2 (min_le_right _ _)
          linarith [htL_def]
      · exact hβL0.symm
    let γ : ℝ → E := fun s => if s ≤ tL then βL s else if s < tR then α s else βR s
    refine ⟨γ, ?_, ?_⟩
    · dsimp only [γ]
      have h0L : ¬ (0 : ℝ) ≤ tL := by linarith [htL_def, hR]
      have h0R : (0 : ℝ) < tR := by linarith [htR_def, hR]
      rw [ite_eq_right h0L, ite_eq_left h0R]
      exact hα0
    · intro t ht
      have hR_succ : ((N + 1 : ℕ) : ℝ) / 4 + 1 / 2 = R + 1 / 4 := by
        push_cast
        linarith [hR_def]
      rw [hR_succ] at ht
      by_cases htM : tL < t ∧ t < tR
      · have heq : γ =ᶠ[𝓝 t] α := by
          filter_upwards [isOpen_Ioo.mem_nhds htM] with s hs
          dsimp only [γ]
          rw [ite_eq_right (not_le.mpr hs.1), ite_eq_left hs.2]
        have hd := hαd t ⟨by linarith [htL_def, htM.1], by linarith [htR_def, htM.2]⟩
        rw [heq.eq_of_nhds]
        exact hd.congr_of_eventuallyEq heq
      · rcases le_or_gt t tL with htL | htLgt
        · have htU : t ∈ Set.Ioo (-(R + 1 / 4)) (min tR (-R + 3 / 4)) :=
            ⟨ht.1, lt_min (by linarith [htL_def, htR_def, hR, htL])
              (by linarith [htL_def, htL])⟩
          have heq : γ =ᶠ[𝓝 t] βL := by
            filter_upwards [isOpen_Ioo.mem_nhds htU] with s hs
            dsimp only [γ]
            by_cases hsL : s ≤ tL
            · rw [ite_eq_left hsL]
            · have hsR : s < tR := lt_of_lt_of_le hs.2 (min_le_left _ _)
              rw [ite_eq_right hsL, ite_eq_left hsR]
              have hsO : s ∈ Set.Ioo (-R) (min R (-R + 3 / 4)) :=
                ⟨by linarith [htL_def, not_le.mp hsL],
                  lt_min (by linarith [htR_def, hsR])
                    (lt_of_lt_of_le hs.2 (min_le_right _ _))⟩
              exact hL_eq hsO
          have hd := hβLd t ⟨by linarith [htL_def, ht.1], by linarith [htL_def, htL]⟩
          rw [heq.eq_of_nhds]
          exact hd.congr_of_eventuallyEq heq
        · have htR : tR ≤ t := not_lt.mp fun hlt => htM ⟨htLgt, hlt⟩
          have htU : t ∈ Set.Ioo (max tL (R - 3 / 4)) (R + 1 / 4) :=
            ⟨max_lt (by linarith [htL_def, htR_def, hR, htR])
              (by linarith [htR_def, htR]), ht.2⟩
          have heq : γ =ᶠ[𝓝 t] βR := by
            filter_upwards [isOpen_Ioo.mem_nhds htU] with s hs
            dsimp only [γ]
            have hsL : ¬ s ≤ tL := not_le.mpr (lt_of_le_of_lt (le_max_left _ _) hs.1)
            rw [ite_eq_right hsL]
            by_cases hsR : s < tR
            · rw [ite_eq_left hsR]
              have hsO : s ∈ Set.Ioo (max (-R) (R - 3 / 4)) R :=
                ⟨max_lt (by linarith [htL_def, not_le.mp hsL])
                  (lt_of_le_of_lt (le_max_right _ _) hs.1),
                  by linarith [htR_def, hsR]⟩
              exact hR_eq hsO
            · rw [ite_eq_right hsR]
          have hd := hβRd t ⟨by linarith [htR_def, htR], by linarith [htR_def, ht.2]⟩
          rw [heq.eq_of_nhds]
          exact hd.congr_of_eventuallyEq heq

private theorem exists_global_ode_solution
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {V : E → E} {K : ℝ≥0} {M : ℝ}
    (hK : LipschitzWith K V) (hM : 0 ≤ M) (hgrow : ∀ z : E, ‖V z‖ ≤ ‖z‖ + M)
    (z₀ : E) :
    ∃ f : ℝ → E, f 0 = z₀ ∧ ∀ t : ℝ, HasDerivAt f (V (f t)) t := by
  have hN := exists_ode_solution_Ioo_nat hK hM hgrow z₀
  choose α hα0 hαd using hN
  have hcompat : ∀ M₁ M₂ : ℕ, M₁ ≤ M₂ →
      ∀ s ∈ Set.Ioo (-((M₁ : ℝ) / 4 + 1 / 2)) ((M₁ : ℝ) / 4 + 1 / 2), α M₁ s = α M₂ s := by
    intro M₁ M₂ hle s hs
    have hM12 : (M₁ : ℝ) ≤ (M₂ : ℝ) := Nat.cast_le.mpr hle
    exact ODE_solution_unique_of_mem_Ioo (v := fun _ => V) (s := fun _ => Set.univ) (K := K)
      (t₀ := 0)
      (fun _ _ => hK.lipschitzOnWith)
      ⟨by linarith [show (0 : ℝ) ≤ (M₁ : ℝ) / 4 by positivity], by positivity⟩
      (fun t ht => ⟨hαd M₁ t ht, trivial⟩)
      (fun t ht => ⟨hαd M₂ t ⟨by linarith [ht.1], by linarith [ht.2]⟩, trivial⟩)
      ((hα0 M₁).trans (hα0 M₂).symm) hs
  let idx : ℝ → ℕ := fun t => 4 * (Nat.ceil |t| + 1)
  have hidx_gt : ∀ t : ℝ, |t| + 1 < (idx t : ℝ) / 4 + 1 / 2 := by
    intro t
    dsimp only [idx]
    push_cast
    have hceil : |t| ≤ (Nat.ceil |t| : ℝ) := Nat.le_ceil |t|
    linarith
  let f : ℝ → E := fun t => α (idx t) t
  refine ⟨f, ?_, ?_⟩
  · dsimp only [f]
    exact hα0 (idx 0)
  · intro t
    set N := idx t
    have hNgt : |t| + 1 < (N : ℝ) / 4 + 1 / 2 := hidx_gt t
    have heq : f =ᶠ[𝓝 t] α N := by
      filter_upwards [isOpen_Ioo.mem_nhds
        (show t ∈ Set.Ioo (t - 1 / 2) (t + 1 / 2) by constructor <;> linarith)] with s hs
      dsimp only [f]
      have hs_abs : |s| < |t| + 1 := by
        rw [abs_lt]
        have ht_le : -|t| ≤ t ∧ t ≤ |t| := ⟨neg_abs_le t, le_abs_self t⟩
        constructor <;> linarith [hs.1, hs.2]
      have hsN : s ∈ Set.Ioo (-((N : ℝ) / 4 + 1 / 2)) ((N : ℝ) / 4 + 1 / 2) := by
        rw [Set.mem_Ioo]
        have h1 := abs_lt.mp (lt_trans hs_abs hNgt)
        exact h1
      have hsS : s ∈ Set.Ioo (-((idx s : ℝ) / 4 + 1 / 2)) ((idx s : ℝ) / 4 + 1 / 2) := by
        rw [Set.mem_Ioo]
        exact abs_lt.mp (lt_trans (by linarith [abs_nonneg s]) (hidx_gt s))
      rcases le_total (idx s) N with hle | hle
      · exact hcompat (idx s) N hle s hsS
      · exact (hcompat N (idx s) hle s hsN).symm
    have htN : t ∈ Set.Ioo (-((N : ℝ) / 4 + 1 / 2)) ((N : ℝ) / 4 + 1 / 2) :=
      abs_lt.mp (lt_trans (by linarith [abs_nonneg t]) hNgt)
    have hd := hαd N t htN
    rw [heq.eq_of_nhds]
    exact hd.congr_of_eventuallyEq heq

private lemma totalMomentum_conserved {n d : ℕ} {G r_min : ℝ} {m : Fin n → ℝ}
    {z₀ : Phase n d} {f : ℝ → Phase n d}
    (hf : IsSoftenedNewtonianMotion G m r_min z₀ Set.univ f) (t : ℝ) :
    totalMomentum m (f t) = totalMomentum m z₀ := by
  have hderiv : ∀ s : ℝ, HasDerivAt (fun τ => totalMomentum m (f τ)) 0 s := by
    intro s
    have hsum : HasDerivAt (fun τ => ∑ i : Fin n, m i • (f τ).2 i)
        (∑ i : Fin n, m i • softenedAccel G m r_min (f s).1 i) s := by
      apply HasDerivAt.fun_sum
      intro i _
      exact ((hasDerivAt_pi.mp (hf.2 s trivial).snd) i).const_smul (m i)
    have hzero : ∑ i : Fin n, m i • softenedAccel G m r_min (f s).1 i = 0 := by
      let F : Fin n → Fin n → EuclideanSpace ℝ (Fin d) :=
        fun i j => m i • softenedPairAccel G m r_min (f s).1 i j
      have hF_sum : ∑ i : Fin n, m i • softenedAccel G m r_min (f s).1 i =
          ∑ i : Fin n, ∑ j : Fin n, F i j := by
        apply Finset.sum_congr rfl
        intro i _
        unfold softenedAccel
        rw [Finset.smul_sum]
      have hanti : ∀ i j : Fin n, F j i = -F i j := by
        intro i j
        dsimp only [F]
        by_cases hij : i = j
        · subst hij
          unfold softenedPairAccel
          simp
        · have hji : j ≠ i := Ne.symm hij
          unfold softenedPairAccel
          rw [ite_eq_right hij, ite_eq_right hji,
            softenedDist_sub_comm r_min ((f s).1 j) ((f s).1 i),
            ← neg_sub ((f s).1 i) ((f s).1 j), smul_neg, smul_neg, smul_smul, smul_smul]
          congr 2
          ring
      set S : EuclideanSpace ℝ (Fin d) := ∑ i : Fin n, ∑ j : Fin n, F i j
      have hS : S = -S := by
        calc
          S = ∑ j : Fin n, ∑ i : Fin n, F i j := Finset.sum_comm
          _ = ∑ j : Fin n, ∑ i : Fin n, -F j i := by
            apply Finset.sum_congr rfl
            intro j _
            apply Finset.sum_congr rfl
            intro i _
            have := congrArg Neg.neg (hanti i j)
            simpa using this.symm
          _ = -(∑ j : Fin n, ∑ i : Fin n, F j i) := by
            simp only [Finset.sum_neg_distrib]
      have h2S : (2 : ℝ) • S = 0 := by
        rw [two_smul]
        nth_rw 2 [hS]
        exact add_neg_cancel S
      rw [hF_sum]
      exact (smul_eq_zero.mp h2S).resolve_left two_ne_zero
    rw [hzero] at hsum
    exact hsum
  have hconst := is_const_of_deriv_eq_zero
    (fun s => (hderiv s).differentiableAt) (fun s => (hderiv s).deriv) t 0
  rw [hf.1] at hconst
  exact hconst

private lemma softenedTotalEnergy_conserved {n d : ℕ} {G r_min : ℝ} {m : Fin n → ℝ}
    (hr : 0 < r_min) {z₀ : Phase n d} {f : ℝ → Phase n d}
    (hf : IsSoftenedNewtonianMotion G m r_min z₀ Set.univ f) (t : ℝ) :
    softenedTotalEnergy G m r_min (f t) = softenedTotalEnergy G m r_min z₀ := by
  have hderiv : ∀ s : ℝ, HasDerivAt (fun τ => softenedTotalEnergy G m r_min (f τ)) 0 s := by
    intro s
    set q := (f s).1
    set v := (f s).2
    have hq_d : ∀ i : Fin n, HasDerivAt (fun τ => (f τ).1 i) (v i) s :=
      fun i => (hasDerivAt_pi.mp (hf.2 s trivial).fst) i
    have hv_d : ∀ i : Fin n, HasDerivAt (fun τ => (f τ).2 i)
        (softenedAccel G m r_min q i) s :=
      fun i => (hasDerivAt_pi.mp (hf.2 s trivial).snd) i
    let A : Fin n → Fin n → ℝ := fun i j =>
      if i = j then 0
      else (G * m i * m j / (softenedDist r_min (q i - q j)) ^ 3) * ⟪v i, q i - q j⟫
    have hkin : HasDerivAt (fun τ => softenedKineticEnergy m (f τ))
        (-(∑ i : Fin n, ∑ j : Fin n, A i j)) s := by
      have hsum : HasDerivAt (fun τ => ∑ i : Fin n, m i * ‖(f τ).2 i‖ ^ 2)
          (∑ i : Fin n, m i * (2 * ⟪v i, softenedAccel G m r_min q i⟫)) s := by
        apply HasDerivAt.fun_sum
        intro i _
        exact (hv_d i).norm_sq.const_mul (m i)
      have hkin0 := hsum.const_mul (1 / 2 : ℝ)
      unfold softenedKineticEnergy
      convert hkin0 using 1
      have hterm : ∀ i : Fin n,
          m i * ⟪v i, softenedAccel G m r_min q i⟫ = -(∑ j : Fin n, A i j) := by
        intro i
        unfold softenedAccel
        rw [inner_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro j _
        dsimp only [A]
        by_cases hij : i = j
        · unfold softenedPairAccel
          rw [ite_eq_left hij, ite_eq_left hij, inner_zero_right, mul_zero, neg_zero]
        · unfold softenedPairAccel
          rw [ite_eq_right hij, ite_eq_right hij, inner_smul_right]
          ring
      calc
        -(∑ i : Fin n, ∑ j : Fin n, A i j)
          = ∑ i : Fin n, -(∑ j : Fin n, A i j) := by rw [Finset.sum_neg_distrib]
        _ = ∑ i : Fin n, m i * ⟪v i, softenedAccel G m r_min q i⟫ := by
          apply Finset.sum_congr rfl
          intro i _
          exact (hterm i).symm
        _ = (1 / 2 : ℝ) * ∑ i : Fin n, m i * (2 * ⟪v i, softenedAccel G m r_min q i⟫) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
    have hpot : HasDerivAt (fun τ => softenedPotentialEnergy G m r_min (f τ))
        (∑ i : Fin n, ∑ j : Fin n, A i j) s := by
      have hpair : ∀ i j : Fin n,
          HasDerivAt
            (fun τ => if i = j then (0 : ℝ)
              else G * m i * m j / softenedDist r_min ((f τ).1 i - (f τ).1 j))
            (-(A i j + A j i)) s := by
        intro i j
        by_cases hij : i = j
        · subst hij
          dsimp only [A]
          simpa only [ite_true, add_zero, neg_zero] using hasDerivAt_const s (0 : ℝ)
        · have hji : j ≠ i := Ne.symm hij
          simp only [ite_eq_right hij]
          have hu : HasDerivAt (fun τ => (f τ).1 i - (f τ).1 j) (v i - v j) s :=
            (hq_d i).sub (hq_d j)
          have harg : HasDerivAt (fun τ => ‖(f τ).1 i - (f τ).1 j‖ ^ 2 + r_min ^ 2)
              (2 * ⟪q i - q j, v i - v j⟫) s :=
            hu.norm_sq.add_const (r_min ^ 2)
          have harg_pos : 0 < ‖q i - q j‖ ^ 2 + r_min ^ 2 := by positivity
          have hdist : HasDerivAt (fun τ => softenedDist r_min ((f τ).1 i - (f τ).1 j))
              (1 / (2 * softenedDist r_min (q i - q j)) * (2 * ⟪q i - q j, v i - v j⟫)) s := by
            unfold softenedDist
            exact (Real.hasDerivAt_sqrt harg_pos.ne').comp s harg
          have hs_pos : 0 < softenedDist r_min (q i - q j) := softenedDist_pos hr (q i - q j)
          have hinv := (hdist.inv hs_pos.ne').const_mul (G * m i * m j)
          have hfun : (fun τ => G * m i * m j / softenedDist r_min ((f τ).1 i - (f τ).1 j)) =
              (fun τ => G * m i * m j * (softenedDist r_min ((f τ).1 i - (f τ).1 j))⁻¹) := by
            ext τ
            rw [div_eq_mul_inv]
          rw [hfun]
          have hinv' : HasDerivAt
              (fun τ => G * m i * m j * (softenedDist r_min ((f τ).1 i - (f τ).1 j))⁻¹)
              (G * m i * m j *
                (-(1 / (2 * softenedDist r_min (q i - q j)) * (2 * ⟪q i - q j, v i - v j⟫)) /
                  softenedDist r_min (q i - q j) ^ 2)) s := hinv
          convert hinv' using 1
          dsimp only [A]
          rw [ite_eq_right hij, ite_eq_right hji, softenedDist_sub_comm r_min (q j) (q i)]
          have hinner : ⟪q i - q j, v i - v j⟫ =
              ⟪v i, q i - q j⟫ + ⟪v j, q j - q i⟫ := by
            calc
              ⟪q i - q j, v i - v j⟫
                = ⟪q i - q j, v i⟫ - ⟪q i - q j, v j⟫ := inner_sub_right _ _ _
              _ = ⟪v i, q i - q j⟫ - ⟪v j, q i - q j⟫ := by
                rw [real_inner_comm (q i - q j) (v i), real_inner_comm (q i - q j) (v j)]
              _ = ⟪v i, q i - q j⟫ + ⟪v j, q j - q i⟫ := by
                have hneg : ⟪v j, q i - q j⟫ = -⟪v j, q j - q i⟫ := by
                  rw [← neg_sub (q j) (q i), inner_neg_right]
                rw [hneg]
                ring
          rw [hinner]
          field_simp [hs_pos.ne']
      have hsum : HasDerivAt
          (fun τ => ∑ i : Fin n, ∑ j : Fin n,
            if i = j then (0 : ℝ)
            else G * m i * m j / softenedDist r_min ((f τ).1 i - (f τ).1 j))
          (∑ i : Fin n, ∑ j : Fin n, -(A i j + A j i)) s := by
        apply HasDerivAt.fun_sum
        intro i _
        apply HasDerivAt.fun_sum
        intro j _
        exact hpair i j
      have hpot0 := hsum.const_mul (-(1 / 2 : ℝ))
      unfold softenedPotentialEnergy
      convert hpot0 using 1
      have hsymm : ∑ i : Fin n, ∑ j : Fin n, A j i = ∑ i : Fin n, ∑ j : Fin n, A i j :=
        Finset.sum_comm
      have hsum_eq : ∑ i : Fin n, ∑ j : Fin n, -(A i j + A j i) =
          -(2 * ∑ i : Fin n, ∑ j : Fin n, A i j) := by
        simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib, hsymm]
        ring
      rw [hsum_eq]
      ring
    have htot := hkin.fun_add hpot
    unfold softenedTotalEnergy
    simpa only [neg_add_cancel] using htot
  have hconst := is_const_of_deriv_eq_zero
    (fun s => (hderiv s).differentiableAt) (fun s => (hderiv s).deriv) t 0
  rw [hf.1] at hconst
  exact hconst

private lemma velocity_and_position_bounds {n d : ℕ} {G r_min : ℝ} {m : Fin n → ℝ}
    (hG : 0 < G) (hr : 0 < r_min) (hm : ∀ i, 0 < m i)
    {z₀ : Phase n d} {f : ℝ → Phase n d}
    (hf : IsSoftenedNewtonianMotion G m r_min z₀ Set.univ f) :
    (∀ (t : ℝ) (i : Fin n),
      ‖(f t).2 i - z₀.2 i‖ ≤ (∑ j : Fin n, G * m j / r_min ^ 2) * |t|) ∧
    (∀ (t : ℝ) (i : Fin n),
      ‖(f t).1 i - z₀.1 i‖ ≤
        ‖z₀.2 i‖ * |t| + (1 / 2 : ℝ) * (∑ j : Fin n, G * m j / r_min ^ 2) * t ^ 2) := by
  set A : ℝ := ∑ j : Fin n, G * m j / r_min ^ 2
  have hA : 0 ≤ A :=
    Finset.sum_nonneg fun j _ => div_nonneg (mul_pos hG (hm j)).le (sq_nonneg r_min)
  have hvel : ∀ (t : ℝ) (i : Fin n), ‖(f t).2 i - z₀.2 i‖ ≤ A * |t| := by
    intro t i
    have hbound := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => (f s).2 i) (f' := fun s => softenedAccel G m r_min (f s).1 i)
      (C := A)
      (fun s _ => ((hasDerivAt_pi.mp (hf.2 s trivial).snd) i).hasDerivWithinAt)
      (fun s _ => norm_softenedAccel_le hG hr hm (f s).1 i)
      (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
    simpa [hf.1, Real.norm_eq_abs] using hbound
  refine ⟨hvel, fun t i => ?_⟩
  have hq_d : ∀ s : ℝ, HasDerivAt (fun τ => (f τ).1 i) ((f s).2 i) s :=
    fun s => (hasDerivAt_pi.mp (hf.2 s trivial).fst) i
  have hv_cont : Continuous (fun s => (f s).2 i) :=
    continuous_iff_continuousAt.mpr fun s =>
      ((hasDerivAt_pi.mp (hf.2 s trivial).snd) i).continuousAt
  have hv_norm : ∀ s : ℝ, ‖(f s).2 i‖ ≤ ‖z₀.2 i‖ + A * |s| := by
    intro s
    calc
      ‖(f s).2 i‖ ≤ ‖(f s).2 i - z₀.2 i‖ + ‖z₀.2 i‖ := norm_le_norm_sub_add _ _
      _ ≤ A * |s| + ‖z₀.2 i‖ := add_le_add (hvel s i) le_rfl
      _ = ‖z₀.2 i‖ + A * |s| := add_comm _ _
  rcases le_or_gt 0 t with ht | ht
  · have hftc : ∫ s in (0 : ℝ)..t, (f s).2 i = (f t).1 i - z₀.1 i := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => hq_d s) (hv_cont.intervalIntegrable 0 t)
      rwa [hf.1] at h
    rw [← hftc, abs_of_nonneg ht]
    have hint1 : IntervalIntegrable (fun _ : ℝ => ‖z₀.2 i‖) MeasureTheory.volume 0 t :=
      continuous_const.intervalIntegrable 0 t
    have hint2 : IntervalIntegrable (fun s : ℝ => A * s) MeasureTheory.volume 0 t :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 t
    calc
      ‖∫ s in (0 : ℝ)..t, (f s).2 i‖
        ≤ ∫ s in (0 : ℝ)..t, ‖(f s).2 i‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht
      _ ≤ ∫ s in (0 : ℝ)..t, (‖z₀.2 i‖ + A * s) := by
          apply intervalIntegral.integral_mono_on ht
            (hv_cont.norm.intervalIntegrable 0 t) (hint1.add hint2)
          intro s hs
          have h1 := hv_norm s
          rwa [abs_of_nonneg hs.1] at h1
      _ = ‖z₀.2 i‖ * t + (1 / 2 : ℝ) * A * t ^ 2 := by
          rw [intervalIntegral.integral_add hint1 hint2,
            intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
            integral_id]
          simp only [sub_zero, smul_eq_mul]
          ring
  · have hftc : ∫ s in t..(0 : ℝ), (f s).2 i = z₀.1 i - (f t).1 i := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => hq_d s) (hv_cont.intervalIntegrable t 0)
      rwa [hf.1] at h
    rw [norm_sub_rev, ← hftc, abs_of_neg ht]
    have hint1 : IntervalIntegrable (fun _ : ℝ => ‖z₀.2 i‖) MeasureTheory.volume t 0 :=
      continuous_const.intervalIntegrable t 0
    have hint2 : IntervalIntegrable (fun s : ℝ => A * -s) MeasureTheory.volume t 0 :=
      (continuous_const.mul continuous_neg).intervalIntegrable t 0
    calc
      ‖∫ s in t..(0 : ℝ), (f s).2 i‖
        ≤ ∫ s in t..(0 : ℝ), ‖(f s).2 i‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht.le
      _ ≤ ∫ s in t..(0 : ℝ), (‖z₀.2 i‖ + A * (-s)) := by
          apply intervalIntegral.integral_mono_on ht.le
            (hv_cont.norm.intervalIntegrable t 0) (hint1.add hint2)
          intro s hs
          have h1 := hv_norm s
          rwa [abs_of_nonpos hs.2] at h1
      _ = ‖z₀.2 i‖ * (-t) + (1 / 2 : ℝ) * A * t ^ 2 := by
          rw [intervalIntegral.integral_add hint1 hint2,
            intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_neg, integral_id]
          simp only [zero_sub, smul_eq_mul]
          ring

theorem softened_newtonian_global_flow_and_conservation
    {n d : ℕ} (G r_min : ℝ) (m : Fin n → ℝ)
    (hG : 0 < G) (hr : 0 < r_min) (hm : ∀ i, 0 < m i)
    (z₀ : Phase n d) :
    ∃ f : ℝ → Phase n d,
      IsSoftenedNewtonianMotion G m r_min z₀ Set.univ f ∧
      (∀ g : ℝ → Phase n d, IsSoftenedNewtonianMotion G m r_min z₀ Set.univ g → g = f) ∧
      (∀ t : ℝ, softenedTotalEnergy G m r_min (f t) = softenedTotalEnergy G m r_min z₀) ∧
      (∀ t : ℝ, totalMomentum m (f t) = totalMomentum m z₀) ∧
      (∀ (t : ℝ) (i : Fin n),
        ‖(f t).2 i - z₀.2 i‖ ≤ (∑ j : Fin n, G * m j / r_min ^ 2) * |t|) ∧
      (∀ (t : ℝ) (i : Fin n),
        ‖(f t).1 i - z₀.1 i‖ ≤
          ‖z₀.2 i‖ * |t| + (1 / 2 : ℝ) * (∑ j : Fin n, G * m j / r_min ^ 2) * t ^ 2) := by
  obtain ⟨K, hK⟩ := lipschitzWith_softenedVectorField (d := d) hG hr hm
  have hM : 0 ≤ ∑ j : Fin n, G * m j / r_min ^ 2 :=
    Finset.sum_nonneg fun j _ => div_nonneg (mul_pos hG (hm j)).le (sq_nonneg r_min)
  obtain ⟨f, hf0, hfd⟩ := exists_global_ode_solution hK hM
    (norm_softenedVectorField_le hG hr hm) z₀
  have hmot : IsSoftenedNewtonianMotion G m r_min z₀ Set.univ f :=
    ⟨hf0, fun t _ => hfd t⟩
  have huniq : ∀ g : ℝ → Phase n d, IsSoftenedNewtonianMotion G m r_min z₀ Set.univ g → g = f := by
    intro g hg
    exact ODE_solution_unique_univ (v := fun _ => softenedVectorField G m r_min)
      (s := fun _ => Set.univ) (K := K) (t₀ := 0)
      (fun _ => hK.lipschitzOnWith)
      (fun t => ⟨hg.2 t trivial, trivial⟩)
      (fun t => ⟨hmot.2 t trivial, trivial⟩)
      (hg.1.trans hmot.1.symm)
  obtain ⟨hvel, hpos⟩ := velocity_and_position_bounds hG hr hm hmot
  exact ⟨f, hmot, huniq,
    softenedTotalEnergy_conserved hr hmot,
    totalMomentum_conserved hmot,
    hvel, hpos⟩

theorem softened_newtonian_unit_survival_prob_eq_one
    {n d : ℕ} (G r_min : ℝ) (m : Fin n → ℝ)
    (hG : 0 < G) (hr : 0 < r_min) (hm : ∀ i, 0 < m i)
    [MeasurableSpace (Phase n d)]
    (μ : MeasureTheory.Measure (Phase n d)) [MeasureTheory.IsProbabilityMeasure μ] :
    μ.real {z | ∃ f, IsSoftenedNewtonianMotion G m r_min z (Set.Icc 0 1) f} = 1 ∧
    μ.real {z | ∃ f, IsSoftenedNewtonianMotion G m r_min z Set.univ f} = 1 := by
  have huniv_all :
      {z : Phase n d | ∃ f, IsSoftenedNewtonianMotion G m r_min z Set.univ f} = Set.univ := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    obtain ⟨f, hf, _⟩ := softened_newtonian_global_flow_and_conservation G r_min m hG hr hm z
    exact ⟨f, hf⟩
  have huniv_unit :
      {z : Phase n d | ∃ f, IsSoftenedNewtonianMotion G m r_min z (Set.Icc 0 1) f} = Set.univ := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    obtain ⟨f, hf, _⟩ := softened_newtonian_global_flow_and_conservation G r_min m hG hr hm z
    exact ⟨f, hf.1, fun t _ => hf.2 t trivial⟩
  rw [huniv_unit, huniv_all]
  exact ⟨MeasureTheory.probReal_univ, MeasureTheory.probReal_univ⟩

private lemma nontrivial_motion_of_right_separated
    {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d)
    (G r_min : ℝ) (m : Fin n → ℝ)
    (hG : 0 < G) (hr : 0 < r_min) (hm : ∀ i, 0 < m i)
    (q₀ : Config n d)
    (hsep : ∀ j : Fin n, j ≠ ⟨0, by omega⟩ →
      (∑ k : Fin n, G * m k / r_min ^ 2) <
        q₀ j ⟨0, by omega⟩ - q₀ ⟨0, by omega⟩ ⟨0, by omega⟩) :
    softenedVectorField G m r_min (q₀, 0) ≠ 0 ∧
    ∃ f : ℝ → Phase n d,
      IsSoftenedNewtonianMotion G m r_min (q₀, 0) Set.univ f ∧ f 1 ≠ (q₀, 0) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let k0 : Fin d := ⟨0, by omega⟩
  have hi01 : i1 ≠ i0 := by
    intro h
    have := congrArg Fin.val h
    norm_num at this
  set A : ℝ := ∑ k : Fin n, G * m k / r_min ^ 2 with hA_def
  obtain ⟨f, hmot, _, _, _, _, hpos⟩ :=
    softened_newtonian_global_flow_and_conservation G r_min m hG hr hm (q₀, 0)
  have hacc_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      0 < (softenedAccel G m r_min (f t).1 i0) k0 := by
    intro t ht
    have hcoord_shift : ∀ j : Fin n, |(f t).1 j k0 - q₀ j k0| ≤ (1 / 2 : ℝ) * A := by
      intro j
      have h1 : |(f t).1 j k0 - q₀ j k0| ≤ ‖(f t).1 j - q₀ j‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ((f t).1 j - q₀ j) k0
      have h2 := hpos t j
      have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      have hA_nonneg : 0 ≤ A :=
        Finset.sum_nonneg fun k _ => div_nonneg (mul_pos hG (hm k)).le (sq_nonneg r_min)
      have hv0 : ‖((q₀, (0 : Config n d)).2 j)‖ = 0 := by simp
      rw [hv0, zero_mul, zero_add] at h2
      calc
        |(f t).1 j k0 - q₀ j k0| ≤ ‖(f t).1 j - q₀ j‖ := h1
        _ ≤ (1 / 2 : ℝ) * A * t ^ 2 := h2
        _ ≤ (1 / 2 : ℝ) * A * 1 := by nlinarith
        _ = (1 / 2 : ℝ) * A := by ring
    have hterm_pos : ∀ j : Fin n, j ≠ i0 →
        0 < (softenedPairAccel G m r_min (f t).1 i0 j) k0 := by
      intro j hj
      have hij : i0 ≠ j := Ne.symm hj
      unfold softenedPairAccel
      rw [ite_eq_right hij]
      have hs_pos : 0 < softenedDist r_min ((f t).1 i0 - (f t).1 j) :=
        softenedDist_pos hr _
      have hdiff : 0 < (f t).1 j k0 - (f t).1 i0 k0 := by
        have h0 := abs_le.mp (hcoord_shift i0)
        have h1 := abs_le.mp (hcoord_shift j)
        have hsepj : A < q₀ j k0 - q₀ i0 k0 := by
          rw [hA_def]
          exact hsep j hj
        linarith
      change 0 < (-((G * m j) / (softenedDist r_min ((f t).1 i0 - (f t).1 j)) ^ 3)) *
        ((f t).1 i0 k0 - (f t).1 j k0)
      have hmj : 0 < m j := hm j
      have hcoeff : 0 < (G * m j) / (softenedDist r_min ((f t).1 i0 - (f t).1 j)) ^ 3 := by
        positivity
      nlinarith
    have hsum_coord : (softenedAccel G m r_min (f t).1 i0) k0 =
        ∑ j : Fin n, (softenedPairAccel G m r_min (f t).1 i0 j) k0 := by
      unfold softenedAccel
      simp
    rw [hsum_coord]
    apply Finset.sum_pos'
    · intro j _
      by_cases hj : j = i0
      · subst hj
        unfold softenedPairAccel
        simp
      · exact (hterm_pos j hj).le
    · exact ⟨i1, Finset.mem_univ i1, hterm_pos i1 hi01⟩
  have hV_ne : softenedVectorField G m r_min (q₀, 0) ≠ 0 := by
    intro h0
    have h0' := hacc_pos 0 ⟨le_rfl, zero_le_one⟩
    rw [hmot.1] at h0'
    have hzero : (softenedAccel G m r_min q₀ i0) k0 = 0 := by
      have h2 := congrArg (fun p : Phase n d => p.2 i0 k0) h0
      simpa [softenedVectorField] using h2
    linarith
  have hf1_ne : f 1 ≠ (q₀, 0) := by
    intro hf1
    let g : ℝ → ℝ := fun s => (f s).2 i0 k0
    have hg_d : ∀ s : ℝ, HasDerivAt g ((softenedAccel G m r_min (f s).1 i0) k0) s := by
      intro s
      have hd1 := (hasDerivAt_pi.mp (hmot.2 s trivial).snd) i0
      exact (EuclideanSpace.proj k0).hasFDerivAt.comp_hasDerivAt s hd1
    have hcont : ContinuousOn g (Set.Icc 0 1) :=
      HasDerivAt.continuousOn fun s _ => hg_d s
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g
      (fun s => (softenedAccel G m r_min (f s).1 i0) k0)
      zero_lt_one hcont (fun s _ => hg_d s)
    have hgc : 0 < (softenedAccel G m r_min (f c).1 i0) k0 :=
      hacc_pos c (Set.Ioo_subset_Icc_self hc)
    have hg0 : g 0 = 0 := by
      dsimp only [g]
      rw [hmot.1]
      rfl
    have hg1 : g 1 = 0 := by
      dsimp only [g]
      rw [hf1]
      rfl
    rw [hg1, hg0] at hslope
    linarith
  exact ⟨hV_ne, f, hmot, hf1_ne⟩

private lemma pairAccel_norm_at_rmin {n d : ℕ} {G r_min : ℝ} {m : Fin n → ℝ}
    (hG : 0 < G) (hr : 0 < r_min) {i j : Fin n} (hmj : 0 < m j) (hij : i ≠ j)
    (q : Config n d) (hsep : ‖q i - q j‖ = r_min) :
    (2 * Real.sqrt 2 * r_min ^ 2) * ‖softenedPairAccel G m r_min q i j‖ = G * m j ∧
    0 < ‖softenedPairAccel G m r_min q i j‖ := by
  have hs : softenedDist r_min (q i - q j) = Real.sqrt 2 * r_min := by
    unfold softenedDist
    rw [hsep]
    have h2 : r_min ^ 2 + r_min ^ 2 = 2 * r_min ^ 2 := by ring
    rw [h2, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hr.le]
  have hs3 : (softenedDist r_min (q i - q j)) ^ 3 = 2 * Real.sqrt 2 * r_min ^ 3 := by
    rw [hs]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    calc
      (Real.sqrt 2 * r_min) ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 * r_min ^ 3 := by ring
      _ = 2 * Real.sqrt 2 * r_min ^ 3 := by rw [hsq2]
  have hnorm : ‖softenedPairAccel G m r_min q i j‖ = G * m j / (2 * Real.sqrt 2 * r_min ^ 2) := by
    unfold softenedPairAccel
    rw [ite_eq_right hij, norm_smul, hsep, hs3, Real.norm_eq_abs, abs_neg,
      abs_of_pos (by positivity)]
    have hsqrt2 : (Real.sqrt 2) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    field_simp [hr.ne', hsqrt2]
  have hsqrt2 : (Real.sqrt 2) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  refine ⟨?_, ?_⟩
  · rw [hnorm]
    field_simp [hr.ne', hsqrt2]
  · rw [hnorm]
    positivity

theorem softened_newtonian_nontrivial_controls :
    (∃ z₀ : Phase 2 3,
      z₀.2 = 0 ∧
      softenedAccel 1 (fun _ : Fin 2 => (1 : ℝ)) 1 z₀.1 ≠ 0 ∧
      softenedVectorField 1 (fun _ : Fin 2 => (1 : ℝ)) 1 z₀ ≠ 0 ∧
      ∃ f : ℝ → Phase 2 3,
        IsSoftenedNewtonianMotion 1 (fun _ : Fin 2 => (1 : ℝ)) 1 z₀ Set.univ f ∧
        f 1 ≠ z₀) ∧
    (∃ z₀ : Phase 6 3,
      z₀.2 = 0 ∧
      softenedAccel 1 (fun _ : Fin 6 => (1 / 6 : ℝ)) 1 z₀.1 ≠ 0 ∧
      softenedVectorField 1 (fun _ : Fin 6 => (1 / 6 : ℝ)) 1 z₀ ≠ 0 ∧
      ∃ f : ℝ → Phase 6 3,
        IsSoftenedNewtonianMotion 1 (fun _ : Fin 6 => (1 / 6 : ℝ)) 1 z₀ Set.univ f ∧
        f 1 ≠ z₀) ∧
    (∀ {n d : ℕ} (G r_min : ℝ) (m : Fin n → ℝ) (q : Config n d) (i j : Fin n),
      0 < G → 0 < r_min → 0 < m j → i ≠ j → ‖q i - q j‖ = r_min →
        (2 * Real.sqrt 2 * r_min ^ 2) * ‖softenedPairAccel G m r_min q i j‖ = G * m j ∧
        0 < ‖softenedPairAccel G m r_min q i j‖) ∧
    (∀ {n d : ℕ} (G : ℝ) (m : Fin n → ℝ) (i j : Fin n),
      0 < G → 0 < m j → i ≠ j → 1 ≤ d →
      ∀ B : ℝ, ∃ δ : ℝ, 0 < δ ∧
        ∀ r_min : ℝ, 0 < r_min → r_min < δ →
          ∃ q : Config n d, ‖q i - q j‖ = r_min ∧
            B < ‖softenedPairAccel G m r_min q i j‖) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · let q2 : Config 2 3 := fun i => EuclideanSpace.single (0 : Fin 3) (4 * (i.val : ℝ))
    have h2 := nontrivial_motion_of_right_separated (n := 2) (d := 3)
      (by omega) (by omega) 1 1 (fun _ => 1) zero_lt_one zero_lt_one (fun _ => zero_lt_one) q2
      (by
        intro j hj
        have hsum : (∑ _k : Fin 2, (1 : ℝ) * 1 / 1 ^ 2) = 2 := by norm_num
        rw [hsum]
        have hj1 : 1 ≤ j.val := Nat.pos_of_ne_zero fun h0 => hj (Fin.ext h0)
        have hj1r : (1 : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast hj1
        have hqj : q2 j (0 : Fin 3) = 4 * (j.val : ℝ) := by
          simp [q2, EuclideanSpace.single]
        have hq0 : q2 (0 : Fin 2) (0 : Fin 3) = 0 := by
          simp [q2, EuclideanSpace.single]
        change (2 : ℝ) < q2 j (0 : Fin 3) - q2 (0 : Fin 2) (0 : Fin 3)
        rw [hqj, hq0]
        linarith)
    have hacc2 : softenedAccel 1 (fun _ : Fin 2 => (1 : ℝ)) 1 q2 ≠ 0 := fun ha =>
      h2.1 (Prod.ext rfl ha)
    exact ⟨(q2, 0), rfl, hacc2, h2⟩
  · let q6 : Config 6 3 := fun i => EuclideanSpace.single (0 : Fin 3) (3 * (i.val : ℝ))
    have h6 := nontrivial_motion_of_right_separated (n := 6) (d := 3)
      (by omega) (by omega) 1 1 (fun _ => (1 / 6 : ℝ)) zero_lt_one zero_lt_one
      (fun _ => by norm_num) q6
      (by
        intro j hj
        have hsum : (∑ _k : Fin 6, (1 : ℝ) * (1 / 6 : ℝ) / 1 ^ 2) = 1 := by norm_num
        rw [hsum]
        have hj1 : 1 ≤ j.val := Nat.pos_of_ne_zero fun h0 => hj (Fin.ext h0)
        have hj1r : (1 : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast hj1
        have hqj : q6 j (0 : Fin 3) = 3 * (j.val : ℝ) := by
          simp [q6, EuclideanSpace.single]
        have hq0 : q6 (0 : Fin 6) (0 : Fin 3) = 0 := by
          simp [q6, EuclideanSpace.single]
        change (1 : ℝ) < q6 j (0 : Fin 3) - q6 (0 : Fin 6) (0 : Fin 3)
        rw [hqj, hq0]
        linarith)
    have hacc6 : softenedAccel 1 (fun _ : Fin 6 => (1 / 6 : ℝ)) 1 q6 ≠ 0 := fun ha =>
      h6.1 (Prod.ext rfl ha)
    exact ⟨(q6, 0), rfl, hacc6, h6⟩
  · intro n d G r_min m q i j hG hr hmj hij hsep
    exact pairAccel_norm_at_rmin hG hr hmj hij q hsep
  · intro n d G m i j hG hmj hij hd B
    set M : ℝ := max B 0 + 1
    have hM : 0 < M := by
      dsimp only [M]
      linarith [le_max_right B 0]
    set δ : ℝ := Real.sqrt (G * m j / (2 * Real.sqrt 2 * M))
    have hδ : 0 < δ := by
      apply Real.sqrt_pos.mpr
      positivity
    refine ⟨δ, hδ, fun r_min hr hr_lt => ?_⟩
    let q : Config n d := fun k =>
      if k = i then EuclideanSpace.single ⟨0, by omega⟩ r_min else 0
    have hsep : ‖q i - q j‖ = r_min := by
      dsimp only [q]
      rw [ite_eq_left rfl, ite_eq_right (Ne.symm hij), sub_zero]
      have hsq : ‖EuclideanSpace.single (⟨0, by omega⟩ : Fin d) r_min‖ ^ 2 = r_min ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_left,
          EuclideanSpace.single, PiLp.single_apply]
        simp [sq]
      nlinarith [norm_nonneg (EuclideanSpace.single (⟨0, by omega⟩ : Fin d) r_min), hr]
    have hval := (pairAccel_norm_at_rmin hG hr hmj hij q hsep).1
    have hδ2 : δ ^ 2 = G * m j / (2 * Real.sqrt 2 * M) :=
      Real.sq_sqrt (by positivity)
    have hr2_lt : r_min ^ 2 < δ ^ 2 := by nlinarith
    have hgt : B < ‖softenedPairAccel G m r_min q i j‖ := by
      have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)
      have hden_pos : 0 < 2 * Real.sqrt 2 * r_min ^ 2 := by positivity
      have hlt_mul : (2 * Real.sqrt 2 * r_min ^ 2) * M < G * m j := by
        have hEq : (2 * Real.sqrt 2 * δ ^ 2) * M = G * m j := by
          rw [hδ2]
          field_simp [hsqrt2.ne', hM.ne']
        nlinarith [mul_pos hsqrt2 hM]
      have hM_lt : M < ‖softenedPairAccel G m r_min q i j‖ := by
        nlinarith
      dsimp only [M] at hM_lt
      linarith [le_max_left B 0]
    exact ⟨q, hsep, hgt⟩

assert_pure_kernel lipschitzWith_softenedVectorField
assert_pure_kernel softened_newtonian_global_flow_and_conservation
assert_pure_kernel softened_newtonian_unit_survival_prob_eq_one
assert_pure_kernel softened_newtonian_nontrivial_controls

assert_statement_coupled softened_newtonian_global_flow_and_conservation
  [IsSoftenedNewtonianMotion, softenedTotalEnergy, totalMomentum, softenedVectorField]
assert_statement_coupled softened_newtonian_unit_survival_prob_eq_one
  [IsSoftenedNewtonianMotion, softenedVectorField]
assert_statement_coupled softened_newtonian_nontrivial_controls
  [IsSoftenedNewtonianMotion, softenedVectorField, softenedAccel, softenedPairAccel]

end

end PhysProof.Physics.Gravity.SoftenedNewtonianCompleteness
