import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import PhysProof.Util.AssertPureKernel

/-! Dimensional Scaling Homogeneity Contract — Rational-exponent scale covariance over five base units with zero Mathlib instances, proving sums of distinct-dimension quantities with a common nonzero point cannot be scale-covariant. -/

set_option linter.style.longLine false
set_option genInjectivity false
set_option genSizeOfSpec false

namespace PhysProof.Physics.Contracts.ScaleCovariance

inductive BaseDim where
  | mass
  | length
  | time
  | temperature
  | charge
  deriving DecidableEq, Repr

def allBaseDims : List BaseDim :=
  [.mass, .length, .time, .temperature, .charge]

abbrev DimVec := BaseDim → ℚ

def dimZero : DimVec := fun _ => 0

def dimAdd (d₁ d₂ : DimVec) : DimVec := fun b => d₁ b + d₂ b

def dimSub (d₁ d₂ : DimVec) : DimVec := fun b => d₁ b - d₂ b

def dimScale (k : ℚ) (d : DimVec) : DimVec := fun b => k * d b

noncomputable def scaleFactor (lam : BaseDim → ℝ) (d : DimVec) : ℝ :=
  (allBaseDims.map fun b => (lam b) ^ ((d b : ℚ) : ℝ)).prod

def ScaleCovariant {Param : Type*}
    (scaleParam : (BaseDim → ℝ) → Param → Param)
    (f : Param → ℝ)
    (outDim : DimVec) : Prop :=
  ∀ (lam : BaseDim → ℝ), (∀ b, 0 < lam b) → ∀ p : Param,
    f (scaleParam lam p) = scaleFactor lam outDim * f p

theorem scaleFactor_zero (lam : BaseDim → ℝ) :
    scaleFactor lam dimZero = 1 := by
  simp [scaleFactor, allBaseDims, dimZero]

theorem scaleFactor_pos (lam : BaseDim → ℝ) (hpos : ∀ b, 0 < lam b) (d : DimVec) :
    0 < scaleFactor lam d := by
  unfold scaleFactor allBaseDims
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  exact mul_pos (Real.rpow_pos_of_pos (hpos .mass) _)
    (mul_pos (Real.rpow_pos_of_pos (hpos .length) _)
      (mul_pos (Real.rpow_pos_of_pos (hpos .time) _)
        (mul_pos (Real.rpow_pos_of_pos (hpos .temperature) _)
          (Real.rpow_pos_of_pos (hpos .charge) _))))

theorem scaleFactor_add (lam : BaseDim → ℝ) (hpos : ∀ b, 0 < lam b) (d₁ d₂ : DimVec) :
    scaleFactor lam (dimAdd d₁ d₂) = scaleFactor lam d₁ * scaleFactor lam d₂ := by
  unfold scaleFactor allBaseDims dimAdd
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  have hm : (lam .mass) ^ (((d₁ .mass + d₂ .mass : ℚ) : ℝ)) =
      (lam .mass) ^ ((d₁ .mass : ℚ) : ℝ) * (lam .mass) ^ ((d₂ .mass : ℚ) : ℝ) := by
    push_cast; exact Real.rpow_add (hpos .mass) _ _
  have hl : (lam .length) ^ (((d₁ .length + d₂ .length : ℚ) : ℝ)) =
      (lam .length) ^ ((d₁ .length : ℚ) : ℝ) * (lam .length) ^ ((d₂ .length : ℚ) : ℝ) := by
    push_cast; exact Real.rpow_add (hpos .length) _ _
  have ht : (lam .time) ^ (((d₁ .time + d₂ .time : ℚ) : ℝ)) =
      (lam .time) ^ ((d₁ .time : ℚ) : ℝ) * (lam .time) ^ ((d₂ .time : ℚ) : ℝ) := by
    push_cast; exact Real.rpow_add (hpos .time) _ _
  have hT : (lam .temperature) ^ (((d₁ .temperature + d₂ .temperature : ℚ) : ℝ)) =
      (lam .temperature) ^ ((d₁ .temperature : ℚ) : ℝ) * (lam .temperature) ^ ((d₂ .temperature : ℚ) : ℝ) := by
    push_cast; exact Real.rpow_add (hpos .temperature) _ _
  have hq : (lam .charge) ^ (((d₁ .charge + d₂ .charge : ℚ) : ℝ)) =
      (lam .charge) ^ ((d₁ .charge : ℚ) : ℝ) * (lam .charge) ^ ((d₂ .charge : ℚ) : ℝ) := by
    push_cast; exact Real.rpow_add (hpos .charge) _ _
  rw [hm, hl, ht, hT, hq]
  ring

theorem scaleFactor_single_axis (b₀ : BaseDim) (t : ℝ) (d : DimVec) :
    scaleFactor (fun b => if b = b₀ then t else 1) d = t ^ ((d b₀ : ℚ) : ℝ) := by
  cases b₀ <;> simp [scaleFactor, allBaseDims]

theorem scaleCovariant_mul {Param : Type*}
    {scaleParam : (BaseDim → ℝ) → Param → Param}
    {f g : Param → ℝ} {d₁ d₂ : DimVec}
    (hf : ScaleCovariant scaleParam f d₁)
    (hg : ScaleCovariant scaleParam g d₂) :
    ScaleCovariant scaleParam (fun p => f p * g p) (dimAdd d₁ d₂) := by
  intro lam hpos p
  dsimp only
  rw [hf lam hpos p, hg lam hpos p, scaleFactor_add lam hpos d₁ d₂]
  ring

theorem scaleCovariant_add_same_dim {Param : Type*}
    {scaleParam : (BaseDim → ℝ) → Param → Param}
    {f g : Param → ℝ} {d : DimVec}
    (hf : ScaleCovariant scaleParam f d)
    (hg : ScaleCovariant scaleParam g d) :
    ScaleCovariant scaleParam (fun p => f p + g p) d := by
  intro lam hpos p
  dsimp only
  rw [hf lam hpos p, hg lam hpos p]
  ring

theorem scaleCovariant_add_distinct_dim_impossible {Param : Type*}
    {scaleParam : (BaseDim → ℝ) → Param → Param}
    {f g : Param → ℝ} {d₁ d₂ : DimVec}
    (hf : ScaleCovariant scaleParam f d₁)
    (hg : ScaleCovariant scaleParam g d₂)
    (hne : d₁ ≠ d₂)
    (hwit : ∃ p : Param, f p ≠ 0 ∧ g p ≠ 0) :
    ¬ ∃ d : DimVec, ScaleCovariant scaleParam (fun p => f p + g p) d := by
  rintro ⟨d, hfg⟩
  have hex : ∃ b₀ : BaseDim, d₁ b₀ ≠ d₂ b₀ := by
    by_contra h
    push Not at h
    exact hne (funext h)
  rcases hex with ⟨b₀, hb₀⟩
  rcases hwit with ⟨p, hfp, hgp⟩
  let lam2 : BaseDim → ℝ := fun b => if b = b₀ then 2 else 1
  let lam4 : BaseDim → ℝ := fun b => if b = b₀ then 4 else 1
  have hpos2 : ∀ b, 0 < lam2 b := by intro b; dsimp [lam2]; split_ifs <;> norm_num
  have hpos4 : ∀ b, 0 < lam4 b := by intro b; dsimp [lam4]; split_ifs <;> norm_num
  have h2 := hfg lam2 hpos2 p
  have h4 := hfg lam4 hpos4 p
  dsimp only at h2 h4
  rw [hf lam2 hpos2 p, hg lam2 hpos2 p,
    scaleFactor_single_axis, scaleFactor_single_axis, scaleFactor_single_axis] at h2
  rw [hf lam4 hpos4 p, hg lam4 hpos4 p,
    scaleFactor_single_axis, scaleFactor_single_axis, scaleFactor_single_axis] at h4
  have h4sq : ∀ r : ℝ, (4 : ℝ) ^ r = ((2 : ℝ) ^ r) ^ 2 := by
    intro r
    have h4eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h4eq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm,
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_cast
  rw [h4sq, h4sq, h4sq] at h4
  set a : ℝ := (2 : ℝ) ^ ((d₁ b₀ : ℚ) : ℝ)
  set b : ℝ := (2 : ℝ) ^ ((d₂ b₀ : ℚ) : ℝ)
  set c : ℝ := (2 : ℝ) ^ ((d b₀ : ℚ) : ℝ)
  have hab : a ≠ b := by
    intro habEq
    have hcast : ((d₁ b₀ : ℚ) : ℝ) ≠ ((d₂ b₀ : ℚ) : ℝ) := by exact_mod_cast hb₀
    rcases lt_or_gt_of_ne hcast with hlt | hgt
    · exact (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hlt).ne habEq
    · exact (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hgt).ne' habEq
  have hlin1 : (c - a) * f p + (c - b) * g p = 0 := by linarith
  have hlin2 : (c ^ 2 - a ^ 2) * f p + (c ^ 2 - b ^ 2) * g p = 0 := by linarith
  have hkill : (b - a) * (c - a) * f p = 0 := by
    have hcomb : (c + b) * ((c - a) * f p + (c - b) * g p) -
        ((c ^ 2 - a ^ 2) * f p + (c ^ 2 - b ^ 2) * g p) = 0 := by
      rw [hlin1, hlin2]; ring
    linarith [hcomb]
  have hca : c - a = 0 := by
    rcases mul_eq_zero.mp hkill with h1 | hfp0
    · rcases mul_eq_zero.mp h1 with hba0 | hca0
      · exact False.elim (hab (by linarith))
      · exact hca0
    · exact False.elim (hfp hfp0)
  have hcb : (c - b) * g p = 0 := by rw [hca, zero_mul, zero_add] at hlin1; exact hlin1
  rcases mul_eq_zero.mp hcb with hcb0 | hgp0
  · exact hab (by linarith)
  · exact hgp hgp0

theorem inhomogeneous_coord_plus_inv_time_not_scaleCovariant :
    ¬ ∃ d : DimVec, ScaleCovariant
      (fun lam (p : ℝ × ℝ) => (p.1, lam .time * p.2))
      (fun p => p.1 + if 0 < p.2 then 1 / p.2 else 0)
      d := by
  have hf : ScaleCovariant (fun lam (p : ℝ × ℝ) => (p.1, lam .time * p.2))
      (fun p => p.1) dimZero := by
    intro lam _ p
    simp [scaleFactor_zero]
  have hg : ScaleCovariant (fun lam (p : ℝ × ℝ) => (p.1, lam .time * p.2))
      (fun p => if 0 < p.2 then 1 / p.2 else 0)
      (fun b => if b = .time then -1 else 0) := by
    intro lam hpos p
    have hsf : scaleFactor lam (fun b => if b = .time then -1 else 0) = (lam .time)⁻¹ := by
      unfold scaleFactor allBaseDims
      simp [Real.rpow_neg_one]
    rw [hsf]
    by_cases hp : 0 < p.2
    · have hmul : 0 < lam .time * p.2 := mul_pos (hpos .time) hp
      simp only [hp, hmul, ↓reduceIte]
      field_simp [(hpos .time).ne', hp.ne']
    · have hmul : ¬ 0 < lam .time * p.2 := by
        intro hlt
        exact hp (pos_of_mul_pos_right hlt (hpos .time).le)
      simp only [hp, hmul, ↓reduceIte, mul_zero]
  have hne : dimZero ≠ (fun b : BaseDim => if b = .time then (-1 : ℚ) else 0) := by
    intro h
    have ht := congrFun h .time
    norm_num [dimZero] at ht
  exact scaleCovariant_add_distinct_dim_impossible hf hg hne ⟨(1, 1), by norm_num, by norm_num⟩

assert_pure_kernel scaleFactor_add
assert_pure_kernel scaleCovariant_mul
assert_pure_kernel scaleCovariant_add_distinct_dim_impossible
assert_pure_kernel inhomogeneous_coord_plus_inv_time_not_scaleCovariant

end PhysProof.Physics.Contracts.ScaleCovariance
