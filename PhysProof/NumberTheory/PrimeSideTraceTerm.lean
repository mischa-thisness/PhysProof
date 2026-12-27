import PhysProof.Linter
import PhysProof.Util.AssertPureKernel
import Mathlib.Util.AssertNoSorry
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.MetricSpace.Ultra.Basic
import Mathlib.Data.Nat.Factorization.PrimePow

/-! Prime side of the trace formula, special case — For functions of |u|, Haar integrals over ℚ_p^× minus units sum to a von Mangoldt series. Principal value at units not treated; global trace formula and positivity (giving RH) stay open. -/

namespace PhysProof.RiemannHypothesis.PrimeSideTrace

open MeasureTheory Set TopologicalSpace Function
open scoped ArithmeticFunction.vonMangoldt ENNReal

section GeneralIntegral

theorem integral_iUnion_of_const {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {S : ℕ → Set X} {F : X → ℂ} {c : ℕ → ℂ} {L : ℝ} (hL : 0 ≤ L)
    (hm : ∀ m, MeasurableSet (S m)) (hd : Pairwise (Disjoint on S))
    (hμ : ∀ m, μ (S m) = ENNReal.ofReal L) (hF : ∀ m, ∀ x ∈ S m, F x = c m)
    (hc : Summable c) :
    IntegrableOn F (⋃ m, S m) μ ∧
      ∫ x in ⋃ m, S m, F x ∂μ = (L : ℂ) * ∑' m, c m := by
  have hreal : ∀ m, μ.real (S m) = L := fun m => by
    rw [measureReal_def, hμ, ENNReal.toReal_ofReal hL]
  have hfin : ∀ m, μ (S m) ≠ ∞ := fun m => by
    rw [hμ]
    exact ENNReal.ofReal_ne_top
  have hi : ∀ m, IntegrableOn F (S m) μ := fun m =>
    (integrableOn_const (C := c m) (hfin m)).congr_fun
      (fun x hx => (hF m x hx).symm) (hm m)
  have hv : ∀ m, ∫ x in S m, F x ∂μ = (L : ℂ) * c m := fun m => by
    rw [setIntegral_congr_fun (g := fun _ => c m) (hm m) (hF m), setIntegral_const, hreal,
      Complex.real_smul]
  have hn : ∀ m, ∫ x in S m, ‖F x‖ ∂μ = L * ‖c m‖ := fun m => by
    rw [setIntegral_congr_fun (g := fun _ => ‖c m‖) (hm m)
      (fun x hx => congrArg norm (hF m x hx)), setIntegral_const, hreal, smul_eq_mul]
  have hs : Summable fun m => ∫ x in S m, ‖F x‖ ∂μ := by
    simp_rw [hn]
    exact hc.norm.mul_left L
  have hI := integrableOn_iUnion_of_summable_integral_norm hi hs
  refine ⟨hI, ?_⟩
  rw [integral_iUnion hm hd hI]
  simp_rw [hv]
  rw [tsum_mul_left]

end GeneralIntegral

section LocalTerm

variable (p : ℕ) [hp : Fact p.Prime]

noncomputable scoped instance unitsMeasurableSpace : MeasurableSpace ℚ_[p]ˣ := borel _

scoped instance unitsBorelSpace : BorelSpace ℚ_[p]ˣ := ⟨rfl⟩

def normShell (r : ℝ) : Set ℚ_[p]ˣ := {u | ‖(u : ℚ_[p])‖ = r}

theorem measurableSet_normShell (r : ℝ) : MeasurableSet (normShell p r) :=
  (isClosed_eq (continuous_norm.comp Units.continuous_val) continuous_const).measurableSet

theorem isOpen_unitShell : IsOpen (normShell p 1) := by
  have h : IsOpen (Metric.sphere (0 : ℚ_[p]) 1) := IsUltrametricDist.isOpen_sphere _ one_ne_zero
  have e : normShell p 1 = (Units.val : ℚ_[p]ˣ → ℚ_[p]) ⁻¹' Metric.sphere (0 : ℚ_[p]) 1 := by
    ext u
    simp [normShell]
  rw [e]
  exact h.preimage Units.continuous_val

theorem isCompact_unitShell : IsCompact (normShell p 1) := by
  let φ : ℤ_[p] →* ℚ_[p] := (PadicInt.Coe.ringHom (p := p) : ℤ_[p] →* ℚ_[p])
  have hφ : Continuous φ := continuous_subtype_val
  have e : normShell p 1 = Set.range (Units.map φ) := by
    ext u
    constructor
    · intro hu
      have hu' : ‖(u : ℚ_[p])‖ = 1 := hu
      exact ⟨PadicInt.mkUnits hu', Units.ext rfl⟩
    · rintro ⟨v, rfl⟩
      exact PadicInt.norm_units v
  rw [e]
  exact isCompact_range (Continuous.units_map φ hφ)

def unitShellCompacts : PositiveCompacts ℚ_[p]ˣ where
  carrier := normShell p 1
  isCompact' := isCompact_unitShell p
  interior_nonempty' := by
    rw [(isOpen_unitShell p).interior_eq]
    exact ⟨1, by simp [normShell]⟩

noncomputable def connesHaar : Measure ℚ_[p]ˣ :=
  ENNReal.ofReal (Real.log p) • Measure.haarMeasure (unitShellCompacts p)

theorem one_lt_cast : (1 : ℝ) < p := mod_cast hp.out.one_lt

theorem log_pos : 0 < Real.log p := Real.log_pos (one_lt_cast p)

instance isHaarMeasure_connesHaar : (connesHaar p).IsHaarMeasure :=
  Measure.IsHaarMeasure.smul _ (ENNReal.ofReal_pos.2 (log_pos p)).ne' ENNReal.ofReal_ne_top

theorem connesHaar_unitShell :
    connesHaar p (normShell p 1) = ENNReal.ofReal (Real.log p) := by
  have h : Measure.haarMeasure (unitShellCompacts p) (normShell p 1) = 1 :=
    Measure.haarMeasure_self (K₀ := unitShellCompacts p)
  rw [connesHaar, Measure.smul_apply, h, smul_eq_mul, mul_one]

theorem connesHaar_normShell_zpow (k : ℤ) :
    connesHaar p (normShell p ((p : ℝ) ^ k)) = ENNReal.ofReal (Real.log p) := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have hr0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have e : normShell p ((p : ℝ) ^ k) =
      (fun u => Units.mk0 ((p : ℚ_[p]) ^ k) (zpow_ne_zero k hp0) * u) ⁻¹' normShell p 1 := by
    ext u
    simp only [normShell, mem_ofPred_eq, mem_preimage, Units.val_mul, Units.val_mk0, norm_mul,
      Padic.norm_p_zpow]
    rw [zpow_neg, inv_mul_eq_one₀ (zpow_ne_zero k hr0)]
    exact eq_comm
  rw [e, measure_preimage_mul, connesHaar_unitShell]

theorem connesHaar_normShell_pow (n : ℕ) :
    connesHaar p (normShell p ((p : ℝ) ^ n)) = ENNReal.ofReal (Real.log p) := by
  have h := connesHaar_normShell_zpow p (n : ℤ)
  rwa [zpow_natCast] at h

theorem connesHaar_normShell_inv_pow (n : ℕ) :
    connesHaar p (normShell p ((p : ℝ) ^ n)⁻¹) = ENNReal.ofReal (Real.log p) := by
  have h := connesHaar_normShell_zpow p (-(n : ℤ))
  rwa [zpow_neg, zpow_natCast] at h

variable {p}

theorem norm_one_sub_of_norm_lt_one {u : ℚ_[p]} (h : ‖u‖ < 1) : ‖1 - u‖ = 1 := by
  have hne : ‖(1 : ℚ_[p])‖ ≠ ‖-u‖ := by
    rw [norm_one, norm_neg]
    exact h.ne'
  rw [sub_eq_add_neg, Padic.add_eq_max_of_ne hne, norm_one, norm_neg, max_eq_left h.le]

theorem norm_one_sub_of_one_lt_norm {u : ℚ_[p]} (h : 1 < ‖u‖) : ‖1 - u‖ = ‖u‖ := by
  have hne : ‖(1 : ℚ_[p])‖ ≠ ‖-u‖ := by
    rw [norm_one, norm_neg]
    exact h.ne
  rw [sub_eq_add_neg, Padic.add_eq_max_of_ne hne, norm_one, norm_neg, max_eq_right h.le]

variable (p)

noncomputable def localIntegrand (f : ℝ → ℂ) (u : ℚ_[p]ˣ) : ℂ :=
  f ‖((u⁻¹ : ℚ_[p]ˣ) : ℚ_[p])‖ / ((‖1 - (u : ℚ_[p])‖ : ℝ) : ℂ)

noncomputable def nonUnitLocalTerm (f : ℝ → ℂ) : ℂ :=
  ∫ u in {u : ℚ_[p]ˣ | ‖(u : ℚ_[p])‖ ≠ 1}, localIntegrand p f u ∂(connesHaar p)

theorem one_lt_pow_succ (m : ℕ) : (1 : ℝ) < (p : ℝ) ^ (m + 1) :=
  one_lt_pow₀ (one_lt_cast p) (Nat.succ_ne_zero m)

theorem nonUnits_eq_union :
    {u : ℚ_[p]ˣ | ‖(u : ℚ_[p])‖ ≠ 1} =
      (⋃ m : ℕ, normShell p ((p : ℝ) ^ (m + 1))⁻¹) ∪
        ⋃ m : ℕ, normShell p ((p : ℝ) ^ (m + 1)) := by
  ext u
  simp only [mem_ofPred_eq, mem_union, mem_iUnion, normShell]
  constructor
  · intro hu
    have hv := Padic.norm_eq_zpow_neg_valuation (p := p) u.ne_zero
    rcases lt_trichotomy (Padic.valuation (u : ℚ_[p])) 0 with h | h | h
    · right
      obtain ⟨m, hm⟩ : ∃ m : ℕ, -Padic.valuation (u : ℚ_[p]) = ((m + 1 : ℕ) : ℤ) :=
        ⟨(-Padic.valuation (u : ℚ_[p]) - 1).toNat, by omega⟩
      exact ⟨m, by rw [hv, hm, zpow_natCast]⟩
    · exact absurd (by rw [hv, h, neg_zero, zpow_zero]) hu
    · left
      obtain ⟨m, hm⟩ : ∃ m : ℕ, Padic.valuation (u : ℚ_[p]) = ((m + 1 : ℕ) : ℤ) :=
        ⟨(Padic.valuation (u : ℚ_[p]) - 1).toNat, by omega⟩
      exact ⟨m, by rw [hv, hm, zpow_neg, zpow_natCast]⟩
  · rintro (⟨m, hm⟩ | ⟨m, hm⟩)
    · rw [hm]
      exact (inv_lt_one_of_one_lt₀ (one_lt_pow_succ p m)).ne
    · rw [hm]
      exact (one_lt_pow_succ p m).ne'

theorem pow_succ_injective : Injective fun m : ℕ => (p : ℝ) ^ (m + 1) := fun a b h =>
  Nat.succ_injective (pow_right_injective₀ (zero_lt_one.trans (one_lt_cast p))
    (one_lt_cast p).ne' h)

theorem disjoint_normShell {r s : ℝ} (h : r ≠ s) : Disjoint (normShell p r) (normShell p s) :=
  Set.disjoint_left.2 fun _ hr hs => h (hr.symm.trans hs)

theorem localIntegrand_of_mem_inv_shell (f : ℝ → ℂ) (m : ℕ) (u : ℚ_[p]ˣ)
    (hu : u ∈ normShell p ((p : ℝ) ^ (m + 1))⁻¹) :
    localIntegrand p f u = f ((p : ℝ) ^ (m + 1)) := by
  have hu' : ‖(u : ℚ_[p])‖ = ((p : ℝ) ^ (m + 1))⁻¹ := hu
  have hlt : ‖(u : ℚ_[p])‖ < 1 := by
    rw [hu']
    exact inv_lt_one_of_one_lt₀ (one_lt_pow_succ p m)
  rw [localIntegrand, norm_one_sub_of_norm_lt_one hlt, Units.val_inv_eq_inv_val, norm_inv, hu',
    inv_inv, Complex.ofReal_one, div_one]

theorem localIntegrand_of_mem_shell (f : ℝ → ℂ) (m : ℕ) (u : ℚ_[p]ˣ)
    (hu : u ∈ normShell p ((p : ℝ) ^ (m + 1))) :
    localIntegrand p f u =
      ((((p : ℝ) ^ (m + 1))⁻¹ : ℝ) : ℂ) * f ((p : ℝ) ^ (m + 1))⁻¹ := by
  have hu' : ‖(u : ℚ_[p])‖ = (p : ℝ) ^ (m + 1) := hu
  have hlt : 1 < ‖(u : ℚ_[p])‖ := by
    rw [hu']
    exact one_lt_pow_succ p m
  rw [localIntegrand, norm_one_sub_of_one_lt_norm hlt, Units.val_inv_eq_inv_val, norm_inv, hu',
    Complex.ofReal_inv, div_eq_inv_mul]

theorem nonUnitLocalTerm_eq (f : ℝ → ℂ)
    (h₁ : Summable fun m : ℕ => f ((p : ℝ) ^ (m + 1)))
    (h₂ : Summable fun m : ℕ =>
      ((((p : ℝ) ^ (m + 1))⁻¹ : ℝ) : ℂ) * f ((p : ℝ) ^ (m + 1))⁻¹) :
    IntegrableOn (localIntegrand p f) {u : ℚ_[p]ˣ | ‖(u : ℚ_[p])‖ ≠ 1} (connesHaar p) ∧
      nonUnitLocalTerm p f = (Real.log p : ℂ) *
        (∑' m : ℕ, f ((p : ℝ) ^ (m + 1)) +
          ∑' m : ℕ, ((((p : ℝ) ^ (m + 1))⁻¹ : ℝ) : ℂ) * f ((p : ℝ) ^ (m + 1))⁻¹) := by
  obtain ⟨hi₁, he₁⟩ := integral_iUnion_of_const (μ := connesHaar p)
    (S := fun m : ℕ => normShell p ((p : ℝ) ^ (m + 1))⁻¹) (F := localIntegrand p f)
    (log_pos p).le (fun m => measurableSet_normShell p _)
    (fun a b hab => disjoint_normShell p
      fun h => hab (pow_succ_injective p (inv_injective h)))
    (fun m => connesHaar_normShell_inv_pow p (m + 1))
    (localIntegrand_of_mem_inv_shell p f) h₁
  obtain ⟨hi₂, he₂⟩ := integral_iUnion_of_const (μ := connesHaar p)
    (S := fun m : ℕ => normShell p ((p : ℝ) ^ (m + 1))) (F := localIntegrand p f)
    (log_pos p).le (fun m => measurableSet_normShell p _)
    (fun a b hab => disjoint_normShell p fun h => hab (pow_succ_injective p h))
    (fun m => connesHaar_normShell_pow p (m + 1))
    (localIntegrand_of_mem_shell p f) h₂
  have hdisj : Disjoint (⋃ m : ℕ, normShell p ((p : ℝ) ^ (m + 1))⁻¹)
      (⋃ m : ℕ, normShell p ((p : ℝ) ^ (m + 1))) := by
    rw [Set.disjoint_iUnion_left]
    intro a
    rw [Set.disjoint_iUnion_right]
    intro b
    exact disjoint_normShell p
      ((inv_lt_one_of_one_lt₀ (one_lt_pow_succ p a)).trans (one_lt_pow_succ p b)).ne
  rw [nonUnitLocalTerm, nonUnits_eq_union]
  refine ⟨hi₁.union hi₂, ?_⟩
  rw [setIntegral_union hdisj (MeasurableSet.iUnion fun m => measurableSet_normShell p _) hi₁ hi₂,
    he₁, he₂, mul_add]

theorem nonUnitLocalTerm_indicator :
    nonUnitLocalTerm p (Set.indicator {(p : ℝ)} fun _ => (1 : ℂ)) = (Real.log p : ℂ) := by
  have h1 : ∀ m : ℕ, m ≠ 0 →
      Set.indicator {(p : ℝ)} (fun _ => (1 : ℂ)) ((p : ℝ) ^ (m + 1)) = 0 := fun m hm =>
    Set.indicator_of_notMem (fun h => hm (pow_succ_injective p
      (show (p : ℝ) ^ (m + 1) = (p : ℝ) ^ (0 + 1) by
        rw [zero_add, pow_one]
        exact h))) _
  have h2 : ∀ m : ℕ, ((((p : ℝ) ^ (m + 1))⁻¹ : ℝ) : ℂ) *
      Set.indicator {(p : ℝ)} (fun _ => (1 : ℂ)) ((p : ℝ) ^ (m + 1))⁻¹ = 0 := fun m => by
    have hne : ((p : ℝ) ^ (m + 1))⁻¹ ∉ ({(p : ℝ)} : Set ℝ) := fun h =>
      ((inv_lt_one_of_one_lt₀ (one_lt_pow_succ p m)).trans (one_lt_cast p)).ne h
    rw [Set.indicator_of_notMem hne, mul_zero]
  have hs1 : Summable fun m : ℕ =>
      Set.indicator {(p : ℝ)} (fun _ => (1 : ℂ)) ((p : ℝ) ^ (m + 1)) :=
    summable_of_ne_finset_zero (s := {0}) fun m hm => h1 m (by simpa using hm)
  have hs2 : Summable fun m : ℕ => ((((p : ℝ) ^ (m + 1))⁻¹ : ℝ) : ℂ) *
      Set.indicator {(p : ℝ)} (fun _ => (1 : ℂ)) ((p : ℝ) ^ (m + 1))⁻¹ := by
    simp_rw [h2]
    exact summable_zero
  rw [(nonUnitLocalTerm_eq p _ hs1 hs2).2, tsum_eq_single 0 h1, tsum_congr h2, tsum_zero,
    add_zero, zero_add, pow_one, Set.indicator_of_mem (Set.mem_singleton _), mul_one]

end LocalTerm

section PrimeSum

theorem vonMangoldt_primePow_mul (G : ℕ → ℂ) (p : Nat.Primes) (m : ℕ) :
    ((Λ ((p : ℕ) ^ (m + 1)) : ℝ) : ℂ) * G ((p : ℕ) ^ (m + 1)) =
      (Real.log (p : ℕ) : ℂ) * G ((p : ℕ) ^ (m + 1)) := by
  rw [ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero m),
    ArithmeticFunction.vonMangoldt_apply_prime p.2]

theorem summable_primePow {G : ℕ → ℂ} (hG : Summable fun n : ℕ => ((Λ n : ℝ) : ℂ) * G n)
    (p : Nat.Primes) : Summable fun m : ℕ => G ((p : ℕ) ^ (m + 1)) := by
  have hinj : Injective fun m : ℕ => (p : ℕ) ^ (m + 1) := fun a b h =>
    Nat.succ_injective (Nat.pow_right_injective p.2.two_le h)
  have h : Summable fun m : ℕ => (Real.log (p : ℕ) : ℂ) * G ((p : ℕ) ^ (m + 1)) :=
    (summable_congr (vonMangoldt_primePow_mul G p)).1 (hG.comp_injective hinj)
  have hlog : (Real.log (p : ℕ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.log_pos (mod_cast p.2.one_lt)).ne'
  exact (summable_mul_left_iff hlog).1 h

theorem hasSum_primes_vonMangoldt {G : ℕ → ℂ}
    (hG : Summable fun n : ℕ => ((Λ n : ℝ) : ℂ) * G n) :
    HasSum (fun p : Nat.Primes => (Real.log (p : ℕ) : ℂ) * ∑' m : ℕ, G ((p : ℕ) ^ (m + 1)))
      (∑' n : ℕ, ((Λ n : ℝ) : ℂ) * G n) := by
  let F : ℕ → ℂ := fun n => ((Λ n : ℝ) : ℂ) * G n
  have hsupp : support F ⊆ {n : ℕ | IsPrimePow n} := fun n hn => by
    by_contra h
    refine hn ?_
    change ((Λ n : ℝ) : ℂ) * G n = 0
    rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.2 h, Complex.ofReal_zero, zero_mul]
  have h1 : HasSum (fun n : {n : ℕ // IsPrimePow n} => F n) (∑' n : ℕ, F n) :=
    (hasSum_subtype_iff_of_support_subset hsupp).2 hG.hasSum
  have h2 : HasSum (fun x : Nat.Primes × ℕ => F (Nat.Primes.prodNatEquiv x)) (∑' n : ℕ, F n) :=
    Nat.Primes.prodNatEquiv.hasSum_iff.2 h1
  refine h2.prod_fiberwise fun p => ?_
  have e : (fun m : ℕ => F (Nat.Primes.prodNatEquiv (p, m))) =
      fun m : ℕ => (Real.log (p : ℕ) : ℂ) * G ((p : ℕ) ^ (m + 1)) := funext fun m => by
    rw [Nat.Primes.coe_prodNatEquiv_apply]
    exact vonMangoldt_primePow_mul G p m
  rw [e]
  exact (summable_primePow hG p).hasSum.mul_left _

noncomputable def primeTerm (p : Nat.Primes) (f : ℝ → ℂ) : ℂ :=
  haveI : Fact (p : ℕ).Prime := ⟨p.2⟩
  nonUnitLocalTerm (p : ℕ) f

theorem primeTerm_eq (f : ℝ → ℂ) (p : Nat.Primes)
    (h₁ : Summable fun m : ℕ => f (((p : ℕ) : ℝ) ^ (m + 1)))
    (h₂ : Summable fun m : ℕ =>
      (((((p : ℕ) : ℝ) ^ (m + 1))⁻¹ : ℝ) : ℂ) * f (((p : ℕ) : ℝ) ^ (m + 1))⁻¹) :
    primeTerm p f = (Real.log (p : ℕ) : ℂ) * (∑' m : ℕ, f (((p : ℕ) : ℝ) ^ (m + 1)) +
      ∑' m : ℕ, (((((p : ℕ) : ℝ) ^ (m + 1))⁻¹ : ℝ) : ℂ) * f (((p : ℕ) : ℝ) ^ (m + 1))⁻¹) :=
  haveI : Fact (p : ℕ).Prime := ⟨p.2⟩
  (nonUnitLocalTerm_eq (p : ℕ) f h₁ h₂).2

theorem hasSum_primeTerm_eq_vonMangoldt (f : ℝ → ℂ)
    (h₁ : Summable fun n : ℕ => ((Λ n : ℝ) : ℂ) * f n)
    (h₂ : Summable fun n : ℕ => ((Λ n : ℝ) : ℂ) * ((((n : ℝ)⁻¹ : ℝ) : ℂ) * f (n : ℝ)⁻¹)) :
    HasSum (fun p : Nat.Primes => primeTerm p f)
      (∑' n : ℕ, ((Λ n : ℝ) : ℂ) * (f n + (((n : ℝ)⁻¹ : ℝ) : ℂ) * f (n : ℝ)⁻¹)) := by
  have hs := (hasSum_primes_vonMangoldt h₁).add (hasSum_primes_vonMangoldt h₂)
  have hr : (∑' n : ℕ, ((Λ n : ℝ) : ℂ) * (f n + (((n : ℝ)⁻¹ : ℝ) : ℂ) * f (n : ℝ)⁻¹)) =
      (∑' n : ℕ, ((Λ n : ℝ) : ℂ) * f n) +
        ∑' n : ℕ, ((Λ n : ℝ) : ℂ) * ((((n : ℝ)⁻¹ : ℝ) : ℂ) * f (n : ℝ)⁻¹) := by
    rw [← h₁.tsum_add h₂]
    exact tsum_congr fun n => mul_add _ _ _
  rw [hr]
  convert! hs using 1
  funext p
  have s₁ := summable_primePow h₁ p
  have s₂ := summable_primePow h₂ p
  simp only [Nat.cast_pow] at s₁ s₂ ⊢
  rw [primeTerm_eq f p s₁ s₂, mul_add]

theorem exists_bound_of_hasCompactSupport {f : ℝ → ℂ} (hf : HasCompactSupport f)
    (h0 : tsupport f ⊆ Ioi 0) : ∃ N : ℕ, ∀ x : ℝ, (N : ℝ) ≤ x → f x = 0 ∧ f x⁻¹ = 0 := by
  have hK : IsCompact (tsupport f) := hf
  have hc : ContinuousOn (fun x : ℝ => x⁻¹) (tsupport f) :=
    continuousOn_inv₀.mono fun x hx => (show (0 : ℝ) < x from h0 hx).ne'
  obtain ⟨B, hB⟩ := hK.bddAbove
  obtain ⟨C, hC⟩ := (hK.image_of_continuousOn hc).bddAbove
  obtain ⟨N, hN⟩ := exists_nat_gt (max B C)
  refine ⟨N, fun x hx => ⟨?_, ?_⟩⟩
  · refine image_eq_zero_of_notMem_tsupport fun h => ?_
    exact absurd (hB h) (not_le.2 ((le_max_left B C).trans_lt (hN.trans_le hx)))
  · refine image_eq_zero_of_notMem_tsupport fun h => ?_
    have hx' : x ≤ C := hC ⟨x⁻¹, h, inv_inv x⟩
    exact absurd hx' (not_le.2 ((le_max_right B C).trans_lt (hN.trans_le hx)))

theorem hasSum_primeTerm_of_hasCompactSupport {f : ℝ → ℂ} (hf : HasCompactSupport f)
    (h0 : tsupport f ⊆ Ioi 0) :
    ∃ N : ℕ, (∀ p : Nat.Primes, N ≤ (p : ℕ) → primeTerm p f = 0) ∧
      HasSum (fun p : Nat.Primes => primeTerm p f)
        (∑ n ∈ Finset.range N,
          ((Λ n : ℝ) : ℂ) * (f n + (((n : ℝ)⁻¹ : ℝ) : ℂ) * f (n : ℝ)⁻¹)) := by
  obtain ⟨N, hN⟩ := exists_bound_of_hasCompactSupport hf h0
  have hz : ∀ n ∉ Finset.range N, f (n : ℝ) = 0 ∧ f (n : ℝ)⁻¹ = 0 := fun n hn =>
    hN n (Nat.cast_le.2 (by simpa using hn))
  refine ⟨N, fun p hp => ?_, ?_⟩
  · have hpow : ∀ m : ℕ, (N : ℝ) ≤ ((p : ℕ) : ℝ) ^ (m + 1) := fun m => by
      have h : N ≤ (p : ℕ) ^ (m + 1) := hp.trans (Nat.le_self_pow (Nat.succ_ne_zero m) _)
      exact_mod_cast h
    have e₁ : ∀ m : ℕ, f (((p : ℕ) : ℝ) ^ (m + 1)) = 0 := fun m => (hN _ (hpow m)).1
    have e₂ : ∀ m : ℕ,
        (((((p : ℕ) : ℝ) ^ (m + 1))⁻¹ : ℝ) : ℂ) * f (((p : ℕ) : ℝ) ^ (m + 1))⁻¹ = 0 :=
      fun m => by rw [(hN _ (hpow m)).2, mul_zero]
    have s₁ : Summable fun m : ℕ => f (((p : ℕ) : ℝ) ^ (m + 1)) :=
      (summable_congr e₁).2 summable_zero
    have s₂ : Summable fun m : ℕ =>
        (((((p : ℕ) : ℝ) ^ (m + 1))⁻¹ : ℝ) : ℂ) * f (((p : ℕ) : ℝ) ^ (m + 1))⁻¹ :=
      (summable_congr e₂).2 summable_zero
    rw [primeTerm_eq f p s₁ s₂, tsum_congr e₁, tsum_congr e₂, tsum_zero, add_zero, mul_zero]
  · have t₁ : Summable fun n : ℕ => ((Λ n : ℝ) : ℂ) * f n :=
      summable_of_ne_finset_zero (s := Finset.range N) fun n hn => by rw [(hz n hn).1, mul_zero]
    have t₂ : Summable fun n : ℕ =>
        ((Λ n : ℝ) : ℂ) * ((((n : ℝ)⁻¹ : ℝ) : ℂ) * f (n : ℝ)⁻¹) :=
      summable_of_ne_finset_zero (s := Finset.range N) fun n hn => by
        rw [(hz n hn).2, mul_zero, mul_zero]
    have hs := hasSum_primeTerm_eq_vonMangoldt f t₁ t₂
    rwa [tsum_eq_sum (s := Finset.range N) fun n hn => by
      rw [(hz n hn).1, (hz n hn).2, mul_zero, add_zero, mul_zero]] at hs

end PrimeSum

section Zeta

noncomputable def truncatedPower (s : ℂ) (x : ℝ) : ℂ :=
  if 1 ≤ x then (x : ℂ) ^ (-s) else 0

theorem vonMangoldt_mul_truncatedPower (s : ℂ) (n : ℕ) :
    ((Λ n : ℝ) : ℂ) * truncatedPower s n =
      LSeries.term (fun k : ℕ => ((Λ k : ℝ) : ℂ)) s n := by
  have h0 : ((Λ 0 : ℝ) : ℂ) = 0 := by simp
  rw [LSeries.term_def₀ (f := fun k : ℕ => ((Λ k : ℝ) : ℂ)) h0]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [h0, zero_mul, zero_mul]
  · have h1 : (1 : ℝ) ≤ n := mod_cast hn
    simp only [truncatedPower]
    rw [if_pos h1, Complex.ofReal_natCast]

theorem vonMangoldt_mul_truncatedPower_inv (s : ℂ) (n : ℕ) :
    ((Λ n : ℝ) : ℂ) * ((((n : ℝ)⁻¹ : ℝ) : ℂ) * truncatedPower s (n : ℝ)⁻¹) = 0 := by
  by_cases h : IsPrimePow n
  · have h1 : (1 : ℝ) < n := mod_cast h.one_lt
    have h2 : ¬ (1 : ℝ) ≤ (n : ℝ)⁻¹ := not_le.2 (inv_lt_one_of_one_lt₀ h1)
    simp only [truncatedPower]
    rw [if_neg h2, mul_zero, mul_zero]
  · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.2 h, Complex.ofReal_zero, zero_mul]

theorem hasSum_primeTerm_truncatedPower {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun p : Nat.Primes => primeTerm p (truncatedPower s))
      (-deriv riemannZeta s / riemannZeta s) := by
  have hsum : Summable (LSeries.term (fun k : ℕ => ((Λ k : ℝ) : ℂ)) s) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have h₁ : Summable fun n : ℕ => ((Λ n : ℝ) : ℂ) * truncatedPower s n :=
    (summable_congr (vonMangoldt_mul_truncatedPower s)).2 hsum
  have h₂ : Summable fun n : ℕ =>
      ((Λ n : ℝ) : ℂ) * ((((n : ℝ)⁻¹ : ℝ) : ℂ) * truncatedPower s (n : ℝ)⁻¹) :=
    (summable_congr (vonMangoldt_mul_truncatedPower_inv s)).2 summable_zero
  have h := hasSum_primeTerm_eq_vonMangoldt (truncatedPower s) h₁ h₂
  have e : (∑' n : ℕ, ((Λ n : ℝ) : ℂ) * (truncatedPower s n +
      (((n : ℝ)⁻¹ : ℝ) : ℂ) * truncatedPower s (n : ℝ)⁻¹)) =
      LSeries (fun k : ℕ => ((Λ k : ℝ) : ℂ)) s := by
    refine tsum_congr fun n => ?_
    rw [mul_add, vonMangoldt_mul_truncatedPower_inv, add_zero, vonMangoldt_mul_truncatedPower]
  rw [e, ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs] at h
  exact h

theorem hasSum_primes_neg_logDeriv_zeta {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun p : Nat.Primes => (Real.log (p : ℕ) : ℂ) *
        ∑' m : ℕ, (((p : ℕ) ^ (m + 1) : ℕ) : ℂ) ^ (-s))
      (-deriv riemannZeta s / riemannZeta s) := by
  have e : ∀ n : ℕ, ((Λ n : ℝ) : ℂ) * (n : ℂ) ^ (-s) =
      LSeries.term (fun k : ℕ => ((Λ k : ℝ) : ℂ)) s n := fun n =>
    (LSeries.term_def₀ (f := fun k : ℕ => ((Λ k : ℝ) : ℂ)) (by simp) s n).symm
  have h := hasSum_primes_vonMangoldt (G := fun n : ℕ => (n : ℂ) ^ (-s))
    ((summable_congr e).2 (ArithmeticFunction.LSeriesSummable_vonMangoldt hs))
  rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
  rw [tsum_congr e] at h
  exact h

end Zeta

assert_no_sorry nonUnitLocalTerm_eq
assert_no_sorry nonUnitLocalTerm_indicator
assert_no_sorry hasSum_primeTerm_eq_vonMangoldt
assert_no_sorry hasSum_primeTerm_of_hasCompactSupport
assert_no_sorry hasSum_primeTerm_truncatedPower
assert_no_sorry hasSum_primes_neg_logDeriv_zeta
assert_pure_kernel nonUnitLocalTerm_eq
assert_pure_kernel nonUnitLocalTerm_indicator
assert_pure_kernel hasSum_primeTerm_eq_vonMangoldt
assert_pure_kernel hasSum_primeTerm_of_hasCompactSupport
assert_pure_kernel hasSum_primeTerm_truncatedPower
assert_pure_kernel hasSum_primes_neg_logDeriv_zeta

end PhysProof.RiemannHypothesis.PrimeSideTrace
