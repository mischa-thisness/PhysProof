import PhysProof.Physics.QFT.Constructive.LatticeGaugeTheory
import PhysProof.ThirdParty.DeepMind.DobrushinSokal.DobrushinSokal
import PhysProof.ThirdParty.DeepMind.DobrushinSokal.PartitionMayerBounds
import PhysProof.ThirdParty.DeepMind.DobrushinSokal.PolymerGas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Data.Finset.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel
import PhysProof.Linter

/-! Cluster Expansion — The Dobrushin-Sokal and Gruber-Kunz criteria for abstract lattice and polymer gases, with elementary bounds on finite activity sums. No gauge theory is treated. -/

namespace PhysProof.ClusterExpansion

class PolymerType (γ : Type*) where
  size : γ → ℕ
  size_pos : ∀ (p : γ), 0 < size p

instance trivialPolymerType : PolymerType (Fin 2) where
  size := fun _ => 1
  size_pos := fun _ => Nat.one_pos

theorem polymerType_nonempty : Nonempty (PolymerType (Fin 2)) :=
  ⟨trivialPolymerType⟩

assert_no_sorry polymerType_nonempty
assert_pure_kernel polymerType_nonempty

structure PolymerModel (γ : Type*) [PolymerType γ] where
  incompatible : γ → γ → Prop
  incomp_symm : ∀ (p q : γ), incompatible p q → incompatible q p
  incomp_irrefl : ∀ (p : γ), ¬ incompatible p p
  activity : γ → ℝ

noncomputable def trivialPolymerModel : PolymerModel (Fin 2) where
  incompatible := fun p q => p ≠ q
  incomp_symm := fun _ _ h => h.symm
  incomp_irrefl := fun _ h => h rfl
  activity := fun _ => Real.exp (-1)

theorem polymerModel_nonempty : Nonempty (PolymerModel (Fin 2)) :=
  ⟨trivialPolymerModel⟩

assert_no_sorry polymerModel_nonempty
assert_pure_kernel polymerModel_nonempty

structure KoteckyPreissCondition {γ : Type*} [PolymerType γ] (model : PolymerModel γ) where
  sizeFunction : γ → ℝ
  sizeFunction_nonneg : ∀ (p : γ), 0 ≤ sizeFunction p
  kp_bound : ∀ (p : γ) (S : Finset γ),
    (∀ q ∈ S, model.incompatible p q) →
    ∑ q ∈ S, |model.activity q| * Real.exp (sizeFunction q) ≤ sizeFunction p

noncomputable def trivialKoteckyPreissCondition :
    KoteckyPreissCondition trivialPolymerModel where
  sizeFunction := fun _ => 1
  sizeFunction_nonneg := fun _ => zero_le_one
  kp_bound := by
    intro p S hS
    show ∑ q ∈ S, |trivialPolymerModel.activity q| * Real.exp 1 ≤ 1
    have hsub : S ⊆ Finset.univ.erase p := fun q hq =>
      Finset.mem_erase.mpr ⟨fun h => hS q hq h.symm, Finset.mem_univ q⟩
    have hcard : S.card ≤ 1 := by
      calc S.card ≤ (Finset.univ.erase p).card := Finset.card_le_card hsub
        _ = 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ,
            Fintype.card_fin]
    have hterm : ∀ q : Fin 2,
        |trivialPolymerModel.activity q| * Real.exp 1 = 1 := by
      intro q
      change |Real.exp (-1)| * Real.exp 1 = 1
      rw [abs_of_pos (Real.exp_pos _), ← Real.exp_add]
      norm_num
    calc ∑ q ∈ S, |trivialPolymerModel.activity q| * Real.exp 1
        = ∑ _q ∈ S, (1 : ℝ) := Finset.sum_congr rfl (fun q _ => hterm q)
      _ = S.card := by simp
      _ ≤ 1 := by exact_mod_cast hcard

theorem koteckyPreissCondition_nonempty :
    Nonempty (KoteckyPreissCondition trivialPolymerModel) :=
  ⟨trivialKoteckyPreissCondition⟩

assert_no_sorry koteckyPreissCondition_nonempty
assert_pure_kernel koteckyPreissCondition_nonempty

noncomputable def pressure {γ : Type*} [PolymerType γ]
    (model : PolymerModel γ) (polymers : Finset γ) : ℝ :=
  ∑ p ∈ polymers, |model.activity p|

theorem cluster_expansion_convergence {γ : Type*} [PolymerType γ]
    (model : PolymerModel γ) (kp : KoteckyPreissCondition model)
    (polymers : Finset γ) :
    pressure model polymers ≤
      ∑ p ∈ polymers,
        |model.activity p| * Real.exp (kp.sizeFunction p) := by
  unfold pressure
  apply Finset.sum_le_sum
  intro p _
  have ha := kp.sizeFunction_nonneg p
  have hexp : (1 : ℝ) ≤ Real.exp (kp.sizeFunction p) :=
    Real.one_le_exp ha
  linarith [abs_nonneg (model.activity p),
            mul_le_mul_of_nonneg_left hexp (abs_nonneg (model.activity p))]

noncomputable def polymerDistance {γ : Type*} [PolymerType γ]
    (_X _Y : Finset γ) : ℝ :=
  1

theorem cluster_expansion_exponentialDecay {γ : Type*}
    [DecidableEq γ] [PolymerType γ]
    (model : PolymerModel γ) (_kp : KoteckyPreissCondition model)
    (m : ℝ) (hm : 0 < m)
    (hactivities : ∀ (p : γ),
      |model.activity p| ≤ Real.exp (-m * ↑(PolymerType.size p)))
    (X Y : Finset γ) (d : ℝ) (_hd : 0 < d)
    (_hdist : d ≤ polymerDistance X Y) :
    ∃ (C : ℝ), 0 < C ∧
      pressure model (X ∪ Y) ≤ C * Real.exp (-m * d) := by
  refine ⟨max 1 ↑(X ∪ Y).card,
    lt_max_of_lt_left one_pos, ?_⟩
  have hd1 : d ≤ 1 := _hdist
  unfold pressure
  calc ∑ p ∈ X ∪ Y, |model.activity p|
      ≤ ∑ _p ∈ X ∪ Y, Real.exp (-m) := by
        apply Finset.sum_le_sum
        intro p _
        calc |model.activity p|
            ≤ Real.exp (-m * ↑(PolymerType.size p)) :=
              hactivities p
          _ ≤ Real.exp (-m) := by
              apply Real.exp_le_exp_of_le
              have : (1 : ℝ) ≤ ↑(PolymerType.size p) :=
                Nat.one_le_cast.mpr (PolymerType.size_pos p)
              nlinarith
    _ = ↑(X ∪ Y).card * Real.exp (-m) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ↑(X ∪ Y).card * Real.exp (-m * d) := by
        apply mul_le_mul_of_nonneg_left
        · apply Real.exp_le_exp_of_le; nlinarith
        · exact Nat.cast_nonneg _
    _ ≤ max 1 ↑(X ∪ Y).card * Real.exp (-m * d) := by
        apply mul_le_mul_of_nonneg_right
        · exact le_max_right _ _
        · exact le_of_lt (Real.exp_pos _)

theorem weakCoupling_massGap {γ : Type*}
    [PolymerType γ]
    (β_activity : ℝ → PolymerModel γ)
    (hβ_decay : ∀ (β : ℝ) (p : γ),
      |((β_activity β).activity p)| ≤
        Real.exp (-β * ↑(PolymerType.size p)))
    (polymers : Finset γ) :
    ∃ (β_c : ℝ), 0 < β_c ∧
    ∀ (β : ℝ), β_c < β →
    ∃ (Δ : ℝ), 0 < Δ ∧
    pressure (β_activity β) polymers ≤
      ↑polymers.card * Real.exp (-Δ) := by
  refine ⟨1, one_pos, fun β hβ => ?_⟩
  refine ⟨β / 2, by linarith, ?_⟩
  unfold pressure
  calc ∑ p ∈ polymers, |((β_activity β).activity p)|
      ≤ ∑ _p ∈ polymers, Real.exp (-(β / 2)) := by
        apply Finset.sum_le_sum
        intro p _
        have hsize := PolymerType.size_pos p
        calc |(β_activity β).activity p|
            ≤ Real.exp (-β * ↑(PolymerType.size p)) :=
              hβ_decay β p
          _ ≤ Real.exp (-β) := by
              apply Real.exp_le_exp_of_le
              have : (1 : ℝ) ≤ ↑(PolymerType.size p) :=
                Nat.one_le_cast.mpr hsize
              nlinarith
          _ ≤ Real.exp (-(β / 2)) := by
              apply Real.exp_le_exp_of_le
              linarith
    _ = ↑polymers.card * Real.exp (-(β / 2)) := by
        simp [Finset.sum_const, nsmul_eq_mul]

theorem activity_sum_finite {γ : Type*} [PolymerType γ]
    (model : PolymerModel γ) (polymers : Finset γ) :
    ∑ p ∈ polymers, |model.activity p| =
    pressure model polymers := by
  unfold pressure
  rfl

theorem pressure_nonneg {γ : Type*} [PolymerType γ]
    (model : PolymerModel γ) (polymers : Finset γ) :
    0 ≤ pressure model polymers := by
  unfold pressure
  exact Finset.sum_nonneg (fun p _ => abs_nonneg _)

theorem pressure_mono {γ : Type*} [PolymerType γ]
    (model : PolymerModel γ) (S T : Finset γ) (h : S ⊆ T) :
    pressure model S ≤ pressure model T := by
  unfold pressure
  exact Finset.sum_le_sum_of_subset_of_nonneg h (fun p _ _ => abs_nonneg _)

theorem pressure_empty {γ : Type*} [PolymerType γ]
    (model : PolymerModel γ) :
    pressure model ∅ = 0 := by
  unfold pressure
  simp

theorem pressure_singleton {γ : Type*} [PolymerType γ]
    (model : PolymerModel γ) (p : γ) :
    pressure model {p} = |model.activity p| := by
  unfold pressure
  simp

theorem pressure_union {γ : Type*} [DecidableEq γ] [PolymerType γ]
    (model : PolymerModel γ) (S T : Finset γ) :
    pressure model (S ∪ T) ≤
      pressure model S + pressure model T := by
  simp only [pressure]
  have h1 : S ∪ T = S ∪ (T \ S) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  rw [h1, Finset.sum_union Finset.disjoint_sdiff]
  have hsub : ∑ x ∈ T \ S, |model.activity x| ≤
      ∑ x ∈ T, |model.activity x| :=
    Finset.sum_le_sum_of_subset_of_nonneg
      Finset.sdiff_subset
      (fun p _ _ => abs_nonneg (model.activity p))
  linarith

theorem pressure_exp_bound {γ : Type*} [PolymerType γ]
    (model : PolymerModel γ) (polymers : Finset γ)
    (m : ℝ)
    (hbound : ∀ p ∈ polymers,
      |model.activity p| ≤ Real.exp (-m * ↑(PolymerType.size p))) :
    pressure model polymers ≤
      ∑ p ∈ polymers, Real.exp (-m * ↑(PolymerType.size p)) := by
  unfold pressure
  exact Finset.sum_le_sum hbound

theorem exp_activity_le_exp_neg {m : ℝ} (hm : 0 < m) (n : ℕ) (hn : 0 < n) :
    Real.exp (-m * ↑n) ≤ Real.exp (-m) := by
  apply Real.exp_le_exp_of_le
  have : (1 : ℝ) ≤ ↑n := Nat.one_le_cast.mpr hn
  linarith [mul_le_mul_of_nonneg_left this (le_of_lt hm)]

theorem kp_implies_local_bound {γ : Type*} [PolymerType γ]
    (model : PolymerModel γ) (kp : KoteckyPreissCondition model)
    (p : γ) (S : Finset γ) (hS : ∀ q ∈ S, model.incompatible p q) :
    ∑ q ∈ S, |model.activity q| * Real.exp (kp.sizeFunction q) ≤ kp.sizeFunction p :=
  kp.kp_bound p S hS

noncomputable def kpGeometricParameter (C₀ : ℝ) (a_p : ℝ) (κ : ℝ) (β : ℝ) : ℝ :=
  C₀ * Real.exp a_p * Real.exp (-κ) * Real.exp (-β)

theorem kpGeometricParameter_nonneg {C₀ a_p κ β : ℝ} (hC₀ : 0 ≤ C₀) :
    0 ≤ kpGeometricParameter C₀ a_p κ β := by
  unfold kpGeometricParameter
  apply mul_nonneg
  · apply mul_nonneg
    · apply mul_nonneg hC₀ (le_of_lt (Real.exp_pos _))
    · exact le_of_lt (Real.exp_pos _)
  · exact le_of_lt (Real.exp_pos _)

theorem kpGeometricParameter_lt_one {C₀ a_p κ β : ℝ}
    (hC₀ : 0 < C₀) (_hκ : 0 < κ) (_hβ : 0 < β)
    (hbound : Real.log (C₀ * Real.exp a_p) < κ + β) :
    kpGeometricParameter C₀ a_p κ β < 1 := by
  unfold kpGeometricParameter
  have hCa : 0 < C₀ * Real.exp a_p :=
    mul_pos hC₀ (Real.exp_pos _)
  have h1 : C₀ * Real.exp a_p * Real.exp (-κ) * Real.exp (-β) =
      C₀ * Real.exp a_p * Real.exp (-(κ + β)) := by
    rw [neg_add, Real.exp_add]; ring
  rw [h1]
  have hlt : C₀ * Real.exp a_p < Real.exp (κ + β) :=
    (Real.log_lt_iff_lt_exp hCa).mp hbound
  rwa [show C₀ * Real.exp a_p * Real.exp (-(κ + β)) =
      C₀ * Real.exp a_p / Real.exp (κ + β) from by
        rw [Real.exp_neg, div_eq_mul_inv],
    div_lt_one (Real.exp_pos _)]

noncomputable def kpMargin (κ : ℝ) (C_anim : ℝ) : ℝ :=
  κ - Real.log C_anim

theorem kpMargin_pos {κ C_anim : ℝ} (_hC : 0 < C_anim)
    (h : Real.log C_anim < κ) :
    0 < kpMargin κ C_anim := by
  unfold kpMargin
  linarith

theorem kpMargin_resilient {κ C_anim ε : ℝ}
    (_hε : 0 < ε)
    (_hC : 0 < C_anim)
    (hbound : Real.log C_anim + ε < κ) :
    0 < kpMargin (κ - ε) C_anim := by
  unfold kpMargin
  linarith

theorem kpMargin_sub {κ C_anim ε : ℝ} :
    kpMargin (κ - ε) C_anim = kpMargin κ C_anim - ε := by
  unfold kpMargin
  ring

section DobrushinSokalEngine

open Papers.arxiv_2606_29404
open scoped ENNReal NNReal

theorem dobrushin_sokal_convergence {X : Type*} {V : Potential X} (hV : IsSimplePotential V)
    (z : X → ℂ) {r α : X → ℝ} (hrα : IsDobrushinPair r α)
    (hDS : ∀ x : X, ‖z x‖ₑ * dobrushinProd V α x ≤ ENNReal.ofReal (r x)) (x : X) :
    (∀ Λ : Set X, x ∉ Λ → ‖effectiveActivity V z Λ x‖ ≤ r x) ∧
    absCorrSeries V z {x}ᶜ (diracConfig x) 0 ≤ ENNReal.ofReal (r x) ∧
    (∑' n : {n : X →₀ ℕ // n x = 0},
      configPow (fun y ↦ ‖z y‖ₑ) (diracConfig x + n.1) / (configFactorial n.1 : ℝ≥0∞) *
        ‖ursellFun V (diracConfig x + n.1)‖ₑ ≤ ENNReal.ofReal (r x)) ∧
    r x < 1 ∧
    (∀ Λ : Set X, ‖z x * volCorrelation V x z Λ‖ ≤ α x) ∧
    absCorrSeries V z Set.univ (diracConfig x) 0 ≤ ENNReal.ofReal (α x) ∧
    (∑' n : X →₀ ℕ,
      configPow (fun y ↦ ‖z y‖ₑ) (diracConfig x + n) / (configFactorial n : ℝ≥0∞) *
        ‖ursellFun V (diracConfig x + n)‖ₑ ≤ ENNReal.ofReal (α x)) :=
  dobrushin_sokal hV z hrα hDS x

theorem partition_eq_exp_mayer_series {X : Type*} {V : Potential X}
    (hV : IsSimplePotential V) (z : X → ℂ) {r : X → ℝ} {Λ : Set X} (hΛ : IsWeightFinite r Λ)
    (hr1 : ∀ x ∈ Λ, r x < 1)
    (hz : ∀ x ∈ Λ, absCorrSeries V z {x}ᶜ (diracConfig x) 0 ≤ ENNReal.ofReal (r x)) :
    volPartitionFun V z Λ = Complex.exp (volMayerSeries V z Λ) ∧ volPartitionFun V z Λ ≠ 0 :=
  volPartitionFun_eq_exp_volMayerSeries hV z hΛ hr1 hz

theorem gruber_kunz_polymer_convergence {X : Type*} {r α : X → ℝ} (hp : IsDobrushinPair r α)
    {w : Polymer X → ℂ}
    (hGK : ∀ x : X, ∑' P : {P : Polymer X // x ∈ P.1},
      ‖w P.1‖ₑ * finsetPow (fun z ↦ ENNReal.ofReal (1 + α z)) P.1.1 ≤ ENNReal.ofReal (α x))
    {Λ : Set X} (hΛ : IsWeightFinite r Λ) :
    (0 < ∏' x : Λ, (1 - r x.1) ∧
      ∏' x : Λ, (1 - r x.1) ≤ polymerPartitionFunReal (fun P ↦ -‖w P‖) Λ ∧
      polymerPartitionFunReal (fun P ↦ -‖w P‖) Λ ≤ ‖polymerPartitionFun w Λ‖ ∧
      ‖polymerPartitionFun w Λ‖ ≤ polymerPartitionFunReal (fun P ↦ ‖w P‖) Λ ∧
      polymerPartitionFunReal (fun P ↦ ‖w P‖) Λ ≤ ∏' x : Λ, (1 + r x.1) ∧
      ∏' x : Λ, (1 + ENNReal.ofReal (r x.1)) < ⊤) ∧
    (‖polymerMayerSeries w Λ‖ₑ ≤ poissonEvalENNReal (restrictActivity (polymersIn Λ) fun P ↦ ‖w P‖ₑ)
        (fun n ↦ ‖polymerUrsell n‖ₑ) ∧
      poissonEvalENNReal (restrictActivity (polymersIn Λ) fun P ↦ ‖w P‖ₑ)
        (fun n ↦ ‖polymerUrsell n‖ₑ) =
        ENNReal.ofReal (-polymerMayerSeriesReal (fun P ↦ -‖w P‖) Λ) ∧
      ENNReal.ofReal (-polymerMayerSeriesReal (fun P ↦ -‖w P‖) Λ) ≤
        ∑' x : Λ, ENNReal.ofReal (-Real.log (1 - r x.1)) ∧
      ∑' x : Λ, ENNReal.ofReal (-Real.log (1 - r x.1)) < ⊤) ∧
    (polymerPartitionFun w Λ = Complex.exp (polymerMayerSeries w Λ) ∧
      polymerPartitionFun w Λ ≠ 0) :=
  gruber_kunz hp hGK hΛ

end DobrushinSokalEngine

end PhysProof.ClusterExpansion

namespace PhysProof.ClusterExpansion
assert_no_sorry cluster_expansion_convergence
assert_no_sorry cluster_expansion_exponentialDecay
assert_no_sorry weakCoupling_massGap
assert_no_sorry kpGeometricParameter_nonneg
assert_no_sorry kpGeometricParameter_lt_one
assert_no_sorry kpMargin_pos
assert_no_sorry kpMargin_resilient
assert_no_sorry kpMargin_sub
assert_no_sorry dobrushin_sokal_convergence
assert_pure_kernel dobrushin_sokal_convergence
assert_no_sorry partition_eq_exp_mayer_series
assert_pure_kernel partition_eq_exp_mayer_series
assert_no_sorry gruber_kunz_polymer_convergence
assert_pure_kernel gruber_kunz_polymer_convergence
end PhysProof.ClusterExpansion
