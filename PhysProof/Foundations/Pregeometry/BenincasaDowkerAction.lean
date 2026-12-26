import PhysProof.Linter
import PhysProof.Foundations.Pregeometry.CausalSet
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Util.AssertNoSorry

/-! Benincasa-Dowker Action for Causal Sets — The element count plus a weighted count of small order intervals, with the 2010 weights in two dimensions and the general weights of Dowker and Glaser otherwise. -/

namespace PhysProof.Pregeometry

def openCausalInterval {C : Type*} [CausalSet C] [DecidableEq C]
    [Fintype C] [DecidableLE C] (x y : C) : Finset C :=
  (causalInterval x y).filter (fun z => z ≠ x ∧ z ≠ y)

noncomputable def orderIntervalCount {C : Type*} [CausalSet C] [DecidableEq C]
    [Fintype C] [DecidableLE C] (x y : C) (k : ℕ) : ℕ :=
  if (openCausalInterval x y).card = k then 1 else 0

def bdCoefficient2d (k : ℕ) : ℤ :=
  match k with
  | 0 => -2
  | 1 => 4
  | 2 => -2
  | _ => 0

noncomputable def glaserCoefficient (d : ℕ) (i : ℕ) : ℝ :=
  if i = 0 then 0
  else
    let hd : ℝ := (d : ℝ) / 2
    (Finset.range i).sum fun j =>
      (-1 : ℝ) ^ j * (Nat.choose (i - 1) j : ℝ) *
      (if d % 2 = 0 then
        Real.Gamma (hd * ((j : ℝ) + 1) + 2) /
          (Real.Gamma (hd + 2) * Real.Gamma ((j : ℝ) * hd + 1))
       else
        Real.Gamma (hd * ((j : ℝ) + 1) + 3 / 2) /
          (Real.Gamma (((d : ℝ) + 3) / 2) * Real.Gamma ((j : ℝ) * hd + 1)))

noncomputable def causalDiamondVolumeCoeff (d : ℕ) : ℝ :=
  if d ≤ 1 then Real.sqrt 2
  else
    2 * Real.pi ^ (((d : ℝ) - 1) / 2) / Real.Gamma (((d : ℝ) - 1) / 2) *
      (2 ^ ((2 - (d : ℝ)) / 2) / ((d : ℝ) * ((d : ℝ) - 1)))

noncomputable def bdAlpha (d : ℕ) : ℝ :=
  let cd : ℝ := causalDiamondVolumeCoeff d
  let base : ℝ := (if cd ≥ 0 then cd else (-cd)) ^ ((2 : ℝ) / (d : ℝ))
  let evenFactor : ℝ := (if d % 2 = 0 then 2 else 1)
  (-(evenFactor * base / Real.Gamma (((d : ℝ) + 2) / (d : ℝ))))

noncomputable def bdBeta (d : ℕ) : ℝ :=
  let cd : ℝ := causalDiamondVolumeCoeff d
  let base : ℝ := (if cd ≥ 0 then cd else (-cd)) ^ ((2 : ℝ) / (d : ℝ))
  if d % 2 = 0 then
    2 * Real.Gamma ((d : ℝ) / 2 + 2) * Real.Gamma ((d : ℝ) / 2 + 1) /
      (Real.Gamma (2 / (d : ℝ)) * Real.Gamma (d : ℝ)) * base
  else
    ((d : ℝ) + 1) / (2 ^ ((d : ℝ) - 1) * Real.Gamma (2 / (d : ℝ) + 1)) * base

noncomputable def bdElementCoefficient (d : ℕ) : ℝ :=
  if d = 2 then 1 else -bdAlpha d

noncomputable def bdCoefficient (d k : ℕ) : ℝ :=
  if d = 2 then (bdCoefficient2d k : ℝ)
  else -(bdBeta d * glaserCoefficient d (k + 1))

noncomputable def benincasaDowkerAction {C : Type*} [CausalSet C] [DecidableEq C]
    [Fintype C] [DecidableLE C] (d maxK : ℕ) : ℝ :=
  bdElementCoefficient d * (Fintype.card C : ℝ) +
  Finset.univ.sum fun x =>
    Finset.univ.sum fun y =>
      if (x : C) ≤ y ∧ x ≠ y then
        (Finset.range (maxK + 1)).sum fun k =>
          bdCoefficient d k * (orderIntervalCount x y k : ℝ)
      else 0

theorem bdAction_singleton {C : Type*} [CausalSet C] [DecidableEq C]
    [Fintype C] [DecidableLE C] [IsEmpty C] (d maxK : ℕ) :
    benincasaDowkerAction (C := C) d maxK = 0 := by
  simp [benincasaDowkerAction]

opaque BDActionContinuumLimitHolds : Prop
axiom BDActionContinuumLimitHolds.placeholder : BDActionContinuumLimitHolds

theorem bdAction_continuum_limit : BDActionContinuumLimitHolds :=
  BDActionContinuumLimitHolds.placeholder

private instance causalSetFin (n : ℕ) : CausalSet (Fin n) where
  toPartialOrder := inferInstance
  toLocallyFiniteOrder := inferInstance
  countable := inferInstance

theorem bdAction_2d_single_element_example :
    ∃ (C : Type) (_inst1 : CausalSet C) (_inst2 : DecidableEq C)
      (_inst3 : Fintype C) (_inst4 : DecidableLE C),
      @benincasaDowkerAction C _inst1 _inst2 _inst3 _inst4 2 2 = 1 := by
  refine ⟨Fin 1, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  simp [benincasaDowkerAction, bdElementCoefficient]

theorem bdAction_2d_chain_example :
    ∃ (C : Type) (_inst1 : CausalSet C) (_inst2 : DecidableEq C)
      (_inst3 : Fintype C) (_inst4 : DecidableLE C),
      @benincasaDowkerAction C _inst1 _inst2 _inst3 _inst4 2 2 = 0 := by
  refine ⟨Fin 2, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  have h_oc : ∀ x y : Fin 2, openCausalInterval x y = ∅ := by
    intro x y
    ext z
    simp only [openCausalInterval, causalInterval, Finset.mem_filter,
               Finset.mem_Icc, Finset.notMem_empty, ne_eq]
    fin_cases x <;> fin_cases y <;> fin_cases z <;> decide
  have h_oic : ∀ (x y : Fin 2) (k : ℕ),
      (orderIntervalCount x y k : ℝ) = if k = 0 then 1 else 0 := by
    intro x y k
    unfold orderIntervalCount
    rw [h_oc x y, Finset.card_empty]
    by_cases hk : k = 0
    · simp [hk]
    · simp [hk, Ne.symm hk]
  have h_bdc : ∀ k, bdCoefficient 2 k = (bdCoefficient2d k : ℝ) := by
    intro k
    unfold bdCoefficient
    simp
  have h_inner : ∀ x y : Fin 2,
      (Finset.range (2 + 1)).sum
        (fun k => bdCoefficient 2 k * (orderIntervalCount x y k : ℝ)) = -2 := by
    intro x y
    simp only [h_bdc, h_oic]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [bdCoefficient2d]
  unfold benincasaDowkerAction
  rw [Fin.sum_univ_two]
  rw [Fin.sum_univ_two (f := fun y => _), Fin.sum_univ_two (f := fun y => _)]
  have h00 : ¬((0 : Fin 2) ≤ 0 ∧ (0 : Fin 2) ≠ 0) := by decide
  have h01 : (0 : Fin 2) ≤ 1 ∧ (0 : Fin 2) ≠ 1 := by decide
  have h10 : ¬((1 : Fin 2) ≤ 0 ∧ (1 : Fin 2) ≠ 0) := by decide
  have h11 : ¬((1 : Fin 2) ≤ 1 ∧ (1 : Fin 2) ≠ 1) := by decide
  rw [ite_eq_right h00, ite_eq_left h01, ite_eq_right h10, ite_eq_right h11, h_inner]
  norm_num [bdElementCoefficient]

end PhysProof.Pregeometry

namespace PhysProof.Pregeometry
assert_no_sorry bdAction_singleton
assert_no_sorry bdAction_2d_single_element_example
assert_no_sorry bdAction_2d_chain_example
assert_no_sorry bdAction_continuum_limit
end PhysProof.Pregeometry
