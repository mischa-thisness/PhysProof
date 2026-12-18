import PhysProof.Foundations.ConstructorTheory.Task
import PhysProof.Analysis.UnboundedOperator.PVMIntegration
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Util.AssertNoSorry
import PhysProof.Analysis.UnboundedOperator.ClampedIntegral

/-! Mass Gap as Impossibility — The Yang-Mills mass gap restated as a constructor-theoretic impossibility — creating a sub-Δ particle from the vacuum is an impossible task. -/

namespace PhysProof

namespace ConstructorTheory

structure EnergyState where
  energy : ℝ

def vacuumAttribute : Attribute EnergyState :=
  { s : EnergyState | s.energy = 0 }

def lowEnergyAttribute (Δ : ℝ) : Attribute EnergyState :=
  { s : EnergyState | 0 < s.energy ∧ s.energy < Δ }

def vacuumExcitationTask (Δ : ℝ) : Task EnergyState where
  input := vacuumAttribute
  output := lowEnergyAttribute Δ

theorem mass_gap_as_impossible_task (Δ : ℝ) :
    (lowEnergyAttribute Δ = ∅) →
    (vacuumExcitationTask Δ).IsImpossible := by
  intro hempty
  intro ⟨_C, ⟨K⟩⟩
  obtain ⟨c, hc⟩ := K.catalyst_nonempty
  have hvac : (⟨0⟩ : EnergyState) ∈ vacuumAttribute := by
    simp [vacuumAttribute, Set.mem_setOf_eq]
  have hout := K.maps_correctly c hc ⟨0⟩ hvac
  simp [vacuumExcitationTask, hempty] at hout

theorem impossible_task_means_empty_output (Δ : ℝ) :
    (lowEnergyAttribute Δ = ∅) →
    ∀ (s : EnergyState), s.energy ≥ 0 → (s.energy = 0 ∨ s.energy ≥ Δ) := by
  intro hempty s hge
  by_contra h
  push_neg at h
  obtain ⟨hne, hlt⟩ := h
  have hpos : 0 < s.energy := lt_of_le_of_ne hge (Ne.symm hne)
  have : s ∈ lowEnergyAttribute Δ := by
    simp [lowEnergyAttribute, Set.mem_setOf_eq]
    exact ⟨hpos, hlt⟩
  simp [hempty] at this

inductive FundamentalImpossibility where
  | noCloning : FundamentalImpossibility
  | noSignaling : FundamentalImpossibility
  | massGap : FundamentalImpossibility
  deriving Repr, DecidableEq

structure PhysicalEnergyState (allowedEnergies : Set ℝ) where
  energy : ℝ
  h_allowed : energy ∈ allowedEnergies

def physicalVacuumAttribute (allowed : Set ℝ) :
    Attribute (PhysicalEnergyState allowed) :=
  { s | s.energy = 0 }

def physicalLowEnergyAttribute (Δ : ℝ) (allowed : Set ℝ) :
    Attribute (PhysicalEnergyState allowed) :=
  { s | 0 < s.energy ∧ s.energy < Δ }

def physicalVacuumExcitationTask (Δ : ℝ) (allowed : Set ℝ) :
    Task (PhysicalEnergyState allowed) where
  input := physicalVacuumAttribute allowed
  output := physicalLowEnergyAttribute Δ allowed

theorem physicalExcitation_impossible (Δ : ℝ) (allowed : Set ℝ)
    (h_vac : (0 : ℝ) ∈ allowed)
    (h_no_gap : ∀ e ∈ allowed, ¬(0 < e ∧ e < Δ)) :
    (physicalVacuumExcitationTask Δ allowed).IsImpossible := by
  intro ⟨_C, ⟨K⟩⟩
  obtain ⟨c, hc⟩ := K.catalyst_nonempty
  have hvac : (⟨0, h_vac⟩ : PhysicalEnergyState allowed) ∈
      physicalVacuumAttribute allowed := by
    simp [physicalVacuumAttribute]
  have hout := K.maps_correctly c hc ⟨0, h_vac⟩ hvac
  simp only [physicalVacuumExcitationTask, physicalLowEnergyAttribute,
    Set.mem_setOf_eq] at hout
  exact h_no_gap (K.interact (c, ⟨0, h_vac⟩)).2.energy (K.interact (c, ⟨0, h_vac⟩)).2.h_allowed hout

def spectralEnergies (Δ : ℝ) : Set ℝ :=
  { e : ℝ | ¬(0 < e ∧ e < Δ) }

theorem zero_mem_spectralEnergies (Δ : ℝ) : (0 : ℝ) ∈ spectralEnergies Δ :=
  fun ⟨h, _⟩ => absurd h (lt_irrefl 0)

theorem spectralEnergies_no_gap (Δ : ℝ) :
    ∀ e ∈ spectralEnergies Δ, ¬(0 < e ∧ e < Δ) :=
  fun _ he => he

theorem spectralEnergies_excitation_impossible (Δ : ℝ) :
    (physicalVacuumExcitationTask Δ (spectralEnergies Δ)).IsImpossible :=
  physicalExcitation_impossible Δ (spectralEnergies Δ)
    (zero_mem_spectralEnergies Δ) (spectralEnergies_no_gap Δ)

def spectralSupport {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : UnboundedOperator H) (hsa : T.IsSelfAdjoint)
    (E : SpectralMeasure T hsa) : Set ℝ :=
  { e : ℝ | ∀ ε > 0,
      E.pvm.proj (Set.Ioo (e - ε) (e + ε)) ≠ OrthogonalProjection.zero }

theorem spectralSupport_no_gap {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : UnboundedOperator H) (hsa : T.IsSelfAdjoint)
    (E : SpectralMeasure T hsa) (Δ : ℝ) (hgap : HasMassGap T hsa E Δ) :
    ∀ e ∈ spectralSupport T hsa E, ¬(0 < e ∧ e < Δ) := by
  rintro e he ⟨h0, hΔ⟩
  simp only [spectralSupport, Set.mem_setOf_eq] at he
  have hproj := hgap.2.1
  have hε : 0 < min e (Δ - e) := lt_min h0 (sub_pos.mpr hΔ)
  refine he (min e (Δ - e)) hε (hproj _ ?_)
  intro x hx
  simp only [Set.mem_Ioo] at hx ⊢
  have h1 : min e (Δ - e) ≤ e := min_le_left _ _
  have h2 : min e (Δ - e) ≤ Δ - e := min_le_right _ _
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem hasMassGap_implies_vacuumExcitation_impossible
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : UnboundedOperator H) (hsa : T.IsSelfAdjoint)
    (E : SpectralMeasure T hsa) (Δ : ℝ) (hgap : HasMassGap T hsa E Δ)
    (h_vac : (0 : ℝ) ∈ spectralSupport T hsa E) :
    (physicalVacuumExcitationTask Δ (spectralSupport T hsa E)).IsImpossible :=
  physicalExcitation_impossible Δ (spectralSupport T hsa E) h_vac
    (spectralSupport_no_gap T hsa E Δ hgap)

end ConstructorTheory

end PhysProof

namespace PhysProof
assert_no_sorry ConstructorTheory.hasMassGap_implies_vacuumExcitation_impossible
end PhysProof
