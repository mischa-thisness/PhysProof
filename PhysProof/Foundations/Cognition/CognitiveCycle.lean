import PhysProof.Foundations.Cognition.CommonModel
import PhysProof.Foundations.ProofEconomy.Pipeline
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Cognitive cycle (Newell bands + the 20 Hz ceiling) — Newell's time-scale ladder, the Common Model's ~50 ms cognitive cycle. -/

set_option linter.style.longLine false

namespace PhysProof.Cognition

open PhysProof.ProofEconomy

inductive NewellBand
  | biological
  | cognitive
  | rational
  | social
  deriving DecidableEq, Repr, Inhabited

inductive NewellLevel
  | organelle
  | neuron
  | neuralCircuit
  | deliberateAct
  | simpleOperation
  | unitTask
  | taskMinutes
  | taskTensOfMinutes
  | taskHours
  | days
  | weeks
  | months
  deriving DecidableEq, Repr, Inhabited

namespace NewellLevel

def all : List NewellLevel :=
  [ .organelle, .neuron, .neuralCircuit, .deliberateAct, .simpleOperation,
    .unitTask, .taskMinutes, .taskTensOfMinutes, .taskHours, .days, .weeks,
    .months ]

def exponent : NewellLevel → ℤ
  | .organelle => -4
  | .neuron => -3
  | .neuralCircuit => -2
  | .deliberateAct => -1
  | .simpleOperation => 0
  | .unitTask => 1
  | .taskMinutes => 2
  | .taskTensOfMinutes => 3
  | .taskHours => 4
  | .days => 5
  | .weeks => 6
  | .months => 7

def band : NewellLevel → NewellBand
  | .organelle | .neuron | .neuralCircuit => .biological
  | .deliberateAct | .simpleOperation | .unitTask => .cognitive
  | .taskMinutes | .taskTensOfMinutes | .taskHours => .rational
  | .days | .weeks | .months => .social

theorem mem_all (l : NewellLevel) : l ∈ all := by cases l <;> simp [all]

theorem all_length : all.length = 12 := rfl

end NewellLevel

theorem newellLadder_strictMono :
    ∀ p ∈ NewellLevel.all.zip NewellLevel.all.tail,
      p.2.exponent = p.1.exponent + 1 := by decide

theorem newellBands_span_three :
    (NewellLevel.all.filter (fun l => l.band = NewellBand.biological)).length = 3 ∧
    (NewellLevel.all.filter (fun l => l.band = NewellBand.cognitive)).length = 3 ∧
    (NewellLevel.all.filter (fun l => l.band = NewellBand.rational)).length = 3 ∧
    (NewellLevel.all.filter (fun l => l.band = NewellBand.social)).length = 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

theorem newellLadder_spans_eleven_decades :
    NewellLevel.months.exponent - NewellLevel.organelle.exponent = 11 := by decide

def cognitiveCyclePeriod : ℚ := 1 / 20

def cognitiveCycleRate : ℚ := 20

theorem cyclePeriod_mul_rate : cognitiveCyclePeriod * cognitiveCycleRate = 1 := by
  norm_num [cognitiveCyclePeriod, cognitiveCycleRate]

theorem cognitiveCycle_between_circuit_and_act :
    (10 : ℚ) / 1000 < cognitiveCyclePeriod ∧
    cognitiveCyclePeriod < (100 : ℚ) / 1000 := by
  norm_num [cognitiveCyclePeriod]

theorem cognitiveCycle_in_biological_decade :
    cognitiveCyclePeriod ∉ Set.Icc ((1 : ℚ) / 10) 10 ∧
    cognitiveCyclePeriod ∈ Set.Ico ((1 : ℚ) / 100) (1 / 10) := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [cognitiveCyclePeriod, Set.mem_Icc, Set.mem_Ico]

theorem deliberateAct_is_two_cycles :
    ((100 : ℚ) / 1000) / cognitiveCyclePeriod = 2 := by
  norm_num [cognitiveCyclePeriod]

theorem unitTask_is_two_hundred_cycles :
    (10 : ℚ) / cognitiveCyclePeriod = 200 := by
  norm_num [cognitiveCyclePeriod]

theorem newell_verbalBands_not_contiguous :
    (60 : ℚ) / 10 = 6 ∧
    (86400 : ℚ) / 3600 = 24 ∧
    (1 : ℚ) < (31556952 : ℚ) / 2592000 ∧ (31556952 : ℚ) / 2592000 < 13 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem newell_bins_not_disjoint :
    (60 : ℚ) ∈ Set.Ico (10 : ℚ) 100 ∧ (60 : ℚ) ∈ Set.Icc (60 : ℚ) 3600 := by
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

theorem jackson_social_floor_overlaps_cognitive :
    (600 : ℚ) / 2 = 300 ∧ (2 : ℚ) ∈ Set.Icc ((1 : ℚ) / 10) 10 := by
  refine ⟨by norm_num, ⟨by norm_num, by norm_num⟩⟩

theorem jackson_lifespan_bound_violated :
    (120 : ℚ) < 12245 / 100 ∧ (8 : ℚ) < 1000 / (12245 / 100) := by
  refine ⟨by norm_num, by norm_num⟩

noncomputable def cmcNet (moduleCap : ℝ) : Net :=
  Net.series (Net.stage "modules" moduleCap)
             (Net.stage "cognitive-cycle" (cognitiveCycleRate : ℝ))

theorem cmc_throughput_le_cycleRate (moduleCap : ℝ) :
    (cmcNet moduleCap).capacity ≤ (cognitiveCycleRate : ℝ) :=
  Net.saturation _ _

theorem cmc_module_speedup_useless {moduleCap moduleCap' : ℝ}
    (hfed : (cognitiveCycleRate : ℝ) ≤ moduleCap) (hup : moduleCap ≤ moduleCap') :
    (cmcNet moduleCap').capacity = (cmcNet moduleCap).capacity :=
  Net.nonbottleneck_speedup_useless hfed hup

theorem cmc_amdahl_ceiling {moduleCap : ℝ} (moduleCap' : ℝ)
    (hpos : 0 < moduleCap) (hle : moduleCap ≤ (cognitiveCycleRate : ℝ)) :
    (cmcNet moduleCap').capacity / (cmcNet moduleCap).capacity
      ≤ (cognitiveCycleRate : ℝ) / moduleCap :=
  Net.speedup_le_amdahl _ hpos hle

noncomputable def cmcParallelNet (percep motor decl proc : ℝ) : Net :=
  Net.series
    (Net.parallel (Net.parallel (Net.stage "perception" percep)
                                (Net.stage "action" motor))
                  (Net.parallel (Net.stage "declarativeLTM" decl)
                                (Net.stage "proceduralMemory" proc)))
    (Net.stage "cognitive-cycle" (cognitiveCycleRate : ℝ))

theorem cmcParallel_throughput_le_cycleRate (percep motor decl proc : ℝ) :
    (cmcParallelNet percep motor decl proc).capacity ≤ (cognitiveCycleRate : ℝ) :=
  Net.saturation _ _

theorem cmc_capacity_eq_cycleRate {moduleCap : ℝ}
    (hfed : (cognitiveCycleRate : ℝ) ≤ moduleCap) :
    (cmcNet moduleCap).capacity = (cognitiveCycleRate : ℝ) := by
  simp only [cmcNet, Net.capacity]
  exact min_eq_right hfed

example : NewellLevel.all.length = 12 ∧
    NewellLevel.months.exponent - NewellLevel.organelle.exponent = 11 := by
  exact ⟨rfl, newellLadder_spans_eleven_decades⟩

example : (cmcNet 100).capacity = 20 := by
  have h : ((cognitiveCycleRate : ℚ) : ℝ) ≤ (100 : ℝ) := by
    norm_num [cognitiveCycleRate]
  rw [cmc_capacity_eq_cycleRate h]
  norm_num [cognitiveCycleRate]

example : (cmcParallelNet 1000 1000 1000 1000).capacity ≤ 20 := by
  have h := cmcParallel_throughput_le_cycleRate 1000 1000 1000 1000
  simpa [cognitiveCycleRate] using h

example : (10 : ℚ) / 1000 < cognitiveCyclePeriod ∧
    cognitiveCyclePeriod < (100 : ℚ) / 1000 :=
  cognitiveCycle_between_circuit_and_act

end PhysProof.Cognition

namespace PhysProof.Cognition
assert_no_sorry newellLadder_strictMono
assert_no_sorry cognitiveCycle_between_circuit_and_act
assert_no_sorry cognitiveCycle_in_biological_decade
assert_no_sorry newell_verbalBands_not_contiguous
assert_no_sorry newell_bins_not_disjoint
assert_no_sorry jackson_social_floor_overlaps_cognitive
assert_no_sorry jackson_lifespan_bound_violated
assert_pure_kernel cognitiveCycle_in_biological_decade
assert_pure_kernel newell_verbalBands_not_contiguous
assert_pure_kernel newell_bins_not_disjoint
assert_no_sorry cmc_throughput_le_cycleRate
assert_no_sorry cmc_module_speedup_useless
assert_no_sorry cmc_amdahl_ceiling
assert_no_sorry cmcParallel_throughput_le_cycleRate
assert_pure_kernel newellLadder_strictMono
assert_pure_kernel cognitiveCycle_between_circuit_and_act
assert_pure_kernel cmc_throughput_le_cycleRate
assert_pure_kernel cmc_amdahl_ceiling
assert_pure_kernel cmcParallel_throughput_le_cycleRate
end PhysProof.Cognition
