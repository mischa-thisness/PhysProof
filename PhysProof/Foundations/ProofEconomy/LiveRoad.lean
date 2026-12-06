import PhysProof.Foundations.ProofEconomy.Pipeline
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! The Live Road (capacity algebra on our own critical path) — The Pipeline capacity algebra, instantiated on the project's own critical path to `ym_mass_gap`. -/

set_option linter.style.longLine false

namespace PhysProof.ProofEconomy

inductive RoadStage where
  | pvm_integration
  | pvm_bridge
  | spectral_thm
  | stones_thm
  | ovd
  | wightman
  | wick_rotation
  | os_recon
  | continuum
  | lattice_limit
  | ym_mass_gap
deriving DecidableEq, Repr

def RoadStage.name : RoadStage → String
  | .pvm_integration => "pvm_integration"
  | .pvm_bridge => "pvm_bridge"
  | .spectral_thm => "spectral_thm"
  | .stones_thm => "stones_thm"
  | .ovd => "ovd"
  | .wightman => "wightman"
  | .wick_rotation => "wick_rotation"
  | .os_recon => "os_recon"
  | .continuum => "continuum"
  | .lattice_limit => "lattice_limit"
  | .ym_mass_gap => "ym_mass_gap"

structure StageMeta where
  done : Bool
  axiomGrade : Bool
  hasSorry : Bool
deriving DecidableEq, Repr

def RoadStage.info : RoadStage → StageMeta
  | .pvm_integration => ⟨true, true, false⟩
  | .pvm_bridge => ⟨true, false, false⟩
  | .spectral_thm => ⟨true, false, false⟩
  | .stones_thm => ⟨true, true, false⟩
  | .ovd => ⟨true, true, false⟩
  | .wightman => ⟨true, false, false⟩
  | .wick_rotation => ⟨true, true, false⟩
  | .os_recon => ⟨false, true, true⟩
  | .continuum => ⟨true, false, false⟩
  | .lattice_limit => ⟨false, false, true⟩
  | .ym_mass_gap => ⟨true, true, false⟩

def RoadStage.all : List RoadStage :=
  [.pvm_integration, .pvm_bridge, .spectral_thm, .stones_thm, .ovd, .wightman,
   .wick_rotation, .os_recon, .continuum, .lattice_limit, .ym_mass_gap]

def RoadStage.remaining (s : RoadStage) : Bool :=
  s.info.axiomGrade || s.info.hasSorry || !s.info.done

theorem remaining_def (s : RoadStage) :
    s.remaining = (s.info.axiomGrade || s.info.hasSorry || !s.info.done) := rfl

theorem road_length : RoadStage.all.length = 11 := by decide

theorem road_all_complete (s : RoadStage) : s ∈ RoadStage.all := by
  cases s <;> decide

theorem road_all_nodup : RoadStage.all.Nodup := by decide

theorem road_remaining_count :
    (RoadStage.all.filter RoadStage.remaining).length = 7 := by decide

theorem road_remaining_stages :
    RoadStage.all.filter RoadStage.remaining =
      [.pvm_integration, .stones_thm, .ovd, .wick_rotation, .os_recon,
       .lattice_limit, .ym_mass_gap] := by decide

noncomputable def stageNet (r : RoadStage → ℝ) (s : RoadStage) : Net :=
  .stage s.name (r s)

theorem stageNet_capacity (r : RoadStage → ℝ) (s : RoadStage) :
    (stageNet r s).capacity = r s := rfl

noncomputable def liveRoadDownstream (r : RoadStage → ℝ) : Net :=
  .series (stageNet r .pvm_bridge)
    (.series (stageNet r .spectral_thm)
      (.series (stageNet r .stones_thm)
        (.series (stageNet r .ovd)
          (.series (stageNet r .wightman)
            (.series (stageNet r .wick_rotation)
              (.series (stageNet r .os_recon)
                (.series (stageNet r .continuum)
                  (.series (stageNet r .lattice_limit)
                    (stageNet r .ym_mass_gap)))))))))

noncomputable def liveRoadNet (r : RoadStage → ℝ) : Net :=
  .series (stageNet r .pvm_integration) (liveRoadDownstream r)

theorem liveRoadNet_isChain (r : RoadStage → ℝ) : (liveRoadNet r).IsChain := by
  refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    trivial, trivial, trivial, trivial⟩

theorem liveRoadDownstream_isChain (r : RoadStage → ℝ) :
    (liveRoadDownstream r).IsChain := by
  refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    trivial, trivial, trivial⟩

theorem liveRoadNet_stageCaps (r : RoadStage → ℝ) :
    (liveRoadNet r).stageCaps = RoadStage.all.map r := rfl

theorem liveRoadNet_capacity (r : RoadStage → ℝ) :
    (liveRoadNet r).capacity
      = min (r .pvm_integration) (min (r .pvm_bridge) (min (r .spectral_thm)
          (min (r .stones_thm) (min (r .ovd) (min (r .wightman)
            (min (r .wick_rotation) (min (r .os_recon) (min (r .continuum)
              (min (r .lattice_limit) (r .ym_mass_gap)))))))))) := rfl

theorem liveRoadDownstream_capacity (r : RoadStage → ℝ) :
    (liveRoadDownstream r).capacity
      = min (r .pvm_bridge) (min (r .spectral_thm) (min (r .stones_thm)
          (min (r .ovd) (min (r .wightman) (min (r .wick_rotation)
            (min (r .os_recon) (min (r .continuum)
              (min (r .lattice_limit) (r .ym_mass_gap))))))))) := rfl

theorem liveRoad_bottleneck (r : RoadStage → ℝ) :
    IsLeast {c : ℝ | c ∈ (liveRoadNet r).stageCaps} (liveRoadNet r).capacity :=
  Net.chain_capacity_isLeast (liveRoadNet_isChain r)

theorem liveRoad_capacity_le_stage (r : RoadStage → ℝ) (s : RoadStage) :
    (liveRoadNet r).capacity ≤ r s := by
  refine Net.capacity_le_of_mem_chain (liveRoadNet_isChain r) (r s) ?_
  rw [liveRoadNet_stageCaps]
  exact List.mem_map.mpr ⟨s, road_all_complete s, rfl⟩

theorem liveRoad_capacity_attained (r : RoadStage → ℝ) :
    ∃ s : RoadStage, (liveRoadNet r).capacity = r s := by
  have h := Net.capacity_mem_chain (liveRoadNet_isChain r)
  rw [liveRoadNet_stageCaps] at h
  obtain ⟨s, -, hs⟩ := List.mem_map.mp h
  exact ⟨s, hs.symm⟩

theorem liveRoad_saturation (r : RoadStage → ℝ) (upstream : Net) :
    (Net.series upstream (liveRoadDownstream r)).capacity
      ≤ (liveRoadDownstream r).capacity :=
  Net.saturation (liveRoadDownstream r) upstream

theorem liveRoad_nonbottleneck_speedup_useless (r : RoadStage → ℝ) (up' : Net)
    (hb : (liveRoadDownstream r).capacity ≤ r .pvm_integration)
    (hc : r .pvm_integration ≤ up'.capacity) :
    (Net.series up' (liveRoadDownstream r)).capacity = (liveRoadNet r).capacity := by
  unfold liveRoadNet
  exact Net.nonbottleneck_speedup_useless (a := stageNet r .pvm_integration)
    (by rw [stageNet_capacity]; exact hb) (by rw [stageNet_capacity]; exact hc)

theorem liveRoad_speedup_le_amdahl (r : RoadStage → ℝ) (up' : Net)
    (hpos : 0 < r .pvm_integration)
    (hle : r .pvm_integration ≤ (liveRoadDownstream r).capacity) :
    (Net.series up' (liveRoadDownstream r)).capacity / (liveRoadNet r).capacity
      ≤ (liveRoadDownstream r).capacity / r .pvm_integration := by
  unfold liveRoadNet
  have h := Net.speedup_le_amdahl (a := stageNet r .pvm_integration)
    (b := liveRoadDownstream r) up'
    (by rw [stageNet_capacity]; exact hpos) (by rw [stageNet_capacity]; exact hle)
  rw [stageNet_capacity] at h
  exact h

example : RoadStage.os_recon.remaining = true := by decide

example : RoadStage.wightman.remaining = false := by decide

example : RoadStage.ym_mass_gap.remaining = true := by decide

noncomputable def slowOSRecon : RoadStage → ℝ
  | .os_recon => 2
  | .pvm_integration => 10
  | .pvm_bridge => 10
  | .spectral_thm => 10
  | .stones_thm => 10
  | .ovd => 10
  | .wightman => 10
  | .wick_rotation => 10
  | .continuum => 10
  | .lattice_limit => 10
  | .ym_mass_gap => 10

example : (liveRoadNet slowOSRecon).capacity = 2 := by
  norm_num [liveRoadNet_capacity, slowOSRecon]

example :
    (Net.series (.stage "agent fleet" 10000) (liveRoadDownstream slowOSRecon)).capacity
      = (liveRoadNet slowOSRecon).capacity :=
  liveRoad_nonbottleneck_speedup_useless slowOSRecon (.stage "agent fleet" 10000)
    (by norm_num [liveRoadDownstream_capacity, slowOSRecon])
    (by norm_num [slowOSRecon, Net.capacity])

example (upstream : Net) :
    (Net.series upstream (liveRoadDownstream slowOSRecon)).capacity ≤ 2 := by
  have h := liveRoad_saturation slowOSRecon upstream
  have hd : (liveRoadDownstream slowOSRecon).capacity = 2 := by
    norm_num [liveRoadDownstream_capacity, slowOSRecon]
  rw [hd] at h
  exact h

end PhysProof.ProofEconomy

namespace PhysProof
assert_no_sorry ProofEconomy.road_remaining_count
assert_no_sorry ProofEconomy.road_remaining_stages
assert_no_sorry ProofEconomy.liveRoadNet_isChain
assert_no_sorry ProofEconomy.liveRoadNet_capacity
assert_no_sorry ProofEconomy.liveRoad_bottleneck
assert_no_sorry ProofEconomy.liveRoad_capacity_le_stage
assert_no_sorry ProofEconomy.liveRoad_capacity_attained
assert_no_sorry ProofEconomy.liveRoad_saturation
assert_no_sorry ProofEconomy.liveRoad_nonbottleneck_speedup_useless
assert_no_sorry ProofEconomy.liveRoad_speedup_le_amdahl
end PhysProof

namespace PhysProof.ProofEconomy
assert_pure_kernel road_remaining_count
assert_pure_kernel liveRoad_bottleneck
assert_pure_kernel liveRoad_saturation
assert_pure_kernel liveRoad_nonbottleneck_speedup_useless
assert_pure_kernel liveRoad_speedup_le_amdahl
end PhysProof.ProofEconomy
