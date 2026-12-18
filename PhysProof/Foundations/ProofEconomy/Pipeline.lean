import Mathlib.Order.MinMax
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Proof Pipeline (capacity algebra) — Terence Tao's ICM 2026 problem-solving network as a series-parallel capacity algebra. Companion paper: Proof Indigestion, Compiled. -/

set_option linter.style.longLine false

namespace PhysProof.ProofEconomy

inductive Net where
  | stage : String → ℝ → Net
  | series : Net → Net → Net
  | parallel : Net → Net → Net

instance : Inhabited Net := ⟨.stage "" 0⟩

noncomputable def Net.capacity : Net → ℝ
  | .stage _ c => c
  | .series a b => min a.capacity b.capacity
  | .parallel a b => a.capacity + b.capacity

def Net.stageCaps : Net → List ℝ
  | .stage _ c => [c]
  | .series a b => a.stageCaps ++ b.stageCaps
  | .parallel a b => a.stageCaps ++ b.stageCaps

def Net.IsChain : Net → Prop
  | .stage _ _ => True
  | .series a b => a.IsChain ∧ b.IsChain
  | .parallel _ _ => False

theorem Net.not_isChain_parallel (a b : Net) : ¬ (Net.parallel a b).IsChain := id

theorem Net.capacity_le_of_mem_chain :
    ∀ {n : Net}, n.IsChain → ∀ c ∈ n.stageCaps, n.capacity ≤ c := by
  intro n
  induction n with
  | stage s c =>
      intro _ x hx
      have hxc : x = c := by simpa [Net.stageCaps] using hx
      rw [hxc]
      exact le_rfl
  | series a b iha ihb =>
      intro h x hx
      obtain ⟨ha, hb⟩ := h
      simp only [Net.stageCaps, List.mem_append] at hx
      rcases hx with hx | hx
      · exact le_trans (min_le_left _ _) (iha ha x hx)
      · exact le_trans (min_le_right _ _) (ihb hb x hx)
  | parallel a b _ _ =>
      intro h
      exact absurd h (Net.not_isChain_parallel a b)

theorem Net.capacity_mem_chain :
    ∀ {n : Net}, n.IsChain → n.capacity ∈ n.stageCaps := by
  intro n
  induction n with
  | stage s c => intro _; simp [Net.capacity, Net.stageCaps]
  | series a b iha ihb =>
      intro h
      obtain ⟨ha, hb⟩ := h
      simp only [Net.capacity, Net.stageCaps, List.mem_append]
      rcases min_choice a.capacity b.capacity with hm | hm
      · rw [hm]; exact Or.inl (iha ha)
      · rw [hm]; exact Or.inr (ihb hb)
  | parallel a b _ _ =>
      intro h
      exact absurd h (Net.not_isChain_parallel a b)

theorem Net.chain_capacity_isLeast {n : Net} (h : n.IsChain) :
    IsLeast {c : ℝ | c ∈ n.stageCaps} n.capacity :=
  ⟨capacity_mem_chain h, fun _ hc => capacity_le_of_mem_chain h _ hc⟩

theorem Net.series_le_left (a b : Net) : (Net.series a b).capacity ≤ a.capacity :=
  min_le_left _ _

theorem Net.saturation (b : Net) : ∀ a : Net, (Net.series a b).capacity ≤ b.capacity :=
  fun _ => min_le_right _ _

theorem Net.nonbottleneck_speedup_useless {a a' b : Net}
    (hb : b.capacity ≤ a.capacity) (ha : a.capacity ≤ a'.capacity) :
    (Net.series a' b).capacity = (Net.series a b).capacity := by
  simp only [Net.capacity]
  rw [min_eq_right (le_trans hb ha), min_eq_right hb]

theorem Net.speedup_le_amdahl {a b : Net} (a' : Net)
    (hpos : 0 < a.capacity) (hle : a.capacity ≤ b.capacity) :
    (Net.series a' b).capacity / (Net.series a b).capacity
      ≤ b.capacity / a.capacity := by
  have hden : (Net.series a b).capacity = a.capacity := by
    simp only [Net.capacity]; exact min_eq_left hle
  rw [hden]
  gcongr
  exact Net.saturation b a'

theorem Net.parallel_capacity (a b : Net) :
    (Net.parallel a b).capacity = a.capacity + b.capacity := rfl

theorem Net.bypass_gain (main bypass : Net) :
    (Net.parallel main bypass).capacity - main.capacity = bypass.capacity := by
  simp [Net.capacity]

theorem bottleneck_migrates (g d : ℝ) :
    (g ≤ d → (Net.series (.stage "generation" g) (.stage "downstream" d)).capacity = g) ∧
    (d ≤ g → (Net.series (.stage "generation" g) (.stage "downstream" d)).capacity = d) ∧
    (∀ g' : ℝ, d ≤ g' →
      (Net.series (.stage "generation" g') (.stage "downstream" d)).capacity = d) := by
  refine ⟨fun h => ?_, fun h => ?_, fun g' h => ?_⟩ <;>
    simp only [Net.capacity] <;>
    [exact min_eq_left h; exact min_eq_right h; exact min_eq_right h]

noncomputable def backlog (arrival service : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => max 0 (backlog arrival service k + arrival - service)

theorem backlog_nonneg (arrival service : ℝ) : ∀ k, 0 ≤ backlog arrival service k
  | 0 => le_rfl
  | _ + 1 => le_max_left _ _

theorem backlog_eq_zero_of_le {arrival service : ℝ} (h : arrival ≤ service) :
    ∀ k, backlog arrival service k = 0
  | 0 => rfl
  | k + 1 => by
      rw [backlog, backlog_eq_zero_of_le h k]
      exact max_eq_left (by linarith)

theorem backlog_ge_linear {arrival service : ℝ} (h : service ≤ arrival) :
    ∀ k : ℕ, (k : ℝ) * (arrival - service) ≤ backlog arrival service k
  | 0 => by simp [backlog]
  | k + 1 => by
      have ih := backlog_ge_linear h k
      have : ((k : ℝ) + 1) * (arrival - service)
          ≤ backlog arrival service k + arrival - service := by
        have : (k : ℝ) * (arrival - service) + (arrival - service)
            ≤ backlog arrival service k + (arrival - service) := by linarith
        nlinarith [ih]
      rw [backlog]
      refine le_trans ?_ (le_max_right _ _)
      push_cast
      linarith [this]

theorem backlog_unbounded {arrival service : ℝ} (h : service < arrival) (B : ℝ) :
    ∃ k : ℕ, B < backlog arrival service k := by
  have hpos : 0 < arrival - service := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (B / (arrival - service))
  refine ⟨k, lt_of_lt_of_le ?_ (backlog_ge_linear h.le k)⟩
  have := (div_lt_iff₀ hpos).mp hk
  linarith

noncomputable def taoChain (gen ver expo pub canon : ℝ) : Net :=
  .series (.stage "proof generation" gen)
    (.series (.stage "proof verification" ver)
      (.series (.stage "proof exposition" expo)
        (.series (.stage "proof publication" pub)
          (.stage "proof canonicalization" canon))))

noncomputable def taoNet (gen ver expo pub canon dig : ℝ) : Net :=
  .series (.series (.stage "proof generation" gen) (.stage "proof verification" ver))
    (.parallel
      (.series (.stage "proof exposition" expo)
        (.series (.stage "proof publication" pub)
          (.stage "proof canonicalization" canon)))
      (.stage "proof digestion" dig))

theorem taoChain_isChain (gen ver expo pub canon : ℝ) :
    (taoChain gen ver expo pub canon).IsChain := by
  refine ⟨trivial, ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩⟩⟩

theorem taoChain_capacity (gen ver expo pub canon : ℝ) :
    (taoChain gen ver expo pub canon).capacity
      = min gen (min ver (min expo (min pub canon))) := rfl

theorem taoChain_le_canonicalization (gen ver expo pub canon : ℝ) :
    (taoChain gen ver expo pub canon).capacity ≤ canon := by
  rw [taoChain_capacity]
  exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
    (le_trans (min_le_right _ _) (min_le_right _ _)))

theorem taoChain_generation_saturates (ver expo pub canon : ℝ) :
    ∀ gen' : ℝ, (taoChain gen' ver expo pub canon).capacity
      ≤ min ver (min expo (min pub canon)) := by
  intro gen'
  rw [taoChain_capacity]
  exact min_le_right _ _

theorem taoNet_capacity (gen ver expo pub canon dig : ℝ) :
    (taoNet gen ver expo pub canon dig).capacity
      = min (min gen ver) (min expo (min pub canon) + dig) := rfl

theorem taoNet_le_verification (gen ver expo pub canon dig : ℝ) :
    (taoNet gen ver expo pub canon dig).capacity ≤ ver := by
  rw [taoNet_capacity]
  exact le_trans (min_le_left _ _) (min_le_right _ _)

example : (taoChain 100 50 20 10 1).capacity = 1 := by norm_num [taoChain_capacity]

example : (taoChain 100000 50 20 10 1).capacity = (taoChain 100 50 20 10 1).capacity := by
  norm_num [taoChain_capacity]

example : (taoNet 100 50 20 10 1 3).capacity = 4 := by norm_num [taoNet_capacity]

example : (90 : ℝ) ≤ backlog 10 1 10 := by
  have h := backlog_ge_linear (arrival := (10 : ℝ)) (service := 1) (by norm_num) 10
  norm_num at h
  linarith

example : ∀ k, backlog 7 7 k = 0 := backlog_eq_zero_of_le le_rfl

end PhysProof.ProofEconomy

namespace PhysProof.ProofEconomy
assert_no_sorry Net.chain_capacity_isLeast
assert_no_sorry Net.saturation
assert_no_sorry Net.nonbottleneck_speedup_useless
assert_no_sorry Net.speedup_le_amdahl
assert_no_sorry bottleneck_migrates
assert_no_sorry backlog_ge_linear
assert_no_sorry backlog_unbounded
assert_no_sorry backlog_eq_zero_of_le
assert_no_sorry taoChain_le_canonicalization
assert_no_sorry taoChain_generation_saturates
assert_no_sorry taoNet_le_verification
assert_pure_kernel Net.chain_capacity_isLeast
assert_pure_kernel bottleneck_migrates
assert_pure_kernel backlog_unbounded
assert_pure_kernel taoChain_le_canonicalization
end PhysProof.ProofEconomy
