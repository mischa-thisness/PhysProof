import PhysProof.Physics.QFT.Constructive.KernelTransferJentzsch
import PhysProof.Physics.QFT.Constructive.WilsonPlaquetteGraph
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Wilson Transfer Gap for a Compact Gauge Group — Proves a unique positive ground state and a gap above it for the Wilson transfer operator of a compact second-countable group on a finite periodic spatial lattice. -/

noncomputable section

namespace PhysProof.WilsonRepresentationGap

open MeasureTheory TopologicalSpace Filter LatticeRectangle WilsonPlaquetteGraph
  PhysProof.Analysis
open scoped InnerProductSpace Topology Pointwise

section SecondCountable

variable {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [CompactSpace G]

omit [CompactSpace G] in
theorem exists_closed_nhds_seq_mul_subset {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ V : ℕ → Set G, (∀ n, V n ∈ 𝓝 (1 : G)) ∧ (∀ n, IsClosed (V n)) ∧ (∀ n, (V n)⁻¹ = V n) ∧
      (∀ n, V (n + 1) * V (n + 1) ⊆ V n) ∧ V 0 ⊆ U := by
  have step : ∀ W : {W : Set G // W ∈ 𝓝 (1 : G)}, ∃ V : {V : Set G // V ∈ 𝓝 (1 : G)},
      IsClosed V.val ∧ V.val⁻¹ = V.val ∧ V.val * V.val ⊆ W.val := fun W => by
    obtain ⟨V, hV, hc, hi, hm⟩ := exists_closed_nhds_one_inv_eq_mul_subset W.property
    exact ⟨⟨V, hV⟩, hc, hi, hm⟩
  choose f hc hi hm using step
  refine ⟨fun n => ((f^[n + 1]) ⟨U, hU⟩).val, fun n => ((f^[n + 1]) ⟨U, hU⟩).property, fun n => ?_,
    fun n => ?_, fun n => ?_, ?_⟩
  · change IsClosed (f^[n + 1] ⟨U, hU⟩).val
    rw [Function.iterate_succ_apply']
    exact hc _
  · change (f^[n + 1] ⟨U, hU⟩).val⁻¹ = (f^[n + 1] ⟨U, hU⟩).val
    rw [Function.iterate_succ_apply']
    exact hi _
  · change (f^[n + 1 + 1] ⟨U, hU⟩).val * (f^[n + 1 + 1] ⟨U, hU⟩).val ⊆ (f^[n + 1] ⟨U, hU⟩).val
    rw [Function.iterate_succ_apply' f (n + 1)]
    exact hm _
  · have h1 : (1 : G) ∈ (f ⟨U, hU⟩).val := mem_of_mem_nhds (f ⟨U, hU⟩).property
    exact fun x hx => hm ⟨U, hU⟩ ⟨x, hx, 1, h1, mul_one x⟩

theorem nhds_one_isCountablyGenerated_of_noSmallSubgroups
    (h : ∃ U ∈ 𝓝 (1 : G), ∀ H : Subgroup G, (H : Set G) ⊆ U → H = ⊥) :
    (𝓝 (1 : G)).IsCountablyGenerated := by
  obtain ⟨U, hU, hsmall⟩ := h
  obtain ⟨V, hV, hclosed, hinv, hmul, h0⟩ := exists_closed_nhds_seq_mul_subset hU
  have hstep : ∀ n, V (n + 1) ⊆ V n := fun n x hx =>
    hmul n ⟨x, hx, 1, mem_of_mem_nhds (hV (n + 1)), mul_one x⟩
  have hanti : Antitone V := antitone_nat_of_succ_le hstep
  let H : Subgroup G :=
    { carrier := ⋂ n, V n
      mul_mem' := fun {a b} ha hb => Set.mem_iInter.2 fun n =>
        hmul n ⟨a, Set.mem_iInter.1 ha (n + 1), b, Set.mem_iInter.1 hb (n + 1), rfl⟩
      one_mem' := Set.mem_iInter.2 fun n => mem_of_mem_nhds (hV n)
      inv_mem' := fun {a} ha => Set.mem_iInter.2 fun n => by
        rw [← hinv n, Set.mem_inv, inv_inv]
        exact Set.mem_iInter.1 ha n }
  have hH : H = ⊥ := hsmall H fun x hx => h0 (Set.mem_iInter.1 hx 0)
  have hinter : ∀ x ∈ ⋂ n, V n, x = 1 := fun x hx => by
    have hx' : x ∈ H := hx
    rwa [hH, Subgroup.mem_bot] at hx'
  have heq : 𝓝 (1 : G) = ⨅ n, 𝓟 (V n) := by
    refine le_antisymm (le_iInf fun n => le_principal_iff.2 (hV n)) fun W hW => ?_
    have hW' : ∀ x ∈ ⋂ n, V n, W ∈ 𝓝 x := fun x hx => by
      rw [hinter x hx]
      exact hW
    obtain ⟨n, hn⟩ := exists_subset_nhds_of_compactSpace hanti.directed_ge hclosed
      (mem_nhdsSet_iff_forall.2 hW')
    exact mem_iInf_of_mem n (mem_principal.2 hn)
  rw [heq]
  exact isCountablyGenerated_seq V

theorem secondCountableTopology_of_noSmallSubgroups
    (h : ∃ U ∈ 𝓝 (1 : G), ∀ H : Subgroup G, (H : Set G) ⊆ U → H = ⊥) :
    SecondCountableTopology G := by
  have := nhds_one_isCountablyGenerated_of_noSmallSubgroups h
  let _ : UniformSpace G := IsTopologicalGroup.rightUniformSpace G
  have : (uniformity G).IsCountablyGenerated := by
    rw [uniformity_eq_comap_nhds_one']
    infer_instance
  let _ : PseudoMetricSpace G := UniformSpace.pseudoMetricSpace G
  infer_instance

end SecondCountable

section Action

variable {G : Type*} [Group G] {N d L : ℕ}

def holonomy (U : Edge d L → G) (p : TorusPlaq d L) : G :=
  U (p.1, p.2.1.1) * U (shift p.1 p.2.1.1, p.2.1.2) * (U (shift p.1 p.2.1.2, p.2.1.1))⁻¹ *
    (U (p.1, p.2.1.2))⁻¹

def wilsonCost (ρ : G →* Matrix.unitaryGroup (Fin N) ℂ) (g : G) : ℝ :=
  N - ((ρ g : Matrix (Fin N) (Fin N) ℂ).trace).re

theorem wilsonCost_inv (ρ : G →* Matrix.unitaryGroup (Fin N) ℂ) (g : G) :
    wilsonCost ρ g⁻¹ = wilsonCost ρ g := by
  have h : ((ρ g⁻¹ : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) =
      (ρ g : Matrix (Fin N) (Fin N) ℂ).conjTranspose := by
    rw [map_inv]
    rfl
  rw [wilsonCost, wilsonCost, h, Matrix.trace_conjTranspose]
  simp

def magneticCost [NeZero L] (ρ : G →* Matrix.unitaryGroup (Fin N) ℂ) (U : Edge d L → G) : ℝ :=
  ∑ p : TorusPlaq d L, wilsonCost ρ (holonomy U p)

def stepAction [NeZero L] (ρ : G →* Matrix.unitaryGroup (Fin N) ℂ) (U V : Edge d L → G) : ℝ :=
  ∑ e, wilsonCost ρ (U e * (V e)⁻¹) + (magneticCost ρ U + magneticCost ρ V) / 2

theorem stepAction_symm [NeZero L] (ρ : G →* Matrix.unitaryGroup (Fin N) ℂ)
    (U V : Edge d L → G) : stepAction ρ U V = stepAction ρ V U := by
  have h : ∀ e, wilsonCost ρ (U e * (V e)⁻¹) = wilsonCost ρ (V e * (U e)⁻¹) := fun e => by
    rw [← wilsonCost_inv, mul_inv_rev, inv_inv]
  unfold stepAction
  rw [Finset.sum_congr rfl fun e _ => h e, add_comm (magneticCost ρ U)]

variable [TopologicalSpace G] [IsTopologicalGroup G]

omit [IsTopologicalGroup G] in
theorem continuous_wilsonCost {ρ : G →* Matrix.unitaryGroup (Fin N) ℂ} (hρ : Continuous ρ) :
    Continuous (wilsonCost ρ) :=
  continuous_const.sub
    (Complex.continuous_re.comp (continuous_subtypeVal.comp hρ).matrix_trace)

theorem continuous_holonomy (p : TorusPlaq d L) :
    Continuous fun U : Edge d L → G => holonomy U p := by
  unfold holonomy
  fun_prop

theorem continuous_magneticCost [NeZero L] {ρ : G →* Matrix.unitaryGroup (Fin N) ℂ}
    (hρ : Continuous ρ) : Continuous (magneticCost (d := d) (L := L) ρ) :=
  continuous_finsetSum _ fun p _ => (continuous_wilsonCost hρ).comp (continuous_holonomy p)

theorem continuous_stepAction [NeZero L] {ρ : G →* Matrix.unitaryGroup (Fin N) ℂ}
    (hρ : Continuous ρ) :
    Continuous fun q : (Edge d L → G) × (Edge d L → G) => stepAction ρ q.1 q.2 := by
  unfold stepAction
  refine Continuous.add (continuous_finsetSum _ fun e _ => (continuous_wilsonCost hρ).comp ?_)
    ((((continuous_magneticCost hρ).comp continuous_fst).add
      ((continuous_magneticCost hρ).comp continuous_snd)).div_const 2)
  fun_prop

def transferKernel [NeZero L] {ρ : G →* Matrix.unitaryGroup (Fin N) ℂ} (hρ : Continuous ρ)
    (β : ℝ) : C((Edge d L → G) × (Edge d L → G), ℝ) :=
  ⟨fun q => Real.exp (-β * stepAction ρ q.1 q.2),
    Real.continuous_exp.comp (continuous_const.mul (continuous_stepAction hρ))⟩

end Action

section Operator

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

def gaugeHaar : Measure G := Measure.haarMeasure (⊤ : PositiveCompacts G)

theorem gaugeHaar_isProbabilityMeasure : IsProbabilityMeasure (gaugeHaar G) :=
  ⟨by simpa [gaugeHaar] using Measure.haarMeasure_self (K₀ := (⊤ : PositiveCompacts G))⟩

attribute [local instance] gaugeHaar_isProbabilityMeasure

variable (d L : ℕ) [NeZero L]

abbrev sliceHaar : Measure (Edge d L → G) := Measure.pi fun _ => gaugeHaar G

abbrev SliceState := Lp ℝ 2 (sliceHaar G d L)

variable {G} [SecondCountableTopology G] {N : ℕ}

def transferOperator {ρ : G →* Matrix.unitaryGroup (Fin N) ℂ} (hρ : Continuous ρ) (β : ℝ) :
    SliceState G d L →L[ℝ] SliceState G d L :=
  ContinuousKernelCompact.kernelOperator (sliceHaar G d L) (transferKernel hρ β)

theorem transferOperator_coeFn {ρ : G →* Matrix.unitaryGroup (Fin N) ℂ} (hρ : Continuous ρ)
    (β : ℝ) (ψ : SliceState G d L) :
    transferOperator d L hρ β ψ =ᵐ[sliceHaar G d L]
      fun U => ∫ V, Real.exp (-β * stepAction ρ U V) * ψ V ∂sliceHaar G d L :=
  ContinuousKernelCompact.kernelOperator_coeFn _ _ ψ

theorem transferOperator_ne_zero {ρ : G →* Matrix.unitaryGroup (Fin N) ℂ} (hρ : Continuous ρ)
    (β : ℝ) : transferOperator d L hρ β ≠ 0 :=
  Constructive.KernelTransferJentzsch.kernelOperator_ne_zero_of_pos _ _
    fun _ _ => Real.exp_pos _

theorem exists_exp_gap {t δ : ℝ} (h : δ < t) :
    ∃ Δ : ℝ, 0 < Δ ∧ δ ≤ Real.exp (-Δ) * t := by
  have hcont : Tendsto (fun Δ : ℝ => Real.exp (-Δ) * t) (𝓝[>] 0) (𝓝 t) := by
    have hc : Continuous fun Δ : ℝ => Real.exp (-Δ) * t := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨Δ, hΔ, hpos⟩ := ((hcont.eventually_const_lt h).and self_mem_nhdsWithin).exists
  exact ⟨Δ, hpos, hΔ.le⟩

theorem transferOperator_groundState_gap [T2Space G]
    {ρ : G →* Matrix.unitaryGroup (Fin N) ℂ} (hρ : Continuous ρ) (β : ℝ) :
    0 < ‖transferOperator d L hρ β‖ ∧
    ∃ Ω : SliceState G d L, ‖Ω‖ = 1 ∧ (∀ᵐ U ∂sliceHaar G d L, 0 < Ω U) ∧
      transferOperator d L hρ β Ω = ‖transferOperator d L hρ β‖ • Ω ∧
      (∀ ψ, transferOperator d L hρ β ψ = ‖transferOperator d L hρ β‖ • ψ →
        ∃ c : ℝ, ψ = c • Ω) ∧
      ∃ Δ : ℝ, 0 < Δ ∧ ∀ ψ, ⟪Ω, ψ⟫_ℝ = 0 →
        ‖transferOperator d L hρ β ψ‖ ≤
          Real.exp (-Δ) * ‖transferOperator d L hρ β‖ * ‖ψ‖ := by
  obtain ⟨Ω, hnorm, heig, hpos, huniq, δ, -, hδ, hgap⟩ :=
    Constructive.KernelTransferJentzsch.kernelOperator_groundState_of_pos (sliceHaar G d L)
      (transferKernel hρ β) (fun _ _ => Real.exp_pos _)
      (fun U V => by
        change Real.exp (-β * stepAction ρ V U) = Real.exp (-β * stepAction ρ U V)
        rw [stepAction_symm])
  obtain ⟨Δ, hΔ, hle⟩ := exists_exp_gap hδ
  exact ⟨norm_pos_iff.2 (transferOperator_ne_zero d L hρ β), Ω, hnorm, hpos, heig,
    huniq, Δ, hΔ, fun ψ hψ =>
    (hgap ψ hψ).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg ψ))⟩

end Operator

assert_no_sorry secondCountableTopology_of_noSmallSubgroups
assert_no_sorry transferOperator_ne_zero
assert_no_sorry transferOperator_groundState_gap
assert_pure_kernel secondCountableTopology_of_noSmallSubgroups
assert_pure_kernel transferOperator_ne_zero
assert_pure_kernel transferOperator_groundState_gap

end PhysProof.WilsonRepresentationGap
