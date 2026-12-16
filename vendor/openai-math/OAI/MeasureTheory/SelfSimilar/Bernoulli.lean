module
public import Mathlib.Probability.Independence.ZeroOne
public import Mathlib.Dynamics.Ergodic.Ergodic

public import OAI.MeasureTheory.SelfSimilar.MassDimension

@[expose] public section

namespace OAI

universe uα

section
open scoped BigOperators ENNReal
open MeasureTheory
open MeasureTheory Metric Set Filter
open scoped Topology ENNReal
open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology

namespace EntropyRateDimension
namespace Bernoulli

variable {α : Type uα} [MeasurableSpace α]

def shift (ω : ℕ → α) (n : ℕ) : α := ω (n+1)

theorem shift_measurable : Measurable (shift (α := α)) :=
  measurable_pi_iff.mpr fun n => measurable_pi_apply (n+1)

omit [MeasurableSpace α] in
theorem shift_iterate (n : ℕ) (ω : ℕ → α) (k : ℕ) :
    shift^[n] ω k = ω (k+n) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', shift, ih]
    congr 1
    omega

theorem shift_preserving (p : Measure α) [IsProbabilityMeasure p] :
    MeasurePreserving shift (Measure.infinitePi (fun _ : ℕ => p))
      (Measure.infinitePi (fun _ : ℕ => p)) where
  measurable := shift_measurable
  map_eq := by
    have hi : iIndepFun (fun n : ℕ => (@Function.eval ℕ (fun _ => α) n))
        (Measure.infinitePi fun _ : ℕ => p) :=
      iIndepFun_infinitePi (fun _ : ℕ => measurable_id)
    have hh := (hi.precomp Nat.succ_injective).map_fun_eq_infinitePi_map
      (fun n => measurable_pi_apply (n+1))
    change Measure.map (fun ω : ℕ → α => fun n => ω (n+1))
      (Measure.infinitePi fun _ : ℕ => p) = _
    simpa only [Measure.infinitePi_map_eval, Function.eval] using hh

theorem head_indep_tail (p : Measure α) [IsProbabilityMeasure p] :
    IndepFun (fun ω : ℕ → α => ω 0) shift (Measure.infinitePi fun _ : ℕ => p) := by
  let m : ℕ → MeasurableSpace (ℕ → α) := fun n =>
    MeasurableSpace.comap (fun ω : ℕ → α => ω n) inferInstance
  have hi : iIndep m (Measure.infinitePi fun _ : ℕ => p) :=
    iIndepFun_infinitePi (fun _ : ℕ => measurable_id)
  have h := indep_iSup_of_disjoint (fun n => (measurable_pi_apply n).comap_le) hi
    (S := {0}) (T := Set.range Nat.succ) (by
      apply Set.disjoint_left.mpr
      rintro n (hn : n = 0) ⟨k,hk⟩
      omega)
  apply indep_of_indep_of_le h
  · exact le_iSup_of_le 0 (le_iSup_of_le rfl le_rfl)
  · change MeasurableSpace.comap shift
      (⨆ k : ℕ, MeasurableSpace.comap (Function.eval k) (inferInstance : MeasurableSpace α)) ≤ _
    rw [MeasurableSpace.comap_iSup]
    apply iSup_le
    intro k
    rw [MeasurableSpace.comap_comp]
    exact le_iSup_of_le (k+1) (le_iSup_of_le ⟨k,rfl⟩ le_rfl)

theorem head_tail_law (p : Measure α) [IsProbabilityMeasure p] :
    (Measure.infinitePi fun _ : ℕ => p).map (fun ω => (ω 0,shift ω)) =
      p.prod (Measure.infinitePi fun _ : ℕ => p) := by
  rw [(head_indep_tail p).map_prod_eq_prod_map_map
    (measurable_pi_apply 0).aemeasurable shift_measurable.aemeasurable,
    Measure.infinitePi_map_eval, (shift_preserving p).map_eq]

theorem invariant_tail_measurable {s : Set (ℕ → α)} (hs : MeasurableSet s)
    (hinv : shift ⁻¹' s = s) :
    MeasurableSet[Filter.limsup (fun n : ℕ =>
      MeasurableSpace.comap (Function.eval n) (inferInstance : MeasurableSpace α)) atTop] s := by
  rw [Filter.limsup_eq_iInf_iSup_of_nat']
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  have hm : @Measurable (ℕ → α) (ℕ → α)
      (⨆ i : ℕ, MeasurableSpace.comap (fun ω : ℕ → α => ω (i+n)) (inferInstance : MeasurableSpace α))
      inferInstance (fun ω k => ω (k+n)) := by
    apply Measurable.of_comap_le
    change MeasurableSpace.comap (fun ω : ℕ → α => fun k => ω (k+n))
      (⨆ k : ℕ, MeasurableSpace.comap (Function.eval k) (inferInstance : MeasurableSpace α)) ≤ _
    rw [MeasurableSpace.comap_iSup]
    apply iSup_le
    intro k
    rw [MeasurableSpace.comap_comp]
    exact le_iSup (fun i : ℕ => MeasurableSpace.comap (fun ω : ℕ → α => ω (i+n))
      (inferInstance : MeasurableSpace α)) k
  have he : (fun ω : ℕ → α => fun k => ω (k+n)) = shift^[n] := by
    funext ω k
    exact (shift_iterate n ω k).symm
  rw [he] at hm
  have hi : (shift^[n]) ⁻¹' s = s := Function.IsFixedPt.preimage_iterate hinv n
  rw [← hi]
  exact hm hs

theorem shift_ergodic (p : Measure α) [IsProbabilityMeasure p] :
    Ergodic shift (Measure.infinitePi (fun _ : ℕ => p)) where
  toMeasurePreserving := shift_preserving p
  aeconst_set := by
    intro s hs hi
    let μ : Measure (ℕ → α) := Measure.infinitePi (fun _ : ℕ => p)
    obtain ⟨t, ht, hst⟩ := hs
    have hqmp : MeasureTheory.QuasiMeasurePreserving (shift (α := α)) μ μ :=
      (shift_preserving p).quasiMeasurePreserving
    have ht_inv : shift ⁻¹' t =ᵐ[μ] t :=
      (hqmp.preimage_ae_eq hst.symm).trans (hi.trans hst)
    have ht_iter : ∀ n : ℕ, (shift^[n]) ⁻¹' t =ᵐ[μ] t := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        have h1 : (shift^[n + 1]) ⁻¹' t = shift ⁻¹' ((shift^[n]) ⁻¹' t) := by
          ext ω; simp [Function.iterate_succ_apply]
        rw [h1]
        exact (hqmp.preimage_ae_eq ih).trans ht_inv
    let u : Set (ℕ → α) := ⋂ n : ℕ, ⋃ k : ℕ, (shift^[n + k]) ⁻¹' t
    have hu_meas : MeasurableSet u :=
      MeasurableSet.iInter fun n => MeasurableSet.iUnion fun k =>
        (shift_measurable.iterate (n + k)) ht
    have hu_inv : shift ⁻¹' u = u := by
      ext ω
      simp only [u, Set.mem_preimage, Set.mem_iInter, Set.mem_iUnion]
      constructor
      · intro h n
        obtain ⟨k, hk⟩ := h n
        refine ⟨k + 1, ?_⟩
        have heq : (n + k).succ = n + (k + 1) := by omega
        rw [← Function.iterate_succ_apply, heq] at hk
        exact hk
      · intro h n
        obtain ⟨k, hk⟩ := h (n + 1)
        refine ⟨k, ?_⟩
        have heq : n + 1 + k = (n + k) + 1 := by omega
        rw [heq, Function.iterate_succ_apply] at hk
        exact hk
    have hu_ae : u =ᵐ[μ] t := by
      have hall : ∀ᵐ ω ∂μ, ∀ m : ℕ, (shift^[m] ω ∈ t ↔ ω ∈ t) :=
        ae_all_iff.mpr fun m => ht_iter m
      filter_upwards [hall] with ω hω
      simp only [u, Set.mem_iInter, Set.mem_iUnion, Set.mem_preimage]
      constructor
      · intro h; obtain ⟨k, hk⟩ := h 0; exact (hω (0 + k)).mp hk
      · intro h n; exact ⟨0, (hω (n + 0)).mpr h⟩
    have hsu : s =ᵐ[μ] u := hst.trans hu_ae.symm
    have hind : iIndepFun (fun n : ℕ => (@Function.eval ℕ (fun _ => α) n)) μ :=
      iIndepFun_infinitePi (fun _ : ℕ => measurable_id)
    have hz := measure_zero_or_one_of_measurableSet_limsup_atTop
      (fun n => (measurable_pi_apply n).comap_le) hind
      (invariant_tail_measurable hu_meas hu_inv)
    apply eventuallyEmptyOrUniv_iff.mpr
    rcases hz with h0 | h1
    · right
      have hs0 : μ s = 0 := (measure_congr hsu).trans h0
      exact measure_eq_zero_iff_ae_notMem.mp hs0
    · left
      have huc : μ uᶜ = 0 := by
        rw [measure_compl hu_meas (measure_ne_top _ _), h1]
        simp
      have hsc : μ sᶜ = 0 := (measure_congr hsu.compl).trans huc
      simpa only [mem_compl_iff, not_not] using measure_eq_zero_iff_ae_notMem.mp hsc

end Bernoulli
end EntropyRateDimension
end

end OAI
