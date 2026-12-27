import PhysProof.Linter
import PhysProof.Foundations.Pregeometry.ChronologyDeterminesTopologyDistinguishing
import PhysProof.Foundations.Pregeometry.ChronologyDeterminesTopologyCausal
import PhysProof.Util.AssertPureKernel
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Util.AssertNoSorry

/-! Chronology of Flat Spacetimes — Flat spacetime over a finite-dimensional normed space meets every hypothesis of the chronology theorems; a time-periodic cylinder has a chronological bijection that is not continuous. -/

namespace PhysProof.Chronology

open Topology Set TopologicalSpace

variable {E : Type*} [NormedAddCommGroup E]

def flatChron (p q : ℝ × E) : Prop := ‖q.2 - p.2‖ < q.1 - p.1

def flatCausal (p q : ℝ × E) : Prop := ‖q.2 - p.2‖ ≤ q.1 - p.1

theorem norm_sub_triangle (a b c : E) : ‖c - a‖ ≤ ‖b - a‖ + ‖c - b‖ := by
  have h := norm_add_le (b - a) (c - b)
  rwa [sub_add_sub_cancel'] at h

theorem flatChron_isCausalFor : IsCausalFor (flatChron (E := E)) flatCausal where
  refl := fun a => by simp [flatCausal]
  trans := fun {a b c} h1 h2 => by
    unfold flatCausal at *
    linarith [norm_sub_triangle a.2 b.2 c.2]
  of_rel := fun h => le_of_lt h
  rel_left := fun {a b c} h1 h2 => by
    unfold flatCausal flatChron at *
    linarith [norm_sub_triangle a.2 b.2 c.2]
  rel_right := fun {a b c} h1 h2 => by
    unfold flatCausal flatChron at *
    linarith [norm_sub_triangle a.2 b.2 c.2]

theorem flat_shift_mem_closure (p : ℝ × E) (σ : ℝ) (hσ : σ ≠ 0) (A : Set (ℝ × E))
    (hA : ∀ s : ℝ, 0 < s → (p.1 + σ * s, p.2) ∈ A) : p ∈ closure A := by
  have hc : ContinuousWithinAt (fun s : ℝ => (p.1 + σ * s, p.2)) (Ioi 0) 0 :=
    Continuous.continuousWithinAt (by fun_prop)
  have h := hc.mem_closure (t := A) (by simp [closure_Ioi]) fun s hs => hA s hs
  simpa using h

theorem flatChron_isChronology : IsChronology (flatChron (E := E)) where
  trans := fun h1 h2 => flatChron_isCausalFor.rel_left (le_of_lt h1) h2
  isOpen_future := fun p => isOpen_lt (by fun_prop) (by fun_prop)
  isOpen_past := fun p => isOpen_lt (by fun_prop) (by fun_prop)
  mem_closure_future := fun p => flat_shift_mem_closure p 1 one_ne_zero _ fun s hs => by
    simpa [future, flatChron] using hs
  mem_closure_past := fun p => flat_shift_mem_closure p (-1) (by norm_num) _ fun s hs => by
    simpa [past, flatChron] using hs

theorem flatCausal_causallySimple : CausallySimple (flatCausal (E := E)) := fun p =>
  ⟨isClosed_le (by fun_prop) (by fun_prop), isClosed_le (by fun_prop) (by fun_prop)⟩

theorem flatCausal_antisymm (a b : ℝ × E) (h1 : flatCausal a b) (h2 : flatCausal b a) :
    a = b := by
  unfold flatCausal at *
  have h3 := norm_nonneg (b.2 - a.2)
  have h4 := norm_nonneg (a.2 - b.2)
  refine Prod.ext (by linarith) ?_
  have h5 : ‖b.2 - a.2‖ = 0 := by linarith
  exact (sub_eq_zero.1 (norm_eq_zero.1 h5)).symm

theorem flatChron_stronglyCausal : StronglyCausal (flatChron (E := E)) := by
  intro p U hU
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨Metric.ball p (ε / 4), Metric.ball_mem_nhds p (by linarith),
    fun a b c ha hc hab hbc => hεU ?_⟩
  have key : ∀ (q : ℝ × E) (δ : ℝ), q ∈ Metric.ball p δ ↔
      (-δ < q.1 - p.1 ∧ q.1 - p.1 < δ) ∧ ‖q.2 - p.2‖ < δ := fun q δ => by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_eq_norm, abs_lt]
  rw [key] at ha hc ⊢
  unfold flatChron at *
  have h1 := norm_nonneg (b.2 - a.2)
  have h2 := norm_nonneg (c.2 - b.2)
  have h3 := norm_sub_triangle p.2 a.2 b.2
  exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

theorem flat_future_injective (p q : ℝ × E) (h : future flatChron p = future flatChron q) :
    p = q :=
  flatCausal_antisymm p q
    ((causal_iff_future_subset flatChron_isChronology flatChron_isCausalFor
      flatCausal_causallySimple p q).2 h.ge)
    ((causal_iff_future_subset flatChron_isChronology flatChron_isCausalFor
      flatCausal_causallySimple q p).2 h.le)

theorem flat_past_injective (p q : ℝ × E) (h : past flatChron p = past flatChron q) :
    p = q :=
  flatCausal_antisymm p q
    ((causal_iff_past_subset flatChron_isChronology flatChron_isCausalFor
      flatCausal_causallySimple p q).2 h.le)
    ((causal_iff_past_subset flatChron_isChronology flatChron_isCausalFor
      flatCausal_causallySimple q p).2 h.ge)

theorem flatChron_futureDistinguishing : FutureDistinguishing (flatChron (E := E)) :=
  flat_future_injective

theorem flatChron_pastDistinguishing : PastDistinguishing (flatChron (E := E)) :=
  flat_past_injective

section Paths

variable [NormedSpace ℝ E]

theorem flatChron_hasTimelikePaths : HasTimelikePaths (flatChron (E := E)) := by
  intro a b hab
  refine ⟨fun t => a + t • (b - a), by fun_prop, by simp, by simp, fun s _ t _ hst => ?_,
    fun t _ => mem_univ _⟩
  unfold flatChron at *
  have h1 : (a + t • (b - a)).2 - (a + s • (b - a)).2 = (t - s) • (b.2 - a.2) := by
    simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, sub_smul]
    abel
  have h2 : (a + t • (b - a)).1 - (a + s • (b - a)).1 = (t - s) * (b.1 - a.1) := by
    simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
    ring
  rw [h1, h2, norm_smul, Real.norm_of_nonneg (by linarith)]
  exact mul_lt_mul_of_pos_left hab (by linarith)

theorem flatChron_locallySimple [FiniteDimensional ℝ E] :
    LocallySimple (flatChron (E := E)) := by
  intro p W hW
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨K, hK, hKW, hKc⟩ := local_compact_nhds hW
  refine ⟨K, hK, hKW, hKc, fun x y hxy => ?_⟩
  have hcl : IsClosed {z : (ℝ × E) × (ℝ × E) | flatCausal z.1 z.2} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hJ : flatCausal x y :=
    closure_minimal (fun z hz => show flatCausal z.1 z.2 from
      flatChron_isCausalFor.of_rel (TimelikePathIn.rel hz)) hcl hxy
  exact ⟨(causal_iff_future_subset flatChron_isChronology flatChron_isCausalFor
      flatCausal_causallySimple x y).1 hJ,
    (causal_iff_past_subset flatChron_isChronology flatChron_isCausalFor
      flatCausal_causallySimple x y).1 hJ⟩

end Paths

theorem flatChron_restrict (O : Set (ℝ × E)) (hO : IsOpen O) :
    IsChronology (fun a b : O => flatChron a.1 b.1) ∧
      StronglyCausal (fun a b : O => flatChron a.1 b.1) :=
  ⟨flatChron_isChronology.restrict hO, flatChron_stronglyCausal.restrict hO⟩

theorem isHomeomorph_of_chronology_iso_flat_open {F : Type*} [NormedAddCommGroup F]
    {O : Set (ℝ × E)} {P : Set (ℝ × F)} (hO : IsOpen O) (hP : IsOpen P) {f : O → P}
    (hb : Function.Bijective f)
    (hf : ∀ a b : O, flatChron a.1 b.1 ↔ flatChron (f a).1 (f b).1) : IsHomeomorph f :=
  isHomeomorph_of_bijective_of_chronology (flatChron_restrict O hO).1 (flatChron_restrict P hP).1
    (flatChron_restrict O hO).2 (flatChron_restrict P hP).2 hb hf

def cylinderChron (p q : AddCircle (1 : ℝ) × E) : Prop :=
  ∃ s t : ℝ, (s : AddCircle (1 : ℝ)) = p.1 ∧ (t : AddCircle (1 : ℝ)) = q.1 ∧
    flatChron (s, p.2) (t, q.2)

theorem cylinderChron_all (p q : AddCircle (1 : ℝ) × E) : cylinderChron p q := by
  obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective p.1
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective q.1
  obtain ⟨n, hn⟩ := exists_nat_gt (‖q.2 - p.2‖ - (t - s))
  refine ⟨s, t + n, hs, ?_, ?_⟩
  · have h1 : ((n : ℝ) : AddCircle (1 : ℝ)) = 0 :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨n, by simp⟩
    rw [AddCircle.coe_add, h1, add_zero]
    exact ht
  · show ‖q.2 - p.2‖ < t + n - s
    linarith

theorem cylinderChron_isChronology : IsChronology (cylinderChron (E := E)) := by
  have hf : ∀ p, future (cylinderChron (E := E)) p = univ := fun p =>
    eq_univ_of_forall (cylinderChron_all p)
  have hp : ∀ p, past (cylinderChron (E := E)) p = univ := fun p =>
    eq_univ_of_forall fun q => cylinderChron_all q p
  exact ⟨fun _ _ => cylinderChron_all _ _, fun p => by rw [hf]; exact isOpen_univ,
    fun p => by rw [hp]; exact isOpen_univ, fun p => by simp [hf], fun p => by simp [hp]⟩

theorem not_continuous_swap {X : Type*} [TopologicalSpace X] [T2Space X] [DecidableEq X]
    {x y : X} (hxy : x ≠ y) [(𝓝[≠] x).NeBot] : ¬ Continuous (Equiv.swap x y) := fun hc => by
  have h1 : Filter.Tendsto (Equiv.swap x y) (𝓝[≠] x) (𝓝 y) := by
    simpa using (hc.tendsto x).mono_left nhdsWithin_le_nhds
  have h2 : Filter.Tendsto (Equiv.swap x y) (𝓝[≠] x) (𝓝 x) := by
    refine (Filter.tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hxy)]
      with z hz hz'
    exact (Equiv.swap_apply_of_ne_of_ne hz hz').symm
  exact hxy (tendsto_nhds_unique h2 h1)

theorem cylinder_discontinuous_chronology_iso :
    ∃ f : AddCircle (1 : ℝ) × ℝ ≃ AddCircle (1 : ℝ) × ℝ,
      (∀ a b, cylinderChron a b ↔ cylinderChron (f a) (f b)) ∧ ¬ Continuous f := by
  classical
  have hne : ((0 : AddCircle (1 : ℝ)), (0 : ℝ)) ≠ (0, 1) := by simp
  haveI : (𝓝[≠] ((0 : AddCircle (1 : ℝ)), (0 : ℝ))).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    have hc : ContinuousWithinAt (fun s : ℝ => ((0 : AddCircle (1 : ℝ)), s)) (Ioi 0) 0 :=
      Continuous.continuousWithinAt (by fun_prop)
    refine hc.mem_closure (by simp [closure_Ioi]) fun s hs => ?_
    simpa using (ne_of_gt hs)
  exact ⟨Equiv.swap (0, 0) (0, 1),
    fun a b => iff_of_true (cylinderChron_all _ _) (cylinderChron_all _ _),
    not_continuous_swap hne⟩

theorem cylinder_not_stronglyCausal :
    ¬ StronglyCausal (cylinderChron (E := ℝ)) := fun hs => by
  obtain ⟨f, hf, hc⟩ := cylinder_discontinuous_chronology_iso
  exact hc (isHomeomorph_of_bijective_of_chronology cylinderChron_isChronology
    cylinderChron_isChronology hs hs f.bijective hf).continuous

end PhysProof.Chronology

namespace PhysProof.Chronology
assert_no_sorry cylinder_discontinuous_chronology_iso
assert_no_sorry isHomeomorph_of_chronology_iso_flat_open
assert_pure_kernel flatChron_isChronology
assert_pure_kernel flatChron_stronglyCausal
assert_pure_kernel flatChron_hasTimelikePaths
assert_pure_kernel flatChron_locallySimple
assert_pure_kernel flatChron_futureDistinguishing
assert_pure_kernel flatChron_pastDistinguishing
assert_pure_kernel flatCausal_causallySimple
assert_pure_kernel isHomeomorph_of_chronology_iso_flat_open
assert_pure_kernel cylinderChron_isChronology
assert_pure_kernel cylinder_discontinuous_chronology_iso
assert_pure_kernel cylinder_not_stronglyCausal
end PhysProof.Chronology
