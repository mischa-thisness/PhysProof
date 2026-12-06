import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Sparse Subframe (J-space geometry) — In-house formalization of the J-space geometry from Verbalizable Representations Form a Global Workspace in Language Models. -/

set_option linter.style.longLine false

namespace PhysProof.InformationTheory.SparseSubframe

open Metric Finset
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section ConeGeometry

variable {ι κ : Type*}

def sparseCone (v : ι → E) (S : Finset ι) : Set E :=
  {x | ∃ c : ι → ℝ, (∀ i ∈ S, 0 ≤ c i) ∧ x = ∑ i ∈ S, c i • v i}

def JSpace (v : ι → E) (k : ℕ) : Set E :=
  {x | ∃ S : Finset ι, S.card ≤ k ∧ x ∈ sparseCone v S}

theorem mem_sparseCone {v : ι → E} {S : Finset ι} {x : E} :
    x ∈ sparseCone v S ↔
      ∃ c : ι → ℝ, (∀ i ∈ S, 0 ≤ c i) ∧ x = ∑ i ∈ S, c i • v i := Iff.rfl

theorem mem_jSpace {v : ι → E} {k : ℕ} {x : E} :
    x ∈ JSpace v k ↔ ∃ S : Finset ι, S.card ≤ k ∧ x ∈ sparseCone v S := Iff.rfl

theorem zero_mem_sparseCone (v : ι → E) (S : Finset ι) :
    (0 : E) ∈ sparseCone v S :=
  ⟨fun _ => 0, fun _ _ => le_refl 0, by simp⟩

theorem zero_mem_jSpace (v : ι → E) (k : ℕ) : (0 : E) ∈ JSpace v k :=
  ⟨∅, by simp, zero_mem_sparseCone v ∅⟩

theorem jSpace_nonempty (v : ι → E) (k : ℕ) : (JSpace v k).Nonempty :=
  ⟨0, zero_mem_jSpace v k⟩

theorem sparseCone_mono {v : ι → E} {S T : Finset ι} (hST : S ⊆ T) :
    sparseCone v S ⊆ sparseCone v T := by
  classical
  rintro x ⟨c, hc, rfl⟩
  refine ⟨fun i => if i ∈ S then c i else 0, ?_, ?_⟩
  · intro i _
    by_cases hi : i ∈ S
    · simpa [hi] using hc i hi
    · simp [hi]
  · rw [← Finset.sum_subset hST (fun i _ hiS => by simp [hiS])]
    exact Finset.sum_congr rfl fun i hi => by simp [hi]

theorem jSpace_mono_k (v : ι → E) {k k' : ℕ} (h : k ≤ k') :
    JSpace v k ⊆ JSpace v k' :=
  fun _ ⟨S, hS, hx⟩ => ⟨S, hS.trans h, hx⟩

theorem smul_mem_sparseCone {v : ι → E} {S : Finset ι} {x : E}
    (hx : x ∈ sparseCone v S) {t : ℝ} (ht : 0 ≤ t) :
    t • x ∈ sparseCone v S := by
  obtain ⟨c, hc, rfl⟩ := hx
  refine ⟨fun i => t * c i, fun i hi => mul_nonneg ht (hc i hi), ?_⟩
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp [smul_smul]

theorem smul_mem_jSpace {v : ι → E} {k : ℕ} {x : E}
    (hx : x ∈ JSpace v k) {t : ℝ} (ht : 0 ≤ t) :
    t • x ∈ JSpace v k := by
  obtain ⟨S, hS, hxS⟩ := hx
  exact ⟨S, hS, smul_mem_sparseCone hxS ht⟩

theorem smul_single_mem_jSpace (v : ι → E) {k : ℕ} (hk : 1 ≤ k) (i : ι)
    {t : ℝ} (ht : 0 ≤ t) : t • v i ∈ JSpace v k := by
  classical
  refine ⟨{i}, by simpa using hk, fun j => if j = i then t else 0, ?_, ?_⟩
  · intro j hj
    rcases Finset.mem_singleton.mp hj with rfl
    simp [ht]
  · simp

theorem jSpace_eq_exact_union [Fintype ι] (v : ι → E) {k : ℕ}
    (hk : k ≤ Fintype.card ι) :
    JSpace v k = {x | ∃ S : Finset ι, S.card = k ∧ x ∈ sparseCone v S} := by
  ext x
  constructor
  · rintro ⟨S, hSk, hxS⟩
    obtain ⟨T, hST, hT⟩ := Finset.exists_superset_card_eq hSk hk
    exact ⟨T, hT, sparseCone_mono hST hxS⟩
  · rintro ⟨S, hSk, hxS⟩
    exact ⟨S, le_of_eq hSk, hxS⟩

theorem jSpace_mono_vocab {v : ι → E} {w : κ → E} {g : ι → κ}
    (hg : Function.Injective g) (hvw : ∀ i, w (g i) = v i) (k : ℕ) :
    JSpace v k ⊆ JSpace w k := by
  classical
  rintro x ⟨S, hSk, c, hc, rfl⟩
  refine ⟨S.image g, ?_, Function.extend g c (fun _ => 0), ?_, ?_⟩
  · exact (Finset.card_image_of_injective S hg).le.trans hSk
  · intro j hj
    obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp hj
    rw [hg.extend_apply]
    exact hc i hiS
  · rw [Finset.sum_image (fun i _ j _ h => hg h)]
    exact Finset.sum_congr rfl fun i hi => by rw [hg.extend_apply, hvw]

noncomputable def jDist (v : ι → E) (k : ℕ) (x : E) : ℝ :=
  Metric.infDist x (JSpace v k)

theorem jDist_nonneg (v : ι → E) (k : ℕ) (x : E) : 0 ≤ jDist v k x :=
  Metric.infDist_nonneg

theorem jDist_eq_zero_of_mem {v : ι → E} {k : ℕ} {x : E}
    (hx : x ∈ JSpace v k) : jDist v k x = 0 :=
  Metric.infDist_zero_of_mem hx

theorem jDist_anti_of_subset {v : ι → E} {w : κ → E} {k k' : ℕ}
    (h : JSpace v k ⊆ JSpace w k') (x : E) :
    jDist w k' x ≤ jDist v k x :=
  Metric.infDist_le_infDist_of_subset h (jSpace_nonempty v k)

theorem jDist_anti_vocab {v : ι → E} {w : κ → E} {g : ι → κ}
    (hg : Function.Injective g) (hvw : ∀ i, w (g i) = v i) (k : ℕ) (x : E) :
    jDist w k x ≤ jDist v k x :=
  jDist_anti_of_subset (jSpace_mono_vocab hg hvw k) x

theorem jDist_anti_k (v : ι → E) {k k' : ℕ} (h : k ≤ k') (x : E) :
    jDist v k' x ≤ jDist v k x :=
  jDist_anti_of_subset (jSpace_mono_k v h) x

theorem jDist_lipschitz (v : ι → E) (k : ℕ) :
    LipschitzWith 1 (jDist v k) :=
  Metric.lipschitz_infDist_pt (JSpace v k)

theorem subset_closure_of_jDist_le {v : ι → E} {w : κ → E} {k k' : ℕ}
    (h : ∀ x, jDist w k' x ≤ jDist v k x) :
    JSpace v k ⊆ closure (JSpace w k') := by
  intro x hx
  have h0 : jDist w k' x = 0 :=
    le_antisymm (by simpa [jDist_eq_zero_of_mem hx] using h x) (jDist_nonneg w k' x)
  exact (Metric.mem_closure_iff_infDist_zero (jSpace_nonempty w k')).mpr h0

end ConeGeometry

noncomputable def distProfile (μ : Finset E) (F : Set E) :
    EuclideanSpace ℝ {x // x ∈ μ} :=
  WithLp.toLp 2 fun x => Metric.infDist x.1 F

noncomputable def workspaceDelta (μ : Finset E) (F G : Set E) : ℝ :=
  dist (distProfile μ F) (distProfile μ G)

theorem workspaceDelta_eq_sqrt_sum (μ : Finset E) (F G : Set E) :
    workspaceDelta μ F G =
      Real.sqrt (∑ x ∈ μ.attach, (Metric.infDist x.1 F - Metric.infDist x.1 G) ^ 2) := by
  unfold workspaceDelta
  rw [EuclideanSpace.dist_eq, Finset.univ_eq_attach]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Real.dist_eq, sq_abs]
  rfl

theorem workspaceDelta_comm (μ : Finset E) (F G : Set E) :
    workspaceDelta μ F G = workspaceDelta μ G F :=
  dist_comm _ _

theorem workspaceDelta_self (μ : Finset E) (F : Set E) :
    workspaceDelta μ F F = 0 :=
  dist_self _

theorem workspaceDelta_nonneg (μ : Finset E) (F G : Set E) :
    0 ≤ workspaceDelta μ F G :=
  dist_nonneg

theorem workspaceDelta_triangle (μ : Finset E) (F G H : Set E) :
    workspaceDelta μ F H ≤ workspaceDelta μ F G + workspaceDelta μ G H :=
  dist_triangle _ _ _

theorem workspaceDelta_pseudo (F G : Set E) :
    workspaceDelta (∅ : Finset E) F G = 0 := by
  rw [workspaceDelta_eq_sqrt_sum]
  simp

noncomputable def containmentDefect (μ : Finset E) (F G : Set E) : ℝ :=
  Real.sqrt (∑ x ∈ μ.attach, max (Metric.infDist x.1 G - Metric.infDist x.1 F) 0 ^ 2)

theorem containmentDefect_eq_zero_of_subset (μ : Finset E) {F G : Set E}
    (hFG : F ⊆ G) (hF : F.Nonempty) :
    containmentDefect μ F G = 0 := by
  unfold containmentDefect
  have hzero : ∀ x ∈ μ.attach,
      max (Metric.infDist x.1 G - Metric.infDist x.1 F) 0 ^ 2 = 0 := by
    intro x _
    have hle : Metric.infDist x.1 G ≤ Metric.infDist x.1 F :=
      Metric.infDist_le_infDist_of_subset hFG hF
    have : max (Metric.infDist x.1 G - Metric.infDist x.1 F) 0 = 0 :=
      max_eq_right (sub_nonpos.mpr hle)
    rw [this]
    ring
  rw [Finset.sum_congr rfl hzero]
  simp

theorem containmentDefect_le_workspaceDelta (μ : Finset E) (F G : Set E) :
    containmentDefect μ F G ≤ workspaceDelta μ F G := by
  unfold containmentDefect
  rw [workspaceDelta_eq_sqrt_sum]
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun x _ => ?_
  rcases le_or_gt (Metric.infDist x.1 G - Metric.infDist x.1 F) 0 with h | h
  · rw [max_eq_right h]
    simpa using sq_nonneg (Metric.infDist x.1 F - Metric.infDist x.1 G)
  · rw [max_eq_left h.le]
    exact le_of_eq (by ring)

theorem readout_blind_to_residual (u x : E) (hu : ‖u‖ = 1) :
    ⟪u, x - ⟪u, x⟫_ℝ • u⟫_ℝ = 0 := by
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu]
  ring

theorem readout_determined_by_component (u x : E) (hu : ‖u‖ = 1) :
    ⟪u, ⟪u, x⟫_ℝ • u⟫_ℝ = ⟪u, x⟫_ℝ := by
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hu]
  ring

theorem small_component_carries_full_report
    (u w : E) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (huw : ⟪u, w⟫_ℝ = 0)
    (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : E,
      ⟪u, x⟫_ℝ = r ∧
      ⟪u, x - r • u⟫_ℝ = 0 ∧
      ‖r • u‖ ^ 2 ≤ ε * ‖x‖ ^ 2 := by
  set t : ℝ := |r| * Real.sqrt (1 / ε) with ht
  refine ⟨r • u + t • w, ?_, ?_, ?_⟩
  ·
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu, huw]
    ring
  ·
    rw [add_sub_cancel_left, real_inner_smul_right, huw]
    ring
  ·
    have hortho : ⟪r • u, t • w⟫_ℝ = 0 := by
      rw [real_inner_smul_left, real_inner_smul_right, huw]
      ring
    have hpyth : ‖r • u + t • w‖ ^ 2 = ‖r • u‖ ^ 2 + ‖t • w‖ ^ 2 := by
      rw [norm_add_sq_real, hortho]
      ring
    have hru : ‖r • u‖ ^ 2 = r ^ 2 := by
      rw [norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs]
    have htw : ‖t • w‖ ^ 2 = r ^ 2 * (1 / ε) := by
      rw [norm_smul, hw, mul_one, Real.norm_eq_abs, ht, abs_mul, abs_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (by positivity : (0:ℝ) ≤ 1 / ε), sq_abs]
    rw [hpyth, hru, htw, mul_add]
    have hcancel : ε * (r ^ 2 * (1 / ε)) = r ^ 2 := by
      field_simp
    rw [hcancel]
    nlinarith [mul_nonneg hε.le (sq_nonneg r)]

theorem readout_blindspot (u w : E) (hw : w ≠ 0) (huw : ⟪u, w⟫_ℝ = 0) :
    ∃ x y : E, x ≠ y ∧ ⟪u, x⟫_ℝ = ⟪u, y⟫_ℝ :=
  ⟨w, 0, hw, by simp [huw]⟩

section Tests

noncomputable def planeVocab : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  fun i => EuclideanSpace.single i (1 : ℝ)

example : planeVocab 0 ∈ JSpace planeVocab 1 := by
  simpa using smul_single_mem_jSpace planeVocab le_rfl 0 (zero_le_one (α := ℝ))

example : JSpace planeVocab 1 ⊆ JSpace planeVocab 2 :=
  jSpace_mono_k planeVocab (by norm_num)

example (μ : Finset (EuclideanSpace ℝ (Fin 2))) :
    containmentDefect μ (JSpace planeVocab 1) (JSpace planeVocab 1) = 0 :=
  containmentDefect_eq_zero_of_subset μ (subset_refl _) (jSpace_nonempty _ _)

end Tests

end PhysProof.InformationTheory.SparseSubframe

namespace PhysProof.InformationTheory.SparseSubframe
assert_no_sorry jSpace_mono_vocab
assert_no_sorry jDist_anti_vocab
assert_no_sorry subset_closure_of_jDist_le
assert_no_sorry workspaceDelta_triangle
assert_no_sorry containmentDefect_eq_zero_of_subset
assert_no_sorry containmentDefect_le_workspaceDelta
assert_no_sorry small_component_carries_full_report
assert_no_sorry readout_blindspot
assert_pure_kernel jSpace_mono_vocab
assert_pure_kernel jDist_anti_vocab
assert_pure_kernel subset_closure_of_jDist_le
assert_pure_kernel workspaceDelta_triangle
assert_pure_kernel containmentDefect_eq_zero_of_subset
assert_pure_kernel containmentDefect_le_workspaceDelta
assert_pure_kernel small_component_carries_full_report
assert_pure_kernel readout_blindspot
end PhysProof.InformationTheory.SparseSubframe
