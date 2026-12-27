import PhysProof.Physics.QFT.Reconstruction.ContinuationData
import OSReconstruction.SCV.ConnectedNeighborhood
import OSReconstruction.SCV.FourierLaplaceCore
import OSReconstruction.SCV.TotallyRealIdentity
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIClosedConeDamping
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! Locality of the Boundary Values — Euclidean permutation symmetry gives commuting fields at spacelike separation, by uniqueness of the continuation at the common Euclidean points. -/

noncomputable section

open MeasureTheory OSReconstruction PhysProof.OSSchwartz Set Filter Topology
open scoped SchwartzMap

namespace PhysProof.Bridge

abbrev RPt : Type := Fin 4 → ℝ

def rgaps {k : ℕ} : (Fin (k + 1) → RPt) →L[ℝ] (Fin k → RPt) :=
  ContinuousLinearMap.pi fun j =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) => RPt) j.succ -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) => RPt) j.castSucc

theorem rgaps_apply {k : ℕ} (x : Fin (k + 1) → RPt) (j : Fin k) (μ : Fin 4) :
    rgaps x j μ = x j.succ μ - x j.castSucc μ := rfl

theorem rgaps_eq {k : ℕ} (x : Fin (k + 1) → RPt) :
    rgaps x = BHW.reducedDiffMapReal (k + 1) 3 x := rfl

theorem gaps_cplx {k : ℕ} (x y : Fin (k + 1) → RPt) :
    gaps (Gap.cplx x y) = Gap.cplx (rgaps x) (rgaps y) := by
  funext j μ
  simp only [gaps, Gap.cplx, rgaps_apply]
  push_cast
  ring

theorem inOpenForwardCone_iff {v : RPt} : BHW.InOpenForwardCone 3 v ↔ v ∈ Gap.openCone := by
  rw [Gap.openCone, Set.mem_ofPred_eq, BHW.InOpenForwardCone, BHW.minkowski_sum_decomp,
    Gap.lorentz_self, Gap.sp_sq, Fin.sum_univ_three]
  change 0 < v 0 ∧ -(v 0) ^ 2 + (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) < 0 ↔ _
  rw [neg_add_eq_sub]

theorem sub_mem_openCone {k : ℕ} {y : Fin (k + 1) → RPt}
    (h : ∀ j : Fin k, y j.succ - y j.castSucc ∈ Gap.openCone) :
    ∀ i j : Fin (k + 1), i < j → y j - y i ∈ Gap.openCone := by
  intro i j
  induction j using Fin.induction with
  | zero => exact fun hij => absurd hij (Fin.not_lt_zero i)
  | succ j ih =>
    intro hij
    rcases (Fin.le_castSucc_iff.mpr hij).lt_or_eq with h1 | h1
    · rw [← sub_add_sub_cancel _ (y j.castSucc)]
      exact Gap.add_mem_openCone (h j) (Gap.openCone_subset (ih h1))
    · rw [h1]
      exact h j

theorem mem_orderedCone_iff {k : ℕ} {y : Fin (k + 1) → RPt} :
    y ∈ Gap.orderedCone (k + 1) ↔ rgaps y ∈ BHW.ProductForwardConeReal 3 k := by
  constructor
  · exact fun h j => inOpenForwardCone_iff.mpr (h _ _ j.castSucc_lt_succ)
  · exact fun h => sub_mem_openCone fun j => inOpenForwardCone_iff.mp (h j)

theorem mem_orderedTube_iff {n : ℕ} {z : Fin n → CPt} :
    z ∈ orderedTube n ↔ (fun i μ => (z i μ).im) ∈ Gap.orderedCone n := by
  simp only [orderedTube, Gap.orderedCone, Gap.openCone, Set.mem_ofPred_eq, Complex.sub_im]

theorem mem_orderedTube_succ {k : ℕ} {z : Fin (k + 1) → CPt} :
    z ∈ orderedTube (k + 1) ↔ gaps z ∈ BHW.ProductForwardCone 3 k := by
  rw [mem_orderedTube_iff, mem_orderedCone_iff]
  refine forall_congr' fun j => ?_
  simp only [gaps, Complex.sub_im]
  rfl

theorem isOpen_orderedCone (n : ℕ) : IsOpen (Gap.orderedCone n) := by
  have h : Gap.orderedCone n = ⋂ i, ⋂ j, ⋂ (_ : i < j),
      (fun y : Fin n → RPt => y j - y i) ⁻¹' Gap.openCone := by
    ext y
    simp only [Set.mem_iInter]
    rfl
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => Gap.isOpen_openCone.preimage (by fun_prop)

theorem isOpen_orderedTube (n : ℕ) : IsOpen (orderedTube n) := by
  have h : orderedTube n = (fun (z : Fin n → CPt) i μ => (z i μ).im) ⁻¹' Gap.orderedCone n :=
    Set.ext fun _ => mem_orderedTube_iff
  rw [h]
  exact (isOpen_orderedCone n).preimage (by fun_prop)

theorem nonempty_orderedCone (n : ℕ) : (Gap.orderedCone n).Nonempty := by
  refine ⟨fun i => ((i : ℕ) : ℝ) • Gap.timeVec, fun i j hij => ?_⟩
  have h : ((j : ℕ) : ℝ) • Gap.timeVec - ((i : ℕ) : ℝ) • Gap.timeVec ∈ Gap.openCone := by
    rw [← sub_smul]
    exact Gap.smul_mem_openCone Gap.timeVec_mem (sub_pos.mpr (Nat.cast_lt.mpr hij))
  exact h

theorem smul_mem_orderedCone {n : ℕ} {y : Fin n → RPt} (hy : y ∈ Gap.orderedCone n) {t : ℝ}
    (ht : 0 < t) : t • y ∈ Gap.orderedCone n := by
  intro i j hij
  have h := Gap.smul_mem_openCone (hy i j hij) ht
  rwa [show t • (fun μ => y j μ - y i μ) = fun μ => (t • y) j μ - (t • y) i μ from
    funext fun μ => mul_sub _ _ _] at h

theorem integral_zero_points (f : (Fin 0 → RPt) → ℂ) : ∫ x, f x = f 0 := by
  have h : (volume : Measure (Fin 0 → RPt)) = Measure.dirac 0 := Measure.volume_pi_eq_dirac 0
  rw [h, integral_dirac]

theorem integral_gaps {k : ℕ} (f : SchwartzNPoint 3 (k + 1)) (G : NPointDomain 3 k → ℂ)
    (hG : Integrable fun x : NPointDomain 3 (k + 1) => G (rgaps x) * f x) :
    (∫ x : NPointDomain 3 (k + 1), G (rgaps x) * f x) =
      ∫ ξ : NPointDomain 3 k, G ξ * diffVarReduction 3 k f ξ := by
  rw [BHW.integral_realDiffCoord_change_variables (d := 3) k _ hG]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  refine Eq.trans ?_ (integral_const_mul (G ξ) _)
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  change G (BHW.reducedDiffMapReal (k + 1) 3 _) * f _ = _
  rw [BHW.reducedDiffMapReal_realDiffCoordCLE_symm_prependBasepointReal,
    realDiffCoordCLE_symm_prependBasepointReal_eq_diffVarSection]

namespace TubeFamily

variable {ι : Type} [Fintype ι] [DecidableEq ι] {T : TensorType ι} {S : FamilyFunctions ι 3}
  (F : TubeFamily T S)

theorem kernel_succ {k : ℕ} (α : Fin (k + 1) → ι) (z : Fin (k + 1) → CPt) :
    F.kernel (k + 1) α z = (F.spectral k α).kernel (gaps z) := rfl

theorem W_succ {k : ℕ} (α : Fin (k + 1) → ι) (f : GNS.NTest (k + 1)) :
    F.W (k + 1) α f = F.w k α (diffVarReduction 3 k f) := rfl

theorem W_zero (α : Fin 0 → ι) (f : GNS.NTest 0) : F.W 0 α f = f 0 := rfl

theorem kernel_translate {n : ℕ} (α : Fin n → ι) (z : Fin n → CPt) (a : CPt) :
    F.kernel n α (fun i => z i + a) = F.kernel n α z := by
  cases n with
  | zero => rfl
  | succ k =>
    rw [kernel_succ, kernel_succ]
    refine congrArg _ (funext fun j => funext fun μ => ?_)
    exact add_sub_add_right_eq_sub _ _ _

theorem reducedBoundary (k : ℕ) (α : Fin (k + 1) → ι) :
    (F.spectral k α).reducedBoundaryDistribution = F.w k α :=
  OSIIReducedForwardTubeBoundarySpectralData.toSpectralData_reducedBoundaryDistribution
    ⟨F.w k α, F.support k α⟩

theorem holomorphic (n : ℕ) (α : Fin n → ι) :
    DifferentiableOn ℂ (F.kernel n α) (orderedTube n) := by
  cases n with
  | zero => exact differentiableOn_const 1
  | succ k =>
    refine (F.spectral k α).kernel_holomorphic.comp (f := gaps) ?_ fun z hz =>
      mem_orderedTube_succ.mp hz
    unfold gaps
    fun_prop

theorem growth (n : ℕ) (α : Fin n → ι) (K : Set (Fin n → Gap.Pt)) (hK : IsCompact K)
    (hKC : K ⊆ Gap.orderedCone n) :
    ∃ (C : ℝ) (M : ℕ), ∀ x, ∀ y ∈ K, ‖F.kernel n α (Gap.cplx x y)‖ ≤ C * (1 + ‖x‖) ^ M := by
  cases n with
  | zero => exact ⟨1, 0, fun x y _ => by simp [kernel]⟩
  | succ k =>
    obtain ⟨C, M, hC, hb⟩ := (F.spectral k α).kernel_compactSubsetGrowth (rgaps '' K)
      (hK.image rgaps.continuous) (image_subset_iff.mpr fun y hy => mem_orderedCone_iff.mp (hKC hy))
    refine ⟨C * (1 + ‖(rgaps : (Fin (k + 1) → RPt) →L[ℝ] _)‖) ^ M, M, fun x y hy => ?_⟩
    rw [kernel_succ, gaps_cplx]
    refine (hb (rgaps x) (rgaps y) (mem_image_of_mem _ hy)).trans ?_
    rw [mul_assoc, ← mul_pow]
    gcongr
    nlinarith [(rgaps : (Fin (k + 1) → RPt) →L[ℝ] _).le_opNorm x, norm_nonneg x,
      norm_nonneg (rgaps : (Fin (k + 1) → RPt) →L[ℝ] (Fin k → RPt))]

theorem integrable_slice {n : ℕ} (α : Fin n → ι) {y : Fin n → RPt} (hy : y ∈ Gap.orderedCone n)
    (f : GNS.NTest n) : Integrable fun x => F.kernel n α (Gap.cplx x y) * f x := by
  obtain ⟨C, M, h⟩ := F.growth n α {y} isCompact_singleton (singleton_subset_iff.mpr hy)
  refine Gap.Vectors.integrable_poly _ ?_ C M (fun x => h x y rfl) f
  exact (F.holomorphic n α).continuousOn.comp_continuous (Gap.continuous_cplx y)
    fun x => Gap.cplx_mem x hy

theorem integral_slice {k : ℕ} (α : Fin (k + 1) → ι) {y : Fin (k + 1) → RPt}
    (hy : y ∈ Gap.orderedCone (k + 1)) (f : GNS.NTest (k + 1)) :
    (∫ x, F.kernel (k + 1) α (Gap.cplx x y) * f x) =
      ∫ ξ : NPointDomain 3 k, (F.spectral k α).kernel (Gap.cplx ξ (rgaps y)) *
        diffVarReduction 3 k f ξ := by
  have h := F.integrable_slice α hy f
  simp only [kernel_succ, gaps_cplx] at h ⊢
  exact integral_gaps f (fun ξ => (F.spectral k α).kernel (Gap.cplx ξ (rgaps y))) h

theorem boundary (n : ℕ) (α : Fin n → ι) (η : Fin n → Gap.Pt) (hη : η ∈ Gap.orderedCone n)
    (f : GNS.NTest n) :
    Tendsto (fun ε : ℝ => ∫ x : Fin n → Gap.Pt, F.kernel n α (Gap.cplx x (ε • η)) * f x) (𝓝[>] 0)
      (𝓝 (F.W n α f)) := by
  cases n with
  | zero =>
    refine tendsto_const_nhds.congr fun ε => ?_
    rw [integral_zero_points, W_zero, kernel, one_mul]
  | succ k =>
    have h := (F.spectral k α).kernel_boundaryValue (rgaps η) (mem_orderedCone_iff.mp hη)
      (diffVarReduction 3 k f)
    rw [reducedBoundary] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [F.integral_slice α (smul_mem_orderedCone hη hε) f]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    refine congrArg (fun z => (F.spectral k α).kernel z * diffVarReduction 3 k f ξ)
      (funext fun j => funext fun μ => ?_)
    rw [map_smul, Gap.cplx]
    simp only [Pi.smul_apply, smul_eq_mul]
    push_cast
    rfl

end TubeFamily

end PhysProof.Bridge

end

noncomputable section

open Set Filter Topology
open scoped SchwartzMap ContDiff

namespace PhysProof.Bridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def FlatOff (U : Set E) (f : 𝓢(E, ℂ)) : Prop :=
  ∀ (k : ℕ), ∀ x ∉ U, iteratedFDeriv ℝ k f x = 0

theorem flatOff_of_support {U : Set E} {f : 𝓢(E, ℂ)} (hf : ∀ x, f x ≠ 0 → x ∈ U)
    (hU : Uᶜ ⊆ closure (interior Uᶜ)) : FlatOff U f := by
  intro k x hx
  have hc : IsClosed {y | iteratedFDeriv ℝ k f y = 0} :=
    isClosed_eq ((f.smooth ⊤).continuous_iteratedFDeriv (by exact_mod_cast le_top)) continuous_const
  refine closure_minimal (fun y hy => ?_) hc (hU hx)
  have h : (f : E → ℂ) =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [isOpen_interior.mem_nhds hy] with z hz
    by_contra h
    exact interior_subset hz (hf z h)
  exact ((h.iteratedFDeriv ℝ k).eq_of_nhds).trans (by simp)

theorem flat_bound {U : Set E} {f : 𝓢(E, ℂ)} (hf : FlatOff U f) (N M : ℕ) :
    ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ∀ y ∉ U, ‖x - y‖ ≤ 1 →
      (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ k f x‖ ≤ C * ‖x - y‖ ^ M := by
  induction M with
  | zero =>
    intro k
    refine ⟨2 ^ N * (Finset.Iic (N, k)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) f,
      by positivity, fun x y _ _ => ?_⟩
    rw [pow_zero, mul_one]
    exact SchwartzMap.one_add_le_sup_seminorm_apply (m := (N, k)) le_rfl le_rfl f x
  | succ M ih =>
    intro k
    obtain ⟨C, hC, h⟩ := ih (k + 1)
    refine ⟨2 ^ N * C, by positivity, fun x y hy hxy => ?_⟩
    have hd : Differentiable ℝ (iteratedFDeriv ℝ k f) :=
      (f.smooth ⊤).differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _)
    have hx : 0 < (1 + ‖x‖) ^ N := by positivity
    have hb : ∀ z ∈ segment ℝ y x, ‖fderiv ℝ (iteratedFDeriv ℝ k f) z‖ ≤
        2 ^ N * C * ‖x - y‖ ^ M / (1 + ‖x‖) ^ N := by
      intro z hz
      have h1 : ‖z - y‖ ≤ ‖x - y‖ := by
        obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
        have h2 : a • y + b • x - y = b • (x - y) := by
          rw [show a = 1 - b by linarith]
          module
        rw [h2, norm_smul, Real.norm_of_nonneg hb]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
      have h1' : ‖x - z‖ ≤ ‖x - y‖ := by
        obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
        have h2 : x - (a • y + b • x) = a • (x - y) := by
          rw [show b = 1 - a by linarith]
          module
        rw [h2, norm_smul, Real.norm_of_nonneg ha]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
      have h3 := h z y hy (h1.trans hxy)
      have h4 : 1 + ‖x‖ ≤ 2 * (1 + ‖z‖) := by
        have := norm_le_norm_add_norm_sub z x
        rw [norm_sub_rev] at this
        linarith [norm_nonneg z, h1'.trans hxy, norm_sub_rev z x]
      rw [norm_fderiv_iteratedFDeriv, le_div_iff₀ hx, mul_comm]
      calc (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ (k + 1) f z‖
          ≤ (2 * (1 + ‖z‖)) ^ N * ‖iteratedFDeriv ℝ (k + 1) f z‖ := by gcongr
        _ = 2 ^ N * ((1 + ‖z‖) ^ N * ‖iteratedFDeriv ℝ (k + 1) f z‖) := by rw [mul_pow, mul_assoc]
        _ ≤ 2 ^ N * (C * ‖z - y‖ ^ M) := by gcongr
        _ ≤ 2 ^ N * (C * ‖x - y‖ ^ M) := by gcongr
        _ = _ := by ring
    have h5 := (convex_segment y x).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hd z) hb (left_mem_segment ℝ y x) (right_mem_segment ℝ y x)
    rw [hf k y hy, sub_zero] at h5
    calc _ ≤ (1 + ‖x‖) ^ N * (2 ^ N * C * ‖x - y‖ ^ M / (1 + ‖x‖) ^ N * ‖x - y‖) := by gcongr
      _ = _ := by
        field_simp
        ring

def slot (s t : ℝ) (x : E) : ℝ × ℝ × E := (s, t, x)

theorem slot_temperate (s t : ℝ) : (slot (E := E) s t).HasTemperateGrowth := by
  have h : slot (E := E) s t = (fun _ : E => (s, t, (0 : E))) +
      ⇑((ContinuousLinearMap.inr ℝ ℝ (ℝ × E)).comp (ContinuousLinearMap.inr ℝ ℝ E)) := by
    funext x
    simp [slot]
  rw [h]
  exact (Function.HasTemperateGrowth.const _).add (ContinuousLinearMap.hasTemperateGrowth _)

theorem norm_iteratedFDeriv_slot_le {G : ℝ × ℝ × E → ℂ} (hG : ContDiff ℝ ∞ G) (s t : ℝ) (n : ℕ)
    (x : E) : ‖iteratedFDeriv ℝ n (fun x => G (slot s t x)) x‖ ≤
      ‖iteratedFDeriv ℝ n G (slot s t x)‖ := by
  let L : E →L[ℝ] ℝ × ℝ × E :=
    (ContinuousLinearMap.inr ℝ ℝ (ℝ × E)).comp (ContinuousLinearMap.inr ℝ ℝ E)
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun y => by simp [L, Prod.norm_def]
  have hs : ∀ x, (s, t, (0 : E)) + L x = slot s t x := fun x => by simp [L, slot]
  have h1 : (fun x => G (slot s t x)) = (fun p => G ((s, t, (0 : E)) + p)) ∘ L := by
    funext x
    exact congrArg G (hs x).symm
  have h2 : ContDiff ℝ ∞ fun p => G ((s, t, (0 : E)) + p) :=
    hG.comp (contDiff_const.add contDiff_id)
  rw [h1, L.iteratedFDeriv_comp_right h2 x (by exact_mod_cast le_top),
    iteratedFDeriv_comp_add_left, hs]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => hL

theorem flat_decay {U : Set E} {f : 𝓢(E, ℂ)} (hf : FlatOff U f) {Q : E → ℝ} {p : ℕ}
    (hQU : ∀ x ∈ U, Q x < 1 → ∃ y ∉ U, ‖x - y‖ ^ (p + 1) ≤ Q x) (N M k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 3 ≤ s → ∀ x, s * Q x ≤ 2 ∨ s ≤ ‖x‖ →
      (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ k f x‖ ≤ C * (2 / s) ^ M := by
  obtain ⟨C, hC, h⟩ := flat_bound hf N ((p + 1) * M) k
  let D := 2 ^ (N + M) * (Finset.Iic (N + M, k)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) f
  have hD : 0 ≤ D := by positivity
  refine ⟨C + D, by positivity, fun s hs x hx => ?_⟩
  have hs0 : 0 < s := by linarith
  have h0 : 0 ≤ (2 / s) ^ M := by positivity
  by_cases hU : x ∈ U
  swap
  · rw [hf k x hU, norm_zero, mul_zero]
    positivity
  rcases hx with hx | hx
  · have h1 : Q x ≤ 2 / s := (le_div_iff₀ hs0).mpr (by linarith)
    have h2 : 2 / s < 1 := (div_lt_one hs0).mpr (by linarith)
    obtain ⟨y, hy, hxy⟩ := hQU x hU (h1.trans_lt h2)
    have h3 : ‖x - y‖ ≤ 1 := (pow_le_one_iff_of_nonneg (norm_nonneg _) p.succ_ne_zero).mp
      (hxy.trans (h1.trans h2.le))
    refine (h x y hy h3).trans ?_
    rw [pow_mul]
    have h4 := pow_le_pow_left₀ (by positivity) (hxy.trans h1) M
    have h5 := mul_le_mul_of_nonneg_left h4 hC
    nlinarith [mul_nonneg hD h0]
  · have h1 : (1 + ‖x‖) ^ (N + M) * ‖iteratedFDeriv ℝ k f x‖ ≤ D :=
      SchwartzMap.one_add_le_sup_seminorm_apply (m := (N + M, k)) le_rfl le_rfl f x
    have h2 : s ^ M ≤ (1 + ‖x‖) ^ M := pow_le_pow_left₀ hs0.le (by linarith) M
    have h3 : (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ k f x‖ * s ^ M ≤ D := by
      refine le_trans ?_ h1
      rw [pow_add, mul_right_comm]
      gcongr
    have h4 : (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ k f x‖ ≤ D * (1 / s) ^ M := by
      rw [div_pow, one_pow, mul_one_div, le_div_iff₀ (by positivity)]
      exact h3
    have h5 : (1 / s) ^ M ≤ (2 / s) ^ M := by gcongr; norm_num
    nlinarith [mul_le_mul_of_nonneg_left h5 hD, mul_nonneg hC h0]

variable [FiniteDimensional ℝ E]

variable (E) in
def bump : ContDiffBump (0 : E) := ⟨1, 2, zero_lt_one, one_lt_two⟩

def cut (Q : E → ℝ) (p : ℝ × ℝ × E) : ℂ :=
  (SCV.smoothCutoff (p.1 * Q p.2.2 - 2) : ℂ) * ((bump E (p.2.1 • p.2.2) : ℝ) : ℂ)

theorem cut_temperate {Q : E → ℝ} (hQ : Q.HasTemperateGrowth) : (cut Q).HasTemperateGrowth := by
  have h1 : (fun p : ℝ × ℝ × E => p.1).HasTemperateGrowth :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × E)).hasTemperateGrowth
  have h2 : (fun p : ℝ × ℝ × E => p.2.1).HasTemperateGrowth :=
    ((ContinuousLinearMap.fst ℝ ℝ E).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × E))).hasTemperateGrowth
  have h3 : (fun p : ℝ × ℝ × E => p.2.2).HasTemperateGrowth :=
    ((ContinuousLinearMap.snd ℝ ℝ E).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × E))).hasTemperateGrowth
  have h4 : (fun x : E => ((bump E x : ℝ) : ℂ)).HasTemperateGrowth :=
    ((bump E).hasCompactSupport.comp_left (g := Complex.ofReal) rfl |>.toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (bump E).contDiff)).hasTemperateGrowth
  exact (SCV.smoothCutoff_complex_hasTemperateGrowth.comp
    ((h1.mul (hQ.comp h3)).sub (.const 2))).mul (h4.comp (h2.smul h3))

theorem cut_eq_one {Q : E → ℝ} {p : ℝ × ℝ × E} (h : 2 ≤ p.1 * Q p.2.2) (h' : ‖p.2.1 • p.2.2‖ ≤ 1) :
    cut Q p = 1 := by
  rw [cut, SCV.smoothCutoff_one_of_nonneg (by linarith),
    (bump E).one_of_mem_closedBall (mem_closedBall_zero_iff.mpr h')]
  simp

theorem cut_ne_zero {Q : E → ℝ} {p : ℝ × ℝ × E} (h : cut Q p ≠ 0) :
    1 ≤ p.1 * Q p.2.2 ∧ ‖p.2.1 • p.2.2‖ ≤ 2 := by
  constructor
  · by_contra h1
    refine h ?_
    rw [cut, SCV.smoothCutoff_zero_of_le_neg_one (by linarith)]
    simp
  · by_contra h1
    refine h ?_
    rw [cut, (bump E).zero_of_le_dist (by
      rw [dist_zero_right]
      exact (not_le.mp h1).le)]
    simp

theorem norm_cut_le (Q : E → ℝ) (p : ℝ × ℝ × E) : ‖cut Q p‖ ≤ 1 := by
  rw [cut, norm_mul, Complex.norm_real, Complex.norm_real, SCV.smoothCutoff_eq,
    Real.norm_of_nonneg (Real.smoothTransition.nonneg _), Real.norm_of_nonneg (bump E).nonneg]
  exact (mul_le_mul (Real.smoothTransition.le_one _) (bump E).le_one (bump E).nonneg
    zero_le_one).trans_eq (one_mul 1)

def cutMul (Q : E → ℝ) (s : ℝ) (f : 𝓢(E, ℂ)) : 𝓢(E, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x => cut Q (slot s s⁻¹ x)) f

theorem cutMul_tendsto {U : Set E} {f : 𝓢(E, ℂ)} (hf : FlatOff U f) {Q : E → ℝ}
    (hQ : Q.HasTemperateGrowth) {p : ℕ}
    (hQU : ∀ x ∈ U, Q x < 1 → ∃ y ∉ U, ‖x - y‖ ^ (p + 1) ≤ Q x) :
    Tendsto (fun s => cutMul Q s f) atTop (𝓝 f) := by
  refine ((schwartz_withSeminorms ℝ E ℂ).tendsto_nhds _ f).mpr fun ⟨k, n⟩ ε hε => ?_
  let G : ℝ × ℝ × E → ℂ := fun p => 1 - cut Q p
  have hG : G.HasTemperateGrowth := (Function.HasTemperateGrowth.const 1).sub (cut_temperate hQ)
  obtain ⟨a, C, hC, hb⟩ := hG.norm_iteratedFDeriv_le_uniform n
  choose D hD hd using flat_decay hf hQU (a + k) (a + 1)
  let B : ℝ := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (C * 4 ^ a * D (n - i) * 2)
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => by have := hD (n - i); positivity
  filter_upwards [eventually_ge_atTop 3, eventually_gt_atTop (B / ε)] with s hs hsB
  have hs0 : 0 < s := by linarith
  refine lt_of_le_of_lt ?_ ((div_lt_iff₀ hs0).mpr ((div_lt_iff₀ hε).mp hsB |>.trans_eq (mul_comm _ _)))
  refine SchwartzMap.seminorm_le_bound ℝ k n _ (by positivity) fun x => ?_
  have hfun : ⇑(cutMul Q s f - f) = -fun x => G (slot s s⁻¹ x) • f x := by
    funext x
    show cutMul Q s f x - f x = -((1 - cut Q (slot s s⁻¹ x)) * f x)
    rw [show cutMul Q s f x = cut Q (slot s s⁻¹ x) * f x from SchwartzMap.smulLeftCLM_apply_apply
      ((cut_temperate hQ).comp (slot_temperate s s⁻¹)) f x]
    ring
  rw [hfun, iteratedFDeriv_neg, Pi.neg_apply, norm_neg]
  have hGs : ContDiff ℝ ∞ fun x : E => G (slot s s⁻¹ x) :=
    (hG.comp (slot_temperate s s⁻¹)).1
  by_cases hx : s * Q x ≤ 2 ∨ s ≤ ‖x‖
  swap
  · rw [not_or, not_le, not_le] at hx
    have h0 : (fun x => G (slot s s⁻¹ x) • f x) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(show Continuous fun y => s * Q y from continuous_const.mul hQ.1.continuous).tendsto x
          |>.eventually (lt_mem_nhds hx.1),
        (isOpen_lt continuous_norm continuous_const).mem_nhds hx.2] with y hy1 hy2
      have h1 : cut Q (slot s s⁻¹ y) = 1 := cut_eq_one (le_of_lt hy1) (by
        show ‖s⁻¹ • y‖ ≤ 1
        rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_one₀ hs0]
        exact le_of_lt hy2)
      show (1 - cut Q (slot s s⁻¹ y)) • f y = 0
      rw [h1, sub_self, zero_smul]
    rw [(h0.iteratedFDeriv ℝ n).eq_of_nhds]
    have h1 : iteratedFDeriv ℝ n (fun _ : E => (0 : ℂ)) x = 0 := by simp
    rw [h1, norm_zero, mul_zero]
    positivity
  have h1 := norm_iteratedFDeriv_smul_le hGs (f.smooth ⊤) x (n := n) (by exact_mod_cast le_top)
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_le_sum fun i hi => ?_
  have h2 : ‖iteratedFDeriv ℝ i (fun x : E => G (slot s s⁻¹ x)) x‖ ≤
      C * (4 * (s / 2) * (1 + ‖x‖)) ^ a := by
    refine (norm_iteratedFDeriv_slot_le hG.1 _ _ i x).trans
      ((hb i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) _).trans ?_)
    have h3 : ‖slot s s⁻¹ x‖ ≤ s + ‖x‖ := by
      have h4 : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      simp only [slot, Prod.norm_def, Real.norm_of_nonneg hs0.le,
        Real.norm_of_nonneg (inv_nonneg.mpr hs0.le)]
      refine max_le (by linarith [norm_nonneg x]) (max_le (by linarith [norm_nonneg x]) (by linarith))
    gcongr
    nlinarith [norm_nonneg x]
  have h5 := hd (n - i) s hs x hx
  have h6 : ‖x‖ ^ k ≤ (1 + ‖x‖) ^ k := pow_le_pow_left₀ (norm_nonneg _) (by linarith) k
  calc ‖x‖ ^ k * ((n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun x : E => G (slot s s⁻¹ x)) x‖ *
        ‖iteratedFDeriv ℝ (n - i) f x‖)
      ≤ (1 + ‖x‖) ^ k * ((n.choose i : ℝ) * (C * (4 * (s / 2) * (1 + ‖x‖)) ^ a) *
        ‖iteratedFDeriv ℝ (n - i) f x‖) := by gcongr
    _ = (n.choose i : ℝ) * (C * 4 ^ a * (s / 2) ^ a) *
        ((1 + ‖x‖) ^ (a + k) * ‖iteratedFDeriv ℝ (n - i) f x‖) := by
      rw [mul_pow, mul_pow, pow_add]
      ring
    _ ≤ (n.choose i : ℝ) * (C * 4 ^ a * (s / 2) ^ a) * (D (n - i) * (2 / s) ^ (a + 1)) := by
      gcongr
    _ = (n.choose i : ℝ) * (C * 4 ^ a * D (n - i) * 2) * ((s / 2) * (2 / s)) ^ a / s := by
      rw [mul_pow, pow_succ]
      ring
    _ = _ := by
      rw [show s / 2 * (2 / s) = 1 by field_simp, one_pow, mul_one]

theorem exists_compact_approx {U : Set E} {f : 𝓢(E, ℂ)} (hf : FlatOff U f) {Q : E → ℝ}
    (hQ : Q.HasTemperateGrowth) {p : ℕ}
    (hQU : ∀ x ∈ U, Q x < 1 → ∃ y ∉ U, ‖x - y‖ ^ (p + 1) ≤ Q x)
    (hU : ∀ x ∈ closure U, 0 < Q x → x ∈ U) :
    ∃ g : ℕ → 𝓢(E, ℂ), (∀ m, HasCompactSupport (g m)) ∧ (∀ m, tsupport (g m) ⊆ U) ∧
      (∀ m x, ‖g m x‖ ≤ ‖f x‖) ∧ Tendsto g atTop (𝓝 f) := by
  have hfU : Function.support f ⊆ U := fun x hx => by
    by_contra h
    have h1 := congrArg norm (hf 0 x h)
    rw [norm_iteratedFDeriv_zero, norm_zero] at h1
    exact hx (norm_eq_zero.mp h1)
  have hcut : ∀ (s : ℝ) (x : E), cutMul Q s f x = cut Q (slot s s⁻¹ x) * f x := fun s x =>
    SchwartzMap.smulLeftCLM_apply_apply ((cut_temperate hQ).comp (slot_temperate s s⁻¹)) f x
  have hs : ∀ (m : ℕ) (x : E), cutMul Q (m + 1) f x ≠ 0 →
      1 ≤ (m + 1 : ℝ) * Q x ∧ ‖x‖ ≤ 2 * (m + 1) ∧ x ∈ U := fun m x hx => by
    rw [hcut] at hx
    obtain ⟨h1, h2⟩ := cut_ne_zero (left_ne_zero_of_mul hx)
    refine ⟨h1, ?_, hfU (right_ne_zero_of_mul hx)⟩
    have h3 : ‖(m + 1 : ℝ)⁻¹ • x‖ ≤ 2 := h2
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)] at h3
    linarith
  refine ⟨fun m => cutMul Q (m + 1) f, fun m => ?_, fun m x hx => ?_, fun m x => ?_,
    (cutMul_tendsto hf hQ hQU).comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)⟩
  · refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : E) (2 * (m + 1))) fun x hx => ?_
    exact mem_closedBall_zero_iff.mpr (hs m x hx).2.1
  · have h1 : IsClosed {x : E | 1 ≤ (m + 1 : ℝ) * Q x} :=
      isClosed_le continuous_const (continuous_const.mul hQ.1.continuous)
    have h2 : 1 ≤ (m + 1 : ℝ) * Q x := closure_minimal (fun y hy => (hs m y hy).1) h1 hx
    exact hU x (closure_mono (fun y hy => (hs m y hy).2.2) hx)
      (pos_of_mul_pos_right (zero_lt_one.trans_le h2) (by positivity))
  · rw [hcut, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_cut_le _ _)

end PhysProof.Bridge

end

noncomputable section

open MeasureTheory OSReconstruction PhysProof.OSSchwartz Set Filter Topology
open scoped SchwartzMap

namespace PhysProof.Bridge

def chron (n : ℕ) : Set (Fin n → RPt) := {x | ∀ i j, i < j → x i 0 < x j 0}

theorem isOpen_chron (n : ℕ) : IsOpen (chron n) := by
  have h : chron n = ⋂ i, ⋂ j, ⋂ (_ : i < j), {x | x i 0 < x j 0} := by
    ext x
    simp [chron]
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_lt (by fun_prop) (by fun_prop)

theorem euclid_mem_orderedTube {n : ℕ} {x : Fin n → RPt} (hx : x ∈ chron n) :
    Gap.euclid x ∈ orderedTube n := by
  rw [mem_orderedTube_iff]
  intro i j hij
  have h := Gap.smul_mem_openCone Gap.timeVec_mem (sub_pos.mpr (hx i j hij))
  refine (congrArg (· ∈ Gap.openCone) (funext fun μ => ?_)).mp h
  by_cases hμ : μ = 0 <;> simp [Gap.euclid, Gap.timeVec, hμ]

def setTime {n : ℕ} (x : Fin n → RPt) (i : Fin n) (t : ℝ) : Fin n → RPt :=
  Function.update x i (Function.update (x i) 0 t)

theorem setTime_same {n : ℕ} (x : Fin n → RPt) (i : Fin n) (t : ℝ) : setTime x i t i 0 = t := by
  simp [setTime]

theorem setTime_ne {n : ℕ} (x : Fin n → RPt) {i j : Fin n} (t : ℝ) (h : j ≠ i) :
    setTime x i t j = x j := by
  simp [setTime, h]

theorem norm_sub_setTime {n : ℕ} (x : Fin n → RPt) (i : Fin n) (t : ℝ) :
    ‖x - setTime x i t‖ ≤ |x i 0 - t| := by
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun j =>
    (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun μ => ?_
  by_cases hj : j = i
  · subst hj
    by_cases hμ : μ = 0
    · subst hμ
      simp [setTime]
    · simp [setTime, hμ]
  · simp [setTime_ne x t hj]

theorem chron_compl_subset (n : ℕ) : (chron n)ᶜ ⊆ closure (interior (chron n)ᶜ) := by
  intro x hx
  obtain ⟨i, j, hij, h⟩ : ∃ i j, i < j ∧ x j 0 ≤ x i 0 := by simpa [chron] using hx
  have hopen : IsOpen {y : Fin n → RPt | y j 0 < y i 0} := isOpen_lt (by fun_prop) (by fun_prop)
  have hsub : {y : Fin n → RPt | y j 0 < y i 0} ⊆ interior (chron n)ᶜ :=
    interior_maximal (fun y hy hc => lt_asymm hy (hc i j hij)) hopen
  refine mem_closure_iff_nhds.mpr fun V hV => ?_
  have hc : Continuous fun ε : ℝ => setTime x i (x i 0 + ε) := by
    unfold setTime
    fun_prop
  have h0 : setTime x i (x i 0 + 0) = x := by simp [setTime]
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), setTime x i (x i 0 + ε) ∈ V :=
    nhdsWithin_le_nhds (hc.tendsto 0 (by rw [h0]; exact hV))
  obtain ⟨ε, hε, hpos⟩ := (h1.and self_mem_nhdsWithin).exists
  refine ⟨_, hε, hsub ?_⟩
  show setTime x i _ j 0 < setTime x i _ i 0
  rw [setTime_same, setTime_ne x _ hij.ne']
  exact h.trans_lt (lt_add_of_pos_right _ hpos)

def pairs (n : ℕ) : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2

def chronPoly (n : ℕ) (x : Fin n → RPt) : ℝ := ∏ p ∈ pairs n, (x p.2 0 - x p.1 0)

theorem time_temperate {n : ℕ} (i : Fin n) :
    (fun x : Fin n → RPt => x i 0).HasTemperateGrowth :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => RPt) i)).hasTemperateGrowth

theorem chronPoly_temperate (n : ℕ) : (chronPoly n).HasTemperateGrowth := by
  unfold chronPoly
  induction pairs n using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    simp only [Finset.prod_insert hp]
    exact ((time_temperate p.2).sub (time_temperate p.1)).mul ih

theorem chronPoly_near (n : ℕ) : ∃ p : ℕ, ∀ x ∈ chron n, chronPoly n x < 1 →
    ∃ y ∉ chron n, ‖x - y‖ ^ (p + 1) ≤ chronPoly n x := by
  refine ⟨(pairs n).card - 1, fun x hx h => ?_⟩
  have hne : (pairs n).Nonempty := by
    by_contra h1
    rw [chronPoly, Finset.not_nonempty_iff_eq_empty.mp h1, Finset.prod_empty] at h
    exact lt_irrefl _ h
  obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image (pairs n) (fun p => x p.2 0 - x p.1 0) hne
  have hpos : ∀ q ∈ pairs n, 0 < x q.2 0 - x q.1 0 := fun q hq =>
    sub_pos.mpr (hx _ _ (Finset.mem_filter.mp hq).2)
  have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  refine ⟨setTime x p.1 (x p.2 0), fun hc => ?_, ?_⟩
  · have h1 := hc p.1 p.2 hlt
    rw [setTime_same, setTime_ne x _ hlt.ne'] at h1
    exact lt_irrefl _ h1
  · rw [Nat.sub_add_cancel hne.card_pos]
    have h1 : ‖x - setTime x p.1 (x p.2 0)‖ ≤ x p.2 0 - x p.1 0 := by
      refine (norm_sub_setTime x p.1 _).trans_eq ?_
      rw [abs_sub_comm, abs_of_pos (hpos p hp)]
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 _).trans ?_
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => (hpos p hp).le) fun q hq => hmin q hq

theorem exists_chron_approx {n : ℕ} {f : GNS.NTest n} (hf : FlatOff (chron n) f) :
    ∃ g : ℕ → GNS.NTest n, (∀ m, HasCompactSupport (g m)) ∧ (∀ m, tsupport (g m) ⊆ chron n) ∧
      (∀ m x, ‖g m x‖ ≤ ‖f x‖) ∧ Tendsto g atTop (𝓝 f) := by
  obtain ⟨p, hp⟩ := chronPoly_near n
  refine exists_compact_approx hf (chronPoly_temperate n) hp ?_
  intro x hx h i j hij
  have h1 : x i 0 ≤ x j 0 := closure_minimal (s := chron n) (t := {x | x i 0 ≤ x j 0})
    (fun y hy => (hy i j hij).le) (isClosed_le (by fun_prop) (by fun_prop)) hx
  refine lt_of_le_of_ne h1 fun h2 => h.ne' ?_
  exact Finset.prod_eq_zero (i := (i, j)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
    (sub_eq_zero.mpr h2.symm)

end PhysProof.Bridge

end

noncomputable section

open MeasureTheory OSReconstruction PhysProof.OSSchwartz Set Filter Topology
open scoped SchwartzMap

namespace PhysProof.Bridge

theorem isAddHaarMeasure_points (n : ℕ) :
    (volume : Measure (Fin n → RPt)).IsAddHaarMeasure :=
  Measure.instIsAddHaarMeasureForallVolumeOfMeasurableAddOfSigmaFinite

attribute [local instance] isAddHaarMeasure_points

theorem le_infDist_cone {k : ℕ} {t : Fin k → RPt} {δ : ℝ} (hδ : 0 < δ)
    (h0 : ∀ j, δ ≤ t j 0) (h1 : ∀ j μ, μ ≠ 0 → t j μ = 0)
    (hne : (osiiReducedForwardFlatCone 3 k)ᶜ.Nonempty) :
    δ / 3 ≤ Metric.infDist (BHW.flattenCfgReal k 3 t) (osiiReducedForwardFlatCone 3 k)ᶜ := by
  refine (Metric.le_infDist hne).mpr fun y hy => ?_
  by_contra hlt
  refine hy fun j => inOpenForwardCone_iff.mpr ?_
  rw [not_le, dist_eq_norm] at hlt
  let v : RPt := BHW.unflattenCfgReal k 3 y j
  have h2 : ∀ μ, |t j μ - v μ| < δ / 3 := fun μ => by
    refine lt_of_le_of_lt ?_ hlt
    have h3 := norm_le_pi_norm (BHW.flattenCfgReal k 3 t - y) (finProdFinEquiv (j, μ))
    have h4 : BHW.flattenCfgReal k 3 t (finProdFinEquiv (j, μ)) = t j μ := by
      simp [BHW.flattenCfgReal]
    rw [Pi.sub_apply, h4] at h3
    exact h3
  have h5 : ∀ μ, μ ≠ 0 → v μ ^ 2 ≤ (δ / 3) ^ 2 := fun μ hμ => by
    have h6 := h2 μ
    rw [h1 j μ hμ, zero_sub, abs_neg] at h6
    exact sq_le_sq' (abs_lt.mp h6).1.le (abs_lt.mp h6).2.le
  have h7 := (abs_lt.mp (h2 0)).2
  have h8 := h0 j
  rw [Gap.mem_openCone]
  refine lt_of_pow_lt_pow_left₀ 2 (by linarith) ?_
  rw [Gap.sp_sq]
  nlinarith [h5 1 (by decide), h5 2 (by decide), h5 3 (by decide)]

theorem im_flatten_gaps_euclid {k : ℕ} (x : Fin (k + 1) → RPt) :
    (fun i => (BHW.flattenCfg k 3 (gaps (Gap.euclid x)) i).im) =
      BHW.flattenCfgReal k 3 fun j μ => if μ = 0 then x j.succ 0 - x j.castSucc 0 else 0 := by
  funext i
  obtain ⟨⟨j, μ⟩, rfl⟩ := finProdFinEquiv.surjective i
  by_cases hμ : μ = 0 <;>
    simp [BHW.flattenCfg, BHW.flattenCfgReal, gaps, Gap.euclid, hμ]

theorem norm_flatten_gaps_euclid {k : ℕ} (x : Fin (k + 1) → RPt) :
    ‖BHW.flattenCfg k 3 (gaps (Gap.euclid x))‖ ≤ 2 * ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  obtain ⟨⟨j, μ⟩, rfl⟩ := finProdFinEquiv.surjective i
  have h : ∀ (i : Fin (k + 1)) μ, ‖Gap.euclid x i μ‖ ≤ ‖x‖ := fun i μ => by
    refine le_trans ?_ ((norm_le_pi_norm (x i) μ).trans (norm_le_pi_norm x i))
    by_cases hμ : μ = 0 <;> simp [Gap.euclid, hμ]
  have h1 : BHW.flattenCfg k 3 (gaps (Gap.euclid x)) (finProdFinEquiv (j, μ)) =
      Gap.euclid x j.succ μ - Gap.euclid x j.castSucc μ := by
    simp [BHW.flattenCfg, gaps]
  rw [h1, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h _ _) (h _ _))

namespace TubeFamily

variable {ι : Type} [Fintype ι] [DecidableEq ι] {T : TensorType ι} {S : FamilyFunctions ι 3}
  (F : TubeFamily T S)

theorem norm_kernel_euclid_le {k : ℕ} (α : Fin (k + 1) → ι) :
    ∃ (C : ℝ) (N M : ℕ), 0 < C ∧ ∀ (x : Fin (k + 1) → RPt) (δ : ℝ), 0 < δ → δ ≤ 1 →
      (∀ j : Fin k, δ ≤ x j.succ 0 - x j.castSucc 0) →
        ‖F.kernel (k + 1) α (Gap.euclid x)‖ ≤ C * (1 + ‖x‖) ^ N * (1 / δ) ^ M := by
  obtain ⟨C, N, M, hC, h⟩ := (F.spectral k α).flatKernel_vladimirov_growth
  refine ⟨C * 2 ^ N * 4 ^ M, N, M, by positivity, fun x δ hδ hδ1 hx => ?_⟩
  have hx' : x ∈ chron (k + 1) := by
    have h1 := sub_mem_openCone (y := fun i => x i 0 • Gap.timeVec) fun j => by
      rw [← sub_smul]
      exact Gap.smul_mem_openCone Gap.timeVec_mem (hδ.trans_le (hx j))
    intro i j hij
    have h2 := (h1 i j hij).1
    simpa [Gap.timeVec] using h2
  have hz := (osiiReducedForwardTube_iff_flattenCfg_mem _).mp
    (mem_orderedTube_succ.mp (euclid_mem_orderedTube hx'))
  refine (h _ hz).trans ?_
  have h2 : 1 + ‖BHW.flattenCfg k 3 (gaps (Gap.euclid x))‖ ≤ 2 * (1 + ‖x‖) := by
    linarith [norm_flatten_gaps_euclid x, norm_nonneg x]
  have h3 : 1 + (Metric.infDist (fun i => (BHW.flattenCfg k 3 (gaps (Gap.euclid x)) i).im)
      (osiiReducedForwardFlatCone 3 k)ᶜ)⁻¹ ≤ 4 * (1 / δ) := by
    have h5 : 1 ≤ 1 / δ := (le_div_iff₀ hδ).mpr (by linarith)
    by_cases hne : (osiiReducedForwardFlatCone 3 k)ᶜ.Nonempty
    · have h4 : δ / 3 ≤ _ := le_infDist_cone hδ (t := fun j μ =>
        if μ = 0 then x j.succ 0 - x j.castSucc 0 else 0) (fun j => by simpa using hx j)
        (fun j μ hμ => by simp [hμ]) hne
      rw [← im_flatten_gaps_euclid] at h4
      have h6 := inv_anti₀ (by positivity) h4
      rw [inv_div, show 3 / δ = 3 * (1 / δ) by ring] at h6
      linarith
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Metric.infDist_empty, inv_zero]
      linarith
  have h7 : 0 ≤ 1 + (Metric.infDist (fun i => (BHW.flattenCfg k 3 (gaps (Gap.euclid x)) i).im)
      (osiiReducedForwardFlatCone 3 k)ᶜ)⁻¹ := by
    have := Metric.infDist_nonneg (x := fun i => (BHW.flattenCfg k 3 (gaps (Gap.euclid x)) i).im)
      (s := (osiiReducedForwardFlatCone 3 k)ᶜ)
    positivity
  calc _ ≤ C * (2 * (1 + ‖x‖)) ^ N * (4 * (1 / δ)) ^ M := by gcongr
    _ = _ := by rw [mul_pow, mul_pow]; ring

theorem weighted_bound {n : ℕ} (α : Fin n → ι) {f : GNS.NTest n} (hf : FlatOff (chron n) f)
    (R : ℕ) : ∃ C : ℝ, ∀ x,
      (1 + ‖x‖) ^ R * ‖F.kernel n α (Gap.euclid x) * f x‖ ≤ C := by
  have hdecay : ∀ N : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ x, (1 + ‖x‖) ^ N * ‖f x‖ ≤ D := fun N =>
    ⟨2 ^ N * (Finset.Iic (N, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) f, by positivity,
      fun x => by
        have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N, 0)) le_rfl le_rfl f x
        rwa [norm_iteratedFDeriv_zero] at h⟩
  cases n with
  | zero =>
    obtain ⟨D, _, hD⟩ := hdecay R
    exact ⟨D, fun x => by simpa [kernel] using hD x⟩
  | succ k =>
    obtain ⟨C, N, M, hC, hK⟩ := F.norm_kernel_euclid_le α
    obtain ⟨D, hD0, hD⟩ := hdecay (R + N)
    obtain ⟨B, hB0, hB⟩ := flat_bound hf (R + N) M 0
    refine ⟨C * (D + B), fun x => ?_⟩
    by_cases hx : x ∈ chron (k + 1)
    swap
    · have h0 := hf 0 x hx
      rw [← norm_eq_zero, norm_iteratedFDeriv_zero, norm_eq_zero] at h0
      rw [h0, mul_zero, norm_zero, mul_zero]
      positivity
    have key : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → (∀ j : Fin k, δ ≤ x j.succ 0 - x j.castSucc 0) →
        (1 + ‖x‖) ^ (R + N) * ‖f x‖ ≤ (D + B) * δ ^ M →
          (1 + ‖x‖) ^ R * ‖F.kernel (k + 1) α (Gap.euclid x) * f x‖ ≤ C * (D + B) := by
      intro δ h1 h2 h3 h4
      rw [norm_mul]
      calc _ ≤ (1 + ‖x‖) ^ R * (C * (1 + ‖x‖) ^ N * (1 / δ) ^ M * ‖f x‖) := by
            gcongr
            exact hK x δ h1 h2 h3
        _ = C * (1 / δ) ^ M * ((1 + ‖x‖) ^ (R + N) * ‖f x‖) := by rw [pow_add]; ring
        _ ≤ C * (1 / δ) ^ M * ((D + B) * δ ^ M) := by gcongr
        _ = C * (D + B) * (1 / δ * δ) ^ M := by rw [mul_pow]; ring
        _ = _ := by rw [one_div_mul_cancel h1.ne', one_pow, mul_one]
    by_cases hg : ∀ j : Fin k, 1 ≤ x j.succ 0 - x j.castSucc 0
    · exact key 1 one_pos le_rfl hg (by
        rw [one_pow, mul_one]
        linarith [hD x])
    · obtain ⟨j1, hj1⟩ := not_forall.mp hg
      obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ
        (fun j : Fin k => x j.succ 0 - x j.castSucc 0) ⟨j1, Finset.mem_univ _⟩
      have hpos : 0 < x j.succ 0 - x j.castSucc 0 := sub_pos.mpr (hx _ _ j.castSucc_lt_succ)
      have hle : x j.succ 0 - x j.castSucc 0 ≤ 1 :=
        (hj j1 (Finset.mem_univ _)).trans (not_le.mp hj1).le
      refine key _ hpos hle (fun i => hj i (Finset.mem_univ _)) ?_
      have h1 : ‖x - setTime x j.castSucc (x j.succ 0)‖ ≤ x j.succ 0 - x j.castSucc 0 := by
        refine (norm_sub_setTime x _ _).trans_eq ?_
        rw [abs_sub_comm, abs_of_pos hpos]
      have h2 : setTime x j.castSucc (x j.succ 0) ∉ chron (k + 1) := fun hc => by
        have h3 := hc _ _ j.castSucc_lt_succ
        rw [setTime_same, setTime_ne x _ j.castSucc_lt_succ.ne'] at h3
        exact lt_irrefl _ h3
      have h4 := hB x _ h2 (h1.trans hle)
      rw [norm_iteratedFDeriv_zero] at h4
      refine h4.trans ?_
      gcongr
      linarith

theorem integrable_flat {n : ℕ} (α : Fin n → ι) {f : GNS.NTest n} (hf : FlatOff (chron n) f) :
    Integrable fun x => F.kernel n α (Gap.euclid x) * f x := by
  obtain ⟨R, hR⟩ := (inferInstance : (volume : Measure (Fin n → RPt)).HasTemperateGrowth).exists_integrable
  obtain ⟨C, hC⟩ := F.weighted_bound α hf R
  refine (hR.const_mul C).mono' ?_ (Eventually.of_forall fun x => ?_)
  · have h0 : (fun x => F.kernel n α (Gap.euclid x) * f x) =
        (chron n).indicator fun x => F.kernel n α (Gap.euclid x) * f x := by
      funext x
      by_cases hx : x ∈ chron n
      · rw [indicator_of_mem hx]
      · have h1 := hf 0 x hx
        rw [← norm_eq_zero, norm_iteratedFDeriv_zero, norm_eq_zero] at h1
        rw [indicator_of_notMem hx, h1, mul_zero]
    rw [h0, aestronglyMeasurable_indicator_iff (isOpen_chron n).measurableSet]
    refine ContinuousOn.aestronglyMeasurable (ContinuousOn.mul ?_ f.continuous.continuousOn)
      (isOpen_chron n).measurableSet
    exact (F.holomorphic n α).continuousOn.comp (Gap.continuous_euclid n).continuousOn
      fun x hx => euclid_mem_orderedTube hx
  · rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
      le_div_iff₀ (by positivity), mul_comm]
    exact hC x

theorem flatOff_of_ordered {n : ℕ} (f : GNS.NTest n)
    (hf : ∀ x, f x ≠ 0 → ∀ i j, i < j → x i 0 < x j 0) : FlatOff (chron n) f :=
  flatOff_of_support hf (chron_compl_subset n)

theorem integrable_euclid {n : ℕ} (α : Fin n → ι) (f : _root_.ZeroDiagonalSchwartz 3 n)
    (hf : ∀ x, f.1 x ≠ 0 → ∀ i j, i < j → x i 0 < x j 0) :
    Integrable fun x => F.kernel n α (Gap.euclid x) * f.1 x :=
  F.integrable_flat α (flatOff_of_ordered f.1 hf)

theorem vanishes_of_chron {n : ℕ} {f : GNS.NTest n} (hf : tsupport f ⊆ chron n) :
    _root_.VanishesToInfiniteOrderOnCoincidence (d := 3) f := by
  refine _root_.VanishesToInfiniteOrderOnCoincidence_of_tsupport_disjoint _
    (Set.disjoint_left.mpr fun x hx ⟨i, j, hij, h⟩ => ?_)
  rcases lt_or_gt_of_ne hij with h1 | h1
  · exact absurd h (hf hx i j h1).ne
  · exact absurd h (hf hx j i h1).ne'

theorem euclidean_ordered (h : IsComplexFamily 3 (complexRep T) S) {n : ℕ} (α : Fin n → ι)
    (f : _root_.ZeroDiagonalSchwartz 3 n) (hf : ∀ x, f.1 x ≠ 0 → ∀ i j, i < j → x i 0 < x j 0) :
    ∫ x, F.kernel n α (Gap.euclid x) * f.1 x = S n α (ofEqualTime f) := by
  cases n with
  | zero =>
    rw [integral_zero_points, h.normalized]
    exact one_mul _
  | succ k =>
    have hflat := flatOff_of_ordered f.1 hf
    obtain ⟨g, hg1, hg2, hg3, hg4⟩ := exists_chron_approx hflat
    let G : ℕ → _root_.ZeroDiagonalSchwartz 3 (k + 1) := fun m =>
      ⟨g m, vanishes_of_chron (hg2 m)⟩
    have hG : Tendsto G atTop (𝓝 f) := tendsto_subtype_rng.mpr hg4
    have h1 : Tendsto (fun m => S (k + 1) α (ofEqualTime (G m))) atTop
        (𝓝 (S (k + 1) α (ofEqualTime f))) :=
      (((h.continuous (k + 1) α).comp ofEqualTime.continuous).tendsto f).comp hG
    have h2 : ∀ m, S (k + 1) α (ofEqualTime (G m)) =
        ∫ x, F.kernel (k + 1) α (Gap.euclid x) * g m x := fun m =>
      (F.euclidean k α (G m) (hg1 m) fun x hx => hg2 m hx).symm
    simp only [h2] at h1
    refine tendsto_nhds_unique ?_ h1
    refine tendsto_integral_of_dominated_convergence
      (fun x => ‖F.kernel (k + 1) α (Gap.euclid x) * f.1 x‖) (fun m => ?_)
      (F.integrable_euclid α f hf).norm (fun m => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => ?_)
    · exact (F.integrable_euclid α (G m) fun x hx => hg2 m (subset_tsupport _ hx)).1
    · rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (hg3 m x) (norm_nonneg _)
    · refine Tendsto.const_mul _ ?_
      have h3 := ((SchwartzMap.toBoundedContinuousFunctionCLM ℂ (Fin (k + 1) → RPt) ℂ).continuous.tendsto f.1).comp hg4
      exact ((BoundedContinuousFunction.evalCLM ℂ x).continuous.tendsto _).comp h3

end TubeFamily

end PhysProof.Bridge

end

noncomputable section

open MeasureTheory OSReconstruction PhysProof.OSSchwartz Set Filter Topology
open scoped SchwartzMap ContDiff

namespace PhysProof.Bridge

abbrev embed {n : ℕ} (x : Fin n → RPt) : Fin n → CPt := fun i μ => (x i μ : ℂ)

def scaleTime {n : ℕ} (c : ℂ) (z : Fin n → CPt) : Fin n → CPt :=
  fun i μ => if μ = 0 then z i 0 * c else z i μ

abbrev wick {n : ℕ} : (Fin n → CPt) → Fin n → CPt := scaleTime Complex.I

abbrev unwick {n : ℕ} : (Fin n → CPt) → Fin n → CPt := scaleTime (-Complex.I)

theorem wick_unwick {n : ℕ} (z : Fin n → CPt) : wick (unwick z) = z := by
  funext i μ
  by_cases h : μ = 0 <;> simp [scaleTime, h, mul_assoc]

theorem unwick_wick {n : ℕ} (z : Fin n → CPt) : unwick (wick z) = z := by
  funext i μ
  by_cases h : μ = 0 <;> simp [scaleTime, h, mul_assoc]

theorem wick_embed {n : ℕ} (x : Fin n → RPt) : wick (embed x) = Gap.euclid x := rfl

theorem differentiable_scaleTime {n : ℕ} (c : ℂ) : Differentiable ℂ (scaleTime (n := n) c) := by
  refine differentiable_pi.mpr fun i => differentiable_pi.mpr fun μ => ?_
  unfold scaleTime
  split_ifs <;> fun_prop

theorem wick_im {n : ℕ} (w : Fin n → CPt) (i : Fin n) (μ : Fin 4) :
    (wick w i μ).im = if μ = 0 then (w i 0).re else (w i μ).im := by
  by_cases h : μ = 0 <;> simp [scaleTime, h]

theorem eqOn_of_tested {n : ℕ} {V : Set (Fin n → RPt)} (hV : IsOpen V) {g h : (Fin n → RPt) → ℂ}
    (hg : ContinuousOn g V) (hh : ContinuousOn h V)
    (H : ∀ f : GNS.NTest n, HasCompactSupport f → tsupport f ⊆ V →
      ∫ x, g x * f x = ∫ x, h x * f x) : EqOn g h V := by
  have hae := hV.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    ((hg.sub hh).locallyIntegrableOn hV.measurableSet) (fun φ hφ hφc hφs => by
      have hc : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hφc.comp_left rfl
      have hd : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ φ) := Complex.ofRealCLM.contDiff.comp hφ
      have hs : tsupport (Complex.ofRealCLM ∘ φ) ⊆ V :=
        (closure_mono (Function.support_comp_subset (map_zero _) φ)).trans hφs
      have key : ∀ u : (Fin n → RPt) → ℂ, ContinuousOn u V →
          Integrable fun x => u x * (φ x : ℂ) := fun u hu => by
        refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.mul_left hc)
        refine ContinuousOn.continuous_of_tsupport_subset (s := V) ?_ hV
          ((tsupport_mul_subset_right).trans hs)
        exact hu.mul hd.continuous.continuousOn
      have h1 := H (hc.toSchwartzMap hd) hc hs
      refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
        ((integral_sub (key g hg) (key h hh)).trans (sub_eq_zero.mpr h1))
      show φ x • (g x - h x) = _
      rw [Complex.real_smul]
      ring)
  have h0 := Measure.eqOn_open_of_ae_eq (g := fun _ => (0 : ℂ))
    ((ae_restrict_iff' hV.measurableSet).mpr hae) hV (hg.sub hh) continuousOn_const
  exact fun x hx => sub_eq_zero.mp (h0 hx)

theorem eqOn_of_tested_complex {n : ℕ} {D : Set (Fin n → CPt)} (hD : IsOpen D) (hconv : Convex ℝ D)
    (hre : ∀ w ∈ D, (embed fun i μ => (w i μ).re) ∈ D) {G H : (Fin n → CPt) → ℂ}
    (hG : DifferentiableOn ℂ G D) (hH : DifferentiableOn ℂ H D)
    (h : ∀ f : GNS.NTest n, HasCompactSupport f → (∀ x ∈ tsupport f, embed x ∈ D) →
      ∫ x, G (embed x) * f x = ∫ x, H (embed x) * f x) : EqOn G H D := by
  intro w hw
  have hc : Continuous (embed (n := n)) := by
    unfold embed
    fun_prop
  refine SCV.holomorphic_eq_of_eq_on_real_of_connected_finite_product hD
    ⟨⟨w, hw⟩, hconv.isPreconnected⟩ hG hH (hre w hw) ?_ w hw
  exact fun x hx => eqOn_of_tested (hD.preimage hc)
    (hG.continuousOn.comp hc.continuousOn fun x hx => hx)
    (hH.continuousOn.comp hc.continuousOn fun x hx => hx) (fun f hf hs => h f hf hs) hx

theorem convex_openCone : Convex ℝ Gap.openCone := by
  refine convex_iff_forall_pos.mpr fun x hx y hy a b ha hb _ => ?_
  exact Gap.add_mem_openCone (Gap.smul_mem_openCone hx ha)
    (Gap.openCone_subset (Gap.smul_mem_openCone hy hb))

theorem convex_orderedTube (n : ℕ) : Convex ℝ (orderedTube n) := by
  intro z hz w hw a b ha hb hab
  rw [mem_orderedTube_iff] at hz hw ⊢
  intro i j hij
  refine (congrArg (· ∈ Gap.openCone) (funext fun μ => ?_)).mp
    (convex_openCone (hz i j hij) (hw i j hij) ha hb hab)
  simp
  ring

theorem re_mem_wickTube {n : ℕ} {w : Fin n → CPt} (hw : wick w ∈ orderedTube n) :
    wick (embed fun i μ => (w i μ).re) ∈ orderedTube n := by
  rw [wick_embed]
  refine euclid_mem_orderedTube fun i j hij => ?_
  have h := (hw i j hij).1
  rw [Complex.sub_im, wick_im, wick_im, ite_eq_left rfl, ite_eq_left rfl] at h
  exact sub_pos.mp h

theorem eqOn_orderedTube {n : ℕ} {G H : (Fin n → CPt) → ℂ} (hG : DifferentiableOn ℂ G (orderedTube n))
    (hH : DifferentiableOn ℂ H (orderedTube n))
    (h : ∀ f : GNS.NTest n, HasCompactSupport f → tsupport f ⊆ chron n →
      ∫ x, G (Gap.euclid x) * f x = ∫ x, H (Gap.euclid x) * f x) : EqOn G H (orderedTube n) := by
  have hd := differentiable_scaleTime (n := n) Complex.I
  intro z hz
  have key := eqOn_of_tested_complex (D := wick ⁻¹' orderedTube n) (G := fun w => G (wick w))
    (H := fun w => H (wick w))
    ((isOpen_orderedTube n).preimage hd.continuous) ?_ (fun w hw => re_mem_wickTube hw)
    (hG.comp hd.differentiableOn fun w hw => hw) (hH.comp hd.differentiableOn fun w hw => hw)
    (fun f hf hs => h f hf fun x hx i j hij => ?_)
  · have h1 := key (show unwick z ∈ wick ⁻¹' orderedTube n by
      rw [mem_preimage, wick_unwick]
      exact hz)
    simpa only [wick_unwick] using h1
  · intro w hw v hv a b ha hb hab
    have h1 := convex_orderedTube n hw hv ha hb hab
    refine (congrArg (· ∈ orderedTube n) (funext fun i => funext fun μ => ?_)).mp h1
    by_cases hμ : μ = 0 <;> simp [scaleTime, hμ]
    ring
  · have h1 := (hs x hx i j hij).1
    rw [Complex.sub_im, wick_im, wick_im, ite_eq_left rfl, ite_eq_left rfl] at h1
    exact sub_pos.mp h1

end PhysProof.Bridge

end

noncomputable section

open MeasureTheory OSReconstruction PhysProof.OSSchwartz Set Filter Topology
open scoped SchwartzMap ComplexConjugate

namespace PhysProof.Bridge

def conjRev {n : ℕ} (z : Fin n → CPt) : Fin n → CPt := fun i μ => conj (z (Fin.rev i) μ)

theorem conjRev_mem {n : ℕ} {z : Fin n → CPt} (hz : z ∈ orderedTube n) : conjRev z ∈ orderedTube n := by
  rw [mem_orderedTube_iff] at hz ⊢
  intro i j hij
  refine (congrArg (· ∈ Gap.openCone) (funext fun μ => ?_)).mp (hz _ _ (Fin.rev_lt_rev.mpr hij))
  simp only [conjRev, Complex.conj_im]
  ring

theorem conjRev_euclid {n : ℕ} (x : Fin n → RPt) :
    conjRev (Gap.euclid x) = Gap.euclid (Gap.reflectRev x) := by
  funext i μ
  by_cases hμ : μ = 0 <;> simp [conjRev, Gap.euclid, Gap.reflectRev, hμ]

theorem reflectRev_measurePreserving (n : ℕ) :
    MeasurePreserving (Gap.reflectRev (n := n)) := by
  have h := (reverseNPoint_measurePreserving (d := 3) (n := n)).comp
    (timeReflectionN_measurePreserving (d := 3) (n := n))
  exact h

theorem reflectRev_involutive (n : ℕ) : Function.Involutive (Gap.reflectRev (n := n)) := by
  intro x
  funext i μ
  by_cases hμ : μ = 0 <;> simp [Gap.reflectRev, hμ]

theorem reflectRev_chron {n : ℕ} {x : Fin n → RPt} (hx : Gap.reflectRev x ∈ chron n) :
    x ∈ chron n := by
  intro i j hij
  have h := hx _ _ (Fin.rev_lt_rev.mpr hij)
  simpa [Gap.reflectRev] using h

theorem vanishes_of_flat {n : ℕ} {f : GNS.NTest n} (hf : FlatOff (chron n) f) :
    _root_.VanishesToInfiniteOrderOnCoincidence (d := 3) f := by
  rintro k x ⟨i, j, hij, h⟩
  refine hf k x fun hx => ?_
  rcases lt_or_gt_of_ne hij with h1 | h1
  · exact absurd h (hx i j h1).ne
  · exact absurd h (hx j i h1).ne'

namespace TubeFamily

variable {ι : Type} [Fintype ι] [DecidableEq ι] {T : TensorType ι} {S : FamilyFunctions ι 3}
  (F : TubeFamily T S)

def conjKernel {n : ℕ} (α : Fin n → ι) (z : Fin n → CPt) : ℂ :=
  conj (F.kernel n (GNS.revWord α) (conjRev z))

theorem conjKernel_holomorphic {n : ℕ} (α : Fin n → ι) :
    DifferentiableOn ℂ (F.conjKernel α) (orderedTube n) := by
  let L : (Fin n → CPt) →L[ℂ] (Fin n → CPt) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.rev i)
  have hstar : ∀ z : Fin n → CPt, conjRev z = star (L z) := fun z => rfl
  intro z hz
  have h1 := conjRev_mem hz
  have h2 : DifferentiableAt ℂ (F.kernel n (GNS.revWord α)) (star (L z)) := by
    rw [← hstar]
    exact (F.holomorphic n _ _ h1).differentiableAt ((isOpen_orderedTube n).mem_nhds h1)
  have h3 := h2.star_star
  rw [star_star] at h3
  exact (h3.comp z L.differentiableAt).differentiableWithinAt

theorem conjKernel_eq (h : IsComplexFamily 3 (complexRep T) S) {n : ℕ} (α : Fin n → ι) :
    EqOn (F.conjKernel α) (F.kernel n α) (orderedTube n) := by
  refine eqOn_orderedTube (F.conjKernel_holomorphic α) (F.holomorphic n α) fun f _ hs => ?_
  have hf : ∀ x, f x ≠ 0 → ∀ i j, i < j → x i 0 < x j 0 := fun x hx =>
    hs (subset_tsupport _ hx)
  let f0 : _root_.ZeroDiagonalSchwartz 3 n := ⟨f, vanishes_of_chron hs⟩
  let p : ZeroDiagonalSchwartz 3 n := ⟨_, (ofEqualTime f0).2.compCLMOfContinuousLinearEquiv Fin.revPerm⟩
  have hp : ∀ x, p.1 x = f fun i => x (Fin.rev i) := fun x => rfl
  let g : GNS.NTest n := SchwartzNPoint.osConj (d := 3) p.1
  have hg : ∀ x, g x = conj (f (Gap.reflectRev x)) := fun x => rfl
  have hg' : ∀ x, g x ≠ 0 → ∀ i j, i < j → x i 0 < x j 0 := fun x hx =>
    reflectRev_chron (hf _ fun h0 => hx (by rw [hg, h0, map_zero]))
  let g0 : _root_.ZeroDiagonalSchwartz 3 n := ⟨g, vanishes_of_flat (flatOff_of_ordered g hg')⟩
  have hinv := reflectRev_involutive n
  have hmp := reflectRev_measurePreserving n
  have h1 : (∫ x, F.conjKernel α (Gap.euclid x) * f x) =
      conj (∫ x, F.kernel n (GNS.revWord α) (Gap.euclid x) * g x) := by
    rw [← integral_conj]
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
      (hmp.integral_comp (hmp.measurable.measurableEmbedding hinv.injective) _)
    show conj (F.kernel n _ (conjRev (Gap.euclid x))) * f x =
      conj (F.kernel n _ (Gap.euclid (Gap.reflectRev x)) * g (Gap.reflectRev x))
    rw [hg, hinv x, conjRev_euclid, map_mul, Complex.conj_conj]
  rw [h1, F.euclidean_ordered h α f0 hf, F.euclidean_ordered h _ g0 hg']
  refine (h.reality n (GNS.revWord α) (ofEqualTime g0) p fun x => ?_).trans ?_
  · show p.1 x = conj (conj (p.1 (timeReflectionN 3 (timeReflectionN 3 x))))
    rw [Complex.conj_conj, show timeReflectionN 3 (timeReflectionN 3 x) = x from
      funext fun i => timeReflection_timeReflection 3 (x i)]
  · refine h.permutation n Fin.revPerm α p (ofEqualTime f0) fun x => ?_
    show f x = f fun i => x (Fin.rev (Fin.rev i))
    simp only [Fin.rev_rev]

theorem W_hermitian (h : IsComplexFamily 3 (complexRep T) S) (n : ℕ) (α : Fin n → ι)
    (f : GNS.NTest n) : conj (F.W n α f) = F.W n (GNS.revWord α) f.borchersConj := by
  obtain ⟨η, hη⟩ := nonempty_orderedCone n
  let η' : Fin n → RPt := fun i => -η (Fin.rev i)
  have hη' : η' ∈ Gap.orderedCone n := by
    intro i j hij
    refine (congrArg (· ∈ Gap.openCone) (funext fun μ => ?_)).mp (hη _ _ (Fin.rev_lt_rev.mpr hij))
    simp only [η', Pi.neg_apply]
    ring
  have h1 := (Complex.continuous_conj.tendsto _).comp (F.boundary n α η' hη' f)
  refine tendsto_nhds_unique h1 ((F.boundary n (GNS.revWord α) η hη f.borchersConj).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hmp := reverseNPoint_measurePreserving (d := 3) (n := n)
  have hinv : Function.Involutive fun x : NPointDomain 3 n => fun i => x (Fin.rev i) := fun x => by
    funext i
    simp only [Fin.rev_rev]
  show _ = conj (∫ x, F.kernel n α (Gap.cplx x (ε • η')) * f x)
  rw [← integral_conj]
  refine Eq.trans (hmp.integral_comp (hmp.measurable.measurableEmbedding hinv.injective) _).symm
    (integral_congr_ae (Eventually.of_forall fun x => ?_))
  have h2 := F.conjKernel_eq h α (Gap.cplx_mem x (smul_mem_orderedCone hη' hε))
  show F.kernel n (GNS.revWord α) (Gap.cplx (fun i => x (Fin.rev i)) (ε • η)) *
    conj (f fun i => x (Fin.rev (Fin.rev i))) = conj (F.kernel n α (Gap.cplx x (ε • η')) * f x)
  rw [← h2, conjKernel, map_mul, Complex.conj_conj]
  simp only [Fin.rev_rev]
  refine congrArg (F.kernel n (GNS.revWord α) · * _) (funext fun i => funext fun μ => ?_)
  simp [conjRev, Gap.cplx, η']

end TubeFamily

end PhysProof.Bridge

end

noncomputable section

open MeasureTheory OSReconstruction PhysProof.OSSchwartz Set Filter Topology
open scoped SchwartzMap

namespace PhysProof.Bridge

theorem measurePreserving_mulVec {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : |M.det| = 1) :
    MeasurePreserving (fun x : RPt => M.mulVec x) := by
  have h0 : M.det ≠ 0 := fun h => by simp [h] at hM
  refine ⟨Continuous.measurable (by fun_prop), ?_⟩
  have h := Real.map_matrix_volume_pi_eq_smul_volume_pi h0
  rw [abs_inv, hM, inv_one, ENNReal.ofReal_one, one_smul] at h
  exact h

theorem diffVarSection_map {k : ℕ} (L : RPt →L[ℝ] RPt) (ξ : Fin k → RPt) (i : Fin (k + 1)) :
    diffVarSection 3 k (fun j => L (ξ j)) i = L (diffVarSection 3 k ξ i) := by
  induction i using Fin.induction with
  | zero =>
    rw [show diffVarSection 3 k ξ 0 = 0 from funext fun μ => diffVarSection_zero 3 k ξ μ, map_zero]
    exact funext fun μ => diffVarSection_zero 3 k _ μ
  | succ i ih =>
    rw [show diffVarSection 3 k ξ i.succ = diffVarSection 3 k ξ i.castSucc + ξ i from
      funext fun μ => diffVarSection_succ 3 k ξ i μ, map_add, ← ih]
    exact funext fun μ => diffVarSection_succ 3 k _ i μ

theorem diffVarReduction_act (g : PoincareCover) {k : ℕ} (f : GNS.NTest (k + 1)) :
    diffVarReduction 3 k (GNS.act g (k + 1) f) = GNS.act (0, g.2) k (diffVarReduction 3 k f) := by
  ext ξ
  let L := GNS.lorentzEquiv (sl2c_to_lorentz g.2)
  have hL : MeasurePreserving fun a : RPt => L (a - g.1) := by
    have h1 : |((sl2c_to_lorentz g.2)⁻¹).val.det| = 1 := by
      rw [((sl2c_to_lorentz g.2)⁻¹).prop.2.1, abs_one]
    exact (measurePreserving_mulVec h1).comp (measurePreserving_sub_right volume g.1)
  have hemb : MeasurableEmbedding fun a : RPt => L (a - g.1) :=
    (L.toHomeomorph.measurableEmbedding).comp (MeasurableEquiv.subRight g.1).measurableEmbedding
  have h1 : diffVarReduction 3 k (GNS.act g (k + 1) f) ξ =
      ∫ a : RPt, f fun i => L ((a + diffVarSection 3 k ξ i) - g.1) := rfl
  have h2 : GNS.act (0, g.2) k (diffVarReduction 3 k f) ξ =
      ∫ a : RPt, f fun i => a + diffVarSection 3 k (fun j => L (ξ j - 0)) i := by
    exact GNS.act_apply (0, g.2) (diffVarReduction 3 k f) ξ
  refine h1.trans (Eq.trans ?_ ((hL.integral_comp hemb fun a : RPt =>
    f fun i => a + diffVarSection 3 k (fun j => L (ξ j - 0)) i).trans h2.symm))
  refine integral_congr_ae (Eventually.of_forall fun a => congrArg f (funext fun i => ?_))
  have h3 := diffVarSection_map L.toContinuousLinearMap ξ i
  simp only [sub_zero]
  refine Eq.trans ?_ (congrArg (L (a - g.1) + ·) h3.symm)
  refine Eq.trans (congrArg L ?_) (map_add L _ _)
  exact add_sub_right_comm _ _ _

namespace TubeFamily

variable {ι : Type} [Fintype ι] [DecidableEq ι] {T : TensorType ι} {S : FamilyFunctions ι 3}
  (F : TubeFamily T S)

theorem W_normalized (α : Fin 0 → ι) (f : GNS.NTest 0) : F.W 0 α f = f 0 := rfl

theorem W_covariant (n : ℕ) (α : Fin n → ι) (g : PoincareCover) (f : GNS.NTest n) :
    F.W n α f = ∑ β : Fin n → ι, (∏ i, Spin.spin T g.2 (α i) (β i)) * F.W n β (GNS.act g n f) := by
  cases n with
  | zero =>
    rw [Fintype.sum_unique, Fin.prod_univ_zero, one_mul, W_zero, W_zero, GNS.act_apply]
    exact congrArg f (Subsingleton.elim _ _)
  | succ k =>
    simp only [W_succ, diffVarReduction_act]
    exact F.covariant k α g.2 _

end TubeFamily

end PhysProof.Bridge

end

noncomputable section

open MeasureTheory OSReconstruction PhysProof.OSSchwartz Set Filter Topology
open scoped SchwartzMap

namespace PhysProof.Bridge

abbrev Rot : Type := OrthogonalMatrix 3

theorem abs_det_rot (R : Rot) : |(R : Matrix (Fin 4) (Fin 4) ℝ).det| = 1 := by
  have h := congrArg Matrix.det (Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ |>.mp R.2)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← pow_two, ← sq_abs] at h
  exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).mp h

theorem rot_mul_inv (R : Rot) :
    (R : Matrix (Fin 4) (Fin 4) ℝ) * ((R⁻¹ : Rot) : Matrix (Fin 4) (Fin 4) ℝ) = 1 :=
  congrArg Subtype.val (mul_inv_cancel R)

theorem rot_inv_mul (R : Rot) :
    ((R⁻¹ : Rot) : Matrix (Fin 4) (Fin 4) ℝ) * (R : Matrix (Fin 4) (Fin 4) ℝ) = 1 :=
  congrArg Subtype.val (inv_mul_cancel R)

def turnReal {n : ℕ} (R : Rot) (σ : Equiv.Perm (Fin n)) : (Fin n → RPt) ≃L[ℝ] (Fin n → RPt) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x i => (R : Matrix (Fin 4) (Fin 4) ℝ).mulVec (x (σ i))
      invFun := fun y i => ((R⁻¹ : Rot) : Matrix (Fin 4) (Fin 4) ℝ).mulVec (y (σ.symm i))
      map_add' := fun x y => funext fun i => Matrix.mulVec_add _ _ _
      map_smul' := fun c x => funext fun i => Matrix.mulVec_smul _ c (x (σ i))
      left_inv := fun x => funext fun i => by
        simp only [Equiv.apply_symm_apply, Matrix.mulVec_mulVec, rot_inv_mul, Matrix.one_mulVec]
      right_inv := fun x => funext fun i => by
        simp only [Equiv.symm_apply_apply, Matrix.mulVec_mulVec, rot_mul_inv, Matrix.one_mulVec] }

theorem turnReal_apply {n : ℕ} (R : Rot) (σ : Equiv.Perm (Fin n)) (x : Fin n → RPt) (i : Fin n) :
    turnReal R σ x i = (R : Matrix (Fin 4) (Fin 4) ℝ).mulVec (x (σ i)) := rfl

theorem turnReal_symm_apply {n : ℕ} (R : Rot) (σ : Equiv.Perm (Fin n)) (x : Fin n → RPt)
    (i : Fin n) : (turnReal R σ).symm x i =
      ((R⁻¹ : Rot) : Matrix (Fin 4) (Fin 4) ℝ).mulVec (x (σ.symm i)) := rfl

theorem turnReal_measurePreserving {n : ℕ} (R : Rot) (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (turnReal R σ) := by
  have h1 : MeasurePreserving fun (x : Fin n → RPt) i =>
      (R : Matrix (Fin 4) (Fin 4) ℝ).mulVec (x i) :=
    volume_preserving_pi fun _ => measurePreserving_mulVec (abs_det_rot R)
  have h2 := volume_measurePreserving_piCongrLeft (fun _ : Fin n => RPt) σ.symm
  refine (congrArg (MeasurePreserving · volume volume) (funext fun x => funext fun i => ?_)).mp
    (h1.comp h2)
  rw [turnReal_apply]
  refine congrArg (R : Matrix (Fin 4) (Fin 4) ℝ).mulVec ?_
  have h3 := Equiv.piCongrLeft_apply_apply (fun _ : Fin n => RPt) σ.symm x (σ i)
  rw [Equiv.symm_apply_apply] at h3
  exact h3

def turn {n : ℕ} (R : Rot) (σ : Equiv.Perm (Fin n)) : (Fin n → CPt) →L[ℂ] (Fin n → CPt) :=
  { toFun := fun w i => ((R : Matrix (Fin 4) (Fin 4) ℝ).map Complex.ofReal).mulVec (w (σ i))
    map_add' := fun x y => funext fun i => Matrix.mulVec_add _ _ _
    map_smul' := fun c x => funext fun i => Matrix.mulVec_smul _ c (x (σ i))
    cont := by fun_prop }

theorem turn_apply {n : ℕ} (R : Rot) (σ : Equiv.Perm (Fin n)) (w : Fin n → CPt) (i : Fin n) :
    turn R σ w i = ((R : Matrix (Fin 4) (Fin 4) ℝ).map Complex.ofReal).mulVec (w (σ i)) := rfl

theorem turn_re {n : ℕ} (R : Rot) (σ : Equiv.Perm (Fin n)) (w : Fin n → CPt) :
    (fun i μ => (turn R σ w i μ).re) = turnReal R σ fun i μ => (w i μ).re := by
  funext i μ
  simp [turn_apply, turnReal_apply, Matrix.mulVec, dotProduct]

theorem turn_im {n : ℕ} (R : Rot) (σ : Equiv.Perm (Fin n)) (w : Fin n → CPt) :
    (fun i μ => (turn R σ w i μ).im) = turnReal R σ fun i μ => (w i μ).im := by
  funext i μ
  simp [turn_apply, turnReal_apply, Matrix.mulVec, dotProduct]

theorem turn_embed {n : ℕ} (R : Rot) (σ : Equiv.Perm (Fin n)) (x : Fin n → RPt) :
    turn R σ (embed x) = embed (turnReal R σ x) := by
  funext i μ
  simp only [turn_apply, embed, turnReal_apply, Matrix.mulVec, dotProduct, Matrix.map_apply]
  push_cast
  rfl

def region {n : ℕ} (j : Rot × Equiv.Perm (Fin n)) : Set (Fin n → CPt) :=
  {w | wick (turn j.1 j.2 w) ∈ orderedTube n}

theorem isOpen_region {n : ℕ} (j : Rot × Equiv.Perm (Fin n)) : IsOpen (region j) :=
  (isOpen_orderedTube n).preimage
    ((differentiable_scaleTime Complex.I).continuous.comp (turn j.1 j.2).continuous)

theorem convex_region {n : ℕ} (j : Rot × Equiv.Perm (Fin n)) : Convex ℝ (region j) := by
  intro w hw v hv a b ha hb hab
  refine (congrArg (· ∈ orderedTube n) ?_).mp (convex_orderedTube n hw hv ha hb hab)
  have h : turn j.1 j.2 (a • w + b • v) = a • turn j.1 j.2 w + b • turn j.1 j.2 v := by
    rw [map_add, ← Complex.coe_smul, ← Complex.coe_smul, map_smul, map_smul, Complex.coe_smul,
      Complex.coe_smul]
  show _ = wick _
  rw [h]
  funext i μ
  by_cases hμ : μ = 0 <;> simp [scaleTime, hμ]
  ring

theorem re_mem_region {n : ℕ} (j : Rot × Equiv.Perm (Fin n)) {w : Fin n → CPt}
    (hw : w ∈ region j) : (embed fun i μ => (w i μ).re) ∈ region j := by
  show wick _ ∈ orderedTube n
  rw [turn_embed, ← turn_re]
  exact re_mem_wickTube hw

theorem embed_mem_region {n : ℕ} {j : Rot × Equiv.Perm (Fin n)} {x : Fin n → RPt} :
    embed x ∈ region j ↔ turnReal j.1 j.2 x ∈ chron n := by
  rw [region, Set.mem_ofPred_eq, turn_embed, wick_embed]
  refine ⟨fun h i j hij => ?_, euclid_mem_orderedTube⟩
  have h1 := (h i j hij).1
  simpa [Gap.euclid] using h1

namespace TubeFamily

variable {ι : Type} [Fintype ι] [DecidableEq ι] {T : TensorType ι} {S : FamilyFunctions ι 3}
  (F : TubeFamily T S)

def chart {n : ℕ} (α : Fin n → ι) (j : Rot × Equiv.Perm (Fin n)) (w : Fin n → CPt) : ℂ :=
  ∑ β : Fin n → ι, (∏ i, complexRep T j.1⁻¹ (α (j.2 i)) (β i)) *
    F.kernel n β (wick (turn j.1 j.2 w))

theorem chart_holomorphic {n : ℕ} (α : Fin n → ι) (j : Rot × Equiv.Perm (Fin n)) :
    DifferentiableOn ℂ (F.chart α j) (region j) := by
  refine DifferentiableOn.fun_sum fun β _ => DifferentiableOn.const_mul ?_ _
  exact (F.holomorphic n β).comp
    ((differentiable_scaleTime Complex.I).comp (turn j.1 j.2).differentiable).differentiableOn
      fun w hw => hw

theorem not_coincident {n : ℕ} {j : Rot × Equiv.Perm (Fin n)} {x : Fin n → RPt}
    (hx : turnReal j.1 j.2 x ∈ chron n) : x ∉ CoincidenceLocus 3 n := by
  rintro ⟨a, b, hab, h⟩
  have h1 : turnReal j.1 j.2 x (j.2.symm a) = turnReal j.1 j.2 x (j.2.symm b) := by
    rw [turnReal_apply, turnReal_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply, h]
  rcases lt_or_gt_of_ne (j.2.symm.injective.ne hab) with h2 | h2
  · exact absurd (congrFun h1 0) (hx _ _ h2).ne
  · exact absurd (congrFun h1 0) (hx _ _ h2).ne'

theorem integral_chart (h : IsComplexFamily 3 (complexRep T) S) {n : ℕ} (α : Fin n → ι)
    (j : Rot × Equiv.Perm (Fin n)) (f : GNS.NTest n)
    (hf : ∀ x ∈ tsupport f, embed x ∈ region j) (h0 : VanishesToInfiniteOrderOnCoincidence (d := 3) f) :
    ∫ x, F.chart α j (embed x) * f x = S n α ⟨f, h0⟩ := by
  obtain ⟨R, σ⟩ := j
  let u : GNS.NTest n := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (turnReal R σ).symm f
  have hu : ∀ x, u (turnReal R σ x) = f x := fun x =>
    congrArg f ((turnReal R σ).symm_apply_apply x)
  have hu' : ∀ y, u y ≠ 0 → ∀ i j, i < j → y i 0 < y j 0 := fun y hy => by
    have h1 := embed_mem_region.mp (hf _ (subset_tsupport _ (show f _ ≠ 0 from hy)))
    exact (congrArg (· ∈ chron n) ((turnReal R σ).apply_symm_apply y)).mp h1
  let u0 : _root_.ZeroDiagonalSchwartz 3 n := ⟨u, vanishes_of_flat (flatOff_of_ordered u hu')⟩
  let g : ZeroDiagonalSchwartz 3 n := ⟨_, h0.compCLMOfContinuousLinearEquiv σ.symm⟩
  have hg : ∀ x, g.1 x = f fun i => x (σ.symm i) := fun x => rfl
  have hmp := turnReal_measurePreserving R σ
  have hemb := (turnReal R σ).toHomeomorph.measurableEmbedding
  have h1 : ∀ β : Fin n → ι, (∫ x, F.kernel n β (Gap.euclid (turnReal R σ x)) * f x) =
      S n β (ofEqualTime u0) := fun β => by
    rw [← F.euclidean_ordered h β u0 hu']
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) (hmp.integral_comp hemb _)
    exact congrArg (F.kernel n β (Gap.euclid (turnReal R σ x)) * ·) (hu x).symm
  have hint : ∀ β : Fin n → ι,
      Integrable fun x => F.kernel n β (Gap.euclid (turnReal R σ x)) * f x := fun β => by
    refine ((hmp.integrable_comp_emb hemb).mpr (F.integrable_euclid β u0 hu')).congr
      (Eventually.of_forall fun x => congrArg (_ * ·) (hu x))
  have h2 : ∀ x, F.chart α (R, σ) (embed x) * f x = ∑ β : Fin n → ι,
      (∏ i, complexRep T R⁻¹ (α (σ i)) (β i)) *
        (F.kernel n β (Gap.euclid (turnReal R σ x)) * f x) := fun x => by
    simp only [chart, turn_embed, wick_embed, Finset.sum_mul, mul_assoc]
  simp only [h2]
  rw [integral_finsetSum _ fun β _ => (hint β).const_mul _]
  simp only [integral_const_mul, h1]
  rw [← h.rotation n R⁻¹ (fun i => α (σ i)) (ofEqualTime u0) g fun x => ?_]
  · refine h.permutation n σ α g ⟨f, h0⟩ fun x => ?_
    rw [hg]
    simp only [Equiv.apply_symm_apply]
  · rw [hg]
    rfl

theorem chart_eqOn (h : IsComplexFamily 3 (complexRep T) S) {n : ℕ} (α : Fin n → ι)
    (j l : Rot × Equiv.Perm (Fin n)) : EqOn (F.chart α j) (F.chart α l) (region j ∩ region l) := by
  refine eqOn_of_tested_complex ((isOpen_region j).inter (isOpen_region l))
    ((convex_region j).inter (convex_region l))
    (fun w hw => ⟨re_mem_region j hw.1, re_mem_region l hw.2⟩)
    ((F.chart_holomorphic α j).mono inter_subset_left)
    ((F.chart_holomorphic α l).mono inter_subset_right) fun f _ hs => ?_
  have h0 : VanishesToInfiniteOrderOnCoincidence (d := 3) f :=
    VanishesToInfiniteOrderOnCoincidence_of_tsupport_disjoint _
      (Set.disjoint_left.mpr fun x hx => not_coincident (embed_mem_region.mp (hs x hx).1))
  rw [F.integral_chart h α j f (fun x hx => (hs x hx).1) h0,
    F.integral_chart h α l f (fun x hx => (hs x hx).2) h0]

def glued {n : ℕ} (α : Fin n → ι) : (Fin n → CPt) → ℂ :=
  SCV.glued_iUnion (fun j : Rot × Equiv.Perm (Fin n) => region j) (F.chart α)

theorem glued_eqOn (h : IsComplexFamily 3 (complexRep T) S) {n : ℕ} (α : Fin n → ι)
    (j : Rot × Equiv.Perm (Fin n)) : EqOn (F.glued α) (F.chart α j) (region j) :=
  SCV.glued_iUnion_eqOn (F.chart_eqOn h α) j

theorem glued_holomorphic (h : IsComplexFamily 3 (complexRep T) S) {n : ℕ} (α : Fin n → ι) :
    DifferentiableOn ℂ (F.glued α) (⋃ j : Rot × Equiv.Perm (Fin n), region j) :=
  SCV.differentiableOn_glued_iUnion subset_rfl isOpen_region (F.chart_holomorphic α)
    (F.chart_eqOn h α)

theorem turn_one {n : ℕ} (w : Fin n → CPt) : turn (1 : Rot) 1 w = w := by
  funext i
  rw [turn_apply]
  have h : ((1 : Rot) : Matrix (Fin 4) (Fin 4) ℝ).map Complex.ofReal = 1 :=
    Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one
  rw [h, Matrix.one_mulVec]
  rfl

theorem glued_eq_kernel (h : IsComplexFamily 3 (complexRep T) S) {n : ℕ} (α : Fin n → ι)
    {w : Fin n → CPt} (hw : wick w ∈ orderedTube n) : F.glued α w = F.kernel n α (wick w) := by
  have hr : w ∈ region ((1 : Rot), (1 : Equiv.Perm (Fin n))) := by
    show wick (turn _ _ w) ∈ orderedTube n
    rwa [turn_one]
  rw [F.glued_eqOn h α _ hr, chart, turn_one, Finset.sum_eq_single α]
  · have h1 : ∀ i, complexRep T (1 : Rot)⁻¹ (α i) (α i) = 1 := fun i => by
      rw [inv_one, map_one, Matrix.one_apply_eq]
    exact (congrArg (· * _) (Finset.prod_eq_one fun i _ => h1 i)).trans (one_mul _)
  · intro β _ hβ
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hβ
    rw [Finset.prod_eq_zero (Finset.mem_univ i), zero_mul]
    rw [inv_one, map_one, Matrix.one_apply_ne]
    exact fun h => hi h.symm
  · exact fun h => absurd (Finset.mem_univ α) h

theorem glued_perm (h : IsComplexFamily 3 (complexRep T) S) {n : ℕ} (α : Fin n → ι)
    (s : Equiv.Perm (Fin n)) {w : Fin n → CPt}
    (hw : w ∈ ⋃ j : Rot × Equiv.Perm (Fin n), region j) :
    F.glued (fun i => α (s i)) (fun i => w (s i)) = F.glued α w := by
  obtain ⟨⟨R, σ⟩, hj⟩ := mem_iUnion.mp hw
  have h1 : turn R (σ.trans s.symm) (fun i => w (s i)) = turn R σ w := by
    funext i
    simp [turn_apply]
  have h2 : (fun i => w (s i)) ∈ region (R, σ.trans s.symm) := by
    show wick (turn _ _ _) ∈ orderedTube n
    rw [h1]
    exact hj
  rw [F.glued_eqOn h _ _ h2, F.glued_eqOn h _ _ hj, chart, chart, h1]
  simp

end TubeFamily

end PhysProof.Bridge

end

noncomputable section

open MeasureTheory OSReconstruction PhysProof.OSSchwartz Set Filter Topology
open scoped SchwartzMap

namespace PhysProof.Bridge

def closedCone (n : ℕ) : Set (Fin n → RPt) := {y | ∀ i j, i < j → y j - y i ∈ forwardLightCone}

theorem face_mem {n : ℕ} {y η : Fin n → RPt} (hy : y ∈ closedCone n) (hη : η ∈ Gap.orderedCone n)
    {u t : ℝ} (hu : 0 ≤ u) (ht : 0 < t) : u • y + t • η ∈ Gap.orderedCone n := by
  intro i j hij
  have h1 : u • (y j - y i) ∈ forwardLightCone := by
    have h2 := Gap.mem_closedCone.mp (hy i j hij)
    rw [Gap.mem_closedCone, Gap.sp_smul, abs_of_nonneg hu]
    exact mul_le_mul_of_nonneg_left h2 hu
  refine (congrArg (· ∈ Gap.openCone) (funext fun μ => ?_)).mp
    (Gap.add_mem_openCone (Gap.smul_mem_openCone (hη i j hij) ht) h1)
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

abbrev flatPt (k : ℕ) : (Fin k → RPt) ≃L[ℝ] (Fin (k * (3 + 1)) → ℝ) :=
  flattenCLEquivReal k (3 + 1)

theorem flat_mem_cone {k : ℕ} {η : Fin (k + 1) → RPt} (hη : η ∈ Gap.orderedCone (k + 1)) :
    flatPt k (rgaps η) ∈ osiiReducedForwardFlatCone 3 k := by
  have h : BHW.unflattenCfgReal k 3 (flatPt k (rgaps η)) = rgaps η :=
    BHW.unflatten_flatten_cfg_real k 3 (rgaps η)
  show BHW.unflattenCfgReal k 3 _ ∈ BHW.ProductForwardConeReal 3 k
  rw [h]
  exact mem_orderedCone_iff.mp hη

theorem flat_mem_closure {k : ℕ} {y : Fin (k + 1) → RPt} (hy : y ∈ closedCone (k + 1)) :
    flatPt k (rgaps y) ∈ closure (osiiReducedForwardFlatCone 3 k) := by
  obtain ⟨η, hη⟩ := nonempty_orderedCone (k + 1)
  have hc : Continuous fun t : ℝ => flatPt k (rgaps ((1 : ℝ) • y + t • η)) := by fun_prop
  have h0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simp only [zero_smul, one_smul, add_zero] at h0
  refine mem_closure_of_tendsto h0 ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h1 := flat_mem_cone (face_mem hy hη zero_le_one ht)
  rwa [one_smul] at h1

theorem flattenCfg_cplx {k : ℕ} (ξ y : Fin k → RPt) :
    BHW.flattenCfg k 3 (Gap.cplx ξ y) =
      fun i => (flatPt k ξ i : ℂ) + (flatPt k y i : ℂ) * Complex.I := rfl

theorem integral_flat {k : ℕ} (φ : SchwartzNPoint 3 k) (G : (Fin (k * (3 + 1)) → ℂ) → ℂ)
    (y : Fin k → RPt) :
    (∫ x : Fin (k * (3 + 1)) → ℝ, G (fun i => (x i : ℂ) + (flatPt k y i : ℂ) * Complex.I) *
      _root_.flattenSchwartzNPoint (d := 3) φ x) =
        ∫ ξ : NPointDomain 3 k, G (BHW.flattenCfg k 3 (Gap.cplx ξ y)) * φ ξ := by
  rw [integral_flatten_change_of_variables k (3 + 1)]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [flattenCfg_cplx, _root_.flattenSchwartzNPoint_apply,
    ContinuousLinearEquiv.symm_apply_apply]

namespace TubeFamily

variable {ι : Type} [Fintype ι] [DecidableEq ι] {T : TensorType ι} {S : FamilyFunctions ι 3}
  (F : TubeFamily T S)

theorem closedFace {k : ℕ} (α : Fin (k + 1) → ι) {y η : Fin (k + 1) → RPt}
    (hy : y ∈ closedCone (k + 1)) (hη : η ∈ Gap.orderedCone (k + 1)) (f : GNS.NTest (k + 1)) :
    ∃ P : ℝ → ℂ, Tendsto P (𝓝[>] 0) (𝓝 (F.W (k + 1) α f)) ∧ ∀ u : ℝ, 0 < u →
      Tendsto (fun t : ℝ => ∫ x, F.kernel (k + 1) α (Gap.cplx x (u • y + t • η)) * f x) (𝓝[>] 0)
        (𝓝 (P u)) := by
  let φ := _root_.flattenSchwartzNPoint (d := 3) (diffVarReduction 3 k f)
  let C := osiiReducedForwardFlatCone 3 k
  let D := osiiCanonicalFrequencyDistribution (F.w k α)
  have hcl := flat_mem_closure hy
  refine ⟨fun u => D (osiiClosedConeDampedTest C (flatPt k (rgaps y)) hcl
    (physicsFourierFlatCLM φ) u), ?_, fun u hu => ?_⟩
  · have h := osiiClosedConeDampedTest_pairing_tendsto C (flatPt k (rgaps y)) hcl D (F.support k α)
      (physicsFourierFlatCLM φ)
    have h1 : D (physicsFourierFlatCLM φ) = F.W (k + 1) α f := by
      refine (osiiCanonicalFrequencyDistribution_physicsFourierFlatCLM (F.w k α) φ).trans ?_
      refine congrArg (F.w k α) ?_
      ext ξ
      show diffVarReduction 3 k f ((flatPt k).symm (flatPt k ξ)) = _
      rw [ContinuousLinearEquiv.symm_apply_apply]
      rfl
    rwa [h1] at h
  · have h := osiiFourierLaplace_closedFace_boundary C isOpen_osiiReducedForwardFlatCone
      osiiReducedForwardFlatCone_convex osiiReducedForwardFlatCone_isCone
      osiiReducedForwardFlatCone_salient D (F.support k α)
      (osiiCone_smul_mem_closure osiiReducedForwardFlatCone_isCone hcl hu) (flat_mem_cone hη) φ
    rw [osiiClosedConeDampedTest_smul C osiiReducedForwardFlatCone_isCone _ hcl _ hu] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [F.integral_slice α (face_mem hy hη hu.le ht) f]
    refine Eq.trans ?_ (integral_flat (diffVarReduction 3 k f) (F.spectral k α).flatKernel
      (rgaps (u • y + t • η)))
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    refine congrArg (fun z => (F.spectral k α).flatKernel z * φ x) (funext fun i => ?_)
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

end TubeFamily

end PhysProof.Bridge

end

noncomputable section

open MeasureTheory OSReconstruction PhysProof.OSSchwartz Set Filter Topology Matrix
open scoped SchwartzMap

namespace PhysProof.Bridge

def mirror (v : RPt) : Matrix (Fin 4) (Fin 4) ℝ := 1 - (2 : ℝ) • vecMulVec v v

theorem mirror_mulVec (v a : RPt) : (mirror v).mulVec a = a - (2 * (v ⬝ᵥ a)) • v := by
  rw [mirror, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec]
  ext μ
  simp
  ring

theorem mirror_mem {v : RPt} (hv : v ⬝ᵥ v = 1) : mirror v ∈ Matrix.orthogonalGroup (Fin 4) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  have ht : (mirror v)ᵀ = mirror v := by
    ext i j
    simp [mirror, vecMulVec_apply, mul_comm, Matrix.one_apply, eq_comm]
  change mirror v * (mirror v)ᵀ = 1
  rw [ht]
  refine Matrix.ext_iff_mulVec.mpr fun a => ?_
  rw [← mulVec_mulVec, one_mulVec, mirror_mulVec, mirror_mulVec, dotProduct_sub, dotProduct_smul,
    hv]
  ext μ
  simp
  ring

def tilt (e : RPt) (θ : ℝ) : RPt := fun μ => if μ = 0 then Real.sin θ else -Real.cos θ * e μ

theorem tilt_dot (e a : RPt) (θ : ℝ) : tilt e θ ⬝ᵥ a =
    Real.sin θ * a 0 - Real.cos θ * (e 1 * a 1 + e 2 * a 2 + e 3 * a 3) := by
  simp [dotProduct, Fin.sum_univ_four, tilt]
  ring

theorem exists_direction {d : RPt} (hd : 0 < Gap.sp d) : ∃ e : RPt,
    e 1 ^ 2 + e 2 ^ 2 + e 3 ^ 2 = 1 ∧ e 1 * d 1 + e 2 * d 2 + e 3 * d 3 = Gap.sp d := by
  have h := Gap.sp_sq d
  refine ⟨fun μ => d μ / Gap.sp d, ?_, ?_⟩
  · field_simp
    exact h.symm
  · field_simp
    linarith

theorem tilt_unit {e : RPt} (he : e 1 ^ 2 + e 2 ^ 2 + e 3 ^ 2 = 1) (θ : ℝ) :
    tilt e θ ⬝ᵥ tilt e θ = 1 := by
  rw [tilt_dot]
  simp only [tilt]
  norm_num
  linear_combination Real.cos θ ^ 2 * he + Real.sin_sq_add_cos_sq θ

def mirrorRot {e : RPt} (he : e 1 ^ 2 + e 2 ^ 2 + e 3 ^ 2 = 1) (θ : ℝ) : Rot :=
  ⟨mirror (tilt e θ), mirror_mem (tilt_unit he θ)⟩

theorem mirror_gap {e : RPt} (he : e 1 ^ 2 + e 2 ^ 2 + e 3 ^ 2 = 1) (θ τ : ℝ) (d : RPt)
    (h : 2 * |Real.cos θ * Real.sin θ * d 0| <
      τ - 2 * Real.sin θ * (Real.sin θ * τ - Real.cos θ * (e 1 * d 1 + e 2 * d 2 + e 3 * d 3))) :
    (fun μ => if μ = 0 then (mirror (tilt e θ)).mulVec (fun ν => if ν = 0 then τ else d ν) 0 else
      (mirror (tilt e θ)).mulVec (fun ν => if ν = 0 then -d 0 else 0) μ) ∈ Gap.openCone := by
  rw [Gap.mem_openCone]
  have h1 : (mirror (tilt e θ)).mulVec (fun ν => if ν = 0 then τ else d ν) 0 =
      τ - 2 * Real.sin θ * (Real.sin θ * τ - Real.cos θ * (e 1 * d 1 + e 2 * d 2 + e 3 * d 3)) := by
    rw [mirror_mulVec, tilt_dot]
    simp [tilt]
    ring
  have h2 : ∀ μ, μ ≠ 0 → (mirror (tilt e θ)).mulVec (fun ν => if ν = 0 then -d 0 else 0) μ =
      -(2 * (Real.cos θ * Real.sin θ * d 0)) * e μ := fun μ hμ => by
    rw [mirror_mulVec, tilt_dot]
    simp [tilt, hμ]
    ring
  simp only [ite_true]
  rw [h1]
  refine lt_of_le_of_lt (le_of_eq ?_) h
  refine (pow_left_inj₀ (Gap.sp_nonneg _) (by positivity) two_ne_zero).mp ?_
  rw [Gap.sp_sq]
  simp only [Fin.isValue, one_ne_zero, ite_false, show (2 : Fin 4) ≠ 0 by decide,
    show (3 : Fin 4) ≠ 0 by decide]
  rw [h2 1 (by decide), h2 2 (by decide), h2 3 (by decide), mul_pow 2, sq_abs]
  linear_combination 4 * (Real.cos θ * Real.sin θ * d 0) ^ 2 * he

theorem spacelike_iff {x y : RPt} : GNS.Spacelike x y ↔ |(x - y) 0| < Gap.sp (x - y) := by
  rw [GNS.Spacelike, Gap.lorentz_self, sub_pos, sq_lt_sq, abs_of_nonneg (Gap.sp_nonneg _)]

theorem spacelike_comm {x y : RPt} : GNS.Spacelike x y ↔ GNS.Spacelike y x := by
  rw [spacelike_iff, spacelike_iff, ← neg_sub y x, Gap.sp_neg, Pi.neg_apply, abs_neg]

theorem exists_angle {k : ℕ} {τ : Fin k → ℝ} {d : Fin k → RPt} {i : Fin k} (hi : τ i = 0)
    (hd : |d i 0| < Gap.sp (d i)) (hτ : ∀ j, j ≠ i → 0 < τ j) :
    ∃ (e : RPt) (_ : e 1 ^ 2 + e 2 ^ 2 + e 3 ^ 2 = 1) (θ : ℝ), ∀ j,
      2 * |Real.cos θ * Real.sin θ * d j 0| < τ j - 2 * Real.sin θ *
        (Real.sin θ * τ j - Real.cos θ * (e 1 * d j 1 + e 2 * d j 2 + e 3 * d j 3)) := by
  obtain ⟨e, he, hed⟩ := exists_direction ((abs_nonneg _).trans_lt hd)
  refine ⟨e, he, ?_⟩
  have h1 : ∀ j, ∀ᶠ θ in 𝓝[>] (0 : ℝ), 2 * |Real.cos θ * Real.sin θ * d j 0| <
      τ j - 2 * Real.sin θ *
        (Real.sin θ * τ j - Real.cos θ * (e 1 * d j 1 + e 2 * d j 2 + e 3 * d j 3)) := by
    intro j
    by_cases hj : j = i
    · subst hj
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < Real.pi / 2 by positivity)] with θ hθ
      have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
      have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
      rw [hi, hed, abs_mul, abs_of_pos (mul_pos hc hs)]
      nlinarith [mul_lt_mul_of_pos_left hd (mul_pos hc hs)]
    · refine nhdsWithin_le_nhds ((isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds ?_)
      simpa using hτ j hj
  exact (eventually_all.mpr h1).exists

theorem mem_some_region {k : ℕ} {x : Fin (k + 1) → RPt} {τ : Fin (k + 1) → ℝ} {i : Fin k}
    (hi : τ i.succ = τ i.castSucc) (hτ : ∀ j : Fin k, j ≠ i → τ j.castSucc < τ j.succ)
    (hx : GNS.Spacelike (x i.castSucc) (x i.succ)) :
    unwick (Gap.cplx x fun j => τ j • Gap.timeVec) ∈
      ⋃ j : Rot × Equiv.Perm (Fin (k + 1)), region j := by
  obtain ⟨e, he, θ, h⟩ := exists_angle (τ := fun j => τ j.succ - τ j.castSucc)
    (d := fun j => x j.succ - x j.castSucc) (i := i) (sub_eq_zero.mpr hi)
    (spacelike_iff.mp (spacelike_comm.mp hx)) fun j hj => sub_pos.mpr (hτ j hj)
  refine mem_iUnion.mpr ⟨(mirrorRot he θ, 1), ?_⟩
  show wick (turn _ _ _) ∈ orderedTube (k + 1)
  set w := unwick (Gap.cplx x fun j => τ j • Gap.timeVec) with hw
  have hre : ∀ j μ, (w j μ).re = if μ = 0 then τ j else x j μ := fun j μ => by
    by_cases hμ : μ = 0 <;> simp [hw, scaleTime, Gap.cplx, Gap.timeVec, hμ]
  have him : ∀ j μ, (w j μ).im = if μ = 0 then -x j 0 else 0 := fun j μ => by
    by_cases hμ : μ = 0 <;> simp [hw, scaleTime, Gap.cplx, Gap.timeVec, hμ]
  rw [mem_orderedTube_iff]
  refine sub_mem_openCone fun j => ?_
  refine (congrArg (· ∈ Gap.openCone) (funext fun μ => ?_)).mp (mirror_gap he θ _ _ (h j))
  have h1 := fun l ν => congrFun (congrFun (turn_re (mirrorRot he θ) 1 w) l) ν
  have h2 := fun l ν => congrFun (congrFun (turn_im (mirrorRot he θ) 1 w) l) ν
  simp only [turnReal_apply] at h1 h2
  simp only [Pi.sub_apply, wick_im, h1, h2, hre, him]
  by_cases hμ : μ = 0
  · simp only [hμ, ite_true]
    refine Eq.trans ?_ (congrFun (mulVec_sub (mirror (tilt e θ)) _ _) 0)
    refine congrFun (congrArg _ (funext fun ν => ?_)) 0
    by_cases hν : ν = 0 <;> simp [hν]
  · simp only [hμ, ite_false]
    refine Eq.trans ?_ (congrFun (mulVec_sub (mirror (tilt e θ)) _ _) μ)
    refine congrFun (congrArg _ (funext fun ν => ?_)) μ
    by_cases hν : ν = 0 <;> simp [hν]
    ring

end PhysProof.Bridge

end

noncomputable section

open MeasureTheory OSReconstruction PhysProof.OSSchwartz Set Filter Topology
open scoped SchwartzMap

namespace PhysProof.Bridge

def gapForm {n : ℕ} (i j : Fin n) (x : Fin n → RPt) : ℝ :=
  (x i 1 - x j 1) * (x i 1 - x j 1) + (x i 2 - x j 2) * (x i 2 - x j 2) +
    (x i 3 - x j 3) * (x i 3 - x j 3) - (x i 0 - x j 0) * (x i 0 - x j 0)

def apart {n : ℕ} (i j : Fin n) : Set (Fin n → RPt) := {x | GNS.Spacelike (x i) (x j)}

theorem mem_apart {n : ℕ} {i j : Fin n} {x : Fin n → RPt} : x ∈ apart i j ↔ 0 < gapForm i j x := by
  have h := Gap.sp_sq (x i - x j)
  simp only [Pi.sub_apply] at h
  rw [apart, Set.mem_ofPred_eq, GNS.Spacelike, Gap.lorentz_self, h, gapForm]
  simp only [Pi.sub_apply, pow_two]

theorem coord_temperate {n : ℕ} (i : Fin n) (μ : Fin 4) :
    (fun x : Fin n → RPt => x i μ).HasTemperateGrowth :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => RPt) i)).hasTemperateGrowth

theorem gapForm_temperate {n : ℕ} (i j : Fin n) : (gapForm i j).HasTemperateGrowth := by
  have h := fun μ => (coord_temperate i μ).sub (coord_temperate j μ)
  exact ((((h 1).mul (h 1)).add ((h 2).mul (h 2))).add ((h 3).mul (h 3))).sub ((h 0).mul (h 0))

theorem gapForm_continuous {n : ℕ} (i j : Fin n) : Continuous (gapForm i j) := by
  unfold gapForm
  fun_prop

theorem isOpen_apart {n : ℕ} (i j : Fin n) : IsOpen (apart i j) := by
  have h : apart i j = {x | 0 < gapForm i j x} := ext fun x => mem_apart
  rw [h]
  exact isOpen_lt continuous_const (gapForm_continuous i j)

theorem gapForm_setTime {n : ℕ} {i j : Fin n} (hij : j ≠ i) (x : Fin n → RPt) (t : ℝ) :
    gapForm i j (setTime x i t) = gapForm i j x + (x i 0 - x j 0) ^ 2 - (t - x j 0) ^ 2 := by
  have h : ∀ μ, μ ≠ 0 → setTime x i t i μ = x i μ := fun μ hμ => by simp [setTime, hμ]
  rw [gapForm, gapForm, setTime_ne x t hij, setTime_same, h 1 (by decide), h 2 (by decide),
    h 3 (by decide)]
  ring

theorem apart_near {n : ℕ} {i j : Fin n} (hij : j ≠ i) {x : Fin n → RPt} (hx : x ∈ apart i j) :
    ∃ y ∉ apart i j, ‖x - y‖ ^ (1 + 1) ≤ gapForm i j x := by
  have hpos := mem_apart.mp hx
  set d := x i 0 - x j 0 with hd
  set r := Real.sqrt (gapForm i j x + d ^ 2) with hr
  have hr2 : r ^ 2 = gapForm i j x + d ^ 2 := Real.sq_sqrt (by positivity)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hdr : |d| ≤ r := abs_le_of_sq_le_sq (by linarith) hr0
  obtain ⟨s, hs, hsd⟩ : ∃ s : ℝ, s ^ 2 = 1 ∧ s * d = |d| := by
    rcases le_total 0 d with h | h
    · exact ⟨1, by norm_num, by rw [abs_of_nonneg h, one_mul]⟩
    · exact ⟨-1, by norm_num, by rw [abs_of_nonpos h, neg_one_mul]⟩
  refine ⟨setTime x i (x j 0 + s * r), fun h => ?_, ?_⟩
  · have h1 := mem_apart.mp h
    rw [gapForm_setTime hij] at h1
    nlinarith
  · refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_setTime x i _) _).trans ?_
    rw [one_add_one_eq_two, sq_abs]
    have h2 : (x i 0 - (x j 0 + s * r)) ^ 2 = d ^ 2 - 2 * |d| * r + s ^ 2 * r ^ 2 := by
      rw [← hsd, hd]
      ring
    rw [h2, hs]
    nlinarith [abs_nonneg d, sq_abs d]

theorem apart_compl_subset {n : ℕ} {i j : Fin n} (hij : j ≠ i) :
    (apart i j)ᶜ ⊆ closure (interior (apart i j)ᶜ) := by
  intro x hx
  have hx1 : gapForm i j x ≤ 0 := not_lt.mp fun h => hx (mem_apart.mpr h)
  have hsub : {y : Fin n → RPt | gapForm i j y < 0} ⊆ interior (apart i j)ᶜ :=
    interior_maximal (fun y hy hc => lt_asymm hy (mem_apart.mp hc))
      (isOpen_lt (gapForm_continuous i j) continuous_const)
  obtain ⟨s, hs, hsd⟩ : ∃ s : ℝ, s ^ 2 = 1 ∧ 0 ≤ s * (x i 0 - x j 0) := by
    rcases le_total 0 (x i 0 - x j 0) with h | h
    · exact ⟨1, by norm_num, by linarith⟩
    · exact ⟨-1, by norm_num, by linarith⟩
  refine mem_closure_iff_nhds.mpr fun V hV => ?_
  have hc : Continuous fun ε : ℝ => setTime x i (x i 0 + s * ε) := by
    unfold setTime
    fun_prop
  have h0 : setTime x i (x i 0 + s * 0) = x := by simp [setTime]
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), setTime x i (x i 0 + s * ε) ∈ V :=
    nhdsWithin_le_nhds (hc.tendsto 0 (by rw [h0]; exact hV))
  obtain ⟨ε, hε, hpos⟩ := (h1.and self_mem_nhdsWithin).exists
  refine ⟨_, hε, hsub ?_⟩
  have hpos' : 0 < ε := hpos
  show gapForm i j (setTime x i _) < 0
  rw [gapForm_setTime hij]
  have h2 : (x i 0 + s * ε - x j 0) ^ 2 =
      (x i 0 - x j 0) ^ 2 + 2 * ε * (s * (x i 0 - x j 0)) + s ^ 2 * ε ^ 2 := by ring
  rw [h2, hs]
  nlinarith [mul_nonneg hpos'.le hsd, pow_pos hpos' 2]

theorem exists_apart_approx {n : ℕ} {i j : Fin n} (hij : j ≠ i) {f : GNS.NTest n}
    (hf : ∀ x, f x ≠ 0 → GNS.Spacelike (x i) (x j)) :
    ∃ g : ℕ → GNS.NTest n, (∀ m, HasCompactSupport (g m)) ∧ (∀ m, tsupport (g m) ⊆ apart i j) ∧
      Tendsto g atTop (𝓝 f) := by
  obtain ⟨g, h1, h2, -, h3⟩ := exists_compact_approx (p := 1)
    (flatOff_of_support (U := apart i j) hf (apart_compl_subset hij)) (gapForm_temperate i j)
    (fun x hx _ => apart_near hij hx) fun x _ h => mem_apart.mpr h
  exact ⟨g, h1, h2, h3⟩

end PhysProof.Bridge

end

noncomputable section

open MeasureTheory OSReconstruction PhysProof.OSSchwartz Set Filter Topology
open scoped SchwartzMap

namespace PhysProof.Bridge

def level {k : ℕ} (i : Fin k) (j : Fin (k + 1)) : ℝ := if (j : ℕ) ≤ i then (j : ℝ) else (j : ℝ) - 1

theorem level_pair {k : ℕ} (i : Fin k) : level i i.succ = level i i.castSucc := by
  simp [level]

theorem level_lt {k : ℕ} (i j : Fin k) (h : j ≠ i) : level i j.castSucc < level i j.succ := by
  have h1 : (j : ℕ) ≠ i := fun h2 => h (Fin.ext h2)
  simp only [level, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> first | omega | (push_cast; linarith)

theorem level_mono {k : ℕ} (i : Fin k) : Monotone (level i) := by
  refine Fin.monotone_iff_le_succ.mpr fun j => ?_
  by_cases h : j = i
  · rw [h, level_pair]
  · exact (level_lt i j h).le

theorem level_swap {k : ℕ} (i : Fin k) (j : Fin (k + 1)) :
    level i (Equiv.swap i.castSucc i.succ j) = level i j := by
  rcases eq_or_ne j i.castSucc with rfl | h1
  · rw [Equiv.swap_apply_left, level_pair]
  · rcases eq_or_ne j i.succ with rfl | h2
    · rw [Equiv.swap_apply_right, level_pair]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

def faceDir {k : ℕ} (i : Fin k) (j : Fin (k + 1)) : RPt := level i j • Gap.timeVec

theorem faceDir_mem {k : ℕ} (i : Fin k) : faceDir i ∈ closedCone (k + 1) := by
  intro a b hab
  have h := sub_nonneg.mpr (level_mono i hab.le)
  have h1 : faceDir i b - faceDir i a = (level i b - level i a) • Gap.timeVec :=
    (sub_smul _ _ _).symm
  rw [h1, Gap.mem_closedCone, Gap.sp_smul, abs_of_nonneg h]
  exact mul_le_mul_of_nonneg_left (Gap.mem_closedCone.mp (Gap.openCone_subset Gap.timeVec_mem)) h

theorem face_region {k : ℕ} {i : Fin k} {x : Fin (k + 1) → RPt}
    (hx : x ∈ apart i.castSucc i.succ) {u : ℝ} (hu : 0 < u) :
    unwick (Gap.cplx x (u • faceDir i)) ∈ ⋃ j : Rot × Equiv.Perm (Fin (k + 1)), region j := by
  have h := mem_some_region (τ := fun j => u * level i j) (i := i) (by rw [level_pair])
    (fun j hj => mul_lt_mul_of_pos_left (level_lt i j hj) hu) hx
  refine (congrArg (fun y => unwick (Gap.cplx x y) ∈ _) (funext fun j => ?_)).mp h
  exact mul_smul _ _ _

def permute {n : ℕ} (s : Equiv.Perm (Fin n)) : (Fin n → RPt) ≃L[ℝ] (Fin n → RPt) :=
  (LinearEquiv.funCongrLeft ℝ RPt s).toContinuousLinearEquiv

theorem permute_apply {n : ℕ} (s : Equiv.Perm (Fin n)) (x : Fin n → RPt) (i : Fin n) :
    permute s x i = x (s i) := rfl

theorem permute_measurePreserving {n : ℕ} (s : Equiv.Perm (Fin n)) :
    MeasurePreserving (permute s) := by
  have h := volume_measurePreserving_piCongrLeft (fun _ : Fin n => RPt) s.symm
  refine (congrArg (MeasurePreserving · volume volume) (funext fun x => funext fun i => ?_)).mp h
  have h1 := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n => RPt) s.symm x (s i)
  rwa [Equiv.symm_apply_apply] at h1

namespace TubeFamily

variable {ι : Type} [Fintype ι] [DecidableEq ι] {T : TensorType ι} {S : FamilyFunctions ι 3}
  (F : TubeFamily T S)

theorem faceLimit (h : IsComplexFamily 3 (complexRep T) S) {k : ℕ} (α : Fin (k + 1) → ι)
    (i : Fin k) {f : GNS.NTest (k + 1)} (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ apart i.castSucc i.succ) :
    Tendsto (fun u : ℝ => ∫ x, F.glued α (unwick (Gap.cplx x (u • faceDir i))) * f x) (𝓝[>] 0)
      (𝓝 (F.W (k + 1) α f)) := by
  obtain ⟨η, hη⟩ := nonempty_orderedCone (k + 1)
  obtain ⟨P, hP, hPu⟩ := F.closedFace α (faceDir_mem i) hη f
  refine hP.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  refine tendsto_nhds_unique (hPu u hu) ?_
  have hz : Continuous fun q : ℝ × (Fin (k + 1) → RPt) =>
      unwick (Gap.cplx q.2 (u • faceDir i + q.1 • η)) := by
    refine (differentiable_scaleTime _).continuous.comp ?_
    unfold Gap.cplx
    fun_prop
  have h1 := osiiContinuousOn_compactIntegral_tendsto
    (isOpen_iUnion fun j : Rot × Equiv.Perm (Fin (k + 1)) => isOpen_region j)
    (F.glued_holomorphic h α).continuousOn _ hz f f.continuous hc fun x hx => by
      simp only [zero_smul, add_zero]
      exact face_region (hs hx) hu
  simp only [zero_smul, add_zero] at h1
  refine (h1.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  refine congrArg (· * f x) ?_
  refine (F.glued_eq_kernel h α ?_).trans (by rw [wick_unwick])
  rw [wick_unwick, mem_orderedTube_iff]
  refine (congrArg (· ∈ Gap.orderedCone (k + 1)) ?_).mp (face_mem (faceDir_mem i) hη hu.le ht)
  funext j μ
  simp [Gap.cplx]

theorem face_swap (h : IsComplexFamily 3 (complexRep T) S) {k : ℕ} (α : Fin (k + 1) → ι)
    (i : Fin k) {f g : GNS.NTest (k + 1)} (hs : tsupport f ⊆ apart i.castSucc i.succ)
    (hg : ∀ x, g x = f fun j => x (Equiv.swap i.castSucc i.succ j)) {u : ℝ} (hu : 0 < u) :
    ∫ x, F.glued (fun j => α (Equiv.swap i.castSucc i.succ j))
      (unwick (Gap.cplx x (u • faceDir i))) * g x =
        ∫ x, F.glued α (unwick (Gap.cplx x (u • faceDir i))) * f x := by
  set s := Equiv.swap i.castSucc i.succ with hsdef
  refine ((permute_measurePreserving s).integral_comp
    (permute s).toHomeomorph.measurableEmbedding _).symm.trans ?_
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have h1 : g (permute s x) = f x := by
    rw [hg]
    refine congrArg f (funext fun j => ?_)
    rw [permute_apply, hsdef, Equiv.swap_apply_self]
  show F.glued _ (unwick (Gap.cplx (permute s x) _)) * g (permute s x) = _
  rw [h1]
  by_cases hx : f x = 0
  · simp only [hx, mul_zero]
  · refine congrArg (· * f x) ?_
    rw [← F.glued_perm h α s (face_region (hs (subset_tsupport _ hx)) hu)]
    refine congrArg _ (funext fun j => funext fun μ => ?_)
    have h2 : faceDir i (s j) = faceDir i j := by rw [faceDir, hsdef, level_swap, faceDir]
    simp only [scaleTime, Gap.cplx, permute_apply, Pi.smul_apply, h2]

theorem locality_compact (h : IsComplexFamily 3 (complexRep T) S) {k : ℕ} (α : Fin (k + 1) → ι)
    (i : Fin k) {f g : GNS.NTest (k + 1)} (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ apart i.castSucc i.succ)
    (hg : ∀ x, g x = f fun j => x (Equiv.swap i.castSucc i.succ j)) :
    F.W (k + 1) α f = F.W (k + 1) (fun j => α (Equiv.swap i.castSucc i.succ j)) g := by
  set s := Equiv.swap i.castSucc i.succ with hsdef
  have hg1 : (g : (Fin (k + 1) → RPt) → ℂ) = f ∘ permute s := funext hg
  have hgc : HasCompactSupport g := by
    rw [hg1]
    exact hc.comp_homeomorph (permute s).toHomeomorph
  have hgs : tsupport g ⊆ apart i.castSucc i.succ := by
    intro x hx
    rw [hg1] at hx
    have h1 := hs (tsupport_comp_subset_preimage f (permute s).continuous hx)
    have h2 : GNS.Spacelike (x (s i.castSucc)) (x (s i.succ)) := h1
    rw [hsdef, Equiv.swap_apply_left, Equiv.swap_apply_right] at h2
    exact spacelike_comm.mp h2
  refine tendsto_nhds_unique (F.faceLimit h α i hc hs) ?_
  refine (F.faceLimit h _ i hgc hgs).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact F.face_swap h α i hs hg hu

theorem W_locality (h : IsComplexFamily 3 (complexRep T) S) : ∀ (n : ℕ) (α : Fin n → ι) (i : ℕ)
    (hi : i + 1 < n) (f g : GNS.NTest n),
    (∀ x, f x ≠ 0 → GNS.Spacelike (x ⟨i, by omega⟩) (x ⟨i + 1, hi⟩)) →
    (∀ x, g x = f fun k => x (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩ k)) →
      F.W n α f = F.W n (fun k => α (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩ k)) g := by
  intro n α i hi f g hf hg
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  let i' : Fin k := ⟨i, by omega⟩
  let s : Equiv.Perm (Fin (k + 1)) := Equiv.swap i'.castSucc i'.succ
  let L : GNS.NTest (k + 1) →L[ℂ] GNS.NTest (k + 1) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (permute s)
  have hL : g = L f := SchwartzMap.ext hg
  obtain ⟨p, h1, h2, h3⟩ := exists_apart_approx (i := i'.castSucc) (j := i'.succ)
    (Fin.castSucc_lt_succ).ne' hf
  rw [hL]
  refine tendsto_nhds_unique (((F.W (k + 1) α).continuous.tendsto f).comp h3) ?_
  refine ((((F.W (k + 1) fun j => α (s j)).comp L).continuous.tendsto f).comp h3).congr fun m => ?_
  exact (F.locality_compact h α i' (h1 m) (h2 m) fun x => rfl).symm

end TubeFamily

end PhysProof.Bridge

end
