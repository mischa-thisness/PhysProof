import PhysProof.Physics.QFT.Reconstruction.ContinuationData
import PhysProof.Physics.QFT.Reconstruction.MassGap
import PhysProof.Physics.QFT.Reconstruction.SchwingerBridge
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIFullFrequency
import OSReconstruction.Wightman.Reconstruction.WickRotation.ReducedSpectralGeometry

/-! Positivity of the Boundary Values — Reflection positivity at Euclidean points passes to the Wightman distributions, with the spectrum condition for words of fields. -/

noncomputable section

open MeasureTheory OSReconstruction PhysProof.OSSchwartz Set
open scoped SchwartzMap

namespace PhysProof.Bridge.TubeFamily

open PhysProof.Gap (Fl ix fl four fourInv dirMom flC openCone)
open PhysProof.GNS (NTest)

abbrev full (k : ℕ) : Fl k →L[ℝ] Fl (k + 1) := osiiReducedToFullMomentumCLM 3 k

def Good {N : ℕ} (p : Fl N) : Prop :=
  (∀ j ≤ N, dirMom (fun i => if j ≤ i.1 then 1 else 0) p ∈ forwardLightCone) ∧
    ∀ j ≤ N, dirMom (fun i => if i.1 < j then -1 else 0) p ∈ forwardLightCone

theorem zero_mem_cone : (0 : Gap.Pt) ∈ forwardLightCone := by
  rw [Gap.mem_closedCone]
  exact le_of_eq (by simpa using Gap.sp_smul 0 0)

theorem mem_cone_of_momentum {v : Gap.Pt} (hv : v ∈ ForwardMomentumCone 3) :
    v ∈ forwardLightCone := by
  obtain ⟨h1, h2⟩ := hv
  have h1' : MinkowskiSpace.minkowskiNormSq 3 v ≤ 0 := h1
  have h2' : 0 ≤ v 0 := h2
  rw [MinkowskiSpace.minkowskiNormSq_decomp, MinkowskiSpace.spatialNormSq, Fin.sum_univ_three] at h1'
  rw [Gap.mem_closedCone]
  refine le_of_sq_le_sq ?_ h2'
  rw [Gap.sp_sq]
  have h3 : -v 0 ^ 2 + (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) ≤ 0 := h1'
  linarith

theorem openForward_of_mem {v : Gap.Pt} (hv : v ∈ openCone) : BHW.InOpenForwardCone 3 v := by
  refine ⟨hv.1, ?_⟩
  have h : -v 0 ^ 2 + (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) < 0 := by
    have h1 := hv.2
    rw [Gap.lorentz_self, Gap.sp_sq] at h1
    linarith
  rw [BHW.minkowski_sum_decomp, Fin.sum_univ_three]
  exact h

theorem block_mem {k : ℕ} {p : Fl k} (hp : p ∈ DualConeFlat (osiiReducedForwardFlatCone 3 k))
    (j : Fin k) : (fun μ => p (ix j μ)) ∈ forwardLightCone := by
  rw [dualConeFlat_osiiReducedForwardFlatCone] at hp
  exact mem_cone_of_momentum (hp j)

theorem dirMom_full {k : ℕ} (δ : Fin (k + 1) → ℝ) (p : Fl k) :
    dirMom δ (full k p) = ∑ j : Fin k, (δ j.succ - δ j.castSucc) • fun μ => p (ix j μ) := by
  funext ν
  have h := osiiReducedToFullMomentum_pairing (d := 3)
    (fun i : Fin (k + 1) => fun μ : Fin 4 => if μ = ν then δ i else 0) p
  rw [Gap.sum_ix, Gap.sum_ix] at h
  rw [Gap.dirMom_apply, Finset.sum_apply]
  refine Eq.trans ?_ (h.trans ?_)
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Gap.fl_ix, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Gap.fl_ix, BHW.reducedDiffMapReal_apply]
    rw [Finset.sum_eq_single ν]
    · simp only [ite_true]
      rfl
    · intro μ _ hμ
      simp [hμ]
    · intro h
      exact absurd (Finset.mem_univ _) h

theorem sum_mem_cone {k : ℕ} {p : Fl k} (hp : p ∈ DualConeFlat (osiiReducedForwardFlatCone 3 k))
    (j : ℕ) : ∑ i : Fin k, (if i.1 + 1 = j then (1 : ℝ) else 0) • (fun μ => p (ix i μ)) ∈
      forwardLightCone := by
  by_cases h : ∃ i : Fin k, i.1 + 1 = j
  · obtain ⟨i, rfl⟩ := h
    rw [Finset.sum_eq_single i]
    · simpa using block_mem hp i
    · intro l _ hl
      rw [ite_eq_right (fun h => hl (Fin.ext (by omega))), zero_smul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero]
    · exact zero_mem_cone
    · intro i _
      rw [ite_eq_right (fun h1 => h ⟨i, h1⟩), zero_smul]

theorem good_full {k : ℕ} {p : Fl k} (hp : p ∈ DualConeFlat (osiiReducedForwardFlatCone 3 k)) :
    Good (full k p) := by
  constructor <;> intro j _
  all_goals
    rw [dirMom_full]
    refine (congrArg (· ∈ forwardLightCone) (Finset.sum_congr rfl fun i _ => ?_)).mp
      (sum_mem_cone hp j)
    refine congrArg (· • _) ?_
    simp only [Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> first | omega | norm_num

variable {ι : Type} [Fintype ι] [DecidableEq ι] {T : TensorType ι} {S : FamilyFunctions ι 3}
  (F : TubeFamily T S)

theorem W_fourInv {k : ℕ} (γ : Fin (k + 1) → ι) (φ : 𝓢(Fl (k + 1), ℂ)) :
    F.W (k + 1) γ (fourInv (k + 1) φ) =
      (F.spectral k γ).frequencyDistribution (osiiFullFrequencyRestriction 3 k φ) := by
  have h := (F.spectral k γ).fullFrequencyDistribution_physicsFourier (fourInv (k + 1) φ)
  have h1 : (F.spectral k γ).reducedBoundaryDistribution = F.w k γ :=
    (OSIIReducedForwardTubeBoundarySpectralData.mk _
      (F.support k γ)).toSpectralData_reducedBoundaryDistribution
  rw [h1] at h
  refine h.symm.trans ?_
  exact congrArg (F.spectral k γ).fullFrequencyDistribution (Gap.four_fourInv φ)

theorem good_zero (p : Fl 0) : Good p := by
  have h : ∀ δ : Fin 0 → ℝ, dirMom δ p = 0 := fun δ => funext fun μ => by
    rw [Gap.dirMom_apply, Finset.univ_eq_empty, Finset.sum_empty]
    rfl
  exact ⟨fun j _ => by rw [h]; exact zero_mem_cone, fun j _ => by rw [h]; exact zero_mem_cone⟩

theorem W_congr {N : ℕ} (γ : Fin N → ι) {φ ψ : 𝓢(Fl N, ℂ)}
    (h : ∀ p, Good p → φ p = ψ p) : F.W N γ (fourInv N φ) = F.W N γ (fourInv N ψ) := by
  cases N with
  | zero => rw [SchwartzMap.ext fun p => h p (good_zero p)]
  | succ k =>
    rw [W_fourInv, W_fourInv]
    refine hasFourierSupportIn_eqOn (F.support k γ) fun p hp => ?_
    exact h _ (good_full hp)

theorem four_zero (f : NTest 0) (p : Fl 0) : four 0 f p = f 0 := by
  rw [four, ContinuousLinearMap.comp_apply, ← physicsFourierFlatCLM_integral]
  have : IsEmpty (Fin (0 * (3 + 1))) := by rw [Nat.zero_mul]; infer_instance
  have h : (volume : Measure (Fl 0)) = Measure.dirac default := by
    rw [volume_pi]
    exact Measure.pi_of_empty _ _
  rw [h, integral_dirac]
  rw [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Complex.exp_zero, one_mul]
  rfl

theorem W_exp {N : ℕ} (γ : Fin N → ι) (z : Fin N → CPt)
    (hz : ∀ i j : Fin N, i.1 + 1 = j.1 → (fun μ => (z j μ - z i μ).im) ∈ openCone)
    {φ : 𝓢(Fl N, ℂ)}
    (h : ∀ p, Good p → φ p = Complex.exp (Complex.I * ∑ i, flC N z i * (p i : ℂ))) :
    F.W N γ (fourInv N φ) = F.kernel N γ z := by
  cases N with
  | zero =>
    have h1 := h 0 (good_zero 0)
    rw [← Gap.four_fourInv φ, four_zero] at h1
    refine h1.trans ?_
    simp [kernel]
  | succ k =>
    have hg : gaps z = BHW.reducedDiffMap (k + 1) 3 z := by
      funext j μ
      rw [BHW.reducedDiffMap_apply]
      simp [gaps, BHW.diffCoordEquiv_apply]
      rfl
    have hC : BHW.flattenCfg k 3 (gaps z) ∈ SCV.TubeDomain (osiiReducedForwardFlatCone 3 k) := by
      intro j
      have h1 := hz j.castSucc j.succ (by simp)
      refine openForward_of_mem ((congrArg (· ∈ openCone) (funext fun μ => ?_)).mp h1)
      simp [BHW.unflattenCfgReal, BHW.flattenCfg, gaps]
    rw [W_fourInv]
    show _ = (F.spectral k γ).flatKernel _
    rw [OSIIReducedForwardTubeSpectralData.flatKernel, fourierLaplaceExtMultiDim_eq_ext]
    refine hasFourierSupportIn_eqOn (F.support k γ) fun p hp => ?_
    rw [multiDimPsiZExt_apply_of_mem_dualCone _ _ _ _ _ _ hC hp, osiiFullFrequencyRestriction_apply,
      h _ (good_full hp), hg]
    exact congrArg (fun c => Complex.exp (Complex.I * c))
      (osiiReducedToFullMomentum_complex_pairing z p)

end PhysProof.Bridge.TubeFamily

end

noncomputable section

open MeasureTheory OSReconstruction PhysProof.OSSchwartz Set Topology
open Filter hiding join
open scoped SchwartzMap ComplexConjugate

namespace PhysProof.Bridge.TubeFamily

open PhysProof.Gap (Fl ix fl four fourInv dirMom flC openCone lft rgt negRev gaps1 gaps2 psi tube
  euclid timeOrdered)
open PhysProof.Gap.Vectors (tens tens_apply join)
open PhysProof.GNS (NTest revWord)

theorem good_region {m n : ℕ} {p : Fl (m + n)} (hp : Good p) :
    negRev (lft p) ∈ (gaps1 m).region ∧ rgt p ∈ (gaps1 n).region := by
  constructor
  · intro j
    refine (congrArg (· ∈ forwardLightCone) (funext fun μ => ?_)).mp
      (hp.2 (m - j.1) (by have := j.2; omega))
    show _ = dirMom (Gap.tailWeight j) (negRev (lft p)) μ
    rw [Gap.dirMom_apply, Gap.dirMom_apply, Fin.sum_univ_add, ← Equiv.sum_comp Fin.revPerm]
    simp only [Gap.negRev_ix, Gap.lft_ix, Fin.revPerm_apply, Fin.val_castAdd, Fin.val_natAdd]
    rw [Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin n))), add_zero]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Gap.tailWeight]
      have h1 : (Fin.rev i).1 < m - j.1 ↔ j ≤ i := by
        rw [Fin.val_rev, Fin.le_def]
        have := i.2
        omega
      simp only [h1]
      split_ifs <;> ring
    · intro i _
      rw [ite_eq_right (by omega), zero_mul]
  · intro k
    refine (congrArg (· ∈ forwardLightCone) (funext fun μ => ?_)).mp
      (hp.1 (m + k.1) (by have := k.2; omega))
    show _ = dirMom (Gap.tailWeight k) (rgt p) μ
    rw [Gap.dirMom_apply, Gap.dirMom_apply, Fin.sum_univ_add]
    simp only [Gap.rgt_ix, Fin.val_castAdd, Fin.val_natAdd]
    rw [Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin m))), zero_add]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Gap.tailWeight]
      have h1 : m + k.1 ≤ m + i.1 ↔ k ≤ i := by rw [Fin.le_def]; omega
      simp only [h1]
    · intro i _
      rw [ite_eq_right (by have := i.2; omega), zero_mul]

theorem join_im {m n : ℕ} {w : Fin m → CPt} {z : Fin n → CPt} (hw : w ∈ tube m) (hz : z ∈ tube n) :
    (fl (m + n) fun i μ => (join w z i μ).im) ∈ (gaps2 m n).cone := by
  refine Gap.mem_cone2.mpr ⟨?_, ?_⟩
  · refine (congrArg (· ∈ (gaps1 m).cone) (funext fun k => ?_)).mp (Gap.mem_tube.mp hw)
    obtain ⟨⟨i, μ⟩, rfl⟩ := finProdFinEquiv.surjective k
    change fl m _ (ix i μ) = negRev (lft _) (ix i μ)
    rw [Gap.negRev_ix, Gap.lft_ix, Gap.fl_ix, Gap.fl_ix, join, Fin.append_left, Fin.rev_rev,
      Complex.conj_im, neg_neg]
  · refine (congrArg (· ∈ (gaps1 n).cone) (funext fun k => ?_)).mp (Gap.mem_tube.mp hz)
    obtain ⟨⟨i, μ⟩, rfl⟩ := finProdFinEquiv.surjective k
    change fl n _ (ix i μ) = rgt _ (ix i μ)
    rw [Gap.rgt_ix, Gap.fl_ix, Gap.fl_ix, join, Fin.append_right]

theorem tens_psi {m n : ℕ} {w : Fin m → CPt} {z : Fin n → CPt} (hw : w ∈ tube m) (hz : z ∈ tube n)
    {p : Fl (m + n)} (hp : Good p) :
    tens (psi (gaps1 m) (flC m w)) (psi (gaps1 n) (flC n z)) p =
      Complex.exp (Complex.I * ∑ i, flC (m + n) (join w z) i * (p i : ℂ)) := by
  obtain ⟨hp1, hp2⟩ := good_region hp
  rw [tens_apply, Gap.psi_apply _ hw hp1, Gap.psi_apply _ hz hp2, ← Complex.exp_conj,
    ← Complex.exp_add]
  refine congrArg Complex.exp ?_
  rw [map_mul, Complex.conj_I, map_sum, Gap.sum_ix, Gap.sum_ix, Gap.sum_ix, Fin.sum_univ_add,
    mul_add Complex.I]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [neg_mul, ← mul_neg, ← Finset.sum_neg_distrib, ← Equiv.sum_comp Fin.revPerm]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Gap.negRev_ix, Gap.lft_ix, Fin.revPerm_apply, Fin.rev_rev, Gap.flC_ix]
    rw [Gap.flC_ix, join, Fin.append_left, map_mul, Complex.conj_ofReal]
    push_cast
    ring
  · refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun μ _ => ?_)
    rw [Gap.rgt_ix, Gap.flC_ix, Gap.flC_ix, join, Fin.append_right]

def vanishing (n : ℕ) : Submodule ℂ 𝓢(Fl n, ℂ) where
  carrier := {φ | ∀ p ∈ (gaps1 n).region, φ p = 0}
  add_mem' := fun {φ ψ} hφ hψ p hp => by rw [add_apply, hφ p hp, hψ p hp, add_zero]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c φ hφ p hp => by rw [smul_apply, hφ p hp, smul_zero]

def expo {n : ℕ} (y : timeOrdered n) : 𝓢(Fl n, ℂ) := psi (gaps1 n) (flC n (euclid y.1))

def core (n : ℕ) : Submodule ℂ 𝓢(Fl n, ℂ) := vanishing n ⊔ Submodule.span ℂ (range (expo (n := n)))

theorem functional_eq_zero {n : ℕ} (L : 𝓢(Fl n, ℂ) →L[ℂ] ℂ) (hL : ∀ φ ∈ core n, L φ = 0) :
    L = 0 := by
  have hs : HasFourierSupportInDualCone (gaps1 n).cone L := fun φ hφ =>
    hL φ (Submodule.mem_sup_left fun p hp => by
      by_contra h
      exact hφ p h ((gaps1 n).region_subset_dual hp))
  have hd : DifferentiableOn ℂ (fun z => L (psi (gaps1 n) (flC n z))) (tube n) := by
    have h := (fourierLaplaceExtMultiDim_holomorphic _ (gaps1 n).isOpen_cone (gaps1 n).convex_cone
      (gaps1 n).isCone_cone (gaps1 n).isSalient_cone L hs).comp
        (flC n).differentiableOn fun z (hz : z ∈ tube n) => hz
    refine h.congr fun z _ => ?_
    exact (fourierLaplaceExtMultiDim_eq_ext _ _ _ _ _ L _).symm
  have hz := Gap.Vectors.eq_zero_of_euclid hd fun x hx =>
    hL _ (Submodule.mem_sup_right (Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩))
  obtain ⟨η, hη⟩ := (gaps1 n).nonempty_cone
  refine ContinuousLinearMap.ext fun φ => ?_
  have h1 := fourierLaplaceExtMultiDim_boundaryValue _ (gaps1 n).isOpen_cone
    (gaps1 n).convex_cone (gaps1 n).isCone_cone (gaps1 n).isSalient_cone
      (gaps1 n).nonempty_cone _ hs η hη (physicsFourierFlatInvCLM φ)
  rw [physicsFourierFlatCLM_inv_right] at h1
  refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  refine (integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)).symm
  have h3 := hz ((flC n).symm fun i => (x i : ℂ) + (ε : ℂ) * (η i : ℂ) * Complex.I) (by
    show flC n ((flC n).symm _) ∈ SCV.TubeDomain (gaps1 n).cone
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact realPlusIEpsEta_mem_tubeDomain _ (gaps1 n).isCone_cone x η hη ε hε)
  rw [ContinuousLinearEquiv.apply_symm_apply] at h3
  rw [fourierLaplaceExtMultiDim_eq_ext]
  exact mul_eq_zero_of_left h3 _

theorem dense_core (n : ℕ) : Dense (core n : Set 𝓢(Fl n, ℂ)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.eq_top_iff']
  by_contra! hM
  obtain ⟨x, hx⟩ := hM
  have hconv : Convex ℝ ((core n).topologicalClosure : Set 𝓢(Fl n, ℂ)) :=
    ((core n).topologicalClosure.restrictScalars ℝ).convex
  obtain ⟨f, u, hleft, hright⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ)
    hconv (core n).isClosed_topologicalClosure hx
  have hu : 0 < u := by
    have h := hleft 0 (core n).topologicalClosure.zero_mem
    rwa [map_zero, map_zero] at h
  have hzero : ∀ y ∈ core n, f y = 0 := by
    intro y hy
    by_contra hne
    have h := hleft ((((u + 1 : ℝ) : ℂ) * (f y)⁻¹) • y)
      ((core n).topologicalClosure.smul_mem _ (subset_closure hy))
    rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hne, mul_one] at h
    have h2 : ((u + 1 : ℝ) : ℂ).re = u + 1 := Complex.ofReal_re _
    have h3 : u + 1 < u := h2 ▸ h
    linarith
  rw [functional_eq_zero f hzero] at hright
  have h : u < 0 := by simpa using hright
  linarith

variable {ι : Type} [Fintype ι] [DecidableEq ι] {T : TensorType ι} {S : FamilyFunctions ι 3}
  (F : TubeFamily T S)

theorem W_psi {m n : ℕ} (γ : Fin (m + n) → ι) {w : Fin m → CPt} {z : Fin n → CPt} (hw : w ∈ tube m)
    (hz : z ∈ tube n) :
    F.W (m + n) γ (fourInv (m + n) (tens (psi (gaps1 m) (flC m w)) (psi (gaps1 n) (flC n z)))) =
      F.kernel (m + n) γ (join w z) := by
  refine F.W_exp γ _ (fun i j hij => ?_) fun p hp => tens_psi hw hz hp
  have h := Gap.cone2_ordered (join_im hw hz) (Fin.lt_def.mpr (by omega) : i < j)
  simpa only [Gap.fl_ix, Complex.sub_im] using h

end PhysProof.Bridge.TubeFamily

end

noncomputable section

open MeasureTheory OSReconstruction PhysProof.OSSchwartz Set Filter
open scoped SchwartzMap ComplexConjugate

namespace PhysProof.Bridge.TubeFamily

open PhysProof.Gap (openCone euclid reflectRev timeOrdered)
open PhysProof.GNS (NTest revWord)

abbrev Pts (n : ℕ) : Type := Fin n → Gap.Pt

def chrono (n : ℕ) : Set (Pts n) := {x | ∀ i j, i < j → x i 0 < x j 0}

def glue {m n : ℕ} (q : Pts m × Pts n) : Pts (m + n) := Fin.append (reflectRev q.1) q.2

theorem reflectRev_reflectRev {m : ℕ} (x : Pts m) : reflectRev (reflectRev x) = x := by
  funext i μ
  by_cases h : μ = 0
  · subst h
    simp [reflectRev]
  · simp [reflectRev, h]

theorem glue_surj {m n : ℕ} (x : Pts (m + n)) :
    glue (reflectRev (splitFirst m n x), splitLast m n x) = x := by
  rw [glue, reflectRev_reflectRev]
  funext i
  induction i using Fin.addCases with
  | left i => rw [Fin.append_left]; rfl
  | right i => rw [Fin.append_right]; rfl

theorem isOpen_chrono (n : ℕ) : IsOpen (chrono n) := by
  have h : chrono n = ⋂ i, ⋂ j, ⋂ (_ : i < j), {x | x i 0 < x j 0} := by
    ext x
    simp [chrono]
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => isOpen_lt (by fun_prop) (by fun_prop)

theorem glue_mem {m n : ℕ} {x : Pts m} {y : Pts n} (hx : x ∈ timeOrdered m)
    (hy : y ∈ timeOrdered n) : glue (x, y) ∈ chrono (m + n) := by
  intro i j hij
  have h0 : ∀ i, reflectRev x i 0 = -x (Fin.rev i) 0 := fun i => by simp [reflectRev]
  rw [glue]
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.append_left, Fin.append_left, h0, h0]
      exact neg_lt_neg (hx.2 _ _ (Fin.rev_lt_rev.mpr hij))
    | right j =>
      rw [Fin.append_left, Fin.append_right, h0]
      exact (neg_neg_of_pos (hx.1 _)).trans (hy.1 j)
  | right i =>
    induction j using Fin.addCases with
    | left j =>
      exact absurd hij (by simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd]; omega)
    | right j =>
      rw [Fin.append_right, Fin.append_right]
      exact hy.2 _ _ (by simpa only [Fin.lt_def, Fin.val_natAdd, Nat.add_lt_add_iff_left] using hij)

theorem continuous_glue (m n : ℕ) : Continuous (glue (m := m) (n := n)) := by
  refine continuous_pi fun i => ?_
  induction i using Fin.addCases with
  | left i =>
    simp only [glue, Fin.append_left]
    refine continuous_pi fun μ => ?_
    unfold reflectRev
    split_ifs <;> fun_prop
  | right i =>
    simp only [glue, Fin.append_right]
    fun_prop

theorem measurePreserving_glue (m n : ℕ) :
    MeasurePreserving (glue (m := m) (n := n)) (volume.prod volume) volume := by
  have h1 : MeasurePreserving (reflectRev (n := m)) volume volume := by
    refine (congrArg (MeasurePreserving · volume volume) (funext fun x => funext fun i =>
      funext fun μ => ?_)).mp (osReflectionN_measurePreserving (d := 3) (n := m))
    by_cases h : μ = 0 <;> simp [timeReflection, reflectRev, h]
  have h2 := (volume_measurePreserving_piCongrLeft (fun _ : Fin (m + n) => Gap.Pt)
    finSumFinEquiv).comp ((volume_measurePreserving_sumPiEquivProdPi_symm
      (fun _ : Fin m ⊕ Fin n => Gap.Pt)).comp (h1.prod (MeasurePreserving.id volume)))
  refine (congrArg (MeasurePreserving · _ volume) (funext fun q => funext fun i => ?_)).mp h2
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  refine (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin (m + n) => Gap.Pt)
    finSumFinEquiv _ i).trans ?_
  rcases i with i | i
  · rw [finSumFinEquiv_apply_left, glue, Fin.append_left]
    rfl
  · rw [finSumFinEquiv_apply_right, glue, Fin.append_right]
    rfl

def blk {m n : ℕ} (f : NTest m) (g : NTest n) : NTest (m + n) :=
  (SchwartzNPoint.timeReflect (d := 3) f).conjTensorProduct g

theorem blk_glue {m n : ℕ} (f : NTest m) (g : NTest n) (x : Pts m) (y : Pts n) :
    blk f g (glue (x, y)) = conj (f x) * g y := by
  rw [blk, SchwartzMap.conjTensorProduct_apply]
  congr 2
  · refine congrArg f (funext fun i => funext fun μ => ?_)
    show timeReflection 3 (splitFirst m n (glue (x, y)) (Fin.rev i)) μ = _
    rw [show splitFirst m n (glue (x, y)) (Fin.rev i) = reflectRev x (Fin.rev i) from
      Fin.append_left _ _ _]
    by_cases h : μ = 0
    · subst h
      simp [reflectRev, timeReflection]
    · simp [reflectRev, timeReflection, h]
  · exact funext fun i => Fin.append_right _ _ _

theorem support_blk {m n : ℕ} {f : NTest m} {g : NTest n} (hf : HasCompactSupport f)
    (hg : HasCompactSupport g) (hf' : tsupport f ⊆ timeOrdered m)
    (hg' : tsupport g ⊆ timeOrdered n) :
    HasCompactSupport (blk f g) ∧ tsupport (blk f g) ⊆ chrono (m + n) := by
  have hK : IsCompact (glue '' (tsupport f ×ˢ tsupport g)) :=
    (hf.isCompact.prod hg.isCompact).image (continuous_glue m n)
  have h1 : Function.support (blk f g) ⊆ glue '' (tsupport f ×ˢ tsupport g) := by
    intro x hx
    refine ⟨_, ⟨subset_tsupport _ fun h => hx ?_, subset_tsupport _ fun h => hx ?_⟩, glue_surj x⟩
    all_goals
      rw [← glue_surj x, blk_glue]
      simp only at h
      rw [h]
      simp
  refine ⟨HasCompactSupport.of_support_subset_isCompact hK h1,
    (closure_minimal h1 hK.isClosed).trans ?_⟩
  rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
  exact glue_mem (hf' hx) (hg' hy)

def revLeft (m n : ℕ) : Equiv.Perm (Fin (m + n)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr Fin.revPerm (Equiv.refl _)).trans finSumFinEquiv)

theorem revLeft_castAdd {m n : ℕ} (i : Fin m) :
    revLeft m n (Fin.castAdd n i) = Fin.castAdd n (Fin.rev i) := by simp [revLeft]

theorem revLeft_natAdd {m n : ℕ} (i : Fin n) :
    revLeft m n (Fin.natAdd m i) = Fin.natAdd m i := by simp [revLeft]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {T : TensorType ι} {S : FamilyFunctions ι 3}
  (F : TubeFamily T S)

theorem continuousOn_kernel {N : ℕ} (γ : Fin N → ι) :
    ContinuousOn (fun x : Pts N => F.kernel N γ (euclid x)) (chrono N) := by
  cases N with
  | zero => exact continuousOn_const
  | succ k =>
    refine (F.spectral k γ).kernel_holomorphic.continuousOn.comp (f := fun x => gaps (euclid x))
      ?_ fun x hx j => ?_
    · refine Continuous.continuousOn (continuous_pi fun j => continuous_pi fun μ => ?_)
      have h := Gap.continuous_euclid (k + 1)
      unfold gaps
      fun_prop
    · have h := hx j.castSucc j.succ (Fin.castSucc_lt_succ)
      refine openForward_of_mem ((congrArg (· ∈ openCone) (funext fun μ => ?_)).mp
        (Gap.smul_mem_openCone Gap.timeVec_mem (sub_pos.mpr h)))
      by_cases h : μ = 0 <;> simp [gaps, euclid, Gap.timeVec, h]

theorem integral_kernel (h : IsComplexFamily 3 (complexRep T) S) {N : ℕ} (γ : Fin N → ι)
    (f : NTest N) (hc : HasCompactSupport f) (hf : tsupport f ⊆ chrono N)
    (hv : VanishesToInfiniteOrderOnCoincidence (d := 3) f) :
    S N γ ⟨f, hv⟩ = ∫ x : Pts N, F.kernel N γ (euclid x) * f x := by
  cases N with
  | zero =>
    refine (h.normalized γ _).trans ?_
    have h1 : (volume : Measure (Pts 0)) = Measure.dirac default := by
      rw [volume_pi]
      exact Measure.pi_of_empty _ _
    rw [h1, integral_dirac]
    simp only [kernel, one_mul]
    exact congrArg f (Subsingleton.elim _ _)
  | succ k =>
    have hv' : _root_.VanishesToInfiniteOrderOnCoincidence (d := 3) f := by
      refine _root_.VanishesToInfiniteOrderOnCoincidence_of_tsupport_disjoint _ ?_
      refine Set.disjoint_left.mpr fun x hx => ?_
      rintro ⟨i, j, hij, h0⟩
      rcases lt_or_gt_of_ne hij with h1 | h1
      · exact (hf hx _ _ h1).ne h0
      · exact (hf hx _ _ h1).ne h0.symm
    exact (F.euclidean k γ ⟨f, hv'⟩ hc hf).symm

theorem schwinger_pair (h : IsComplexFamily 3 (complexRep T) S) {m n : ℕ} (α : Fin m → ι)
    (β : Fin n → ι) {f : NTest m} {g : NTest n} (hf : HasCompactSupport f)
    (hg : HasCompactSupport g) (hf' : tsupport f ⊆ timeOrdered m)
    (hg' : tsupport g ⊆ timeOrdered n) :
    S (m + n) (Fin.append α β) (ZeroDiagonalSchwartz.ofClassical
      (SchwartzNPoint.osConjTensorProduct (d := 3) f g)) =
        ∫ x : Pts (m + n), F.kernel (m + n) (Fin.append (revWord α) β) (euclid x) * blk f g x := by
  have hsub : ∀ n, timeOrdered n ⊆ OrderedPositiveTimeRegion 3 n := fun n x hx i =>
    ⟨hx.1 i, hx.2 i⟩
  have hv := VanishesToInfiniteOrderOnCoincidence_osConjTensorProduct_of_tsupport_subset_orderedPositiveTimeRegion
    (d := 3) f g (hf'.trans (hsub m)) (hg'.trans (hsub n))
  obtain ⟨hc, ht⟩ := support_blk hf hg hf' hg'
  have hv' : VanishesToInfiniteOrderOnCoincidence (d := 3) (blk f g) := by
    refine VanishesToInfiniteOrderOnCoincidence_of_tsupport_disjoint _ ?_
    refine Set.disjoint_left.mpr fun x hx => ?_
    rintro ⟨i, j, hij, h0⟩
    rcases lt_or_gt_of_ne hij with h1 | h1
    · exact (ht hx _ _ h1).ne (congrFun h0 0)
    · exact (ht hx _ _ h1).ne (congrFun h0 0).symm
  rw [← F.integral_kernel h _ _ hc ht hv', ZeroDiagonalSchwartz.ofClassical_of_vanishes _ hv]
  have hw : Fin.append (revWord α) β = fun i => Fin.append α β (revLeft m n i) := by
    funext i
    induction i using Fin.addCases with
    | left i => rw [revLeft_castAdd, Fin.append_left, Fin.append_left, revWord]
    | right i => rw [revLeft_natAdd, Fin.append_right, Fin.append_right]
  rw [hw]
  refine (h.permutation _ (revLeft m n) _ _ _ fun x => ?_).symm
  show SchwartzNPoint.osConjTensorProduct (d := 3) f g x = blk f g fun i => x (revLeft m n i)
  rw [blk, SchwartzMap.conjTensorProduct_apply]
  refine congrArg₂ (fun a b => conj (f a) * g b) (funext fun i => ?_) (funext fun i => ?_)
  · show timeReflection 3 (x (Fin.castAdd n i)) =
      timeReflection 3 (x (revLeft m n (Fin.castAdd n (Fin.rev i))))
    rw [revLeft_castAdd, Fin.rev_rev]
  · show x (Fin.natAdd m i) = x (revLeft m n (Fin.natAdd m i))
    rw [revLeft_natAdd]

end PhysProof.Bridge.TubeFamily

end

noncomputable section

open MeasureTheory OSReconstruction PhysProof.OSSchwartz Set Filter Topology
open scoped SchwartzMap ComplexConjugate

namespace PhysProof.Bridge.TubeFamily

open PhysProof.Gap (openCone euclid reflectRev timeOrdered)
open PhysProof.GNS (NTest revWord)

theorem exists_spikes {n : ℕ} (p : timeOrdered n) :
    ∃ (φ : ℕ → Pts n → ℝ) (ρ : ℕ → NTest n), (∀ l x, ρ l x = φ l x) ∧ (∀ l x, 0 ≤ φ l x) ∧
      (∀ l, ∫ x, φ l x = 1) ∧ (∀ l, HasCompactSupport (ρ l)) ∧
        (∀ l, tsupport (ρ l) ⊆ timeOrdered n) ∧
          ∀ U ∈ 𝓝 p.1, ∀ᶠ l in atTop, ∀ x, φ l x ≠ 0 → x ∈ U := by
  have : (volume : Measure (Pts n)).IsAddHaarMeasure :=
    Measure.instIsAddHaarMeasureForallVolumeOfMeasurableAddOfSigmaFinite
  obtain ⟨δ, hδ, hδ'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((Gap.isOpen_timeOrdered n).mem_nhds p.2)
  let r : ℕ → ℝ := fun l => δ / (l + 1)
  have hr : ∀ l, 0 < r l := fun l => by positivity
  let b : (l : ℕ) → ContDiffBump p.1 := fun l => ⟨r l / 2, r l, half_pos (hr l), half_lt_self (hr l)⟩
  have hbc : ∀ l, HasCompactSupport fun x => (((b l).normed volume x : ℝ) : ℂ) := fun l =>
    ((b l).hasCompactSupport_normed (μ := volume)).comp_left Complex.ofReal_zero
  have hbs : ∀ l, ContDiff ℝ (⊤ : ℕ∞) fun x => (((b l).normed volume x : ℝ) : ℂ) := fun l =>
    Complex.ofRealCLM.contDiff.comp ((b l).contDiff_normed (μ := volume))
  refine ⟨fun l => (b l).normed volume, fun l => (hbc l).toSchwartzMap (hbs l), fun _ _ => rfl,
    fun l x => (b l).nonneg_normed x, fun l => (b l).integral_normed, hbc, fun l => ?_, ?_⟩
  · refine (closure_mono (Function.support_comp_subset Complex.ofReal_zero _)).trans ?_
    refine ((b l).tsupport_normed_eq (μ := volume)).subset.trans
      ((Metric.closedBall_subset_closedBall ?_).trans hδ')
    show δ / (l + 1) ≤ δ
    exact div_le_self hδ.le (by linarith [Nat.cast_nonneg (α := ℝ) l])
  · intro U hU
    obtain ⟨ε, hε, hε'⟩ := Metric.nhds_basis_ball.mem_iff.mp hU
    have h1 : Tendsto r atTop (𝓝 0) := by
      have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ
      rw [mul_zero] at h2
      exact h2.congr fun l => mul_one_div _ _
    filter_upwards [h1.eventually (gt_mem_nhds hε)] with l hl x hx
    have h2 : x ∈ Function.support ((b l).normed volume) := hx
    rw [(b l).support_normed_eq] at h2
    exact hε' (Metric.ball_subset_ball hl.le h2)

theorem norm_average_sub_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {w : X → ℝ} {H : X → ℂ}
    {a : ℂ} {ε : ℝ} (hw : ∀ x, 0 ≤ w x) (h1 : ∫ x, w x ∂μ = 1)
    (hi : Integrable (fun x => (w x : ℂ) * H x) μ) (h : ∀ x, w x ≠ 0 → ‖H x - a‖ ≤ ε) :
    ‖∫ x, (w x : ℂ) * H x ∂μ - a‖ ≤ ε := by
  have hwi : Integrable w μ := by
    by_contra h0
    rw [integral_undef h0] at h1
    exact zero_ne_one h1
  have h2 : ∫ x, (w x : ℂ) * H x ∂μ - a = ∫ x, (w x : ℂ) * (H x - a) ∂μ := by
    have h3 : Integrable (fun x => (w x : ℂ) * a) μ := hwi.ofReal.mul_const a
    simp only [mul_sub]
    rw [integral_sub hi h3, integral_mul_const, integral_complex_ofReal, h1,
      Complex.ofReal_one, one_mul]
  rw [h2]
  have h3 := norm_integral_le_of_norm_le (hwi.const_mul ε) (f := fun x => (w x : ℂ) * (H x - a))
    (Eventually.of_forall fun x => ?_)
  · rwa [integral_const_mul, h1, mul_one] at h3
  · by_cases h0 : w x = 0
    · simp [h0]
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw x), mul_comm]
      exact mul_le_mul_of_nonneg_right (h x h0) (hw x)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {T : TensorType ι} {S : FamilyFunctions ι 3}
  (F : TubeFamily T S)

theorem continuous_kernel_mul {N : ℕ} (γ : Fin N → ι) {f : NTest N} (hf : tsupport f ⊆ chrono N) :
    Continuous fun x : Pts N => F.kernel N γ (euclid x) * f x := by
  refine ContinuousOn.continuous_of_tsupport_subset (s := chrono N) ?_ (isOpen_chrono N)
    ((tsupport_mul_subset_right).trans hf)
  exact (F.continuousOn_kernel γ).mul f.continuous.continuousOn

theorem integrable_kernel_mul {N : ℕ} (γ : Fin N → ι) {f : NTest N} (hc : HasCompactSupport f)
    (hf : tsupport f ⊆ chrono N) : Integrable fun x : Pts N => F.kernel N γ (euclid x) * f x :=
  (F.continuous_kernel_mul γ hf).integrable_of_hasCompactSupport hc.mul_left

theorem tendsto_pair {m n : ℕ} (γ : Fin (m + n) → ι) (p : timeOrdered m) (q : timeOrdered n)
    {φ : ℕ → Pts m → ℝ} {ρ : ℕ → NTest m} {ψ : ℕ → Pts n → ℝ} {σ : ℕ → NTest n}
    (hφ : (∀ l x, ρ l x = φ l x) ∧ (∀ l x, 0 ≤ φ l x) ∧
      (∀ l, ∫ x, φ l x = 1) ∧ (∀ l, HasCompactSupport (ρ l)) ∧
        (∀ l, tsupport (ρ l) ⊆ timeOrdered m) ∧
          ∀ U ∈ 𝓝 p.1, ∀ᶠ l in atTop, ∀ x, φ l x ≠ 0 → x ∈ U)
    (hψ : (∀ l x, σ l x = ψ l x) ∧ (∀ l x, 0 ≤ ψ l x) ∧
      (∀ l, ∫ x, ψ l x = 1) ∧ (∀ l, HasCompactSupport (σ l)) ∧
        (∀ l, tsupport (σ l) ⊆ timeOrdered n) ∧
          ∀ U ∈ 𝓝 q.1, ∀ᶠ l in atTop, ∀ x, ψ l x ≠ 0 → x ∈ U) :
    Tendsto (fun l => ∫ x, F.kernel (m + n) γ (euclid x) * blk (ρ l) (σ l) x) atTop
      (𝓝 (F.kernel (m + n) γ (euclid (glue (p.1, q.1))))) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hφ
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := hψ
  let H : Pts m × Pts n → ℂ := fun z => F.kernel (m + n) γ (euclid (glue z))
  have hH : ContinuousAt H (p.1, q.1) :=
    ((F.continuousOn_kernel γ).continuousAt ((isOpen_chrono _).mem_nhds (glue_mem p.2 q.2))).comp
      (continuous_glue m n).continuousAt
  have hs := fun l => support_blk (h4 l) (k4 l) (h5 l) (k5 l)
  have hint : ∀ l, Integrable (fun z : Pts m × Pts n => ((φ l z.1 * ψ l z.2 : ℝ) : ℂ) * H z)
      (volume.prod volume) := fun l => by
    refine ((measurePreserving_glue m n).integrable_comp_of_integrable
      (F.integrable_kernel_mul γ (hs l).1 (hs l).2)).congr (Eventually.of_forall fun z => ?_)
    show F.kernel (m + n) γ (euclid (glue z)) * blk (ρ l) (σ l) (glue (z.1, z.2)) = _
    rw [blk_glue, h1, k1, Complex.conj_ofReal, mul_comm]
    push_cast
    rfl
  have heq : ∀ l, ∫ x, F.kernel (m + n) γ (euclid x) * blk (ρ l) (σ l) x =
      ∫ z, ((φ l z.1 * ψ l z.2 : ℝ) : ℂ) * H z ∂(volume.prod volume) := fun l => by
    rw [← (measurePreserving_glue m n).map_eq, integral_map (continuous_glue m n).aemeasurable
      (F.continuous_kernel_mul γ (hs l).2).aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show F.kernel (m + n) γ (euclid (glue z)) * blk (ρ l) (σ l) (glue (z.1, z.2)) = _
    rw [blk_glue, h1, k1, Complex.conj_ofReal, mul_comm]
    push_cast
    rfl
  simp only [heq]
  refine Metric.tendsto_atTop'.mpr fun ε hε => ?_
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp
    (hH (Metric.closedBall_mem_nhds _ (half_pos hε)))
  obtain ⟨L, hL⟩ := eventually_atTop.mp ((h6 U hU).and (k6 V hV))
  refine ⟨L, fun l hl => ?_⟩
  obtain ⟨g1, g2⟩ := hL l hl.le
  rw [dist_eq_norm]
  refine (norm_average_sub_le (fun z => mul_nonneg (h2 l _) (k2 l _)) ?_ (hint l)
    fun z hz => ?_).trans_lt (half_lt_self hε)
  · rw [integral_prod_mul, h3, k3, one_mul]
  · have h7 := hUV (Set.mk_mem_prod (g1 z.1 (left_ne_zero_of_mul hz)) (g2 z.2 (right_ne_zero_of_mul hz)))
    exact mem_closedBall_iff_norm.mp h7

def inside (n : ℕ) : Submodule ℂ (NTest n) where
  carrier := {f | HasCompactSupport f ∧ tsupport f ⊆ timeOrdered n}
  add_mem' := fun {f g} hf hg => ⟨hf.1.add hg.1,
    (tsupport_add f g).trans (union_subset hf.2 hg.2)⟩
  zero_mem' := by
    have h : tsupport ((0 : NTest n) : Pts n → ℂ) = ∅ := tsupport_eq_empty_iff.mpr rfl
    exact ⟨HasCompactSupport.zero, by rw [h]; exact empty_subset _⟩
  smul_mem' := fun c f hf => ⟨hf.1.smul_left (f := fun _ => c),
    (tsupport_smul_subset_right (fun _ => c) f).trans hf.2⟩

theorem blk_sum {m n : ℕ} {P Q : Type*} (s : Finset P) (t : Finset Q) (a : P → ℂ) (b : Q → ℂ)
    (f : P → NTest m) (g : Q → NTest n) (x : Pts (m + n)) :
    blk (∑ p ∈ s, a p • f p) (∑ q ∈ t, b q • g q) x =
      ∑ p ∈ s, ∑ q ∈ t, conj (a p) * b q * blk (f p) (g q) x := by
  rw [← glue_surj x]
  simp only [blk_glue]
  rw [sum_apply, sum_apply, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, map_mul]
  ring

theorem kernel_positive (h : IsComplexFamily 3 (complexRep T) S) (N : ℕ)
    (c : (n : ℕ) → (Fin n → ι) → (timeOrdered n →₀ ℂ)) :
    0 ≤ (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, ∑ α : Fin j → ι, ∑ β : Fin k → ι,
      ∑ p ∈ (c j α).support, ∑ q ∈ (c k β).support, conj (c j α p) * c k β q *
        F.kernel (j + k) (Fin.append (revWord α) β) (euclid (glue (p.1, q.1)))).re := by
  choose φ ρ hρ using fun n => exists_spikes (n := n)
  let G : ℕ → (n : ℕ) → (Fin n → ι) → NTest n := fun l n α => ∑ p ∈ (c n α).support, c n α p • ρ n p l
  have hG : ∀ l n α, G l n α ∈ inside n := fun l n α =>
    Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _
      ⟨(hρ n p).2.2.2.1 l, (hρ n p).2.2.2.2.1 l⟩
  have hpos : ∀ l, 0 ≤ (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, ∑ α : Fin j → ι,
      ∑ β : Fin k → ι, ∑ p ∈ (c j α).support, ∑ q ∈ (c k β).support, conj (c j α p) * c k β q *
        ∫ x, F.kernel (j + k) (Fin.append (revWord α) β) (euclid x) *
          blk (ρ j p l) (ρ k q l) x).re := fun l => by
    refine (h.reflection_positive N (G l) fun n α =>
      (hG l n α).2.trans fun x hx i => ⟨hx.1 i, hx.2 i⟩).trans_eq (congrArg Complex.re ?_)
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [F.schwinger_pair h α β (hG l j α).1 (hG l k β).1 (hG l j α).2 (hG l k β).2]
    have hint : ∀ p q, Integrable fun x => conj (c j α p) * c k β q *
        (F.kernel (j + k) (Fin.append (revWord α) β) (euclid x) * blk (ρ j p l) (ρ k q l) x) :=
      fun p q => by
        have hs := support_blk ((hρ j p).2.2.2.1 l) ((hρ k q).2.2.2.1 l)
          ((hρ j p).2.2.2.2.1 l) ((hρ k q).2.2.2.2.1 l)
        exact (F.integrable_kernel_mul _ hs.1 hs.2).const_mul _
    simp only [← integral_const_mul]
    have h1 : ∀ p, ∑ q ∈ (c k β).support, ∫ x, conj (c j α p) * c k β q *
        (F.kernel (j + k) (Fin.append (revWord α) β) (euclid x) * blk (ρ j p l) (ρ k q l) x) =
          ∫ x, ∑ q ∈ (c k β).support, conj (c j α p) * c k β q *
            (F.kernel (j + k) (Fin.append (revWord α) β) (euclid x) * blk (ρ j p l) (ρ k q l) x) :=
      fun p => (integral_finsetSum _ fun q _ => hint p q).symm
    simp only [h1]
    rw [← integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => hint p q]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [G, blk_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    ring
  refine ge_of_tendsto' (x := atTop (α := ℕ)) ((Complex.continuous_re.tendsto _).comp ?_) hpos
  refine tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun k _ =>
    tendsto_finsetSum _ fun α _ => tendsto_finsetSum _ fun β _ =>
      tendsto_finsetSum _ fun p _ => tendsto_finsetSum _ fun q _ => ?_
  exact (F.tendsto_pair _ p q (hρ j p) (hρ k q)).const_mul _

end PhysProof.Bridge.TubeFamily

end

noncomputable section

open MeasureTheory OSReconstruction PhysProof.OSSchwartz Set Filter Topology
open scoped SchwartzMap ComplexConjugate

namespace PhysProof.Bridge.TubeFamily

open PhysProof.Gap (Fl four fourInv lft rgt negRev gaps1 euclid reflectRev timeOrdered)
open PhysProof.Gap.Vectors (tens tens_apply)
open PhysProof.GNS (NTest revWord)

theorem exists_coeff {n : ℕ} {φ : 𝓢(Fl n, ℂ)} (hφ : φ ∈ core n) :
    ∃ c : timeOrdered n →₀ ℂ, ∀ p ∈ (gaps1 n).region, φ p = ∑ y ∈ c.support, c y * expo y p := by
  obtain ⟨v, hv, e, he, rfl⟩ := Submodule.mem_sup.mp hφ
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp he
  refine ⟨c, fun p hp => ?_⟩
  rw [add_apply, hv p hp, zero_add, Finsupp.sum, sum_apply]
  rfl

theorem euclid_congr {m n : ℕ} {x : Pts m} {y : Pts n} {i : Fin m} {j : Fin n} (h : x i = y j) :
    euclid x i = euclid y j := by
  funext μ
  simp only [euclid, h]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {T : TensorType ι} {S : FamilyFunctions ι 3}
  (F : TubeFamily T S)

theorem W_expo {m n : ℕ} (γ : Fin (m + n) → ι) (p : timeOrdered m) (q : timeOrdered n) :
    F.W (m + n) γ (fourInv (m + n) (tens (expo p) (expo q))) =
      F.kernel (m + n) γ (euclid (glue (p.1, q.1))) := by
  refine (F.W_psi γ (Gap.euclid_mem p.2) (Gap.euclid_mem q.2)).trans (congrArg _ ?_)
  rw [Gap.join_euclid, glue]
  funext i
  induction i using Fin.addCases with
  | left i => exact (Fin.append_left _ _ i).trans (euclid_congr (Fin.append_left _ _ i).symm)
  | right i => exact (Fin.append_right _ _ i).trans (euclid_congr (Fin.append_right _ _ i).symm)

theorem W_tens {m n : ℕ} (γ : Fin (m + n) → ι) {φ : 𝓢(Fl m, ℂ)} {ψ : 𝓢(Fl n, ℂ)}
    {a : timeOrdered m →₀ ℂ} {b : timeOrdered n →₀ ℂ}
    (ha : ∀ p ∈ (gaps1 m).region, φ p = ∑ y ∈ a.support, a y * expo y p)
    (hb : ∀ p ∈ (gaps1 n).region, ψ p = ∑ y ∈ b.support, b y * expo y p) :
    F.W (m + n) γ (fourInv (m + n) (tens φ ψ)) = ∑ p ∈ a.support, ∑ q ∈ b.support,
      conj (a p) * b q * F.kernel (m + n) γ (euclid (glue (p.1, q.1))) := by
  rw [F.W_congr γ (ψ := ∑ p ∈ a.support, ∑ q ∈ b.support,
    (conj (a p) * b q) • tens (expo p) (expo q))]
  · simp only [map_sum, map_smul, W_expo, smul_eq_mul]
  · intro p hp
    obtain ⟨h1, h2⟩ := good_region hp
    rw [tens_apply, ha _ h1, hb _ h2, map_sum, Finset.sum_mul_sum, sum_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [sum_apply]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [smul_apply, tens_apply, map_mul, smul_eq_mul]
    ring

theorem W_positive_core (h : IsComplexFamily 3 (complexRep T) S) (N : ℕ)
    (f : (n : ℕ) → (Fin n → ι) → NTest n) (hf : ∀ n α, four n (f n α) ∈ core n) :
    0 ≤ (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, ∑ α : Fin j → ι, ∑ β : Fin k → ι,
      F.W (j + k) (Fin.append (revWord α) β) ((f j α).conjTensorProduct (f k β))).re := by
  choose c hc using fun n α => exists_coeff (hf n α)
  refine (F.kernel_positive h N c).trans_eq (congrArg Complex.re ?_)
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  rw [← F.W_tens _ (hc j α) (hc k β), tens, Gap.fourInv_four, Gap.fourInv_four, Gap.fourInv_four]

theorem W_positive (h : IsComplexFamily 3 (complexRep T) S) (N : ℕ)
    (f : (n : ℕ) → (Fin n → ι) → NTest n) :
    0 ≤ (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, ∑ α : Fin j → ι, ∑ β : Fin k → ι,
      F.W (j + k) (Fin.append (revWord α) β) ((f j α).conjTensorProduct (f k β))).re := by
  let D : Set ((n : ℕ) → (Fin n → ι) → NTest n) := {f | ∀ n α, four n (f n α) ∈ core n}
  have hD : Dense D := by
    have h1 : ∀ n, Dense {g : NTest n | four n g ∈ core n} := fun n => by
      have hs : Function.Surjective (fourInv n) := fun g => ⟨four n g, Gap.fourInv_four g⟩
      refine (hs.denseRange.dense_image (fourInv n).continuous (dense_core n)).mono ?_
      rintro _ ⟨φ, hφ, rfl⟩
      show four n (fourInv n φ) ∈ core n
      rw [Gap.four_fourInv]
      exact hφ
    have h2 := dense_pi univ fun (n : ℕ) _ => dense_pi univ fun (_ : Fin n → ι) _ => h1 n
    exact h2.mono fun f hf n α => mem_univ_pi.mp (mem_univ_pi.mp hf n) α
  have hcont : Continuous fun f : (n : ℕ) → (Fin n → ι) → NTest n =>
      (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, ∑ α : Fin j → ι, ∑ β : Fin k → ι,
        F.W (j + k) (Fin.append (revWord α) β) ((f j α).conjTensorProduct (f k β))).re := by
    refine Complex.continuous_re.comp ?_
    refine continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ =>
      continuous_finsetSum _ fun α _ => continuous_finsetSum _ fun β _ => ?_
    have h1 : ∀ (n : ℕ) (γ : Fin n → ι),
        Continuous fun f : (n : ℕ) → (Fin n → ι) → NTest n => f n γ := fun n γ =>
      (continuous_apply γ).comp (continuous_apply n)
    have h2 : Continuous fun f : (n : ℕ) → (Fin n → ι) → NTest n =>
        (f j α).conjTensorProduct (f k β) :=
      (GNS.continuous_conjTensorProduct j k).comp ((h1 j α).prodMk (h1 k β))
    exact (F.W _ _).continuous.comp h2
  exact closure_minimal (fun f hf => F.W_positive_core h N f hf)
    (isClosed_le continuous_const hcont) (hD f)

end PhysProof.Bridge.TubeFamily

end

noncomputable section

open MeasureTheory OSReconstruction PhysProof.OSSchwartz Set Filter
open scoped SchwartzMap

namespace PhysProof.Bridge.TubeFamily

open PhysProof.Gap (Fl ix fl four fourInv dirMom shiftBy)
open PhysProof.GNS (NTest WightmanData revWord act)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {T : TensorType ι} {S : FamilyFunctions ι 3}
  (F : TubeFamily T S)

theorem integral_tail {N j : ℕ} (hj : j ≤ N) (γ : Fin N → ι) (f : NTest N) (χ : 𝓢(Gap.Pt, ℂ))
    (hχ : ∀ p ∈ forwardLightCone, χ p = 0) :
    ∫ a, CommutingGroups.hat χ a *
      F.W N γ (shiftBy (fun i => (if j ≤ i.1 then (1 : ℝ) else 0) • a) f) = 0 := by
  cases N with
  | zero =>
    have h : ∀ a : Gap.Pt, shiftBy (fun i : Fin 0 => (if j ≤ i.1 then (1 : ℝ) else 0) • a) f = f :=
      fun a => SchwartzMap.ext fun x => congrArg f (Subsingleton.elim _ _)
    simp only [h]
    rw [integral_mul_const]
    have h1 := CommutingGroups.inversion χ 0
    rw [hχ 0 zero_mem_cone, smul_zero] at h1
    have h2 : ∀ a, CommutingGroups.phase a 0 = 1 := fun a => by simp [CommutingGroups.phase]
    simp only [h2, mul_one] at h1
    rw [h1, zero_mul]
  | succ k =>
    rw [← Gap.averaged (F.W (k + 1) γ) _ χ f, F.W_congr γ (ψ := 0), map_zero, map_zero, mul_zero]
    intro p hp
    rw [SchwartzMap.smulLeftCLM_apply_apply (Gap.temperate_dirMom _ χ), hχ _ (hp.1 j hj), zero_smul]
    rfl

theorem W_spectral (D : WightmanData ι) (hD : ∀ n α, D.W n α = F.W n α) : D.Spectral := by
  rintro ⟨j, α⟩ ⟨k, β⟩ f h χ hχ
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun a => ?_))
    (F.integral_tail (Nat.le_add_right j k) (Fin.append (revWord α) β) (f.conjTensorProduct h) χ hχ)
  refine congrArg (CommutingGroups.hat χ a * ·) ?_
  show D.W (j + k) (Fin.append (revWord α) β) (f.conjTensorProduct (act (a, 1) k h)) = _
  rw [hD, show act (a, 1) k h = shiftBy (fun _ => a) h from WightmanData.act_translation a h]
  refine congrArg _ (SchwartzMap.ext fun x => ?_)
  rw [Gap.shiftBy_apply, SchwartzMap.conjTensorProduct_apply, SchwartzMap.conjTensorProduct_apply,
    Gap.shiftBy_apply]
  congr 3
  · funext i
    show _ = x _ - (if j ≤ (Fin.rev i).1 then (1 : ℝ) else 0) • a
    rw [ite_eq_right (not_le.mpr (Fin.rev i).2), zero_smul, sub_zero]
    rfl
  · funext i
    show a = (if j ≤ (Fin.natAdd j i).1 then (1 : ℝ) else 0) • a
    rw [ite_eq_left (by simp), one_smul]

end PhysProof.Bridge.TubeFamily

end
