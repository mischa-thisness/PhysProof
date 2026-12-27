import PhysProof.Analysis.SpectralTheory.BorelPVM4SubspaceInvariance
import PhysProof.Physics.QFT.Axioms.SchwingerHierarchy
import PhysProof.Physics.QFT.Axioms.WightmanAxioms
import PhysProof.Physics.QFT.Reconstruction.WightmanTheory
import OSReconstruction.SCV.EdgeOfWedge
import OSReconstruction.SCV.FourierLaplaceRepresentation
import OSReconstruction.SCV.LaplaceHolomorphic
import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVISchwartzSupport
import OSReconstruction.Wightman.Reconstruction.WickRotation.Section43FlattenedTensor

/-! Energy Damping of Wightman Vectors — Laplace transforms in the time gaps link vectors of the reconstructed space to values of the continued distributions at imaginary times. -/

noncomputable section

open scoped SchwartzMap
open Set Filter Topology

namespace PhysProof.Gap

abbrev Pt : Type := Fin 4 → ℝ

def openCone : Set Pt := {v | 0 < v 0 ∧ lorentzInner v v < 0}

def sp (v : Pt) : ℝ := ‖(WithLp.toLp 2 ![v 1, v 2, v 3] : EuclideanSpace ℝ (Fin 3))‖

theorem sp_nonneg (v : Pt) : 0 ≤ sp v := norm_nonneg _

theorem sp_sq (v : Pt) : sp v ^ 2 = v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
  rw [sp, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  rfl

theorem lorentz_self (v : Pt) : lorentzInner v v = sp v ^ 2 - v 0 ^ 2 := by
  rw [sp_sq]
  simp only [lorentzInner, minkowskiMetric, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_four]
  norm_num
  ring

theorem mem_openCone {v : Pt} : v ∈ openCone ↔ sp v < v 0 := by
  have h := sp_nonneg v
  rw [openCone, Set.mem_ofPred_eq, lorentz_self]
  constructor
  · rintro ⟨h0, h1⟩
    nlinarith
  · intro h1
    exact ⟨h.trans_lt h1, by nlinarith⟩

theorem mem_closedCone {v : Pt} : v ∈ forwardLightCone ↔ sp v ≤ v 0 := by
  have h := sp_nonneg v
  rw [forwardLightCone, Set.mem_ofPred_eq, lorentz_self]
  constructor
  · rintro ⟨h0, h1⟩
    nlinarith
  · intro h1
    exact ⟨h.trans h1, by nlinarith⟩

theorem sp_add_le (v w : Pt) : sp (v + w) ≤ sp v + sp w := by
  refine (congrArg norm ?_).trans_le (norm_add_le _ _)
  ext i
  fin_cases i <;> rfl

theorem sp_smul (t : ℝ) (v : Pt) : sp (t • v) = |t| * sp v := by
  refine (congrArg norm ?_).trans (norm_smul t _)
  ext i
  fin_cases i <;> rfl

theorem sp_neg (v : Pt) : sp (-v) = sp v := by
  rw [← neg_one_smul ℝ, sp_smul]
  simp

theorem continuous_sp : Continuous sp := by
  unfold sp
  refine continuous_norm.comp ((PiLp.continuous_toLp 2 _).comp ?_)
  refine continuous_pi fun i => ?_
  fin_cases i <;> exact continuous_apply _

theorem isOpen_openCone : IsOpen openCone := by
  have h : openCone = {v | sp v < v 0} := Set.ext fun v => mem_openCone
  rw [h]
  exact isOpen_lt continuous_sp (continuous_apply 0)

theorem isClosed_closedCone : IsClosed forwardLightCone := by
  have h : forwardLightCone = {v | sp v ≤ v 0} := Set.ext fun v => mem_closedCone
  rw [h]
  exact isClosed_le continuous_sp (continuous_apply 0)

theorem openCone_subset : openCone ⊆ forwardLightCone := fun _ hv =>
  mem_closedCone.mpr (mem_openCone.mp hv).le

theorem add_mem_openCone {v w : Pt} (hv : v ∈ openCone) (hw : w ∈ forwardLightCone) :
    v + w ∈ openCone := by
  rw [mem_openCone] at hv ⊢
  rw [mem_closedCone] at hw
  have := sp_add_le v w
  show sp (v + w) < v 0 + w 0
  linarith

theorem smul_mem_openCone {v : Pt} (hv : v ∈ openCone) {t : ℝ} (ht : 0 < t) :
    t • v ∈ openCone := by
  rw [mem_openCone] at hv ⊢
  rw [sp_smul, abs_of_pos ht]
  exact mul_lt_mul_of_pos_left hv ht

theorem pairing_nonneg {v p : Pt} (hv : v ∈ forwardLightCone) (hp : p ∈ forwardLightCone) :
    0 ≤ ∑ μ, v μ * p μ := by
  rw [mem_closedCone] at hv hp
  have h1 := abs_real_inner_le_norm (WithLp.toLp 2 ![v 1, v 2, v 3] : EuclideanSpace ℝ (Fin 3))
    (WithLp.toLp 2 ![p 1, p 2, p 3])
  have h2 : inner ℝ (WithLp.toLp 2 ![v 1, v 2, v 3] : EuclideanSpace ℝ (Fin 3))
      (WithLp.toLp 2 ![p 1, p 2, p 3]) = v 1 * p 1 + v 2 * p 2 + v 3 * p 3 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [mul_comm]
  rw [h2] at h1
  have h3 := (abs_le.mp h1).1
  have h4 : sp v * sp p ≤ v 0 * p 0 :=
    mul_le_mul hv hp (sp_nonneg _) ((sp_nonneg _).trans hv)
  rw [Fin.sum_univ_four]
  change -(sp v * sp p) ≤ _ at h3
  linarith

theorem eq_zero_of_mem_neg_mem {v : Pt} (h : v ∈ forwardLightCone) (h' : -v ∈ forwardLightCone) :
    v = 0 := by
  rw [mem_closedCone] at h h'
  rw [sp_neg] at h'
  have h0 := sp_nonneg v
  have h1 : (-v) 0 = -(v 0) := rfl
  rw [h1] at h'
  have h2 : sp v = 0 := by linarith
  have h3 : v 0 = 0 := by linarith
  have h4 := sp_sq v
  rw [h2] at h4
  have h5 : v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> refine pow_eq_zero_iff two_ne_zero |>.mp ?_ <;>
      nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
  funext i
  fin_cases i
  exacts [h3, h5.1, h5.2.1, h5.2.2]

def timeVec : Pt := Pi.single 0 1

theorem timeVec_mem : timeVec ∈ openCone := by
  rw [mem_openCone]
  have h : sp timeVec = 0 := by
    have := sp_sq timeVec
    refine pow_eq_zero_iff two_ne_zero |>.mp (this.trans ?_)
    simp [timeVec]
  rw [h]
  simp [timeVec]

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure Gaps (N : ℕ) (G : Type) [Fintype G] where
  L : G → (Fin N → ℝ) →L[ℝ] Pt
  Q : G → (Fin N → ℝ) →L[ℝ] Pt
  pair : ∀ y p, ∑ i, y i * p i = ∑ g, ∑ μ, L g y μ * Q g p μ
  exists_L : ∃ y, ∀ g, L g y = timeVec
  exists_Q : ∃ p, ∀ g, Q g p = timeVec

namespace Gaps

variable {N : ℕ} {G : Type} [Fintype G] (A : Gaps N G)

def cone : Set (Fin N → ℝ) := {y | ∀ g, A.L g y ∈ openCone}

def region : Set (Fin N → ℝ) := {p | ∀ g, A.Q g p ∈ forwardLightCone}

theorem isOpen_cone : IsOpen A.cone := by
  have h : A.cone = ⋂ g, A.L g ⁻¹' openCone := Set.ext fun y => by simp [cone]
  rw [h]
  exact isOpen_iInter_of_finite fun g => isOpen_openCone.preimage (A.L g).continuous

theorem isCone_cone : IsCone A.cone := fun y hy t ht g => by
  rw [map_smul]
  exact smul_mem_openCone (hy g) ht

theorem convex_cone : Convex ℝ A.cone := by
  refine convex_iff_forall_pos.mpr fun x hx y hy a b ha hb _ g => ?_
  rw [map_add, map_smul, map_smul]
  exact add_mem_openCone (smul_mem_openCone (hx g) ha)
    (openCone_subset (smul_mem_openCone (hy g) hb))

theorem nonempty_cone : A.cone.Nonempty := by
  obtain ⟨y, hy⟩ := A.exists_L
  exact ⟨y, fun g => by rw [hy]; exact timeVec_mem⟩

theorem closure_cone_subset : closure A.cone ⊆ {y | ∀ g, A.L g y ∈ forwardLightCone} := by
  refine closure_minimal (fun y hy g => openCone_subset (hy g)) ?_
  have h : {y | ∀ g, A.L g y ∈ forwardLightCone} = ⋂ g, A.L g ⁻¹' forwardLightCone :=
    Set.ext fun y => by simp
  rw [h]
  exact isClosed_iInter fun g => isClosed_closedCone.preimage (A.L g).continuous

theorem isSalient_cone : IsSalientCone A.cone := by
  intro y hy hy'
  have h1 := A.closure_cone_subset hy
  have h2 := A.closure_cone_subset hy'
  have h3 : ∀ g, A.L g y = 0 := fun g =>
    eq_zero_of_mem_neg_mem (h1 g) (by have := h2 g; rwa [map_neg] at this)
  have h4 := A.pair y y
  simp only [h3, Pi.zero_apply, zero_mul, Finset.sum_const_zero] at h4
  have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (y i)).mp h4
  exact funext fun i => mul_self_eq_zero.mp (h5 i (Finset.mem_univ i))

theorem region_subset_dual : A.region ⊆ DualConeFlat A.cone := by
  intro p hp y hy
  rw [A.pair]
  exact Finset.sum_nonneg fun g _ => pairing_nonneg (openCone_subset (hy g)) (hp g)

theorem eq_zero_of_vanishing (T : 𝓢(Fin N → ℝ, ℂ) →L[ℂ] ℂ)
    (hT : ∀ g, Distribution.IsVanishingOn T (A.Q g ⁻¹' forwardLightCone)ᶜ)
    (φ : 𝓢(Fin N → ℝ, ℂ)) (hφ : ∀ p ∈ A.region, φ p = 0) : T φ = 0 := by
  have hsub : Distribution.dsupport T ⊆ A.region := fun p hp g =>
    (Distribution.mem_dsupport_iff p).mp hp _ (hT g)
      (isClosed_closedCone.preimage (A.Q g).continuous)
  have hv : Distribution.IsVanishingOn T A.regionᶜ :=
    (OSReconstruction.osiiSchwartzDistribution_isVanishingOn_compl_dsupport T).mono
      (Set.compl_subset_compl.mpr hsub)
  obtain ⟨v, hvQ⟩ := A.exists_Q
  have hcont : Continuous fun t : ℝ => T (SCV.translateSchwartz (t • v) φ) :=
    T.continuous.comp ((OSReconstruction.continuous_translateSchwartz_unrestricted φ).comp
      (continuous_id.smul continuous_const))
  have hpos : Ioi (0 : ℝ) ⊆ {t | T (SCV.translateSchwartz (t • v) φ) = 0} := by
    intro t ht
    refine hv _ fun p hp hpr => ?_
    have hopen : IsOpen {q : Fin N → ℝ | ∀ g, A.Q g (q + t • v) ∈ openCone} := by
      have h : {q : Fin N → ℝ | ∀ g, A.Q g (q + t • v) ∈ openCone} =
          ⋂ g, (fun q => A.Q g (q + t • v)) ⁻¹' openCone := Set.ext fun y => by simp
      rw [h]
      exact isOpen_iInter_of_finite fun g => isOpen_openCone.preimage (by fun_prop)
    refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hp
    filter_upwards [hopen.mem_nhds (x := p) fun g => by
      rw [map_add, map_smul, hvQ, add_comm]
      exact add_mem_openCone (smul_mem_openCone timeVec_mem ht) (hpr g)] with q hq
    rw [SCV.translateSchwartz_apply]
    exact hφ _ fun g => openCone_subset (hq g)
  have h0 : (0 : ℝ) ∈ {t | T (SCV.translateSchwartz (t • v) φ) = 0} := by
    refine closure_minimal hpos (isClosed_eq hcont continuous_const) ?_
    rw [closure_Ioi]
    exact mem_Ici.mpr le_rfl
  have h1 : SCV.translateSchwartz ((0 : ℝ) • v) φ = φ := by
    ext p
    simp
  rwa [Set.mem_ofPred_eq, h1] at h0

end Gaps

end PhysProof.Gap

end

noncomputable section

open scoped SchwartzMap ComplexConjugate
open Set Filter Topology MeasureTheory

namespace PhysProof.Gap

open PhysProof.GNS (NTest)

abbrev Fl (N : ℕ) : Type := Fin (N * (3 + 1)) → ℝ

abbrev ix {N : ℕ} (i : Fin N) (μ : Fin 4) : Fin (N * (3 + 1)) := finProdFinEquiv (i, μ)

abbrev fl (N : ℕ) : (Fin N → Pt) ≃L[ℝ] Fl N := flattenCLEquivReal N (3 + 1)

theorem fl_ix {N : ℕ} (x : Fin N → Pt) (i : Fin N) (μ : Fin 4) : fl N x (ix i μ) = x i μ := by
  rw [fl, flattenCLEquivReal_apply, ix, Equiv.symm_apply_apply]

theorem fl_symm {N : ℕ} (p : Fl N) (i : Fin N) (μ : Fin 4) : (fl N).symm p i μ = p (ix i μ) :=
  flattenCLEquivReal_symm_apply _ _ _ _ _

theorem sum_ix {N : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin (N * (3 + 1)) → M) :
    ∑ k, f k = ∑ i : Fin N, ∑ μ : Fin 4, f (ix i μ) := by
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]

theorem unflat_flat {N : ℕ} (f : NTest N) :
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (fl N)
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (fl N).symm f) = f := by
  ext x
  rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
  simp

def four (N : ℕ) : NTest N →L[ℂ] 𝓢(Fl N, ℂ) :=
  physicsFourierFlatCLM ∘L SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (fl N).symm

def fourInv (N : ℕ) : 𝓢(Fl N, ℂ) →L[ℂ] NTest N :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (fl N) ∘L OSReconstruction.physicsFourierFlatInvCLM

theorem fourInv_four {N : ℕ} (f : NTest N) : fourInv N (four N f) = f := by
  rw [fourInv, four, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    OSReconstruction.physicsFourierFlatInvCLM_left, unflat_flat]

theorem four_fourInv {N : ℕ} (φ : 𝓢(Fl N, ℂ)) : four N (fourInv N φ) = φ := by
  have h : SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (fl N).symm
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (fl N)
        (OSReconstruction.physicsFourierFlatInvCLM φ)) =
          OSReconstruction.physicsFourierFlatInvCLM φ := by
    ext x
    rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
      SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
    simp
  rw [fourInv, four, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h,
    OSReconstruction.physicsFourierFlatCLM_inv_right]

abbrev shiftBy {N : ℕ} (b : Fin N → Pt) : NTest N →L[ℂ] NTest N := SchwartzMap.compSubConstCLM ℂ b

theorem shiftBy_apply {N : ℕ} (b : Fin N → Pt) (f : NTest N) (x : Fin N → Pt) :
    shiftBy b f x = f (x - b) := rfl

theorem flat_shift {N : ℕ} (b : Fin N → Pt) (f : NTest N) :
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (fl N).symm (shiftBy b f) =
      SCV.translateSchwartz (-(fl N b))
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (fl N).symm f) := by
  ext x
  rw [SCV.translateSchwartz_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
  show f ((fl N).symm x - b) = f ((fl N).symm (x + -(fl N b)))
  rw [map_add, map_neg, ContinuousLinearEquiv.symm_apply_apply, sub_eq_add_neg]

theorem four_shift {N : ℕ} (b : Fin N → Pt) (f : NTest N) (p : Fl N) :
    four N (shiftBy b f) p =
      Complex.exp (Complex.I * ∑ i, ∑ μ, (b i μ : ℂ) * (p (ix i μ) : ℂ)) * four N f p := by
  rw [four, ContinuousLinearMap.comp_apply, flat_shift,
    OSReconstruction.section43_physicsFourierFlatCLM_translateSchwartz_apply]
  refine congrArg (Complex.exp · * _) ?_
  rw [sum_ix, ← mul_neg, ← Finset.sum_neg_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Pi.neg_apply, fl_ix]
  push_cast
  ring

def lft {m n : ℕ} (p : Fl (m + n)) : Fl m := fun k =>
  p (ix (Fin.castAdd n (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2)

def rgt {m n : ℕ} (p : Fl (m + n)) : Fl n := fun k =>
  p (ix (Fin.natAdd m (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2)

def negRev {m : ℕ} (p : Fl m) : Fl m := fun k =>
  -p (ix (Fin.rev (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2)

theorem lft_ix {m n : ℕ} (p : Fl (m + n)) (i : Fin m) (μ : Fin 4) :
    lft p (ix i μ) = p (ix (Fin.castAdd n i) μ) := by
  rw [lft, ix, Equiv.symm_apply_apply]

theorem rgt_ix {m n : ℕ} (p : Fl (m + n)) (i : Fin n) (μ : Fin 4) :
    rgt p (ix i μ) = p (ix (Fin.natAdd m i) μ) := by
  rw [rgt, ix, Equiv.symm_apply_apply]

theorem negRev_ix {m : ℕ} (p : Fl m) (i : Fin m) (μ : Fin 4) :
    negRev p (ix i μ) = -p (ix (Fin.rev i) μ) := by
  rw [negRev, ix, Equiv.symm_apply_apply]

theorem four_conjTensor {m n : ℕ} (f : NTest m) (g : NTest n) (p : Fl (m + n)) :
    four (m + n) (f.conjTensorProduct g) p =
      conj (four m f (negRev (lft p))) * four n g (rgt p) := by
  have h1 := OSReconstruction.flatten_conjTensorProduct_eq_reindex_tensor 3 m n f g
  have h2 := OSReconstruction.physicsFourierFlatCLM_reindex_tensorProduct_apply 3 m n
    (flattenSchwartzNPoint (d := 3) (SchwartzMap.borchersConj f))
    (flattenSchwartzNPoint (d := 3) g) p
  have h3 := OSReconstruction.physicsFourierFlatCLM_borchersConj_apply 3 m f
    (OSReconstruction.section43SplitLeftFlat 3 m n p)
  refine (congrArg (fun F => physicsFourierFlatCLM F p) h1).trans (h2.trans ?_)
  exact congrArg (· * _) h3

theorem exists_weight {n : ℕ} (χ : 𝓢(Pt, ℂ)) :
    ∃ w : 𝓢(Fl (n + 1), ℂ), ∀ H : Pt → ℂ,
      ∫ x, H (fun μ => x (ix 0 μ)) * w x = ∫ a, CommutingGroups.hat χ a * H a := by
  let neg : Pt ≃L[ℝ] Pt := ContinuousLinearEquiv.neg ℝ
  let hS : 𝓢(Pt, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ neg (physicsFourierFlatCLM χ)
  have hhS : ∀ a, hS a = CommutingGroups.hat χ a := fun a => by
    show physicsFourierFlatCLM χ (-a) = _
    rw [← physicsFourierFlatCLM_integral]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    show _ * χ p = χ p * _
    rw [mul_comm]
    refine congrArg (χ p * Complex.exp ·) ?_
    rw [← mul_neg, ← Finset.sum_neg_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [Pi.neg_apply]
    push_cast
    ring
  let b : ContDiffBump (0 : Fin n → Pt) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hbc : HasCompactSupport fun x => ((b.normed volume x : ℝ) : ℂ) :=
    (b.hasCompactSupport_normed (μ := volume)).comp_left Complex.ofReal_zero
  have hbs : ContDiff ℝ (⊤ : ℕ∞) fun x => ((b.normed volume x : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (b.contDiff_normed (μ := volume))
  let ρ : NTest n := hbc.toSchwartzMap hbs
  have hρ : ∫ x, ρ x = 1 := by
    show ∫ x, ((b.normed volume x : ℝ) : ℂ) = 1
    rw [integral_complex_ofReal, b.integral_normed]
    rfl
  refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (fl (n + 1)).symm (hS.prependField ρ),
    fun H => ?_⟩
  rw [show (∫ x : Fl (n + 1), H (fun μ => x (ix 0 μ)) *
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (fl (n + 1)).symm (hS.prependField ρ) x) = _
    from integral_flatten_change_of_variables (n + 1) (3 + 1) _]
  have h1 : ∀ y : Fin (n + 1) → Pt, H (fun μ => fl (n + 1) y (ix 0 μ)) *
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (fl (n + 1)).symm (hS.prependField ρ)
        (fl (n + 1) y) = (fun q : Pt × (Fin n → Pt) => (hS q.1 * H q.1) * ρ q.2)
          (MeasurableEquiv.piFinSuccAbove (fun _ => Pt) 0 y) := fun y => by
    rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
    simp only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply, fl_ix]
    rw [SchwartzMap.prependField_apply]
    show H (y 0) * (hS (y 0) * ρ fun i => y i.succ) = hS (y 0) * H (y 0) * ρ _
    have h2 : (fun i : Fin n => y i.succ) =
      (MeasurableEquiv.piFinSuccAbove (fun _ => Pt) 0 y).2 := by
      funext i
      simp [MeasurableEquiv.piFinSuccAbove]
      rfl
    rw [h2]
    ring
  refine (integral_congr_ae (Eventually.of_forall h1)).trans ?_
  rw [(volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => Pt) 0).integral_comp'
    (fun q : Pt × (Fin n → Pt) => (hS q.1 * H q.1) * ρ q.2)]
  refine (integral_prod_mul (fun a => hS a * H a) ρ).trans ?_
  rw [hρ, mul_one]
  simp only [hhS]

def dirMom {N : ℕ} (δ : Fin N → ℝ) : Fl N →L[ℝ] Pt :=
  ContinuousLinearMap.pi fun μ => ∑ i, δ i • ContinuousLinearMap.proj (R := ℝ) (ix i μ)

theorem dirMom_apply {N : ℕ} (δ : Fin N → ℝ) (p : Fl N) (μ : Fin 4) :
    dirMom δ p μ = ∑ i, δ i * p (ix i μ) := by
  simp [dirMom]

theorem temperate_dirMom {N : ℕ} (δ : Fin N → ℝ) (χ : 𝓢(Pt, ℂ)) :
    (fun p => χ (dirMom δ p)).HasTemperateGrowth :=
  χ.hasTemperateGrowth.comp (dirMom δ).hasTemperateGrowth

theorem averaged {n : ℕ} (U : NTest (n + 1) →L[ℂ] ℂ) (δ : Fin (n + 1) → ℝ) (χ : 𝓢(Pt, ℂ))
    (f : NTest (n + 1)) :
    (((2 * Real.pi) ^ 4 : ℝ) : ℂ) * U (fourInv (n + 1)
      (SchwartzMap.smulLeftCLM ℂ (fun p => χ (dirMom δ p)) (four (n + 1) f))) =
        ∫ a, CommutingGroups.hat χ a * U (shiftBy (fun i => δ i • a) f) := by
  obtain ⟨w, hw⟩ := exists_weight (n := n) χ
  let flat : NTest (n + 1) →L[ℂ] 𝓢(Fl (n + 1), ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (fl (n + 1)).symm
  let A : Fl (n + 1) →L[ℝ] Fl (n + 1) :=
    -((fl (n + 1)).toContinuousLinearMap ∘L ContinuousLinearMap.pi fun i =>
      δ i • ContinuousLinearMap.pi fun μ => ContinuousLinearMap.proj (R := ℝ) (ix 0 μ))
  let g : Fl (n + 1) → 𝓢(Fl (n + 1), ℂ) := fun x => SCV.translateSchwartz (A x) (flat f)
  have hg : ∀ x, g x = flat (shiftBy (fun i => δ i • fun μ => x (ix 0 μ)) f) := fun x =>
    (flat_shift _ f).symm
  have hgc : Continuous g :=
    (OSReconstruction.continuous_translateSchwartz_unrestricted (flat f)).comp A.continuous
  have hgb : ∀ k l : ℕ, ∃ (C : ℝ) (M : ℕ), C > 0 ∧ ∀ x : Fl (n + 1),
      SchwartzMap.seminorm ℝ k l (g x) ≤ C * (1 + ‖x‖) ^ M := fun k l => by
    obtain ⟨B, hB, hb⟩ := SCV.seminorm_translateSchwartz_le k l (flat f)
    refine ⟨B * (1 + ‖A‖) ^ k + 1, k, by positivity, fun x => ?_⟩
    have h1 : 1 + ‖A x‖ ≤ (1 + ‖A‖) * (1 + ‖x‖) := by
      nlinarith [A.le_opNorm x, norm_nonneg x, norm_nonneg A]
    calc SchwartzMap.seminorm ℝ k l (g x) ≤ B * (1 + ‖A x‖) ^ k := hb (A x)
      _ ≤ B * ((1 + ‖A‖) * (1 + ‖x‖)) ^ k := by gcongr
      _ = B * (1 + ‖A‖) ^ k * (1 + ‖x‖) ^ k := by rw [mul_pow]; ring
      _ ≤ (B * (1 + ‖A‖) ^ k + 1) * (1 + ‖x‖) ^ k := by gcongr; linarith
  have key : ∀ V : 𝓢(Fl (n + 1), ℂ) →L[ℂ] ℂ, ∀ H : Pt → ℂ,
      (∀ a, V (flat (shiftBy (fun i => δ i • a) f)) = H a) →
        ∃ Φ : 𝓢(Fl (n + 1), ℂ), (∀ ξ, Φ ξ = ∫ x, g x ξ * w x) ∧
          V Φ = ∫ a, CommutingGroups.hat χ a * H a := fun V H hH => by
    obtain ⟨Φ, h1, h2⟩ := schwartz_clm_fubini_exchange V g w hgc hgb
    refine ⟨Φ, h1, h2.trans ?_⟩
    rw [← hw]
    simp only [hg, hH]
  let unfl : 𝓢(Fl (n + 1), ℂ) →L[ℂ] NTest (n + 1) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (fl (n + 1))
  obtain ⟨Φ, hΦ, hU⟩ := key (U.comp unfl)
    (fun a => U (shiftBy (fun i => δ i • a) f)) fun a => by
      refine congrArg U ?_
      exact unflat_flat _
  have hF : physicsFourierFlatCLM Φ = (((2 * Real.pi) ^ 4 : ℝ) : ℂ) •
      SchwartzMap.smulLeftCLM ℂ (fun p => χ (dirMom δ p)) (four (n + 1) f) := by
    ext p
    let ev : 𝓢(Fl (n + 1), ℂ) →L[ℂ] ℂ := (BoundedContinuousFunction.evalCLM ℂ p).comp
      (SchwartzMap.toBoundedContinuousFunctionCLM ℂ (Fl (n + 1)) ℂ)
    obtain ⟨Φ', h1, h2⟩ := key (ev ∘L physicsFourierFlatCLM)
      (fun a => CommutingGroups.phase a (dirMom δ p) * four (n + 1) f p) fun a => by
        refine (four_shift _ f p).trans ?_
        refine congrArg (Complex.exp · * _) (congrArg _ ?_)
        simp only [dirMom_apply]
        push_cast
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun i _ => ?_
        show ((δ i * a μ : ℝ) : ℂ) * _ = _
        push_cast
        ring
    have h3 : Φ' = Φ := SchwartzMap.ext fun ξ => (h1 ξ).trans (hΦ ξ).symm
    rw [h3] at h2
    refine (show physicsFourierFlatCLM Φ p = _ from h2).trans ?_
    simp only [← mul_assoc]
    rw [integral_mul_const, CommutingGroups.inversion, smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply (temperate_dirMom δ χ), smul_mul_assoc,
      Complex.real_smul]
    rfl
  rw [← hU, ← smul_eq_mul, ← map_smul, ← map_smul, ← hF]
  refine congrArg U ?_
  rw [fourInv, ContinuousLinearMap.comp_apply, OSReconstruction.physicsFourierFlatInvCLM_left]
  rfl

end PhysProof.Gap

end

noncomputable section

open scoped SchwartzMap ComplexConjugate
open Set Filter Topology MeasureTheory

namespace PhysProof.Gap

def gapL {n : ℕ} (k : Fin n) : Fl n →L[ℝ] Pt :=
  ContinuousLinearMap.pi fun μ => ContinuousLinearMap.proj (R := ℝ) (ix k μ) -
    if h : 0 < k.1 then ContinuousLinearMap.proj (R := ℝ) (ix ⟨k.1 - 1, by omega⟩ μ) else 0

theorem gapL_apply {n : ℕ} (k : Fin n) (y : Fl n) (μ : Fin 4) :
    gapL k y μ = y (ix k μ) - if h : 0 < k.1 then y (ix ⟨k.1 - 1, by omega⟩ μ) else 0 := by
  rw [gapL, ContinuousLinearMap.pi_apply, sub_apply]
  split_ifs <;> rfl

theorem sum_gapL {n : ℕ} (y : Fl n) (μ : Fin 4) (i : Fin n) :
    ∑ k : Fin n, (if k ≤ i then gapL k y μ else 0) = y (ix i μ) := by
  let Y : ℕ → ℝ := fun j => if h : j < n then y (ix ⟨j, h⟩ μ) else 0
  let g : ℕ → ℝ := fun j => Y j - if 0 < j then Y (j - 1) else 0
  have hg : ∀ k : Fin n, gapL k y μ = g k := fun k => by
    rw [gapL_apply]
    simp only [g, Y, k.2, dite_true]
    congr 1
    split_ifs with h1 h2
    · rfl
    · omega
    · rfl
  have h1 : ∀ j, ∑ l ∈ Finset.range (j + 1), g l = Y j := fun j => by
    induction j with
    | zero => simp [g]
    | succ j ih =>
      rw [Finset.sum_range_succ, ih]
      simp [g]
  have h2 : ∑ k : Fin n, (if k ≤ i then gapL k y μ else 0) =
      ∑ l ∈ Finset.range n, if l ≤ i.1 then g l else 0 := by
    rw [Finset.sum_range]
    exact Finset.sum_congr rfl fun k _ => by rw [hg]; rfl
  rw [h2, ← Finset.sum_filter]
  have h3 : (Finset.range n).filter (fun l => l ≤ i.1) = Finset.range (i.1 + 1) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [h3, h1]
  exact dite_eq_left i.2

def tailWeight {n : ℕ} (k i : Fin n) : ℝ := if k ≤ i then 1 else 0

def gaps1 (n : ℕ) : Gaps (n * (3 + 1)) (Fin n) where
  L := gapL
  Q k := dirMom (tailWeight k)
  pair y p := by
    have h1 : ∀ k : Fin n, ∀ μ : Fin 4, gapL k y μ * dirMom (tailWeight k) p μ =
        ∑ i, (if k ≤ i then gapL k y μ else 0) * p (ix i μ) := fun k μ => by
      rw [dirMom_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [tailWeight]
      split_ifs <;> ring
    simp only [h1]
    rw [sum_ix, Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, sum_gapL]
  exists_L := by
    refine ⟨fl n fun i μ => (i.1 + 1 : ℝ) * timeVec μ, fun k => funext fun μ => ?_⟩
    rw [gapL_apply, fl_ix]
    split_ifs with h
    · rw [fl_ix]
      have : ((k.1 - 1 : ℕ) : ℝ) = k.1 - 1 := by
        rw [Nat.cast_sub h, Nat.cast_one]
      simp only [this]
      ring
    · have : k.1 = 0 := by omega
      rw [this]
      simp
  exists_Q := by
    refine ⟨fl n fun i μ => if i.1 + 1 = n then timeVec μ else 0, fun k => funext fun μ => ?_⟩
    rw [dirMom_apply]
    have hn : 0 < n := by have := k.2; omega
    rw [Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)]
    · rw [fl_ix, tailWeight, ite_eq_left, ite_eq_left, one_mul]
      · show n - 1 + 1 = n
        omega
      · show k.1 ≤ n - 1
        have := k.2
        omega
    · intro i _ hi
      rw [fl_ix, ite_eq_right, mul_zero]
      intro h
      exact hi (Fin.ext (by show i.1 = n - 1; omega))
    · intro h
      exact absurd (Finset.mem_univ _) h

def lftL (m n : ℕ) : Fl (m + n) →L[ℝ] Fl m :=
  ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (R := ℝ)
    (ix (Fin.castAdd n (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2)

def rgtL (m n : ℕ) : Fl (m + n) →L[ℝ] Fl n :=
  ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (R := ℝ)
    (ix (Fin.natAdd m (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2)

def negRevL (m : ℕ) : Fl m →L[ℝ] Fl m :=
  -ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (R := ℝ)
    (ix (Fin.rev (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2)

theorem lftL_apply {m n : ℕ} (p : Fl (m + n)) : lftL m n p = lft p := rfl
theorem rgtL_apply {m n : ℕ} (p : Fl (m + n)) : rgtL m n p = rgt p := rfl
theorem negRevL_apply {m : ℕ} (p : Fl m) : negRevL m p = negRev p := rfl

theorem negRev_negRev {m : ℕ} (p : Fl m) : negRev (negRev p) = p := by
  funext k
  obtain ⟨⟨i, μ⟩, rfl⟩ := finProdFinEquiv.surjective k
  change negRev (negRev p) (ix i μ) = p (ix i μ)
  rw [negRev_ix, negRev_ix, neg_neg, Fin.rev_rev]

def jn {m n : ℕ} (a : Fl m) (b : Fl n) : Fl (m + n) := fun k =>
  Fin.append (fun i => a (ix i (finProdFinEquiv.symm k).2))
    (fun i => b (ix i (finProdFinEquiv.symm k).2)) (finProdFinEquiv.symm k).1

theorem lft_jn {m n : ℕ} (a : Fl m) (b : Fl n) : lft (jn a b) = a := by
  funext k
  obtain ⟨⟨i, μ⟩, rfl⟩ := finProdFinEquiv.surjective k
  change lft (jn a b) (ix i μ) = a (ix i μ)
  rw [lft_ix, jn, ix, Equiv.symm_apply_apply, Fin.append_left]

theorem rgt_jn {m n : ℕ} (a : Fl m) (b : Fl n) : rgt (jn a b) = b := by
  funext k
  obtain ⟨⟨i, μ⟩, rfl⟩ := finProdFinEquiv.surjective k
  change rgt (jn a b) (ix i μ) = b (ix i μ)
  rw [rgt_ix, jn, ix, Equiv.symm_apply_apply, Fin.append_right]

theorem sum_negRev {m : ℕ} (y p : Fl m) :
    ∑ i, negRev y i * negRev p i = ∑ i, y i * p i := by
  rw [sum_ix, sum_ix, ← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun μ _ => ?_
  rw [negRev_ix, negRev_ix, Fin.revPerm_apply, Fin.rev_rev]
  ring

theorem sum_split {m n : ℕ} (y p : Fl (m + n)) :
    ∑ i, y i * p i = ∑ i, lft y i * lft p i + ∑ i, rgt y i * rgt p i := by
  rw [sum_ix, sum_ix, sum_ix, Fin.sum_univ_add]
  simp only [lft_ix, rgt_ix]

def gaps2 (m n : ℕ) : Gaps ((m + n) * (3 + 1)) (Fin m ⊕ Fin n) where
  L := Sum.elim (fun j => (gaps1 m).L j ∘L negRevL m ∘L lftL m n)
    fun k => (gaps1 n).L k ∘L rgtL m n
  Q := Sum.elim (fun j => (gaps1 m).Q j ∘L negRevL m ∘L lftL m n)
    fun k => (gaps1 n).Q k ∘L rgtL m n
  pair y p := by
    rw [sum_split, ← sum_negRev, (gaps1 m).pair, (gaps1 n).pair, Fintype.sum_sum_type]
    rfl
  exists_L := by
    obtain ⟨a, ha⟩ := (gaps1 m).exists_L
    obtain ⟨b, hb⟩ := (gaps1 n).exists_L
    refine ⟨jn (negRev a) b, fun g => ?_⟩
    rcases g with j | k
    · show (gaps1 m).L j (negRev (lft (jn (negRev a) b))) = _
      rw [lft_jn, negRev_negRev, ha]
    · show (gaps1 n).L k (rgt (jn (negRev a) b)) = _
      rw [rgt_jn, hb]
  exists_Q := by
    obtain ⟨a, ha⟩ := (gaps1 m).exists_Q
    obtain ⟨b, hb⟩ := (gaps1 n).exists_Q
    refine ⟨jn (negRev a) b, fun g => ?_⟩
    rcases g with j | k
    · show (gaps1 m).Q j (negRev (lft (jn (negRev a) b))) = _
      rw [lft_jn, negRev_negRev, ha]
    · show (gaps1 n).Q k (rgt (jn (negRev a) b)) = _
      rw [rgt_jn, hb]

theorem mem_cone2 {m n : ℕ} {y : Fl (m + n)} : y ∈ (gaps2 m n).cone ↔
    negRev (lft y) ∈ (gaps1 m).cone ∧ rgt y ∈ (gaps1 n).cone :=
  ⟨fun h => ⟨fun j => h (Sum.inl j), fun k => h (Sum.inr k)⟩, fun h g =>
    match g with
    | Sum.inl j => h.1 j
    | Sum.inr k => h.2 k⟩

theorem mem_region2 {m n : ℕ} {p : Fl (m + n)} : p ∈ (gaps2 m n).region ↔
    negRev (lft p) ∈ (gaps1 m).region ∧ rgt p ∈ (gaps1 n).region :=
  ⟨fun h => ⟨fun j => h (Sum.inl j), fun k => h (Sum.inr k)⟩, fun h g =>
    match g with
    | Sum.inl j => h.1 j
    | Sum.inr k => h.2 k⟩

theorem block_pos {n : ℕ} {y : Fl n} (hy : y ∈ (gaps1 n).cone) (i : Fin n) :
    (fun μ => y (ix i μ)) ∈ openCone := by
  obtain ⟨j, hj⟩ := i
  induction j with
  | zero =>
    have h := hy ⟨0, hj⟩
    refine (congrArg (· ∈ openCone) (funext fun μ => ?_)).mp h
    show gapL _ y μ = _
    rw [gapL_apply]
    simp
  | succ j ih =>
    have h := add_mem_openCone (hy ⟨j + 1, hj⟩) (openCone_subset (ih (by omega)))
    refine (congrArg (· ∈ openCone) (funext fun μ => ?_)).mp h
    show gapL _ y μ + _ = _
    rw [gapL_apply]
    simp

theorem block_lt {n : ℕ} {y : Fl n} (hy : y ∈ (gaps1 n).cone) {i j : Fin n} (hij : i < j) :
    (fun μ => y (ix j μ) - y (ix i μ)) ∈ openCone := by
  obtain ⟨j, hj⟩ := j
  induction j with
  | zero => exact absurd hij (Nat.not_lt_zero _)
  | succ j ih =>
    have h0 : ∀ μ, gapL ⟨j + 1, hj⟩ y μ = y (ix ⟨j + 1, hj⟩ μ) - y (ix ⟨j, by omega⟩ μ) :=
      fun μ => by rw [gapL_apply]; simp
    rcases Nat.lt_succ_iff_lt_or_eq.mp (show i.1 < j + 1 from hij) with h1 | h1
    · have h := add_mem_openCone (hy ⟨j + 1, hj⟩) (openCone_subset (ih (by omega) h1))
      refine (congrArg (· ∈ openCone) (funext fun μ => ?_)).mp h
      show gapL _ y μ + _ = _
      rw [h0]
      ring
    · obtain ⟨i, hi⟩ := i
      change i = j at h1
      subst h1
      exact (congrArg (· ∈ openCone) (funext fun μ => h0 μ)).mp (hy ⟨i + 1, hj⟩)

theorem cone2_ordered {m n : ℕ} {y : Fl (m + n)} (hy : y ∈ (gaps2 m n).cone)
    {i j : Fin (m + n)} (hij : i < j) :
    (fun μ => y (ix j μ) - y (ix i μ)) ∈ openCone := by
  obtain ⟨h1, h2⟩ := mem_cone2.mp hy
  induction i using Fin.addCases with
  | left i =>
    have hl : ∀ (i : Fin m) μ, y (ix (Fin.castAdd n i) μ) =
        -negRev (lft y) (ix (Fin.rev i) μ) := fun i μ => by
      rw [negRev_ix, neg_neg, Fin.rev_rev, lft_ix]
    induction j using Fin.addCases with
    | left j =>
      have h3 := block_lt h1 (Fin.rev_lt_rev.mpr (show i < j from hij))
      refine (congrArg (· ∈ openCone) (funext fun μ => ?_)).mp h3
      rw [hl, hl]
      ring
    | right j =>
      have h3 := add_mem_openCone (block_pos h1 (Fin.rev i)) (openCone_subset (block_pos h2 j))
      refine (congrArg (· ∈ openCone) (funext fun μ => ?_)).mp h3
      show negRev (lft y) _ + rgt y _ = _
      rw [hl, rgt_ix]
      ring
  | right i =>
    induction j using Fin.addCases with
    | left j =>
      exact absurd hij (by simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd]; omega)
    | right j =>
      have h3 := block_lt h2 (show i < j by
        simpa only [Fin.lt_def, Fin.val_natAdd, Nat.add_lt_add_iff_left] using hij)
      refine (congrArg (· ∈ openCone) (funext fun μ => ?_)).mp h3
      rw [rgt_ix, rgt_ix]

end PhysProof.Gap

end

noncomputable section

open scoped SchwartzMap ComplexConjugate
open Set Filter Topology MeasureTheory

namespace PhysProof.Gap

open PhysProof.GNS (NTest WightmanData Word revWord act)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem W_translate (D : WightmanData ι) {N : ℕ} (γ : Fin N → ι) (a : Pt) (f : NTest N) :
    D.W N γ (shiftBy (fun _ => a) f) = D.W N γ f := by
  rw [D.covariant N γ (GNS.shift a) f]
  have h : ∀ β : Fin N → ι, (∏ i, D.spin (GNS.shift a).2 (γ i) (β i)) = if γ = β then 1 else 0 :=
    fun β => D.spinWord_one γ β
  simp only [h, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact (congrArg _ (WightmanData.act_translation a f)).symm

theorem integral_right {D : WightmanData ι} (hS : D.Spectral) {j k : ℕ} (γ : Fin (j + k) → ι)
    (f : NTest j) (h : NTest k) (χ : 𝓢(Pt, ℂ)) (hχ : ∀ p ∈ forwardLightCone, χ p = 0) :
    ∫ a, CommutingGroups.hat χ a * D.W (j + k) γ
      (shiftBy (fun i => (if j ≤ i.1 then (1 : ℝ) else 0) • a) (f.conjTensorProduct h)) = 0 := by
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun a => ?_))
    (hS ⟨j, revWord fun i => γ (Fin.castAdd k i)⟩ ⟨k, fun i => γ (Fin.natAdd j i)⟩ f h χ hχ)
  refine congrArg (CommutingGroups.hat χ a * ·) ?_
  have hγ : Fin.append (revWord (revWord fun i => γ (Fin.castAdd k i)))
      (fun i => γ (Fin.natAdd j i)) = γ := by
    funext i
    induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      simp only [revWord, Fin.rev_rev]
    | right i => rw [Fin.append_right]
  show _ = D.W (j + k) (Fin.append (revWord (revWord fun i => γ (Fin.castAdd k i)))
      (fun i => γ (Fin.natAdd j i))) (f.conjTensorProduct (act (a, 1) k h))
  rw [hγ, show act (a, 1) k h = shiftBy (fun _ => a) h from WightmanData.act_translation a h]
  refine congrArg _ (SchwartzMap.ext fun x => ?_)
  rw [shiftBy_apply, SchwartzMap.conjTensorProduct_apply, SchwartzMap.conjTensorProduct_apply,
    shiftBy_apply]
  congr 3
  · funext i
    show x _ - (if j ≤ (Fin.rev i).1 then (1 : ℝ) else 0) • a = _
    rw [ite_eq_right (by have := (Fin.rev i).2; omega), zero_smul, sub_zero]
    rfl
  · funext i
    show x _ - (if j ≤ (Fin.natAdd j i).1 then (1 : ℝ) else 0) • a = x _ - a
    rw [ite_eq_left (by simp), one_smul]

theorem integral_left {D : WightmanData ι} (hS : D.Spectral) {j k : ℕ} (γ : Fin (j + k) → ι)
    (f : NTest j) (h : NTest k) (χ : 𝓢(Pt, ℂ)) (hχ : ∀ p ∈ forwardLightCone, χ p = 0) :
    ∫ a, CommutingGroups.hat χ a * D.W (j + k) γ
      (shiftBy (fun i => (if i.1 < j then (-1 : ℝ) else 0) • a) (f.conjTensorProduct h)) = 0 := by
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun a => ?_))
    (integral_right hS γ f h χ hχ)
  refine congrArg (CommutingGroups.hat χ a * ·) ?_
  refine Eq.trans ?_ (W_translate D γ (-a) _)
  refine congrArg _ (SchwartzMap.ext fun x => ?_)
  simp only [shiftBy_apply]
  refine congrArg _ (funext fun i => ?_)
  show x i - (if i.1 < j then (-1 : ℝ) else 0) • a =
    x i - -a - (if j ≤ i.1 then (1 : ℝ) else 0) • a
  split_ifs with h1 h2 h2
  · omega
  · simp
  · simp
  · omega

theorem eq_zero_of_tensor {j k : ℕ} (T : NTest (j + k) →L[ℂ] ℂ)
    (hT : ∀ (f : NTest j) (h : NTest k), T (f.conjTensorProduct h) = 0) : T = 0 := by
  refine GNS.functional_eq_zero (j + k) T fun fs => ?_
  have h := hT (SchwartzMap.borchersConj (SchwartzMap.productTensor fun i => fs (Fin.castAdd k i)))
    (SchwartzMap.productTensor fun i => fs (Fin.natAdd j i))
  rw [← h]
  refine congrArg T (SchwartzMap.ext fun x => ?_)
  rw [SchwartzMap.conjTensorProduct, SchwartzMap.borchersConj_borchersConj,
    SchwartzMap.tensorProduct_apply, SchwartzMap.productTensor_apply,
    SchwartzMap.productTensor_apply, SchwartzMap.productTensor_apply, Fin.prod_univ_add]
  rfl

theorem momentum_multiplier {j k : ℕ} (hN : 0 < j + k) (U : NTest (j + k) →L[ℂ] ℂ)
    (δ : Fin (j + k) → ℝ) (χ : 𝓢(Pt, ℂ))
    (h : ∀ (f : NTest j) (h : NTest k), ∫ a, CommutingGroups.hat χ a *
      U (shiftBy (fun i => δ i • a) (f.conjTensorProduct h)) = 0) (φ : 𝓢(Fl (j + k), ℂ)) :
    U (fourInv (j + k) (SchwartzMap.smulLeftCLM ℂ (fun p => χ (dirMom δ p)) φ)) = 0 := by
  have haver : ∀ {N : ℕ} (_ : 0 < N) (U : NTest N →L[ℂ] ℂ) (δ : Fin N → ℝ) (f : NTest N),
      (((2 * Real.pi) ^ 4 : ℝ) : ℂ) * U (fourInv N
        (SchwartzMap.smulLeftCLM ℂ (fun p => χ (dirMom δ p)) (four N f))) =
          ∫ a, CommutingGroups.hat χ a * U (shiftBy (fun i => δ i • a) f) := by
    intro N hN U δ f
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    exact averaged U δ χ f
  have h1 := eq_zero_of_tensor (U ∘L fourInv (j + k) ∘L
    SchwartzMap.smulLeftCLM ℂ (fun p => χ (dirMom δ p)) ∘L four (j + k)) fun f g => by
      have h2 := (haver hN U δ (f.conjTensorProduct g)).trans (h f g)
      refine (mul_eq_zero.mp h2).resolve_left ?_
      exact Complex.ofReal_ne_zero.mpr (pow_ne_zero 4 Real.two_pi_pos.ne')
  have h2 := congrArg (fun S : NTest (j + k) →L[ℂ] ℂ => S (fourInv (j + k) φ)) h1
  change U (fourInv (j + k) (SchwartzMap.smulLeftCLM ℂ _ (four (j + k) (fourInv (j + k) φ)))) = 0
    at h2
  rwa [four_fourInv] at h2

theorem vanishing_of_multiplier {N : ℕ} (T : 𝓢(Fl N, ℂ) →L[ℂ] ℂ) (δ : Fin N → ℝ)
    (h : ∀ χ : 𝓢(Pt, ℂ), (∀ p ∈ forwardLightCone, χ p = 0) → ∀ φ,
      T (SchwartzMap.smulLeftCLM ℂ (fun p => χ (dirMom δ p)) φ) = 0) :
    Distribution.IsVanishingOn T (dirMom δ ⁻¹' forwardLightCone)ᶜ := by
  refine OSReconstruction.osiiSchwartzDistribution_isVanishingOn_of_compact T fun φ hc hφ => ?_
  have hK : IsCompact (dirMom δ '' tsupport φ) := hc.isCompact.image (dirMom δ).continuous
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball 0
  obtain ⟨χ, _, h2, h3⟩ := SCV.exists_finite_schwartz_partitionOfUnity_on_compact (α := Unit) hK
    (U := fun _ => forwardLightConeᶜ ∩ Metric.ball 0 R)
    (fun _ => isClosed_closedCone.isOpen_compl.inter Metric.isOpen_ball)
    (fun _ => ⟨0, R, fun x hx => Metric.ball_subset_closedBall hx.2⟩) (fun p hp =>
      mem_iUnion.mpr ⟨(), by
        obtain ⟨q, hq, rfl⟩ := hp
        exact hφ hq, hR hp⟩)
  have h4 := h (χ ()) (fun p hp => by
    by_contra h0
    exact (h2 () (subset_tsupport _ h0)).1 hp) φ
  rw [← h4]
  refine congrArg T (SchwartzMap.ext fun p => ?_)
  rw [SchwartzMap.smulLeftCLM_apply_apply (temperate_dirMom δ _)]
  by_cases hp : p ∈ tsupport φ
  · have h5 := h3 _ (mem_image_of_mem (dirMom δ) hp)
    rw [Finset.univ_unique, Finset.sum_singleton] at h5
    rw [show χ () (dirMom δ p) = 1 from h5, one_smul]
  · rw [image_eq_zero_of_notMem_tsupport hp, smul_zero]

theorem region_of_spectral {D : WightmanData ι} (hS : D.Spectral) {m n : ℕ}
    (γ : Fin (m + n) → ι) (φ : 𝓢(Fl (m + n), ℂ)) (hφ : ∀ p ∈ (gaps2 m n).region, φ p = 0) :
    D.W (m + n) γ (fourInv (m + n) φ) = 0 := by
  have hcast : ∀ (N : ℕ) (γ : Fin N → ι) (j : ℕ) (_ : 0 < N) (_ : j ≤ N) (δ : Fin N → ℝ),
      ((∀ i, δ i = if j ≤ i.1 then 1 else 0) ∨ (∀ i, δ i = if i.1 < j then -1 else 0)) →
        Distribution.IsVanishingOn (D.W N γ ∘L fourInv N) (dirMom δ ⁻¹' forwardLightCone)ᶜ := by
    intro N γ j hN hj δ hδ
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    refine vanishing_of_multiplier _ δ fun χ hχ φ => ?_
    refine momentum_multiplier hN (D.W (j + k) γ) δ χ (fun f h => ?_) φ
    rcases hδ with hδ | hδ
    · simp only [hδ]
      exact integral_right hS γ f h χ hχ
    · simp only [hδ]
      exact integral_left hS γ f h χ hχ
  refine (gaps2 m n).eq_zero_of_vanishing (D.W (m + n) γ ∘L fourInv (m + n)) (fun g => ?_) φ hφ
  rcases g with j | k
  · have h := hcast (m + n) γ (m - j.1) (by have := j.2; omega) (by omega)
      (fun i => if i.1 < m - j.1 then -1 else 0) (Or.inr fun _ => rfl)
    refine (congrArg (fun Q : Fl (m + n) →L[ℝ] Pt => Distribution.IsVanishingOn
      (D.W (m + n) γ ∘L fourInv (m + n)) (Q ⁻¹' forwardLightCone)ᶜ) ?_).mp h
    refine ContinuousLinearMap.ext fun p => funext fun μ => ?_
    show _ = dirMom (tailWeight j) (negRev (lft p)) μ
    rw [dirMom_apply, dirMom_apply, Fin.sum_univ_add, ← Equiv.sum_comp Fin.revPerm]
    simp only [negRev_ix, lft_ix, Fin.revPerm_apply, Fin.val_castAdd, Fin.val_natAdd]
    rw [Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin n))), add_zero]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [tailWeight]
      have h1 : (Fin.rev i).1 < m - j.1 ↔ j ≤ i := by
        rw [Fin.val_rev, Fin.le_def]
        have := i.2
        omega
      simp only [h1]
      split_ifs <;> ring
    · intro i _
      rw [ite_eq_right (by omega), zero_mul]
  · have h := hcast (m + n) γ (m + k.1) (by have := k.2; omega) (by have := k.2; omega)
      (fun i => if m + k.1 ≤ i.1 then 1 else 0) (Or.inl fun _ => rfl)
    refine (congrArg (fun Q : Fl (m + n) →L[ℝ] Pt => Distribution.IsVanishingOn
      (D.W (m + n) γ ∘L fourInv (m + n)) (Q ⁻¹' forwardLightCone)ᶜ) ?_).mp h
    refine ContinuousLinearMap.ext fun p => funext fun μ => ?_
    show _ = dirMom (tailWeight k) (rgt p) μ
    rw [dirMom_apply, dirMom_apply, Fin.sum_univ_add]
    simp only [rgt_ix, Fin.val_castAdd, Fin.val_natAdd]
    rw [Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin m))), zero_add]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [tailWeight]
      have h1 : m + k.1 ≤ m + i.1 ↔ k ≤ i := by rw [Fin.le_def]; omega
      simp only [h1]
    · intro i _
      rw [ite_eq_right (by have := i.2; omega), zero_mul]

end PhysProof.Gap

end

noncomputable section

open scoped PhysProof.GNS.PosForm

open scoped SchwartzMap ComplexConjugate InnerProductSpace
open Set Filter Topology MeasureTheory

namespace PhysProof.Gap

open PhysProof.GNS (NTest WightmanData Word revWord)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev CPt : Type := Fin 4 → ℂ

def orderedCone (n : ℕ) : Set (Fin n → Pt) :=
  {y | ∀ i j, i < j → (fun μ => y j μ - y i μ) ∈ openCone}

def cplx {n : ℕ} (x y : Fin n → Pt) : Fin n → CPt :=
  fun i μ => (x i μ : ℂ) + (y i μ : ℂ) * Complex.I

structure Continuation (D : WightmanData ι)
    (F : (n : ℕ) → (Fin n → ι) → (Fin n → CPt) → ℂ) : Prop where
  holomorphic : ∀ n α, DifferentiableOn ℂ (F n α) (OSSchwartz.orderedTube n)
  growth : ∀ n α (K : Set (Fin n → Pt)), IsCompact K → K ⊆ orderedCone n →
    ∃ (C : ℝ) (M : ℕ), ∀ x, ∀ y ∈ K, ‖F n α (cplx x y)‖ ≤ C * (1 + ‖x‖) ^ M
  boundary : ∀ n α, ∀ η ∈ orderedCone n, ∀ f : NTest n,
    Tendsto (fun ε : ℝ => ∫ x : Fin n → Pt, F n α (cplx x (ε • η)) * f x) (𝓝[>] 0)
      (𝓝 (D.W n α f))

theorem continuous_cplx {n : ℕ} (y : Fin n → Pt) : Continuous fun x => cplx x y := by
  unfold cplx
  fun_prop

theorem cplx_mem {n : ℕ} (x : Fin n → Pt) {y : Fin n → Pt} (hy : y ∈ orderedCone n) :
    cplx x y ∈ OSSchwartz.orderedTube n := by
  intro i j hij
  have h : ∀ μ, (cplx x y j μ - cplx x y i μ).im = y j μ - y i μ := fun μ => by simp [cplx]
  have h1 := hy i j hij
  simp only [h]
  exact h1

abbrev psi {N : ℕ} {G : Type} [Fintype G] (A : Gaps N G) (z : Fin N → ℂ) :
    𝓢(Fin N → ℝ, ℂ) :=
  multiDimPsiZExt A.cone A.isOpen_cone A.convex_cone A.isCone_cone A.isSalient_cone z

theorem psi_apply {N : ℕ} {G : Type} [Fintype G] (A : Gaps N G) {z : Fin N → ℂ}
    (hz : z ∈ SCV.TubeDomain A.cone) {p : Fin N → ℝ} (hp : p ∈ A.region) :
    psi A z p = Complex.exp (Complex.I * ∑ i, z i * (p i : ℂ)) :=
  multiDimPsiZExt_apply_of_mem_dualCone _ _ _ _ _ z hz (A.region_subset_dual hp)

abbrev flC (n : ℕ) : (Fin n → CPt) ≃L[ℂ] (Fin (n * (3 + 1)) → ℂ) := flattenCLEquiv n (3 + 1)

theorem flC_ix {n : ℕ} (z : Fin n → CPt) (i : Fin n) (μ : Fin 4) :
    flC n z (ix i μ) = z i μ := by
  rw [flC, flattenCLEquiv_apply, ix, Equiv.symm_apply_apply]

def tube (n : ℕ) : Set (Fin n → CPt) := {z | flC n z ∈ SCV.TubeDomain (gaps1 n).cone}

theorem mem_tube {n : ℕ} {z : Fin n → CPt} :
    z ∈ tube n ↔ fl n (fun i μ => (z i μ).im) ∈ (gaps1 n).cone := Iff.rfl

theorem isOpen_tube (n : ℕ) : IsOpen (tube n) :=
  (SCV.tubeDomain_isOpen (gaps1 n).isOpen_cone).preimage (flC n).continuous

theorem convex_tube (n : ℕ) : Convex ℝ (tube n) := by
  let A : (Fin n → CPt) →ₗ[ℝ] Fl n :=
    { toFun := fun z => fl n fun i μ => (z i μ).im
      map_add' := fun z w => by rw [← map_add]; rfl
      map_smul' := fun c z => by
        rw [RingHom.id_apply, ← map_smul]
        refine congrArg _ (funext fun i => funext fun μ => ?_)
        exact Complex.smul_im c (z i μ) }
  exact (gaps1 n).convex_cone.linear_preimage A

namespace Vectors

variable (D : WightmanData ι)

def vecL (s : Word ι) : NTest s.1 →L[ℂ] D.Space := ⟨D.vecSingle s, D.continuous_vecSingle s⟩

def vecF {n : ℕ} (α : Fin n → ι) : 𝓢(Fl n, ℂ) →L[ℂ] D.Space := vecL D ⟨n, α⟩ ∘L fourInv n

def tens {m n : ℕ} (φ : 𝓢(Fl m, ℂ)) (ψ : 𝓢(Fl n, ℂ)) : 𝓢(Fl (m + n), ℂ) :=
  four (m + n) ((fourInv m φ).conjTensorProduct (fourInv n ψ))

theorem tens_apply {m n : ℕ} (φ : 𝓢(Fl m, ℂ)) (ψ : 𝓢(Fl n, ℂ)) (p : Fl (m + n)) :
    tens φ ψ p = conj (φ (negRev (lft p))) * ψ (rgt p) := by
  rw [tens, four_conjTensor, four_fourInv, four_fourInv]

theorem inner_vecF {m n : ℕ} (α : Fin m → ι) (β : Fin n → ι) (φ : 𝓢(Fl m, ℂ)) (ψ : 𝓢(Fl n, ℂ)) :
    ⟪vecF D α φ, vecF D β ψ⟫_ℂ =
      D.W (m + n) (Fin.append (revWord α) β) (fourInv (m + n) (tens φ ψ)) := by
  rw [tens, fourInv_four]
  exact D.inner_vecSingle ⟨m, α⟩ ⟨n, β⟩ (fourInv m φ) (fourInv n ψ)

variable {D}

theorem vecF_eq_zero (hS : D.Spectral) {n : ℕ} (α : Fin n → ι) {φ : 𝓢(Fl n, ℂ)}
    (hφ : ∀ p ∈ (gaps1 n).region, φ p = 0) : vecF D α φ = 0 := by
  refine inner_self_eq_zero (𝕜 := ℂ).mp ?_
  rw [inner_vecF]
  refine region_of_spectral hS _ _ fun p hp => ?_
  rw [tens_apply, hφ _ (mem_region2.mp hp).2, mul_zero]

theorem vecF_congr (hS : D.Spectral) {n : ℕ} (α : Fin n → ι) {φ ψ : 𝓢(Fl n, ℂ)}
    (h : ∀ p ∈ (gaps1 n).region, φ p = ψ p) : vecF D α φ = vecF D α ψ := by
  rw [← sub_eq_zero, ← map_sub]
  exact vecF_eq_zero hS α fun p hp => by rw [sub_apply, h p hp, sub_self]

variable (D)

def ev {n : ℕ} (α : Fin n → ι) (z : Fin n → CPt) : D.Space := vecF D α (psi (gaps1 n) (flC n z))

theorem continuousOn_ev {n : ℕ} (α : Fin n → ι) : ContinuousOn (ev D α) (tube n) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (vecF D α).continuous.comp (continuous_multiDimPsiZExt_comp_of_mem_tube _ _ _ _ _
    (fun z : tube n => flC n z.1) ((flC n).continuous.comp continuous_subtypeVal) fun z => z.2)

variable {D}

theorem supported (hS : D.Spectral) {n : ℕ} (α : Fin n → ι) (χ : D.Space) :
    HasFourierSupportInDualCone (gaps1 n).cone (innerSL ℂ χ ∘L vecF D α) := by
  intro φ hφ
  show ⟪χ, vecF D α φ⟫_ℂ = 0
  rw [vecF_eq_zero hS α fun p hp => by
    by_contra h
    exact hφ p h ((gaps1 n).region_subset_dual hp), inner_zero_right]

theorem inner_ev_eq {n : ℕ} (α : Fin n → ι) (χ : D.Space) (z : Fin n → CPt) :
    ⟪χ, ev D α z⟫_ℂ = fourierLaplaceExtMultiDim (gaps1 n).cone (gaps1 n).isOpen_cone
      (gaps1 n).convex_cone (gaps1 n).isCone_cone (gaps1 n).isSalient_cone
        (innerSL ℂ χ ∘L vecF D α) (flC n z) := by
  rw [fourierLaplaceExtMultiDim_eq_ext]
  rfl

theorem differentiableOn_inner_ev (hS : D.Spectral) {n : ℕ} (α : Fin n → ι) (χ : D.Space) :
    DifferentiableOn ℂ (fun z => ⟪χ, ev D α z⟫_ℂ) (tube n) := by
  simp only [inner_ev_eq]
  exact (fourierLaplaceExtMultiDim_holomorphic _ _ _ _ _ _ (supported hS α χ)).comp
    (flC n).differentiableOn fun z hz => hz

theorem inner_eq_zero_of_tube (hS : D.Spectral) {n : ℕ} (α : Fin n → ι) (χ : D.Space)
    (h : ∀ z ∈ tube n, ⟪χ, ev D α z⟫_ℂ = 0) (f : NTest n) : ⟪χ, D.vecSingle ⟨n, α⟩ f⟫_ℂ = 0 := by
  obtain ⟨η, hη⟩ := (gaps1 n).nonempty_cone
  have h1 := fourierLaplaceExtMultiDim_boundaryValue _ (gaps1 n).isOpen_cone
    (gaps1 n).convex_cone (gaps1 n).isCone_cone (gaps1 n).isSalient_cone
      (gaps1 n).nonempty_cone _ (supported hS α χ) η hη
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (fl n).symm f)
  have h2 : Tendsto (fun _ : ℝ => (0 : ℂ)) (𝓝[>] 0) (𝓝 ⟪χ, vecF D α (four n f)⟫_ℂ) := by
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
    have h3 := h ((flC n).symm fun i => (x i : ℂ) + (ε : ℂ) * (η i : ℂ) * Complex.I) (by
      show flC n ((flC n).symm _) ∈ SCV.TubeDomain (gaps1 n).cone
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact realPlusIEpsEta_mem_tubeDomain _ (gaps1 n).isCone_cone x η hη ε hε)
    rw [inner_ev_eq, ContinuousLinearEquiv.apply_symm_apply] at h3
    exact mul_eq_zero_of_left h3 _
  have h4 := tendsto_nhds_unique tendsto_const_nhds h2
  rw [vecF, ContinuousLinearMap.comp_apply, fourInv_four] at h4
  exact h4.symm

theorem rep_ev (hS : D.Spectral) {n : ℕ} (α : Fin n → ι) (a : Pt) {z : Fin n → CPt}
    (hz : z ∈ tube n) :
    D.rep (GNS.shift a) (ev D α z) = ev D α (fun i μ => z i μ + a μ) := by
  have h1 : ∀ f : NTest n, D.rep (GNS.shift a) (vecL D ⟨n, α⟩ f) =
      vecL D ⟨n, α⟩ (shiftBy (fun _ => a) f) := fun f => by
    refine (D.rep_vec _ _).trans ((congrArg D.posForm.vec (D.actB_translation a ⟨n, α⟩ f)).trans ?_)
    rw [WightmanData.act_translation]
    rfl
  have hz' : (fun i μ => z i μ + (a μ : ℂ)) ∈ tube n := by
    rw [mem_tube] at hz ⊢
    simpa using hz
  have h2 : ∀ f : NTest n, vecL D ⟨n, α⟩ f = vecF D α (four n f) := fun f => by
    rw [vecF, ContinuousLinearMap.comp_apply, fourInv_four]
  refine (h1 (fourInv n (psi (gaps1 n) (flC n z)))).trans ((h2 _).trans ?_)
  refine vecF_congr hS α fun p hp => ?_
  rw [four_shift, four_fourInv, psi_apply _ hz hp, psi_apply _ hz' hp, ← Complex.exp_add]
  refine congrArg Complex.exp ?_
  rw [← mul_add]
  refine congrArg _ ?_
  rw [sum_ix, sum_ix, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [flC_ix, flC_ix]
  ring

def join {m n : ℕ} (w : Fin m → CPt) (z : Fin n → CPt) : Fin (m + n) → CPt :=
  Fin.append (fun i μ => conj (w (Fin.rev i) μ)) z

theorem integrable_poly {n : ℕ} (G : (Fin n → Pt) → ℂ) (hG : Continuous G) (C : ℝ) (M : ℕ)
    (h : ∀ x, ‖G x‖ ≤ C * (1 + ‖x‖) ^ M) (f : NTest n) : Integrable fun x => G x * f x := by
  have : (volume : Measure (Fin n → Pt)).IsAddHaarMeasure :=
    Measure.instIsAddHaarMeasureForallVolumeOfMeasurableAddOfSigmaFinite
  have h1 : Integrable fun x : Fin n → Pt => |C| * 2 ^ (M - 1) * (‖f x‖ + ‖x‖ ^ M * ‖f x‖) :=
    (f.integrable.norm.add (f.integrable_pow_mul volume M)).const_mul _
  refine h1.mono' (hG.mul f.continuous).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [norm_mul]
  have h2 := add_pow_le zero_le_one (norm_nonneg x) M
  rw [one_pow] at h2
  calc ‖G x‖ * ‖f x‖ ≤ (|C| * (2 ^ (M - 1) * (1 + ‖x‖ ^ M))) * ‖f x‖ := by
        gcongr
        refine (h x).trans ?_
        exact mul_le_mul (le_abs_self C) h2 (by positivity) (abs_nonneg C)
    _ = _ := by ring

theorem inner_ev (hS : D.Spectral) {F : (n : ℕ) → (Fin n → ι) → (Fin n → CPt) → ℂ}
    (hF : Continuation D F) {m n : ℕ} (α : Fin m → ι) (β : Fin n → ι) {w : Fin m → CPt}
    {z : Fin n → CPt} (hw : w ∈ tube m) (hz : z ∈ tube n) :
    ⟪ev D α w, ev D β z⟫_ℂ = F (m + n) (Fin.append (revWord α) β) (join w z) := by
  set γ := Fin.append (revWord α) β with hγ
  let A := gaps2 m n
  let C : Set (Fin (m + n) → Pt) := fl (m + n) ⁻¹' A.cone
  have himg : flattenCLEquivReal (m + n) (3 + 1) '' C = A.cone :=
    image_preimage_eq _ (fl (m + n)).surjective
  have hCo : C ⊆ orderedCone (m + n) := fun y hy i j hij => by
    have h := cone2_ordered hy hij
    simpa only [fl_ix] using h
  have hsub : TubeDomainSetPi C ⊆ OSSchwartz.orderedTube (m + n) := fun ζ hζ => by
    have h := cplx_mem (fun i μ => (ζ i μ).re) (hCo hζ)
    have h1 : cplx (fun i μ => (ζ i μ).re) (fun i μ => (ζ i μ).im) = ζ :=
      funext fun i => funext fun μ => Complex.re_add_im _
    rwa [h1] at h
  have hcone : ∀ y ∈ C, ∀ ε : ℝ, 0 < ε → ε • y ∈ C := fun y hy ε hε => by
    show fl (m + n) (ε • y) ∈ A.cone
    rw [map_smul]
    exact A.isCone_cone _ hy ε hε
  let T : 𝓢(Fl (m + n), ℂ) →L[ℂ] ℂ := D.W (m + n) γ ∘L fourInv (m + n)
  have hT : HasFourierSupportInDualCone (flattenCLEquivReal (m + n) (3 + 1) '' C) T := by
    rw [himg]
    intro φ hφ
    exact region_of_spectral hS γ φ fun p hp => by
      by_contra h
      exact hφ p h (A.region_subset_dual hp)
  have hne : C.Nonempty := by
    obtain ⟨y, hy⟩ := A.nonempty_cone
    exact ⟨(fl (m + n)).symm y, by
      show fl (m + n) _ ∈ A.cone
      rwa [ContinuousLinearEquiv.apply_symm_apply]⟩
  have key := fourierLaplace_representation_of_supported_boundary_pi (n := m + n) (d := 3) C hne
    (himg.symm ▸ A.isOpen_cone) (himg.symm ▸ A.convex_cone) (himg.symm ▸ A.isCone_cone)
    (himg.symm ▸ A.isSalient_cone) (F (m + n) γ) ((hF.holomorphic _ _).mono hsub)
    (fun y hy f => by
      obtain ⟨B, M, hB⟩ := hF.growth (m + n) γ {y} isCompact_singleton
        (singleton_subset_iff.mpr (hCo hy))
      refine integrable_poly _ ?_ B M (fun x => hB x y rfl) f
      exact (hF.holomorphic _ _).continuousOn.comp_continuous (continuous_cplx y)
        fun x => cplx_mem x (hCo hy))
    (D.W (m + n) γ) (fun η hη f => by
      refine (hF.boundary (m + n) γ η (hCo hη) f).congr fun ε => ?_
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      refine congrArg (F (m + n) γ · * f x) (funext fun i => funext fun μ => ?_)
      show (x i μ : ℂ) + ((ε * η i μ : ℝ) : ℂ) * Complex.I = _
      push_cast
      rfl)
    T hT (fun f => by
      show _ = D.W (m + n) γ (fourInv (m + n) (physicsFourierFlatCLM f))
      rw [fourInv, ContinuousLinearMap.comp_apply, OSReconstruction.physicsFourierFlatInvCLM_left])
  have hjim : (fl (m + n) fun i μ => (join w z i μ).im) ∈ A.cone := by
    refine mem_cone2.mpr ⟨?_, ?_⟩
    · refine (congrArg (· ∈ (gaps1 m).cone) (funext fun k => ?_)).mp (mem_tube.mp hw)
      obtain ⟨⟨i, μ⟩, rfl⟩ := finProdFinEquiv.surjective k
      change fl m _ (ix i μ) = negRev (lft _) (ix i μ)
      rw [negRev_ix, lft_ix, fl_ix, fl_ix, join, Fin.append_left, Fin.rev_rev, Complex.conj_im,
        neg_neg]
    · refine (congrArg (· ∈ (gaps1 n).cone) (funext fun k => ?_)).mp (mem_tube.mp hz)
      obtain ⟨⟨i, μ⟩, rfl⟩ := finProdFinEquiv.surjective k
      change fl n _ (ix i μ) = rgt _ (ix i μ)
      rw [rgt_ix, fl_ix, fl_ix, join, Fin.append_right]
  have hj : join w z ∈ TubeDomainSetPi C := hjim
  rw [key _ hj, fourierLaplaceExtMultiDim_eq_ext, ev, ev, inner_vecF, ← hγ]
  refine sub_eq_zero.mp ?_
  show D.W (m + n) γ (fourInv (m + n) _) - D.W (m + n) γ (fourInv (m + n) _) = 0
  rw [← map_sub, ← map_sub]
  refine region_of_spectral hS γ _ fun p hp => ?_
  obtain ⟨hp1, hp2⟩ := mem_region2.mp hp
  rw [sub_apply, tens_apply, psi_apply _ hw hp1, psi_apply _ hz hp2,
    multiDimPsiZExt_apply_of_mem_dualCone _ _ _ _ _ _
      (flattenCLEquiv_mem_tubeDomain_image hj) (himg.symm ▸ A.region_subset_dual hp),
    ← Complex.exp_conj, ← Complex.exp_add, sub_eq_zero]
  refine congrArg Complex.exp ?_
  rw [map_mul, Complex.conj_I, map_sum, sum_ix, sum_ix, sum_ix, Fin.sum_univ_add, mul_add Complex.I]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [neg_mul, ← mul_neg, ← Finset.sum_neg_distrib, ← Equiv.sum_comp Fin.revPerm]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [negRev_ix, lft_ix, Fin.revPerm_apply, Fin.rev_rev, flC_ix]
    change _ = flC (m + n) (join w z) (ix _ μ) * _
    rw [flC_ix, join, Fin.append_left, map_mul, Complex.conj_ofReal]
    push_cast
    ring
  · refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun μ _ => ?_)
    change _ = flC (m + n) (join w z) (ix _ μ) * _
    rw [rgt_ix, flC_ix, flC_ix, join, Fin.append_right]

end Vectors

end PhysProof.Gap

end

noncomputable section

open scoped PhysProof.GNS.PosForm

open scoped SchwartzMap ComplexConjugate InnerProductSpace
open Set Filter Topology MeasureTheory

namespace PhysProof.Gap

open PhysProof.GNS (NTest WightmanData Word revWord)

theorem eq_zero_of_real_boundary {h : ℂ → ℂ} (hd : DifferentiableOn ℂ h {ζ | 0 < ζ.im})
    (hc : ContinuousOn h {ζ | 0 ≤ ζ.im}) (h0 : ∀ a : ℝ, h a = 0) :
    ∀ ζ : ℂ, 0 < ζ.im → h ζ = 0 := by
  have hreal : ∀ x : ℝ, (x : ℂ) ∈ {ζ : ℂ | 0 ≤ ζ.im} := fun x => (Complex.ofReal_im x).ge
  obtain ⟨U, G, hU, hUc, -, -, hG, hp, hm, hball⟩ := edge_of_the_wedge_1d (-1) 1 (by norm_num) h
    (fun _ => 0) hd (differentiableOn_const 0)
    (fun x _ _ => (hc x (hreal x)).mono_left (nhdsWithin_mono _ fun ζ (hζ : 0 < ζ.im) =>
      show 0 ≤ ζ.im from hζ.le))
    (fun x _ _ => tendsto_const_nhds) (fun x _ _ => h0 x)
    (fun x _ _ => (hc x (hreal x)).mono_left (nhdsWithin_mono _ fun ζ hζ => ge_of_eq hζ))
  have hb : ∀ ζ : ℂ, ‖ζ‖ < 1 → ζ ∈ U := fun ζ hζ => hball (by
    rw [Metric.mem_ball]
    norm_num
    exact hζ)
  have hlow : -(Complex.I / 2) ∈ U ∩ EOW.LowerHalfPlane := ⟨hb _ (by norm_num), by
    show (-(Complex.I / 2)).im < 0
    simp⟩
  have hup : Complex.I / 2 ∈ U ∩ EOW.UpperHalfPlane := ⟨hb _ (by norm_num), by
    show 0 < (Complex.I / 2).im
    simp⟩
  have hGz : EqOn G 0 U := (hG.analyticOnNhd hU).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hUc.isPreconnected hlow.1 (by
      filter_upwards [(hU.inter EOW.lowerHalfPlane_isOpen).mem_nhds hlow] with ζ hζ
      exact hm ζ hζ)
  have hopen : IsOpen {ζ : ℂ | 0 < ζ.im} := isOpen_lt continuous_const Complex.continuous_im
  have hconv : Convex ℝ {ζ : ℂ | 0 < ζ.im} := convex_halfSpace_im_gt 0
  exact fun ζ hζ => (hd.analyticOnNhd hopen).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hconv.isPreconnected hup.2 (by
      filter_upwards [(hU.inter EOW.upperHalfPlane_isOpen).mem_nhds hup] with ζ hζ
      rw [← hp ζ hζ]
      exact hGz hζ.1) hζ

section measures

def lap (μ : Measure (Fin 4 → ℝ)) (ζ : ℂ) : ℂ := ∫ p, Complex.exp (Complex.I * ζ * (p 0 : ℂ)) ∂μ

theorem ae_nonneg {μ : Measure (Fin 4 → ℝ)} (hμ : μ {p | p 0 < 0} = 0) : ∀ᵐ p ∂μ, 0 ≤ p 0 := by
  rw [ae_iff]
  simpa only [not_le] using hμ

theorem norm_kernel_le {ζ : ℂ} (hζ : 0 ≤ ζ.im) {s : ℝ} (hs : 0 ≤ s) :
    ‖Complex.exp (Complex.I * ζ * (s : ℂ))‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  have : (Complex.I * ζ * (s : ℂ)).re = -(ζ.im * s) := by simp
  rw [this]
  exact neg_nonpos.mpr (mul_nonneg hζ hs)

theorem continuousOn_lap (μ : Measure (Fin 4 → ℝ)) [IsFiniteMeasure μ]
    (hμ : μ {p | p 0 < 0} = 0) : ContinuousOn (lap μ) {ζ | 0 ≤ ζ.im} := by
  refine continuousOn_of_dominated (bound := fun _ => 1) (fun ζ _ => ?_) (fun ζ hζ => ?_)
    (integrable_const 1) (Eventually.of_forall fun p => ?_)
  · exact Continuous.aestronglyMeasurable (by fun_prop)
  · filter_upwards [ae_nonneg hμ] with p hp using norm_kernel_le hζ hp
  · exact Continuous.continuousOn (by fun_prop)

theorem differentiableOn_lap (μ : Measure (Fin 4 → ℝ)) [IsFiniteMeasure μ]
    (hμ : μ {p | p 0 < 0} = 0) : DifferentiableOn ℂ (lap μ) {ζ | 0 < ζ.im} := by
  have hm : Measurable fun p : Fin 4 → ℝ => p 0 := measurable_pi_apply 0
  have h0 : (μ.map fun p => p 0) (Iio 0) = 0 := by
    rw [Measure.map_apply hm measurableSet_Iio]
    exact hμ
  have h1 := SCV.laplaceTransform_differentiableOn_rightHalfPlane_of_nonnegSupport
    (μ.map fun p => p 0) h0
  have h2 : ∀ ζ, lap μ ζ = ∫ t : ℝ, Complex.exp (-(-(Complex.I * ζ)) * (t : ℂ)) ∂(μ.map fun p => p 0) :=
    fun ζ => by
      rw [integral_map hm.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)), neg_neg]
      rfl
  refine DifferentiableOn.congr (f := fun ζ => ∫ t : ℝ,
    Complex.exp (-(-(Complex.I * ζ)) * (t : ℂ)) ∂(μ.map fun p => p 0)) ?_ fun ζ _ => h2 ζ
  refine h1.comp (s := {ζ : ℂ | 0 < ζ.im}) (f := fun ζ => -(Complex.I * ζ))
    (by fun_prop) fun ζ hζ => ?_
  show 0 < (-(Complex.I * ζ)).re
  simpa using hζ

end measures

def dampFun (t : ℝ) (p : Fin 4 → ℝ) : ℂ := (Real.exp (-(t * max (p 0) 0)) : ℂ)

theorem measurable_dampFun (t : ℝ) : Measurable (dampFun t) :=
  Continuous.measurable (by unfold dampFun; fun_prop)

theorem norm_dampFun {t : ℝ} (ht : 0 ≤ t) (p : Fin 4 → ℝ) : ‖dampFun t p‖ ≤ 1 := by
  rw [dampFun, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp, Real.exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg ht (le_max_right _ _))

section operator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def damp (E : BorelPVM4 H) {t : ℝ} (ht : 0 ≤ t) : H →L[ℂ] H :=
  E.boundedOp (dampFun t) (measurable_dampFun t) (norm_dampFun ht)

theorem inner_boundedOp_self (E : BorelPVM4 H) (f : (Fin 4 → ℝ) → ℂ) {C : ℝ} (hf : Measurable f)
    (hb : ∀ q, ‖f q‖ ≤ C) (u : H) : ⟪u, E.boundedOp f hf hb u⟫_ℂ = ∫ p, f p ∂(E.scalarMeasure u) := by
  rw [BorelPVM4.boundedOp_inner, BorelPVM4.integral_eq_encoded _ _ hf,
    BorelPVM.offDiagIntegralB_self]
  exact (BorelPVM4.integral_scalarMeasure E u _ hf.stronglyMeasurable).symm

theorem damp_symm (E : BorelPVM4 H) {t : ℝ} (ht : 0 ≤ t) (u v : H) :
    ⟪damp E ht u, v⟫_ℂ = ⟪u, damp E ht v⟫_ℂ := by
  refine (LinearMap.isSymmetric_iff_inner_map_self_real (damp E ht : H →ₗ[ℂ] H)).mpr
    (fun w => ?_) u v
  have h : ⟪w, damp E ht w⟫_ℂ = ((∫ p, Real.exp (-(t * max (p 0) 0)) ∂(E.scalarMeasure w) : ℝ) : ℂ) := by
    rw [damp, inner_boundedOp_self]
    exact integral_complex_ofReal
  show conj ⟪damp E ht w, w⟫_ℂ = ⟪damp E ht w, w⟫_ℂ
  rw [inner_conj_symm, ← inner_conj_symm (damp E ht w) w, h, Complex.conj_ofReal]

end operator

variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : WightmanData ι}

def addTime {n : ℕ} (z : Fin n → CPt) (ζ : ℂ) : Fin n → CPt :=
  fun i μ => z i μ + if μ = 0 then ζ else 0

theorem addTime_mem {n : ℕ} {z : Fin n → CPt} (hz : z ∈ tube n) {ζ : ℂ} (hζ : 0 ≤ ζ.im) :
    addTime z ζ ∈ tube n := by
  rw [mem_tube] at hz ⊢
  intro k
  have hv : (fun μ : Fin 4 => if 0 < k.1 then 0 else if μ = 0 then ζ.im else 0) ∈
      forwardLightCone := by
    rw [mem_closedCone]
    have h1 := sp_sq fun μ : Fin 4 => if 0 < k.1 then 0 else if μ = 0 then ζ.im else 0
    have h2 : sp (fun μ : Fin 4 => if 0 < k.1 then 0 else if μ = 0 then ζ.im else 0) = 0 := by
      refine pow_eq_zero_iff two_ne_zero |>.mp (h1.trans ?_)
      simp
    rw [h2]
    show 0 ≤ if 0 < k.1 then 0 else if (0 : Fin 4) = 0 then ζ.im else 0
    split_ifs <;> first | exact le_rfl | exact hζ
  refine (congrArg (· ∈ openCone) (funext fun μ => ?_)).mp (add_mem_openCone (hz k) hv)
  show gapL k _ μ + _ = gapL k _ μ
  rw [gapL_apply, gapL_apply]
  simp only [fl_ix, addTime]
  by_cases h1 : 0 < k.1 <;> by_cases h2 : μ = 0 <;> simp [h1, h2]

namespace Vectors

theorem measure_neg_energy {J : CommutingGroups.Joint D.group}
    (hJ : ∀ (S : Set (Fin 4 → ℝ)) (hS : MeasurableSet S), S ⊆ forwardLightConeᶜ →
      J.pvm.proj S hS = OrthogonalProjection.zero) (u : D.Space) :
    J.pvm.scalarMeasure u {p | p 0 < 0} = 0 := by
  have hm : MeasurableSet {p : Fin 4 → ℝ | p 0 < 0} :=
    measurableSet_lt (measurable_pi_apply 0) measurable_const
  rw [BorelPVM4.scalarMeasure_apply _ _ _ hm, hJ _ hm fun p hp hc => absurd hc.1 (not_le.mpr hp)]
  show ENNReal.ofReal (‖(0 : D.Space →L[ℂ] D.Space) u‖ ^ 2) = 0
  simp

theorem damp_ev (hS : D.Spectral) {J : CommutingGroups.Joint D.group}
    (hJ : ∀ (S : Set (Fin 4 → ℝ)) (hS : MeasurableSet S), S ⊆ forwardLightConeᶜ →
      J.pvm.proj S hS = OrthogonalProjection.zero) {n : ℕ} (α : Fin n → ι) {z : Fin n → CPt}
    (hz : z ∈ tube n) {t : ℝ} (ht : 0 < t) :
    damp J.pvm ht.le (ev D α z) = ev D α (addTime z (t * Complex.I)) := by
  refine ext_inner_left ℂ fun χ => ?_
  let v := ev D α z
  let μ := J.pvm.scalarMeasure
  have hμ : ∀ u, μ u {p | p 0 < 0} = 0 := measure_neg_energy hJ
  let K : ℂ → ℂ := fun ζ => ((lap (μ (χ + v)) ζ - lap (μ (χ - v)) ζ) +
    (lap (μ (χ - Complex.I • v)) ζ - lap (μ (χ + Complex.I • v)) ζ) * Complex.I) / 4
  let M : ℂ → ℂ := fun ζ => ⟪χ, ev D α (addTime z ζ)⟫_ℂ
  have hMd : Differentiable ℂ fun ζ : ℂ => addTime z ζ := by
    refine differentiable_pi.mpr fun i => differentiable_pi.mpr fun μ => ?_
    unfold addTime
    split_ifs <;> fun_prop
  have hreal : ∀ a : ℝ, K a - M a = 0 := fun a => by
    have h1 : D.rep (GNS.shift (Pi.single 0 a)) v = ev D α (addTime z a) := by
      refine (rep_ev hS α _ hz).trans (congrArg (ev D α) (funext fun i => funext fun μ => ?_))
      show z i μ + ((Pi.single 0 a : Pt) μ : ℂ) = z i μ + if μ = 0 then (a : ℂ) else 0
      by_cases h : μ = 0
      · subst h; simp
      · simp [h]
    have h2 : ⟪χ, D.rep (GNS.shift (Pi.single 0 a)) v⟫_ℂ = K a := by
      rw [← WightmanData.translate_group, CommutingGroups.translate_eq_boundedOp J,
        BorelPVM4.boundedOp_inner]
      have h3 : ∀ m : Measure (Fin 4 → ℝ),
          ∫ q, CommutingGroups.phase (Pi.single 0 a) q ∂m = lap m a := fun m => by
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        refine congrArg Complex.exp ?_
        rw [mul_assoc]
        refine congrArg _ ?_
        rw [Finset.sum_eq_single 0 (fun i _ hi => by simp [hi]) (by simp)]
        simp
      rw [BorelPVM4.integral, h3, h3, h3, h3]
    rw [← h2, h1, sub_self]
  have key := eq_zero_of_real_boundary (h := fun ζ => K ζ - M ζ)
    (DifferentiableOn.sub
      ((((differentiableOn_lap _ (hμ _)).sub (differentiableOn_lap _ (hμ _))).add
        (((differentiableOn_lap _ (hμ _)).sub (differentiableOn_lap _ (hμ _))).mul_const _)).div_const _)
      ((differentiableOn_inner_ev hS α χ).comp hMd.differentiableOn fun ζ hζ =>
        addTime_mem hz (le_of_lt hζ)))
    (ContinuousOn.sub
      ((((continuousOn_lap _ (hμ _)).sub (continuousOn_lap _ (hμ _))).add
        (((continuousOn_lap _ (hμ _)).sub (continuousOn_lap _ (hμ _))).mul_const _)).div_const _)
      ((differentiableOn_inner_ev hS α χ).continuousOn.comp hMd.continuous.continuousOn fun ζ hζ =>
        addTime_mem hz hζ)) hreal (t * Complex.I) (by simpa using ht)
  refine Eq.trans ?_ (sub_eq_zero.mp key)
  have h4 : ∀ u, ∫ q, dampFun t q ∂(μ u) = lap (μ u) (t * Complex.I) := fun u => by
    refine integral_congr_ae ?_
    filter_upwards [ae_nonneg (hμ u)] with p hp
    rw [dampFun, max_eq_left hp, Complex.ofReal_exp]
    refine congrArg Complex.exp ?_
    push_cast
    linear_combination (-(t : ℂ) * (p 0 : ℂ)) * Complex.I_mul_I
  rw [damp, BorelPVM4.boundedOp_inner, BorelPVM4.integral, h4, h4, h4, h4]

end Vectors

end PhysProof.Gap

end

noncomputable section

open scoped PhysProof.GNS.PosForm

open scoped ComplexConjugate InnerProductSpace
open Set Filter Topology MeasureTheory

namespace PhysProof.Gap

def lowSet (Δ : ℝ) : Set (Fin 4 → ℝ) := {p | p 0 < Δ}

theorem measurableSet_lowSet (Δ : ℝ) : MeasurableSet (lowSet Δ) :=
  measurableSet_lt (measurable_pi_apply 0) measurable_const

section abstract

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem inner_damp_self (E : BorelPVM4 H) {t : ℝ} (ht : 0 ≤ t) (w : H) :
    ⟪w, damp E ht w⟫_ℂ =
      ((∫ p, Real.exp (-(t * max (p 0) 0)) ∂(E.scalarMeasure w) : ℝ) : ℂ) := by
  rw [damp, inner_boundedOp_self]
  exact integral_complex_ofReal

theorem integrable_decay (μ : Measure (Fin 4 → ℝ)) [IsFiniteMeasure μ] {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun p => Real.exp (-(t * max (p 0) 0))) μ := by
  refine (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_one_iff]
  exact neg_nonpos.mpr (mul_nonneg ht (le_max_right _ _))

theorem low_null_of_decay (E : BorelPVM4 H) (φ : H) {Δ C : ℝ} (hΔ : 0 < Δ)
    (h : ∀ (t : ℝ) (ht : 0 < t), ‖⟪φ, damp E ht.le φ⟫_ℂ‖ ≤ C * Real.exp (-(Δ * t))) :
    E.scalarMeasure φ (lowSet Δ) = 0 := by
  let μ := E.scalarMeasure φ
  have h1 : ∀ s, 0 ≤ s → s < Δ → μ {p | p 0 ≤ s} = 0 := fun s hs hsΔ => by
    have h2 : ∀ t : ℝ, 0 < t → μ.real {p | p 0 ≤ s} ≤ C * Real.exp (-((Δ - s) * t)) := fun t ht => by
      have h3 := mul_meas_ge_le_integral_of_nonneg (μ := μ)
        (f := fun p => Real.exp (-(t * max (p 0) 0)))
        (Eventually.of_forall fun p => (Real.exp_pos _).le) (integrable_decay μ ht.le)
        (Real.exp (-(t * s)))
      have h4 : μ.real {p | p 0 ≤ s} ≤
          μ.real {p | Real.exp (-(t * s)) ≤ Real.exp (-(t * max (p 0) 0))} :=
        measureReal_mono fun p hp => by
          show Real.exp _ ≤ Real.exp _
          rw [Real.exp_le_exp, neg_le_neg_iff]
          exact mul_le_mul_of_nonneg_left (max_le hp hs) ht.le
      have h5 := h t ht
      rw [inner_damp_self, Complex.norm_real, Real.norm_eq_abs] at h5
      have h6 := (mul_le_mul_of_nonneg_left h4 (Real.exp_pos (-(t * s))).le).trans
        (h3.trans ((le_abs_self _).trans h5))
      have h7 : Real.exp (-(Δ * t)) = Real.exp (-(t * s)) * Real.exp (-((Δ - s) * t)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [h7, mul_left_comm] at h6
      exact le_of_mul_le_mul_left h6 (Real.exp_pos _)
    have h8 : Tendsto (fun t : ℝ => C * Real.exp (-((Δ - s) * t))) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (sub_pos.mpr hsΔ))).const_mul C
      rwa [mul_zero] at this
    have h9 : μ.real {p | p 0 ≤ s} ≤ 0 := ge_of_tendsto h8 (by
      filter_upwards [eventually_gt_atTop 0] with t ht using h2 t ht)
    exact (measureReal_eq_zero_iff).mp (le_antisymm h9 measureReal_nonneg)
  refine measure_mono_null (t := ⋃ n : ℕ, {p | p 0 ≤ Δ - Δ * (1 / ((n : ℝ) + 1))}) (fun p hp => ?_)
    (measure_iUnion_null fun n => h1 _ ?_ ?_)
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos (sub_pos.mpr hp) hΔ)
    refine mem_iUnion.mpr ⟨n, ?_⟩
    rw [lt_div_iff₀ hΔ] at hn
    show p 0 ≤ _
    linarith
  · have h2 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    nlinarith
  · have h2 : 0 < Δ * (1 / ((n : ℝ) + 1)) := by positivity
    linarith

theorem energy_null_of_fixed (E : BorelPVM4 H) (u : H) (hn : E.scalarMeasure u {p | p 0 < 0} = 0)
    (h : ⟪u, damp E zero_le_one u⟫_ℂ = ((‖u‖ ^ 2 : ℝ) : ℂ)) :
    E.scalarMeasure u {p | p 0 ≠ 0} = 0 := by
  let μ := E.scalarMeasure u
  rw [inner_damp_self] at h
  have h1 : ∫ p, (1 - Real.exp (-(1 * max (p 0) 0))) ∂μ = 0 := by
    rw [integral_sub (integrable_const _) (integrable_decay μ zero_le_one), Complex.ofReal_inj.mp h,
      integral_const, smul_eq_mul, mul_one, measureReal_def, BorelPVM4.scalarMeasure_univ,
      ENNReal.toReal_ofReal (by positivity), sub_self]
  have h2 : ∀ p : Fin 4 → ℝ, 0 ≤ 1 - Real.exp (-(1 * max (p 0) 0)) := fun p => by
    rw [sub_nonneg, Real.exp_le_one_iff, one_mul]
    exact neg_nonpos.mpr (le_max_right _ _)
  have h3 := (integral_eq_zero_iff_of_nonneg h2
    ((integrable_const _).sub (integrable_decay μ zero_le_one))).mp h1
  have h4 : ∀ᵐ p ∂μ, p 0 = 0 := by
    filter_upwards [h3, ae_nonneg hn] with p hp hp0
    have h5 : Real.exp (-(1 * max (p 0) 0)) = 1 := (sub_eq_zero.mp hp).symm
    rw [Real.exp_eq_one_iff, one_mul, neg_eq_zero, max_eq_left hp0] at h5
    exact h5
  exact ae_iff.mp h4

theorem proj_eq_zero_of_null (E : BorelPVM4 H) {S : Set (Fin 4 → ℝ)} (hS : MeasurableSet S) {u : H}
    (h : E.scalarMeasure u S = 0) : (E.proj S hS).toClm u = 0 := by
  rw [BorelPVM4.scalarMeasure_apply _ _ _ hS, ENNReal.ofReal_eq_zero] at h
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h (by positivity)))

theorem proj_eq_self_of_null (E : BorelPVM4 H) {S : Set (Fin 4 → ℝ)} (hS : MeasurableSet S) {u : H}
    (h : E.scalarMeasure u Sᶜ = 0) : (E.proj S hS).toClm u = u := by
  have h1 := proj_eq_zero_of_null E hS.compl h
  rw [BorelPVM4.proj_compl E hS] at h1
  exact (sub_eq_zero.mp h1).symm

theorem proj_low_of_fixed (E : BorelPVM4 H) {u : H} (h : E.scalarMeasure u {p | p 0 ≠ 0} = 0)
    {Δ : ℝ} (hΔ : 0 < Δ) : (E.proj (lowSet Δ) (measurableSet_lowSet Δ)).toClm u = u :=
  proj_eq_self_of_null E _ (measure_mono_null (t := {p | p 0 ≠ 0}) (fun p hp (h0 : p 0 = 0) => hp (by
    show p 0 < Δ
    rw [h0]
    exact hΔ)) h)

theorem damped_part (E : BorelPVM4 H) {e ψ : H} (he : ‖e‖ = 1) {t : ℝ} (ht : 0 ≤ t)
    (hfix : damp E ht e = e) :
    ⟪ψ - ⟪e, ψ⟫_ℂ • e, damp E ht (ψ - ⟪e, ψ⟫_ℂ • e)⟫_ℂ =
      ⟪ψ, damp E ht ψ⟫_ℂ - conj ⟪e, ψ⟫_ℂ * ⟪e, ψ⟫_ℂ := by
  have h1 : ⟪e, damp E ht ψ⟫_ℂ = ⟪e, ψ⟫_ℂ := by rw [← damp_symm, hfix]
  have h2 : ⟪e, e⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he]; norm_num
  rw [map_sub, map_smul, hfix]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, h1, h2,
    inner_conj_symm]
  rw [← inner_conj_symm ψ e]
  ring

end abstract

variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : GNS.WightmanData ι}

theorem energy_null_of_invariant {J : CommutingGroups.Joint D.group}
    (hJ : ∀ (S : Set (Fin 4 → ℝ)) (hS : MeasurableSet S), S ⊆ forwardLightConeᶜ →
      J.pvm.proj S hS = OrthogonalProjection.zero) {u : D.Space}
    (hu : ∀ a : ℝ, D.rep (GNS.shift (Pi.single 0 a)) u = u) :
    J.pvm.scalarMeasure u {p | p 0 ≠ 0} = 0 := by
  let μ := J.pvm.scalarMeasure u
  have hμ : μ {p | p 0 < 0} = 0 := Vectors.measure_neg_energy hJ u
  refine energy_null_of_fixed _ u hμ ?_
  have key := eq_zero_of_real_boundary (h := fun ζ => lap μ ζ - ((‖u‖ ^ 2 : ℝ) : ℂ))
    ((differentiableOn_lap μ hμ).sub (differentiableOn_const _))
    ((continuousOn_lap μ hμ).sub continuousOn_const) (fun a => by
      have h1 := CommutingGroups.inner_translate J (Pi.single 0 a) u
      rw [GNS.WightmanData.translate_group, hu, inner_self_eq_norm_sq_to_K] at h1
      have h2 : lap μ a = ∫ p, Complex.exp (Complex.I *
          ∑ μ, ((Pi.single 0 a : Fin 4 → ℝ) μ : ℂ) * (p μ : ℂ)) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        refine congrArg Complex.exp ?_
        rw [mul_assoc]
        refine congrArg _ ?_
        rw [Finset.sum_eq_single 0 (fun i _ hi => by simp [hi]) (by simp)]
        simp
      rw [h2, ← h1]
      simp) Complex.I (by simp)
  refine Eq.trans ?_ (sub_eq_zero.mp key)
  rw [inner_damp_self, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [ae_nonneg hμ] with p hp
  rw [max_eq_left hp, Complex.ofReal_exp]
  refine congrArg Complex.exp ?_
  push_cast
  linear_combination (-(p 0 : ℂ)) * Complex.I_mul_I

end PhysProof.Gap

end
