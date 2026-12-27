import PhysProof.Physics.QFT.Axioms.SchwingerFamilyOneField
import PhysProof.Physics.QFT.FreeField.FreeSchwingerConfigurations
import PhysProof.Physics.QFT.FreeField.FreeSchwingerOSAxioms
import PhysProof.Physics.QFT.Reconstruction.BoostCovariance
import PhysProof.Physics.QFT.Reconstruction.Locality
import PhysProof.Physics.QFT.Reconstruction.MassGap
import PhysProof.Physics.QFT.Reconstruction.Positivity
import PhysProof.Physics.QFT.Reconstruction.SpinMatrices
import PhysProof.Physics.QFT.Reconstruction.TimeShifts
import PhysProof.Physics.QFT.Reconstruction.WightmanTheory
import PhysProof.Physics.QFT.Reconstruction.WordContinuation
import Mathlib.Topology.Algebra.MvPolynomial

/-! Osterwalder–Schrader Reconstruction — Real O(4)-covariant Schwinger functions with reflection positivity, linear growth, assumed clustering and a nonzero connected two-point function come from a gapped bosonic Wightman theory. -/

noncomputable section

open MeasureTheory OSReconstruction PhysProof.OSSchwartz
open scoped SchwartzMap

namespace PhysProof.Bridge

variable {ι : Type} [Fintype ι] [DecidableEq ι] {T : TensorType ι}

theorem complexRep_bounded (T : TensorType ι) : ∃ C, ∀ R i j, ‖complexRep T R i j‖ ≤ C := by
  have h : ∀ i j, ∃ C, ∀ R, ‖complexRep T R i j‖ ≤ C := fun i j => by
    have hc : Continuous fun R => complexRep T R i j := by
      simp only [complexRep_apply]
      have h1 : Continuous fun R => T.rep R i j :=
        (continuous_apply j).comp ((continuous_apply i).comp T.continuous_rep)
      fun_prop
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    exact ⟨C, fun R => hC R (Set.mem_univ R)⟩
  choose C hC using h
  refine ⟨∑ i, ∑ j, |C i j|, fun R i j => ((hC i j R).trans (le_abs_self _)).trans ?_⟩
  exact (Finset.single_le_sum (f := fun j => |C i j|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, |C i j|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))

theorem exists_tubeFamily_of {S : FamilyFunctions ι 3} (h : IsComplexFamily 3 (complexRep T) S) :
    Nonempty (TubeFamily T S) := by
  obtain ⟨H⟩ := exists_familyHilbert h
  obtain ⟨C⟩ := hasFamilyContinuation h (complexRep_bounded T) H
  exact exists_tubeFamily h C

namespace TubeFamily

variable {S : FamilyFunctions ι 3}

def data (F : TubeFamily T S) (h : IsComplexFamily 3 (complexRep T) S) : GNS.WightmanData ι where
  W := F.W
  spin := Spin.spin T
  spin_one := Spin.spin_one T
  spin_mul := Spin.spin_mul T
  spin_real := Spin.spin_conj T
  normalized := F.W_normalized
  covariant := F.W_covariant
  hermitian := F.W_hermitian h
  positive := F.W_positive h
  locality := F.W_locality h

variable (F : TubeFamily T S) (h : IsComplexFamily 3 (complexRep T) S)

theorem data_spectral : (F.data h).Spectral := F.W_spectral _ fun _ _ => rfl

theorem data_entireBoost : (F.data h).EntireBoost := Spin.exists_entire_boost T

theorem data_continuation : Gap.Continuation (F.data h) F.kernel where
  holomorphic := F.holomorphic
  growth := F.growth
  boundary := F.boundary

end TubeFamily

end PhysProof.Bridge

end

noncomputable section

open MeasureTheory OSReconstruction PhysProof.OSSchwartz Set Filter
open scoped SchwartzMap ComplexConjugate

namespace PhysProof.Bridge.TubeFamily

open PhysProof.Gap (euclid reflectRev timeOrdered delay)
open PhysProof.GNS (NTest revWord)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {T : TensorType ι} {S : FamilyFunctions ι 3}
  (F : TubeFamily T S)

theorem timeOrdered_subset (n : ℕ) : timeOrdered n ⊆ OrderedPositiveTimeRegion 3 n :=
  fun _ hx i => ⟨hx.1 i, hx.2 i⟩

theorem ordered_vanishes {n : ℕ} {f : NTest n} (hf : tsupport f ⊆ timeOrdered n) :
    VanishesToInfiniteOrderOnCoincidence (d := 3) f :=
  VanishesToInfiniteOrderOnCoincidence_of_support_subset_orderedPositiveTimeRegion (d := 3) f
    (hf.trans (timeOrdered_subset n))

theorem integral_ordered (h : IsComplexFamily 3 (complexRep T) S) {n : ℕ} (β : Fin n → ι)
    {g : NTest n} (hc : HasCompactSupport g) (hg : tsupport g ⊆ timeOrdered n) :
    S n β (ZeroDiagonalSchwartz.ofClassical (d := 3) g) =
      ∫ y : Fin n → Gap.Pt, g y * F.kernel n β (euclid y) := by
  rw [ZeroDiagonalSchwartz.ofClassical_of_vanishes _ (ordered_vanishes hg),
    F.integral_kernel h β g hc (hg.trans fun x hx => hx.2)]
  exact integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)

theorem conj_integral_ordered (h : IsComplexFamily 3 (complexRep T) S) {m : ℕ} (α : Fin m → ι)
    {f : NTest m} (hc : HasCompactSupport f) (hf : tsupport f ⊆ timeOrdered m) :
    S m α (ZeroDiagonalSchwartz.ofClassical (SchwartzNPoint.osConj (d := 3) f)) =
      conj (∫ x : Fin m → Gap.Pt, f x * F.kernel m α (euclid x)) := by
  have hv := ordered_vanishes hf
  rw [← F.integral_ordered h α hc hf, ZeroDiagonalSchwartz.ofClassical_of_vanishes _ hv,
    ZeroDiagonalSchwartz.ofClassical_of_vanishes _ (vanishes_osConj hv)]
  exact (h.reality m α ⟨f, hv⟩ ⟨_, vanishes_osConj hv⟩ fun x => rfl).symm

theorem pair_integral (h : IsComplexFamily 3 (complexRep T) S) {m n : ℕ} (α : Fin m → ι)
    (β : Fin n → ι) {f : NTest m} {g : NTest n} (hf : HasCompactSupport f)
    (hg : HasCompactSupport g) (hf' : tsupport f ⊆ timeOrdered m)
    (hg' : tsupport g ⊆ timeOrdered n) :
    S (m + n) (Fin.append α β) (ZeroDiagonalSchwartz.ofClassical
      (SchwartzNPoint.osConjTensorProduct (d := 3) f g)) =
        ∫ x : Fin m → Gap.Pt, ∫ y : Fin n → Gap.Pt, conj (f x) * g y *
          F.kernel (m + n) (Fin.append (revWord α) β)
            (Fin.append (euclid (reflectRev x)) (euclid y)) := by
  obtain ⟨hc, ht⟩ := support_blk hf hg hf' hg'
  let G : Pts (m + n) → ℂ := fun x =>
    F.kernel (m + n) (Fin.append (revWord α) β) (euclid x) * blk f g x
  have hG : Continuous G := by
    refine ContinuousOn.continuous_of_tsupport_subset (s := chrono (m + n)) ?_ (isOpen_chrono _)
      ((tsupport_mul_subset_right).trans ht)
    exact (F.continuousOn_kernel _).mul (blk f g).continuous.continuousOn
  have hmp := measurePreserving_glue m n
  have hc' : HasCompactSupport (G ∘ glue (m := m) (n := n)) := by
    refine HasCompactSupport.of_support_subset_isCompact (hf.isCompact.prod hg.isCompact) ?_
    rintro ⟨x, y⟩ hxy
    refine ⟨subset_tsupport _ fun h0 => hxy ?_, subset_tsupport _ fun h0 => hxy ?_⟩ <;>
    · simp only at h0
      simp [G, blk_glue, h0]
  have hi : Integrable (G ∘ glue (m := m) (n := n)) (volume.prod volume) := by
    have h1 : (volume : Measure (Fin m → Gap.Pt)).IsAddHaarMeasure := isAddHaarMeasure_points m
    have h2 : (volume : Measure (Fin n → Gap.Pt)).IsAddHaarMeasure := isAddHaarMeasure_points n
    exact (hG.comp (continuous_glue m n)).integrable_of_hasCompactSupport hc'
  rw [F.schwinger_pair h α β hf hg hf' hg']
  refine (hmp.map_eq ▸ integral_map hmp.measurable.aemeasurable
    hG.aestronglyMeasurable : ∫ x, G x = ∫ q, G (glue q) ∂(volume.prod volume)).trans ?_
  refine (integral_prod _ hi).trans ?_
  refine integral_congr_ae (Eventually.of_forall fun x =>
    integral_congr_ae (Eventually.of_forall fun y => ?_))
  show G (glue (x, y)) = _
  simp only [G, blk_glue]
  rw [mul_comm]
  refine congrArg _ (congrArg _ (funext fun i => ?_))
  induction i using Fin.addCases with
  | left i => rw [Fin.append_left]; funext μ; simp [euclid, glue]
  | right i => rw [Fin.append_right]; funext μ; simp [euclid, glue]

def later {n : ℕ} (t : ℝ) (g : NTest n) : NTest n :=
  SchwartzMap.compSubConstCLM ℂ (fun _ : Fin n => timeShift 3 t) g

theorem later_apply {n : ℕ} (t : ℝ) (g : NTest n) (y : Fin n → Gap.Pt) :
    later t g y = g fun i => y i - timeShift 3 t := rfl

theorem later_delay {n : ℕ} (t : ℝ) (g : NTest n) (y : Fin n → Gap.Pt) :
    later t g (delay t y) = g y := by
  rw [later_apply]
  exact congrArg g (funext fun i => funext fun μ => add_sub_cancel_right _ _)

theorem support_later {n : ℕ} {t : ℝ} (ht : 0 ≤ t) {g : NTest n} (hc : HasCompactSupport g)
    (hg : tsupport g ⊆ timeOrdered n) :
    HasCompactSupport (later t g) ∧ tsupport (later t g) ⊆ timeOrdered n := by
  have hd : Continuous (delay (n := n) t) := by
    unfold delay
    fun_prop
  have hK : IsCompact (delay t '' tsupport g) := hc.isCompact.image hd
  have h1 : Function.support (later t g) ⊆ delay t '' tsupport g := fun y hy =>
    ⟨fun i => y i - timeShift 3 t, subset_tsupport _ hy,
      funext fun i => funext fun μ => sub_add_cancel _ _⟩
  refine ⟨HasCompactSupport.of_support_subset_isCompact hK h1,
    (closure_minimal h1 hK.isClosed).trans ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have h2 := hg hy
  have h3 : ∀ i, delay t y i 0 = y i 0 + t := fun i => by simp [delay]
  exact ⟨fun i => by rw [h3]; exact add_pos_of_pos_of_nonneg (h2.1 i) ht,
    fun i j hij => by rw [h3, h3]; exact add_lt_add_left (h2.2 i j hij) t⟩

theorem integral_later {n : ℕ} (t : ℝ) (g : NTest n) (K : (Fin n → Gap.Pt) → ℂ) (c : ℂ) :
    (∫ y, c * g y * K (delay t y)) = ∫ y, c * later t g y * K y := by
  have h1 : (volume : Measure (Fin n → Gap.Pt)).IsAddHaarMeasure := isAddHaarMeasure_points n
  rw [← integral_add_right_eq_self (fun y => c * later t g y * K y) fun _ => timeShift 3 t]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have h2 : (y + fun _ => timeShift 3 t) = delay t y := rfl
  simp only [h2, later_delay]

theorem cluster (h : IsComplexFamily 3 (complexRep T) S) {Δ : ℝ} (hΔ : HasComplexClustering 3 S Δ)
    (m n : ℕ) (α : Fin m → ι) (β : Fin n → ι) (f : NTest m) (g : NTest n)
    (hf : HasCompactSupport f) (hg : HasCompactSupport g) (hf' : tsupport f ⊆ timeOrdered m)
    (hg' : tsupport g ⊆ timeOrdered n) : ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
      ‖(∫ x : Fin m → Gap.Pt, ∫ y : Fin n → Gap.Pt, conj (f x) * g y *
          F.kernel (m + n) (Fin.append (revWord α) β)
            (Fin.append (euclid (reflectRev x)) (euclid (delay t y)))) -
        conj (∫ x : Fin m → Gap.Pt, f x * F.kernel m α (euclid x)) *
          ∫ y : Fin n → Gap.Pt, g y * F.kernel n β (euclid y)‖ ≤ C * Real.exp (-(Δ * t)) := by
  obtain ⟨C, hC⟩ := hΔ m n α β f g (hf'.trans (timeOrdered_subset m))
    (hg'.trans (timeOrdered_subset n))
  refine ⟨C, fun t ht => ?_⟩
  obtain ⟨hc, hs⟩ := support_later ht hg hg'
  have hv := VanishesToInfiniteOrderOnCoincidence_osConjTensorProduct_of_tsupport_subset_orderedPositiveTimeRegion
    (d := 3) f (later t g) (hf'.trans (timeOrdered_subset m)) (hs.trans (timeOrdered_subset n))
  have h1 := hC t (ZeroDiagonalSchwartz.ofClassical
    (SchwartzNPoint.osConjTensorProduct (d := 3) f (later t g))) ht fun x => by
      rw [ZeroDiagonalSchwartz.coe_ofClassical_of_vanishes _ hv]
      rfl
  rw [F.pair_integral h α β hf hc hf' hs, F.conj_integral_ordered h α hf hf',
    F.integral_ordered h β hg hg'] at h1
  refine (congrArg (fun z => ‖z - _‖) (integral_congr_ae (Eventually.of_forall fun x => ?_))).trans_le h1
  exact integral_later t g (fun y => F.kernel (m + n) (Fin.append (revWord α) β)
    (Fin.append (euclid (reflectRev x)) (euclid y))) _

def link (h : IsComplexFamily 3 (complexRep T) S) {Δ : ℝ} (hΔ : HasComplexClustering 3 S Δ) :
    Gap.EuclideanLink (F.data h) Δ where
  F := F.kernel
  continuation := F.data_continuation h
  cluster := F.cluster h hΔ

end PhysProof.Bridge.TubeFamily

end

noncomputable section

open scoped PhysProof.GNS.PosForm

open MeasureTheory OSReconstruction PhysProof.OSSchwartz Set Filter
open scoped SchwartzMap ComplexConjugate InnerProductSpace

namespace PhysProof.Bridge

open PhysProof.Gap (euclid reflectRev timeOrdered)
open PhysProof.GNS (NTest revWord WightmanData toPt)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {T : TensorType ι}

theorem exists_onePoint (f : NTest 1) : ∃ u v : SchwartzSpace4,
    f = SchwartzMap.productTensor (fun _ : Fin 1 => toPt u) +
      Complex.I • SchwartzMap.productTensor (fun _ : Fin 1 => toPt v) := by
  let e : Gap.Pt ≃L[ℝ] (Fin 1 → Gap.Pt) := (ContinuousLinearEquiv.funUnique (Fin 1) ℝ Gap.Pt).symm
  obtain ⟨u, v, h⟩ := GNS.exists_toPt (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e f)
  refine ⟨u, v, SchwartzMap.ext fun x => ?_⟩
  have h1 := congrArg (fun g : 𝓢(Gap.Pt, ℂ) => g (x 0)) h
  have h2 : e (x 0) = x := funext fun i => congrArg x (Subsingleton.elim 0 i)
  have h3 : SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e f (x 0) = f x := congrArg f h2
  rw [← h3, ← h1]
  show toPt u (x 0) + Complex.I * toPt v (x 0) =
    SchwartzMap.productTensor (fun _ : Fin 1 => toPt u) x +
      Complex.I * SchwartzMap.productTensor (fun _ : Fin 1 => toPt v) x
  rw [SchwartzMap.productTensor_apply, SchwartzMap.productTensor_apply, Fin.prod_univ_one,
    Fin.prod_univ_one]

theorem onePoint_vacuum {D : WightmanData ι} (hS : D.Spectral) (hU : D.UniqueVacuum)
    (hN : ¬ (WightmanData.theory hS hU).isNontrivial) (β : Fin 1 → ι) (f : NTest 1) :
    ∃ c : ℂ, D.vecSingle ⟨1, β⟩ f = c • D.vacuumVec := by
  have h1 : ∀ u : SchwartzSpace4, ∃ c : ℂ,
      D.vecSingle ⟨1, β⟩ (SchwartzMap.productTensor fun _ => toPt u) = c • D.vacuumVec := by
    intro u
    by_contra hc
    refine hN ⟨β 0, u, fun ⟨c, h⟩ => hc ⟨c, ?_⟩⟩
    have h2 := WightmanData.fieldWord_ofFn hS hU β fun _ => u
    rw [List.ofFn_succ, List.ofFn_zero, WightmanTheory.fieldWord_cons,
      WightmanTheory.fieldWord_nil] at h2
    exact (congrArg Subtype.val h2).symm.trans (congrArg Subtype.val h)
  obtain ⟨u, v, rfl⟩ := exists_onePoint f
  obtain ⟨a, ha⟩ := h1 u
  obtain ⟨b, hb⟩ := h1 v
  exact ⟨a + Complex.I * b, by rw [map_add, map_smul, ha, hb, add_smul, mul_smul]⟩

namespace TubeFamily

variable {S : FamilyFunctions ι 3} (F : TubeFamily T S)

theorem kernel_factor (h : IsComplexFamily 3 (complexRep T) S) (hU : (F.data h).UniqueVacuum)
    (hN : ¬ (WightmanData.theory (F.data_spectral h) hU).isNontrivial) (α β : Fin 1 → ι)
    {w z : Fin 1 → Gap.CPt} (hw : w ∈ Gap.tube 1) (hz : z ∈ Gap.tube 1) :
    F.kernel (1 + 1) (Fin.append (revWord α) β) (Gap.Vectors.join w z) =
      conj (F.kernel 1 α w) * F.kernel 1 β z := by
  have hS := F.data_spectral h
  have hF := F.data_continuation h
  have hb := Gap.Vectors.norm_base hS hF
  obtain ⟨c, hc⟩ := Gap.Vectors.base_eq (D := F.data h)
  have hc0 : c ≠ 0 := fun h0 => by
    rw [hc, h0, zero_smul, norm_zero] at hb
    exact zero_ne_one hb
  have key : ∀ (γ : Fin 1 → ι) {y : Fin 1 → Gap.CPt}, y ∈ Gap.tube 1 →
      Gap.Vectors.ev (F.data h) γ y = F.kernel 1 γ y • Gap.Vectors.base (F.data h) := by
    intro γ y hy
    obtain ⟨a, ha⟩ : ∃ a : ℂ, Gap.Vectors.ev (F.data h) γ y = a • (F.data h).vacuumVec :=
      onePoint_vacuum hS hU hN γ _
    have h1 : Gap.Vectors.ev (F.data h) γ y = (a * c⁻¹) • Gap.Vectors.base (F.data h) := by
      rw [hc, smul_smul, inv_mul_cancel_right₀ hc0]
      exact ha
    have h2 := Gap.Vectors.inner_base hS hF γ hy
    rw [h1, inner_smul_right, inner_self_eq_norm_sq_to_K, hb] at h2
    rw [h1, ← h2]
    simp
  have h3 := Gap.Vectors.inner_ev hS hF α β hw hz
  rw [key α hw, key β hz, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hb] at h3
  rw [← h3]
  simp

theorem pair_factor (h : IsComplexFamily 3 (complexRep T) S) (hU : (F.data h).UniqueVacuum)
    (hN : ¬ (WightmanData.theory (F.data_spectral h) hU).isNontrivial) (α β : Fin 1 → ι)
    {f g : NTest 1} (hf : HasCompactSupport f) (hg : HasCompactSupport g)
    (hf' : tsupport f ⊆ timeOrdered 1) (hg' : tsupport g ⊆ timeOrdered 1) :
    S (1 + 1) (Fin.append α β) (ZeroDiagonalSchwartz.ofClassical
      (SchwartzNPoint.osConjTensorProduct (d := 3) f g)) =
        S 1 α (ZeroDiagonalSchwartz.ofClassical (SchwartzNPoint.osConj (d := 3) f)) *
          S 1 β (ZeroDiagonalSchwartz.ofClassical (d := 3) g) := by
  rw [F.pair_integral h α β hf hg hf' hg', F.conj_integral_ordered h α hf hf',
    F.integral_ordered h β hg hg', ← integral_conj, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  by_cases hx : f x = 0
  · simp [hx]
  by_cases hy : g y = 0
  · simp [hy]
  have h1 := F.kernel_factor h hU hN α β
    (Gap.euclid_mem (hf' (subset_tsupport _ hx))) (Gap.euclid_mem (hg' (subset_tsupport _ hy)))
  rw [Gap.join_euclid] at h1
  rw [h1, map_mul]
  ring

end TubeFamily

def lift {n : ℕ} (f : Test n) : NTest n :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (toPointsCLE n).symm (GNS.complexify f)

theorem lift_toPoints {n : ℕ} (f : Test n) (x : Configuration n) :
    lift f (toPoints x) = (f x : ℂ) :=
  congrArg (fun y => ((f y : ℝ) : ℂ)) (ofPoints_toPoints x)

theorem lift_apply {n : ℕ} (f : Test n) (p : Fin n → Gap.Pt) : lift f p = (f (ofPoints p) : ℂ) := by
  rw [← lift_toPoints, toPoints_ofPoints]

theorem support_lift {f : Test 1} (hc : HasCompactSupport f)
    (hf : ∀ x ∈ tsupport f, 0 < time (point x 0)) :
    HasCompactSupport (lift f) ∧ tsupport (lift f) ⊆ timeOrdered 1 := by
  have hK : IsCompact (toPoints '' tsupport f) :=
    hc.isCompact.image (toPointsCLE 1).continuous
  have h1 : Function.support (lift f) ⊆ toPoints '' tsupport f := fun p hp =>
    ⟨ofPoints p, subset_tsupport _ fun h0 => hp (by
      show lift f p = 0
      rw [lift_apply, h0, Complex.ofReal_zero]), toPoints_ofPoints p⟩
  refine ⟨HasCompactSupport.of_support_subset_isCompact hK h1,
    (closure_minimal h1 hK.isClosed).trans ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨fun i => ?_, fun i j hij => absurd (Subsingleton.elim i j) hij.ne⟩
  rw [Subsingleton.elim i 0, toPoints_zero_eq_time]
  exact hf x hx

theorem isNontrivial_of {S : Family ι} (hA : FamilyOSAxioms T S) (F : TubeFamily T (cS T S))
    (hU : (F.data (complexFamily_of hA)).UniqueVacuum) {i : ι} (hi : ConnectedTwoPointAt S i) :
    (WightmanData.theory (F.data_spectral (complexFamily_of hA)) hU).isNontrivial := by
  by_contra hN
  obtain ⟨f, g, hc, hf, hg, hne⟩ := hi
  obtain ⟨hc', hf'⟩ := support_lift hc hf
  have h1 := F.pair_factor (complexFamily_of hA) hU hN (fun _ => i) (fun _ => i) hc' hc' hf' hf'
  have hw : Fin.append (fun _ : Fin 1 => i) (fun _ : Fin 1 => i) = fun _ => i := by
    funext l
    induction l using Fin.addCases with
    | left l => rw [Fin.append_left]
    | right l => rw [Fin.append_right]
  have hv := TubeFamily.ordered_vanishes hf'
  have hvv := VanishesToInfiniteOrderOnCoincidence_osConjTensorProduct_of_tsupport_subset_orderedPositiveTimeRegion
    (d := 3) (lift f) (lift f) (hf'.trans (TubeFamily.timeOrdered_subset 1))
    (hf'.trans (TubeFamily.timeOrdered_subset 1))
  have e1 := family_eq_wordWick_mul_cS T S (fun _ => i) f
    (ZeroDiagonalSchwartz.ofClassical (d := 3) (lift f)) fun x => by
      rw [ZeroDiagonalSchwartz.coe_ofClassical_of_vanishes _ hv, lift_toPoints]
  have e2 := family_eq_wordWick_mul_cS T S (fun _ => i) (timeReflect f)
    (ZeroDiagonalSchwartz.ofClassical (SchwartzNPoint.osConj (d := 3) (lift f))) fun x => by
      rw [ZeroDiagonalSchwartz.coe_ofClassical_of_vanishes _ (vanishes_osConj hv)]
      show conj (lift f (timeReflectionN 3 (toPoints x))) = _
      rw [← toPoints_timeReflect, lift_toPoints, Complex.conj_ofReal]
      rfl
  have e3 := family_eq_wordWick_mul_cS T S (fun _ => i) g
    (ZeroDiagonalSchwartz.ofClassical (SchwartzNPoint.osConjTensorProduct (d := 3) (lift f) (lift f)))
    fun x => by
      rw [ZeroDiagonalSchwartz.coe_ofClassical_of_vanishes _ hvv, hg x]
      show SchwartzNPoint.osConj (d := 3) (lift f) (splitFirst 1 1 (toPoints x)) * lift f (splitLast 1 1 (toPoints x)) = _
      rw [osConj_split, ← toPoints_lastPoints, lift_toPoints, lift_toPoints, Complex.conj_ofReal,
        Complex.ofReal_mul]
  refine hne (Complex.ofReal_injective ?_)
  rw [hw] at h1
  rw [Complex.ofReal_mul, e1, e2, e3, h1, Fin.prod_univ_add]
  ring

end PhysProof.Bridge

end

noncomputable section

open scoped PhysProof.GNS.PosForm

open MeasureTheory OSReconstruction PhysProof.OSSchwartz Set Filter
open scoped SchwartzMap Topology

namespace PhysProof.Bridge

open PhysProof.GNS (WightmanData toPt)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {T : TensorType ι}

theorem measurePreserving_unWithLp (n : ℕ) : MeasurePreserving
    (MeasurableEquiv.piCongrRight fun _ : Fin n =>
      (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm) :=
  volume_preserving_pi fun _ : Fin n => PiLp.volume_preserving_ofLp (Fin 4)

theorem integral_unWithLp (n : ℕ) (φ : (Fin n → Gap.Pt) → ℂ) :
    ∫ x : Fin n → EuclideanSpace ℝ (Fin 4), φ (fun i => WithLp.equiv 2 (Fin 4 → ℝ) (x i)) =
      ∫ x : Fin n → Gap.Pt, φ x :=
  (measurePreserving_unWithLp n).integral_comp' φ

theorem integral_toPoints (n : ℕ) (φ : (Fin n → Gap.Pt) → ℂ) :
    ∫ x : Configuration n, φ (toPoints x) = ∫ x : Fin n → Gap.Pt, φ x :=
  ((FreeSchwinger.measurePreserving_pointsEquiv n).integral_comp' fun x =>
    φ fun i => WithLp.equiv 2 (Fin 4 → ℝ) (x i)).trans (integral_unWithLp n φ)

theorem imaginaryTime_eq {n : ℕ} (x : Configuration n) :
    imaginaryTime x = Gap.euclid (toPoints x) := by
  funext i μ
  unfold imaginaryTime Gap.euclid
  rw [toPoints_zero_eq_time]
  rfl

theorem tubeApproach_eq {n : ℕ} (ε : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin 4)) :
    tubeApproach ε x = Gap.cplx (fun i => WithLp.equiv 2 (Fin 4 → ℝ) (x i))
      (ε • fun i : Fin n => ((i : ℕ) : ℝ) • Gap.timeVec) := by
  funext i μ
  unfold tubeApproach Gap.cplx
  refine congrArg (fun z : ℂ => (WithLp.equiv 2 (Fin 4 → ℝ) (x i) μ : ℂ) + z) ?_
  show _ = ((ε * (((i : ℕ) : ℝ) * (Pi.single 0 1 : Fin 4 → ℝ) μ) : ℝ) : ℂ) * Complex.I
  by_cases h : μ = 0
  · subst h
    rw [ite_eq_left rfl, Pi.single_eq_same, mul_one, mul_comm ε]
  · rw [ite_eq_right h, Pi.single_eq_of_ne h, mul_zero, mul_zero, Complex.ofReal_zero, zero_mul]

theorem indexTime_mem (n : ℕ) :
    (fun i : Fin n => ((i : ℕ) : ℝ) • Gap.timeVec) ∈ Gap.orderedCone n := by
  intro i j hij
  have h : (0 : ℝ) < ((j : ℕ) : ℝ) - ((i : ℕ) : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hij)
  have h1 : (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)) • Gap.timeVec ∈ Gap.openCone :=
    Gap.smul_mem_openCone Gap.timeVec_mem h
  rw [sub_smul] at h1
  exact h1

theorem isFamilyContinuation {S : Family ι} (hA : FamilyOSAxioms T S) (F : TubeFamily T (cS T S))
    (hU : (F.data (complexFamily_of hA)).UniqueVacuum) (n : ℕ) (α : Fin n → ι) :
    IsFamilyContinuation T (WightmanData.theory (F.data_spectral (complexFamily_of hA)) hU) S n α
      (F.kernel n α) where
  holomorphic := F.holomorphic n α
  boundary_value f := by
    rw [WightmanData.smearedWightmanFunction_eq]
    refine (F.boundary n α _ (indexTime_mem n) _).congr fun ε => ?_
    rw [← integral_unWithLp]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [tubeApproach_eq, SchwartzMap.productTensor_apply]
    rfl
  euclidean_value f hf := by
    have ho : ∀ x, lift f x ≠ 0 → ∀ i j, i < j → x i 0 < x j 0 := by
      intro x hx i j hij
      have h1 := hf (ofPoints x) (fun h0 => hx (by rw [lift_apply, h0, Complex.ofReal_zero])) i j hij
      rwa [← toPoints_zero_eq_time, ← toPoints_zero_eq_time, toPoints_ofPoints] at h1
    have hv : _root_.VanishesToInfiniteOrderOnCoincidence (d := 3) (lift f) := by
      rintro k x ⟨i, j, hij, hx⟩
      refine TubeFamily.flatOff_of_ordered (lift f) ho k x fun hc => ?_
      rcases lt_or_gt_of_ne hij with h | h
      · exact (hc i j h).ne hx
      · exact (hc j i h).ne hx.symm
    let G : _root_.ZeroDiagonalSchwartz 3 n := ⟨lift f, hv⟩
    rw [family_eq_wordWick_mul_cS T S α f (ofEqualTime G) (lift_toPoints f),
      ← F.euclidean_ordered (complexFamily_of hA) α G ho, ← integral_toPoints]
    refine congrArg _ (integral_congr_ae (Eventually.of_forall fun x => ?_))
    simp only
    rw [imaginaryTime_eq, ← lift_toPoints]

end PhysProof.Bridge

end

noncomputable section

open MeasureTheory OSReconstruction PhysProof.OSSchwartz Set Filter
open scoped SchwartzMap Topology ContDiff

namespace PhysProof.Bridge

variable {ι : Type} [Fintype ι] [DecidableEq ι] {T : TensorType ι}

theorem integral_eq_of_tied {n : ℕ} {α : Fin n → ι} {S : Family ι} {F F' : (Fin n → Fin 4 → ℂ) → ℂ}
    (h : ∀ f : Test n, TimeOrdered f → ((S n α f : ℝ) : ℂ) =
      (∏ i, T.wick (α i)) * ∫ x : Configuration n, F (imaginaryTime x) * ((f x : ℝ) : ℂ))
    (h' : ∀ f : Test n, TimeOrdered f → ((S n α f : ℝ) : ℂ) =
      (∏ i, T.wick (α i)) * ∫ x : Configuration n, F' (imaginaryTime x) * ((f x : ℝ) : ℂ))
    (φ : (Fin n → Gap.Pt) → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ chron n) :
    ∫ x, F (Gap.euclid x) * (φ x : ℂ) = ∫ x, F' (Gap.euclid x) * (φ x : ℂ) := by
  have hcs : HasCompactSupport (φ ∘ toPointsCLE n) := hc.comp_homeomorph (toPointsCLE n).toHomeomorph
  let f : Test n := hcs.toSchwartzMap (hφ.comp (toPointsCLE n).contDiff)
  have hf : TimeOrdered f := by
    intro x hx i j hij
    have h1 : toPoints x ∈ chron n := hs (subset_tsupport _ hx)
    have h2 := h1 i j hij
    rwa [toPoints_zero_eq_time, toPoints_zero_eq_time] at h2
  have hw : (∏ i, T.wick (α i)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => by
    unfold TensorType.wick; split_ifs <;> simp
  have h3 := mul_left_cancel₀ hw ((h f hf).symm.trans (h' f hf))
  have key : ∀ G : (Fin n → Fin 4 → ℂ) → ℂ, ∫ x : Configuration n, G (imaginaryTime x) * ((f x : ℝ) : ℂ)
      = ∫ x, G (Gap.euclid x) * (φ x : ℂ) := fun G => by
    rw [← integral_toPoints]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [imaginaryTime_eq]; rfl
  rwa [key, key] at h3

theorem continuation_unique {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    {qft : WightmanTheory ι H} {qft' : WightmanTheory ι H'} {S : Family ι} {n : ℕ} {α : Fin n → ι}
    {F F' : (Fin n → Fin 4 → ℂ) → ℂ}
    (h : IsFamilyContinuation T qft S n α F) (h' : IsFamilyContinuation T qft' S n α F') :
    EqOn F F' (orderedTube n) ∧ ∀ f : Fin n → PhysProof.SchwartzSpace4,
      smearedWightmanFunction qft (List.ofFn fun i => (α i, f i)) =
        smearedWightmanFunction qft' (List.ofFn fun i => (α i, f i)) := by
  have hE : EqOn F F' (orderedTube n) := by
    refine eqOn_orderedTube h.holomorphic h'.holomorphic fun f hc hs => ?_
    have hce : ∀ G : (Fin n → Fin 4 → ℂ) → ℂ, DifferentiableOn ℂ G (orderedTube n) →
        ContinuousOn (fun x => G (Gap.euclid x)) (chron n) := fun G hG => by
      refine hG.continuousOn.comp ?_ fun x hx => euclid_mem_orderedTube hx
      have : Continuous (Gap.euclid (n := n)) := by
        refine continuous_pi fun i => continuous_pi fun μ => ?_
        unfold Gap.euclid
        split_ifs <;> fun_prop
      exact this.continuousOn
    have hint : ∀ (G : (Fin n → Fin 4 → ℂ) → ℂ) (L : ℂ →L[ℝ] ℝ), DifferentiableOn ℂ G (orderedTube n) →
        Integrable fun x => G (Gap.euclid x) * ((L (f x) : ℝ) : ℂ) := fun G L hG => by
      have hcl : HasCompactSupport fun x => ((L (f x) : ℝ) : ℂ) :=
        hc.comp_left (g := fun z => ((L z : ℝ) : ℂ)) (by simp)
      have hsl : tsupport (fun x => ((L (f x) : ℝ) : ℂ)) ⊆ tsupport f :=
        closure_mono fun x hx h0 => hx (by simp [h0])
      refine Continuous.integrable_of_hasCompactSupport ?_ hcl.mul_left
      refine ContinuousOn.continuous_of_tsupport_subset (s := chron n) ?_ (isOpen_chron n)
        ((tsupport_mul_subset_right).trans (hsl.trans hs))
      exact (hce G hG).mul (by fun_prop)
    have hsplit : ∀ G : (Fin n → Fin 4 → ℂ) → ℂ, DifferentiableOn ℂ G (orderedTube n) →
        ∫ x, G (Gap.euclid x) * f x = (∫ x, G (Gap.euclid x) * ((Complex.reCLM (f x) : ℝ) : ℂ)) +
          Complex.I * ∫ x, G (Gap.euclid x) * ((Complex.imCLM (f x) : ℝ) : ℂ) := fun G hG => by
      rw [← integral_const_mul, ← integral_add (hint G _ hG) ((hint G _ hG).const_mul _)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [Complex.reCLM_apply, Complex.imCLM_apply]
      conv_lhs => rw [← Complex.re_add_im (f x)]
      ring
    have hL : ∀ L : ℂ →L[ℝ] ℝ, ∫ x, F (Gap.euclid x) * ((L (f x) : ℝ) : ℂ) =
        ∫ x, F' (Gap.euclid x) * ((L (f x) : ℝ) : ℂ) := fun L =>
      integral_eq_of_tied h.euclidean_value h'.euclidean_value (fun x => L (f x))
        (L.contDiff.comp (f.smooth ⊤)) (hc.comp_left (map_zero L))
        ((closure_mono (Function.support_comp_subset (map_zero L) f)).trans hs)
    rw [hsplit F h.holomorphic, hsplit F' h'.holomorphic, hL, hL]
  refine ⟨hE, fun f => ?_⟩
  refine tendsto_nhds_unique (h.boundary_value f) ((h'.boundary_value f).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [hE]
  rw [tubeApproach_eq]
  have hε' : (0:ℝ) < ε := hε
  rw [mem_orderedTube_iff]
  intro i j hij
  have h1 := Gap.smul_mem_openCone (indexTime_mem n i j hij) hε'
  refine (congrArg (· ∈ Gap.openCone) (funext fun μ => ?_)).mp h1
  simp [Gap.cplx, mul_sub]

end PhysProof.Bridge

end

noncomputable section

open scoped PhysProof.GNS.PosForm

open MeasureTheory PhysProof.OSSchwartz Set Filter
open scoped Topology

namespace PhysProof.Bridge

open PhysProof.GNS (WightmanData)
open PhysProof.Spin (IsLorentz complexify wickMatrix lorentzRep)
open PhysProof.FockAntiunitary (poincareCoverTopology)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure IsLorentzForm (T : TensorType ι) (ρ : Matrix (Fin 4) (Fin 4) ℂ → Matrix ι ι ℂ) : Prop where
  polynomial : ∃ p : ι → ι → MvPolynomial (Fin 4 × Fin 4) ℂ, ∀ Λ i j,
    ρ Λ i j = MvPolynomial.eval (fun e => Λ e.1 e.2) (p i j)
  map_one : ρ 1 = 1
  map_mul : ∀ Λ Λ', IsLorentz Λ → IsLorentz Λ' → ρ (Λ * Λ') = ρ Λ * ρ Λ'
  euclidean : ∀ (R : Rotation) i j,
    ρ (wickMatrix * complexify (R : Matrix (Fin 4) (Fin 4) ℝ) * wickMatrix⁻¹) i j =
      starRingEnd ℂ (T.wick i) * (T.rep R i j : ℂ) * T.wick j

theorem IsLorentzForm.unique {T : TensorType ι} {ρ ρ' : Matrix (Fin 4) (Fin 4) ℂ → Matrix ι ι ℂ}
    (h : IsLorentzForm T ρ) (h' : IsLorentzForm T ρ') {Λ : Matrix (Fin 4) (Fin 4) ℂ}
    (hΛ : IsLorentz Λ) : ρ Λ = ρ' Λ := by
  obtain ⟨p, hp⟩ := h.polynomial
  obtain ⟨p', hp'⟩ := h'.polynomial
  ext i j
  have h1 : ∀ X, MvPolynomial.eval (Spin.entries X)
      (Spin.precompose wickMatrix wickMatrix⁻¹ (p i j - p' i j)) =
        ρ (wickMatrix * X * wickMatrix⁻¹) i j - ρ' (wickMatrix * X * wickMatrix⁻¹) i j := fun X => by
    rw [Spin.eval_precompose, map_sub, hp, hp']
    rfl
  have h2 := Spin.eval_eq_zero_of_real (fun R hR => by
    have h3 : R ∈ Matrix.orthogonalGroup (Fin 4) ℝ :=
      (Matrix.mem_orthogonalGroup_iff' (Fin 4) ℝ).mpr hR.orthogonal
    rw [h1]
    exact sub_eq_zero.mpr ((h.euclidean ⟨R, h3⟩ i j).trans (h'.euclidean ⟨R, h3⟩ i j).symm))
    hΛ.toEuclidean
  have h4 : wickMatrix * Spin.toEuclidean Λ * wickMatrix⁻¹ = Λ := by
    calc _ = (wickMatrix * wickMatrix⁻¹) * Λ * (wickMatrix * wickMatrix⁻¹) := by
          simp only [Spin.toEuclidean, Matrix.mul_assoc]
      _ = Λ := by rw [Spin.wickMatrix_mul_inv, Matrix.one_mul, Matrix.mul_one]
  rw [h1, h4] at h2
  exact sub_eq_zero.mp h2

theorem isLorentzForm (T : TensorType ι) : IsLorentzForm T (lorentzRep T) where
  polynomial := Spin.lorentzRep_polynomial T
  map_one := Spin.lorentzRep_one T
  map_mul _ _ := Spin.lorentzRep_mul T
  euclidean := Spin.lorentzRep_rotation T

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

structure IsReconstruction (T : TensorType ι) (S : Family ι) (Δ : ℝ) (qft : WightmanTheory ι H) :
    Prop where
  hermitian : ∃ hF : HermitianCyclicFields qft, hF.starIndex = id
  nontrivial : qft.isNontrivial
  massGap : qft.hasMassGap Δ
  spin : ∃ ρ, IsLorentzForm T ρ ∧ ∀ A i j,
    qft.spinRep A i j = ρ (complexify ((sl2c_to_lorentz A)⁻¹).val) i j
  continuous_rep : ∀ ψ : H, Continuous fun g : PoincareCover => qft.poincareRep g ψ
  vacuum_unique : ∀ ψ : H, (∀ a : MinkowskiSpace, qft.poincareRep (a, 1) ψ = ψ) →
    ∃ c : ℂ, ψ = c • qft.vacuum
  continuation : ∀ (n : ℕ) (α : Fin n → ι), ∃ F, IsFamilyContinuation T qft S n α F ∧
    ∀ K : Set (Fin n → Fin 4 → ℝ), IsCompact K →
      (∀ y ∈ K, (fun i μ => (y i μ : ℂ) * Complex.I) ∈ orderedTube n) →
        ∃ (C : ℝ) (M : ℕ), ∀ x : Fin n → Fin 4 → ℝ, ∀ y ∈ K,
          ‖F fun i μ => (x i μ : ℂ) + (y i μ : ℂ) * Complex.I‖ ≤ C * (1 + ‖x‖) ^ M

theorem IsReconstruction.hasReconstructedFamily {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : TensorType ι} {S : Family ι} {Δ : ℝ}
    {qft : WightmanTheory ι H} (h : IsReconstruction T S Δ qft) : HasReconstructedFamily T S Δ :=
  have ⟨hF, _⟩ := h.hermitian
  ⟨H, inferInstance, inferInstance, inferInstance, qft, ⟨hF⟩, h.nontrivial, h.massGap,
    fun n α => have ⟨F, hF, _⟩ := h.continuation n α; ⟨F, hF⟩⟩

theorem IsReconstruction.expectation_unique {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H'] {T : TensorType ι} {S : Family ι} {Δ Δ' : ℝ}
    {qft : WightmanTheory ι H} {qft' : WightmanTheory ι H'} (h : IsReconstruction T S Δ qft)
    (h' : IsReconstruction T S Δ' qft') (n : ℕ) (α : Fin n → ι) (f : Fin n → SchwartzSpace4) :
    smearedWightmanFunction qft (List.ofFn fun i => (α i, f i)) =
      smearedWightmanFunction qft' (List.ofFn fun i => (α i, f i)) :=
  have ⟨_, hF, _⟩ := h.continuation n α
  have ⟨_, hF', _⟩ := h'.continuation n α
  (continuation_unique hF hF').2 f

theorem continuous_spin (T : TensorType ι) (i j : ι) : Continuous fun A => Spin.spin T A i j := by
  obtain ⟨p, hp⟩ := Spin.lorentzRep_polynomial T
  have h : Continuous fun A : SL2C => ((sl2c_to_lorentz A)⁻¹).val := by
    simp only [← map_inv]
    exact GNS.continuous_lorentz_val.comp continuous_inv
  simp only [Spin.spin, hp]
  refine (MvPolynomial.continuous_eval (p i j)).comp (continuous_pi fun e => ?_)
  exact Complex.continuous_ofReal.comp (h.matrix_elem e.1 e.2)

theorem orderedCone_of_tube {n : ℕ} {y : Fin n → Fin 4 → ℝ}
    (hy : (fun i μ => (y i μ : ℂ) * Complex.I) ∈ orderedTube n) : y ∈ Gap.orderedCone n := by
  intro i j hij
  have h := hy i j hij
  have h1 : ∀ μ, ((y j μ : ℂ) * Complex.I - (y i μ : ℂ) * Complex.I).im = y j μ - y i μ :=
    fun μ => by simp
  simp only [h1] at h
  exact h

theorem exists_reconstruction (T : TensorType ι) (S : Family ι) (Δ : ℝ) (hΔ : 0 < Δ)
    (hA : FamilyOSAxioms T S) (hC : FamilyExponentialClustering S Δ)
    (hi : ∃ i, ConnectedTwoPointAt S i) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (qft : WightmanTheory ι H), IsReconstruction T S Δ qft := by
  obtain ⟨i, hi⟩ := hi
  have h := complexFamily_of hA
  obtain ⟨F⟩ := exists_tubeFamily_of h
  have hS := F.data_spectral h
  let L := F.link h (complexClustering_of T hC)
  have hU : (F.data h).UniqueVacuum := Gap.uniqueVacuum hS hΔ L
  have hN := isNontrivial_of hA F hU hi
  refine ⟨(F.data h).Space, inferInstance, inferInstance, inferInstance, WightmanData.theory hS hU,
    { hermitian := WightmanData.exists_hermitianCyclicFields hS hU (F.data_entireBoost h)
      nontrivial := hN
      massGap := Gap.hasMassGap hS hΔ L hU hN
      spin := ⟨lorentzRep T, isLorentzForm T, fun _ _ _ => rfl⟩
      continuous_rep := (F.data h).continuous_rep_joint (continuous_spin T)
      vacuum_unique := Gap.uniqueVacuum_translation hS hΔ L
      continuation := fun n α => ⟨F.kernel n α, isFamilyContinuation hA F hU n α,
        fun K hK hKC => F.growth n α K hK fun y hy => orderedCone_of_tube (hKC y hy)⟩ }⟩

end PhysProof.Bridge

end

section

namespace PhysProof.Bridge

theorem familyReconstruction : OSSchwartz.FamilyReconstruction := by
  intro ι _ _ T S Δ hΔ hA hC hi
  obtain ⟨H, _, _, _, qft, h⟩ := exists_reconstruction T S Δ hΔ hA hC hi
  exact h.hasReconstructedFamily

end PhysProof.Bridge

end

noncomputable section

open PhysProof.OSSchwartz

namespace PhysProof.Bridge

theorem hasReconstructedTheory (S : Hierarchy) (Δ : ℝ) (hΔ : 0 < Δ) (hS : OSAxioms S)
    (hgap : HasExponentialClustering S Δ) (hc : HasConnectedTwoPoint S) :
    HasReconstructedTheory S Δ :=
  familyReconstruction.oneField S Δ hΔ hS hgap hc

theorem freeField_hasReconstructedTheory (m : ℝ) (hm : 0 < m) :
    HasReconstructedTheory (FreeSchwinger.hierarchy m hm) m :=
  have h := FreeSchwinger.freeField_meets_reconstruction_hypotheses m hm
  hasReconstructedTheory _ m hm h.1 h.2.1 h.2.2

theorem freeField_hasReconstructedFamily (m : ℝ) (hm : 0 < m) :
    HasReconstructedFamily scalarType (FreeSchwinger.hierarchy m hm).toFamily m :=
  have h := FreeSchwinger.freeField_family_meets_reconstruction_hypotheses m hm
  familyReconstruction Unit scalarType _ m hm h.1 h.2.1 h.2.2

end PhysProof.Bridge

end
