import PhysProof.Physics.QFT.Reconstruction.EnergyDamping
import OSReconstruction.SCV.TotallyRealIdentity
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! Mass Gap from Euclidean Clustering — Exponential decay of the Euclidean correlations at rate Δ leaves no energy between zero and Δ and one translation-invariant vector. -/

noncomputable section

open scoped PhysProof.GNS.PosForm

open scoped SchwartzMap ComplexConjugate InnerProductSpace ContDiff
open Set Filter Topology MeasureTheory

namespace PhysProof.Gap

open PhysProof.GNS (NTest WightmanData Word revWord)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def euclid {n : ℕ} (x : Fin n → Pt) : Fin n → CPt :=
  fun i μ => if μ = 0 then (x i 0 : ℂ) * Complex.I else (x i μ : ℂ)

def reflectRev {n : ℕ} (x : Fin n → Pt) : Fin n → Pt :=
  fun i μ => if μ = 0 then -x (Fin.rev i) 0 else x (Fin.rev i) μ

def delay {n : ℕ} (t : ℝ) (y : Fin n → Pt) : Fin n → Pt :=
  fun i μ => y i μ + if μ = 0 then t else 0

def timeOrdered (n : ℕ) : Set (Fin n → Pt) :=
  {x | (∀ i, 0 < x i 0) ∧ ∀ i j, i < j → x i 0 < x j 0}

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure EuclideanLink (D : WightmanData ι) (Δ : ℝ) where
  F : (n : ℕ) → (Fin n → ι) → (Fin n → CPt) → ℂ
  continuation : Continuation D F
  cluster : ∀ (m n : ℕ) (α : Fin m → ι) (β : Fin n → ι) (f : NTest m) (g : NTest n),
    HasCompactSupport f → HasCompactSupport g → tsupport f ⊆ timeOrdered m →
      tsupport g ⊆ timeOrdered n → ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
        ‖(∫ x : Fin m → Pt, ∫ y : Fin n → Pt, conj (f x) * g y *
            F (m + n) (Fin.append (revWord α) β)
              (Fin.append (euclid (reflectRev x)) (euclid (delay t y)))) -
          conj (∫ x : Fin m → Pt, f x * F m α (euclid x)) *
            ∫ y : Fin n → Pt, g y * F n β (euclid y)‖ ≤ C * Real.exp (-(Δ * t))

theorem continuous_euclid (n : ℕ) : Continuous (euclid (n := n)) := by
  refine continuous_pi fun i => continuous_pi fun μ => ?_
  unfold euclid
  split_ifs <;> fun_prop

theorem isOpen_timeOrdered (n : ℕ) : IsOpen (timeOrdered n) := by
  have h : timeOrdered n = (⋂ i, {x | 0 < x i 0}) ∩ ⋂ i, ⋂ j, ⋂ (_ : i < j), {x | x i 0 < x j 0} := by
    ext x
    simp [timeOrdered]
  rw [h]
  exact (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (by fun_prop)).inter
    (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => isOpen_lt (by fun_prop) (by fun_prop))

theorem nonempty_timeOrdered (n : ℕ) : (timeOrdered n).Nonempty :=
  ⟨fun i _ => (i : ℝ) + 1, fun i => by positivity, fun i j hij => by
    show (i : ℝ) + 1 < (j : ℝ) + 1
    exact add_lt_add_left (Nat.cast_lt.mpr hij) 1⟩

theorem euclid_mem {n : ℕ} {x : Fin n → Pt} (hx : x ∈ timeOrdered n) : euclid x ∈ tube n := by
  rw [mem_tube]
  intro k
  let s : ℝ := x k 0 - if h : 0 < k.1 then x ⟨k.1 - 1, by omega⟩ 0 else 0
  have hs : 0 < s := by
    show 0 < x k 0 - _
    split_ifs with h
    · exact sub_pos.mpr (hx.2 _ _ (Fin.lt_def.mpr (by show k.1 - 1 < k.1; omega)))
    · rw [sub_zero]
      exact hx.1 k
  refine (congrArg (· ∈ openCone) (funext fun μ => ?_)).mp (smul_mem_openCone timeVec_mem hs)
  show s * timeVec μ = gapL k _ μ
  rw [gapL_apply]
  simp only [fl_ix, euclid, timeVec, s]
  by_cases h1 : 0 < k.1 <;> by_cases h2 : μ = 0 <;> simp [h1, h2]

theorem join_euclid {m n : ℕ} (x : Fin m → Pt) (z : Fin n → CPt) :
    Vectors.join (euclid x) z = Fin.append (euclid (reflectRev x)) z := by
  refine congrArg (Fin.append · z) (funext fun i => funext fun μ => ?_)
  by_cases h : μ = 0 <;> simp [euclid, reflectRev, h]

theorem addTime_euclid {n : ℕ} (y : Fin n → Pt) (t : ℝ) :
    addTime (euclid y) (t * Complex.I) = euclid (delay t y) := by
  funext i μ
  by_cases h : μ = 0
  · simp [addTime, euclid, delay, h, add_mul]
  · simp [addTime, euclid, delay, h]

namespace Vectors

theorem eq_zero_of_euclid {n : ℕ} {f : (Fin n → CPt) → ℂ} (hf : DifferentiableOn ℂ f (tube n))
    (h : ∀ x ∈ timeOrdered n, f (euclid x) = 0) : ∀ z ∈ tube n, f z = 0 := by
  let R : ℂ → (Fin n → CPt) →ₗ[ℂ] (Fin n → CPt) := fun c =>
    { toFun := fun z i μ => if μ = 0 then z i 0 * c else z i μ
      map_add' := fun z w => by
        funext i μ
        by_cases h : μ = 0 <;> simp [h, add_mul]
      map_smul' := fun a z => by
        funext i μ
        by_cases h : μ = 0 <;> simp [h, mul_assoc] }
  have hR : ∀ z, R Complex.I (R (-Complex.I) z) = z := fun z => by
    funext i μ
    by_cases h : μ = 0 <;> simp [R, h, mul_assoc]
  have hc : Continuous (R Complex.I) := (R Complex.I).continuous_of_finiteDimensional
  have hd : Differentiable ℂ (R Complex.I) :=
    (⟨R Complex.I, hc⟩ : (Fin n → CPt) →L[ℂ] (Fin n → CPt)).differentiable
  obtain ⟨x0, hx0⟩ := nonempty_timeOrdered n
  have hconv : Convex ℝ (R Complex.I ⁻¹' tube n) :=
    (convex_tube n).linear_preimage ((R Complex.I).restrictScalars ℝ)
  intro z hz
  have key := SCV.identity_theorem_totally_real_product (D := R Complex.I ⁻¹' tube n)
    ((isOpen_tube n).preimage hc)
    ⟨⟨SCV.realToComplexProduct x0, show R Complex.I _ ∈ tube n from euclid_mem hx0⟩, hconv.isPreconnected⟩
    (hf.comp hd.differentiableOn fun w hw => hw) (isOpen_timeOrdered n) ⟨x0, hx0⟩
    (fun x hx => show R Complex.I _ ∈ tube n from euclid_mem hx) (fun x hx => h x hx) (R (-Complex.I) z)
    (by rw [mem_preimage, hR]; exact hz)
  exact (congrArg f (hR z)).symm.trans key

variable (D : WightmanData ι)

def bump {n : ℕ} (β : Fin n → ι) (g : NTest n) (y : Fin n → Pt) : D.Space := g y • ev D β (euclid y)

theorem continuous_bump {n : ℕ} (β : Fin n → ι) {g : NTest n} (hg : tsupport g ⊆ timeOrdered n) :
    Continuous (bump D β g) := by
  refine ContinuousOn.continuous_of_tsupport_subset (s := timeOrdered n) ?_ (isOpen_timeOrdered n)
    ((tsupport_smul_subset_left _ _).trans hg)
  exact g.continuous.continuousOn.smul ((continuousOn_ev D β).comp
    (continuous_euclid n).continuousOn fun y hy => euclid_mem hy)

theorem integrable_bump {n : ℕ} (β : Fin n → ι) {g : NTest n} (hc : HasCompactSupport g)
    (hg : tsupport g ⊆ timeOrdered n) : Integrable (bump D β g) := by
  have : (volume : Measure (Fin n → Pt)).IsAddHaarMeasure :=
    Measure.instIsAddHaarMeasureForallVolumeOfMeasurableAddOfSigmaFinite
  exact (continuous_bump D β hg).integrable_of_hasCompactSupport hc.smul_right

def smeared {n : ℕ} (β : Fin n → ι) (g : NTest n) : D.Space := ∫ y, bump D β g y

variable {D}

theorem inner_smeared {n : ℕ} (β : Fin n → ι) {g : NTest n} (hc : HasCompactSupport g)
    (hg : tsupport g ⊆ timeOrdered n) (χ : D.Space) :
    ⟪χ, smeared D β g⟫_ℂ = ∫ y, g y * ⟪χ, ev D β (euclid y)⟫_ℂ := by
  rw [smeared, ← integral_inner (integrable_bump D β hc hg)]
  simp only [bump, inner_smul_right]

theorem inner_eq_zero_of_smeared (hS : D.Spectral) {n : ℕ} (β : Fin n → ι) (χ : D.Space)
    (h : ∀ g : NTest n, HasCompactSupport g → tsupport g ⊆ timeOrdered n →
      ⟪χ, smeared D β g⟫_ℂ = 0) (f : NTest n) : ⟪χ, D.vecSingle ⟨n, β⟩ f⟫_ℂ = 0 := by
  have : (volume : Measure (Fin n → Pt)).IsAddHaarMeasure :=
    Measure.instIsAddHaarMeasureForallVolumeOfMeasurableAddOfSigmaFinite
  have hd := differentiableOn_inner_ev hS β χ
  have hcont : ContinuousOn (fun y => ⟪χ, ev D β (euclid y)⟫_ℂ) (timeOrdered n) :=
    hd.continuousOn.comp (continuous_euclid n).continuousOn fun y hy => euclid_mem hy
  refine inner_eq_zero_of_tube hS β χ (eq_zero_of_euclid hd ?_) f
  have hae := (isOpen_timeOrdered n).ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    (hcont.locallyIntegrableOn (isOpen_timeOrdered n).measurableSet) (fun g hg hgc hgs => by
      have hgc' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
      have hg' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := Complex.ofRealCLM.contDiff.comp hg
      have hs : tsupport (Complex.ofRealCLM ∘ g) ⊆ timeOrdered n :=
        (closure_mono (Function.support_comp_subset (map_zero _) g)).trans hgs
      have h1 := h (hgc'.toSchwartzMap hg') hgc' hs
      rw [inner_smeared β hgc' hs] at h1
      refine Eq.trans (integral_congr_ae (Eventually.of_forall fun y => ?_)) h1
      exact Complex.real_smul)
  exact Measure.eqOn_open_of_ae_eq (g := fun _ => 0)
    ((ae_restrict_iff' (isOpen_timeOrdered n).measurableSet).mpr hae) (isOpen_timeOrdered n) hcont
    continuousOn_const

end Vectors

end PhysProof.Gap

end

noncomputable section

open scoped PhysProof.GNS.PosForm

open scoped SchwartzMap ComplexConjugate InnerProductSpace
open Set Filter Topology MeasureTheory

namespace PhysProof.Gap

open PhysProof.GNS (NTest WightmanData Word revWord vacuumTest vacuumTest_apply)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : WightmanData ι}

namespace Vectors

variable (D) in
def base : D.Space := ev D (Fin.elim0 : Fin 0 → ι) (0 : Fin 0 → CPt)

theorem mem_tube_zero (z : Fin 0 → CPt) : z ∈ tube 0 := by
  rw [mem_tube]
  exact fun k => k.elim0

theorem base_eq : ∃ c : ℂ, base D = c • D.vacuumVec := by
  let φ : NTest 0 := fourInv 0 (psi (gaps1 0) (flC 0 (0 : Fin 0 → CPt)))
  refine ⟨φ 0, ?_⟩
  have h : φ = φ 0 • vacuumTest := by
    ext x
    rw [smul_apply, vacuumTest_apply, smul_eq_mul, mul_one, Subsingleton.elim x 0]
  show D.vecSingle GNS.emptyWord φ = φ 0 • D.vecSingle GNS.emptyWord vacuumTest
  rw [← map_smul, ← h]

omit [Fintype ι] [DecidableEq ι] in
theorem congr_word {F : (n : ℕ) → (Fin n → ι) → (Fin n → CPt) → ℂ} {N n : ℕ} (h : N = n)
    (β : Fin n → ι) (z : Fin n → CPt) : F N (β ∘ Fin.cast h) (z ∘ Fin.cast h) = F n β z := by
  subst h
  rfl

theorem inner_base (hS : D.Spectral) {F : (n : ℕ) → (Fin n → ι) → (Fin n → CPt) → ℂ}
    (hF : Continuation D F) {n : ℕ} (β : Fin n → ι) {z : Fin n → CPt} (hz : z ∈ tube n) :
    ⟪base D, ev D β z⟫_ℂ = F n β z := by
  rw [base, inner_ev hS hF _ β (mem_tube_zero _) hz, join,
    Fin.append_left_nil _ _ rfl, Fin.append_left_nil _ _ rfl]
  exact congr_word (F := F) (Nat.zero_add n) β z

theorem norm_base (hS : D.Spectral) {F : (n : ℕ) → (Fin n → ι) → (Fin n → CPt) → ℂ}
    (hF : Continuation D F) : ‖base D‖ = 1 := by
  have h1 : ⟪base D, base D⟫_ℂ = F 0 Fin.elim0 0 := inner_base hS hF _ (mem_tube_zero _)
  have h2 := hF.boundary 0 Fin.elim0 0 (fun i => i.elim0) vacuumTest
  rw [D.normalized, vacuumTest_apply] at h2
  have h3 : ∀ ε : ℝ, ∫ x : Fin 0 → Pt, F 0 Fin.elim0 (cplx x (ε • 0)) * vacuumTest x =
      F 0 Fin.elim0 0 := fun ε => by
    have h4 : ∀ x : Fin 0 → Pt, F 0 Fin.elim0 (cplx x (ε • 0)) * vacuumTest x = F 0 Fin.elim0 0 :=
      fun x => by rw [vacuumTest_apply, mul_one, Subsingleton.elim (cplx x (ε • 0)) 0]
    simp only [h4, integral_const, measureReal_def]
    simp [volume_pi]
  simp only [h3] at h2
  have h5 := tendsto_nhds_unique tendsto_const_nhds h2
  rw [h5, inner_self_eq_norm_sq_to_K] at h1
  have h6 : ‖base D‖ ^ 2 = 1 :=
    Complex.ofReal_injective (by rw [Complex.ofReal_pow, Complex.ofReal_one]; exact h1)
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h6

theorem base_invariant (hS : D.Spectral) (a : Pt) : D.rep (GNS.shift a) (base D) = base D :=
  (rep_ev hS _ a (mem_tube_zero _)).trans (congrArg (ev D _) (Subsingleton.elim _ _))

theorem damp_smeared (hS : D.Spectral) {J : CommutingGroups.Joint D.group}
    (hJ : ∀ (S : Set (Fin 4 → ℝ)) (hS : MeasurableSet S), S ⊆ forwardLightConeᶜ →
      J.pvm.proj S hS = OrthogonalProjection.zero) {n : ℕ} (β : Fin n → ι) {g : NTest n}
    (hc : HasCompactSupport g) (hg : tsupport g ⊆ timeOrdered n) {t : ℝ} (ht : 0 < t)
    (χ : D.Space) : ⟪χ, damp J.pvm ht.le (smeared D β g)⟫_ℂ =
      ∫ y, g y * ⟪χ, ev D β (euclid (delay t y))⟫_ℂ := by
  rw [← damp_symm, inner_smeared β hc hg]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ tsupport g
  · show _ * _ = _ * _
    rw [damp_symm, damp_ev hS hJ β (euclid_mem (hg hy)) ht, addTime_euclid]
  · show _ * _ = _ * _
    rw [image_eq_zero_of_notMem_tsupport hy, zero_mul, zero_mul]

theorem delay_mem {n : ℕ} {y : Fin n → Pt} (hy : y ∈ timeOrdered n) {t : ℝ} (ht : 0 < t) :
    delay t y ∈ timeOrdered n :=
  ⟨fun i => add_pos (hy.1 i) ht, fun i j hij => add_lt_add_left (hy.2 i j hij) t⟩

theorem inner_damp_smeared (hS : D.Spectral) {F : (n : ℕ) → (Fin n → ι) → (Fin n → CPt) → ℂ}
    (hF : Continuation D F) {J : CommutingGroups.Joint D.group}
    (hJ : ∀ (S : Set (Fin 4 → ℝ)) (hS : MeasurableSet S), S ⊆ forwardLightConeᶜ →
      J.pvm.proj S hS = OrthogonalProjection.zero) {n : ℕ} (β : Fin n → ι) {g : NTest n}
    (hc : HasCompactSupport g) (hg : tsupport g ⊆ timeOrdered n) {t : ℝ} (ht : 0 < t) :
    ⟪smeared D β g, damp J.pvm ht.le (smeared D β g)⟫_ℂ =
      ∫ x : Fin n → Pt, ∫ y : Fin n → Pt, conj (g x) * g y *
        F (n + n) (Fin.append (revWord β) β)
          (Fin.append (euclid (reflectRev x)) (euclid (delay t y))) := by
  rw [← inner_conj_symm, inner_smeared β hc hg, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show conj (g x * _) = _
  by_cases hx : x ∈ tsupport g
  · rw [map_mul, inner_conj_symm, damp_smeared hS hJ β hc hg ht, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ tsupport g
    · show _ * (_ * _) = _
      rw [inner_ev hS hF β β (euclid_mem (hg hx)) (euclid_mem (delay_mem (hg hy) ht)),
        join_euclid]
      exact (mul_assoc _ _ _).symm
    · simp only [image_eq_zero_of_notMem_tsupport hy, zero_mul, mul_zero]
  · simp only [image_eq_zero_of_notMem_tsupport hx, zero_mul, map_zero, integral_zero]

end Vectors

open Vectors

theorem low_energy_rank_one (hS : D.Spectral) {Δ : ℝ} (hΔ : 0 < Δ) (L : EuclideanLink D Δ)
    {J : CommutingGroups.Joint D.group}
    (hJ : ∀ (S : Set (Fin 4 → ℝ)) (hS : MeasurableSet S), S ⊆ forwardLightConeᶜ →
      J.pvm.proj S hS = OrthogonalProjection.zero) (χ : D.Space) :
    (J.pvm.proj (lowSet Δ) (measurableSet_lowSet Δ)).toClm χ = ⟪base D, χ⟫_ℂ • base D := by
  let P := J.pvm.proj (lowSet Δ) (measurableSet_lowSet Δ)
  let e := base D
  have he : ‖e‖ = 1 := norm_base hS L.continuation
  have he0 : J.pvm.scalarMeasure e {p | p 0 ≠ 0} = 0 :=
    energy_null_of_invariant hJ fun a => base_invariant hS _
  have hPe : P.toClm e = e := proj_low_of_fixed _ he0 hΔ
  have hfix : ∀ {t : ℝ} (ht : 0 < t), damp J.pvm ht.le e = e := fun ht =>
    (damp_ev hS hJ _ (mem_tube_zero _) ht).trans (congrArg (ev D _) (Subsingleton.elim _ _))
  have hsm : ∀ {n : ℕ} (β : Fin n → ι) (g : NTest n), HasCompactSupport g →
      tsupport g ⊆ timeOrdered n →
        P.toClm (smeared D β g) = ⟪e, smeared D β g⟫_ℂ • e := fun {n} β g hc hg => by
    obtain ⟨C, hC⟩ := L.cluster n n β β g g hc hc hg hg
    have h1 : ⟪e, smeared D β g⟫_ℂ = ∫ y, g y * L.F n β (euclid y) := by
      rw [inner_smeared β hc hg]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ tsupport g
      · exact congrArg (g y * ·) (inner_base hS L.continuation β (euclid_mem (hg hy)))
      · simp only [image_eq_zero_of_notMem_tsupport hy, zero_mul]
    have h2 := proj_eq_zero_of_null J.pvm (measurableSet_lowSet Δ)
      (low_null_of_decay J.pvm (smeared D β g - ⟪e, smeared D β g⟫_ℂ • e) hΔ fun t ht => by
        rw [damped_part J.pvm he ht.le (hfix ht),
          inner_damp_smeared hS L.continuation hJ β hc hg ht, h1]
        exact hC t ht.le)
    rw [map_sub, map_smul] at h2
    exact (sub_eq_zero.mp h2).trans (congrArg _ hPe)
  let χ' := P.toClm χ - ⟪e, χ⟫_ℂ • e
  have h3 : ∀ v : D.Space, ⟪χ', v⟫_ℂ = ⟪χ, P.toClm v - ⟪e, v⟫_ℂ • e⟫_ℂ := fun v => by
    simp only [χ', inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_conj_symm, P.self_adjoint]
    ring
  have h4 : χ' = 0 := by
    refine D.dense_span_vecSingle.eq_zero_of_inner_left (𝕜 := ℂ) fun v hv => ?_
    refine Submodule.span_induction (p := fun v _ => ⟪χ', v⟫_ℂ = 0) ?_ (inner_zero_right _)
      (fun a b _ _ ha hb => by rw [inner_add_right, ha, hb, add_zero])
      (fun c a _ ha => by rw [inner_smul_right, ha, mul_zero]) hv
    rintro _ ⟨_, ⟨⟨n, β⟩, rfl⟩, f, rfl⟩
    exact inner_eq_zero_of_smeared hS β χ' (fun g hc hg => by
      rw [h3, hsm β g hc hg, sub_self, inner_zero_right]) f
  exact sub_eq_zero.mp h4

theorem uniqueVacuum_translation (hS : D.Spectral) {Δ : ℝ} (hΔ : 0 < Δ) (L : EuclideanLink D Δ)
    (ψ : D.Space) (hψ : ∀ a : Pt, D.rep (GNS.shift a) ψ = ψ) : ∃ c : ℂ, ψ = c • D.vacuumVec := by
  obtain ⟨J, hJ⟩ := WightmanData.exists_joint_cone hS
  have h1 : J.pvm.scalarMeasure ψ {p | p 0 ≠ 0} = 0 := energy_null_of_invariant hJ fun a => hψ _
  have h2 := low_energy_rank_one hS hΔ L hJ ψ
  rw [proj_low_of_fixed _ h1 hΔ] at h2
  obtain ⟨c, hc⟩ := base_eq (D := D)
  refine ⟨⟪base D, ψ⟫_ℂ * c, h2.trans ?_⟩
  rw [mul_smul]
  exact congrArg _ hc

theorem uniqueVacuum (hS : D.Spectral) {Δ : ℝ} (hΔ : 0 < Δ) (L : EuclideanLink D Δ) :
    D.UniqueVacuum := fun ψ hψ => uniqueVacuum_translation hS hΔ L ψ fun _ => hψ _

theorem energy_gap (hS : D.Spectral) {Δ : ℝ} (hΔ : 0 < Δ) (L : EuclideanLink D Δ)
    (hU : D.UniqueVacuum) (S : Set ℝ) (hSm : MeasurableSet S) (hSΔ : S ⊆ Ioo 0 Δ) :
    (WightmanData.theory hS hU).spectralMeasureH.pvm.proj S hSm = OrthogonalProjection.zero := by
  let J := (WightmanData.exists_joint_cone hS).choose
  have hJ := (WightmanData.exists_joint_cone hS).choose_spec
  have hT : MeasurableSet ((fun p : Fin 4 → ℝ => p 0) ⁻¹' S) := measurable_pi_apply 0 hSm
  let Q := J.pvm.proj _ hT
  refine OrthogonalProjection.ext (ContinuousLinearMap.ext fun χ => ?_)
  show Q.toClm χ = 0
  have he0 : J.pvm.scalarMeasure (base D) {p | p 0 ≠ 0} = 0 :=
    energy_null_of_invariant hJ fun a => base_invariant hS _
  have h1 : Q.toClm (base D) = 0 :=
    proj_eq_zero_of_null _ hT (measure_mono_null (fun p hp => (hSΔ hp).1.ne') he0)
  have h2 := J.pvm.proj_inter _ _ (measurableSet_lowSet Δ) hT
  have h3 : lowSet Δ ∩ (fun p : Fin 4 → ℝ => p 0) ⁻¹' S = (fun p : Fin 4 → ℝ => p 0) ⁻¹' S :=
    inter_eq_right.mpr fun p hp => (hSΔ hp).2
  rw [J.pvm.proj_congr h3 _ hT] at h2
  have h4 : Q.toClm χ = (J.pvm.proj (lowSet Δ) (measurableSet_lowSet Δ)).toClm (Q.toClm χ) :=
    congrArg (fun T : D.Space →L[ℂ] D.Space => T χ) h2
  rw [h4, low_energy_rank_one hS hΔ L hJ, ← Q.self_adjoint, h1, inner_zero_left, zero_smul]

theorem hasMassGap (hS : D.Spectral) {Δ : ℝ} (hΔ : 0 < Δ) (L : EuclideanLink D Δ)
    (hU : D.UniqueVacuum) (hN : (WightmanData.theory hS hU).isNontrivial) :
    (WightmanData.theory hS hU).hasMassGap Δ := by
  refine ⟨hΔ, energy_gap hS hΔ L hU, fun h0 => ?_⟩
  let J := (WightmanData.exists_joint_cone hS).choose
  have hJ := (WightmanData.exists_joint_cone hS).choose_spec
  obtain ⟨c, hc⟩ := base_eq (D := D)
  have hT : MeasurableSet ((fun p : Fin 4 → ℝ => p 0) ⁻¹' Ici Δ) := measurable_pi_apply 0 measurableSet_Ici
  have h1 : J.pvm.proj _ hT = OrthogonalProjection.zero := h0
  have h2 : ∀ χ : D.Space, χ = (⟪base D, χ⟫_ℂ * c) • D.vacuumVec := fun χ => by
    have h3 := BorelPVM4.proj_compl J.pvm hT χ
    have h4 : ((fun p : Fin 4 → ℝ => p 0) ⁻¹' Ici Δ)ᶜ = lowSet Δ := by
      ext p
      exact not_le (a := Δ) (b := p 0)
    rw [h1, J.pvm.proj_congr h4 _ (measurableSet_lowSet Δ), low_energy_rank_one hS hΔ L hJ] at h3
    rw [mul_smul, ← hc]
    exact (h3.trans (sub_zero χ)).symm
  obtain ⟨α, f, hf⟩ := hN
  exact hf ⟨_, Subtype.ext (h2 _)⟩

end PhysProof.Gap

end
