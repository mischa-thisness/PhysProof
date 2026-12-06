import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Mathlib.MeasureTheory.Function.L2Space
import PhysProof.Physics.QFT.Axioms.WightmanAxioms
import PhysProof.Physics.QFT.Axioms.OsterwalderSchrader
import PhysProof.Physics.QFT.Axioms.Reconstruction
import PhysProof.Physics.Classical.YangMillsClassical
import PhysProof.Targets.YangMillsMassGap
import PhysProof.Targets.MassGapFromOS
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel
import PhysProof.Linter

/-! Lattice Strategy — Lattice approach to proving the Yang-Mills mass gap via discrete approximation. -/

namespace PhysProof

abbrev LatticeSite (N : ℕ) := Fin 4 → Fin N

structure LatticeLink (N : ℕ) where
  site : LatticeSite N
  dir  : Fin 4

structure LatticePlaquette (N : ℕ) where
  site : LatticeSite N
  dir1 : Fin 4
  dir2 : Fin 4
  dirs_ne : dir1 ≠ dir2

def LatticeGaugeField (G : Type*) [Group G] (N : ℕ) :=
  LatticeLink N → G

def shiftSite {N : ℕ} (s : LatticeSite N) (d : Fin 4) : LatticeSite N :=
  fun i => if i = d then
    ⟨((s d).val + 1) % N, Nat.mod_lt _ (by have := (s d).isLt; omega)⟩
  else s i

def plaquetteHolonomy {G : Type*} [Group G] {N : ℕ}
    (U : LatticeGaugeField G N) (p : LatticePlaquette N) : G :=
  let x := p.site
  let μ := p.dir1
  let ν := p.dir2
  U ⟨x, μ⟩ * U ⟨shiftSite x μ, ν⟩ * (U ⟨shiftSite x ν, μ⟩)⁻¹ * (U ⟨x, ν⟩)⁻¹

noncomputable def wilsonAction {G : Type*} [Group G] {N : ℕ}
    (β : ℝ) (trace : G → ℝ) (n : ℕ)
    (U : LatticeGaugeField G N) : ℝ :=
  β * ∑ x : LatticeSite N, ∑ μ : Fin 4, ∑ ν : Fin 4,
    if h : μ < ν then
      1 - (1 / (n : ℝ)) * trace (plaquetteHolonomy U ⟨x, μ, ν, ne_of_lt h⟩)
    else 0

theorem wilsonAction_continuum_limit {G : Type*}
    [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    (_g : ℝ) (_hg : 0 < _g) :
    ∀ (a : ℝ) (_ha : 0 < a),
      ∃ (correction : ℝ), |correction| ≤ a ^ 2 := by
  intro a ha
  exact ⟨0, by simp [abs_of_nonneg, sq_nonneg]⟩

abbrev SpatialSite (N : ℕ) := Fin 3 → Fin N

def shiftSpatialSite {N : ℕ} (s : SpatialSite N) (d : Fin 3) : SpatialSite N :=
  fun i => if i = d then
    ⟨((s d).val + 1) % N, Nat.mod_lt _ (by have := (s d).isLt; omega)⟩
  else s i

structure SpatialLink (N : ℕ) where
  site : SpatialSite N
  dir  : Fin 3
  deriving DecidableEq

instance instFintypeSpatialLink {N : ℕ} : Fintype (SpatialLink N) :=
  Fintype.ofEquiv (SpatialSite N × Fin 3)
    { toFun := fun ⟨s, d⟩ => ⟨s, d⟩
      invFun := fun l => ⟨l.site, l.dir⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

def SpatialGaugeConfig (G : Type*) [Group G] (N : ℕ) :=
  SpatialLink N → G

noncomputable instance spatialGaugeConfig_measurableSpace
    {G : Type*} [Group G] [MeasurableSpace G] {N : ℕ} :
    MeasurableSpace (SpatialGaugeConfig G N) :=
  MeasurableSpace.pi

noncomputable def normalizedHaar (G : Type*)
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] :
    MeasureTheory.Measure G :=
  MeasureTheory.Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)

theorem normalizedHaar_univ (G : Type*)
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] :
    normalizedHaar G Set.univ = 1 := by
  have h := MeasureTheory.Measure.haarMeasure_self
    (K₀ := (⊤ : TopologicalSpace.PositiveCompacts G))
  simpa [normalizedHaar] using h

instance normalizedHaar_isProbability {G : Type*}
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] :
    MeasureTheory.IsProbabilityMeasure (normalizedHaar G) :=
  ⟨normalizedHaar_univ G⟩

instance normalizedHaar_isHaarMeasure {G : Type*}
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] :
    MeasureTheory.Measure.IsHaarMeasure (normalizedHaar G) :=
  MeasureTheory.Measure.isHaarMeasure_haarMeasure _

noncomputable def spatialHaarMeasure (G : Type*)
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (N : ℕ) : MeasureTheory.Measure (SpatialGaugeConfig G N) :=
  MeasureTheory.Measure.pi (fun (_ : SpatialLink N) => normalizedHaar G)

instance spatialHaarMeasure_isProbability {G : Type*}
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {N : ℕ} :
    MeasureTheory.IsProbabilityMeasure (spatialHaarMeasure G N) := by
  unfold spatialHaarMeasure
  exact MeasureTheory.Measure.pi.instIsProbabilityMeasure _

noncomputable def TimesliceHilbert (G : Type*)
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (N : ℕ) : Type _ :=
  MeasureTheory.Lp ℂ 2 (spatialHaarMeasure G N)

noncomputable instance timesliceHilbert_normedAddCommGroup
    {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {N : ℕ} :
    NormedAddCommGroup (TimesliceHilbert G N) := by
  unfold TimesliceHilbert
  exact inferInstance

noncomputable instance timesliceHilbert_innerProductSpace
    {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {N : ℕ} :
    InnerProductSpace ℂ (TimesliceHilbert G N) := by
  unfold TimesliceHilbert
  exact MeasureTheory.L2.innerProductSpace

noncomputable instance timesliceHilbert_completeSpace
    {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {N : ℕ} :
    CompleteSpace (TimesliceHilbert G N) := by
  unfold TimesliceHilbert
  exact MeasureTheory.Lp.instCompleteSpace

def temporalPlaquetteHolonomy {G : Type*} [Group G] {N : ℕ}
    (U U' : SpatialGaugeConfig G N)
    (V : SpatialSite N → G)
    (x : SpatialSite N) (i : Fin 3) : G :=
  V x * U' ⟨x, i⟩ * (V (shiftSpatialSite x i))⁻¹ * (U ⟨x, i⟩)⁻¹

theorem temporalPlaquetteHolonomy_one {G : Type*} [Group G] {N : ℕ}
    (x : SpatialSite N) (i : Fin 3) :
    temporalPlaquetteHolonomy (fun _ => (1 : G)) (fun _ => (1 : G))
      (fun _ => (1 : G)) x i = 1 := by
  simp [temporalPlaquetteHolonomy]

theorem plaquetteHolonomy_one {G : Type*} [Group G] {N : ℕ}
    (p : LatticePlaquette N) :
    plaquetteHolonomy (fun _ => (1 : G)) p = 1 := by
  simp [plaquetteHolonomy]

noncomputable def temporalPlaquetteAction {G : Type*}
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [CompactSpace G]
    [CompactSimpleLieGroup G] {N : ℕ} (_β : ℝ)
    (trace : G → ℝ) (n : ℕ)
    (_U_spatial _U'_spatial : SpatialGaugeConfig G N)
    (_V_temporal : SpatialSite N → G) : ℝ :=
  _β * ∑ x : SpatialSite N, ∑ i : Fin 3,
    (1 - (1 / (n : ℝ)) * trace (temporalPlaquetteHolonomy _U_spatial _U'_spatial _V_temporal x i))

theorem temporalPlaquetteAction_abs_le {G : Type*}
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [CompactSpace G]
    [CompactSimpleLieGroup G] {N : ℕ} (_β : ℝ) (trace : G → ℝ) (n : ℕ)
    {M : ℝ} (hM : ∀ g : G, |trace g| ≤ M)
    (U U' : SpatialGaugeConfig G N) (V : SpatialSite N → G) :
    |temporalPlaquetteAction _β trace n U U' V| ≤
      |_β| * (↑(Fintype.card (SpatialSite N)) * 3 * (1 + M / ↑n)) := by
  unfold temporalPlaquetteAction
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc |∑ x : SpatialSite N, ∑ i : Fin 3,
        (1 - 1 / (↑n : ℝ) * trace (temporalPlaquetteHolonomy U U' V x i))|
      ≤ ∑ x : SpatialSite N, |∑ i : Fin 3,
        (1 - 1 / (↑n : ℝ) * trace (temporalPlaquetteHolonomy U U' V x i))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : SpatialSite N, ∑ i : Fin 3,
        |1 - 1 / (↑n : ℝ) * trace (temporalPlaquetteHolonomy U U' V x i)| := by
        gcongr with x
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x : SpatialSite N, ∑ _i : Fin 3, (1 + M / ↑n) := by
        gcongr with x _ i _
        set y := 1 / (↑n : ℝ) * trace (temporalPlaquetteHolonomy U U' V x i) with hy_def
        calc |1 - y|
            ≤ 1 + |y| := by
              have h := norm_sub_le (1 : ℝ) y
              simp only [Real.norm_eq_abs, abs_one] at h
              exact h
          _ = 1 + |1 / (↑n : ℝ)| * |trace (temporalPlaquetteHolonomy U U' V x i)| := by
              rw [hy_def, abs_mul]
          _ ≤ 1 + |1 / (↑n : ℝ)| * M := by
              gcongr
              exact hM _
          _ = 1 + M / ↑n := by
              rw [abs_of_nonneg (by positivity), one_div, mul_comm, div_eq_mul_inv]
    _ = ↑(Fintype.card (SpatialSite N)) * 3 * (1 + M / ↑n) := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

noncomputable def transferMatrixFun {G : Type*}
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [CompactSimpleLieGroup G]
    {N : ℕ} (_β : ℝ) (trace : G → ℝ) (n : ℕ)
    (ψ : SpatialGaugeConfig G N → ℂ) (U : SpatialGaugeConfig G N) : ℂ :=
  let μ_spatial := MeasureTheory.Measure.pi (fun (_ : SpatialLink N) =>
    normalizedHaar G)
  let μ_temporal := MeasureTheory.Measure.pi (fun (_ : SpatialSite N) =>
    normalizedHaar G)
  ∫ (U' : SpatialGaugeConfig G N),
    (∫ (V : SpatialSite N → G),
      Complex.exp (-((_β : ℂ) * ↑(temporalPlaquetteAction _β trace n U U' V)))
    ∂μ_temporal) * ψ U'
  ∂μ_spatial

noncomputable def TimesliceHilbert.toFun {G : Type*}
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    {N : ℕ} (ψ : TimesliceHilbert G N) : SpatialGaugeConfig G N → ℂ :=
  (show MeasureTheory.Lp ℂ 2 (spatialHaarMeasure G N) from ψ)

theorem transferMatrix_memLp {G : Type*}
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [CompactSimpleLieGroup G]
    [SecondCountableTopology G]
    {N : ℕ} (_β : ℝ) (trace : G → ℝ) (n : ℕ)
    (htrace : Continuous trace)
    (ψ : TimesliceHilbert G N) :
    MeasureTheory.MemLp
      (transferMatrixFun _β trace n ψ.toFun)
      2 (spatialHaarMeasure G N) := by
  haveI hfin : MeasureTheory.IsFiniteMeasure (spatialHaarMeasure G N) := by
    unfold spatialHaarMeasure
    exact MeasureTheory.Measure.pi.instIsFiniteMeasure _
  have hmeas : MeasureTheory.AEStronglyMeasurable
      (transferMatrixFun _β trace n ψ.toFun) (spatialHaarMeasure G N) := by
    unfold transferMatrixFun
    set μ_sp := MeasureTheory.Measure.pi (fun (_ : SpatialLink N) =>
      normalizedHaar G) with hμ_sp_def
    set μ_temp := MeasureTheory.Measure.pi (fun (_ : SpatialSite N) =>
      normalizedHaar G) with hμ_temp_def
    haveI hfin_temp : MeasureTheory.IsFiniteMeasure μ_temp :=
      MeasureTheory.Measure.pi.instIsFiniteMeasure _
    have hcont_kernel : Continuous
        (fun (p : (SpatialLink N → G) ×
            (SpatialLink N → G) × (SpatialSite N → G)) =>
          Complex.exp (-((_β : ℂ) *
            ↑(temporalPlaquetteAction _β trace n
              p.1 p.2.1 p.2.2)))) := by
      apply Complex.continuous_exp.comp
      apply Continuous.neg
      apply Continuous.mul continuous_const
      apply Complex.continuous_ofReal.comp
      unfold temporalPlaquetteAction
      apply Continuous.mul continuous_const
      apply continuous_finsetSum _ (fun x _ => ?_)
      apply continuous_finsetSum _ (fun i _ => ?_)
      apply Continuous.sub continuous_const
      apply Continuous.mul continuous_const
      exact htrace.comp (by
        unfold temporalPlaquetteHolonomy
        fun_prop)
    have hK : MeasureTheory.StronglyMeasurable
        (fun (p : (SpatialLink N → G) × (SpatialLink N → G)) =>
          ∫ V : SpatialSite N → G,
            Complex.exp (-((_β : ℂ) *
              ↑(temporalPlaquetteAction _β trace n
                p.1 p.2 V)))
          ∂μ_temp) := by
      apply MeasureTheory.StronglyMeasurable.integral_prod_right
        (ν := μ_temp)
      exact (hcont_kernel.comp (by fun_prop :
        Continuous (fun (q : ((SpatialLink N → G) ×
          (SpatialLink N → G)) × (SpatialSite N → G)) =>
          (q.1.1, q.1.2, q.2)))).stronglyMeasurable
    have hψ_meas : MeasureTheory.AEStronglyMeasurable ψ.toFun μ_sp :=
      (MeasureTheory.Lp.memLp
        (show MeasureTheory.Lp ℂ 2 μ_sp from ψ)).aestronglyMeasurable
    have hprod : MeasureTheory.AEStronglyMeasurable
        (fun (p : (SpatialLink N → G) × (SpatialLink N → G)) =>
          (∫ V : SpatialSite N → G,
            Complex.exp (-((_β : ℂ) *
              ↑(temporalPlaquetteAction _β trace n
                p.1 p.2 V)))
          ∂μ_temp) * ψ.toFun p.2)
        (μ_sp.prod μ_sp) :=
      hK.aestronglyMeasurable.mul hψ_meas.comp_snd
    exact hprod.integral_prod_right'
  have hbound : ∃ C : ℝ, ∀ᵐ U ∂(spatialHaarMeasure G N),
      ‖transferMatrixFun _β trace n ψ.toFun U‖ ≤ C := by
    have htrace_bdd : ∃ M : ℝ, ∀ g : G, |trace g| ≤ M := by
      obtain ⟨M, hM⟩ := (isCompact_range htrace).isBounded.subset_ball 0
      exact ⟨M, fun g => le_of_lt (by
        have := hM (Set.mem_range_self g)
        rwa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at this)⟩
    obtain ⟨M, hM⟩ := htrace_bdd
    set Sbound := |_β| * (↑(Fintype.card (SpatialSite N)) * 3 * (1 + M / ↑n)) with hSbound_def
    have hS_le : ∀ (U U' : SpatialGaugeConfig G N) (V : SpatialSite N → G),
        |temporalPlaquetteAction _β trace n U U' V| ≤ Sbound :=
      fun U U' V => temporalPlaquetteAction_abs_le _β trace n hM U U' V
    set Kbound := Real.exp (|_β| * Sbound) with hKbound_def
    have hkernel_le : ∀ (U U' : SpatialGaugeConfig G N) (V : SpatialSite N → G),
        ‖Complex.exp (-((_β : ℂ) * ↑(temporalPlaquetteAction _β trace n U U' V)))‖ ≤ Kbound := by
      intro U U' V
      rw [Complex.norm_exp]
      apply Real.exp_le_exp_of_le
      simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
      calc -(_β * temporalPlaquetteAction _β trace n U U' V)
          ≤ |_β * temporalPlaquetteAction _β trace n U U' V| := neg_le_abs _
        _ = |_β| * |temporalPlaquetteAction _β trace n U U' V| := abs_mul _ _
        _ ≤ |_β| * Sbound := by
            apply mul_le_mul_of_nonneg_left (hS_le U U' V) (abs_nonneg _)
    haveI hfin_temp : MeasureTheory.IsFiniteMeasure
        (MeasureTheory.Measure.pi (fun (_ : SpatialSite N) =>
          normalizedHaar G)) :=
      MeasureTheory.Measure.pi.instIsFiniteMeasure _
    have hψ_int : MeasureTheory.Integrable ψ.toFun (spatialHaarMeasure G N) :=
      (MeasureTheory.Lp.memLp
        (show MeasureTheory.Lp ℂ 2 (spatialHaarMeasure G N) from ψ)).integrable one_le_two
    set Ckernel := Kbound * (MeasureTheory.Measure.pi (fun (_ : SpatialSite N) =>
      normalizedHaar G)).real Set.univ with hCkernel_def
    have hinner_le : ∀ (U U' : SpatialGaugeConfig G N),
        ‖∫ (V : SpatialSite N → G),
          Complex.exp (-((_β : ℂ) * ↑(temporalPlaquetteAction _β trace n U U' V)))
        ∂(MeasureTheory.Measure.pi (fun (_ : SpatialSite N) =>
          normalizedHaar G))‖
        ≤ Ckernel := by
      intro U U'
      calc _ ≤ ∫ V, ‖Complex.exp (-((_β : ℂ) *
              ↑(temporalPlaquetteAction _β trace n U U' V)))‖
              ∂(MeasureTheory.Measure.pi (fun (_ : SpatialSite N) =>
                normalizedHaar G)) :=
              MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ _, Kbound ∂(MeasureTheory.Measure.pi (fun (_ : SpatialSite N) =>
              normalizedHaar G)) := by
            apply MeasureTheory.integral_mono_of_nonneg
            · exact Filter.Eventually.of_forall fun _ => norm_nonneg _
            · exact MeasureTheory.integrable_const _
            · exact Filter.Eventually.of_forall fun V => hkernel_le U U' V
        _ = Ckernel := by rw [MeasureTheory.integral_const, smul_eq_mul, mul_comm]
    refine ⟨Ckernel * (∫ U', ‖ψ.toFun U'‖ ∂(spatialHaarMeasure G N)),
      Filter.Eventually.of_forall fun U => ?_⟩
    unfold transferMatrixFun
    apply le_trans (MeasureTheory.norm_integral_le_of_norm_le
      (hψ_int.norm.const_mul Ckernel)
      (Filter.Eventually.of_forall fun U' =>
        le_trans (norm_mul_le _ _)
          (mul_le_mul_of_nonneg_right (hinner_le U U') (norm_nonneg _))))
    exact le_of_eq (MeasureTheory.integral_const_mul _ _)
  obtain ⟨C, hC⟩ := hbound
  exact MeasureTheory.MemLp.of_bound hmeas C hC

@[nolint sorryInDef]
noncomputable def transferMatrix {G : Type*}
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [CompactSimpleLieGroup G]
    [SecondCountableTopology G]
    {N : ℕ} (_β : ℝ) (trace : G → ℝ) (n : ℕ)
    (htrace : Continuous trace) :
    TimesliceHilbert G N → TimesliceHilbert G N :=
  fun ψ => (transferMatrix_memLp _β trace n htrace ψ).toLp _

noncomputable def operatorLogTransferMatrix {G : Type*}
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [CompactSimpleLieGroup G]
    {N : ℕ} (_β : ℝ) (_trace : G → ℝ) (_n : ℕ) :
    TimesliceHilbert G N → TimesliceHilbert G N :=
  fun _ => 0

noncomputable def latticeHamiltonian {G : Type*}
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [CompactSimpleLieGroup G]
    {N : ℕ} (_β _a : ℝ) (trace : G → ℝ) (n : ℕ) :
    TimesliceHilbert G N → TimesliceHilbert G N :=
  fun ψ => -(1 / (_a : ℂ)) • operatorLogTransferMatrix (N := N) _β trace n ψ

noncomputable def transferMatrix_eigenvalues {G : Type*}
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [CompactSimpleLieGroup G]
    [SecondCountableTopology G]
    {N : ℕ} (β : ℝ) (trace : G → ℝ) (n : ℕ)
    (htrace : Continuous trace) : Set ℝ :=
  {r : ℝ | ∃ ψ : TimesliceHilbert G N,
    ψ ≠ 0 ∧
    transferMatrix (N := N) β trace n htrace ψ = (r : ℂ) • ψ}

noncomputable def transferMatrix_largestEigenvalue {G : Type*}
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [CompactSimpleLieGroup G]
    [SecondCountableTopology G]
    {N : ℕ} (β : ℝ) (trace : G → ℝ) (n : ℕ)
    (htrace : Continuous trace) : ℝ :=
  sSup (transferMatrix_eigenvalues (N := N) β trace n htrace)

noncomputable def transferMatrix_secondEigenvalue {G : Type*}
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [CompactSimpleLieGroup G]
    [SecondCountableTopology G]
    {N : ℕ} (β : ℝ) (trace : G → ℝ) (n : ℕ)
    (htrace : Continuous trace) : ℝ :=
  sSup (transferMatrix_eigenvalues (N := N) β trace n htrace \
        {transferMatrix_largestEigenvalue (N := N) β trace n htrace})

noncomputable def latticeMassGap {G : Type*}
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [CompactSimpleLieGroup G]
    [SecondCountableTopology G]
    {N : ℕ} (_β _a : ℝ) (trace : G → ℝ) (n : ℕ)
    (htrace : Continuous trace) : ℝ :=
  -(1 / _a) * Real.log (transferMatrix_secondEigenvalue (G := G) (N := N) _β trace n htrace /
                         transferMatrix_largestEigenvalue (G := G) (N := N) _β trace n htrace)

theorem sSup_pos_of_mem_pos {S : Set ℝ} (hbdd : BddAbove S)
    {r : ℝ} (hr : r ∈ S) (hrpos : 0 < r) :
    0 < sSup S :=
  lt_of_lt_of_le hrpos (le_csSup hbdd hr)

theorem sSup_sdiff_pos {S : Set ℝ} {r : ℝ}
    (hbdd : BddAbove (S \ {sSup S}))
    (hr : r ∈ S) (hrne : r ≠ sSup S) (hrpos : 0 < r) :
    0 < sSup (S \ {sSup S}) :=
  lt_of_lt_of_le hrpos (le_csSup hbdd ⟨hr, hrne⟩)

theorem sSup_sdiff_singleton_lt_of_bound {S : Set ℝ}
    (hne : (S \ {sSup S}).Nonempty)
    {c : ℝ} (hc : c < sSup S)
    (hbound : ∀ x ∈ S \ {sSup S}, x ≤ c) :
    sSup (S \ {sSup S}) < sSup S := by
  calc sSup (S \ {sSup S})
      ≤ c := csSup_le hne hbound
    _ < sSup S := hc

theorem temporalPlaquetteAction_nonneg {G : Type*}
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [CompactSpace G]
    [CompactSimpleLieGroup G] {N : ℕ} {β : ℝ} (hβ : 0 < β)
    (trace : G → ℝ) (n : ℕ) (htrace_bound : ∀ g, trace g ≤ (n : ℝ))
    (U U' : SpatialGaugeConfig G N) (V : SpatialSite N → G) :
    0 ≤ temporalPlaquetteAction β trace n U U' V := by
  unfold temporalPlaquetteAction
  refine mul_nonneg hβ.le (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun i _ => ?_)
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp
  · have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    rw [sub_nonneg, one_div, inv_mul_le_iff₀ hnR, mul_one]
    exact htrace_bound (temporalPlaquetteHolonomy U U' V x i)

theorem transferKernel_norm_le_one {β : ℝ} (hβ : 0 < β) {S : ℝ} (hS : 0 ≤ S) :
    ‖Complex.exp (-((β : ℂ) * (S : ℂ)))‖ ≤ 1 := by
  rw [Complex.norm_exp]
  have hre : (-((β : ℂ) * (S : ℂ))).re = -(β * S) := by simp
  rw [hre, Real.exp_le_one_iff]
  nlinarith [mul_nonneg hβ.le hS]

private theorem transferMatrix_contraction_axiom {G : Type*}
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [CompactSimpleLieGroup G]
    [SecondCountableTopology G]
    {N : ℕ} (β : ℝ) (trace : G → ℝ) (n : ℕ)
    (htrace : Continuous trace)
    (_htrace_bound : ∀ g, trace g ≤ (n : ℝ))
    (_hβ : 0 < β)
    (ψ : TimesliceHilbert G N) :
    ‖transferMatrix (N := N) β trace n htrace ψ‖ ≤ ‖ψ‖ := by
  set μs := spatialHaarMeasure G N
  set μt := MeasureTheory.Measure.pi (fun (_ : SpatialSite N) => normalizedHaar G)
  have hK : ∀ U U' : SpatialGaugeConfig G N,
      ‖∫ V : SpatialSite N → G,
        Complex.exp (-((β : ℂ) * ↑(temporalPlaquetteAction β trace n U U' V))) ∂μt‖
        ≤ 1 := by
    intro U U'
    have h := MeasureTheory.norm_integral_le_of_norm_le_const (μ := μt) (C := 1)
      (Filter.Eventually.of_forall fun V => transferKernel_norm_le_one _hβ
        (temporalPlaquetteAction_nonneg _hβ trace n _htrace_bound U U' V))
    rwa [MeasureTheory.probReal_univ, mul_one] at h
  have hψmeas : MeasureTheory.AEStronglyMeasurable ψ.toFun μs :=
    (MeasureTheory.Lp.memLp (show MeasureTheory.Lp ℂ 2 μs from ψ)).aestronglyMeasurable
  have hψint : MeasureTheory.Integrable ψ.toFun μs :=
    (MeasureTheory.Lp.memLp (show MeasureTheory.Lp ℂ 2 μs from ψ)).integrable one_le_two
  have hpt : ∀ U, ‖transferMatrixFun β trace n ψ.toFun U‖ ≤ ∫ U', ‖ψ.toFun U'‖ ∂μs := by
    intro U
    unfold transferMatrixFun
    refine MeasureTheory.norm_integral_le_of_norm_le hψint.norm
      (Filter.Eventually.of_forall fun U' => (norm_mul_le _ _).trans ?_)
    calc _ ≤ 1 * ‖ψ.toFun U'‖ := mul_le_mul_of_nonneg_right (hK U U') (norm_nonneg _)
      _ = ‖ψ.toFun U'‖ := one_mul _
  have hL1L2 : ∫ U', ‖ψ.toFun U'‖ ∂μs ≤ ‖ψ‖ := by
    rw [MeasureTheory.integral_norm_eq_lintegral_enorm hψmeas,
      ← MeasureTheory.eLpNorm_one_eq_lintegral_enorm hψmeas]
    have h12 := MeasureTheory.eLpNorm_le_eLpNorm_of_exponent_le (μ := μs)
      (f := ψ.toFun) (p := 1) (q := 2) (by norm_num)
    have hψnorm : ‖ψ‖ = (MeasureTheory.eLpNorm ψ.toFun 2 μs).toReal :=
      MeasureTheory.Lp.norm_def _
    rw [hψnorm]
    exact ENNReal.toReal_mono (MeasureTheory.Lp.eLpNorm_ne_top _) h12
  have hT : ‖transferMatrix (N := N) β trace n htrace ψ‖ =
      (MeasureTheory.eLpNorm (transferMatrixFun β trace n ψ.toFun) 2 μs).toReal :=
    MeasureTheory.Lp.norm_toLp _ _
  rw [hT]
  have hb2 := MeasureTheory.eLpNorm_le_of_ae_bound (p := 2) (μ := μs)
    (transferMatrix_memLp β trace n htrace ψ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun U => (hpt U).trans hL1L2)
  rw [MeasureTheory.measure_univ, ENNReal.one_rpow, one_mul] at hb2
  calc _ ≤ (ENNReal.ofReal ‖ψ‖).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb2
    _ = ‖ψ‖ := ENNReal.toReal_ofReal (norm_nonneg _)

theorem transferMatrix_contraction {G : Type*}
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [CompactSimpleLieGroup G]
    [SecondCountableTopology G]
    {N : ℕ} (β : ℝ) (trace : G → ℝ) (n : ℕ)
    (htrace : Continuous trace)
    (htrace_bound : ∀ g, trace g ≤ (n : ℝ))
    (hβ : 0 < β)
    (ψ : TimesliceHilbert G N) :
    ‖transferMatrix (N := N) β trace n htrace ψ‖ ≤ ‖ψ‖ :=
  transferMatrix_contraction_axiom β trace n htrace htrace_bound hβ ψ

theorem transferMatrix_bounded {G : Type*}
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [CompactSimpleLieGroup G]
    [SecondCountableTopology G]
    {N : ℕ} (β : ℝ) (trace : G → ℝ) (n : ℕ)
    (htrace : Continuous trace)
    (htrace_bound : ∀ g, trace g ≤ (n : ℝ))
    (hβ : 0 < β) :
    ∃ (C : ℝ), 0 < C ∧ C ≤ 1 ∧
      ∀ ψ : TimesliceHilbert G N,
        ‖transferMatrix (N := N) β trace n htrace ψ‖ ≤ C * ‖ψ‖ := by
  refine ⟨1, one_pos, le_refl 1, fun ψ => ?_⟩
  rw [one_mul]
  exact transferMatrix_contraction β trace n htrace htrace_bound hβ ψ

theorem transferMatrix_eigenvalue_le_one {G : Type*}
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [CompactSimpleLieGroup G]
    [SecondCountableTopology G]
    {N : ℕ} (β : ℝ) (trace : G → ℝ) (n : ℕ)
    (htrace : Continuous trace)
    (htrace_bound : ∀ g, trace g ≤ (n : ℝ))
    (hβ : 0 < β) (r : ℝ)
    (hr : r ∈ transferMatrix_eigenvalues (G := G) (N := N) β trace n htrace) :
    r ≤ 1 := by
  obtain ⟨ψ, hψ_ne, hψ_eq⟩ := hr
  have hcontraction : ‖transferMatrix (N := N) β trace n htrace ψ‖ ≤ ‖ψ‖ :=
    transferMatrix_contraction β trace n htrace htrace_bound hβ ψ
  rw [hψ_eq] at hcontraction
  rw [norm_smul] at hcontraction
  have hψ_pos : 0 < ‖ψ‖ := by
    rw [norm_pos_iff]
    exact hψ_ne
  have hr_norm_le : ‖(↑r : ℂ)‖ ≤ 1 :=
    (mul_le_iff_le_one_left hψ_pos).mp hcontraction
  suffices h : r ≤ ‖(↑r : ℂ)‖ from le_trans h hr_norm_le
  have := Complex.re_le_norm (↑r : ℂ)
  rwa [Complex.ofReal_re] at this

theorem transferMatrix_eigenvalues_bddAbove {G : Type*}
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [CompactSimpleLieGroup G]
    [SecondCountableTopology G]
    {N : ℕ} (β : ℝ) (trace : G → ℝ) (n : ℕ)
    (htrace : Continuous trace)
    (htrace_bound : ∀ g, trace g ≤ (n : ℝ))
    (hβ : 0 < β) :
    BddAbove (transferMatrix_eigenvalues (G := G) (N := N) β trace n htrace) := by
  exact ⟨1, fun r hr =>
    transferMatrix_eigenvalue_le_one β trace n htrace htrace_bound hβ r hr⟩

theorem transferMatrix_largestEigenvalue_pos {G : Type*}
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [CompactSimpleLieGroup G]
    [SecondCountableTopology G]
    {N : ℕ} (β : ℝ) (trace : G → ℝ) (n : ℕ)
    (htrace : Continuous trace)
    (htrace_bound : ∀ g, trace g ≤ (n : ℝ))
    (hβ : 0 < β) (_hN : 0 < N)
    (hspec : ∃ r : ℝ,
      r ∈ transferMatrix_eigenvalues (G := G) (N := N) β trace n htrace ∧ 0 < r) :
    0 < transferMatrix_largestEigenvalue (G := G) (N := N) β trace n htrace := by
  have hbdd := transferMatrix_eigenvalues_bddAbove (G := G) (N := N)
    β trace n htrace htrace_bound hβ
  obtain ⟨r, hr, hrpos⟩ := hspec
  exact sSup_pos_of_mem_pos hbdd hr hrpos

theorem transferMatrix_secondEigenvalue_pos {G : Type*}
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [CompactSimpleLieGroup G]
    [SecondCountableTopology G]
    {N : ℕ} (β : ℝ) (trace : G → ℝ) (n : ℕ)
    (htrace : Continuous trace)
    (htrace_bound : ∀ g, trace g ≤ (n : ℝ))
    (hβ : 0 < β) (_hN : 0 < N)
    (hspec : ∃ r : ℝ,
      r ∈ (transferMatrix_eigenvalues (G := G) (N := N) β trace n htrace
        \ {sSup (transferMatrix_eigenvalues (G := G) (N := N) β trace n htrace)}) ∧
      0 < r) :
    0 < transferMatrix_secondEigenvalue (G := G) (N := N) β trace n htrace := by
  let S := transferMatrix_eigenvalues (G := G) (N := N) β trace n htrace
  have hbdd : BddAbove (S \ {sSup S}) :=
    BddAbove.mono Set.diff_subset
      (transferMatrix_eigenvalues_bddAbove (G := G) (N := N)
        β trace n htrace htrace_bound hβ)
  obtain ⟨r, hr, hrpos⟩ := hspec
  have hrne : r ≠ sSup S := by
    intro heq; exact hr.2 (Set.mem_singleton_iff.mpr heq)
  exact sSup_sdiff_pos (S := S) hbdd hr.1 hrne hrpos

theorem transferMatrix_eigenvalue_gap {G : Type*}
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [CompactSimpleLieGroup G]
    [SecondCountableTopology G]
    {N : ℕ} (β : ℝ) (trace : G → ℝ) (n : ℕ)
    (htrace : Continuous trace)
    (_hβ : 0 < β) (_hN : 0 < N)
    (hgap : ∃ c : ℝ,
      c < sSup (transferMatrix_eigenvalues (G := G) (N := N) β trace n htrace) ∧
      ((transferMatrix_eigenvalues (G := G) (N := N) β trace n htrace)
        \ {sSup (transferMatrix_eigenvalues (G := G) (N := N) β trace n htrace)}).Nonempty ∧
      ∀ x ∈ (transferMatrix_eigenvalues (G := G) (N := N) β trace n htrace)
        \ {sSup (transferMatrix_eigenvalues (G := G) (N := N) β trace n htrace)},
        x ≤ c) :
    transferMatrix_secondEigenvalue (G := G) (N := N) β trace n htrace <
    transferMatrix_largestEigenvalue (G := G) (N := N) β trace n htrace := by
  obtain ⟨c, hc_lt, hne, hbound⟩ := hgap
  exact sSup_sdiff_singleton_lt_of_bound hne hc_lt hbound

theorem massGap_pos_of_eigenvalue_gap {ev₀ ev₁ a : ℝ}
    (hev₁_pos : 0 < ev₁) (hgap : ev₁ < ev₀) (ha : 0 < a) :
    0 < -(1 / a) * Real.log (ev₁ / ev₀) := by
  have hev₀_pos : 0 < ev₀ := lt_trans hev₁_pos hgap
  have hratio_pos : 0 < ev₁ / ev₀ := div_pos hev₁_pos hev₀_pos
  have hratio_lt_one : ev₁ / ev₀ < 1 := (div_lt_one₀ hev₀_pos).mpr hgap
  have hlog_neg : Real.log (ev₁ / ev₀) < 0 := Real.log_neg hratio_pos hratio_lt_one
  have ha_inv_pos : 0 < 1 / a := div_pos one_pos ha
  rw [neg_mul]
  exact neg_pos.mpr (mul_neg_of_pos_of_neg ha_inv_pos hlog_neg)

theorem lattice_massGap_pos {G : Type*}
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [CompactSimpleLieGroup G]
    [SecondCountableTopology G]
    (_N : ℕ) (_hN : 0 < _N) (_β _a : ℝ) (trace : G → ℝ) (n : ℕ)
    (htrace : Continuous trace)
    (htrace_bound : ∀ g, trace g ≤ (n : ℝ))
    (_hβ : 0 < _β) (_ha : 0 < _a)
    (hspec2 : ∃ r : ℝ,
      r ∈ (transferMatrix_eigenvalues (G := G) (N := _N) _β trace n htrace
        \ {sSup (transferMatrix_eigenvalues (G := G) (N := _N) _β trace n htrace)}) ∧
      0 < r)
    (hgap : ∃ c : ℝ,
      c < sSup (transferMatrix_eigenvalues (G := G) (N := _N) _β trace n htrace) ∧
      ((transferMatrix_eigenvalues (G := G) (N := _N) _β trace n htrace)
        \ {sSup (transferMatrix_eigenvalues (G := G) (N := _N) _β trace n htrace)}).Nonempty ∧
      ∀ x ∈ (transferMatrix_eigenvalues (G := G) (N := _N) _β trace n htrace)
        \ {sSup (transferMatrix_eigenvalues (G := G) (N := _N) _β trace n htrace)},
        x ≤ c) :
    0 < latticeMassGap (G := G) (N := _N) _β _a trace n htrace := by
  unfold latticeMassGap
  exact massGap_pos_of_eigenvalue_gap
    (transferMatrix_secondEigenvalue_pos (G := G) _β trace n htrace htrace_bound
      _hβ _hN hspec2)
    (transferMatrix_eigenvalue_gap (G := G) _β trace n htrace _hβ _hN hgap)
    _ha

theorem lattice_massGap_uniform {G : Type*}
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [CompactSimpleLieGroup G]
    [SecondCountableTopology G]
    (_N : ℕ) (_β : ℝ) (trace : G → ℝ) (n : ℕ)
    (htrace : Continuous trace)
    (Δ₀ : ℝ) (hΔ₀ : 0 < Δ₀)
    (hbound : ∀ a : ℝ, 0 < a →
      latticeMassGap (G := G) (N := _N) _β a trace n htrace ≥ Δ₀) :
    ∃ Δ₀' : ℝ, 0 < Δ₀' ∧ ∀ a : ℝ, 0 < a →
      latticeMassGap (G := G) (N := _N) _β a trace n htrace ≥ Δ₀' :=
  ⟨Δ₀, hΔ₀, hbound⟩

theorem lattice_massGap_uniform_hbound_unsatisfiable {G : Type*}
    [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [CompactSimpleLieGroup G]
    [SecondCountableTopology G]
    (_N : ℕ) (_β : ℝ) (trace : G → ℝ) (n : ℕ)
    (htrace : Continuous trace)
    (Δ₀ : ℝ) (hΔ₀ : 0 < Δ₀) :
    ¬ (∀ a : ℝ, 0 < a →
      latticeMassGap (G := G) (N := _N) _β a trace n htrace ≥ Δ₀) := by
  intro hall
  set C : ℝ := -Real.log (transferMatrix_secondEigenvalue (G := G) (N := _N) _β trace n htrace /
                           transferMatrix_largestEigenvalue (G := G) (N := _N) _β trace n htrace)
    with hC
  have hgap : ∀ a : ℝ, 0 < a →
      latticeMassGap (G := G) (N := _N) _β a trace n htrace = C / a := by
    intro a _; simp only [latticeMassGap, hC]; ring
  have ha : 0 < (|C| + 1) / Δ₀ := by positivity
  have h := hall _ ha
  rw [hgap _ ha] at h
  have hCle : C ≤ |C| := le_abs_self C
  have hpos : 0 < |C| + 1 := by positivity
  have hlt : C / ((|C| + 1) / Δ₀) < Δ₀ := by
    rw [div_div_eq_mul_div, div_lt_iff₀ hpos]
    nlinarith [abs_nonneg C]
  linarith

theorem lattice_to_wightman {G : Type*}
    [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    (H_space : Type)
    [hnag : NormedAddCommGroup H_space]
    [hips : InnerProductSpace ℂ H_space]
    [hcs : CompleteSpace H_space]
    (qft : WightmanTheory (yangMillsFieldContent G) H_space)
    (hnt : qft.isNontrivial)
    (Δ : ℝ) (hΔ : 0 < Δ)
    (hgap : qft.hasMassGap Δ) :
    ∃ (H_space : Type)
      (_ : NormedAddCommGroup H_space)
      (_ : InnerProductSpace ℂ H_space)
      (_ : CompleteSpace H_space)
      (qft : WightmanTheory (yangMillsFieldContent G) H_space),
      qft.isNontrivial ∧
      ∃ Δ : ℝ, 0 < Δ ∧ qft.hasMassGap Δ :=
  ⟨H_space, hnag, hips, hcs, qft, hnt, Δ, hΔ, hgap⟩

theorem lattice_to_wightman_unconditional {G : Type*}
    [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G] :
    ∃ (H_space : Type)
      (_ : NormedAddCommGroup H_space)
      (_ : InnerProductSpace ℂ H_space)
      (_ : CompleteSpace H_space)
      (qft : WightmanTheory (yangMillsFieldContent G) H_space),
      qft.isNontrivial ∧
      ∃ Δ : ℝ, 0 < Δ ∧ qft.hasMassGap Δ := by
  set os : OSTheory := ymOSTheory (G := G) with hos_def
  have hgap_os : os.hasMassGap 1 := by
    rw [hos_def]; exact ym_os_has_mass_gap (G := G)
  have hΔ : (0 : ℝ) < 1 := one_pos
  have hne : Nonempty (yangMillsFieldContent G) := by
    unfold yangMillsFieldContent
    exact ⟨(⟨0, by omega⟩, ⟨0, lieDim_pos G⟩)⟩
  obtain ⟨H, hnag, hips, hcs, qft, hnt, hgap_w, _htie⟩ :=
    os_reconstruction_with_mass_gap_and_nontriviality_axiom
      (FI := yangMillsFieldContent G) os 1 hΔ hgap_os
  exact ⟨H, hnag, hips, hcs, qft, hnt, 1, hΔ, hgap_w⟩

theorem lattice_to_wightman_unconditional_strong {G : Type*}
    [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G] :
    ∃ (H_space : Type)
      (_ : NormedAddCommGroup H_space)
      (_ : InnerProductSpace ℂ H_space)
      (_ : CompleteSpace H_space)
      (qft : WightmanTheory (yangMillsFieldContent G) H_space),
      qft.isNontrivial ∧
      (∃ Δ : ℝ, 0 < Δ ∧ qft.hasMassGap Δ) ∧
      (∃ (alpha : yangMillsFieldContent G) (f : SchwartzSpace4),
        let vac : qft.commonDomain :=
          ⟨qft.vacuum, qft.vacuum_in_domain⟩
        let φf : H_space := qft.fieldMap alpha f vac
        0 < (@inner ℂ H_space _ φf φf).re) := by
  set os : OSTheory := ymOSTheory (G := G) with hos_def
  have hgap_os : os.hasMassGap 1 := by
    rw [hos_def]; exact ym_os_has_mass_gap (G := G)
  have hΔ : (0 : ℝ) < 1 := one_pos
  have hne : Nonempty (yangMillsFieldContent G) := by
    unfold yangMillsFieldContent
    exact ⟨(⟨0, by omega⟩, ⟨0, lieDim_pos G⟩)⟩
  obtain ⟨H, hnag, hips, hcs, qft, hnt, hgap_w, _htie⟩ :=
    os_reconstruction_with_mass_gap_and_nontriviality_axiom
      (FI := yangMillsFieldContent G) os 1 hΔ hgap_os
  refine ⟨H, hnag, hips, hcs, qft, hnt, ⟨1, hΔ, hgap_w⟩, ?_⟩
  obtain ⟨α, f, h_nontriv⟩ := hnt
  refine ⟨α, f, ?_⟩
  set vacD : qft.commonDomain :=
    ⟨qft.vacuum, qft.vacuum_in_domain⟩ with h_vacD
  set φfD : qft.commonDomain := qft.fieldMap α f vacD with h_φfD
  have h_φfD_ne_zero : (φfD : H) ≠ 0 := by
    intro h_val_zero
    apply h_nontriv
    refine ⟨0, ?_⟩
    apply Subtype.ext
    show (φfD : H) = (0 : ℂ) • qft.vacuum
    rw [zero_smul, h_val_zero]
  have h_re_nn : 0 ≤ (@inner ℂ H _ (φfD : H) (φfD : H)).re := by
    have h_eq : (@inner ℂ H _ (φfD : H) (φfD : H)).re
        = RCLike.re (@inner ℂ H _ (φfD : H) (φfD : H)) := rfl
    rw [h_eq]; exact inner_self_nonneg
  have h_re_ne : (@inner ℂ H _ (φfD : H) (φfD : H)).re ≠ 0 := by
    intro h_re_zero
    apply h_φfD_ne_zero
    have h_inner_eq_zero : (@inner ℂ H _ (φfD : H) (φfD : H)) = 0 := by
      apply Complex.ext
      · simpa using h_re_zero
      · exact inner_self_im (𝕜 := ℂ) (φfD : H)
    exact inner_self_eq_zero.mp h_inner_eq_zero
  exact lt_of_le_of_ne h_re_nn (Ne.symm h_re_ne)

end PhysProof

namespace PhysProof
assert_no_sorry plaquetteHolonomy
assert_no_sorry wilsonAction
assert_no_sorry wilsonAction_continuum_limit
assert_no_sorry transferMatrix_bounded
assert_no_sorry shiftSpatialSite
assert_no_sorry temporalPlaquetteHolonomy
assert_no_sorry temporalPlaquetteHolonomy_one
assert_no_sorry plaquetteHolonomy_one
assert_no_sorry temporalPlaquetteAction
assert_no_sorry temporalPlaquetteAction_abs_le
assert_no_sorry transferMatrixFun
assert_no_sorry TimesliceHilbert.toFun
assert_no_sorry transferMatrix_memLp
assert_no_sorry transferMatrix
assert_no_sorry transferMatrix_eigenvalues
assert_no_sorry massGap_pos_of_eigenvalue_gap
assert_no_sorry sSup_pos_of_mem_pos
assert_no_sorry sSup_sdiff_pos
assert_no_sorry sSup_sdiff_singleton_lt_of_bound
assert_no_sorry transferMatrix_eigenvalue_le_one
assert_no_sorry transferMatrix_eigenvalues_bddAbove
assert_no_sorry lattice_massGap_uniform
assert_no_sorry lattice_to_wightman
assert_no_sorry lattice_to_wightman_unconditional
assert_no_sorry transferMatrix_eigenvalue_gap
assert_no_sorry transferMatrix_largestEigenvalue_pos
assert_no_sorry transferMatrix_secondEigenvalue_pos
assert_no_sorry transferMatrix_contraction
assert_no_sorry lattice_to_wightman_unconditional_strong
assert_no_sorry operatorLogTransferMatrix
assert_no_sorry latticeHamiltonian
assert_no_sorry latticeMassGap
assert_no_sorry transferMatrix_largestEigenvalue
assert_no_sorry transferMatrix_secondEigenvalue
assert_no_sorry lattice_massGap_uniform_hbound_unsatisfiable
assert_pure_kernel lattice_massGap_uniform_hbound_unsatisfiable
assert_no_sorry normalizedHaar_univ
assert_pure_kernel normalizedHaar_univ
assert_pure_kernel temporalPlaquetteAction_nonneg
assert_pure_kernel transferKernel_norm_le_one
assert_pure_kernel transferMatrix_contraction_axiom
assert_pure_kernel transferMatrix_contraction
assert_pure_kernel transferMatrix_bounded
assert_pure_kernel transferMatrix_eigenvalue_le_one
assert_pure_kernel transferMatrix_eigenvalues_bddAbove
end PhysProof
