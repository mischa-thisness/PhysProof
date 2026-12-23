import PhysProof.Physics.QFT.Axioms.SchwingerHierarchy
import PhysProof.Physics.QFT.Axioms.TemperedWightman
import PhysProof.Util.AssertPureKernel

/-! Schwinger Hierarchy Controls — Hierarchies without a connected part are excluded, the constant field satisfies the analytic link, and rank-one fields are not Hermitian. -/

noncomputable section
open MeasureTheory Filter
open scoped Topology

namespace PhysProof.SchwingerHierarchyControls
open OSSchwartz
open PhysProof.Physics.QFT.Axioms (meanFieldWightmanTheory meanFieldWightmanTheory_vacuum
  meanFieldWightmanTheory_fieldMap_apply schwartzIntegral schwartzIntegral_apply)

def IsMultiplicative (S : Hierarchy) : Prop :=
  ∀ (j k : ℕ) (f : Test j) (g : Test k) (h : Test (j + k)), IsReflectedProduct f g h →
    S (j + k) h = S j f * S k g

section multiplicative

variable {S : Hierarchy} (hS : IsMultiplicative S)

include hS

theorem reflection_positive_of_multiplicative (N : ℕ) (f : (n : ℕ) → Test n)
    (h : (j k : ℕ) → Test (j + k)) (hh : ∀ j k, IsReflectedProduct (f j) (f k) (h j k)) :
    0 ≤ ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, S (j + k) (h j k) := by
  have hsum : ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, S (j + k) (h j k) =
      (∑ j ∈ Finset.range N, S j (f j)) * ∑ k ∈ Finset.range N, S k (f k) := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => hS j k _ _ _ (hh j k)
  rw [hsum]
  exact mul_self_nonneg _

theorem hasExponentialClustering_of_multiplicative
    (htrans : ∀ (n : ℕ) (a : Spacetime) (f : Test n), S n (blockTranslate a f) = S n f) (Δ : ℝ) :
    HasExponentialClustering S Δ := fun j k f g _ _ =>
  ⟨0, fun t h _ hh => by rw [hS j k _ _ _ hh, htrans, sub_self, abs_zero, zero_mul]⟩

theorem not_hasConnectedTwoPoint_of_multiplicative : ¬ HasConnectedTwoPoint S := by
  rintro ⟨f, h, _, _, hh, hne⟩
  exact hne (hS 1 1 f f h hh)

end multiplicative

section zero

theorem configuration_zero_eq (x y : Configuration 0) : x = y := by
  apply (WithLp.equiv 2 (Fin (4 * 0) → ℝ)).injective
  funext i
  exact absurd i.isLt (by omega)

theorem integral_zero_points (f : Test 0) : OSSchwartz.integral 0 f = f 0 := by
  have : IsEmpty (Fin (4 * 0)) := ⟨fun i => absurd i.isLt (by omega)⟩
  rw [OSSchwartz.integral_apply, volume_euclideanSpace_eq_dirac, integral_dirac]

def zeroHierarchy : Hierarchy := fun n => if n = 0 then OSSchwartz.integral n else 0

theorem zeroHierarchy_zero (f : Test 0) : zeroHierarchy 0 f = f 0 := by
  have h : zeroHierarchy 0 = OSSchwartz.integral 0 := ite_eq_left rfl
  rw [h, integral_zero_points]

theorem zeroHierarchy_of_ne {n : ℕ} (hn : n ≠ 0) (f : Test n) : zeroHierarchy n f = 0 :=
  DFunLike.congr_fun (show zeroHierarchy n = 0 from ite_eq_right hn) f

theorem zeroHierarchy_congr {n : ℕ} {f g : Test n} (hfg : n = 0 → ∀ x y, f x = g y) :
    zeroHierarchy n f = zeroHierarchy n g := by
  by_cases hn : n = 0
  · subst hn
    rw [zeroHierarchy_zero, zeroHierarchy_zero]
    exact hfg rfl 0 0
  · rw [zeroHierarchy_of_ne hn, zeroHierarchy_of_ne hn]

theorem zeroHierarchy_isMultiplicative : IsMultiplicative zeroHierarchy := by
  intro j k f g h hh
  by_cases hj : j = 0
  · subst hj
    by_cases hk : k = 0
    · subst hk
      rw [zeroHierarchy_zero f, zeroHierarchy_zero g]
      refine (zeroHierarchy_zero h).trans ((hh 0).trans ?_)
      exact congrArg₂ (fun a b => f a * g b) (configuration_zero_eq _ _)
        (configuration_zero_eq _ _)
    · rw [zeroHierarchy_of_ne hk, zeroHierarchy_of_ne (n := 0 + k) (by omega), mul_zero]
  · rw [zeroHierarchy_of_ne hj, zeroHierarchy_of_ne (n := j + k) (by omega), zero_mul]

theorem zeroHierarchy_translate (n : ℕ) (a : Spacetime) (f : Test n) :
    zeroHierarchy n (blockTranslate a f) = zeroHierarchy n f :=
  zeroHierarchy_congr fun hn x y => by
    subst hn
    rw [blockTranslate_apply]
    exact congrArg f (configuration_zero_eq _ _)

theorem zeroHierarchy_osAxioms : OSAxioms zeroHierarchy where
  normalized := zeroHierarchy_zero
  linear_growth := ⟨0, 1, 0, fun n f _ => by
    rw [pow_zero, mul_one, one_mul]
    by_cases hn : n = 0
    · subst hn
      rw [zeroHierarchy_zero]
      exact abs_apply_le_schwartzSize _ f 0
    · rw [zeroHierarchy_of_ne hn, abs_zero]
      exact schwartzSize_nonneg _ _⟩
  translation_invariant := fun n a f _ => zeroHierarchy_translate n a f
  rotation_invariant := fun n R _ f g _ hg => zeroHierarchy_congr fun hn x y => by
    subst hn
    rw [hg]
    exact congrArg f (configuration_zero_eq _ _)
  reflection_invariant := fun n f _ => zeroHierarchy_congr fun hn x y => by
    subst hn
    rw [timeReflect_apply]
    exact congrArg f (configuration_zero_eq _ _)
  permutation_invariant := fun n σ f _ => zeroHierarchy_congr fun hn x y => by
    subst hn
    rw [permute_apply]
    exact congrArg f (configuration_zero_eq _ _)
  reflection_positive := fun N f h _ hh =>
    reflection_positive_of_multiplicative zeroHierarchy_isMultiplicative N f h hh
  cluster := fun j k f g a h _ _ _ _ hh => by
    have hc : ∀ t, zeroHierarchy (j + k) (h t) = zeroHierarchy j f * zeroHierarchy k g :=
      fun t => (zeroHierarchy_isMultiplicative j k _ _ _ (hh t)).trans
        (congrArg (zeroHierarchy j f * ·) (zeroHierarchy_translate k (t • a) g))
    exact Tendsto.congr (fun t => (hc t).symm) tendsto_const_nhds

theorem zeroHierarchy_hasExponentialClustering (Δ : ℝ) :
    HasExponentialClustering zeroHierarchy Δ :=
  hasExponentialClustering_of_multiplicative zeroHierarchy_isMultiplicative
    zeroHierarchy_translate Δ

theorem zeroHierarchy_not_hasConnectedTwoPoint : ¬ HasConnectedTwoPoint zeroHierarchy :=
  not_hasConnectedTwoPoint_of_multiplicative zeroHierarchy_isMultiplicative

end zero

section constantField

theorem meanField_applyFieldOps (ops : List (Unit × PhysProof.SchwartzSpace4))
    (ψ : meanFieldWightmanTheory.commonDomain) :
    (meanFieldWightmanTheory.applyFieldOps ops ψ : ℂ) =
      (ops.map fun p => ((schwartzIntegral p.2 : ℝ) : ℂ)).prod * (ψ : ℂ) := by
  induction ops with
  | nil => rw [WightmanTheory.applyFieldOps_nil, List.map_nil, List.prod_nil, one_mul]
  | cons p ops ih =>
    obtain ⟨α, f⟩ := p
    rw [WightmanTheory.applyFieldOps_cons, meanFieldWightmanTheory_fieldMap_apply, ih,
      List.map_cons, List.prod_cons, mul_assoc]

theorem meanField_smeared (ops : List (Unit × PhysProof.SchwartzSpace4)) :
    smearedWightmanFunction meanFieldWightmanTheory ops =
      (ops.map fun p => ((schwartzIntegral p.2 : ℝ) : ℂ)).prod := by
  have h := meanField_applyFieldOps ops
    ⟨meanFieldWightmanTheory.vacuum, meanFieldWightmanTheory.vacuum_in_domain⟩
  have h1 : ((⟨meanFieldWightmanTheory.vacuum, meanFieldWightmanTheory.vacuum_in_domain⟩ :
      meanFieldWightmanTheory.commonDomain) : ℂ) = 1 := rfl
  rw [h1, mul_one] at h
  have h2 : ∀ z : ℂ, @inner ℂ ℂ _ meanFieldWightmanTheory.vacuum z = z := fun z => by
    rw [meanFieldWightmanTheory_vacuum]
    simp
  exact (h2 _).trans h

theorem meanField_schwingerTie :
    SchwingerTie OSSchwartz.integral meanFieldWightmanTheory := fun n =>
  ⟨fun _ => 1,
    { holomorphic := differentiableOn_const 1
      boundary_value := fun f => by
        have hw : smearedWightmanFunction meanFieldWightmanTheory
            (List.ofFn fun i => ((), f i)) =
              ∏ i, ∫ x : EuclideanSpace ℝ (Fin 4), ((f i x : ℝ) : ℂ) := by
          rw [meanField_smeared, List.map_ofFn, List.prod_ofFn]
          refine Finset.prod_congr rfl fun i _ => ?_
          show ((schwartzIntegral (f i) : ℝ) : ℂ) = _
          rw [schwartzIntegral_apply]
          exact integral_complex_ofReal.symm
        have hc : ∀ ε : ℝ, ∏ i, ∫ x : EuclideanSpace ℝ (Fin 4), ((f i x : ℝ) : ℂ) =
            ∫ x : Fin n → EuclideanSpace ℝ (Fin 4),
              (fun _ : Fin n → Fin 4 → ℂ => (1 : ℂ)) (tubeApproach ε x) *
                ∏ i, ((f i (x i) : ℝ) : ℂ) := fun ε => by
          simp only [one_mul]
          exact (integral_fintype_prod_volume_eq_prod
            fun (i : Fin n) (x : EuclideanSpace ℝ (Fin 4)) => ((f i x : ℝ) : ℂ)).symm
        rw [hw]
        exact Tendsto.congr hc tendsto_const_nhds
      euclidean_value := fun f _ => by
        rw [OSSchwartz.integral_apply]
        simp only [one_mul]
        exact integral_complex_ofReal.symm }⟩

end constantField

section rankOne

variable {FI : Type*} [Fintype FI] [DecidableEq FI]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (q : WightmanTheory FI H)

def vacuumState : q.commonDomain := ⟨q.vacuum, q.vacuum_in_domain⟩

theorem inner_vacuum_vacuum : @inner ℂ H _ q.vacuum q.vacuum = 1 := by
  rw [inner_self_eq_norm_sq_to_K, q.vacuum_norm]
  norm_num

def excitation (α : FI) (f : SchwartzSpace4) : q.commonDomain :=
  q.fieldMap α f (vacuumState q) -
    (@inner ℂ H _ q.vacuum (q.fieldMap α f (vacuumState q) : H)) • vacuumState q

theorem excitation_coe (α : FI) (f : SchwartzSpace4) :
    (excitation q α f : H) = (q.fieldMap α f (vacuumState q) : H) -
      (@inner ℂ H _ q.vacuum (q.fieldMap α f (vacuumState q) : H)) • q.vacuum := rfl

theorem inner_vacuum_excitation (α : FI) (f : SchwartzSpace4) :
    @inner ℂ H _ q.vacuum (excitation q α f : H) = 0 := by
  rw [excitation_coe, inner_sub_right, inner_smul_right, inner_vacuum_vacuum, mul_one, sub_self]

def rankOneField (α : FI) (f : SchwartzSpace4) : q.commonDomain →ₗ[ℂ] q.commonDomain where
  toFun x := (@inner ℂ H _ q.vacuum (x : H)) • excitation q α f
  map_add' x y := by rw [Submodule.coe_add, inner_add_right, add_smul]
  map_smul' c x := by
    rw [Submodule.coe_smul, inner_smul_right, mul_smul]
    rfl

theorem rankOneField_apply (α : FI) (f : SchwartzSpace4) (x : q.commonDomain) :
    rankOneField q α f x = (@inner ℂ H _ q.vacuum (x : H)) • excitation q α f := rfl

theorem rankOneField_comp (α β : FI) (f g : SchwartzSpace4) (x : q.commonDomain) :
    rankOneField q α f (rankOneField q β g x) = 0 := by
  rw [rankOneField_apply, rankOneField_apply, Submodule.coe_smul, inner_smul_right,
    inner_vacuum_excitation, mul_zero, zero_smul]

theorem inner_vacuum_rep (g : PoincareCover) (x : H) :
    @inner ℂ H _ q.vacuum (q.poincareRep g x) = @inner ℂ H _ q.vacuum x := by
  conv_lhs => rw [← q.vacuum_invariant g]
  exact q.poincareRep_unitary g _ _

theorem rankOneField_covariance (g : PoincareCover) (α : FI) (f : SchwartzSpace4)
    (x : q.commonDomain) :
    q.poincareRep g ((rankOneField q α f x : H)) =
      ∑ β : FI, (q.spinRep g.2 α β) •
        (rankOneField q β (poincareActTestFn g f)
          ⟨q.poincareRep g (x : H), q.poincareRep_domain g x⟩ : H) := by
  have hv : (⟨q.poincareRep g ((vacuumState q : q.commonDomain) : H),
      q.poincareRep_domain g (vacuumState q)⟩ : q.commonDomain) = vacuumState q :=
    Subtype.ext (q.vacuum_invariant g)
  have hc := q.covariance g α f (vacuumState q)
  simp only [hv] at hc
  have hi : @inner ℂ H _ q.vacuum (q.fieldMap α f (vacuumState q) : H) =
      ∑ β, q.spinRep g.2 α β *
        @inner ℂ H _ q.vacuum (q.fieldMap β (poincareActTestFn g f) (vacuumState q) : H) := by
    rw [← inner_vacuum_rep q g, hc, inner_sum]
    exact Finset.sum_congr rfl fun β _ => inner_smul_right _ _ _
  have hl : q.poincareRep g (excitation q α f : H) =
      ∑ β, q.spinRep g.2 α β • (excitation q β (poincareActTestFn g f) : H) := by
    rw [excitation_coe, map_sub, map_smul, q.vacuum_invariant, hc, hi, Finset.sum_smul,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun β _ => by rw [excitation_coe, smul_sub, mul_smul]
  rw [rankOneField_apply, Submodule.coe_smul, map_smul, hl, Finset.smul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [rankOneField_apply, Submodule.coe_smul, inner_vacuum_rep, smul_comm]

def rankOneTheory : WightmanTheory FI H :=
  { q with
    fieldMap := rankOneField q
    covariance := rankOneField_covariance q
    locality := fun α β f g _ x => by rw [rankOneField_comp, rankOneField_comp] }

theorem excitation_eq_zero_of_hermitian (hF : HermitianCyclicFields (rankOneTheory q)) (α : FI)
    (f : SchwartzSpace4) : (excitation q α f : H) = 0 := by
  have h := hF.hermitian α f (vacuumState q) (excitation q α f)
  have hl : ((rankOneTheory q).fieldMap α f (vacuumState q) : H) = excitation q α f := by
    show ((@inner ℂ H _ q.vacuum q.vacuum) • excitation q α f : H) = excitation q α f
    rw [inner_vacuum_vacuum, one_smul]
  have hr : ((rankOneTheory q).fieldMap (hF.starIndex α) f (excitation q α f) : H) = 0 := by
    show ((@inner ℂ H _ q.vacuum (excitation q α f : H)) •
      (excitation q (hF.starIndex α) f : H)) = 0
    rw [inner_vacuum_excitation, zero_smul]
  have h0 : @inner ℂ H _ (excitation q α f : H) (excitation q α f : H) = 0 :=
    (congrArg (fun v => @inner ℂ H _ v (excitation q α f : H)) hl).symm.trans
      (h.trans ((congrArg (fun v => @inner ℂ H _ ((vacuumState q : q.commonDomain) : H) v)
        hr).trans (inner_zero_right _)))
  exact inner_self_eq_zero.mp h0

theorem rankOneTheory_not_hermitianCyclic (hq : q.isNontrivial) :
    IsEmpty (HermitianCyclicFields (rankOneTheory q)) := by
  refine ⟨fun hF => ?_⟩
  obtain ⟨α, f, hf⟩ := hq
  refine hf ⟨@inner ℂ H _ q.vacuum (q.fieldMap α f (vacuumState q) : H), Subtype.ext ?_⟩
  exact sub_eq_zero.mp ((excitation_coe q α f).symm.trans
    (excitation_eq_zero_of_hermitian q hF α f))

end rankOne

assert_pure_kernel reflection_positive_of_multiplicative
assert_pure_kernel not_hasConnectedTwoPoint_of_multiplicative
assert_pure_kernel zeroHierarchy_osAxioms
assert_pure_kernel zeroHierarchy_hasExponentialClustering
assert_pure_kernel zeroHierarchy_not_hasConnectedTwoPoint
assert_pure_kernel meanField_schwingerTie
assert_pure_kernel rankOneField_covariance
assert_pure_kernel rankOneTheory
assert_pure_kernel rankOneTheory_not_hermitianCyclic

end PhysProof.SchwingerHierarchyControls
