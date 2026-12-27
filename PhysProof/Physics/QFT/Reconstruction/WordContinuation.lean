import PhysProof.Physics.QFT.Reconstruction.ContinuationData
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Data.List.OfFn

/-! Analytic Continuation of Matrix Elements — Each matrix element between words of fields meets the input of the scalar continuation theorem of Osterwalder and Schrader. -/

noncomputable section

open scoped InnerProductSpace

namespace PhysProof.Bridge

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure WordMatrices (ι : Type) where
  N : ℕ
  A : ι → EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)
  state : EuclideanSpace ℂ (Fin N)
  bound : ℝ
  one_le_bound : 1 ≤ bound
  norm_A_le : ∀ i, ‖A i‖ ≤ bound
  symmetric : ∀ i x y, ⟪A i x, y⟫_ℂ = ⟪x, A i y⟫_ℂ
  norm_state : ‖state‖ = 1

namespace WordMatrices

variable {ι : Type} (M : WordMatrices ι)

abbrev Space : Type := EuclideanSpace ℂ (Fin M.N)

def act (l : List ι) (v : M.Space) : M.Space := l.foldr (fun i w => M.A i w) v

theorem act_cons (i : ι) (l : List ι) (v : M.Space) : M.act (i :: l) v = M.A i (M.act l v) := rfl

theorem act_append (l l' : List ι) (v : M.Space) : M.act (l ++ l') v = M.act l (M.act l' v) :=
  List.foldr_append

theorem inner_act (l : List ι) (v w : M.Space) : ⟪M.act l v, w⟫_ℂ = ⟪v, M.act l.reverse w⟫_ℂ := by
  induction l generalizing w with
  | nil => rfl
  | cons i l ih =>
    rw [act_cons, M.symmetric, ih, List.reverse_cons, act_append]
    rfl

theorem norm_act_le (l : List ι) (v : M.Space) : ‖M.act l v‖ ≤ M.bound ^ l.length * ‖v‖ := by
  have hb : 0 ≤ M.bound := zero_le_one.trans M.one_le_bound
  induction l with
  | nil => simp [act]
  | cons i l ih =>
    rw [act_cons, List.length_cons, pow_succ', mul_assoc]
    exact ((M.A i).le_opNorm _).trans (mul_le_mul (M.norm_A_le i) ih (norm_nonneg _) hb)

variable {n m : ℕ}

def vec (α : Fin n → ι) : M.Space := M.act (List.ofFn α) M.state

def val (α : Fin n → ι) : ℂ := ⟪M.state, M.vec α⟫_ℂ

theorem norm_vec_le (α : Fin n → ι) : ‖M.vec α‖ ≤ M.bound ^ n := by
  refine (M.norm_act_le _ _).trans (le_of_eq ?_)
  rw [M.norm_state, mul_one, List.length_ofFn]

theorem norm_val_le (α : Fin n → ι) : ‖M.val α‖ ≤ M.bound ^ n := by
  refine (norm_inner_le_norm _ _).trans ?_
  rw [M.norm_state, one_mul]
  exact M.norm_vec_le α

theorem ofFn_rev (α : Fin n → ι) : List.ofFn (fun i => α (Fin.rev i)) = (List.ofFn α).reverse := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_ofFn, List.getElem_reverse, List.length_ofFn]
  refine congrArg α (Fin.ext ?_)
  simp only [Fin.val_rev]
  omega

theorem val_zero (α : Fin 0 → ι) : M.val α = 1 := by
  have h : M.vec α = M.state := by simp [vec, act]
  rw [val, h, inner_self_eq_norm_sq_to_K, M.norm_state]
  simp

theorem conj_val (α : Fin n → ι) : starRingEnd ℂ (M.val fun i => α (Fin.rev i)) = M.val α := by
  rw [val, vec, inner_conj_symm, ofFn_rev, M.inner_act, List.reverse_reverse]
  rfl

theorem val_append_rev (α : Fin n → ι) (β : Fin m → ι) :
    M.val (Fin.append (fun i => α (Fin.rev i)) β) = ⟪M.vec α, M.vec β⟫_ℂ := by
  rw [val, vec, List.ofFn_fin_append, act_append, ofFn_rev, ← M.inner_act]
  rfl

end WordMatrices

end PhysProof.Bridge

end

noncomputable section

open MeasureTheory OSReconstruction
open scoped SchwartzMap

namespace PhysProof.Bridge

variable {d : ℕ} [NeZero d]

theorem slice_eq_zero {k : ℕ} (f : SchwartzNPoint d (k + 1))
    (hf : HasCompactSupport (f : NPointDomain d (k + 1) → ℂ)) {τ : Fin k → ℝ}
    (hτ : τ ∉ OSIIChapterV.reducedTimeProjectionCLM d k ''
      tsupport (f : NPointDomain d (k + 1) → ℂ)) :
    osiiFullSourceSpatialSlice (diffVarReduction d k f) τ = 0 := by
  ext η
  rw [osiiFullSourceSpatialSlice_apply]
  by_contra hne
  obtain ⟨x, hx, hxq⟩ := diffVarReduction_tsupport_subset_reducedDiff_image_tsupport_of_compact
    f hf (subset_tsupport _ (Function.mem_support.mpr hne))
  refine hτ ⟨x, hx, ?_⟩
  have hq : BHW.reducedDiffMapReal (k + 1) d x = (nPointTimeSpatialCLE (d := d) k).symm (τ, η) :=
    hxq
  rw [OSIIChapterV.reducedTimeProjectionCLM_apply, hq]
  simp [section43QTime]

theorem integrable_slice {k : ℕ} (A : OSIITimeContinuationStage d k)
    (hA : A.carrier = osiiTimeRightHalfPlane k) (f : SchwartzNPoint d (k + 1))
    (hf : HasCompactSupport (f : NPointDomain d (k + 1) → ℂ))
    (hord : ∀ x ∈ tsupport (f : NPointDomain d (k + 1) → ℂ),
      ∀ i j : Fin (k + 1), i < j → x i 0 < x j 0) :
    Integrable fun τ : Fin k → ℝ => A.distribution (fun i => (τ i : ℂ))
      (osiiFullSourceSpatialSlice (diffVarReduction d k f) τ) := by
  let K := OSIIChapterV.reducedTimeProjectionCLM d k '' tsupport (f : NPointDomain d (k + 1) → ℂ)
  have hK : IsCompact K :=
    hf.isCompact.image (OSIIChapterV.reducedTimeProjectionCLM d k).continuous
  have hpos : ∀ τ ∈ K, (fun i => (τ i : ℂ)) ∈ A.carrier := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hA]
    intro i
    have h := hord x hx i.castSucc i.succ Fin.castSucc_lt_succ
    change 0 < BHW.reducedDiffMapReal (k + 1) d x i 0
    rw [BHW.reducedDiffMapReal_apply]
    exact sub_pos.mpr h
  have hc : ∀ χ, ContinuousOn (fun τ : Fin k → ℝ => A.distribution (fun i => (τ i : ℂ)) χ) K :=
    fun χ => (A.weaklyHolomorphic χ).continuousOn.comp (by fun_prop) hpos
  obtain ⟨s, C, hC, hb⟩ := exists_uniform_schwartz_bound_osiiTimeSpatial_of_pointwiseBoundedOn
    (fun τ : Fin k → ℝ => A.distribution fun i => (τ i : ℂ)) K
    fun χ => hK.exists_bound_of_continuousOn (hc χ)
  have h1 := continuousOn_osiiMovingSpatialSlicePairing _ K hc s C hC hb (diffVarReduction d k f)
  refine (integrableOn_iff_integrable_of_support_subset fun τ hτ => ?_).mp
    (h1.integrableOn_compact hK)
  by_contra hn
  refine hτ ?_
  change A.distribution (fun i => (τ i : ℂ))
    (osiiFullSourceSpatialSlice (diffVarReduction d k f) τ) = 0
  rw [slice_eq_zero f hf hn, map_zero]

end PhysProof.Bridge

end

noncomputable section

open OSReconstruction Filter Topology
open scoped SchwartzMap

namespace PhysProof.Bridge

variable {d n : ℕ} [NeZero d]

section general

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [NormedSpace ℂ G] {Z : Set E} {c : E → ℂ} {B : ℝ}

theorem hasFDerivAt_sector_smul [IsScalarTower ℝ ℂ G] [SMulCommClass ℝ ℂ G]
    (hc : ∀ x ∉ Z, ∀ᶠ y in 𝓝 x, c y = c x)
    (hB : ∀ x, ‖c x‖ ≤ B) {F : E → G} {F' : E →L[ℝ] G} {x : E} (hF : HasFDerivAt F F' x)
    (h0 : x ∈ Z → F x = 0 ∧ F' = 0) :
    HasFDerivAt (fun y => c y • F y) (c x • F') x := by
  by_cases hx : x ∈ Z
  · obtain ⟨h1, rfl⟩ := h0 hx
    rw [smul_zero]
    have ho := hasFDerivAt_iff_isLittleO.mp hF
    refine hasFDerivAt_iff_isLittleO.mpr (Asymptotics.IsBigO.trans_isLittleO ?_ ho)
    refine Asymptotics.IsBigO.of_bound B (Eventually.of_forall fun y => ?_)
    simp only [h1, smul_zero, sub_zero, zero_apply]
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hB y) (norm_nonneg _)
  · refine (hF.const_smul (c x)).congr_of_eventuallyEq ?_
    filter_upwards [hc x hx] with y hy
    rw [hy]
    rfl

theorem sector_taylor (hc : ∀ x ∉ Z, ∀ᶠ y in 𝓝 x, c y = c x) (hB : ∀ x, ‖c x‖ ≤ B)
    (f : 𝓢(E, ℂ)) (hf : ∀ k, ∀ x ∈ Z, iteratedFDeriv ℝ k f x = 0) :
    HasFTaylorSeriesUpTo (⊤ : ℕ∞) (fun x => c x * f x)
      fun x k => c x • iteratedFDeriv ℝ k f x := by
  have hd : ∀ m : ℕ, ∀ x, HasFDerivAt (fun y => c y • iteratedFDeriv ℝ m f y)
      ((c x • iteratedFDeriv ℝ (m + 1) f x : ContinuousMultilinearMap ℝ _ ℂ).curryLeft) x := by
    intro m x
    have h1 := (f.smooth (m + 1)).differentiable_iteratedFDeriv
      (m := m) (by exact_mod_cast Nat.lt_succ_self m) x
    refine hasFDerivAt_sector_smul hc hB h1.hasFDerivAt fun hx => ⟨hf m x hx, ?_⟩
    have h2 := hf (m + 1) x hx
    rw [iteratedFDeriv_succ_eq_comp_left] at h2
    exact (LinearIsometryEquiv.map_eq_zero_iff _).mp h2
  exact ⟨fun x => by simp [ContinuousMultilinearMap.curry0_apply], fun m _ x => hd m x,
    fun m _ => continuous_iff_continuousAt.mpr fun x => (hd m x).continuousAt⟩

end general

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure SectorFunction (d n : ℕ) [NeZero d] where
  toFun : NPointDomain d n → ℂ
  bound : ℝ
  norm_le : ∀ x, ‖toFun x‖ ≤ bound
  locally_const : ∀ x ∉ EqualTimeLocus d n, ∀ᶠ y in 𝓝 x, toFun y = toFun x

namespace SectorFunction

variable (c : SectorFunction d n)

theorem taylor (f : _root_.ZeroDiagonalSchwartz d n) :
    HasFTaylorSeriesUpTo (⊤ : ℕ∞) (fun x => c.toFun x * f.1 x)
      fun x k => c.toFun x • iteratedFDeriv ℝ k f.1 x :=
  sector_taylor c.locally_const c.norm_le f.1 fun k x hx => f.2 k x hx

theorem iteratedFDeriv_mul (f : _root_.ZeroDiagonalSchwartz d n) (k : ℕ) (x : NPointDomain d n) :
    iteratedFDeriv ℝ k (fun x => c.toFun x * f.1 x) x =
      c.toFun x • iteratedFDeriv ℝ k f.1 x :=
  ((c.taylor f).eq_iteratedFDeriv (m := k) (by exact_mod_cast le_top) x).symm

def mulSchwartz (f : _root_.ZeroDiagonalSchwartz d n) : SchwartzNPoint d n where
  toFun x := c.toFun x * f.1 x
  smooth' := (c.taylor f).contDiff
  decay' k l := by
    obtain ⟨C, hC⟩ := f.1.decay' k l
    refine ⟨c.bound * C, fun x => ?_⟩
    rw [c.iteratedFDeriv_mul f l x, norm_smul, mul_left_comm]
    exact mul_le_mul (c.norm_le x) (hC x) (by positivity) ((norm_nonneg _).trans (c.norm_le x))

theorem seminorm_mulSchwartz_le (f : _root_.ZeroDiagonalSchwartz d n) (k l : ℕ) :
    SchwartzMap.seminorm ℝ k l (c.mulSchwartz f) ≤ c.bound * SchwartzMap.seminorm ℝ k l f.1 := by
  have hb : 0 ≤ c.bound := (norm_nonneg _).trans (c.norm_le 0)
  refine SchwartzMap.seminorm_le_bound ℝ k l _ (mul_nonneg hb (apply_nonneg _ _)) fun x => ?_
  change ‖x‖ ^ k * ‖iteratedFDeriv ℝ l (fun x => c.toFun x * f.1 x) x‖ ≤ _
  rw [c.iteratedFDeriv_mul f l x, norm_smul, mul_left_comm]
  exact mul_le_mul (c.norm_le x) (SchwartzMap.le_seminorm ℝ k l f.1 x) (by positivity) hb

theorem finset_seminorm_mulSchwartz_le (f : _root_.ZeroDiagonalSchwartz d n)
    (s : Finset (ℕ × ℕ)) :
    s.sup (schwartzSeminormFamily ℝ (NPointDomain d n) ℂ) (c.mulSchwartz f) ≤
      c.bound * s.sup (schwartzSeminormFamily ℝ (NPointDomain d n) ℂ) f.1 := by
  have hb : 0 ≤ c.bound := (norm_nonneg _).trans (c.norm_le 0)
  refine Seminorm.finset_sup_apply_le (mul_nonneg hb (apply_nonneg _ _)) fun i hi => ?_
  refine (c.seminorm_mulSchwartz_le f i.1 i.2).trans (mul_le_mul_of_nonneg_left ?_ hb)
  exact Finset.le_sup (f := schwartzSeminormFamily ℝ (NPointDomain d n) ℂ) hi f.1

def mulLinear : _root_.ZeroDiagonalSchwartz d n →ₗ[ℂ] _root_.ZeroDiagonalSchwartz d n where
  toFun f := ⟨c.mulSchwartz f, fun k x hx => by
    change iteratedFDeriv ℝ k (fun x => c.toFun x * f.1 x) x = 0
    rw [c.iteratedFDeriv_mul f k x, f.2 k x hx, smul_zero]⟩
  map_add' f g := Subtype.ext (SchwartzMap.ext fun x => mul_add (c.toFun x) (f.1 x) (g.1 x))
  map_smul' a f := Subtype.ext (SchwartzMap.ext fun x =>
    mul_left_comm (c.toFun x) a (f.1 x))

theorem continuous_mulLinear : Continuous c.mulLinear := by
  have h1 := LinearMap.withSeminorms_induced (schwartz_withSeminorms ℂ (NPointDomain d n) ℂ)
    (_root_.zeroDiagonalSubmodule d n).subtype
  refine Continuous.subtype_mk (f := fun f => c.mulSchwartz f) ?_ _
  refine WithSeminorms.continuous_of_isBounded h1 (schwartz_withSeminorms ℂ (NPointDomain d n) ℂ)
    ((_root_.zeroDiagonalSubmodule d n).subtype.comp c.mulLinear) (.of_real fun i => ?_)
  refine ⟨{i}, c.bound, fun f => ?_⟩
  rw [Finset.sup_singleton]
  exact c.seminorm_mulSchwartz_le f i.1 i.2

def mul : _root_.ZeroDiagonalSchwartz d n →L[ℂ] _root_.ZeroDiagonalSchwartz d n :=
  ⟨c.mulLinear, c.continuous_mulLinear⟩

theorem mul_apply (f : _root_.ZeroDiagonalSchwartz d n) (x : NPointDomain d n) :
    (c.mul f).1 x = c.toFun x * f.1 x := rfl

theorem finset_seminorm_mul_le (f : _root_.ZeroDiagonalSchwartz d n) (s : Finset (ℕ × ℕ)) :
    s.sup (schwartzSeminormFamily ℝ (NPointDomain d n) ℂ) (c.mul f).1 ≤
      c.bound * s.sup (schwartzSeminormFamily ℝ (NPointDomain d n) ℂ) f.1 :=
  c.finset_seminorm_mulSchwartz_le f s

end SectorFunction

omit [NeZero d] in
theorem apply_eq_zero_of_mem_equalTime (f : _root_.ZeroDiagonalSchwartz d n)
    {x : NPointDomain d n} (hx : x ∈ EqualTimeLocus d n) : f.1 x = 0 :=
  norm_eq_zero.mp ((norm_iteratedFDeriv_zero (𝕜 := ℝ)).symm.trans
    ((congrArg norm (f.2 0 x hx)).trans norm_zero))

def times (x : NPointDomain d n) : Fin n → ℝ := fun i => x i 0

omit [NeZero d] in
theorem times_injective {x : NPointDomain d n} (hx : x ∉ EqualTimeLocus d n) :
    Function.Injective (times x) :=
  fun i j h => by_contra fun hij => hx ⟨i, j, hij, h⟩

theorem sort_eq_of_monotone {t : Fin n → ℝ} (ht : Function.Injective t) {σ : Equiv.Perm (Fin n)}
    (h : Monotone (t ∘ σ)) : Tuple.sort t = σ :=
  DFunLike.coe_injective (ht.comp_left (Tuple.unique_monotone (Tuple.monotone_sort t) h))

omit [NeZero d] in
theorem sort_eventually_eq {x : NPointDomain d n} (hx : x ∉ EqualTimeLocus d n) :
    ∀ᶠ y in 𝓝 x, Tuple.sort (times y) = Tuple.sort (times x) := by
  let σ := Tuple.sort (times x)
  have hinj := times_injective hx
  have hσ : StrictMono (times x ∘ σ) :=
    (Tuple.monotone_sort (times x)).strictMono_of_injective (hinj.comp σ.injective)
  have h1 : ∀ᶠ y in 𝓝 x, ∀ i j : Fin n, i < j → y (σ i) 0 < y (σ j) 0 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_imp_distrib_left.mpr
      fun hij => ?_
    exact (isOpen_lt ((continuous_apply_apply (σ i) (0 : Fin (d + 1))))
      (continuous_apply_apply (σ j) (0 : Fin (d + 1)))).mem_nhds (hσ hij)
  filter_upwards [h1] with y hy
  have hy' : StrictMono (times y ∘ σ) := fun i j hij => hy i j hij
  refine sort_eq_of_monotone (fun i j h => ?_) hy'.monotone
  have := hy'.injective (a₁ := σ.symm i) (a₂ := σ.symm j) (by simpa using h)
  exact σ.symm.injective this

variable {ι : Type}

def orderSector (B : ℝ) (F : (Fin n → ι) → ℂ) (hF : ∀ γ, ‖F γ‖ ≤ B) (β : Fin n → ι) :
    SectorFunction d n where
  toFun x := F (β ∘ Tuple.sort (times x))
  bound := B
  norm_le _ := hF _
  locally_const x hx := by
    filter_upwards [sort_eventually_eq hx] with y hy
    rw [hy]

end PhysProof.Bridge

end

noncomputable section

open OSReconstruction
open scoped SchwartzMap InnerProductSpace

namespace PhysProof.Bridge

variable {ι : Type} {d n : ℕ} [NeZero d]

namespace WordMatrices

variable (M : WordMatrices ι)

def sector (d : ℕ) [NeZero d] {n : ℕ} (β : Fin n → ι) : SectorFunction d n :=
  orderSector (M.bound ^ n) M.val M.norm_val_le β

theorem sector_apply (β : Fin n → ι) (x : NPointDomain d n) :
    (M.sector d β).toFun x = M.val (β ∘ Tuple.sort (times x)) := rfl

theorem sector_perm (σ : Equiv.Perm (Fin n)) (α : Fin n → ι) {x : NPointDomain d n}
    (hx : x ∉ EqualTimeLocus d n) :
    (M.sector d (fun i => α (σ i))).toFun (fun i => x (σ i)) = (M.sector d α).toFun x := by
  have h1 := times_injective hx
  have h2 : Tuple.sort (times fun i => x (σ i)) = (Tuple.sort (times x)).trans σ.symm := by
    refine sort_eq_of_monotone (h1.comp σ.injective) fun i j hij => ?_
    change times x (σ (σ.symm _)) ≤ times x (σ (σ.symm _))
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact Tuple.monotone_sort (times x) hij
  rw [sector_apply, sector_apply, h2]
  refine congrArg M.val (funext fun i => ?_)
  exact congrArg α (σ.apply_symm_apply _)

theorem conj_sector_reflect (α : Fin n → ι) {x : NPointDomain d n}
    (hx : x ∉ EqualTimeLocus d n) :
    starRingEnd ℂ ((M.sector d α).toFun (timeReflectionN d x)) = (M.sector d α).toFun x := by
  have h1 := times_injective hx
  have h0 : times (timeReflectionN d x) = fun i => -times x i := by
    funext i
    simp [times, timeReflectionN, timeReflection]
  have h2 : Tuple.sort (times (timeReflectionN d x)) =
      Fin.revPerm.trans (Tuple.sort (times x)) := by
    rw [h0]
    refine sort_eq_of_monotone (neg_injective.comp h1) fun i j hij => ?_
    exact neg_le_neg (Tuple.monotone_sort (times x) (Fin.rev_le_rev.mpr hij))
  rw [sector_apply, sector_apply, h2]
  exact M.conj_val (α ∘ Tuple.sort (times x))

omit [NeZero d] in
theorem times_add (x : NPointDomain d n) (a : SpacetimeDim d) :
    Tuple.sort (times fun i => x i + a) = Tuple.sort (times x) := by
  refine ((Tuple.eq_sort_iff).mpr ⟨fun i j hij => ?_, fun i j hij h => ?_⟩).symm
  · exact add_le_add_left (Tuple.monotone_sort (times x) hij) _
  · exact Tuple.isStable_sort (times x) hij (add_right_cancel h)

variable [Fintype ι] (S : FamilyFunctions ι d)

def schwinger : SchwingerFunctions d :=
  fun _ f => ∑ β, S _ β (ofEqualTime ((M.sector d β).mul f))

end WordMatrices

namespace IsComplexFamily

variable [Fintype ι] [DecidableEq ι] {rep : OrthogonalMatrix d →* Matrix ι ι ℂ}
  {S : FamilyFunctions ι d} (h : IsComplexFamily d rep S) (M : WordMatrices ι)

include h

theorem word_continuous (n : ℕ) : Continuous (M.schwinger S n) :=
  continuous_finsetSum _ fun β _ =>
    (h.continuous n β).comp (ofEqualTime.continuous.comp (M.sector d β).mul.continuous)

theorem word_linear (n : ℕ) : IsLinearMap ℂ (M.schwinger S n) := by
  constructor
  · intro f g
    simp only [WordMatrices.schwinger, map_add, (h.linear n _).map_add, Finset.sum_add_distrib]
  · intro c f
    simp only [WordMatrices.schwinger, map_smul, (h.linear n _).map_smul, Finset.smul_sum]

theorem word_reality (n : ℕ) (f g : _root_.ZeroDiagonalSchwartz d n)
    (hfg : ∀ x, g.1 x = starRingEnd ℂ (f.1 (timeReflectionN d x))) :
    starRingEnd ℂ (M.schwinger S n f) = M.schwinger S n g := by
  rw [WordMatrices.schwinger, map_sum]
  refine Finset.sum_congr rfl fun β _ => h.reality n β _ _ fun x => ?_
  change _ * g.1 x = starRingEnd ℂ (_ * f.1 (timeReflectionN d x))
  rw [map_mul, ← hfg]
  by_cases hx : x ∈ EqualTimeLocus d n
  · rw [apply_eq_zero_of_mem_equalTime g hx, mul_zero, mul_zero]
  · rw [M.conj_sector_reflect β hx]

theorem word_translation (n : ℕ) (a : SpacetimeDim d) (f g : _root_.ZeroDiagonalSchwartz d n)
    (hfg : ∀ x, g.1 x = f.1 (fun i => x i + a)) : M.schwinger S n f = M.schwinger S n g := by
  refine Finset.sum_congr rfl fun β _ => h.translation n β a _ _ fun x => ?_
  change _ * g.1 x = _ * f.1 (fun i => x i + a)
  rw [hfg, M.sector_apply, M.sector_apply, WordMatrices.times_add]

theorem word_symmetric (n : ℕ) (σ : Equiv.Perm (Fin n)) (f g : _root_.ZeroDiagonalSchwartz d n)
    (hfg : ∀ x, g.1 x = f.1 (fun i => x (σ i))) : M.schwinger S n f = M.schwinger S n g := by
  let e : (Fin n → ι) ≃ (Fin n → ι) := Equiv.arrowCongr σ.symm (Equiv.refl ι)
  refine (Equiv.sum_comp e _).symm.trans (Finset.sum_congr rfl fun α _ => ?_)
  refine h.permutation n σ α _ _ fun x => ?_
  change _ * g.1 x = _ * f.1 (fun i => x (σ i))
  rw [← hfg]
  by_cases hx : x ∈ EqualTimeLocus d n
  · rw [apply_eq_zero_of_mem_equalTime g hx, mul_zero, mul_zero]
  · exact congrArg (· * g.1 x) (M.sector_perm σ α hx).symm

theorem word_normalized (f : _root_.ZeroDiagonalSchwartz d 0) : M.schwinger S 0 f = f.1 0 := by
  rw [WordMatrices.schwinger, Fintype.sum_unique, h.normalized]
  change (M.sector d _).toFun 0 * f.1 0 = _
  rw [M.sector_apply, M.val_zero, one_mul]

end IsComplexFamily

end PhysProof.Bridge

end

noncomputable section

open OSReconstruction
open scoped SchwartzMap InnerProductSpace

namespace PhysProof.Bridge

section tensor

variable {N : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

abbrev Tensored (N : ℕ) (H : Type) [NormedAddCommGroup H] : Type :=
  PiLp 2 fun _ : Fin N => H

def tens (u : EuclideanSpace ℂ (Fin N)) : H →L[ℂ] Tensored N H :=
  ((PiLp.continuousLinearEquiv 2 ℂ fun _ : Fin N => H).symm : (Fin N → H) →L[ℂ] _).comp
    (ContinuousLinearMap.pi fun k => u k • ContinuousLinearMap.id ℂ H)

theorem tens_apply (u : EuclideanSpace ℂ (Fin N)) (v : H) (k : Fin N) :
    tens u v k = u k • v := rfl

theorem inner_tens (u u' : EuclideanSpace ℂ (Fin N)) (v v' : H) :
    ⟪tens u v, tens u' v'⟫_ℂ = ⟪u, u'⟫_ℂ * ⟪v, v'⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [tens_apply, tens_apply, inner_smul_left, inner_smul_right, RCLike.inner_apply]
  ring

theorem norm_tens (u : EuclideanSpace ℂ (Fin N)) (v : H) : ‖tens u v‖ = ‖u‖ * ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [tens_apply, norm_smul, mul_pow]

def ampl (N : ℕ) (T : H →L[ℂ] H) : Tensored N H →L[ℂ] Tensored N H :=
  ((PiLp.continuousLinearEquiv 2 ℂ fun _ : Fin N => H).symm : (Fin N → H) →L[ℂ] _).comp
    ((ContinuousLinearMap.pi fun k => T.comp (ContinuousLinearMap.proj k)).comp
      (PiLp.continuousLinearEquiv 2 ℂ fun _ : Fin N => H : _ →L[ℂ] (Fin N → H)))

theorem ampl_apply (T : H →L[ℂ] H) (x : Tensored N H) (k : Fin N) :
    ampl N T x k = T (x k) := rfl

theorem ampl_tens (T : H →L[ℂ] H) (u : EuclideanSpace ℂ (Fin N)) (v : H) :
    ampl N T (tens u v) = tens u (T v) := by
  ext k
  rw [ampl_apply, tens_apply, tens_apply, map_smul]

theorem norm_ampl_le {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) : ‖ampl N T‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [ampl_apply]
  exact (T.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hT)

theorem inner_ampl (T : H →L[ℂ] H) (x y : Tensored N H) :
    ⟪x, ampl N T y⟫_ℂ = ∑ k, ⟪x k, T (y k)⟫_ℂ := rfl

end tensor

variable {ι : Type} [Fintype ι] {d n m : ℕ} [NeZero d] {S : FamilyFunctions ι d}

namespace WordMatrices

variable (M : WordMatrices ι) (H : FamilyHilbert S)

def frame (r : Matrix ι ι ℂ) (n : ℕ) :
    euclideanPositiveTimeSubmodule (d := d) n →L[ℂ] Tensored M.N H.H :=
  ∑ β : Fin n → ι, ∑ β' : Fin n → ι,
    (∏ i, r (β i) (β' i)) • (tens (M.vec β)).comp (H.vec n β')

theorem frame_apply (r : Matrix ι ι ℂ) (f : euclideanPositiveTimeSubmodule (d := d) n) :
    M.frame H r n f = ∑ β : Fin n → ι, ∑ β' : Fin n → ι,
      (∏ i, r (β i) (β' i)) • tens (M.vec β) (H.vec n β' f) := by
  simp only [frame, sum_apply, smul_apply, ContinuousLinearMap.comp_apply]

theorem frame_translate (r : Matrix ι ι ℂ) (v : SpacetimeDim d) (hv : 0 ≤ v 0)
    (f g : euclideanPositiveTimeSubmodule (d := d) n) (hfg : ∀ x, g.1 x = f.1 fun i => x i - v) :
    M.frame H r n g = ampl M.N (H.translate v) (M.frame H r n f) := by
  rw [frame_apply, frame_apply, map_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun β' _ => ?_
  rw [map_smul, ampl_tens, H.translate_vec v hv n _ f g hfg]

theorem frame_translate_norm_le (r : Matrix ι ι ℂ) (v : SpacetimeDim d) (hv : 0 ≤ v 0)
    (f g : euclideanPositiveTimeSubmodule (d := d) n) (hfg : ∀ x, g.1 x = f.1 fun i => x i - v) :
    ‖M.frame H r n g‖ ≤ ‖M.frame H r n f‖ := by
  rw [M.frame_translate H r v hv f g hfg]
  exact ((ampl M.N (H.translate v)).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (norm_ampl_le (H.norm_translate_le v hv)))

theorem inner_frame_eq (r : Matrix ι ι ℂ) (f : euclideanPositiveTimeSubmodule (d := d) n)
    (g : euclideanPositiveTimeSubmodule (d := d) m) :
    ⟪M.frame H (r.map (starRingEnd ℂ)) n f, M.frame H r m g⟫_ℂ =
      ∑ α : Fin n → ι, ∑ β : Fin m → ι, ⟪M.vec α, M.vec β⟫_ℂ *
        ∑ α' : Fin n → ι, ∑ β' : Fin m → ι,
          ((∏ i, r (α i) (α' i)) * ∏ i, r (β i) (β' i)) * S (n + m) (Fin.append α' β')
            (ZeroDiagonalSchwartz.ofClassical (f.1.osConjTensorProduct g.1)) := by
  simp only [frame_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right, inner_tens,
    H.inner_vec, Matrix.map_apply, map_prod, Complex.conj_conj, Finset.mul_sum]
  refine Eq.trans ?_ Finset.sum_comm
  refine Finset.sum_congr rfl fun β _ => Finset.sum_comm.trans ?_
  refine Finset.sum_congr rfl fun α _ => Finset.sum_comm.trans ?_
  refine Finset.sum_congr rfl fun α' _ => Finset.sum_congr rfl fun β' _ => ?_
  ring

end WordMatrices

end PhysProof.Bridge

end

noncomputable section

open MeasureTheory OSReconstruction Filter Topology
open scoped SchwartzMap

namespace PhysProof.Bridge

variable {d k : ℕ} [NeZero d] {J : Type} [Fintype J]

section stage

variable (c : J → ℂ) (A : J → OSIITimeContinuationStage d k)
  (hA : ∀ j, (A j).carrier = osiiTimeRightHalfPlane k)

def sumStage : OSIITimeContinuationStage d k where
  carrier := osiiTimeRightHalfPlane k
  carrier_open := isOpen_osiiTimeRightHalfPlane k
  distribution ζ := ∑ j, c j • (A j).distribution ζ
  weaklyHolomorphic χ := by
    simp only [_root_.sum_apply, _root_.smul_apply]
    exact DifferentiableOn.fun_sum fun j _ =>
      (hA j ▸ (A j).weaklyHolomorphic χ : DifferentiableOn ℂ _ _).const_smul (c j)

omit [NeZero d] in
theorem sumStage_apply (ζ : OSIITimeGapSpace k) (χ : 𝓢(Section43SpatialSpace d k, ℂ)) :
    (sumStage c A hA).distribution ζ χ = ∑ j, c j * (A j).distribution ζ χ := by
  change (∑ j, c j • (A j).distribution ζ) χ = _
  simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul]

def sumGrowth [DecidableEq J] (G : ∀ j, OSIIFullTimeStageVladimirovGrowthData (A j)) :
    OSIIFullTimeStageVladimirovGrowthData (sumStage c A hA) where
  fullCarrier := rfl
  spatialSeminorms := Finset.univ.sup fun j => (G j).spatialSeminorms
  constant := 1 + ∑ j, ‖c j‖ * (G j).constant
  polynomialDegree := Finset.univ.sup fun j => (G j).polynomialDegree
  boundaryDegree := Finset.univ.sup fun j => (G j).boundaryDegree
  constant_pos := add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (G j).constant_pos.le)
  bound ζ hζ χ := by
    rw [sumStage_apply]
    set P := Finset.univ.sup fun j => (G j).polynomialDegree
    set Q := Finset.univ.sup fun j => (G j).boundaryDegree
    set s := Finset.univ.sup fun j => (G j).spatialSeminorms
    set X := (1 + ‖ζ‖) ^ P * (1 + (osiiTimeBoundaryDistance k ζ)⁻¹) ^ Q *
      s.sup (schwartzSeminormFamily ℂ (Section43SpatialSpace d k) ℂ) χ with hX
    have hD : 0 ≤ (osiiTimeBoundaryDistance k ζ)⁻¹ := inv_nonneg.mpr Metric.infDist_nonneg
    have hX0 : 0 ≤ X := by
      have := apply_nonneg (s.sup (schwartzSeminormFamily ℂ (Section43SpatialSpace d k) ℂ)) χ
      positivity
    have h1 : ∀ j, ‖c j * (A j).distribution ζ χ‖ ≤ ‖c j‖ * (G j).constant * X := by
      intro j
      rw [norm_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left (((G j).bound ζ hζ χ).trans ?_) (norm_nonneg _)
      rw [mul_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (G j).constant_pos.le
      rw [← mul_assoc, hX]
      refine mul_le_mul (mul_le_mul (pow_le_pow_right₀ (by linarith [norm_nonneg ζ])
        (Finset.le_sup (f := fun j => (G j).polynomialDegree) (Finset.mem_univ j)))
        (pow_le_pow_right₀ (by linarith)
          (Finset.le_sup (f := fun j => (G j).boundaryDegree) (Finset.mem_univ j)))
        (by positivity) (by positivity)) ?_ (apply_nonneg _ _) (by positivity)
      exact Finset.sup_mono (f := schwartzSeminormFamily ℂ (Section43SpatialSpace d k) ℂ)
        (Finset.le_sup (f := fun j => (G j).spatialSeminorms) (Finset.mem_univ j)) χ
    calc ‖∑ j, c j * (A j).distribution ζ χ‖ ≤ ∑ j, ‖c j‖ * (G j).constant * X :=
          norm_sum_le_of_le _ fun j _ => h1 j
      _ ≤ (1 + ∑ j, ‖c j‖ * (G j).constant) * X := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (by linarith) hX0
      _ = _ := by rw [hX]; ring

theorem sumPairing (B : ∀ j, OSIIFullTimeStageTemperedBoundaryData (A j)) {η : Fin k → ℝ}
    (hη : η ∈ osiiTimePositiveCone k) {ε : ℝ} (hε : 0 < ε) (φ : 𝓢(Fin k → ℝ, ℂ))
    (χ : 𝓢(Section43SpatialSpace d k, ℂ)) :
    Integrable (fun t : Fin k → ℝ =>
      (sumStage c A hA).distribution (osiiMinkowskiTimeApproach η t ε) χ * φ t) ∧
    osiiFullTimeBoundaryPairing (sumStage c A hA) η ε φ χ =
      ∑ j, c j * osiiFullTimeBoundaryPairing (A j) η ε φ χ := by
  have h1 : (fun t : Fin k → ℝ =>
      (sumStage c A hA).distribution (osiiMinkowskiTimeApproach η t ε) χ * φ t) =
      fun t => ∑ j, c j *
        ((A j).distribution (osiiMinkowskiTimeApproach η t ε) χ * φ t) := by
    funext t
    rw [sumStage_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
  have h2 : ∀ j, Integrable fun t : Fin k → ℝ => c j *
      ((A j).distribution (osiiMinkowskiTimeApproach η t ε) χ * φ t) :=
    fun j => ((B j).slice_integrable η hη ε hε φ χ).const_mul (c j)
  constructor
  · rw [h1]
    exact integrable_finsetSum _ fun j _ => h2 j
  · rw [osiiFullTimeBoundaryPairing, h1, integral_finsetSum _ fun j _ => h2 j]
    exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

def sumBoundary (B : ∀ j, OSIIFullTimeStageTemperedBoundaryData (A j)) :
    OSIIFullTimeStageTemperedBoundaryData (sumStage c A hA) where
  fullCarrier := rfl
  orderedBoundary := ∑ j, c j • (B j).orderedBoundary
  slice_integrable η hη ε hε φ χ := (sumPairing c A hA B hη hε φ χ).1
  boundaryValue η hη φ χ := by
    have h1 : Tendsto (fun ε : ℝ => ∑ j, c j * osiiFullTimeBoundaryPairing (A j) η ε φ χ)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (∑ j, c j * (B j).orderedBoundary
          (section43OrderedPullbackTimeSpatialTensorCLM d k χ φ))) :=
      tendsto_finsetSum _ fun j _ => ((B j).boundaryValue η hη φ χ).const_mul (c j)
    have h2 : (∑ j, c j • (B j).orderedBoundary)
        (section43OrderedPullbackTimeSpatialTensorCLM d k χ φ) = ∑ j, c j *
          (B j).orderedBoundary (section43OrderedPullbackTimeSpatialTensorCLM d k χ φ) := by
      simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul]
    rw [h2]
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (sumPairing c A hA B hη hε φ χ).2.symm

theorem sumBoundary_frequency (B : ∀ j, OSIIFullTimeStageTemperedBoundaryData (A j))
    (φ : 𝓢(Fin (k * (d + 1)) → ℝ, ℂ)) :
    osiiCanonicalFrequencyDistribution (sumBoundary c A hA B).reducedBoundary φ =
      ∑ j, c j * osiiCanonicalFrequencyDistribution (B j).reducedBoundary φ := by
  change (∑ j, c j • (B j).orderedBoundary) _ = _
  simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul]
  rfl

end stage

theorem nonempty_wordContinuation_of_combination [DecidableEq J] {ι : Type}
    {S : FamilyFunctions ι d} {α : Fin (k + 1) → ι} (c : J → ℂ)
    {OS : J → ChronologicalSchwingerData d} (C : ∀ j, ChronologicalContinuation (OS j) k)
    (hS : ∀ f : _root_.ZeroDiagonalSchwartz d (k + 1),
      (∀ x ∈ tsupport (f.1 : NPointDomain d (k + 1) → ℂ),
        ∀ i j : Fin (k + 1), i < j → x i 0 < x j 0) →
      ∑ j, c j * (OS j).S (k + 1) f = S (k + 1) α (ofEqualTime f)) :
    Nonempty (WordContinuation S k α) := by
  have hA : ∀ j, (C j).stage.carrier = osiiTimeRightHalfPlane k := fun j => (C j).growth.fullCarrier
  refine ⟨⟨sumStage c (fun j => (C j).stage) hA, sumGrowth c _ hA fun j => (C j).growth,
    sumBoundary c _ hA fun j => (C j).boundary, fun φ hφ => ?_, fun f hf hord => ?_⟩⟩
  · rw [sumBoundary_frequency]
    exact Finset.sum_eq_zero fun j _ => by rw [(C j).energy φ hφ, mul_zero]
  · rw [← hS f hord]
    simp only [sumStage_apply]
    rw [integral_finsetSum _ fun j _ => (integrable_slice _ (hA j) f.1 hf hord).const_mul (c j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, (C j).integral_eq_schwinger f hf hord]

end PhysProof.Bridge

end

noncomputable section

open scoped InnerProductSpace Classical

namespace PhysProof.Bridge

variable {ι : Type} {n : ℕ}

abbrev PathSpace (n : ℕ) : Type := EuclideanSpace ℂ (Fin (n + 1))

def pathMatrix (a : Fin n → ι) (i : ι) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun p q =>
  if ∃ j : Fin n, a j = i ∧ ((p = j.castSucc ∧ q = j.succ) ∨ (q = j.castSucc ∧ p = j.succ))
    then 1 else 0

def pathOp (a : Fin n → ι) (i : ι) : PathSpace n →L[ℂ] PathSpace n :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (pathMatrix a i)

theorem pathOp_apply (a : Fin n → ι) (i : ι) (v : PathSpace n) (p : Fin (n + 1)) :
    pathOp a i v p = ∑ q, pathMatrix a i p q * v q := rfl

theorem pathOp_symmetric (a : Fin n → ι) (i : ι) (x y : PathSpace n) :
    ⟪pathOp a i x, y⟫_ℂ = ⟪x, pathOp a i y⟫_ℂ := by
  have h : ∀ p q, starRingEnd ℂ (pathMatrix a i p q) = pathMatrix a i q p := by
    intro p q
    simp only [pathMatrix, apply_ite (starRingEnd ℂ), map_one, map_zero]
    refine if_congr (exists_congr fun j => and_congr_right fun _ => or_comm) rfl rfl
  simp only [PiLp.inner_apply, RCLike.inner_apply, pathOp_apply, map_sum, map_mul, h,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  ring

def pathWord (a : Fin n → ι) (l : List ι) : PathSpace n →L[ℂ] PathSpace n :=
  l.foldr (fun i T => (pathOp a i).comp T) (ContinuousLinearMap.id ℂ _)

theorem pathWord_cons (a : Fin n → ι) (i : ι) (l : List ι) (v : PathSpace n) :
    pathWord a (i :: l) v = pathOp a i (pathWord a l v) := rfl

theorem foldr_eq_pathWord (a : Fin n → ι) (l : List ι) (v : PathSpace n) :
    l.foldr (fun i w => pathOp a i w) v = pathWord a l v := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.foldr_cons, ih, pathWord_cons]

theorem pathMatrix_eq_zero (a : Fin n → ι) (i : ι) {p q : Fin (n + 1)}
    (h : (p : ℕ) + 1 < q) : pathMatrix a i p q = 0 := by
  refine ite_eq_right ?_
  rintro ⟨j, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · simp at h
  · simp only [Fin.val_succ, Fin.val_castSucc] at h
    omega

theorem pathMatrix_succ (a : Fin n → ι) (i : ι) (j : Fin n) :
    pathMatrix a i j.castSucc j.succ = if a j = i then 1 else 0 := by
  refine if_congr ⟨?_, fun h => ⟨j, h, Or.inl ⟨rfl, rfl⟩⟩⟩ rfl rfl
  rintro ⟨j', h, ⟨h1, -⟩ | ⟨h1, h2⟩⟩
  · rwa [Fin.castSucc_injective n h1]
  · have h3 := congrArg Fin.val h1
    have h4 := congrArg Fin.val h2
    simp only [Fin.val_succ, Fin.val_castSucc] at h3 h4
    omega

def corner (p : Fin (n + 1)) : PathSpace n := EuclideanSpace.single p 1

theorem pathWord_drop (a b : Fin n → ι) (t : ℕ) : ∀ (j : ℕ) (hj : j + t = n),
    (∀ q : Fin (n + 1), (q : ℕ) < j →
      pathWord a ((List.ofFn b).drop j) (corner (Fin.last n)) q = 0) ∧
    pathWord a ((List.ofFn b).drop j) (corner (Fin.last n)) ⟨j, by omega⟩ =
      if ∀ l : Fin n, j ≤ l → b l = a l then 1 else 0 := by
  induction t with
  | zero =>
    intro j hj
    obtain rfl : j = n := by omega
    have h1 : (List.ofFn b).drop j = [] := List.drop_eq_nil_of_le (by simp)
    rw [h1]
    constructor
    · intro q hq
      change (EuclideanSpace.single (Fin.last j) (1 : ℂ) : PathSpace j) q = 0
      rw [PiLp.single_apply, ite_eq_right]
      rintro rfl
      simp at hq
    · change (EuclideanSpace.single (Fin.last j) (1 : ℂ) : PathSpace j) (Fin.last j) = _
      rw [PiLp.single_apply, ite_eq_left rfl, ite_eq_left]
      intro l hl
      omega
  | succ t ih =>
    intro j hj
    have hjn : j < n := by omega
    obtain ⟨h1, h2⟩ := ih (j + 1) (by omega)
    have h3 : (List.ofFn b).drop j = b ⟨j, hjn⟩ :: (List.ofFn b).drop (j + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hjn), List.getElem_ofFn]
    rw [h3]
    constructor
    · intro q hq
      rw [pathWord_cons, pathOp_apply]
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hr : (r : ℕ) < j + 1
      · rw [h1 r hr, mul_zero]
      · rw [pathMatrix_eq_zero a _ (by omega), zero_mul]
    · rw [pathWord_cons, pathOp_apply, Finset.sum_eq_single (⟨j + 1, by omega⟩ : Fin (n + 1))]
      · rw [h2]
        have h4 := pathMatrix_succ a (b ⟨j, hjn⟩) ⟨j, hjn⟩
        rw [show pathMatrix a (b ⟨j, hjn⟩) ⟨j, _⟩ ⟨j + 1, _⟩ = _ from h4, ite_mul, one_mul,
          zero_mul, ← ite_and]
        refine if_congr ⟨fun ⟨h5, h6⟩ l hl => ?_, fun h5 => ⟨(h5 ⟨j, hjn⟩ le_rfl).symm,
          fun l hl => h5 l (by omega)⟩⟩ rfl rfl
        rcases hl.eq_or_lt with h7 | h7
        · obtain rfl : l = ⟨j, hjn⟩ := Fin.ext h7.symm
          exact h5.symm
        · exact h6 l h7
      · intro r _ hr
        have hr' : (r : ℕ) ≠ j + 1 := fun h => hr (Fin.ext h)
        by_cases hr2 : (r : ℕ) < j + 1
        · rw [h1 r hr2, mul_zero]
        · rw [pathMatrix_eq_zero a _ (show j + 1 < (r : ℕ) by omega), zero_mul]
      · intro h
        exact absurd (Finset.mem_univ _) h

theorem inner_pathWord (a b : Fin n → ι) :
    ⟪corner 0, pathWord a (List.ofFn b) (corner (Fin.last n))⟫_ℂ = if b = a then 1 else 0 := by
  have h := (pathWord_drop a b n 0 (Nat.zero_add n)).2
  rw [List.drop_zero] at h
  rw [corner, EuclideanSpace.inner_single_left, map_one, one_mul]
  refine Eq.trans h (if_congr ?_ rfl rfl)
  simp [funext_iff]

section polarization

variable [Fintype ι] (a : Fin n → ι) (hn : n ≠ 0)

def polarState (n : ℕ) (r : Fin 4) : PathSpace n :=
  ((√2)⁻¹ : ℂ) • (corner (Fin.last n) + Complex.I ^ (r : ℕ) • corner 0)

theorem inner_polarState (r : Fin 4) (T : PathSpace n →L[ℂ] PathSpace n) :
    ⟪polarState n r, T (polarState n r)⟫_ℂ = 2⁻¹ *
      (⟪corner (Fin.last n), T (corner (Fin.last n))⟫_ℂ + ⟪corner 0, T (corner 0)⟫_ℂ +
        Complex.I ^ (r : ℕ) * ⟪corner (Fin.last n), T (corner 0)⟫_ℂ +
        (-Complex.I) ^ (r : ℕ) * ⟪corner 0, T (corner (Fin.last n))⟫_ℂ) := by
  have h2 : ((√2 : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) : ℂ)⁻¹ = 2⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have h1 : (-Complex.I) ^ (r : ℕ) * Complex.I ^ (r : ℕ) = 1 := by
    rw [← mul_pow]
    simp
  simp only [polarState, map_smul, map_add, inner_smul_left, inner_smul_right, inner_add_left,
    inner_add_right, map_pow, Complex.conj_I, map_inv₀, Complex.conj_ofReal]
  linear_combination (⟪corner (Fin.last n), T (corner (Fin.last n))⟫_ℂ +
    (-Complex.I) ^ (r : ℕ) * ⟪corner 0, T (corner (Fin.last n))⟫_ℂ +
    Complex.I ^ (r : ℕ) * ⟪corner (Fin.last n), T (corner 0)⟫_ℂ +
    Complex.I ^ (r : ℕ) * (-Complex.I) ^ (r : ℕ) * ⟪corner 0, T (corner 0)⟫_ℂ) * h2 +
      (2⁻¹ * ⟪corner 0, T (corner 0)⟫_ℂ) * h1

include hn in
theorem norm_polarState (r : Fin 4) : ‖polarState n r‖ = 1 := by
  have h1 := inner_polarState (n := n) r (ContinuousLinearMap.id ℂ _)
  have h0 : (Fin.last n) ≠ 0 := fun h => hn (by simpa using congrArg Fin.val h)
  simp only [ContinuousLinearMap.id_apply, corner, EuclideanSpace.inner_single_left,
    PiLp.single_apply, map_one, one_mul, ite_eq_right h0, ite_eq_right h0.symm, ite_true, mul_zero, add_zero]
    at h1
  rw [inner_self_eq_norm_sq_to_K] at h1
  have h2 : ‖polarState n r‖ ^ 2 = 1 := by
    have h3 : ((‖polarState n r‖ ^ 2 : ℝ) : ℂ) = 1 := by
      push_cast
      exact h1.trans (by norm_num)
    exact_mod_cast h3
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h2

def polarMatrices (r : Fin 4) : WordMatrices ι where
  N := n + 1
  A := pathOp a
  state := polarState n r
  bound := 1 + ∑ i, ‖pathOp a i‖
  one_le_bound := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  norm_A_le i := (Finset.single_le_sum (f := fun i => ‖pathOp a i‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  symmetric := pathOp_symmetric a
  norm_state := norm_polarState hn r

theorem polarMatrices_val (r : Fin 4) (b : Fin n → ι) :
    (polarMatrices a hn r).val b =
      ⟪polarState n r, pathWord a (List.ofFn b) (polarState n r)⟫_ℂ :=
  congrArg (fun v => ⟪polarState n r, v⟫_ℂ) (foldr_eq_pathWord a _ _)

theorem polarization (b : Fin n → ι) :
    ∑ r : Fin 4, (2⁻¹ * Complex.I ^ (r : ℕ)) * (polarMatrices a hn r).val b =
      if b = a then 1 else 0 := by
  rw [← inner_pathWord]
  simp only [polarMatrices_val, inner_polarState, Fin.sum_univ_four]
  have h2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have h3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, h2]; ring
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl,
    pow_zero, pow_one, h2, h3, neg_pow Complex.I]
  linear_combination (2⁻¹ * (⟪corner (Fin.last n), pathWord a (List.ofFn b) (corner 0)⟫_ℂ -
    ⟪corner 0, pathWord a (List.ofFn b) (corner (Fin.last n))⟫_ℂ)) * h2

end polarization

end PhysProof.Bridge

end

noncomputable section

open OSReconstruction
open scoped SchwartzMap InnerProductSpace

namespace PhysProof.Bridge

variable {ι : Type} {d n m : ℕ} [NeZero d]

namespace WordMatrices

variable (M : WordMatrices ι)

omit [NeZero d] in
theorem not_mem_equalTime_of_reflected {x : NPointDomain d (n + m)}
    (hx : x ∈ ReflectedChronologicalRegion d n m) : x ∉ EqualTimeLocus d (n + m) := by
  obtain ⟨h1, h2, h3⟩ := hx
  have hinj1 : Function.Injective fun i => splitFirst n m x i 0 :=
    StrictAnti.injective fun i j hij => h1 i j hij
  have hinj2 : Function.Injective fun i => splitLast n m x i 0 :=
    StrictMono.injective fun i j hij => h2 i j hij
  rintro ⟨i, j, hij, h⟩
  induction i using Fin.addCases with
  | left i => induction j using Fin.addCases with
    | left j => exact hij (congrArg _ (hinj1 h))
    | right j => exact (h3 i j).ne h
  | right i => induction j using Fin.addCases with
    | left j => exact (h3 j i).ne h.symm
    | right j => exact hij (congrArg _ (hinj2 h))

def reflectPerm (n m : ℕ) : Equiv.Perm (Fin (n + m)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr Fin.revPerm (Equiv.refl _)).trans finSumFinEquiv)

theorem reflectPerm_castAdd (i : Fin n) :
    reflectPerm n m (Fin.castAdd m i) = Fin.castAdd m (Fin.rev i) := by
  simp [reflectPerm]

theorem reflectPerm_natAdd (i : Fin m) :
    reflectPerm n m (Fin.natAdd n i) = Fin.natAdd n i := by
  simp [reflectPerm]

theorem sector_reflected (α : Fin n → ι) (β : Fin m → ι) {x : NPointDomain d (n + m)}
    (hx : x ∈ ReflectedChronologicalRegion d n m) :
    (M.sector d (Fin.append α β)).toFun x = ⟪M.vec α, M.vec β⟫_ℂ := by
  have hinj := times_injective (not_mem_equalTime_of_reflected hx)
  obtain ⟨h1, h2, h3⟩ := hx
  have hsort : Tuple.sort (times x) = reflectPerm n m := by
    refine sort_eq_of_monotone hinj (monotone_iff_forall_lt.mpr fun i j hij => ?_)
    change x (reflectPerm n m i) 0 ≤ x (reflectPerm n m j) 0
    induction i using Fin.addCases with
    | left i => induction j using Fin.addCases with
      | left j =>
        rw [reflectPerm_castAdd, reflectPerm_castAdd]
        exact (h1 _ _ (Fin.rev_lt_rev.mpr hij)).le
      | right j =>
        rw [reflectPerm_castAdd, reflectPerm_natAdd]
        exact (h3 _ _).le
    | right i => induction j using Fin.addCases with
      | left j =>
        have h4 : n + (i : ℕ) < j := hij
        omega
      | right j =>
        rw [reflectPerm_natAdd, reflectPerm_natAdd]
        exact (h2 i j (by simpa using hij)).le
  rw [sector_apply, hsort, ← M.val_append_rev]
  refine congrArg M.val (funext fun i => ?_)
  induction i using Fin.addCases with
  | left i => simp [reflectPerm_castAdd]
  | right i => simp [reflectPerm_natAdd]

end WordMatrices

namespace IsComplexFamily

variable [Fintype ι] [DecidableEq ι] {rep : OrthogonalMatrix d →* Matrix ι ι ℂ}
  {S : FamilyFunctions ι d} (h : IsComplexFamily d rep S) (M : WordMatrices ι)
  (H : FamilyHilbert S)

include h

theorem schwinger_reflected (k : _root_.ZeroDiagonalSchwartz d (n + m))
    (hk : ∀ x, k.1 x ≠ 0 → x ∈ ReflectedChronologicalRegion d n m) :
    M.schwinger S (n + m) k = ∑ α : Fin n → ι, ∑ β : Fin m → ι,
      ⟪M.vec α, M.vec β⟫_ℂ * S (n + m) (Fin.append α β) (ofEqualTime k) := by
  rw [WordMatrices.schwinger, ← Fintype.sum_prod_type', ← (Fin.appendEquiv n m).sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← smul_eq_mul, ← (h.linear _ _).map_smul]
  refine congrArg _ (Subtype.ext (SchwartzMap.ext fun x => ?_))
  change (M.sector d (Fin.append p.1 p.2)).toFun x * k.1 x = _ * k.1 x
  by_cases h0 : k.1 x = 0
  · rw [h0, mul_zero, mul_zero]
  · rw [M.sector_reflected _ _ (hk x h0)]

theorem inner_frame (R : OrthogonalMatrix d) (f : euclideanPositiveTimeSubmodule (d := d) n)
    (g : euclideanPositiveTimeSubmodule (d := d) m) (k : _root_.ZeroDiagonalSchwartz d (n + m))
    (hk : ∀ x, k.1 x = starRingEnd ℂ (f.1 fun i => timeReflection d
      ((R : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ).mulVec (splitFirst n m x i))) *
        g.1 fun j => (R : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ).mulVec (splitLast n m x j))
    (hreg : ∀ x, k.1 x ≠ 0 → x ∈ ReflectedChronologicalRegion d n m) :
    ⟪M.frame H ((rep R⁻¹).map (starRingEnd ℂ)) n f, M.frame H (rep R⁻¹) m g⟫_ℂ =
      M.schwinger S (n + m) k := by
  rw [h.schwinger_reflected M k hreg, M.inner_frame_eq]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => congrArg _ ?_
  have hinv : ∀ y : SpacetimeDim d, (R : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ).mulVec
      (((R⁻¹ : OrthogonalMatrix d) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ).mulVec y) = y := by
    intro y
    have h1 : (R : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) *
        ((R⁻¹ : OrthogonalMatrix d) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) = 1 :=
      congrArg Subtype.val (mul_inv_cancel R)
    rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
  have hv := VanishesToInfiniteOrderOnCoincidence_osConjTensorProduct_of_tsupport_subset_orderedPositiveTimeRegion
    f.1 g.1 f.2 g.2
  rw [h.rotation (n + m) R⁻¹ (Fin.append α β)
    (ZeroDiagonalSchwartz.ofClassical (f.1.osConjTensorProduct g.1)) (ofEqualTime k) ?_]
  · rw [← (Fin.appendEquiv n m).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun α' _ => Finset.sum_congr rfl fun β' _ => ?_
    simp only [Fin.appendEquiv, Equiv.coe_fn_mk, Fin.prod_univ_add, Fin.append_left,
      Fin.append_right]
  · intro x
    rw [ZeroDiagonalSchwartz.ofClassical_of_vanishes _ hv]
    refine (hk _).trans ?_
    simp only [splitFirst, splitLast, hinv]
    rfl

include H in
theorem positive (F : BorchersSequence d)
    (hF : ∀ n, tsupport (F.funcs n : NPointDomain d n → ℂ) ⊆ OrderedPositiveTimeRegion d n) :
    0 ≤ (OSInnerProduct d (M.schwinger S) F F).re := by
  let v : Tensored M.N H.H := ∑ n ∈ Finset.range (F.bound + 1), M.frame H 1 n ⟨F.funcs n, hF n⟩
  have h1 : ((rep 1⁻¹).map (starRingEnd ℂ) : Matrix ι ι ℂ) = 1 := by
    rw [inv_one, map_one, Matrix.map_one _ (map_zero _) (map_one _)]
  have h2 : OSInnerProduct d (M.schwinger S) F F = ⟪v, v⟫_ℂ := by
    simp only [v, sum_inner, inner_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
    have hv := _root_.VanishesToInfiniteOrderOnCoincidence_osConjTensorProduct_of_tsupport_subset_orderedPositiveTimeRegion
      (F.funcs n) (F.funcs m) (hF n) (hF m)
    rw [_root_.ZeroDiagonalSchwartz.ofClassical_of_vanishes _ hv]
    have h3 := h.inner_frame M H 1 ⟨F.funcs n, hF n⟩ ⟨F.funcs m, hF m⟩ ⟨_, hv⟩ (fun x => ?_)
      fun x hx => ?_
    · rw [h1, inv_one, map_one] at h3
      exact h3.symm
    · simp only [OneMemClass.coe_one, Matrix.one_mulVec]
      rfl
    · have h4 := hF n (subset_tsupport _ (Function.mem_support.mpr fun h0 => hx
        (mul_eq_zero_of_left (show (F.funcs n).osConj (splitFirst n m x) = 0 by
          rw [SchwartzNPoint.osConj_apply, h0, map_zero]) _)))
      have h5 := hF m (subset_tsupport _ (Function.mem_support.mpr fun h0 => hx
        (mul_eq_zero_of_right _ h0)))
      have h6 : ∀ i, timeReflectionN d (splitFirst n m x) i 0 = -splitFirst n m x i 0 :=
        fun i => by simp [timeReflectionN, timeReflection]
      refine ⟨fun i j hij => ?_, fun i j hij => (h5 i).2 j hij, fun i j => ?_⟩
      · have := (h4 i).2 j hij
        rw [h6, h6] at this
        linarith
      · have h7 := (h4 i).1
        have h8 := (h5 j).1
        rw [h6] at h7
        linarith
  rw [h2, inner_self_eq_norm_sq_to_K]
  exact_mod_cast sq_nonneg ‖v‖

end IsComplexFamily

end PhysProof.Bridge

end

noncomputable section

open OSReconstruction
open scoped SchwartzMap InnerProductSpace

namespace PhysProof.Bridge

variable {ι : Type} [Fintype ι] {d : ℕ} [NeZero d] {S : FamilyFunctions ι d}

def HasGrowth (S : FamilyFunctions ι d) (s : ℕ) (a b c : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ ∀ (n : ℕ) (α : Fin n → ι) (f : ZeroDiagonalSchwartz d n),
    ‖S n α f‖ ≤ a * b ^ n * (n.factorial : ℝ) ^ c * osArityLinearSchwartzSeminorm d n s f.1

def wordBase (M : WordMatrices ι) (b L : ℝ) : ℝ :=
  b * ((Fintype.card ι + 1) ^ 2 * L * M.bound)

section constants

variable (M : WordMatrices ι) {b L : ℝ}

theorem wordBase_pos (hb : 0 < b) (hL : 1 ≤ L) : 0 < wordBase M b L := by
  have := M.one_le_bound
  unfold wordBase
  positivity

theorem card_mul_bound_le (hb : 0 < b) (hL : 1 ≤ L) :
    Fintype.card ι * b * M.bound ≤ wordBase M b L := by
  have h1 := M.one_le_bound
  have h2 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have h3 : (Fintype.card ι : ℝ) ≤ (Fintype.card ι + 1) ^ 2 * L := by
    have h4 : (Fintype.card ι : ℝ) ≤ (Fintype.card ι + 1) ^ 2 := by nlinarith
    exact h4.trans (le_mul_of_one_le_right (by positivity) hL)
  calc Fintype.card ι * b * M.bound = b * (Fintype.card ι * M.bound) := by ring
    _ ≤ b * ((Fintype.card ι + 1) ^ 2 * L * M.bound) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 (by linarith)) hb.le

end constants

theorem norm_schwinger_le (M : WordMatrices ι) {s : ℕ} {a b c L : ℝ} (hS : HasGrowth S s a b c)
    (hL : 1 ≤ L) (n : ℕ) (f : _root_.ZeroDiagonalSchwartz d n) :
    ‖M.schwinger S n f‖ ≤ a * wordBase M b L ^ n * (n.factorial : ℝ) ^ c *
      osArityLinearSchwartzSeminorm d n s f.1 := by
  obtain ⟨ha, hb, hS⟩ := hS
  have hW : 0 ≤ M.bound := zero_le_one.trans M.one_le_bound
  set p := osArityLinearSchwartzSeminorm d n s f.1 with hpdef
  have hp : 0 ≤ p := apply_nonneg _ _
  have hfac : 0 ≤ (n.factorial : ℝ) ^ c := by positivity
  have h1 : ∀ β : Fin n → ι, ‖S n β (ofEqualTime ((M.sector d β).mul f))‖ ≤
      a * b ^ n * (n.factorial : ℝ) ^ c * (M.bound ^ n * p) := fun β =>
    (hS n β _).trans (mul_le_mul_of_nonneg_left ((M.sector d β).finset_seminorm_mul_le f _)
      (by positivity))
  calc ‖M.schwinger S n f‖
      ≤ ∑ _β : Fin n → ι, a * b ^ n * (n.factorial : ℝ) ^ c * (M.bound ^ n * p) :=
        norm_sum_le_of_le _ fun β _ => h1 β
    _ = a * (Fintype.card ι * b * M.bound) ^ n * (n.factorial : ℝ) ^ c * p := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
          mul_pow, mul_pow]
        push_cast
        ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ?_ ha.le) hfac) hp
        exact pow_le_pow_left₀ (by positivity) (card_mul_bound_le M hb hL) n

def vectorBound (d : ℕ) [NeZero d] (s : ℕ) (a b c : ℝ) (n : ℕ) (f : SchwartzNPoint d n) : ℝ :=
  (a * b ^ (n + n) * ((n + n).factorial : ℝ) ^ c) *
    ((2 : ℝ) ^ ((n + n) * s + (n + n) * s + 1) *
      ((Finset.Iic ((n + n) * s, (n + n) * s)).sup
        (schwartzSeminormFamily ℝ (NPointDomain d n) ℂ) f) ^ 2)

omit [Fintype ι] in
theorem norm_vec_sq_le (H : FamilyHilbert S) {s : ℕ} {a b c : ℝ} (hS : HasGrowth S s a b c)
    (n : ℕ) (α : Fin n → ι) (f : euclideanPositiveTimeSubmodule (d := d) n) :
    ‖H.vec n α f‖ ^ 2 ≤ vectorBound d s a b c n f.1 := by
  obtain ⟨ha, hb, hS⟩ := hS
  have hv := VanishesToInfiniteOrderOnCoincidence_osConjTensorProduct_of_tsupport_subset_orderedPositiveTimeRegion
    f.1 f.1 f.2 f.2
  have h1 : ‖H.vec n α f‖ ^ 2 = (S (n + n) (Fin.append α α)
      (ZeroDiagonalSchwartz.ofClassical (f.1.osConjTensorProduct f.1))).re := by
    rw [← H.inner_vec, inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [h1]
  refine (Complex.re_le_norm _).trans ((hS _ _ _).trans ?_)
  rw [ZeroDiagonalSchwartz.ofClassical_of_vanishes _ hv]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact osiiFiniteSchwartzSeminorm_osConjTensorProduct_le (d := d) ((n + n) * s) f.1

theorem norm_frame_sq_le (M : WordMatrices ι) (H : FamilyHilbert S) {s : ℕ} {a b c L : ℝ}
    (hS : HasGrowth S s a b c) (hL : 1 ≤ L) (r : Matrix ι ι ℂ) (hr : ∀ i j, ‖r i j‖ ≤ L)
    (n : ℕ) (f : euclideanPositiveTimeSubmodule (d := d) n) :
    ‖M.frame H r n f‖ ^ 2 ≤ vectorBound d s a (wordBase M b L) c n f.1 := by
  have hW : 0 ≤ M.bound := zero_le_one.trans M.one_le_bound
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  obtain ⟨ha, hb, -⟩ := id hS
  set V := vectorBound d s a b c n f.1 with hV
  have hV0 : 0 ≤ V := by unfold V vectorBound; positivity
  have h1 : ∀ β : Fin n → ι, ‖H.vec n β f‖ ≤ √V := fun β =>
    Real.le_sqrt_of_sq_le (norm_vec_sq_le H hS n β f)
  have h2 : ∀ β β' : Fin n → ι,
      ‖(∏ i, r (β i) (β' i)) • tens (M.vec β) (H.vec n β' f)‖ ≤ L ^ n * (M.bound ^ n * √V) := by
    intro β β'
    rw [norm_smul, norm_tens]
    refine mul_le_mul ?_ (mul_le_mul (M.norm_vec_le β) (h1 β') (norm_nonneg _) (by positivity))
      (by positivity) (by positivity)
    rw [norm_prod]
    refine (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => hr _ _).trans (le_of_eq ?_)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h3 : ‖M.frame H r n f‖ ≤ ((Fintype.card ι + 1) ^ 2 * L * M.bound) ^ n * √V := by
    rw [M.frame_apply]
    calc _ ≤ ∑ _β : Fin n → ι, ∑ _β' : Fin n → ι, L ^ n * (M.bound ^ n * √V) :=
          norm_sum_le_of_le _ fun β _ => norm_sum_le_of_le _ fun β' _ => h2 β β'
      _ = ((Fintype.card ι : ℝ) ^ 2 * L * M.bound) ^ n * √V := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul, mul_pow]
          push_cast
          ring
      _ ≤ _ := by gcongr; linarith
  calc ‖M.frame H r n f‖ ^ 2
      ≤ (((Fintype.card ι + 1) ^ 2 * L * M.bound) ^ n * √V) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h3 2
    _ = ((Fintype.card ι + 1) ^ 2 * L * M.bound) ^ (n + n) * V := by
        rw [mul_pow, Real.sq_sqrt hV0, pow_add, sq]
    _ = _ := by
        rw [hV, vectorBound, vectorBound, wordBase, mul_pow b]
        ring

end PhysProof.Bridge

end

noncomputable section

open OSReconstruction
open scoped SchwartzMap InnerProductSpace

namespace PhysProof.Bridge

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ} [NeZero d]
  {rep : OrthogonalMatrix d →* Matrix ι ι ℂ} {S : FamilyFunctions ι d}

def translateSource {n : ℕ} (v : SpacetimeDim d) (hv : 0 ≤ v 0)
    (g : euclideanPositiveTimeSubmodule (d := d) n) : euclideanPositiveTimeSubmodule (d := d) n :=
  ⟨translateSchwartzConfiguration (fun _ => -v) g.1, by
    change tsupport _ ⊆ _
    rw [OSIIChapterV.tsupport_translateSchwartzConfiguration_eq_preimage]
    intro x hx i
    have h1 : ∀ i, (x + (fun _ => -v) : NPointDomain d n) i 0 = x i 0 - v 0 := fun i => (sub_eq_add_neg _ _).symm
    have h2 := g.2 hx i
    simp only [Homeomorph.coe_addRight, h1] at h2
    exact ⟨by linarith [h2.1], fun j hij => by linarith [h2.2 j hij]⟩⟩

theorem translateSource_apply {n : ℕ} (v : SpacetimeDim d) (hv : 0 ≤ v 0)
    (g : euclideanPositiveTimeSubmodule (d := d) n) (x : NPointDomain d n) :
    (translateSource v hv g).1 x = g.1 fun i => x i - v :=
  congrArg g.1 (funext fun _ => (sub_eq_add_neg _ _).symm)

def orthogonalOf (R : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (hR : R.transpose * R = 1) :
    OrthogonalMatrix d :=
  ⟨R, (Matrix.mem_orthogonalGroup_iff' (Fin (d + 1)) ℝ).mpr hR⟩

variable (h : IsComplexFamily d rep S) (M : WordMatrices ι) (H : FamilyHilbert S)

def wordDirection (R : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (hR : R.transpose * R = 1) :
    DirectionalBranch d (M.schwinger S) R where
  H := Tensored M.N H.H
  evolution z := ampl M.N (H.evolution z)
  evolution_norm_le_one z hz := norm_ampl_le (H.norm_evolution_le z hz)
  evolution_differentiableOn x y :=
    DifferentiableOn.fun_sum fun k _ => H.differentiableOn_evolution (x k) (y k)
  left := M.frame H ((rep (orthogonalOf R hR)⁻¹).map (starRingEnd ℂ))
  right := M.frame H (rep (orthogonalOf R hR)⁻¹)
  right_translate_norm_le n v hv f g hfg := M.frame_translate_norm_le H _ v hv f g hfg
  edge n m f g t ht k hk hsupp := by
    let v : SpacetimeDim d := fun μ => if μ = 0 then t else 0
    have hv : 0 ≤ v 0 := ht.le
    change ⟪_, ampl M.N (H.evolution t) _⟫_ℂ = _
    rw [H.evolution_ofReal t ht, ← M.frame_translate H _ v hv g (translateSource v hv g)
      fun x => translateSource_apply v hv g x]
    refine h.inner_frame M H (orthogonalOf R hR) f _ k (fun x => ?_)
      fun x hx => hsupp (subset_tsupport _ hx)
    rw [hk, translateSource_apply]
    rfl

section data

variable {s : ℕ} {a b c L : ℝ} (hS : HasGrowth S s a b c) (hL : 1 ≤ L)
  (hrep : ∀ R i j, ‖rep R i j‖ ≤ L)

include hS hL hrep

theorem wordDirection_left_le (R : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (hR : R.transpose * R = 1) (n : ℕ) (f : euclideanPositiveTimeSubmodule (d := d) n) :
    ‖(wordDirection h M H R hR).left n f‖ ^ 2 ≤ vectorBound d s a (wordBase M b L) c n f.1 :=
  norm_frame_sq_le M H hS hL _ (fun i j => by
    rw [Matrix.map_apply, RCLike.norm_conj]
    exact hrep _ i j) n f

theorem wordDirection_right_le (R : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (hR : R.transpose * R = 1) (n : ℕ) (f : euclideanPositiveTimeSubmodule (d := d) n) :
    ‖(wordDirection h M H R hR).right n f‖ ^ 2 ≤ vectorBound d s a (wordBase M b L) c n f.1 :=
  norm_frame_sq_le M H hS hL _ (hrep _) n f

def wordData : ChronologicalSchwingerData d where
  S := M.schwinger S
  E0_tempered := h.word_continuous M
  E0_linear := h.word_linear M
  E0_reality := h.word_reality M
  E1_translation_invariant := h.word_translation M
  E2_reflection_positive := h.positive M H
  E3_symmetric := h.word_symmetric M
  direction R hR _ := wordDirection h M H R hR
  direction_bound := ChronologicalSchwingerData.direction_bound_of_growth
    (fun R hR _ => wordDirection h M H R hR) s a (wordBase M b L) c hS.1
    (wordBase_pos M hS.2.1 hL)
    (fun R hR _ => wordDirection_left_le h M H hS hL hrep R hR)
    (fun R hR _ => wordDirection_right_le h M H hS hL hrep R hR)

def wordGrowth : OSArityLinearGrowthCondition d (wordData h M H hS hL hrep) where
  normalized_zero := h.word_normalized M
  sobolev_index := s
  alpha := a
  beta := wordBase M b L
  gamma := c
  alpha_pos := hS.1
  beta_pos := wordBase_pos M hS.2.1 hL
  growth_estimate := norm_schwinger_le M hS hL
  direction_left R hR _ := wordDirection_left_le h M H hS hL hrep R hR
  direction_right R hR _ := wordDirection_right_le h M H hS hL hrep R hR

end data

include h H in
theorem exists_wordContinuation (hb : ∃ C, ∀ R i j, ‖rep R i j‖ ≤ C) :
    ∃ OS : ChronologicalSchwingerData d, OS.S = M.schwinger S ∧
      ∀ k, Nonempty (ChronologicalContinuation OS k) := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨s, a, b, c, hS⟩ := h.growth
  have hrep : ∀ R i j, ‖rep R i j‖ ≤ max C 1 := fun R i j => (hC R i j).trans (le_max_left _ _)
  obtain ⟨K, -⟩ := exists_chronologicalContinuation _
    (wordGrowth h M H hS (le_max_right C 1) hrep)
  exact ⟨_, rfl, fun k => ⟨K k⟩⟩

end PhysProof.Bridge

end

noncomputable section

open OSReconstruction
open scoped SchwartzMap Classical

namespace PhysProof.Bridge

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d n : ℕ} [NeZero d]
  {rep : OrthogonalMatrix d →* Matrix ι ι ℂ} {S : FamilyFunctions ι d}

theorem schwinger_ordered (h : IsComplexFamily d rep S) (M : WordMatrices ι)
    (f : _root_.ZeroDiagonalSchwartz d n)
    (hf : ∀ x ∈ tsupport (f.1 : NPointDomain d n → ℂ),
      ∀ i j : Fin n, i < j → x i 0 < x j 0) :
    M.schwinger S n f = ∑ β : Fin n → ι, M.val β * S n β (ofEqualTime f) := by
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [← smul_eq_mul, ← (h.linear _ _).map_smul]
  refine congrArg _ (Subtype.ext (SchwartzMap.ext fun x => ?_))
  change (M.sector d β).toFun x * f.1 x = _ * f.1 x
  by_cases h0 : f.1 x = 0
  · rw [h0, mul_zero, mul_zero]
  · have h1 : StrictMono (times x) := fun i j hij => hf x (subset_tsupport _ h0) i j hij
    rw [M.sector_apply, sort_eq_of_monotone h1.injective (σ := Equiv.refl _) h1.monotone]
    rfl

theorem hasFamilyContinuation (h : IsComplexFamily d rep S)
    (hb : ∃ C, ∀ R i j, ‖rep R i j‖ ≤ C) (H : FamilyHilbert S) : HasFamilyContinuation S := by
  refine ⟨fun k α => Classical.choice ?_⟩
  choose OS hOS C using fun r : Fin 4 =>
    exists_wordContinuation h (polarMatrices α k.succ_ne_zero r) H hb
  refine nonempty_wordContinuation_of_combination (fun r : Fin 4 => 2⁻¹ * Complex.I ^ (r : ℕ))
    (fun r => (C r k).some) fun f hf => ?_
  simp only [hOS, schwinger_ordered h _ f hf, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← mul_assoc, ← Finset.sum_mul, polarization]
  simp

end PhysProof.Bridge

end
