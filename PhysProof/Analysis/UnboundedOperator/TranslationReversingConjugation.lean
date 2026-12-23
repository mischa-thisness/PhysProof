import PhysProof.Analysis.UnboundedOperator.AntiunitaryConjugation
import PhysProof.Util.AssertPureKernel
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Order.Zorn

/-! Translation-Reversing Conjugations — Every unitary representation of an abelian group has an antiunitary involution that inverts the group and fixes a given invariant vector. -/

noncomputable section
open scoped ComplexConjugate

namespace PhysProof.TranslationReversingConjugation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

section gram

variable {ι : Type*}

def source (x : ι → H) : (ι →₀ ℂ) →ₗ[ℂ] H := Finsupp.linearCombination ℂ x

def conjugateCoefficients : (ι →₀ ℂ) →ₗ⋆[ℂ] (ι →₀ ℂ) :=
  Finsupp.mapRange.linearMap (starL ℂ).toContinuousLinearMap.toLinearMap

def target (y : ι → H) : (ι →₀ ℂ) →ₗ⋆[ℂ] H :=
  (Finsupp.linearCombination ℂ y).comp conjugateCoefficients

theorem target_apply (y : ι → H) (a : ι →₀ ℂ) :
    target y a = a.sum fun i c => conj c • y i := by
  classical
  unfold target conjugateCoefficients
  rw [LinearMap.comp_apply, Finsupp.mapRange.linearMap_apply, Finsupp.linearCombination_apply,
    Finsupp.sum_mapRange_index (by intro i; exact zero_smul ℂ _)]
  rfl

theorem inner_target {x y : ι → H}
    (hgram : ∀ i j, inner ℂ (y i) (y j) = inner ℂ (x j) (x i)) (a b : ι →₀ ℂ) :
    inner ℂ (target y a) (target y b) = inner ℂ (source x b) (source x a) := by
  classical
  simp only [target_apply, source, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [sum_inner, sum_inner]
  simp only [inner_sum, inner_smul_left, inner_smul_right, hgram, starRingEnd_self_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

theorem norm_target {x y : ι → H}
    (hgram : ∀ i j, inner ℂ (y i) (y j) = inner ℂ (x j) (x i)) (a : ι →₀ ℂ) :
    ‖target y a‖ = ‖source x a‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (target y a), norm_eq_sqrt_re_inner (𝕜 := ℂ) (source x a),
    inner_target hgram]

theorem denseRange_source {x : ι → H}
    (hdense : Dense (Submodule.span ℂ (Set.range x) : Set H)) : DenseRange (source x) := by
  have h : (Set.range (source x) : Set H) = (Submodule.span ℂ (Set.range x) : Set H) := by
    rw [← Finsupp.range_linearCombination]
    rfl
  show Dense (Set.range (source x))
  rw [h]
  exact hdense

variable [CompleteSpace H]

def conjugateIsometry (x y : ι → H) : H →L⋆[ℂ] H := (target y).extendOfNorm (source x)

variable {x y : ι → H} (hgram : ∀ i j, inner ℂ (y i) (y j) = inner ℂ (x j) (x i))
  (hdense : Dense (Submodule.span ℂ (Set.range x) : Set H))

include hgram hdense

theorem conjugateIsometry_source (a : ι →₀ ℂ) :
    conjugateIsometry x y (source x a) = target y a :=
  LinearMap.extendOfNorm_eq (denseRange_source hdense)
    ⟨1, fun b => by rw [one_mul, norm_target hgram]⟩ a

theorem conjugateIsometry_apply (i : ι) : conjugateIsometry x y (x i) = y i := by
  have h := conjugateIsometry_source hgram hdense (Finsupp.single i 1)
  rw [target_apply, Finsupp.sum_single_index (by simp), source,
    Finsupp.linearCombination_single, one_smul] at h
  simpa only [map_one, one_smul] using h

theorem conjugateIsometry_inner (u v : H) :
    inner ℂ (conjugateIsometry x y u) (conjugateIsometry x y v) = inner ℂ v u := by
  refine (denseRange_source hdense).induction_on₂
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun a b => ?_) u v
  rw [conjugateIsometry_source hgram hdense, conjugateIsometry_source hgram hdense,
    inner_target hgram]

end gram

section orbits

variable {A : Type*} [AddCommGroup A] {U : A → H →L[ℂ] H}

def OrbitOrthogonal (U : A → H →L[ℂ] H) (s : Set H) : Prop :=
  ∀ v ∈ s, ∀ w ∈ s, v ≠ w → ∀ a, inner ℂ v (U a w) = 0

omit [AddCommGroup A] in
theorem exists_maximal_orbitOrthogonal (U : A → H →L[ℂ] H) (Ω : H) :
    ∃ m : Set H, Ω ∈ m ∧ Maximal (· ∈ {s | OrbitOrthogonal U s}) m := by
  have hΩ : ({Ω} : Set H) ∈ {s | OrbitOrthogonal U s} := by
    intro v hv w hw hvw
    exact absurd ((Set.mem_singleton_iff.mp hv).trans (Set.mem_singleton_iff.mp hw).symm) hvw
  have hchain : ∀ c ⊆ {s | OrbitOrthogonal U s}, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ ub ∈ {s | OrbitOrthogonal U s}, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch _
    refine ⟨⋃₀ c, ?_, fun s hs => Set.subset_sUnion_of_mem hs⟩
    rintro v ⟨s, hs, hv⟩ w ⟨t, ht, hw⟩ hvw a
    have hs' : OrbitOrthogonal U s := hc hs
    have ht' : OrbitOrthogonal U t := hc ht
    rcases hch.total hs ht with h | h
    · exact ht' v (h hv) w hw hvw a
    · exact hs' v hv w (h hw) hvw a
  obtain ⟨m, hm, hmax⟩ := zorn_subset_nonempty {s | OrbitOrthogonal U s} hchain {Ω} hΩ
  exact ⟨m, hm (Set.mem_singleton Ω), hmax⟩

theorem inner_orbit (hadd : ∀ a b v, U (a + b) v = U a (U b v))
    (hU : ∀ a v w, inner ℂ (U a v) (U a w) = inner ℂ v w) (a b : A) (v w : H) :
    inner ℂ (U a v) (U b w) = inner ℂ v (U (b - a) w) := by
  have h : U b w = U a (U (b - a) w) := by rw [← hadd, add_sub_cancel]
  rw [h, hU]

theorem dense_orbits [CompleteSpace H] (hadd : ∀ a b v, U (a + b) v = U a (U b v))
    (hzero : ∀ v, U 0 v = v) (hU : ∀ a v w, inner ℂ (U a v) (U a w) = inner ℂ v w)
    {m : Set H} (hmax : Maximal (· ∈ {s | OrbitOrthogonal U s}) m) :
    Dense (Submodule.span ℂ (Set.range fun i : A × m => U i.1 (i.2 : H)) : Set H) := by
  have hm : OrbitOrthogonal U m := hmax.prop
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro u hu
  have hu' : ∀ a, ∀ v ∈ m, inner ℂ (U a v) u = 0 := fun a v hv =>
    (Submodule.mem_orthogonal _ u).mp hu _ (Submodule.subset_span ⟨(a, ⟨v, hv⟩), rfl⟩)
  have h1 : ∀ v ∈ m, ∀ a, inner ℂ v (U a u) = 0 := by
    intro v hv a
    have h := inner_orbit hadd hU (-a) 0 v u
    rw [zero_sub, neg_neg, hzero] at h
    rw [← h]
    exact hu' (-a) v hv
  have hins : OrbitOrthogonal U (insert u m) := by
    intro v hv w hw hvw a
    rcases Set.mem_insert_iff.mp hv with hvu | hvm
    · rcases Set.mem_insert_iff.mp hw with hwu | hwm
      · exact absurd (hvu.trans hwu.symm) hvw
      · rw [hvu]
        exact inner_eq_zero_symm.mp (hu' a w hwm)
    · rcases Set.mem_insert_iff.mp hw with hwu | hwm
      · rw [hwu]
        exact h1 v hvm a
      · exact hm v hvm w hwm hvw a
  have hmem : u ∈ m := hmax.le_of_ge hins (Set.subset_insert u m) (Set.mem_insert u m)
  have h0 := hu' 0 u hmem
  rw [hzero] at h0
  exact inner_self_eq_zero.mp h0

theorem gram_orbits (hadd : ∀ a b v, U (a + b) v = U a (U b v))
    (hU : ∀ a v w, inner ℂ (U a v) (U a w) = inner ℂ v w)
    {m : Set H} (hm : OrbitOrthogonal U m) (i j : A × m) :
    inner ℂ (U (-i.1) (i.2 : H)) (U (-j.1) (j.2 : H)) =
      inner ℂ (U j.1 (j.2 : H)) (U i.1 (i.2 : H)) := by
  rw [inner_orbit hadd hU, inner_orbit hadd hU]
  by_cases h : (i.2 : H) = j.2
  · have e : -j.1 - -i.1 = i.1 - j.1 := by abel
    rw [h, e]
  · rw [hm _ i.2.2 _ j.2.2 h, hm _ j.2.2 _ i.2.2 (Ne.symm h)]

theorem exists_conjugation [CompleteSpace H] (hadd : ∀ a b v, U (a + b) v = U a (U b v))
    (hzero : ∀ v, U 0 v = v) (hU : ∀ a v w, inner ℂ (U a v) (U a w) = inner ℂ v w)
    (Ω : H) (hΩ : ∀ a, U a Ω = Ω) :
    ∃ Θ : AntiunitaryInvolution H, Θ.toFun Ω = Ω ∧
      ∀ a v, Θ.toFun (U a v) = U (-a) (Θ.toFun v) := by
  obtain ⟨m, hΩm, hmax⟩ := exists_maximal_orbitOrthogonal U Ω
  have hm : OrbitOrthogonal U m := hmax.prop
  have hd := dense_orbits hadd hzero hU hmax
  have hgram := gram_orbits hadd hU hm
  let J : H →L⋆[ℂ] H := conjugateIsometry (fun i : A × m => U i.1 (i.2 : H))
    (fun i : A × m => U (-i.1) (i.2 : H))
  have hJ : ∀ a, ∀ v ∈ m, J (U a v) = U (-a) v := fun a v hv =>
    conjugateIsometry_apply hgram hd (a, ⟨v, hv⟩)
  have hinv : J.comp J = ContinuousLinearMap.id ℂ H := by
    refine ContinuousLinearMap.ext_on hd ?_
    rintro _ ⟨⟨a, v, hv⟩, rfl⟩
    show J (J (U a v)) = U a v
    rw [hJ a v hv, hJ (-a) v hv, neg_neg]
  have hrev : ∀ b, J.comp (U b) = (U (-b)).comp J := by
    intro b
    refine ContinuousLinearMap.ext_on hd ?_
    rintro _ ⟨⟨a, v, hv⟩, rfl⟩
    show J (U b (U a v)) = U (-b) (J (U a v))
    rw [← hadd, hJ _ v hv, hJ _ v hv, ← hadd, neg_add]
  have hfix : J Ω = Ω := by
    have h := hJ 0 Ω hΩm
    rwa [hΩ, hΩ] at h
  exact ⟨⟨J, fun α β u v => by rw [map_add, map_smulₛₗ, map_smulₛₗ],
    conjugateIsometry_inner hgram hd, fun u => DFunLike.congr_fun hinv u⟩, hfix,
    fun a v => DFunLike.congr_fun (hrev a) v⟩

end orbits

assert_pure_kernel target_apply
assert_pure_kernel inner_target
assert_pure_kernel norm_target
assert_pure_kernel denseRange_source
assert_pure_kernel conjugateIsometry_source
assert_pure_kernel conjugateIsometry_apply
assert_pure_kernel conjugateIsometry_inner
assert_pure_kernel exists_maximal_orbitOrthogonal
assert_pure_kernel inner_orbit
assert_pure_kernel dense_orbits
assert_pure_kernel gram_orbits
assert_pure_kernel exists_conjugation

end PhysProof.TranslationReversingConjugation
