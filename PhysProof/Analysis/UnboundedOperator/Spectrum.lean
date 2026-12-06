import PhysProof.Analysis.UnboundedOperator.Adjoint
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Util.AssertNoSorry

/-! Spectrum — Resolvent set and spectral decomposition for unbounded operators. -/

noncomputable section

namespace PhysProof

open scoped InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace UnboundedOperator

variable (T : UnboundedOperator H)

def shiftByScalar (T : UnboundedOperator H) (z : ℂ) : T.domain →ₗ[ℂ] H where
  toFun x := T.toFun x - z • (↑x : H)
  map_add' := by
    intro x y
    simp only [map_add, Submodule.coe_add, smul_add, sub_add_sub_comm]
  map_smul' := by
    intro c x
    simp only [map_smul, RingHom.id_apply, Submodule.coe_smul, smul_sub]
    congr 1
    rw [smul_comm]

def resolventSet (T : UnboundedOperator H) : Set ℂ :=
  { z : ℂ |
    Function.Bijective (T.shiftByScalar z) ∧
    ∃ (R : H →L[ℂ] H), ∀ (y : H),
      ∃ (x : T.domain), T.shiftByScalar z x = y ∧ R y = (↑x : H) }

def spectrum (T : UnboundedOperator H) : Set ℂ :=
  (T.resolventSet)ᶜ

def resolvent (T : UnboundedOperator H) (z : ℂ) (hz : z ∈ T.resolventSet) : H →L[ℂ] H :=
  hz.2.choose

theorem norm_le_of_mem_resolventSet (T : UnboundedOperator H) (z : ℂ)
    (hz : z ∈ T.resolventSet) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : T.domain, ‖(x : H)‖ ≤ C * ‖T.shiftByScalar z x‖ := by
  obtain ⟨hbij, R, hR⟩ := hz
  refine ⟨‖R‖, norm_nonneg _, fun x => ?_⟩
  obtain ⟨x', hx'1, hx'2⟩ := hR (T.shiftByScalar z x)
  have hxx : x' = x := hbij.1 hx'1
  rw [hxx] at hx'2
  rw [← hx'2]
  exact R.le_opNorm _

def pointSpectrum (T : UnboundedOperator H) : Set ℂ :=
  { z : ℂ | ∃ (x : T.domain), x ≠ 0 ∧ T.shiftByScalar z x = 0 }

def continuousSpectrum (T : UnboundedOperator H) : Set ℂ :=
  { z : ℂ | z ∉ T.pointSpectrum ∧
    Dense (Set.range (T.shiftByScalar z)) ∧
    ¬ Function.Surjective (T.shiftByScalar z) }

def residualSpectrum (T : UnboundedOperator H) : Set ℂ :=
  { z : ℂ | z ∉ T.pointSpectrum ∧ ¬ Dense (Set.range (T.shiftByScalar z)) }

theorem closed_bijective_boundedInverse (T : UnboundedOperator H) (z : ℂ)
    (hclosed : T.IsClosed)
    (hinj : Function.Injective (T.shiftByScalar z))
    (hsurj : Function.Surjective (T.shiftByScalar z)) :
    ∃ (R : H →L[ℂ] H), ∀ (y : H),
      ∃ (x : T.domain), T.shiftByScalar z x = y ∧ R y = (↑x : H) := by
  have hinv : ∀ y : H, ∃! x : T.domain, T.shiftByScalar z x = y :=
    fun y => ⟨(hsurj y).choose, (hsurj y).choose_spec,
      fun x' hx' => hinj (hx'.trans (hsurj y).choose_spec.symm)⟩
  set inv_fun : H → T.domain := fun y => (hinv y).choose
  have hinv_spec : ∀ y, T.shiftByScalar z (inv_fun y) = y :=
    fun y => (hinv y).choose_spec.1
  have hinv_add : ∀ y₁ y₂ : H, inv_fun (y₁ + y₂) = inv_fun y₁ + inv_fun y₂ :=
    fun y₁ y₂ => hinj (by rw [map_add, hinv_spec, hinv_spec, hinv_spec])
  have hinv_smul : ∀ (c : ℂ) (y : H), inv_fun (c • y) = c • inv_fun y :=
    fun c y => hinj (by rw [map_smul, hinv_spec, hinv_spec])
  set R_lin : H →ₗ[ℂ] H :=
    { toFun := fun y => ↑(inv_fun y)
      map_add' := fun y₁ y₂ => by rw [hinv_add]; exact Submodule.coe_add _ _
      map_smul' := fun c y => by rw [RingHom.id_apply, hinv_smul]; exact Submodule.coe_smul _ _ }
  have hR_seq_closed : ∀ (u : ℕ → H) (y w : H),
      Filter.Tendsto u Filter.atTop (nhds y) →
      Filter.Tendsto (R_lin ∘ u) Filter.atTop (nhds w) → w = R_lin y := by
    intro u y w hu hRu
    have hxn_conv : Filter.Tendsto (fun n => (↑(inv_fun (u n)) : H))
        Filter.atTop (nhds w) := hRu
    have hTxn : ∀ n, T.toFun (inv_fun (u n)) = u n + z • ↑(inv_fun (u n)) := by
      intro n
      have h := hinv_spec (u n)
      simp only [shiftByScalar, LinearMap.coe_mk, AddHom.coe_mk] at h
      rwa [sub_eq_iff_eq_add] at h
    have hTxn_conv : Filter.Tendsto (fun n => T.toFun (inv_fun (u n)))
        Filter.atTop (nhds (y + z • w)) := by
      simp_rw [hTxn]
      exact hu.add (hxn_conv.const_smul z)
    have hgraph_mem : (w, y + z • w) ∈ (T.graph : Set (H × H)) := by
      have hmem_closure : (w, y + z • w) ∈ closure (T.graph : Set (H × H)) :=
        mem_closure_of_tendsto (hxn_conv.prodMk_nhds hTxn_conv)
          (by filter_upwards with n; exact ⟨inv_fun (u n), rfl⟩)
      rwa [hclosed.closure_eq] at hmem_closure
    obtain ⟨x₀, hx₀⟩ := hgraph_mem
    have hx₀_val : (↑x₀ : H) = w := congr_arg Prod.fst hx₀
    have hx₀_Tval : T.toFun x₀ = y + z • w := congr_arg Prod.snd hx₀
    have hx₀_shift : T.shiftByScalar z x₀ = y := by
      simp only [shiftByScalar, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hx₀_Tval, hx₀_val, add_sub_cancel_right]
    have : x₀ = inv_fun y :=
      hinj (by rw [hx₀_shift, hinv_spec])
    show w = ↑(inv_fun y)
    rw [← hx₀_val, this]
  set R := ContinuousLinearMap.ofSeqClosedGraph hR_seq_closed
  exact ⟨R, fun y => ⟨inv_fun y, hinv_spec y, rfl⟩⟩

theorem spectrum_eq_union (hclosed : T.IsClosed) :
    T.spectrum = T.pointSpectrum ∪ T.continuousSpectrum ∪ T.residualSpectrum := by
  ext z
  simp only [spectrum, Set.mem_compl_iff, resolventSet, Set.mem_setOf_eq,
    pointSpectrum, continuousSpectrum, residualSpectrum,
    Set.mem_union, Set.mem_setOf_eq]
  constructor
  ·
    intro hz_not_res
    by_cases hinj : Function.Injective (T.shiftByScalar z)
    ·
      by_cases hdense : Dense (Set.range (T.shiftByScalar z))
      ·
        left; right
        refine ⟨?_, hdense, ?_⟩
        ·
          intro ⟨x, hxne, hxeq⟩
          exact hxne (hinj (by rw [hxeq, map_zero]))
        ·
          intro hsurj
          exact hz_not_res ⟨⟨hinj, hsurj⟩,
            closed_bijective_boundedInverse T z hclosed hinj hsurj⟩
      ·
        right
        exact ⟨fun ⟨x, hxne, hxeq⟩ => hxne (hinj (by rw [hxeq, map_zero])), hdense⟩
    ·
      left; left
      rw [Function.Injective] at hinj
      push_neg at hinj
      obtain ⟨a, b, hab, hne⟩ := hinj
      exact ⟨a - b, fun h => hne (sub_eq_zero.mp h), by rw [map_sub, hab, sub_self]⟩
  ·
    intro hz
    rcases hz with (⟨x, hxne, hxeq⟩ | ⟨_, _, hnsurj⟩) | ⟨hnpt, hndense⟩
    ·
      intro ⟨⟨hinj, _⟩, _⟩
      exact hxne (hinj (by rw [hxeq, map_zero]))
    ·
      intro ⟨⟨_, hsurj⟩, _⟩
      exact hnsurj hsurj
    ·
      intro ⟨⟨_, hsurj⟩, _⟩
      apply hndense
      rw [dense_iff_closure_eq]
      rw [Set.range_eq_univ.mpr hsurj, closure_univ]

theorem IsSymmetric.inner_apply_self_conj {T : UnboundedOperator H}
    (hsym : T.IsSymmetric) (x : T.domain) :
    starRingEnd ℂ (@inner ℂ H _ (T.toFun x) (↑x)) = @inner ℂ H _ (T.toFun x) (↑x) := by
  rw [inner_conj_symm]
  exact (hsym x x).symm

theorem IsSymmetric.inner_apply_self_im {T : UnboundedOperator H}
    (hsym : T.IsSymmetric) (x : T.domain) :
    (@inner ℂ H _ (T.toFun x) (↑x)).im = 0 :=
  RCLike.conj_eq_iff_im.mp (hsym.inner_apply_self_conj x)

theorem IsSymmetric.norm_shiftByScalar_le {T : UnboundedOperator H}
    (hsym : T.IsSymmetric) (z : ℂ) (x : T.domain) :
    |z.im| * ‖(↑x : H)‖ ≤ ‖T.shiftByScalar z x‖ := by
  by_cases hx : (↑x : H) = 0
  · simp [hx, shiftByScalar, show T.toFun x = 0 from by
      have : x = 0 := Subtype.ext hx; simp [this]]
  have inner_expand : @inner ℂ H _ (T.shiftByScalar z x) (↑x) =
      @inner ℂ H _ (T.toFun x) (↑x) - starRingEnd ℂ z * @inner ℂ H _ (↑x) (↑x) := by
    simp only [shiftByScalar, LinearMap.coe_mk, AddHom.coe_mk]
    rw [inner_sub_left, inner_smul_left]
  have him : (@inner ℂ H _ (↑x : H) (↑x)).im = 0 := inner_self_im (𝕜 := ℂ) _
  have hre : (@inner ℂ H _ (↑x : H) (↑x)).re = ‖(↑x : H)‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) _
  have im_eq : (@inner ℂ H _ (T.shiftByScalar z x) (↑x)).im =
      z.im * ‖(↑x : H)‖ ^ 2 := by
    rw [inner_expand, Complex.sub_im, Complex.mul_im, starRingEnd_apply]
    simp only [Complex.star_def, Complex.conj_re, Complex.conj_im]
    rw [hsym.inner_apply_self_im x, him, hre]
    ring
  have key : |z.im| * ‖(↑x : H)‖ ^ 2 ≤ ‖T.shiftByScalar z x‖ * ‖(↑x : H)‖ :=
    calc |z.im| * ‖(↑x : H)‖ ^ 2
        = |(@inner ℂ H _ (T.shiftByScalar z x) (↑x)).im| := by
          rw [im_eq]; symm; rw [abs_mul]
          congr 1; exact abs_of_nonneg (sq_nonneg _)
      _ ≤ ‖@inner ℂ H _ (T.shiftByScalar z x) (↑x)‖ :=
          Complex.abs_im_le_norm _
      _ ≤ ‖T.shiftByScalar z x‖ * ‖(↑x : H)‖ :=
          norm_inner_le_norm _ _
  have hxn : (0 : ℝ) < ‖(↑x : H)‖ := norm_pos_iff.mpr hx
  rw [sq, ← mul_assoc] at key
  exact le_of_mul_le_mul_right key hxn

theorem IsSymmetric.shiftByScalar_injective {T : UnboundedOperator H}
    (hsym : T.IsSymmetric) {z : ℂ} (hz : z.im ≠ 0) :
    Function.Injective (T.shiftByScalar z) := by
  intro x y hxy
  have hsub : T.shiftByScalar z (x - y) = 0 := by
    simp only [map_sub, hxy, sub_self]
  have est := hsym.norm_shiftByScalar_le z (x - y)
  rw [hsub, norm_zero] at est
  have hnorm : ‖(↑(x - y) : H)‖ = 0 := by
    nlinarith [abs_pos.mpr hz, norm_nonneg (↑(x - y) : H)]
  have hsub_zero : (↑(x - y) : H) = 0 := norm_eq_zero.mp hnorm
  have : (↑x : H) = ↑y := by
    rwa [Submodule.coe_sub, sub_eq_zero] at hsub_zero
  exact Subtype.ext this

theorem IsSymmetric.pointSpectrum_subset_real {T : UnboundedOperator H}
    (hsym : T.IsSymmetric) :
    T.pointSpectrum ⊆ { z : ℂ | z.im = 0 } := by
  intro z hz
  obtain ⟨x, hxne, hxeq⟩ := hz
  simp only [Set.mem_setOf_eq]
  by_contra hz_im
  have est := hsym.norm_shiftByScalar_le z x
  rw [hxeq, norm_zero] at est
  have hxc : (↑x : H) ≠ 0 := fun h => hxne (ZeroMemClass.coe_eq_zero.mp h)
  have hxpos : (0 : ℝ) < ‖(↑x : H)‖ := norm_pos_iff.mpr hxc
  nlinarith [abs_pos.mpr hz_im, hxpos]

theorem IsSymmetric.inner_eq_zero_of_pointSpectrum_ne {T : UnboundedOperator H}
    (hsym : T.IsSymmetric) {a b : ℂ} {x y : T.domain} (hxne : x ≠ 0)
    (ha : T.shiftByScalar a x = 0) (hb : T.shiftByScalar b y = 0) (hab : a ≠ b) :
    @inner ℂ H _ (↑x : H) (↑y) = 0 := by
  have hax : T.toFun x = a • (↑x : H) := by
    have h := ha
    simp only [shiftByScalar, LinearMap.coe_mk, AddHom.coe_mk] at h
    exact sub_eq_zero.mp h
  have hby : T.toFun y = b • (↑y : H) := by
    have h := hb
    simp only [shiftByScalar, LinearMap.coe_mk, AddHom.coe_mk] at h
    exact sub_eq_zero.mp h
  have ha_real : a.im = 0 := hsym.pointSpectrum_subset_real ⟨x, hxne, ha⟩
  have hconj : starRingEnd ℂ a = a := RCLike.conj_eq_iff_im.mpr ha_real
  have hsymxy := hsym x y
  rw [hax, hby, inner_smul_left, inner_smul_right, hconj] at hsymxy
  have hfactor : (a - b) * @inner ℂ H _ (↑x : H) (↑y) = 0 := by
    rw [sub_mul, hsymxy]; ring
  rcases mul_eq_zero.mp hfactor with hab0 | h
  · exact absurd (sub_eq_zero.mp hab0) hab
  · exact h

theorem IsSelfAdjoint.range_shiftByScalar_orthogonal_eq_zero
    {T : UnboundedOperator H} (hsa : T.IsSelfAdjoint) {z : ℂ} (hz : z.im ≠ 0)
    (y : H) (hy : ∀ x : T.domain, @inner ℂ H _ (T.shiftByScalar z x) y = 0) :
    y = 0 := by
  have hfun : ∀ x : T.domain,
      @inner ℂ H _ (T.toFun x) y = starRingEnd ℂ z * @inner ℂ H _ (↑x) y := by
    intro x
    have := hy x
    simp only [shiftByScalar, LinearMap.coe_mk, AddHom.coe_mk] at this
    rwa [inner_sub_left, inner_smul_left, sub_eq_zero] at this
  have hy_adj : ∀ x : T.domain,
      @inner ℂ H _ y (T.toFun x) = @inner ℂ H _ (starRingEnd ℂ z • y) (↑x) := by
    intro x
    rw [inner_smul_left, starRingEnd_apply, starRingEnd_apply, Complex.star_def,
        Complex.conj_conj]
    have h1 := congr_arg (starRingEnd ℂ) (hfun x)
    simp only [map_mul, starRingEnd_self_apply, inner_conj_symm] at h1
    exact h1
  have hy_mem : y ∈ T.adjointDomain :=
    ⟨starRingEnd ℂ z • y, hy_adj⟩
  have hy_dom : y ∈ (T.domain : Set H) := by
    rw [hsa.1]; exact hy_mem
  set y' : T.domain := ⟨y, hy_dom⟩
  have hTy : T.toFun y' = starRingEnd ℂ z • y := by
    have hval := hsa.2 y' hy_mem
    have hspec : ∀ x : T.domain,
        @inner ℂ H _ y (T.toFun x) =
        @inner ℂ H _ (⟨y, hy_mem⟩ : T.adjointDomain).property.choose (↑x) :=
      (⟨y, hy_mem⟩ : T.adjointDomain).property.choose_spec
    have huniq : (⟨y, hy_mem⟩ : T.adjointDomain).property.choose = starRingEnd ℂ z • y := by
      refine T.domain_dense.eq_of_inner_left ℂ (fun v hv => ?_)
      have hv_dom : v ∈ (T.domain : Set H) := hv
      set v' : T.domain := ⟨v, hv_dom⟩
      rw [← hspec v', hy_adj v']
    rw [← huniq, hval]
  have hshift : T.shiftByScalar (starRingEnd ℂ z) y' = 0 := by
    change T.toFun y' - starRingEnd ℂ z • (↑y' : H) = 0
    rw [hTy, sub_self]
  have hzbar_im : (starRingEnd ℂ z).im ≠ 0 := by
    rw [starRingEnd_apply, Complex.star_def, Complex.conj_im]
    exact neg_ne_zero.mpr hz
  have est := hsa.isSymmetric.norm_shiftByScalar_le (starRingEnd ℂ z) y'
  rw [hshift, norm_zero] at est
  have : ‖(↑y' : H)‖ = 0 := by
    nlinarith [abs_pos.mpr hzbar_im, norm_nonneg (↑y' : H)]
  exact norm_eq_zero.mp this

theorem spectrum_real {T : UnboundedOperator H} (hsa : T.IsSelfAdjoint) :
    T.spectrum ⊆ { z : ℂ | z.im = 0 } := by
  intro z hz_spec
  simp only [Set.mem_setOf_eq]
  by_contra hz_im
  apply hz_spec
  have hsym := hsa.isSymmetric
  have hinj := hsym.shiftByScalar_injective hz_im
  have hest : ∀ x : T.domain, |z.im| * ‖(↑x : H)‖ ≤ ‖T.shiftByScalar z x‖ :=
    hsym.norm_shiftByScalar_le z
  have him_pos : (0 : ℝ) < |z.im| := abs_pos.mpr hz_im
  set K := LinearMap.range (T.shiftByScalar z) with hK_def
  have hK_closed : _root_.IsClosed (K : Set H) := IsSeqClosed.isClosed (fun u p hu hlim => by
    choose x hx using fun n => LinearMap.mem_range.mp (hu n)
    have hcauchy : CauchySeq (fun n => (↑(x n) : H)) := by
      rw [Metric.cauchySeq_iff']
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hlim.cauchySeq
        (|z.im| * ε) (mul_pos him_pos hε)
      exact ⟨N, fun m hm => by
        have hNm := hN m hm
        rw [dist_eq_norm] at hNm ⊢
        rw [norm_sub_rev] at hNm
        have est := hest (x N - x m)
        rw [map_sub, hx N, hx m, Submodule.coe_sub] at est
        rw [norm_sub_rev (↑(x m) : H) (↑(x N) : H)]
        nlinarith [lt_of_le_of_lt est hNm]⟩
    obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hTx_eq : ∀ n, T.toFun (x n) = u n + z • (↑(x n) : H) := fun n => by
      have h := hx n
      simp only [shiftByScalar, LinearMap.coe_mk, AddHom.coe_mk] at h
      exact sub_eq_iff_eq_add.mp h
    have hTx_conv : Filter.Tendsto (fun n => T.toFun (x n))
        Filter.atTop (nhds (p + z • x₀)) := by
      simp_rw [hTx_eq]
      exact hlim.add (hx₀.const_smul z)
    have hgraph_mem : (x₀, p + z • x₀) ∈ (T.graph : Set (H × H)) := by
      have hmem_closure : (x₀, p + z • x₀) ∈ closure (T.graph : Set (H × H)) :=
        mem_closure_of_tendsto (hx₀.prodMk_nhds hTx_conv)
          (by filter_upwards with n; exact ⟨x n, rfl⟩)
      rwa [hsa.isClosed.closure_eq] at hmem_closure
    obtain ⟨w, hw⟩ := hgraph_mem
    have hw1 : (↑w : H) = x₀ := congr_arg Prod.fst hw
    have hw2 : T.toFun w = p + z • x₀ := congr_arg Prod.snd hw
    exact LinearMap.mem_range.mpr ⟨w, by
      simp only [shiftByScalar, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hw2, hw1, add_sub_cancel_right]⟩)
  have hK_orth : Kᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    apply hsa.range_shiftByScalar_orthogonal_eq_zero hz_im
    intro v
    exact (K.mem_orthogonal y).mp hy (T.shiftByScalar z v)
      (LinearMap.mem_range.mpr ⟨v, rfl⟩)
  have hK_top : K = ⊤ := by
    haveI : CompleteSpace K := hK_closed.completeSpace_coe
    exact Submodule.orthogonal_eq_bot_iff.mp hK_orth
  have hsurj : Function.Surjective (T.shiftByScalar z) := by
    intro y
    have hy_mem : y ∈ K := hK_top.symm ▸ Submodule.mem_top
    exact LinearMap.mem_range.mp hy_mem
  have hbij : Function.Bijective (T.shiftByScalar z) := ⟨hinj, hsurj⟩
  constructor
  · exact hbij
  ·
    have hinv : ∀ y : H, ∃! x : T.domain, T.shiftByScalar z x = y :=
      fun y => ⟨(hsurj y).choose, (hsurj y).choose_spec,
        fun x' hx' => hinj (hx'.trans (hsurj y).choose_spec.symm)⟩
    set R_fun : H → T.domain := fun y => (hinv y).choose with hR_def
    have hR_spec : ∀ y, T.shiftByScalar z (R_fun y) = y :=
      fun y => (hinv y).choose_spec.1
    have hR_add : ∀ y₁ y₂ : H, R_fun (y₁ + y₂) = R_fun y₁ + R_fun y₂ :=
      fun y₁ y₂ => hinj (by rw [map_add, hR_spec, hR_spec, hR_spec])
    have hR_smul : ∀ (c : ℂ) (y : H), R_fun (c • y) = c • R_fun y :=
      fun c y => hinj (by rw [map_smul, hR_spec, hR_spec])
    have hR_bound : ∀ y : H, ‖(↑(R_fun y) : H)‖ ≤ (1 / |z.im|) * ‖y‖ := by
      intro y
      have est := hest (R_fun y)
      rw [hR_spec] at est
      rw [one_div]
      exact (le_inv_mul_iff₀ him_pos).mpr est
    set R_linmap : H →ₗ[ℂ] H :=
      { toFun := fun y => ↑(R_fun y)
        map_add' := fun y₁ y₂ => by rw [hR_add]; exact Submodule.coe_add _ _
        map_smul' := fun c y => by
          rw [RingHom.id_apply, hR_smul]; exact Submodule.coe_smul _ _ }
    exact ⟨R_linmap.mkContinuous (1 / |z.im|) hR_bound, fun y => by
      exact ⟨R_fun y, hR_spec y, rfl⟩⟩

theorem resolvent_identity {T : UnboundedOperator H}
    {z w : ℂ} (hz : z ∈ T.resolventSet) (hw : w ∈ T.resolventSet) :
    (T.resolvent z hz : H →L[ℂ] H) - T.resolvent w hw =
      (z - w) • (T.resolvent z hz).comp (T.resolvent w hw) := by
  ext y
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply]
  show hz.2.choose y - hw.2.choose y =
    (z - w) • hz.2.choose (hw.2.choose y)
  obtain ⟨xz, hxz_eq, hRz⟩ := hz.2.choose_spec y
  obtain ⟨xw, hxw_eq, hRw⟩ := hw.2.choose_spec y
  obtain ⟨xzw, hxzw_eq, hRzw⟩ := hz.2.choose_spec (hw.2.choose y)
  rw [hRzw, hRz, hRw]
  have hinj := hz.1.1
  have shift_rel : T.shiftByScalar z xw = y + (w - z) • (↑xw : H) := by
    have h := hxw_eq
    simp only [shiftByScalar, LinearMap.coe_mk, AddHom.coe_mk] at h ⊢
    have h2 : T.toFun xw = y + w • (↑xw : H) := sub_eq_iff_eq_add.mp h
    rw [h2, sub_smul]
    abel
  have key : T.shiftByScalar z (xz - xw - (z - w) • xzw) = 0 := by
    rw [map_sub, map_sub, map_smul, hxz_eq, shift_rel, hxzw_eq, hRw,
      show w - z = -(z - w) from (neg_sub z w).symm, neg_smul]
    abel
  have h0 : xz - xw - (z - w) • xzw = 0 :=
    hinj (by rw [key, map_zero])
  have heq : xz - xw = (z - w) • xzw := sub_eq_zero.mp h0
  exact congr_arg Subtype.val heq

theorem residualSpectrum_empty_of_isSelfAdjoint {T : UnboundedOperator H}
    (hsa : T.IsSelfAdjoint) : T.residualSpectrum = ∅ := by
  ext z
  simp only [residualSpectrum, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro _hz_not_eigen
  intro hdense_neg
  apply hdense_neg
  rw [dense_iff_closure_eq]
  set K := LinearMap.range (T.shiftByScalar z)
  have hK_orth : Kᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    by_cases hz_im : z.im = 0
    ·
      have hfun : ∀ v : T.domain,
          @inner ℂ H _ (T.toFun v) y = starRingEnd ℂ z * @inner ℂ H _ (↑v) y := by
        intro v
        have := (K.mem_orthogonal y).mp hy (T.shiftByScalar z v)
          (LinearMap.mem_range.mpr ⟨v, rfl⟩)
        simp only [shiftByScalar, LinearMap.coe_mk, AddHom.coe_mk] at this
        rwa [inner_sub_left, inner_smul_left, sub_eq_zero] at this
      have hy_adj : ∀ v : T.domain,
          @inner ℂ H _ y (T.toFun v) = @inner ℂ H _ (starRingEnd ℂ z • y) (↑v) := by
        intro v
        rw [inner_smul_left, starRingEnd_apply, Complex.star_def, Complex.conj_conj]
        have h1 := congr_arg (starRingEnd ℂ) (hfun v)
        simp only [map_mul, starRingEnd_self_apply, inner_conj_symm] at h1
        exact h1
      have hy_mem : y ∈ T.adjointDomain := ⟨starRingEnd ℂ z • y, hy_adj⟩
      have hy_dom : y ∈ (T.domain : Set H) := by rw [hsa.1]; exact hy_mem
      set y' : T.domain := ⟨y, hy_dom⟩
      have hTy : T.toFun y' = starRingEnd ℂ z • y := by
        have hval := hsa.2 y' hy_mem
        have hspec := (⟨y, hy_mem⟩ : T.adjointDomain).property.choose_spec
        have huniq : (⟨y, hy_mem⟩ : T.adjointDomain).property.choose = starRingEnd ℂ z • y :=
          T.domain_dense.eq_of_inner_left ℂ (fun v hv => by
            rw [← hspec ⟨v, hv⟩, hy_adj ⟨v, hv⟩])
        rw [← huniq, hval]
      have hconj_eq : starRingEnd ℂ z = z :=
        RCLike.conj_eq_iff_im.mpr hz_im
      have hshift : T.shiftByScalar z y' = 0 := by
        simp only [shiftByScalar, LinearMap.coe_mk, AddHom.coe_mk]
        rw [hTy, hconj_eq, sub_self]
      have : y' = 0 := by
        by_contra hy'_ne
        exact _hz_not_eigen ⟨y', hy'_ne, hshift⟩
      exact congr_arg Subtype.val this
    · exact hsa.range_shiftByScalar_orthogonal_eq_zero hz_im y
        (fun v => (K.mem_orthogonal y).mp hy _ (LinearMap.mem_range.mpr ⟨v, rfl⟩))
  have hcl_orth : K.topologicalClosureᗮ = ⊥ := by
    rw [Submodule.orthogonal_closure]; exact hK_orth
  haveI : CompleteSpace K.topologicalClosure :=
    isClosed_closure.completeSpace_coe
  have hcl_top : K.topologicalClosure = ⊤ :=
    Submodule.orthogonal_eq_bot_iff.mp hcl_orth
  have h := SetLike.ext'_iff.mp hcl_top
  simp only [Submodule.topologicalClosure_coe, Submodule.top_coe] at h
  exact h

theorem spectrum_eq_continuousSpectrum_of_pointSpectrum_empty
    {T : UnboundedOperator H} (hsa : T.IsSelfAdjoint)
    (hpt : T.pointSpectrum = ∅) :
    T.spectrum = T.continuousSpectrum := by
  rw [T.spectrum_eq_union hsa.isClosed, hpt,
    residualSpectrum_empty_of_isSelfAdjoint hsa, Set.empty_union, Set.union_empty]

theorem resolventSet_isOpen {T : UnboundedOperator H} :
    IsOpen T.resolventSet := by
  rw [Metric.isOpen_iff]
  intro z₀ hz₀
  set R₀ := T.resolvent z₀ hz₀
  have R₀_spec := hz₀.2.choose_spec
  have hinj₀ := hz₀.1.1
  by_cases hR₀ : ‖R₀‖ = 0
  ·
    refine ⟨1, one_pos, fun w _ => ?_⟩
    have hR₀_zero : R₀ = 0 := (ContinuousLinearMap.opNorm_zero_iff R₀).mp hR₀
    have R₀_spec' : ∀ y : H, ∃ x : T.domain,
        T.shiftByScalar z₀ x = y ∧ R₀ y = (↑x : H) := R₀_spec
    have hH_trivial : ∀ y : H, y = 0 := by
      intro y
      obtain ⟨x, hx_shift, hx_R⟩ := R₀_spec' y
      have hR₀y : R₀ y = 0 := by rw [hR₀_zero]; simp
      rw [hR₀y] at hx_R
      have hx_zero : x = 0 := Subtype.ext hx_R.symm
      rw [hx_zero, map_zero] at hx_shift
      exact hx_shift.symm
    haveI : Subsingleton H := subsingleton_of_forall_eq 0 hH_trivial
    haveI : Subsingleton T.domain := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
    exact ⟨⟨fun _ _ _ => Subsingleton.elim _ _,
            fun y => ⟨0, by rw [map_zero, Subsingleton.elim y 0]⟩⟩,
           0, fun y => ⟨0, by rw [map_zero, Subsingleton.elim y 0],
                            by simp⟩⟩
  ·
    have hR₀_pos : 0 < ‖R₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hR₀)
    refine ⟨‖R₀‖⁻¹, inv_pos.mpr hR₀_pos, fun w hw => ?_⟩
    simp only [Metric.mem_ball, Complex.dist_eq] at hw
    have hnorm : ‖(w - z₀) • R₀‖ < 1 := by
      rw [norm_smul]
      calc ‖w - z₀‖ * ‖R₀‖ < ‖R₀‖⁻¹ * ‖R₀‖ := by exact mul_lt_mul_of_pos_right hw hR₀_pos
        _ = 1 := inv_mul_cancel₀ hR₀
    set S := (w - z₀) • R₀ with hS_def
    have hunit : IsUnit (1 - S) := isUnit_one_sub_of_norm_lt_one hnorm
    obtain ⟨u, hu⟩ := hunit
    set R_w := (↑u⁻¹ : H →L[ℂ] H).comp R₀ with hR_w_def
    have hu_inv : ∀ v : H, (↑u : H →L[ℂ] H) ((↑u⁻¹ : H →L[ℂ] H) v) = v := by
      intro v; show ((↑u : H →L[ℂ] H) * ↑u⁻¹) v = v; simp [u.mul_inv]
    have hu_inv' : ∀ v : H, (↑u⁻¹ : H →L[ℂ] H) ((↑u : H →L[ℂ] H) v) = v := by
      intro v; show ((↑u⁻¹ : H →L[ℂ] H) * ↑u) v = v; simp [u.inv_mul]
    have hu_eq : (↑u : H →L[ℂ] H) = 1 - S := hu
    have hR_w_fp : ∀ y : H, R_w y = R₀ (y + (w - z₀) • R_w y) := by
      intro y
      have h1 : (↑u : H →L[ℂ] H) (R_w y) = R₀ y := by
        simp only [hR_w_def, ContinuousLinearMap.comp_apply]; exact hu_inv (R₀ y)
      rw [hu_eq] at h1
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
        hS_def, ContinuousLinearMap.smul_apply] at h1
      rw [map_add, map_smul]
      exact sub_eq_iff_eq_add.mp h1
    have hsurj : ∀ y : H, ∃ x₀ : T.domain,
        T.shiftByScalar w x₀ = y ∧ R_w y = (↑x₀ : H) := by
      intro y
      obtain ⟨x₀, hx₀_shift, hR₀_eq⟩ := R₀_spec (y + (w - z₀) • R_w y)
      have hRx₀ : R_w y = (↑x₀ : H) := (hR_w_fp y).trans hR₀_eq
      refine ⟨x₀, ?_, hRx₀⟩
      simp only [shiftByScalar, LinearMap.coe_mk, AddHom.coe_mk] at hx₀_shift ⊢
      rw [hRx₀] at hx₀_shift
      have h := sub_eq_iff_eq_add.mp hx₀_shift
      rw [h, sub_smul]; abel
    constructor
    ·
      constructor
      ·
        intro a b hab
        have hsub : T.shiftByScalar w (a - b) = 0 := by rw [map_sub, hab, sub_self]
        have hrel : T.shiftByScalar z₀ (a - b) = (w - z₀) • (↑(a - b) : H) := by
          simp only [shiftByScalar, LinearMap.coe_mk, AddHom.coe_mk] at hsub ⊢
          have : T.toFun (a - b) = w • (↑(a - b) : H) := sub_eq_zero.mp hsub
          rw [this, sub_smul]
        obtain ⟨xab, hxab_shift, hxab_R⟩ := R₀_spec (T.shiftByScalar z₀ (a - b))
        change R₀ (T.shiftByScalar z₀ (a - b)) = ↑xab at hxab_R
        have hxab_eq : xab = a - b := hinj₀ (by rw [hxab_shift])
        have hfp : (↑(a - b) : H) = S (↑(a - b) : H) := by
          have h1 : (↑xab : H) = ↑(a - b) := congr_arg Subtype.val hxab_eq
          have h2 : R₀ ((w - z₀) • (↑(a - b) : H)) = ↑(a - b) := by
            rw [← hrel, hxab_R, h1]
          rw [hS_def, ContinuousLinearMap.smul_apply, ← map_smul R₀ (w - z₀), h2]
        have hzero : (↑u : H →L[ℂ] H) (↑(a - b) : H) = 0 := by
          rw [hu_eq]; simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply]
          exact sub_eq_zero.mpr hfp
        have hcoe : (↑(a - b) : H) = 0 := by rw [← hu_inv' (↑(a - b) : H), hzero, map_zero]
        rw [Submodule.coe_sub] at hcoe
        exact Subtype.ext (sub_eq_zero.mp hcoe)
      ·
        intro y; exact ⟨(hsurj y).choose, (hsurj y).choose_spec.1⟩
    ·
      exact ⟨R_w, fun y => ⟨(hsurj y).choose, (hsurj y).choose_spec⟩⟩

end UnboundedOperator

end PhysProof

namespace PhysProof
assert_no_sorry UnboundedOperator.closed_bijective_boundedInverse
assert_no_sorry UnboundedOperator.resolventSet_isOpen
assert_no_sorry UnboundedOperator.spectrum_eq_union
assert_no_sorry UnboundedOperator.IsSymmetric.pointSpectrum_subset_real
assert_no_sorry UnboundedOperator.IsSymmetric.inner_eq_zero_of_pointSpectrum_ne
assert_no_sorry UnboundedOperator.spectrum_eq_continuousSpectrum_of_pointSpectrum_empty
end PhysProof
