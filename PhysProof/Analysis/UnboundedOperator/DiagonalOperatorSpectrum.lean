import PhysProof.Analysis.UnboundedOperator.DiagonalOperator
import PhysProof.Analysis.UnboundedOperator.Spectrum
import PhysProof.Analysis.UnboundedOperator.Closure
import PhysProof.Analysis.UnboundedOperator.DiagonalOperatorMaximal
import Mathlib.Topology.Sequences

/-! Diagonal Operator Spectrum — Computes the complete spectral picture of the diagonal operator: σₚ(D) = {λₖ} on the core, D̄ = D_max (closure equals the maximal multiplication operator). -/

namespace PhysProof

namespace UnboundedOperator

theorem diagOp_apply_single (lam : ℕ → ℝ) (k : ℕ) (a : ℂ) :
    (diagOp lam).toFun ⟨lp.single 2 k a, single_mem_finiteSupp k a⟩
      = (lam k : ℂ) • lp.single 2 k a := by
  have hcoe : ((⟨lp.single 2 k a, single_mem_finiteSupp k a⟩ : (diagOp lam).domain) : DiagH)
      = lp.single 2 k a := rfl
  apply lp.ext
  funext j
  rw [diagOp_toFun_apply, hcoe, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hjk : j = k
  · subst hjk; rfl
  · simp only [lp.single_apply, Pi.single_eq_of_ne hjk, mul_zero]

lemma single_one_ne_zero (k : ℕ) : (lp.single 2 k (1 : ℂ)) ≠ (0 : DiagH) := by
  intro h
  have h1 := congrArg (fun f : DiagH => f k) h
  simp only [lp.single_apply_self, lp.coeFn_zero, Pi.zero_apply] at h1
  exact one_ne_zero h1

theorem diagOp_lam_mem_pointSpectrum (lam : ℕ → ℝ) (k : ℕ) :
    (lam k : ℂ) ∈ (diagOp lam).pointSpectrum := by
  refine ⟨⟨lp.single 2 k 1, single_mem_finiteSupp k 1⟩, ?_, ?_⟩
  ·
    exact fun hzero => single_one_ne_zero k (Submodule.coe_eq_zero.mpr hzero)
  ·
    have heq : (diagOp lam).shiftByScalar (lam k : ℂ)
          ⟨lp.single 2 k 1, single_mem_finiteSupp k 1⟩
        = (diagOp lam).toFun ⟨lp.single 2 k 1, single_mem_finiteSupp k 1⟩
          - (lam k : ℂ) • lp.single 2 k 1 := rfl
    rw [heq, diagOp_apply_single, sub_self]

theorem diagOp_pointSpectrum_subset_range (lam : ℕ → ℝ) :
    (diagOp lam).pointSpectrum ⊆ Set.range (fun k => (lam k : ℂ)) := by
  rintro z ⟨x, hx0, hxeq⟩
  have hxne : (↑x : DiagH) ≠ 0 := fun h => hx0 (Submodule.coe_eq_zero.mp h)
  obtain ⟨k, hk⟩ : ∃ k, (↑x : DiagH) k ≠ 0 := by
    by_contra hcon
    rw [not_exists] at hcon
    apply hxne
    apply lp.eq_zero_iff_coeFn_eq_zero.mpr
    funext j
    exact not_not.mp (hcon j)
  refine ⟨k, ?_⟩
  have hsub0 : (diagOp lam).toFun x - z • (↑x : DiagH) = 0 := hxeq
  have hk_eq : (lam k : ℂ) * (↑x : DiagH) k - z * (↑x : DiagH) k = 0 := by
    have h2 : ((diagOp lam).toFun x - z • (↑x : DiagH)) k = (0 : DiagH) k := by rw [hsub0]
    rwa [lp.coeFn_sub, Pi.sub_apply, diagOp_toFun_apply, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, lp.coeFn_zero, Pi.zero_apply] at h2
  have hfac : ((lam k : ℂ) - z) * (↑x : DiagH) k = 0 := by rw [sub_mul]; exact hk_eq
  rcases mul_eq_zero.mp hfac with h | h
  · exact sub_eq_zero.mp h
  · exact absurd h hk

theorem diagOp_pointSpectrum (lam : ℕ → ℝ) :
    (diagOp lam).pointSpectrum = Set.range (fun k => (lam k : ℂ)) := by
  apply Set.Subset.antisymm (diagOp_pointSpectrum_subset_range lam)
  rintro z ⟨k, rfl⟩
  exact diagOp_lam_mem_pointSpectrum lam k

theorem diagOp_pointSpectrum_real (lam : ℕ → ℝ) :
    (diagOp lam).pointSpectrum ⊆ {z : ℂ | z.im = 0} := by
  rw [diagOp_pointSpectrum]
  rintro z ⟨k, rfl⟩
  simp [Complex.ofReal_im]

theorem numberOperator_apply_single (n : ℕ) (a : ℂ) :
    numberOperator.toFun ⟨lp.single 2 n a, single_mem_finiteSupp n a⟩
      = (n : ℂ) • lp.single 2 n a := by
  have h := diagOp_apply_single (fun m => (m : ℝ)) n a
  simp only [Complex.ofReal_natCast] at h
  exact h

theorem numberOperator_pointSpectrum :
    numberOperator.pointSpectrum = Set.range (fun n : ℕ => (n : ℂ)) := by
  have h : numberOperator.pointSpectrum = (diagOp (fun n => (n : ℝ))).pointSpectrum := rfl
  rw [h, diagOp_pointSpectrum]
  simp only [Complex.ofReal_natCast]

theorem numberOperator_groundState_mem : (0 : ℂ) ∈ numberOperator.pointSpectrum := by
  rw [numberOperator_pointSpectrum]
  exact ⟨0, by norm_num⟩

theorem numberOperator_firstExcited_mem : (1 : ℂ) ∈ numberOperator.pointSpectrum := by
  rw [numberOperator_pointSpectrum]
  exact ⟨1, by norm_num⟩

theorem numberOperator_spectral_gap {z : ℂ} (hz : z ∈ numberOperator.pointSpectrum) :
    z = 0 ∨ (z.im = 0 ∧ 1 ≤ z.re) := by
  rw [numberOperator_pointSpectrum] at hz
  obtain ⟨n, rfl⟩ := hz
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; left; norm_num
  · right
    refine ⟨Complex.natCast_im n, ?_⟩
    rw [Complex.natCast_re]
    exact_mod_cast h

open Filter Topology in
theorem diagOp_isClosable (lam : ℕ → ℝ) : (diagOp lam).IsClosable := by
  intro y h0y
  rw [mem_closure_iff_seq_limit] at h0y
  obtain ⟨p, hp_mem, hp_tend⟩ := h0y
  have h1 : Tendsto (fun n => (p n).1) atTop (𝓝 (0 : DiagH)) :=
    (continuous_fst.tendsto _).comp hp_tend
  have h2 : Tendsto (fun n => (p n).2) atTop (𝓝 y) :=
    (continuous_snd.tendsto _).comp hp_tend
  have coord : ∀ (f : ℕ → DiagH) (g : DiagH), Tendsto f atTop (𝓝 g) →
      ∀ j, Tendsto (fun n => (f n) j) atTop (𝓝 (g j)) := by
    intro f g hfg j
    rw [tendsto_iff_norm_sub_tendsto_zero] at hfg ⊢
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hfg
    calc ‖(f n) j - g j‖ = ‖((f n) - g) j‖ := by rw [lp.coeFn_sub, Pi.sub_apply]
      _ ≤ ‖(f n) - g‖ := lp.norm_apply_le_norm (by norm_num) _ j
  apply lp.eq_zero_iff_coeFn_eq_zero.mpr
  funext k
  have hc1 : Tendsto (fun n => (p n).1 k) atTop (𝓝 0) := by
    have := coord _ _ h1 k; simpa using this
  have hc2 : Tendsto (fun n => (p n).2 k) atTop (𝓝 (y k)) := coord _ _ h2 k
  have hrel : ∀ n, (p n).2 k = (lam k : ℂ) * (p n).1 k := by
    intro n
    obtain ⟨z, hz⟩ := SetLike.mem_coe.mp (hp_mem n)
    have e1 : (↑z : DiagH) = (p n).1 := congrArg Prod.fst hz
    have e2 : (diagOp lam).toFun z = (p n).2 := congrArg Prod.snd hz
    rw [← e2, ← e1]
    exact diagOp_toFun_apply lam z k
  have hlim : Tendsto (fun n => (p n).2 k) atTop (𝓝 0) := by
    have hm : Tendsto (fun n => (lam k : ℂ) * (p n).1 k) atTop (𝓝 ((lam k : ℂ) * 0)) :=
      tendsto_const_nhds.mul hc1
    rw [mul_zero] at hm
    simp only [hrel]
    exact hm
  exact tendsto_nhds_unique hc2 hlim

open Filter Topology in
theorem diagOpMax_le_closure (lam : ℕ → ℝ) :
    (UnboundedOperator.closure (diagOp lam)).IsExtensionOf (diagOpMax lam) := by
  rw [UnboundedOperator.IsExtensionOf, closure_graph (diagOp_isClosable lam)]
  rintro p ⟨x, rfl⟩
  have hsum : HasSum
      (fun k => ((lp.single 2 k ((x : DiagH) k) : DiagH),
                 (lp.single 2 k (((diagOpMax lam).toFun x : DiagH) k) : DiagH)))
      ((x : DiagH), ((diagOpMax lam).toFun x : DiagH)) :=
    (lp.hasSum_single (by norm_num) (x : DiagH)).prodMk
      (lp.hasSum_single (by norm_num) ((diagOpMax lam).toFun x))
  refine mem_closure_of_tendsto hsum ?_
  filter_upwards with s
  rw [SetLike.mem_coe]
  refine Submodule.sum_mem _ (fun k _ => ?_)
  refine ⟨⟨lp.single 2 k ((x : DiagH) k), single_mem_finiteSupp k _⟩, ?_⟩
  apply Prod.ext
  · rfl
  · rw [diagOp_apply_single, diagOpMax_toFun_apply, ← lp.single_smul, smul_eq_mul]

theorem closure_diagOp_eq_diagOpMax (lam : ℕ → ℝ) :
    UnboundedOperator.closure (diagOp lam) = diagOpMax lam :=
  UnboundedOperator.ext
    (Set.Subset.antisymm (closure_diagOp_le_diagOpMax lam) (diagOpMax_le_closure lam))

theorem diagOpMax_isSelfAdjoint (lam : ℕ → ℝ) : (diagOpMax lam).IsSelfAdjoint :=
  diagOpMax_isSelfAdjoint_direct lam

theorem diagOp_closure_isSelfAdjoint (lam : ℕ → ℝ) :
    (UnboundedOperator.closure (diagOp lam)).IsSelfAdjoint := by
  rw [closure_diagOp_eq_diagOpMax]
  exact diagOpMax_isSelfAdjoint lam

theorem numberOperator_closure_isSelfAdjoint :
    (UnboundedOperator.closure numberOperator).IsSelfAdjoint :=
  diagOp_closure_isSelfAdjoint (fun n => (n : ℝ))

theorem diagOp_closure_lam_mem_pointSpectrum (lam : ℕ → ℝ) (k : ℕ) :
    (lam k : ℂ) ∈ (UnboundedOperator.closure (diagOp lam)).pointSpectrum := by
  have hT : (diagOp lam).IsClosable := diagOp_isClosable lam
  have hcore : (lp.single 2 k 1, (lam k : ℂ) • lp.single 2 k 1)
      ∈ ((diagOp lam).graph : Set (DiagH × DiagH)) := by
    refine SetLike.mem_coe.mpr ⟨⟨lp.single 2 k 1, single_mem_finiteSupp k 1⟩, ?_⟩
    rw [diagOp_apply_single]
  have hmem := (UnboundedOperator.closure_isExtension hT) hcore
  obtain ⟨x, hx⟩ := SetLike.mem_coe.mp hmem
  have hfst : (↑x : DiagH) = lp.single 2 k 1 := congrArg Prod.fst hx
  have hsnd : (UnboundedOperator.closure (diagOp lam)).toFun x
      = (lam k : ℂ) • lp.single 2 k 1 := congrArg Prod.snd hx
  refine ⟨x, ?_, ?_⟩
  · intro hx0
    apply single_one_ne_zero k
    rw [← hfst, hx0]; simp
  · change (UnboundedOperator.closure (diagOp lam)).toFun x - (lam k : ℂ) • (↑x : DiagH) = 0
    rw [hsnd, hfst, sub_self]

theorem numberOperator_closure_n_mem_pointSpectrum (n : ℕ) :
    (n : ℂ) ∈ (UnboundedOperator.closure numberOperator).pointSpectrum := by
  have h := diagOp_closure_lam_mem_pointSpectrum (fun m => (m : ℝ)) n
  rwa [Complex.ofReal_natCast] at h

theorem diagOpMax_lam_mem_pointSpectrum (lam : ℕ → ℝ) (k : ℕ) :
    (lam k : ℂ) ∈ (diagOpMax lam).pointSpectrum := by
  rw [← closure_diagOp_eq_diagOpMax]
  exact diagOp_closure_lam_mem_pointSpectrum lam k

theorem diagOpMax_pointSpectrum_subset_range (lam : ℕ → ℝ) :
    (diagOpMax lam).pointSpectrum ⊆ Set.range (fun k => (lam k : ℂ)) := by
  rintro z ⟨x, hx0, hxeq⟩
  have hxne : (↑x : DiagH) ≠ 0 := fun h => hx0 (Submodule.coe_eq_zero.mp h)
  obtain ⟨k, hk⟩ : ∃ k, (↑x : DiagH) k ≠ 0 := by
    by_contra hcon
    rw [not_exists] at hcon
    exact hxne (lp.eq_zero_iff_coeFn_eq_zero.mpr (by funext j; exact not_not.mp (hcon j)))
  refine ⟨k, ?_⟩
  have hsub0 : (diagOpMax lam).toFun x - z • (↑x : DiagH) = 0 := hxeq
  have hk_eq : (lam k : ℂ) * (↑x : DiagH) k - z * (↑x : DiagH) k = 0 := by
    have h2 : ((diagOpMax lam).toFun x - z • (↑x : DiagH)) k = (0 : DiagH) k := by rw [hsub0]
    rwa [lp.coeFn_sub, Pi.sub_apply, diagOpMax_toFun_apply, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, lp.coeFn_zero, Pi.zero_apply] at h2
  have hfac : ((lam k : ℂ) - z) * (↑x : DiagH) k = 0 := by rw [sub_mul]; exact hk_eq
  rcases mul_eq_zero.mp hfac with h | h
  · exact sub_eq_zero.mp h
  · exact absurd h hk

theorem diagOpMax_pointSpectrum (lam : ℕ → ℝ) :
    (diagOpMax lam).pointSpectrum = Set.range (fun k => (lam k : ℂ)) := by
  apply Set.Subset.antisymm (diagOpMax_pointSpectrum_subset_range lam)
  rintro z ⟨k, rfl⟩
  exact diagOpMax_lam_mem_pointSpectrum lam k

theorem diagOpMax_closure_range_subset_spectrum (lam : ℕ → ℝ) :
    _root_.closure (Set.range (fun k => (lam k : ℂ))) ⊆ (diagOpMax lam).spectrum := by
  apply closure_minimal
  · rw [← diagOpMax_pointSpectrum, spectrum_eq_union (diagOpMax lam) (diagOpMax_isClosed lam)]
    intro z hz
    exact Or.inl (Or.inl hz)
  · exact isClosed_compl_iff.mpr resolventSet_isOpen

noncomputable def numberOperatorMax : UnboundedOperator DiagH := diagOpMax (fun n => (n : ℝ))

theorem numberOperatorMax_isSelfAdjoint : numberOperatorMax.IsSelfAdjoint :=
  diagOpMax_isSelfAdjoint (fun n => (n : ℝ))

theorem numberOperatorMax_pointSpectrum :
    numberOperatorMax.pointSpectrum = Set.range (fun n : ℕ => (n : ℂ)) := by
  have h : numberOperatorMax.pointSpectrum = (diagOpMax (fun n => (n : ℝ))).pointSpectrum := rfl
  rw [h, diagOpMax_pointSpectrum]
  simp only [Complex.ofReal_natCast]

theorem numberOperatorMax_groundState_mem : (0 : ℂ) ∈ numberOperatorMax.pointSpectrum := by
  rw [numberOperatorMax_pointSpectrum]
  exact ⟨0, by norm_num⟩

theorem numberOperatorMax_firstExcited_mem : (1 : ℂ) ∈ numberOperatorMax.pointSpectrum := by
  rw [numberOperatorMax_pointSpectrum]
  exact ⟨1, by norm_num⟩

theorem numberOperatorMax_spectral_gap {z : ℂ} (hz : z ∈ numberOperatorMax.pointSpectrum) :
    z = 0 ∨ (z.im = 0 ∧ 1 ≤ z.re) := by
  rw [numberOperatorMax_pointSpectrum] at hz
  obtain ⟨n, rfl⟩ := hz
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; left; norm_num
  · right
    refine ⟨Complex.natCast_im n, ?_⟩
    rw [Complex.natCast_re]
    exact_mod_cast h

lemma mulℓ2_memℓp (c : ℕ → ℂ) (M : ℝ) (hM : ∀ k, ‖c k‖ ≤ M) (y : DiagH) :
    Memℓp (fun k => c k * (y : DiagH) k) 2 := by
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
  refine Memℓp.mono' (g := fun k => (M : ℂ) * (y : DiagH) k) ?_ ?_
  · have h : (fun k => (M : ℂ) * (y : DiagH) k) = (M : ℂ) • (y : ℕ → ℂ) := by
      funext k; simp [smul_eq_mul]
    rw [h]; exact (lp.memℓp y).const_smul (M : ℂ)
  · intro k
    rw [norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hM0]
    exact hM k

noncomputable def mulℓ2 (c : ℕ → ℂ) (M : ℝ) (hM : ∀ k, ‖c k‖ ≤ M) : DiagH →L[ℂ] DiagH :=
  LinearMap.mkContinuous
    { toFun := fun y => ⟨fun k => c k * (y : DiagH) k, mulℓ2_memℓp c M hM y⟩
      map_add' := fun x y => by
        apply lp.ext; funext k
        show c k * (x + y : DiagH) k = c k * x k + c k * y k
        simp only [lp.coeFn_add, Pi.add_apply]; ring
      map_smul' := fun a x => by
        apply lp.ext; funext k
        show c k * (a • x : DiagH) k = a * (c k * x k)
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    M (by
      have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
      intro y
      calc ‖(⟨fun k => c k * (y : DiagH) k, mulℓ2_memℓp c M hM y⟩ : DiagH)‖
          ≤ ‖(M : ℂ) • y‖ := by
            apply lp.norm_mono (by norm_num : (2 : ENNReal) ≠ 0)
            intro k
            rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
            show ‖c k * (y : DiagH) k‖ ≤ ‖(M : ℂ) * (y : DiagH) k‖
            rw [norm_mul, norm_mul]
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hM0]
            exact hM k
        _ = M * ‖y‖ := by
            rw [lp.norm_const_smul (by norm_num : (2 : ENNReal) ≠ 0), Complex.norm_real,
              Real.norm_eq_abs, abs_of_nonneg hM0])

@[simp] lemma mulℓ2_apply (c : ℕ → ℂ) (M : ℝ) (hM : ∀ k, ‖c k‖ ≤ M) (y : DiagH) (k : ℕ) :
    ((mulℓ2 c M hM y) : DiagH) k = c k * (y : DiagH) k := rfl

noncomputable def diagResolvent (lam : ℕ → ℝ) (z : ℂ)
    (hz : z ∉ _root_.closure (Set.range (fun k => (lam k : ℂ)))) : DiagH →L[ℂ] DiagH :=
  mulℓ2 (fun k => 1 / ((lam k : ℂ) - z))
    (1 / Metric.infDist z (Set.range (fun k => (lam k : ℂ))))
    (by
      have hc : 0 < Metric.infDist z (Set.range (fun k => (lam k : ℂ))) :=
        (Metric.infDist_pos_iff_notMem_closure (Set.range_nonempty _)).mp hz
      intro k
      have hle : Metric.infDist z (Set.range (fun k => (lam k : ℂ))) ≤ ‖(lam k : ℂ) - z‖ := by
        rw [norm_sub_rev, ← dist_eq_norm]
        exact Metric.infDist_le_dist_of_mem ⟨k, rfl⟩
      rw [norm_div, norm_one]
      exact one_div_le_one_div_of_le hc hle)

lemma diagResolvent_sub_ne (lam : ℕ → ℝ) {z : ℂ}
    (hz : z ∉ _root_.closure (Set.range (fun k => (lam k : ℂ)))) (k : ℕ) :
    (lam k : ℂ) - z ≠ 0 := by
  intro h
  rw [sub_eq_zero] at h
  exact hz (subset_closure ⟨k, h⟩)

lemma diagResolvent_mem (lam : ℕ → ℝ) {z : ℂ}
    (hz : z ∉ _root_.closure (Set.range (fun k => (lam k : ℂ)))) (y : DiagH) :
    (diagResolvent lam z hz y : DiagH) ∈ maxDomain lam := by
  rw [mem_maxDomain]
  have hid : (fun k => (lam k : ℂ) * (diagResolvent lam z hz y : DiagH) k)
      = ⇑(y : DiagH) + z • ⇑(diagResolvent lam z hz y : DiagH) := by
    funext k
    simp only [diagResolvent, mulℓ2_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [diagResolvent_sub_ne lam hz k]
    ring
  rw [hid]
  exact (lp.memℓp y).add ((lp.memℓp _).const_smul z)

lemma diagResolvent_shiftByScalar (lam : ℕ → ℝ) {z : ℂ}
    (hz : z ∉ _root_.closure (Set.range (fun k => (lam k : ℂ)))) (y : DiagH) :
    (diagOpMax lam).shiftByScalar z ⟨diagResolvent lam z hz y, diagResolvent_mem lam hz y⟩ = y := by
  apply lp.ext
  funext k
  change ((diagOpMax lam).toFun ⟨diagResolvent lam z hz y, diagResolvent_mem lam hz y⟩
      - z • (diagResolvent lam z hz y : DiagH)) k = (y : DiagH) k
  rw [lp.coeFn_sub, Pi.sub_apply, diagOpMax_toFun_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  simp only [diagResolvent, mulℓ2_apply]
  field_simp [diagResolvent_sub_ne lam hz k]

theorem diagOpMax_mem_resolventSet (lam : ℕ → ℝ) {z : ℂ}
    (hz : z ∉ _root_.closure (Set.range (fun k => (lam k : ℂ)))) :
    z ∈ (diagOpMax lam).resolventSet := by
  have hsurj : Function.Surjective ((diagOpMax lam).shiftByScalar z) := fun w =>
    ⟨⟨diagResolvent lam z hz w, diagResolvent_mem lam hz w⟩, diagResolvent_shiftByScalar lam hz w⟩
  have hinj : Function.Injective ((diagOpMax lam).shiftByScalar z) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    rw [← Submodule.coe_eq_zero]
    apply lp.eq_zero_iff_coeFn_eq_zero.mpr
    funext k
    have hk : ((diagOpMax lam).toFun x - z • (↑x : DiagH)) k = 0 := by
      have h0 : (diagOpMax lam).toFun x - z • (↑x : DiagH) = 0 := hx
      rw [h0]; rfl
    rw [lp.coeFn_sub, Pi.sub_apply, diagOpMax_toFun_apply, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul] at hk
    have hfac : ((lam k : ℂ) - z) * (↑x : DiagH) k = 0 := by rw [sub_mul]; exact hk
    rcases mul_eq_zero.mp hfac with h | h
    · exact absurd h (diagResolvent_sub_ne lam hz k)
    · exact h
  exact ⟨⟨hinj, hsurj⟩, diagResolvent lam z hz, fun y =>
    ⟨⟨diagResolvent lam z hz y, diagResolvent_mem lam hz y⟩,
      diagResolvent_shiftByScalar lam hz y, rfl⟩⟩

theorem diagOpMax_spectrum_subset (lam : ℕ → ℝ) :
    (diagOpMax lam).spectrum ⊆ _root_.closure (Set.range (fun k => (lam k : ℂ))) := by
  intro z hz
  by_contra hznot
  exact hz (diagOpMax_mem_resolventSet lam hznot)

theorem diagOpMax_spectrum (lam : ℕ → ℝ) :
    (diagOpMax lam).spectrum = _root_.closure (Set.range (fun k => (lam k : ℂ))) :=
  Set.Subset.antisymm (diagOpMax_spectrum_subset lam)
    (diagOpMax_closure_range_subset_spectrum lam)

theorem numberOperatorMax_spectrum :
    numberOperatorMax.spectrum = _root_.closure (Set.range (fun n : ℕ => (n : ℂ))) := by
  have h : numberOperatorMax.spectrum = (diagOpMax (fun n => (n : ℝ))).spectrum := rfl
  rw [h, diagOpMax_spectrum]
  simp only [Complex.ofReal_natCast]

theorem isClosed_range_natCast_complex : _root_.IsClosed (Set.range (fun n : ℕ => (n : ℂ))) := by
  have h : (fun n : ℕ => (n : ℂ)) = Complex.ofReal ∘ (fun n : ℕ => (n : ℝ)) := by
    funext n; exact (Complex.ofReal_natCast n).symm
  rw [h]
  exact (Complex.isometry_ofReal.isClosedEmbedding.comp
    Nat.isClosedEmbedding_coe_real).isClosed_range

theorem numberOperatorMax_spectrum_eq :
    numberOperatorMax.spectrum = Set.range (fun n : ℕ => (n : ℂ)) := by
  rw [numberOperatorMax_spectrum, isClosed_range_natCast_complex.closure_eq]

theorem numberOperatorMax_zero_mem_spectrum : (0 : ℂ) ∈ numberOperatorMax.spectrum := by
  rw [numberOperatorMax_spectrum_eq]
  exact ⟨0, by norm_num⟩

theorem numberOperatorMax_spectrum_gap {z : ℂ} (hz : z ∈ numberOperatorMax.spectrum) :
    z = 0 ∨ (z.im = 0 ∧ 1 ≤ z.re) := by
  rw [numberOperatorMax_spectrum_eq] at hz
  obtain ⟨n, rfl⟩ := hz
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; left; norm_num
  · right
    refine ⟨Complex.natCast_im n, ?_⟩
    rw [Complex.natCast_re]
    exact_mod_cast h

end UnboundedOperator

end PhysProof

namespace PhysProof
assert_no_sorry UnboundedOperator.diagOp_apply_single
assert_no_sorry UnboundedOperator.single_one_ne_zero
assert_no_sorry UnboundedOperator.diagOp_lam_mem_pointSpectrum
assert_no_sorry UnboundedOperator.diagOp_pointSpectrum_subset_range
assert_no_sorry UnboundedOperator.diagOp_pointSpectrum
assert_no_sorry UnboundedOperator.diagOp_pointSpectrum_real
assert_no_sorry UnboundedOperator.numberOperator_apply_single
assert_no_sorry UnboundedOperator.numberOperator_pointSpectrum
assert_no_sorry UnboundedOperator.numberOperator_groundState_mem
assert_no_sorry UnboundedOperator.numberOperator_firstExcited_mem
assert_no_sorry UnboundedOperator.numberOperator_spectral_gap
assert_no_sorry UnboundedOperator.diagOp_closure_isSelfAdjoint
assert_no_sorry UnboundedOperator.numberOperator_closure_isSelfAdjoint
assert_no_sorry UnboundedOperator.diagOp_isClosable
assert_no_sorry UnboundedOperator.diagOpMax_le_closure
assert_no_sorry UnboundedOperator.closure_diagOp_eq_diagOpMax
assert_no_sorry UnboundedOperator.diagOpMax_isSelfAdjoint
assert_no_sorry UnboundedOperator.diagOpMax_lam_mem_pointSpectrum
assert_no_sorry UnboundedOperator.diagOpMax_pointSpectrum_subset_range
assert_no_sorry UnboundedOperator.diagOpMax_pointSpectrum
assert_no_sorry UnboundedOperator.diagOpMax_closure_range_subset_spectrum
assert_no_sorry UnboundedOperator.mulℓ2_memℓp
assert_no_sorry UnboundedOperator.mulℓ2
assert_no_sorry UnboundedOperator.diagResolvent
assert_no_sorry UnboundedOperator.diagResolvent_mem
assert_no_sorry UnboundedOperator.diagResolvent_shiftByScalar
assert_no_sorry UnboundedOperator.diagOpMax_mem_resolventSet
assert_no_sorry UnboundedOperator.diagOpMax_spectrum_subset
assert_no_sorry UnboundedOperator.diagOpMax_spectrum
assert_no_sorry UnboundedOperator.numberOperatorMax_spectrum
assert_no_sorry UnboundedOperator.numberOperatorMax
assert_no_sorry UnboundedOperator.numberOperatorMax_isSelfAdjoint
assert_no_sorry UnboundedOperator.numberOperatorMax_pointSpectrum
assert_no_sorry UnboundedOperator.numberOperatorMax_groundState_mem
assert_no_sorry UnboundedOperator.numberOperatorMax_firstExcited_mem
assert_no_sorry UnboundedOperator.numberOperatorMax_spectral_gap
assert_no_sorry UnboundedOperator.diagOp_closure_lam_mem_pointSpectrum
assert_no_sorry UnboundedOperator.numberOperator_closure_n_mem_pointSpectrum
assert_no_sorry UnboundedOperator.isClosed_range_natCast_complex
assert_no_sorry UnboundedOperator.numberOperatorMax_spectrum_eq
assert_no_sorry UnboundedOperator.numberOperatorMax_zero_mem_spectrum
assert_no_sorry UnboundedOperator.numberOperatorMax_spectrum_gap
end PhysProof
