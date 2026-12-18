import PhysProof.Physics.QFT.FreeField.SegalFieldBounds
import PhysProof.Analysis.UnboundedOperator.AnalyticVector

/-! Essential self-adjointness of the actual Segal operator — The domain is exactly the existing finite-particle submodule. -/

noncomputable section

namespace PhysProof.BoseFockSpace

open UnboundedOperator

variable {h : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h] [CompleteSpace h]

def segalOperator (f : h) : UnboundedOperator (BoseFockSpace h) where
  domain := finiteParticle h
  domain_dense := finiteParticle_dense h
  toFun :=
    { toFun := fun Ψ => segalField f Ψ
      map_add' := fun Ψ Φ => segalField_map_add f Ψ.property Φ.property
      map_smul' := fun c Ψ => segalField_map_smul f c Ψ.property }

theorem segalOperator_domain (f : h) : (segalOperator f).domain = finiteParticle h := rfl

theorem segalOperator_apply (f : h) (Ψ : (segalOperator f).domain) :
    (segalOperator f).toFun Ψ = segalField f Ψ := rfl

theorem segalOperator_symmetric (f : h) : (segalOperator f).IsSymmetric :=
  fun Ψ Φ => segalField_symmetric f Ψ.property Φ.property

def iteratedSegalField (f : h) (Ψ : BoseFockSpace h) : ℕ → BoseFockSpace h
  | 0 => Ψ
  | n + 1 => segalField f (iteratedSegalField f Ψ n)

theorem iteratedSegalField_cutoff (f : h) {Ψ : BoseFockSpace h} (N : ℕ)
    (hΨ : ∀ k, N ≤ k → Ψ.1 k = 0) (n : ℕ) :
    ∀ k, N + n ≤ k → (iteratedSegalField f Ψ n).1 k = 0 := by
  induction n with
  | zero => simpa [iteratedSegalField] using hΨ
  | succ n ih =>
    simpa [iteratedSegalField, Nat.add_assoc] using segalField_cutoff f (N + n) ih

theorem iteratedSegalField_norm_le (f : h) {Ψ : BoseFockSpace h} (N : ℕ)
    (hΨ : ∀ k, N ≤ k → Ψ.1 k = 0) (n : ℕ) :
    ‖iteratedSegalField f Ψ n‖ ≤
      (2 * (‖f‖ + 1)) ^ n * ((N + 1).ascFactorial n : ℝ) * ‖Ψ‖ := by
  induction n with
  | zero => simp [iteratedSegalField]
  | succ n ih =>
    have hs : Real.sqrt (N + n : ℝ) ≤ (N + n : ℝ) + 1 := by
      have hsq := Real.sq_sqrt (show 0 ≤ (N + n : ℝ) by positivity)
      nlinarith [Real.sqrt_nonneg (N + n : ℝ), sq_nonneg (N + n : ℝ)]
    have hb := segalField_norm_le_cutoff f (N + n) (iteratedSegalField_cutoff f N hΨ n)
    norm_num only [Nat.cast_add] at hb
    calc
      ‖iteratedSegalField f Ψ (n + 1)‖ ≤
          2 * Real.sqrt (N + n : ℝ) * ‖f‖ * ‖iteratedSegalField f Ψ n‖ := hb
      _ ≤ 2 * ((N + n : ℝ) + 1) * (‖f‖ + 1) * ‖iteratedSegalField f Ψ n‖ := by
        gcongr
        linarith
      _ ≤ 2 * ((N + n : ℝ) + 1) * (‖f‖ + 1) *
          ((2 * (‖f‖ + 1)) ^ n * ((N + 1).ascFactorial n : ℝ) * ‖Ψ‖) := by
        gcongr
      _ = _ := by
        rw [pow_succ, Nat.ascFactorial_succ]
        push_cast
        ring

def segalAnalyticRadius (f : h) : ℝ := (4 * (‖f‖ + 1))⁻¹

omit [InnerProductSpace ℂ h] [CompleteSpace h] in
theorem segalAnalyticRadius_pos (f : h) : 0 < segalAnalyticRadius f := by
  unfold segalAnalyticRadius
  positivity

theorem iteratedSegalField_summable (f : h) {Ψ : BoseFockSpace h} (N : ℕ)
    (hΨ : ∀ k, N ≤ k → Ψ.1 k = 0) :
    Summable (fun n => ‖iteratedSegalField f Ψ n‖ *
      (segalAnalyticRadius f) ^ n / (n.factorial : ℝ)) := by
  have hs : Summable (fun n : ℕ => ‖Ψ‖ * ((n + N).choose N : ℝ) * (1 / 2 : ℝ) ^ n) := by
    simpa only [mul_assoc] using
      (summable_choose_mul_geometric_of_norm_lt_one N
        (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_left ‖Ψ‖
  have hr : 0 ≤ segalAnalyticRadius f := (segalAnalyticRadius_pos f).le
  have hcr : (2 * (‖f‖ + 1)) * segalAnalyticRadius f = 1 / 2 := by
    unfold segalAnalyticRadius
    have hf : ‖f‖ + 1 ≠ 0 := ne_of_gt (by positivity)
    field_simp
    ring
  refine Summable.of_norm_bounded hs (fun n => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    ‖iteratedSegalField f Ψ n‖ * (segalAnalyticRadius f) ^ n / (n.factorial : ℝ) ≤
        ((2 * (‖f‖ + 1)) ^ n * ((N + 1).ascFactorial n : ℝ) * ‖Ψ‖) *
          (segalAnalyticRadius f) ^ n / (n.factorial : ℝ) := by
      gcongr
      exact iteratedSegalField_norm_le f N hΨ n
    _ = ‖Ψ‖ * ((n + N).choose N : ℝ) * (1 / 2 : ℝ) ^ n := by
      rw [Nat.ascFactorial_eq_factorial_mul_choose]
      have hc : (N + n).choose n = (n + N).choose N := by
        rw [Nat.add_comm, Nat.choose_symm_add]
      rw [hc]
      push_cast
      have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
      rw [← hcr]
      simp only [mul_pow]
      field_simp

def segalAnalyticOrbit (f : h) (Ψ : BoseFockSpace h) (N : ℕ)
    (hΨ : ∀ k, N ≤ k → Ψ.1 k = 0) : AnalyticOrbit (segalOperator f) Ψ where
  seq := iteratedSegalField f Ψ
  seq_zero := rfl
  seq_in_domain := fun n => ⟨N + n, iteratedSegalField_cutoff f N hΨ n⟩
  seq_step := fun _ => rfl
  radius := segalAnalyticRadius f
  radius_pos := segalAnalyticRadius_pos f
  series_summable := iteratedSegalField_summable f N hΨ

theorem segalOperator_analyticVector (f : h) {Ψ : BoseFockSpace h}
    (hΨ : Ψ ∈ finiteParticle h) : AnalyticVector (segalOperator f) Ψ := by
  obtain ⟨N, hN⟩ := hΨ
  exact ⟨segalAnalyticOrbit f Ψ N hN⟩

theorem segalOperator_dense_analytic (f : h) : HasDenseAnalyticVectors (segalOperator f) :=
  (finiteParticle_dense h).mono (fun _ hΨ => segalOperator_analyticVector f hΨ)

theorem segalOperator_essentially_selfAdjoint (f : h) : (segalOperator f).IsEssSelfAdjoint :=
  nelson_analytic_vector_ess_self_adjoint_axiom (segalOperator f)
    (segalOperator_symmetric f) (segalOperator_dense_analytic f)

theorem segalOperator_closure_selfAdjoint (f : h) :
    (UnboundedOperator.closure (segalOperator f)).IsSelfAdjoint :=
  isSelfAdjoint_closure_of_isEssSelfAdjoint (segalOperator_essentially_selfAdjoint f)

theorem segalOperator_closure_graph (f : h) :
    ((UnboundedOperator.closure (segalOperator f)).graph :
      Set (BoseFockSpace h × BoseFockSpace h)) =
      _root_.closure ((segalOperator f).graph : Set (BoseFockSpace h × BoseFockSpace h)) :=
  closure_graph (NelsonRoute.isClosable_of_isSymmetric (segalOperator_symmetric f))

theorem segalOperator_closure_extends (f : h) :
    (UnboundedOperator.closure (segalOperator f)).IsExtensionOf (segalOperator f) :=
  closure_isExtension (NelsonRoute.isClosable_of_isSymmetric (segalOperator_symmetric f))

theorem segalOperator_vacuum_control (f : h) (hf : f ≠ 0) :
    vacuum h ≠ 0 ∧ AnalyticVector (segalOperator f) (vacuum h) ∧
      (segalOperator f).toFun ⟨vacuum h, vacuum_mem_finiteParticle h⟩ ≠ 0 ∧
      ‖(segalOperator f).toFun ⟨vacuum h, vacuum_mem_finiteParticle h⟩‖ = ‖f‖ := by
  obtain ⟨hv, he, hn⟩ := segalField_vacuum_control f hf
  exact ⟨hv, segalOperator_analyticVector f (vacuum_mem_finiteParticle h), he, hn⟩

theorem ladder_norm_le_segalField (f : h) (n : ℕ) :
    ‖DomainEscaper.y f (n + 1)‖ ≤ ‖segalField f (DomainEscaper.y f n)‖ := by
  have hp := lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0)
    (segalField f (DomainEscaper.y f n)) (n + 1)
  have he : (segalField f (DomainEscaper.y f n)).1 (n + 1) =
      (DomainEscaper.y f (n + 1)).1 (n + 1) := by
    change (annihilation h f (DomainEscaper.y f n)).1 (n + 1) +
      (creation h f (DomainEscaper.y f n)).1 (n + 1) = _
    rw [DomainEscaper.annihilation_coe f _ (DomainEscaper.FP_y f n),
      DomainEscaper.y_support f n (n + 1 + 1) (by omega), map_zero, zero_add]
    rfl
  have hp' : ‖(segalField f (DomainEscaper.y f n)).1 (n + 1)‖ ≤
      ‖segalField f (DomainEscaper.y f n)‖ := hp
  rw [he, ← DomainEscaper.norm_y_eq] at hp'
  exact hp'

theorem segalOperator_no_uniform_bound (f : h) (hf : f ≠ 0) :
    ¬ ∃ C : ℝ, ∀ Ψ : (segalOperator f).domain,
      ‖(segalOperator f).toFun Ψ‖ ≤ C * ‖(Ψ : BoseFockSpace h)‖ := by
  rintro ⟨C, hC⟩
  have hf2 : 0 < ‖f‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hf)
  obtain ⟨n, hn⟩ := exists_nat_gt (C ^ 2 / ‖f‖ ^ 2)
  have hn' : C ^ 2 < (n : ℝ) * ‖f‖ ^ 2 := (div_lt_iff₀ hf2).mp hn
  have hb := (ladder_norm_le_segalField f n).trans
    (hC ⟨DomainEscaper.y f n, DomainEscaper.FP_y f n⟩)
  have hb2 := pow_le_pow_left₀ (norm_nonneg (DomainEscaper.y f (n + 1))) hb 2
  rw [DomainEscaper.norm_y_rec, mul_pow] at hb2
  have hy2 : 0 < ‖DomainEscaper.y f n‖ ^ 2 :=
    sq_pos_of_pos (DomainEscaper.norm_y_pos f hf n)
  have hh := (mul_le_mul_iff_of_pos_right hy2).mp hb2
  nlinarith

example : (UnboundedOperator.closure (segalOperator (1 : ℂ))).IsSelfAdjoint :=
  segalOperator_closure_selfAdjoint 1

example : (UnboundedOperator.closure (segalOperator (0 : ℂ))).IsSelfAdjoint :=
  segalOperator_closure_selfAdjoint 0

example : ¬ ∃ C : ℝ, ∀ Ψ : (segalOperator (1 : ℂ)).domain,
    ‖(segalOperator (1 : ℂ)).toFun Ψ‖ ≤ C * ‖(Ψ : BoseFockSpace ℂ)‖ :=
  segalOperator_no_uniform_bound 1 one_ne_zero

example : (segalAnalyticOrbit (0 : ℂ) 0 0 (fun _ _ => rfl)).seq 0 = 0 := rfl

example : ‖(segalOperator Complex.I).toFun ⟨vacuum ℂ, vacuum_mem_finiteParticle ℂ⟩‖ = 1 := by
  simpa using (segalOperator_vacuum_control Complex.I Complex.I_ne_zero).2.2.2

assert_pure_kernel segalOperator
assert_pure_kernel segalOperator_domain
assert_pure_kernel segalOperator_apply
assert_pure_kernel segalOperator_symmetric
assert_pure_kernel iteratedSegalField
assert_pure_kernel iteratedSegalField_cutoff
assert_pure_kernel iteratedSegalField_norm_le
assert_pure_kernel segalAnalyticRadius
assert_pure_kernel segalAnalyticRadius_pos
assert_pure_kernel iteratedSegalField_summable
assert_pure_kernel segalAnalyticOrbit
assert_pure_kernel segalOperator_analyticVector
assert_pure_kernel segalOperator_dense_analytic
assert_pure_kernel segalOperator_essentially_selfAdjoint
assert_pure_kernel segalOperator_closure_selfAdjoint
assert_pure_kernel segalOperator_closure_graph
assert_pure_kernel segalOperator_closure_extends
assert_pure_kernel segalOperator_vacuum_control
assert_pure_kernel ladder_norm_le_segalField
assert_pure_kernel segalOperator_no_uniform_bound

end PhysProof.BoseFockSpace
