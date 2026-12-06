import PhysProof.Analysis.Distribution.OperatorValuedDistribution
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Adjoint existence is a field, not a theorem — The pre-2026-09-17 field set of OperatorValuedDistribution, frozen verbatim as OVDWithoutAdjointExistence. -/

open PhysProof
open scoped InnerProductSpace

noncomputable section

namespace PhysProof

structure OVDWithoutAdjointExistence (n : ℕ)
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  commonDomain : Submodule ℂ H
  domain_dense : Dense (commonDomain : Set H)
  fieldMap : SchwartzSpace n → (commonDomain →ₗ[ℂ] H)
  map_add : ∀ (f g : SchwartzSpace n), fieldMap (f + g) = fieldMap f + fieldMap g
  map_smul : ∀ (c : ℝ) (f : SchwartzSpace n),
    fieldMap (c • f) = (c : ℂ) • fieldMap f
  domain_invariant : ∀ (f : SchwartzSpace n) (x : commonDomain),
    fieldMap f x ∈ commonDomain
  domain_invariant_adjoint : ∀ (f : SchwartzSpace n) (y : commonDomain),
    ∀ (z : H), (∀ (x : commonDomain),
      @inner ℂ H _ (x : H) z = @inner ℂ H _ (fieldMap f x) (y : H)) →
    z ∈ commonDomain
  weakly_continuous : ∀ (x y : commonDomain),
    ∃ (T : TemperedDistributionC n),
      ∀ (f : SchwartzSpace n), T f = @inner ℂ H _ (x : H) (fieldMap f y)

namespace OVDAdjointCounterexample

abbrev H₀ : Type := lp (fun _ : ℕ => ℂ) 2

def b : HilbertBasis ℕ ℂ H₀ := default

abbrev D : Submodule ℂ H₀ := Submodule.span ℂ (Set.range (b : ℕ → H₀))

theorem D_dense : Dense (D : Set H₀) := by
  have h := b.dense_span
  rw [← Submodule.dense_iff_topologicalClosure_eq_top] at h
  exact h

theorem b_mem (m : ℕ) : b m ∈ D := Submodule.subset_span ⟨m, rfl⟩

theorem hli : LinearIndependent ℂ (b : ℕ → H₀) := b.orthonormal.linearIndependent

def ℓ : D →ₗ[ℂ] ℂ := (Finsupp.linearCombination ℂ (fun n : ℕ => (n : ℂ))).comp hli.repr

theorem ℓ_b (m : ℕ) : ℓ ⟨b m, b_mem m⟩ = (m : ℂ) := by
  unfold ℓ
  rw [LinearMap.comp_apply, hli.repr_eq_single m ⟨b m, b_mem m⟩ rfl,
    Finsupp.linearCombination_single, one_smul]

def A : D →ₗ[ℂ] H₀ := ℓ.smulRight (b 0)

theorem A_apply (x : D) : A x = ℓ x • b 0 := rfl

theorem norm_pt (x : EuclideanSpace ℝ (Fin 0)) : ‖x‖ = 0 := by
  simp [EuclideanSpace.norm_eq]

def one0 : SchwartzSpace 0 where
  toFun := fun _ => (1 : ℝ)
  smooth' := contDiff_const
  decay' := by
    intro k m
    refine ⟨1, fun x => ?_⟩
    rcases m with _ | m
    · rw [norm_iteratedFDeriv_zero, norm_pt]
      simp only [norm_one, mul_one]
      exact pow_le_one₀ le_rfl zero_le_one
    · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]
      simp

def d : SchwartzSpace 0 →L[ℝ] ℝ := PhysProof.TemperedDistribution.delta 0

theorem d_one0 : d one0 = 1 := by
  simp [d, PhysProof.TemperedDistribution.delta, one0]
  rfl

theorem key (z : H₀) (κ : ℂ) (hκ : κ ≠ 0)
    (hz : ∀ m : ℕ, ⟪b m, z⟫_ℂ = (m : ℂ) * κ) : False := by
  have hmem : Memℓp (b.repr z) 2 := lp.memℓp (b.repr z)
  rw [memℓp_gen_iff (by norm_num)] at hmem
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hmem
  have htend := hmem.tendsto_atTop_zero
  have hterm : ∀ m : ℕ, ‖(b.repr z) m‖ ^ 2 = (m : ℝ) ^ 2 * ‖κ‖ ^ 2 := by
    intro m
    rw [b.repr_apply_apply, hz m, norm_mul, Complex.norm_natCast]
    ring
  have hpos : 0 < ‖κ‖ ^ 2 := by positivity
  have hev := htend.eventually (gt_mem_nhds hpos)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  have h := hN (max N 1) (le_max_left _ _)
  rw [hterm] at h
  have h1 : (1 : ℝ) ≤ ((max N 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right N 1
  have hm2 : (1 : ℝ) ≤ ((max N 1 : ℕ) : ℝ) ^ 2 := one_le_pow₀ h1
  have := mul_le_mul_of_nonneg_right hm2 hpos.le
  linarith

def φ : OVDWithoutAdjointExistence 0 H₀ where
  commonDomain := D
  domain_dense := D_dense
  fieldMap := fun f => ((d f : ℝ) : ℂ) • A
  map_add := fun f g => by
    rw [map_add]; push_cast; rw [add_smul]
  map_smul := fun c f => by
    rw [map_smul, smul_eq_mul]; push_cast; rw [mul_smul]
  domain_invariant := fun f x => by
    change ((d f : ℝ) : ℂ) • (ℓ x • b 0) ∈ D
    exact D.smul_mem _ (D.smul_mem _ (b_mem 0))
  domain_invariant_adjoint := fun f y z hz => by
    have hz' : ∀ x : D, ⟪(x : H₀), z⟫_ℂ =
        (starRingEnd ℂ) (ℓ x) * ((starRingEnd ℂ) ((d f : ℝ) : ℂ) * ⟪b 0, (y : H₀)⟫_ℂ) := by
      intro x
      rw [hz x]
      change ⟪((d f : ℝ) : ℂ) • (ℓ x • b 0), (y : H₀)⟫_ℂ = _
      rw [inner_smul_left, inner_smul_left]
      ring
    by_cases hκ : (starRingEnd ℂ) ((d f : ℝ) : ℂ) * ⟪b 0, (y : H₀)⟫_ℂ = 0
    · have hz0 : z = 0 := by
        apply D_dense.eq_zero_of_inner_right (𝕜 := ℂ)
        intro v hv
        rw [show v = ((⟨v, hv⟩ : D) : H₀) from rfl, hz', hκ, mul_zero]
      rw [hz0]; exact D.zero_mem
    · exfalso
      refine key z _ hκ (fun m => ?_)
      rw [show b m = ((⟨b m, b_mem m⟩ : D) : H₀) from rfl, hz', ℓ_b, Complex.conj_natCast]
  weakly_continuous := fun x y =>
    ⟨d.smulRight ⟪(x : H₀), A y⟫_ℂ, fun f => by
      change (d f) • ⟪(x : H₀), A y⟫_ℂ = ⟪(x : H₀), ((d f : ℝ) : ℂ) • A y⟫_ℂ
      rw [inner_smul_right, Complex.real_smul]⟩

theorem no_adjoint_vector (z : H₀)
    (hz : ∀ x : φ.commonDomain,
      ⟪(x : H₀), z⟫_ℂ = ⟪φ.fieldMap one0 x, ((⟨b 0, b_mem 0⟩ : D) : H₀)⟫_ℂ) : False := by
  refine key z 1 one_ne_zero (fun m => ?_)
  have h := hz ⟨b m, b_mem m⟩
  have hb00 : ⟪b 0, b 0⟫_ℂ = 1 := by
    have := orthonormal_iff_ite.mp b.orthonormal 0 0
    simpa using this
  rw [show b m = ((⟨b m, b_mem m⟩ : D) : H₀) from rfl, h]
  change ⟪((d one0 : ℝ) : ℂ) • (ℓ ⟨b m, b_mem m⟩ • b 0), b 0⟫_ℂ = _
  rw [d_one0, ℓ_b, inner_smul_left, inner_smul_left, hb00, Complex.conj_natCast]
  simp

theorem adjoint_vector_exists_not_derivable :
    ∃ (φ : OVDWithoutAdjointExistence 0 H₀) (f : SchwartzSpace 0) (y : φ.commonDomain),
      ∀ z : H₀, ¬ (∀ x : φ.commonDomain,
        ⟪(x : H₀), z⟫_ℂ = ⟪φ.fieldMap f x, (y : H₀)⟫_ℂ) :=
  ⟨φ, one0, ⟨b 0, b_mem 0⟩, fun z hz => no_adjoint_vector z hz⟩

theorem adjointFieldMap_exists_hypothesis_yields_false
    (h : ∀ (φ : OVDWithoutAdjointExistence 0 H₀) (f : SchwartzSpace 0)
      (y : φ.commonDomain), ∃ z : H₀, ∀ x : φ.commonDomain,
        ⟪(x : H₀), z⟫_ℂ = ⟪φ.fieldMap f x, (y : H₀)⟫_ℂ) : False := by
  obtain ⟨φ', f, y, hno⟩ := adjoint_vector_exists_not_derivable
  obtain ⟨z, hz⟩ := h φ' f y
  exact hno z hz

end OVDAdjointCounterexample

end PhysProof

end

namespace PhysProof.OVDAdjointCounterexample
assert_no_sorry adjoint_vector_exists_not_derivable
assert_no_sorry adjointFieldMap_exists_hypothesis_yields_false
assert_pure_kernel adjoint_vector_exists_not_derivable
assert_pure_kernel adjointFieldMap_exists_hypothesis_yields_false
end PhysProof.OVDAdjointCounterexample
