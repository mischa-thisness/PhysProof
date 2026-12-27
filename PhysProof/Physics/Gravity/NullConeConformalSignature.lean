import PhysProof.Linter
import PhysProof.Physics.Gravity.NullConeConformalField
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Lorentzian Forms Are Copies of the Minkowski Form — In finite dimension the coordinate-free definition by one timelike vector with positive definite orthogonal complement means signature one minus, all others plus. -/

namespace PhysProof

namespace NullCone

theorem exists_equiv_euclidean_of_pos {K : Type*} [AddCommGroup K] [Module ℝ K]
    [FiniteDimensional ℝ K] (B : LinearMap.BilinForm ℝ K) (hs : ∀ v w, B v w = B w v)
    (hpos : ∀ v, v ≠ 0 → 0 < B v v) :
    ∃ e : K ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ K)),
      ∀ v w, B v w = inner ℝ (e v) (e w) := by
  let core : InnerProductSpace.Core ℝ K :=
    { inner := fun v w => B v w
      conj_inner_symm := fun v w => hs w v
      re_inner_nonneg := fun v => by
        rcases eq_or_ne v 0 with rfl | h
        · simp
        · exact (hpos v h).le
      add_left := fun u v w => by simp
      smul_left := fun v w r => by simp
      definite := fun v hv => by
        by_contra h
        exact (hpos v h).ne' hv }
  letI : NormedAddCommGroup K := core.toNormedAddCommGroup
  letI : InnerProductSpace ℝ K := InnerProductSpace.ofCore core.toCore
  exact ⟨(stdOrthonormalBasis ℝ K).repr.toLinearEquiv,
    fun v w => ((stdOrthonormalBasis ℝ K).repr.inner_map_map v w).symm⟩

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem isLorentzForm_of_equiv {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {g : LinearMap.BilinForm ℝ V} (e : V ≃ₗ[ℝ] ℝ × F)
    (he : ∀ v w, g v w = minkowskiForm F (e v) (e w)) : IsLorentzForm g := by
  obtain ⟨hs, t, ht, hpos⟩ := isLorentz_iff.1 (isLorentz_minkowskiForm (E := F))
  refine ⟨fun v w => by rw [he, he, hs], e.symm t, ?_, fun v hv h0 => ?_⟩
  · rwa [he, e.apply_symm_apply]
  · rw [he, e.apply_symm_apply] at hv
    rw [he]
    exact hpos _ hv (e.map_ne_zero_iff.2 h0)

theorem isLorentzForm_iff_exists_equiv [FiniteDimensional ℝ V] {g : LinearMap.BilinForm ℝ V} :
    IsLorentzForm g ↔ ∃ (n : ℕ) (e : V ≃ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin n)),
      ∀ v w, g v w = minkowskiForm _ (e v) (e w) := by
  refine ⟨fun hg => ?_, fun ⟨_, e, he⟩ => isLorentzForm_of_equiv e he⟩
  obtain ⟨hs, t, ht, hpos⟩ := hg
  obtain ⟨e, he⟩ := exists_equiv_euclidean_of_pos
    (g.compl₁₂ (LinearMap.ker (g t)).subtype (LinearMap.ker (g t)).subtype)
    (fun v w => hs v w) (fun v hv => hpos v v.2 fun h => hv (Subtype.ext h))
  have he' : ∀ v w : LinearMap.ker (g t), g v w = inner ℝ (e v) (e w) := he
  let P : V →ₗ[ℝ] LinearMap.ker (g t) := LinearMap.codRestrict _
    (LinearMap.id - (g t).smulRight ((g t t)⁻¹ • t)) fun v => by
      simp [ht.ne]
  have hP : ∀ v, (P v : V) = v - g t v • (g t t)⁻¹ • t := fun v => rfl
  have hb := Real.sq_sqrt (neg_pos.2 ht).le
  have hb' := Real.sqrt_pos.2 (neg_pos.2 ht)
  generalize √(-g t t) = β at hb hb'
  have hgt : g t t = -β ^ 2 := by linarith
  let L : V →ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ (LinearMap.ker (g t)))) :=
    (β⁻¹ • g t).prod (e.toLinearMap ∘ₗ P)
  have hL : ∀ v, L v = (β⁻¹ * g t v, e (P v)) := fun v => rfl
  have hbij : Function.Bijective L := by
    constructor
    · refine (injective_iff_map_eq_zero L).2 fun v hv => ?_
      rw [hL, Prod.mk_eq_zero, mul_eq_zero, e.map_eq_zero_iff] at hv
      have h1 := hv.1.resolve_left (inv_ne_zero hb'.ne')
      have h2 := hP v
      rw [hv.2, h1, zero_smul, sub_zero] at h2
      exact h2.symm
    · rintro ⟨x, y⟩
      have h1 : g t (e.symm y : V) = 0 := (e.symm y).2
      have h2 : g t (-(x / β) • t + (e.symm y : V)) = x * β := by
        rw [map_add, map_smul, h1, hgt, smul_eq_mul]
        field_simp
        ring
      refine ⟨-(x / β) • t + (e.symm y : V), ?_⟩
      rw [hL, h2]
      refine Prod.ext ?_ ?_
      · change β⁻¹ * (x * β) = x
        field_simp
      · change e (P _) = y
        rw [← e.eq_symm_apply]
        refine Subtype.ext ?_
        rw [hP, h2, hgt, smul_smul]
        have h3 : x * β * (-β ^ 2)⁻¹ = -(x / β) := by field_simp
        rw [h3, add_sub_cancel_left]
  refine ⟨_, LinearEquiv.ofBijective L hbij, fun v w => ?_⟩
  change g v w = inner ℝ (e (P v)) (e (P w)) - β⁻¹ * g t v * (β⁻¹ * g t w)
  rw [← he', hP, hP]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hs v t, hgt]
  field_simp
  ring

end NullCone

end PhysProof

assert_no_sorry PhysProof.NullCone.isLorentzForm_iff_exists_equiv
assert_pure_kernel PhysProof.NullCone.isLorentzForm_iff_exists_equiv
