import PhysProof.Foundations.Pregeometry.BarrettCraneExpansion
import PhysProof.Foundations.Pregeometry.BarrettCraneVertexIntegral
import PhysProof.Foundations.Pregeometry.BarrettCraneRing
import PhysProof.Algebra.LieGroup.SU2HaarOrthogonality
import PhysProof.Algebra.LieGroup.SU2CharacterSphere

/-! Barrett's integral formula for the 10j symbol — Five Haar integrals equal the unsigned 15j sum. -/

noncomputable section
open scoped BigOperators
namespace PhysProof.Pregeometry
open MeasureTheory
open PhysProof.SU2Irreps PhysProof.SU2Haar
open PhysProof.SU2PolynomialRepresentation PhysProof.SU2PolynomialUnitarity
open PhysProof.SpecialUnitaryGroup.SU2

def edgePairs : Finset (Fin 5 × Fin 5) := Finset.univ.filter fun p => p.1 < p.2

def barrettCraneIntegral (J : Simplex4Spins) : ℂ :=
  ∫ h : Fin 5 → SU2, ∏ p ∈ edgePairs, su2Character (J.spin p.1 p.2) (h p.1 * (h p.2)⁻¹)
    ∂(Measure.pi fun _ => su2Haar)

theorem prod_edgePairs {M : Type*} [CommMonoid M] (f : Fin 5 → Fin 5 → M) :
    ∏ p ∈ edgePairs, f p.1 p.2 =
      f 0 1 * f 0 2 * f 0 3 * f 0 4 * f 1 2 * f 1 3 * f 1 4 * f 2 3 * f 2 4 * f 3 4 := by
  have h : edgePairs = {(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4),
      (2, 3), (2, 4), (3, 4)} := by decide
  rw [h]
  simp [Finset.prod_insert, mul_assoc]

theorem su2Character_mul_inv_comm (n : ℕ) (g h : SU2) :
    su2Character n (g * h⁻¹) = su2Character n (h * g⁻¹) := by
  rw [← su2Character_inv n (g * h⁻¹), mul_inv_rev, inv_inv]

theorem barrettCraneIntegral_eq_pentagonIntegral (J : Simplex4Spins) :
    barrettCraneIntegral J =
      pentagonIntegral (fun k => J.spin k (k + 2)) (fun k => J.spin k (k + 1)) := by
  unfold barrettCraneIntegral pentagonIntegral
  refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
  dsimp only
  rw [prod_edgePairs fun i j => su2Character (J.spin i j) (h i * (h j)⁻¹), Fin.prod_univ_five]
  change _ =
    (su2Character (J.spin 0 2) (h 0 * (h 2)⁻¹) * su2Character (J.spin 0 1) (h 0 * (h 1)⁻¹)) *
    (su2Character (J.spin 1 3) (h 1 * (h 3)⁻¹) * su2Character (J.spin 1 2) (h 1 * (h 2)⁻¹)) *
    (su2Character (J.spin 2 4) (h 2 * (h 4)⁻¹) * su2Character (J.spin 2 3) (h 2 * (h 3)⁻¹)) *
    (su2Character (J.spin 3 0) (h 3 * (h 0)⁻¹) * su2Character (J.spin 3 4) (h 3 * (h 4)⁻¹)) *
    (su2Character (J.spin 4 1) (h 4 * (h 1)⁻¹) * su2Character (J.spin 4 0) (h 4 * (h 0)⁻¹))
  rw [J.symm 3 0, J.symm 4 1, J.symm 4 0, su2Character_mul_inv_comm _ (h 3) (h 0),
    su2Character_mul_inv_comm _ (h 4) (h 1), su2Character_mul_inv_comm _ (h 4) (h 0)]
  ring

theorem sum_piFinset_five {M : Type*} [AddCommMonoid M] (S : Fin 5 → Finset ℕ)
    (f : (Fin 5 → ℕ) → M) :
    ∑ l ∈ Fintype.piFinset S, f l =
      ∑ l0 ∈ S 0, ∑ l1 ∈ S 1, ∑ l2 ∈ S 2, ∑ l3 ∈ S 3, ∑ l4 ∈ S 4, f ![l0, l1, l2, l3, l4] := by
  have h : ∑ l ∈ Fintype.piFinset S, f l =
      ∑ p ∈ S 0 ×ˢ S 1 ×ˢ S 2 ×ˢ S 3 ×ˢ S 4, f ![p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2] := by
    refine Finset.sum_nbij' (fun l => (l 0, l 1, l 2, l 3, l 4))
      (fun p => ![p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2]) ?_ ?_ ?_ ?_ ?_
    · intro l hl
      have hl' := Fintype.mem_piFinset.mp hl
      simp only [Finset.mem_product]
      exact ⟨hl' 0, hl' 1, hl' 2, hl' 3, hl' 4⟩
    · intro p hp
      simp only [Finset.mem_product] at hp
      obtain ⟨h0, h1, h2, h3, h4⟩ := hp
      refine Fintype.mem_piFinset.mpr fun k => ?_
      fin_cases k
      exacts [h0, h1, h2, h3, h4]
    · intro l _
      funext k
      fin_cases k <;> rfl
    · intro p _
      rfl
    · intro l _
      congr 1
      funext k
      fin_cases k <;> rfl
  rw [h]
  simp only [Finset.sum_product]

theorem barrettCraneIntegral_eq_unsigned (J : Simplex4Spins) :
    barrettCraneIntegral J = ((barrettCrane10jUnsigned J : ℝ) : ℂ) := by
  rw [barrettCraneIntegral_eq_pentagonIntegral,
    pentagonIntegral_eq_sum_ring (integral_vertex_of_orthogonality integral_entry_mul_star)]
  have hS : (fun k : Fin 5 => clebschGordanRange (J.spin k (k + 2)) (J.spin k (k + 1))) =
      bcVertexRange J := by
    funext k
    exact clebschGordanRange_comm _ _
  rw [hS, sum_piFinset_five]
  unfold barrettCrane10jUnsigned
  push_cast
  refine Finset.sum_congr rfl fun l0 _ => Finset.sum_congr rfl fun l1 _ =>
    Finset.sum_congr rfl fun l2 _ => Finset.sum_congr rfl fun l3 _ =>
    Finset.sum_congr rfl fun l4 _ => ?_
  rw [ringContraction_sq J ![l0, l1, l2, l3, l4], Fin.prod_univ_five, Fin.prod_univ_five]
  change ((l0 : ℂ) + 1)⁻¹ * ((l1 : ℂ) + 1)⁻¹ * ((l2 : ℂ) + 1)⁻¹ * ((l3 : ℂ) + 1)⁻¹ *
      ((l4 : ℂ) + 1)⁻¹ * ((((l0 : ℂ) + 1) * ((l1 : ℂ) + 1) * ((l2 : ℂ) + 1) * ((l3 : ℂ) + 1) *
      ((l4 : ℂ) + 1)) ^ 2 * _) = _
  have h0 : (l0 : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero l0
  have h1 : (l1 : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero l1
  have h2 : (l2 : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero l2
  have h3 : (l3 : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero l3
  have h4 : (l4 : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero l4
  field_simp

theorem barrettCrane10j_eq_sign_mul_integral (J : Simplex4Spins) :
    ((barrettCrane10j J : ℝ) : ℂ) = (-1 : ℂ) ^ J.totalSpin * barrettCraneIntegral J := by
  rw [barrettCraneIntegral_eq_unsigned, barrettCrane10j_eq_sign_mul_unsigned]
  push_cast
  rfl

def s3Haar : Measure S3 := su2Haar.map toSphere

scoped instance : IsProbabilityMeasure s3Haar :=
  ⟨by rw [s3Haar, Measure.map_apply continuous_toSphere.measurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

theorem s3Haar_eq_haarMeasure : s3Haar = Measure.haarMeasure ⊤ := by
  have hm : s3Haar.IsMulLeftInvariant := by
    refine ⟨fun x => ?_⟩
    obtain ⟨A, rfl⟩ := toSphere_surjective x
    unfold s3Haar
    rw [Measure.map_map (measurable_const_mul _) continuous_toSphere.measurable]
    have hc : (fun y : S3 => toSphere A * y) ∘ toSphere = toSphere ∘ fun B : SU2 => A * B := by
      funext B
      exact (toSphere_mul A B).symm
    rw [hc, ← Measure.map_map continuous_toSphere.measurable (measurable_const_mul _),
      map_mul_left_eq_self]
  have h := Measure.haarMeasure_unique s3Haar ⊤
  simpa using h

def barrettCraneSphereIntegral (J : Simplex4Spins) : ℝ :=
  ∫ x : Fin 5 → S3, ∏ p ∈ edgePairs, (Polynomial.Chebyshev.U ℝ (J.spin p.1 p.2)).eval
    (inner ℝ (x p.1 : EuclideanSpace ℝ (Fin 4)) (x p.2 : EuclideanSpace ℝ (Fin 4)))
    ∂(Measure.pi fun _ => s3Haar)

theorem barrettCraneIntegral_eq_sphere (J : Simplex4Spins) :
    barrettCraneIntegral J = ((barrettCraneSphereIntegral J : ℝ) : ℂ) := by
  have hmp : MeasurePreserving (fun (h : Fin 5 → SU2) (k : Fin 5) => toSphere (h k))
      (Measure.pi fun _ => su2Haar) (Measure.pi fun _ => s3Haar) :=
    measurePreserving_pi _ _ fun _ => ⟨continuous_toSphere.measurable, rfl⟩
  unfold barrettCraneIntegral barrettCraneSphereIntegral
  rw [← integral_complex_ofReal, ← hmp.map_eq, integral_map hmp.measurable.aemeasurable]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
    dsimp only
    rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun p _ => su2Character_mul_inv_eq_sphere _ _ _
  · refine Continuous.aestronglyMeasurable (Complex.continuous_ofReal.comp ?_)
    refine continuous_finsetProd _ fun p _ => (Polynomial.continuous _).comp ?_
    exact (continuous_subtype_val.comp (continuous_apply p.1)).inner
      (continuous_subtype_val.comp (continuous_apply p.2))

theorem barrettCraneSphereIntegral_eq_unsigned (J : Simplex4Spins) :
    barrettCraneSphereIntegral J = barrettCrane10jUnsigned J :=
  Complex.ofReal_injective
    ((barrettCraneIntegral_eq_sphere J).symm.trans (barrettCraneIntegral_eq_unsigned J))

theorem barrettCrane10j_eq_sign_mul_sphereIntegral (J : Simplex4Spins) :
    barrettCrane10j J = (-1 : ℝ) ^ J.totalSpin * barrettCraneSphereIntegral J := by
  rw [barrettCraneSphereIntegral_eq_unsigned, barrettCrane10j_eq_sign_mul_unsigned]

theorem barrettCraneSphereIntegral_nonneg (J : Simplex4Spins) :
    0 ≤ barrettCraneSphereIntegral J := by
  rw [barrettCraneSphereIntegral_eq_unsigned]
  exact barrettCrane10jUnsigned_nonneg J

theorem barrettCraneSphereIntegral_eq_abs (J : Simplex4Spins) :
    barrettCraneSphereIntegral J = |barrettCrane10j J| := by
  rw [abs_barrettCrane10j_eq_unsigned, barrettCraneSphereIntegral_eq_unsigned]

theorem barrettCraneSphereIntegral_fiveCycle_half :
    barrettCraneSphereIntegral (fiveCycleSimplex 1) = 1 / 8 := by
  rw [barrettCraneSphereIntegral_eq_abs, barrettCrane10j_fiveCycle_half]
  norm_num [abs_div]

theorem barrettCraneSphereIntegral_allHalf :
    barrettCraneSphereIntegral allHalfSimplex = 7 / 18 := by
  rw [barrettCraneSphereIntegral_eq_abs, barrettCrane10j_allHalf]
  norm_num [abs_div]

theorem barrettCrane10j_ne_sphereIntegral :
    barrettCrane10j (fiveCycleSimplex 1) ≠ barrettCraneSphereIntegral (fiveCycleSimplex 1) := by
  rw [barrettCraneSphereIntegral_fiveCycle_half, barrettCrane10j_fiveCycle_half]
  norm_num

assert_pure_kernel barrettCraneIntegral_eq_unsigned
assert_pure_kernel barrettCrane10j_eq_sign_mul_integral
assert_pure_kernel s3Haar_eq_haarMeasure
assert_pure_kernel barrettCraneSphereIntegral_eq_unsigned
assert_pure_kernel barrettCrane10j_eq_sign_mul_sphereIntegral
assert_pure_kernel barrettCraneSphereIntegral_nonneg
assert_pure_kernel barrettCraneSphereIntegral_eq_abs
assert_pure_kernel barrettCraneSphereIntegral_fiveCycle_half
assert_pure_kernel barrettCraneSphereIntegral_allHalf
assert_pure_kernel barrettCrane10j_ne_sphereIntegral

assert_no_sorry barrettCraneIntegral_eq_unsigned
assert_no_sorry barrettCrane10j_eq_sign_mul_integral
assert_no_sorry s3Haar_eq_haarMeasure
assert_no_sorry barrettCraneSphereIntegral_eq_unsigned
assert_no_sorry barrettCrane10j_eq_sign_mul_sphereIntegral
assert_no_sorry barrettCraneSphereIntegral_nonneg
assert_no_sorry barrettCraneSphereIntegral_eq_abs
assert_no_sorry barrettCraneSphereIntegral_fiveCycle_half
assert_no_sorry barrettCraneSphereIntegral_allHalf
assert_no_sorry barrettCrane10j_ne_sphereIntegral

end PhysProof.Pregeometry
