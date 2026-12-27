import PhysProof.Algebra.LieGroup.SU2Haar
import PhysProof.Foundations.Pregeometry.BarrettCraneVertex
import Mathlib.MeasureTheory.Integral.Pi

/-! Barrett–Crane pentagon integral — Five Haar integrals of ten characters expand into squared ring contractions, with the four-valent vertex formula taken as a hypothesis. -/

noncomputable section
open scoped BigOperators
namespace PhysProof.Pregeometry
open MeasureTheory PhysProof.SU2Haar PhysProof.SU2Irreps PhysProof.SU2Recoupling
open PhysProof.SU2PolynomialRepresentation PhysProof.SU2PolynomialUnitarity

def pentagonIntegral (a b : Fin 5 → ℕ) : ℂ :=
  ∫ h : Fin 5 → SU2, ∏ k : Fin 5,
    (su2Character (a k) (h k * (h (k + 2))⁻¹) * su2Character (b k) (h k * (h (k + 1))⁻¹))
    ∂(Measure.pi fun _ => su2Haar)

private lemma prod_shift (g : Fin 5 → SU2 → ℂ) (h : Fin 5 → SU2) (s t : Fin 5)
    (hst : ∀ k : Fin 5, k + s + t = k) :
    ∏ k, g k (h (k + s)) = ∏ k, g (k + t) (h k) :=
  Fintype.prod_equiv (Equiv.addRight s) _ _ fun k => by simp [hst k]

private lemma prod_sum_univ {n : Fin 5 → ℕ} (f : (k : Fin 5) → Fin (n k + 1) → ℂ) :
    ∏ k, ∑ i, f k i = ∑ x : (k : Fin 5) → Fin (n k + 1), ∏ k, f k (x k) := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

private lemma prod_character (n : Fin 5 → ℕ) (h : Fin 5 → SU2) (s t : Fin 5)
    (hst : ∀ k : Fin 5, k + s + t = k) :
    ∏ k, su2Character (n k) (h k * (h (k + s))⁻¹) =
      ∑ v : (k : Fin 5) → Fin (n k + 1), ∑ v' : (k : Fin 5) → Fin (n k + 1),
        (∏ k, normalizedMatrix (n k) (h k) (v k) (v' k)) *
          ∏ k, star (normalizedMatrix (n (k + t)) (h k) (v (k + t)) (v' (k + t))) := by
  simp_rw [su2Character_mul_inv]
  rw [prod_sum_univ]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [prod_sum_univ]
  refine Finset.sum_congr rfl fun v' _ => ?_
  exact Finset.prod_mul_distrib.trans (congrArg
    (fun z : ℂ => (∏ k, normalizedMatrix (n k) (h k) (v k) (v' k)) * z)
    (prod_shift (fun k U => star (normalizedMatrix (n k) U (v k) (v' k))) h s t hst))

abbrev PentagonIndex (a b : Fin 5 → ℕ) :=
  (((k : Fin 5) → Fin (a k + 1)) × ((k : Fin 5) → Fin (a k + 1))) ×
    (((k : Fin 5) → Fin (b k + 1)) × ((k : Fin 5) → Fin (b k + 1)))

def pentagonFactor (a b : Fin 5 → ℕ) (x : PentagonIndex a b) (k : Fin 5) (U : SU2) : ℂ :=
  normalizedMatrix (a k) U (x.1.1 k) (x.1.2 k) * normalizedMatrix (b k) U (x.2.1 k) (x.2.2 k) *
    (star (normalizedMatrix (b (k + 4)) U (x.2.1 (k + 4)) (x.2.2 (k + 4))) *
      star (normalizedMatrix (a (k + 3)) U (x.1.1 (k + 3)) (x.1.2 (k + 3))))

theorem continuous_pentagonFactor (a b : Fin 5 → ℕ) (x : PentagonIndex a b) (k : Fin 5) :
    Continuous (pentagonFactor a b x k) := by
  unfold pentagonFactor
  exact ((continuous_entry _ _ _).mul (continuous_entry _ _ _)).mul
    ((continuous_entry _ _ _).star.mul (continuous_entry _ _ _).star)

theorem pentagon_integrand_eq_sum (a b : Fin 5 → ℕ) (h : Fin 5 → SU2) :
    ∏ k : Fin 5, (su2Character (a k) (h k * (h (k + 2))⁻¹) *
      su2Character (b k) (h k * (h (k + 1))⁻¹)) =
      ∑ x : PentagonIndex a b, ∏ k, pentagonFactor a b x k (h k) := by
  rw [Finset.prod_mul_distrib, prod_character a h 2 3 (by decide),
    prod_character b h 1 4 (by decide), Fintype.sum_prod_type]
  rw [← Fintype.sum_prod_type', Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Fintype.sum_prod_type', Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [pentagonFactor, Finset.prod_mul_distrib]
  ring

theorem pentagonIntegral_eq_sum_prod (a b : Fin 5 → ℕ) :
    pentagonIntegral a b =
      ∑ x : PentagonIndex a b, ∏ k, ∫ U, pentagonFactor a b x k U ∂su2Haar := by
  unfold pentagonIntegral
  simp_rw [pentagon_integrand_eq_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun x _ => ?_
    exact integral_fintype_prod_eq_prod (fun k => pentagonFactor a b x k)
  · intro x _
    exact Integrable.fintype_prod fun k =>
      integrable_of_continuous (continuous_pentagonFactor a b x k)

private lemma sum_square {V W : Type*} [Fintype V] [Fintype W] (P : V → W → ℂ) :
    ∑ x : (V × V) × (W × W), P x.1.1 x.2.1 * P x.1.2 x.2.2 = (∑ v, ∑ u, P v u) ^ 2 := by
  rw [sq, Finset.sum_mul_sum, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun v' _ => ?_
  rw [Finset.sum_mul_sum, Fintype.sum_prod_type]

theorem pentagonIntegral_eq_sum_ring
    (hvertex : ∀ (a b c d : ℕ) (i i' : Fin (a + 1)) (j j' : Fin (b + 1))
      (p p' : Fin (c + 1)) (q q' : Fin (d + 1)),
      ∫ U, normalizedMatrix a U i i' * normalizedMatrix b U j j' *
        (star (normalizedMatrix c U p p') * star (normalizedMatrix d U q q')) ∂su2Haar =
      ∑ l ∈ clebschGordanRange a b, ((l : ℂ) + 1)⁻¹ *
        (vertexPairing l a b c d i j p q * vertexPairing l a b c d i' j' p' q'))
    (a b : Fin 5 → ℕ) :
    pentagonIntegral a b =
      ∑ l ∈ Fintype.piFinset (fun k => clebschGordanRange (a k) (b k)),
        (∏ k, ((l k : ℂ) + 1)⁻¹) * ringContraction a b l ^ 2 := by
  rw [pentagonIntegral_eq_sum_prod]
  simp only [pentagonFactor, hvertex]
  simp_rw [Finset.prod_univ_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp_rw [Finset.prod_mul_distrib]
  rw [← Finset.mul_sum]
  congr 1
  exact sum_square fun (v : (k : Fin 5) → Fin (a k + 1)) (u : (k : Fin 5) → Fin (b k + 1)) =>
    ∏ k : Fin 5, vertexPairing (l k) (a k) (b k) (b (k + 4)) (a (k + 3))
      (v k) (u k) (u (k + 4)) (v (k + 3))

end PhysProof.Pregeometry
