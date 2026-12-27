import PhysProof.Linter
import PhysProof.Physics.QFT.Axioms.MinkowskiLightRay
import PhysProof.Foundations.Pregeometry.ChronologyDeterminesTopologyMinkowski
import PhysProof.Util.AssertPureKernel
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Util.AssertNoSorry

/-! Chronology of Four-Dimensional Minkowski Space — The Lorentzian chronological order on four coordinates is strongly causal, so each of its automorphisms, also between open regions, is a homeomorphism. -/

namespace PhysProof.Chronology

open Topology Set TopologicalSpace LCQFT

def splitTime : (Fin 4 → ℝ) ≃ₜ ℝ × EuclideanSpace ℝ (Fin 3) where
  toFun x := (x 0, WithLp.toLp 2 ![x 1, x 2, x 3])
  invFun p := ![p.1, p.2 0, p.2 1, p.2 2]
  left_inv x := by
    funext i
    fin_cases i <;> rfl
  right_inv p := by
    refine Prod.ext rfl ?_
    ext i
    fin_cases i <;> rfl
  continuous_toFun := by
    refine (continuous_apply 0).prodMk ((PiLp.continuous_toLp 2 _).comp ?_)
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_apply 1
    · exact continuous_apply 2
    · exact continuous_apply 3
  continuous_invFun := by
    have h : ∀ j : Fin 3, Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 3) => p.2 j := fun j =>
      (continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_fst
    · exact h 0
    · exact h 1
    · exact h 2

theorem chronological_iff_flatChron (x y : Fin 4 → ℝ) :
    MinkowskiChronological x y ↔ flatChron (splitTime x) (splitTime y) := by
  have h1 : ‖(splitTime y).2 - (splitTime x).2‖ =
      Real.sqrt ((y 1 - x 1) ^ 2 + (y 2 - x 2) ^ 2 + (y 3 - x 3) ^ 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    rfl
  have h2 : (splitTime y).1 - (splitTime x).1 = y 0 - x 0 := rfl
  unfold flatChron MinkowskiChronological
  rw [h1, h2, lorentzInner_apply]
  simp only [Pi.sub_apply]
  constructor
  · rintro ⟨h0, h⟩
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith
  · intro h
    have h0 : 0 < y 0 - x 0 := (Real.sqrt_nonneg _).trans_lt h
    rw [Real.sqrt_lt' h0] at h
    exact ⟨by linarith, by nlinarith⟩

theorem IsChronology.comap_homeomorph {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {R : M → M → Prop} {S : N → N → Prop} (hS : IsChronology S) (e : M ≃ₜ N)
    (he : ∀ a b, R a b ↔ S (e a) (e b)) : IsChronology R := by
  have hf : ∀ p, future R p = e ⁻¹' future S (e p) := fun p => Set.ext fun x => he p x
  have hp : ∀ p, past R p = e ⁻¹' past S (e p) := fun p => Set.ext fun x => he x p
  refine ⟨fun h1 h2 => (he _ _).2 (hS.trans ((he _ _).1 h1) ((he _ _).1 h2)),
    fun p => ?_, fun p => ?_, fun p => ?_, fun p => ?_⟩
  · rw [hf]; exact (hS.isOpen_future _).preimage e.continuous
  · rw [hp]; exact (hS.isOpen_past _).preimage e.continuous
  · rw [hf, ← e.preimage_closure]; exact hS.mem_closure_future _
  · rw [hp, ← e.preimage_closure]; exact hS.mem_closure_past _

theorem minkowskiChronological_isChronology :
    IsChronology (M := Fin 4 → ℝ) MinkowskiChronological :=
  flatChron_isChronology.comap_homeomorph splitTime chronological_iff_flatChron

theorem minkowskiChronological_stronglyCausal :
    StronglyCausal (M := Fin 4 → ℝ) MinkowskiChronological :=
  (stronglyCausal_iff_of_homeomorph splitTime chronological_iff_flatChron).2
    flatChron_stronglyCausal

theorem isHomeomorph_of_chronology_iso_minkowski_open {O P : Set (Fin 4 → ℝ)} (hO : IsOpen O)
    (hP : IsOpen P) {f : O → P} (hb : Function.Bijective f)
    (hf : ∀ a b : O, MinkowskiChronological a.1 b.1 ↔ MinkowskiChronological (f a).1 (f b).1) :
    IsHomeomorph f :=
  isHomeomorph_of_bijective_of_chronology (minkowskiChronological_isChronology.restrict hO)
    (minkowskiChronological_isChronology.restrict hP)
    (minkowskiChronological_stronglyCausal.restrict hO)
    (minkowskiChronological_stronglyCausal.restrict hP) hb hf

end PhysProof.Chronology

namespace PhysProof.Chronology
assert_no_sorry isHomeomorph_of_chronology_iso_minkowski_open
assert_pure_kernel minkowskiChronological_isChronology
assert_pure_kernel minkowskiChronological_stronglyCausal
assert_pure_kernel isHomeomorph_of_chronology_iso_minkowski_open
end PhysProof.Chronology
