import PhysProof.Foundations.Pregeometry.BarrettCraneVertex
import PhysProof.Foundations.Pregeometry.BarrettCraneRecoupling

/-! Transfer step of the 10j pentagon — Spin coupling diagonalises it, with recoupling coefficients. -/

noncomputable section
open scoped BigOperators
namespace PhysProof.Pregeometry
open PhysProof.SU2Irreps PhysProof.SU2Recoupling

def transferEntry (a b c l l' : ℕ) (v : Fin (a + 1)) (M' : Fin (l' + 1))
    (M : Fin (l + 1)) (w : Fin (c + 1)) : ℂ :=
  ∑ u : Fin (b + 1), cgEntry a b l v u M * cgEntry b c l' u w M'

theorem transferEntry_apply_cg (a b c l l' m : ℕ) (v : Fin (a + 1)) (M' : Fin (l' + 1))
    (s : Fin (m + 1)) :
    ∑ M : Fin (l + 1), ∑ w : Fin (c + 1),
        transferEntry a b c l l' v M' M w * cgEntry l c m M w s =
      (recouplingCoeff a b c m l l' : ℂ) * cgEntry a l' m v M' s := by
  by_cases h : triangleAdmissible b c l'
  · have h1 : ∑ M : Fin (l + 1), ∑ w : Fin (c + 1),
          transferEntry a b c l l' v M' M w * cgEntry l c m M w s =
        ∑ u : Fin (b + 1), ∑ w : Fin (c + 1),
          cgEntry b c l' u w M' * leftTriple a b c l m v u w s := by
      unfold transferEntry leftTriple
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun M _ => ?_
      ring
    have h2 : ∑ u : Fin (b + 1), ∑ w : Fin (c + 1),
          cgEntry b c l' u w M' * leftTriple a b c l m v u w s =
        ∑ n ∈ clebschGordanRange b c, ∑ N : Fin (n + 1),
          (recouplingCoeff a b c m l n : ℂ) * cgEntry a n m v N s *
            ∑ u : Fin (b + 1), ∑ w : Fin (c + 1),
              cgEntry b c l' u w M' * cgEntry b c n u w N := by
      simp_rw [leftTriple_eq_sum_rightTriple, rightTriple, Finset.mul_sum]
      calc _ = ∑ u : Fin (b + 1), ∑ n ∈ clebschGordanRange b c, ∑ w : Fin (c + 1),
              ∑ N : Fin (n + 1), cgEntry b c l' u w M' * ((recouplingCoeff a b c m l n : ℂ) *
                (cgEntry b c n u w N * cgEntry a n m v N s)) :=
            Finset.sum_congr rfl fun u _ => Finset.sum_comm
        _ = ∑ n ∈ clebschGordanRange b c, ∑ u : Fin (b + 1), ∑ w : Fin (c + 1),
              ∑ N : Fin (n + 1), cgEntry b c l' u w M' * ((recouplingCoeff a b c m l n : ℂ) *
                (cgEntry b c n u w N * cgEntry a n m v N s)) := Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun n _ => ?_
            calc _ = ∑ u : Fin (b + 1), ∑ N : Fin (n + 1), ∑ w : Fin (c + 1),
                    cgEntry b c l' u w M' * ((recouplingCoeff a b c m l n : ℂ) *
                      (cgEntry b c n u w N * cgEntry a n m v N s)) :=
                  Finset.sum_congr rfl fun u _ => Finset.sum_comm
              _ = ∑ N : Fin (n + 1), ∑ u : Fin (b + 1), ∑ w : Fin (c + 1),
                    cgEntry b c l' u w M' * ((recouplingCoeff a b c m l n : ℂ) *
                      (cgEntry b c n u w N * cgEntry a n m v N s)) := Finset.sum_comm
              _ = _ := by
                  refine Finset.sum_congr rfl fun N _ => Finset.sum_congr rfl fun u _ =>
                    Finset.sum_congr rfl fun w _ => ?_
                  ring
    rw [h1, h2]
    simp_rw [cgEntry_orthogonality b c l' _ M' _ h]
    rw [Finset.sum_eq_single l']
    · rw [Finset.sum_eq_single M']
      · simp
      · intro N _ hN
        have : ¬ (l' = l' ∧ M'.val = N.val) := fun hc => hN (Fin.ext hc.2.symm)
        rw [ite_eq_right this, mul_zero]
      · intro hc
        exact (hc (Finset.mem_univ _)).elim
    · intro n _ hn
      refine Finset.sum_eq_zero fun N _ => ?_
      rw [ite_eq_right (fun hc => hn hc.1.symm), mul_zero]
    · intro hc
      exact (hc ((triangleAdmissible_iff_mem_clebschGordanRange b c l').mp h)).elim
  · have hR : recouplingCoeff a b c m l l' = 0 :=
      recouplingCoeff_eq_zero_of_not_tetAdmissible fun ht =>
        h (triangleAdmissible_perm12 ht.2.2.1)
    simp [transferEntry, cgEntry_of_not_admissible h, hR]

theorem transferEntry_eq_sum (a b c l l' : ℕ) (v : Fin (a + 1)) (M' : Fin (l' + 1))
    (M : Fin (l + 1)) (w : Fin (c + 1)) :
    transferEntry a b c l l' v M' M w =
      ∑ m ∈ clebschGordanRange l c, ∑ s : Fin (m + 1),
        (recouplingCoeff a b c m l l' : ℂ) * cgEntry a l' m v M' s * cgEntry l c m M w s := by
  simp_rw [← transferEntry_apply_cg, Finset.sum_mul]
  symm
  calc _ = ∑ m ∈ clebschGordanRange l c, ∑ M₀ : Fin (l + 1), ∑ w₀ : Fin (c + 1),
          ∑ s : Fin (m + 1), transferEntry a b c l l' v M' M₀ w₀ *
            (cgEntry l c m M₀ w₀ s * cgEntry l c m M w s) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun M₀ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w₀ _ => Finset.sum_congr rfl fun s _ => ?_
        ring
    _ = ∑ M₀ : Fin (l + 1), ∑ w₀ : Fin (c + 1), ∑ m ∈ clebschGordanRange l c,
          ∑ s : Fin (m + 1), transferEntry a b c l l' v M' M₀ w₀ *
            (cgEntry l c m M₀ w₀ s * cgEntry l c m M w s) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun M₀ _ => Finset.sum_comm
    _ = ∑ M₀ : Fin (l + 1), ∑ w₀ : Fin (c + 1), transferEntry a b c l l' v M' M₀ w₀ *
          (if M₀ = M ∧ w₀ = w then 1 else 0) := by
        refine Finset.sum_congr rfl fun M₀ _ => Finset.sum_congr rfl fun w₀ _ => ?_
        rw [← cgEntry_completeness l c M₀ M w₀ w]
        simp_rw [Finset.mul_sum]
    _ = _ := by
        rw [Finset.sum_eq_single M, Finset.sum_eq_single w]
        · simp
        · intro w₀ _ hw
          simp [hw]
        · simp
        · intro M₀ _ hM
          simp [hM]
        · simp

end PhysProof.Pregeometry
