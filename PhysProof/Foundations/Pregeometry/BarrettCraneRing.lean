import PhysProof.Foundations.Pregeometry.BarrettCraneTransfer
import PhysProof.Foundations.Pregeometry.BarrettCrane10j

/-! Pentagon contraction of four-valent vertices — A 15j symbol times an explicit sign and the five dimension factors, by transfer matrices around the ring. -/

noncomputable section
open scoped BigOperators
namespace PhysProof.Pregeometry
open PhysProof.SU2Irreps PhysProof.SU2Racah6j PhysProof.SU2Recoupling PhysProof.SU2Wigner6j

abbrev RingIndex (a l : ℕ) := Fin (a + 1) × Fin (l + 1)

def coupledKernel (N a l a' l' : ℕ) (f : ℕ → ℂ) :
    Matrix (RingIndex a l) (RingIndex a' l') ℂ := fun p q =>
  ∑ m ∈ Finset.range N, f m *
    ∑ s : Fin (m + 1), cgEntry a l m p.1 p.2 s * cgEntry a' l' m q.1 q.2 s

private lemma cg_orth (a l m m' : ℕ) (s : Fin (m + 1)) (s' : Fin (m' + 1))
    (h : triangleAdmissible a l m) :
    (∑ q : RingIndex a l, cgEntry a l m q.1 q.2 s * cgEntry a l m' q.1 q.2 s') =
      if m = m' ∧ s.val = s'.val then 1 else 0 := by
  rw [Fintype.sum_prod_type]
  exact cgEntry_orthogonality a l m m' s s' h

theorem coupledKernel_mul (N a l a' l' a'' l'' : ℕ) (f g : ℕ → ℂ)
    (hf : ∀ m, ¬ triangleAdmissible a' l' m → f m = 0) :
    coupledKernel N a l a' l' f * coupledKernel N a' l' a'' l'' g =
      coupledKernel N a l a'' l'' (fun m => f m * g m) := by
  ext p r
  rw [Matrix.mul_apply]
  unfold coupledKernel
  have h1 : ∀ q : RingIndex a' l',
      (∑ m ∈ Finset.range N, f m *
          ∑ s : Fin (m + 1), cgEntry a l m p.1 p.2 s * cgEntry a' l' m q.1 q.2 s) *
        (∑ m' ∈ Finset.range N, g m' *
          ∑ s' : Fin (m' + 1), cgEntry a' l' m' q.1 q.2 s' * cgEntry a'' l'' m' r.1 r.2 s') =
      ∑ m ∈ Finset.range N, ∑ m' ∈ Finset.range N, ∑ s : Fin (m + 1), ∑ s' : Fin (m' + 1),
        (f m * g m' * cgEntry a l m p.1 p.2 s * cgEntry a'' l'' m' r.1 r.2 s') *
          (cgEntry a' l' m q.1 q.2 s * cgEntry a' l' m' q.1 q.2 s') := by
    intro q
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m' _ => ?_
    rw [show ∀ x y z w : ℂ, x * y * (z * w) = (x * z) * (y * w) from fun _ _ _ _ => by ring,
      Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s' _ => by ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm => ?_
  by_cases ht : triangleAdmissible a' l' m
  · rw [Finset.sum_comm, Finset.sum_eq_single m]
    · rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_comm, Finset.sum_eq_single s]
      · rw [← Finset.mul_sum, cg_orth a' l' m m s s ht]
        simp only [and_self, ite_true]
        ring
      · intro s' _ hne
        rw [← Finset.mul_sum, cg_orth a' l' m m s s' ht]
        have : ¬ (s.val = s'.val) := fun h => hne (Fin.ext h.symm)
        simp [this]
      · intro h; exact (h (Finset.mem_univ s)).elim
    · intro m' _ hne
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero; intro s _
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero; intro s' _
      rw [← Finset.mul_sum, cg_orth a' l' m m' s s' ht]
      simp [hne.symm]
    · intro h; exact (h hm).elim
  · simp [hf m ht]

theorem coupledKernel_trace (N a l : ℕ) (f : ℕ → ℂ)
    (hf : ∀ m, ¬ triangleAdmissible a l m → f m = 0) :
    (coupledKernel N a l a l f).trace = ∑ m ∈ Finset.range N, f m * ((m : ℂ) + 1) := by
  change (∑ p : RingIndex a l, ∑ m ∈ Finset.range N, f m *
    ∑ s : Fin (m + 1), cgEntry a l m p.1 p.2 s * cgEntry a l m p.1 p.2 s) = _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases ht : triangleAdmissible a l m
  · rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    rw [Finset.sum_congr rfl fun s _ => cg_orth a l m m s s ht]
    simp
  · simp [hf m ht]

def transferWeight (a b c l l' m : ℕ) : ℂ :=
  (recouplingCoeff a b c m l l' : ℂ) * (-1 : ℂ) ^ triHalf l c m

theorem transferWeight_eq_zero {a b c l l' m : ℕ} (h : ¬ tetAdmissible a b l c m l') :
    transferWeight a b c l l' m = 0 := by
  unfold transferWeight
  rw [recouplingCoeff_eq_zero_of_not_tetAdmissible h]
  simp

theorem transferEntry_eq_coupledKernel (N a b c l l' : ℕ) (hN : l + c < N)
    (v : Fin (a + 1)) (M' : Fin (l' + 1)) (M : Fin (l + 1)) (w : Fin (c + 1)) :
    transferEntry a b c l l' v M' M w =
      coupledKernel N a l' c l (transferWeight a b c l l') (v, M') (w, M) := by
  rw [transferEntry_eq_sum]
  unfold coupledKernel transferWeight
  have hsub : clebschGordanRange l c ⊆ Finset.range N := by
    intro m hm
    have ht := (triangleAdmissible_iff_mem_clebschGordanRange l c m).mpr hm
    obtain ⟨h1, h2, h3, h4⟩ := ht
    rw [Finset.mem_range]
    unfold SpinLabel at *
    omega
  have hterm : ∀ m : ℕ, (∑ s : Fin (m + 1), (recouplingCoeff a b c m l l' : ℂ) *
        cgEntry a l' m v M' s * cgEntry l c m M w s) =
      (recouplingCoeff a b c m l l' : ℂ) * (-1 : ℂ) ^ triHalf l c m *
        ∑ s : Fin (m + 1), cgEntry a l' m v M' s * cgEntry c l m w M s := by
    intro m
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [cgEntry_swap l c m M w s]
    ring
  rw [← Finset.sum_subset hsub]
  · exact Finset.sum_congr rfl fun m _ => hterm m
  · intro m _ hnot
    have ht : ¬ triangleAdmissible l c m := fun h =>
      hnot ((triangleAdmissible_iff_mem_clebschGordanRange l c m).mp h)
    rw [← hterm m]
    simp [cgEntry_of_not_admissible ht]

private lemma ring_neg_one_pow {a b : ℕ} (h : a % 2 = b % 2) : (-1 : ℂ) ^ a = (-1 : ℂ) ^ b := by
  rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2, h]
  simp [pow_add, pow_mul]

theorem transferWeight_eq_wigner6j (a b c l l' m : ℕ) :
    transferWeight a b c l l' m =
      (-1 : ℂ) ^ ((a + b + l) / 2 + c) *
        ((Real.sqrt ((l : ℝ) + 1) * Real.sqrt ((l' : ℝ) + 1) : ℝ) : ℂ) *
        ((wigner6j a l b c l' m : ℝ) : ℂ) := by
  by_cases h : tetAdmissible a b l c m l'
  · unfold transferWeight
    rw [recouplingCoeff_eq_wigner6j, wigner6j_swap23 a b l c m l',
      Real.sqrt_mul (by positivity)]
    have hs : (-1 : ℂ) ^ ((a + b + l) / 2 + c) =
        (-1 : ℂ) ^ ((a + b + c + m) / 2) * (-1 : ℂ) ^ triHalf l c m := by
      rw [← pow_add]
      apply ring_neg_one_pow
      obtain ⟨⟨x1, x2, x3, x4⟩, ⟨y1, y2, y3, y4⟩, ⟨z1, z2, z3, z4⟩, ⟨w1, w2, w3, w4⟩⟩ := h
      unfold triHalf SpinLabel at *
      omega
    rw [hs]
    push_cast
    ring
  · rw [transferWeight_eq_zero h, wigner6j_swap23 a b l c m l',
      wigner6j_eq_zero_of_not_tetAdmissible h]
    simp

private def mk5 {n : Fin 5 → ℕ} (x0 : Fin (n 0 + 1)) (x1 : Fin (n 1 + 1)) (x2 : Fin (n 2 + 1))
    (x3 : Fin (n 3 + 1)) (x4 : Fin (n 4 + 1)) : (k : Fin 5) → Fin (n k + 1)
  | 0 => x0
  | 1 => x1
  | 2 => x2
  | 3 => x3
  | 4 => x4

private def ringEquiv (a l : Fin 5 → ℕ) :
    ((k : Fin 5) → Fin (a k + 1)) × ((k : Fin 5) → Fin (l k + 1)) ≃
      RingIndex (a 4) (l 0) × RingIndex (a 3) (l 4) × RingIndex (a 2) (l 3) ×
        RingIndex (a 1) (l 2) × RingIndex (a 0) (l 1) where
  toFun x := ((x.1 4, x.2 0), (x.1 3, x.2 4), (x.1 2, x.2 3), (x.1 1, x.2 2), (x.1 0, x.2 1))
  invFun p := (mk5 p.2.2.2.2.1 p.2.2.2.1.1 p.2.2.1.1 p.2.1.1 p.1.1,
    mk5 p.1.2 p.2.2.2.2.2 p.2.2.2.1.2 p.2.2.1.2 p.2.1.2)
  left_inv x := by
    apply Prod.ext <;> funext k <;> fin_cases k <;> rfl
  right_inv p := rfl

theorem ringContraction_eq_sum_transfer (a b l : Fin 5 → ℕ) :
    ringContraction a b l =
      ∑ v : (k : Fin 5) → Fin (a k + 1), ∑ M : (k : Fin 5) → Fin (l k + 1),
        ∏ k : Fin 5, transferEntry (a k) (b k) (a (k + 4)) (l k) (l (k + 1))
          (v k) (M (k + 1)) (M k) (v (k + 4)) := by
  unfold ringContraction vertexPairing
  refine Finset.sum_congr rfl fun v _ => ?_
  have h1 : ∀ u : (k : Fin 5) → Fin (b k + 1),
      (∏ k : Fin 5, ∑ x : Fin (l k + 1), cgEntry (a k) (b k) (l k) (v k) (u k) x *
        cgEntry (b (k + 4)) (a (k + 3)) (l k) (u (k + 4)) (v (k + 3)) x) =
      ∑ M : (k : Fin 5) → Fin (l k + 1), ∏ k : Fin 5,
        cgEntry (a k) (b k) (l k) (v k) (u k) (M k) *
          cgEntry (b k) (a (k + 4)) (l (k + 1)) (u k) (v (k + 4)) (M (k + 1)) := by
    intro u
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun M _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    congr 1
    rw [Fin.prod_univ_five, Fin.prod_univ_five]
    change cgEntry (b 4) (a 3) (l 0) (u 4) (v 3) (M 0) *
        cgEntry (b 0) (a 4) (l 1) (u 0) (v 4) (M 1) *
        cgEntry (b 1) (a 0) (l 2) (u 1) (v 0) (M 2) *
        cgEntry (b 2) (a 1) (l 3) (u 2) (v 1) (M 3) *
        cgEntry (b 3) (a 2) (l 4) (u 3) (v 2) (M 4) =
      cgEntry (b 0) (a 4) (l 1) (u 0) (v 4) (M 1) *
        cgEntry (b 1) (a 0) (l 2) (u 1) (v 0) (M 2) *
        cgEntry (b 2) (a 1) (l 3) (u 2) (v 1) (M 3) *
        cgEntry (b 3) (a 2) (l 4) (u 3) (v 2) (M 4) *
        cgEntry (b 4) (a 3) (l 0) (u 4) (v 3) (M 0)
    ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun M _ => ?_
  unfold transferEntry
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

theorem ringContraction_eq_trace (a b l : Fin 5 → ℕ) (N : ℕ)
    (hN : ∀ k, l k + a (k + 4) < N) :
    ringContraction a b l =
      ∑ m ∈ Finset.range N, (∏ k : Fin 5,
        transferWeight (a k) (b k) (a (k + 4)) (l k) (l (k + 1)) m) * ((m : ℂ) + 1) := by
  have w4 : ∀ m, ¬ triangleAdmissible (a 3) (l 4) m →
      transferWeight (a 4) (b 4) (a 3) (l 4) (l 0) m = 0 := fun m h =>
    transferWeight_eq_zero fun t => h (triangleAdmissible_perm23 t.2.2.2)
  have w4' : ∀ m, ¬ triangleAdmissible (a 4) (l 0) m →
      transferWeight (a 4) (b 4) (a 3) (l 4) (l 0) m = 0 := fun m h =>
    transferWeight_eq_zero fun t => h (triangleAdmissible_perm23 t.2.1)
  have w3 : ∀ m, ¬ triangleAdmissible (a 2) (l 3) m →
      transferWeight (a 3) (b 3) (a 2) (l 3) (l 4) m = 0 := fun m h =>
    transferWeight_eq_zero fun t => h (triangleAdmissible_perm23 t.2.2.2)
  have w2 : ∀ m, ¬ triangleAdmissible (a 1) (l 2) m →
      transferWeight (a 2) (b 2) (a 1) (l 2) (l 3) m = 0 := fun m h =>
    transferWeight_eq_zero fun t => h (triangleAdmissible_perm23 t.2.2.2)
  have w1 : ∀ m, ¬ triangleAdmissible (a 0) (l 1) m →
      transferWeight (a 1) (b 1) (a 0) (l 1) (l 2) m = 0 := fun m h =>
    transferWeight_eq_zero fun t => h (triangleAdmissible_perm23 t.2.2.2)
  have hprod : (coupledKernel N (a 4) (l 0) (a 3) (l 4)
        (transferWeight (a 4) (b 4) (a 3) (l 4) (l 0)) *
      (coupledKernel N (a 3) (l 4) (a 2) (l 3) (transferWeight (a 3) (b 3) (a 2) (l 3) (l 4)) *
      (coupledKernel N (a 2) (l 3) (a 1) (l 2) (transferWeight (a 2) (b 2) (a 1) (l 2) (l 3)) *
      (coupledKernel N (a 1) (l 2) (a 0) (l 1) (transferWeight (a 1) (b 1) (a 0) (l 1) (l 2)) *
      coupledKernel N (a 0) (l 1) (a 4) (l 0)
        (transferWeight (a 0) (b 0) (a 4) (l 0) (l 1)))))).trace =
      ∑ m ∈ Finset.range N, (∏ k : Fin 5,
        transferWeight (a k) (b k) (a (k + 4)) (l k) (l (k + 1)) m) * ((m : ℂ) + 1) := by
    rw [coupledKernel_mul N _ _ _ _ _ _ _ _ w1, coupledKernel_mul N _ _ _ _ _ _ _ _ w2,
      coupledKernel_mul N _ _ _ _ _ _ _ _ w3, coupledKernel_mul N _ _ _ _ _ _ _ _ w4,
      coupledKernel_trace N _ _ _ (fun m h => by rw [w4' m h, zero_mul])]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    rw [Fin.prod_univ_five]
    change _ = transferWeight (a 0) (b 0) (a 4) (l 0) (l 1) m *
      transferWeight (a 1) (b 1) (a 0) (l 1) (l 2) m *
      transferWeight (a 2) (b 2) (a 1) (l 2) (l 3) m *
      transferWeight (a 3) (b 3) (a 2) (l 3) (l 4) m *
      transferWeight (a 4) (b 4) (a 3) (l 4) (l 0) m
    ring
  rw [← hprod, ringContraction_eq_sum_transfer, ← Fintype.sum_prod_type']
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
  simp_rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (ringEquiv a l) _ _ fun x => ?_
  rw [Fin.prod_univ_five]
  change transferEntry (a 0) (b 0) (a 4) (l 0) (l 1) (x.1 0) (x.2 1) (x.2 0) (x.1 4) *
      transferEntry (a 1) (b 1) (a 0) (l 1) (l 2) (x.1 1) (x.2 2) (x.2 1) (x.1 0) *
      transferEntry (a 2) (b 2) (a 1) (l 2) (l 3) (x.1 2) (x.2 3) (x.2 2) (x.1 1) *
      transferEntry (a 3) (b 3) (a 2) (l 3) (l 4) (x.1 3) (x.2 4) (x.2 3) (x.1 2) *
      transferEntry (a 4) (b 4) (a 3) (l 4) (l 0) (x.1 4) (x.2 0) (x.2 4) (x.1 3) =
    coupledKernel N (a 4) (l 0) (a 3) (l 4) (transferWeight (a 4) (b 4) (a 3) (l 4) (l 0))
        (x.1 4, x.2 0) (x.1 3, x.2 4) *
      (coupledKernel N (a 3) (l 4) (a 2) (l 3) (transferWeight (a 3) (b 3) (a 2) (l 3) (l 4))
        (x.1 3, x.2 4) (x.1 2, x.2 3) *
      (coupledKernel N (a 2) (l 3) (a 1) (l 2) (transferWeight (a 2) (b 2) (a 1) (l 2) (l 3))
        (x.1 2, x.2 3) (x.1 1, x.2 2) *
      (coupledKernel N (a 1) (l 2) (a 0) (l 1) (transferWeight (a 1) (b 1) (a 0) (l 1) (l 2))
        (x.1 1, x.2 2) (x.1 0, x.2 1) *
      coupledKernel N (a 0) (l 1) (a 4) (l 0) (transferWeight (a 0) (b 0) (a 4) (l 0) (l 1))
        (x.1 0, x.2 1) (x.1 4, x.2 0))))
  rw [transferEntry_eq_coupledKernel N _ _ _ _ _ (show l 0 + a 4 < N from hN 0),
    transferEntry_eq_coupledKernel N _ _ _ _ _ (show l 1 + a 0 < N from hN 1),
    transferEntry_eq_coupledKernel N _ _ _ _ _ (show l 2 + a 1 < N from hN 2),
    transferEntry_eq_coupledKernel N _ _ _ _ _ (show l 3 + a 2 < N from hN 3),
    transferEntry_eq_coupledKernel N _ _ _ _ _ (show l 4 + a 3 < N from hN 4)]
  ring

def ringSign (J : Simplex4Spins) (l : Fin 5 → SpinLabel) : ℂ :=
  ∏ k : Fin 5, (-1 : ℂ) ^ ((J.spin k (k + 2) + J.spin k (k + 1) + l k) / 2 +
    J.spin (k + 4) (k + 4 + 2))

theorem ringSign_sq (J : Simplex4Spins) (l : Fin 5 → SpinLabel) : ringSign J l ^ 2 = 1 := by
  unfold ringSign
  rw [← Finset.prod_pow]
  refine Finset.prod_eq_one fun k _ => ?_
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

theorem ringContraction_eq (J : Simplex4Spins) (l : Fin 5 → SpinLabel) :
    ringContraction (fun k => J.spin k (k + 2)) (fun k => J.spin k (k + 1)) l =
      ringSign J l * (∏ k : Fin 5, ((l k : ℂ) + 1)) * ((su2_15j J l : ℝ) : ℂ) := by
  let a : Fin 5 → ℕ := fun k => J.spin k (k + 2)
  let N : ℕ := (∑ k, l k) + (∑ k, a k) + 1
  have hN : ∀ k, l k + a (k + 4) < N := by
    intro k
    have h1 : l k ≤ ∑ k, l k := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    have h2 : a (k + 4) ≤ ∑ k, a k :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ (k + 4))
    exact Nat.lt_succ_of_le (Nat.add_le_add h1 h2)
  have h15 : su2_15j J l = ∑ m ∈ Finset.range N, ((m : ℝ) + 1) *
      ∏ k : Fin 5, wigner6j (J.spin k (k + 2)) (l k) (J.spin k (k + 1))
        (J.spin (k - 1) (k + 1)) (l (k + 1)) m := by
    unfold su2_15j
    apply Finset.sum_subset
    · intro m hm
      have ht := (triangleAdmissible_iff_mem_clebschGordanRange (l 0) (J.spin 4 1) m).mpr hm
      have hb : l 0 + J.spin 4 1 < N := hN 0
      obtain ⟨h1, h2, h3, h4⟩ := ht
      rw [Finset.mem_range]
      refine lt_of_le_of_lt ?_ hb
      unfold SpinLabel at *
      omega
    · intro m _ hnot
      have hz : wigner6j (J.spin 0 2) (l 0) (J.spin 0 1) (J.spin 4 1) (l 1) m = 0 :=
        wigner6j_eq_zero_of_not_tetAdmissible fun t =>
          hnot ((triangleAdmissible_iff_mem_clebschGordanRange (l 0) (J.spin 4 1) m).mp
            (triangleAdmissible_perm12 t.2.2.1))
      rw [Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 5)) hz, mul_zero]
  have hsq : ∀ n : ℕ, ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) * ((Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) =
      (n : ℂ) + 1 := by
    intro n
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast
    rfl
  rw [ringContraction_eq_trace _ _ l N hN, h15]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp_rw [transferWeight_eq_wigner6j]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have hroot : (∏ k : Fin 5,
      ((Real.sqrt ((l k : ℝ) + 1) * Real.sqrt ((l (k + 1) : ℝ) + 1) : ℝ) : ℂ)) =
      ∏ k : Fin 5, ((l k : ℂ) + 1) := by
    rw [Fin.prod_univ_five, Fin.prod_univ_five, ← hsq (l 0), ← hsq (l 1), ← hsq (l 2),
      ← hsq (l 3), ← hsq (l 4)]
    push_cast
    change (_ * ((Real.sqrt ((l 1 : ℝ) + 1) : ℝ) : ℂ)) *
      (_ * ((Real.sqrt ((l 2 : ℝ) + 1) : ℝ) : ℂ)) * (_ * ((Real.sqrt ((l 3 : ℝ) + 1) : ℝ) : ℂ)) *
      (_ * ((Real.sqrt ((l 4 : ℝ) + 1) : ℝ) : ℂ)) *
      (_ * ((Real.sqrt ((l 0 : ℝ) + 1) : ℝ) : ℂ)) = _
    ring
  have hw : (∏ k : Fin 5, ((wigner6j (J.spin k (k + 2)) (l k) (J.spin k (k + 1))
        (J.spin (k + 4) (k + 4 + 2)) (l (k + 1)) m : ℝ) : ℂ)) =
      ∏ k : Fin 5, ((wigner6j (J.spin k (k + 2)) (l k) (J.spin k (k + 1))
        (J.spin (k - 1) (k + 1)) (l (k + 1)) m : ℝ) : ℂ) := by
    rw [Fin.prod_univ_five, Fin.prod_univ_five]
    rfl
  rw [hroot, hw]
  unfold ringSign
  ring

theorem ringContraction_sq (J : Simplex4Spins) (l : Fin 5 → SpinLabel) :
    ringContraction (fun k => J.spin k (k + 2)) (fun k => J.spin k (k + 1)) l ^ 2 =
      (∏ k : Fin 5, ((l k : ℂ) + 1)) ^ 2 * ((su2_15j J l : ℝ) : ℂ) ^ 2 := by
  rw [ringContraction_eq, mul_pow, mul_pow, ringSign_sq, one_mul]

end PhysProof.Pregeometry
