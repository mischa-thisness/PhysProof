import PhysProof.Physics.QFT.Axioms.OsterwalderSchrader
import PhysProof.Util.AssertPureKernel

/-! `OSTheory` has exactly one inhabitant — Formalizes `antiDeriv`, `antiDeriv_step`, `hasMassGap_iff`, `exists_hasMassGap_iff`. -/

namespace PhysProof.OSTheoryCollapse

open PhysProof

noncomputable def antiDeriv (G : ℤ → ℝ) (m : ℤ) : ℝ :=
  (∑ j ∈ Finset.range m.toNat, G ((j : ℤ) + 1)) -
    ∑ j ∈ Finset.range (-m).toNat, G (-(j : ℤ))

theorem antiDeriv_step (G : ℤ → ℝ) (m : ℤ) :
    antiDeriv G m - antiDeriv G (m - 1) = G m := by
  unfold antiDeriv
  rcases le_or_gt 1 m with h | h
  · obtain ⟨N, rfl⟩ : ∃ N : ℕ, m = (N : ℤ) + 1 := ⟨(m - 1).toNat, by omega⟩
    have h1 : ((N : ℤ) + 1).toNat = N + 1 := by omega
    have h2 : ((N : ℤ) + 1 - 1).toNat = N := by omega
    have h3 : (-((N : ℤ) + 1)).toNat = 0 := by omega
    have h4 : (-((N : ℤ) + 1 - 1)).toNat = 0 := by omega
    rw [h1, h2, h3, h4, Finset.sum_range_succ]
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero]
    ring
  · obtain ⟨N, rfl⟩ : ∃ N : ℕ, m = -(N : ℤ) := ⟨(-m).toNat, by omega⟩
    have h1 : (-(N : ℤ)).toNat = 0 := by omega
    have h2 : (-(N : ℤ) - 1).toNat = 0 := by omega
    have h3 : (-(-(N : ℤ))).toNat = N := by omega
    have h4 : (-(-(N : ℤ) - 1)).toNat = N + 1 := by omega
    rw [h1, h2, h3, h4, Finset.sum_range_succ]
    simp only [Finset.range_zero, Finset.sum_empty, zero_sub]
    ring

theorem linear_invariant_zero {X : Type*} (S : (X → ℝ) → ℝ)
    (hlin : ∀ (a b : ℝ) (f g : X → ℝ), S (a • f + b • g) = a * S f + b * S g)
    (σ : X → X) (hinv : ∀ f : X → ℝ, S (fun x => f (σ x)) = S f)
    (k : X → ℤ) (hk : ∀ x, k (σ x) = k x - 1)
    (base : X → X) (hbase : ∀ x, base (σ x) = base x)
    (shift : X → ℤ → X) (hrecon : ∀ x, shift (base x) (k x) = x)
    (g : X → ℝ) : S g = 0 := by
  let F : X → ℝ := fun x => antiDeriv (fun j => g (shift (base x) j)) (k x)
  have hg : g = (1 : ℝ) • F + (-1 : ℝ) • (fun x => F (σ x)) := by
    funext x
    have hstep := antiDeriv_step (fun j => g (shift (base x) j)) (k x)
    rw [hrecon] at hstep
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, F, hk, hbase]
    linarith
  have h := hlin 1 (-1) F (fun x => F (σ x))
  rw [← hg, hinv] at h
  linarith

def cPat (n : ℕ) : Fin (4 * n) → ℝ := fun i => if (i : ℕ) % 4 = 0 then 1 else 0

noncomputable def aVec : EuclideanSpace4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm (fun j => if j = 0 then 1 else 0)

noncomputable def shiftVec (n : ℕ) (x : EuclideanSpace ℝ (Fin (4 * n))) (m : ℤ) :
    EuclideanSpace ℝ (Fin (4 * n)) :=
  (WithLp.equiv 2 (Fin (4 * n) → ℝ)).symm
    (fun i => WithLp.equiv 2 (Fin (4 * n) → ℝ) x i + (m : ℝ) * cPat n i)

theorem shiftVec_coord (n : ℕ) (x : EuclideanSpace ℝ (Fin (4 * n))) (m : ℤ)
    (i : Fin (4 * n)) :
    WithLp.equiv 2 (Fin (4 * n) → ℝ) (shiftVec n x m) i =
      WithLp.equiv 2 (Fin (4 * n) → ℝ) x i + (m : ℝ) * cPat n i := by
  unfold shiftVec
  rw [Equiv.apply_symm_apply]

theorem transl_coord (n : ℕ) (x : EuclideanSpace ℝ (Fin (4 * n))) (i : Fin (4 * n)) :
    (∑ j : Fin 4, (1 : Matrix (Fin 4) (Fin 4) ℝ) j ⟨(i : ℕ) % 4, by omega⟩ *
        (WithLp.equiv 2 (∀ _ : Fin (4 * n), ℝ) x ⟨(i : ℕ) / 4 * 4 + j, by omega⟩ -
          WithLp.equiv 2 (∀ _ : Fin 4, ℝ) aVec j)) =
      WithLp.equiv 2 (Fin (4 * n) → ℝ) x i + ((-1 : ℤ) : ℝ) * cPat n i := by
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  have hidx : (⟨(i : ℕ) / 4 * 4 + (i : ℕ) % 4, by omega⟩ : Fin (4 * n)) = i := by
    ext; exact Nat.div_add_mod' (i : ℕ) 4
  simp only [hidx]
  unfold aVec cPat
  rw [Equiv.apply_symm_apply]
  by_cases h0 : (i : ℕ) % 4 = 0
  · have : (⟨(i : ℕ) % 4, by omega⟩ : Fin 4) = 0 := by ext; exact h0
    rw [if_pos this, if_pos h0]; push_cast; ring
  · have : (⟨(i : ℕ) % 4, by omega⟩ : Fin 4) ≠ 0 := by
      intro h; apply h0; exact congrArg Fin.val h
    rw [if_neg this, if_neg h0]; push_cast; ring

theorem transl_eq (n : ℕ) (f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ) :
    euclideanTransformTestFn n 1 aVec f = fun x => f (shiftVec n x (-1)) := by
  funext x
  unfold euclideanTransformTestFn
  change f _ = f _
  congr 1
  unfold shiftVec
  congr 1
  funext i
  exact transl_coord n x i

theorem OSTheory_schwinger_eq_zero (os : OSTheory) (n : ℕ) (hn : 0 < n)
    (g : EuclideanSpace ℝ (Fin (4 * n)) → ℝ) : os.schwingerFn n g = 0 := by
  let i0 : Fin (4 * n) := ⟨0, by omega⟩
  have hc0 : cPat n i0 = 1 := by simp [cPat, i0]
  let k : EuclideanSpace ℝ (Fin (4 * n)) → ℤ :=
    fun x => ⌊WithLp.equiv 2 (Fin (4 * n) → ℝ) x i0⌋
  have hk : ∀ x, k (shiftVec n x (-1)) = k x - 1 := by
    intro x
    simp only [k]
    rw [shiftVec_coord, hc0]
    have : WithLp.equiv 2 (Fin (4 * n) → ℝ) x i0 + ((-1 : ℤ) : ℝ) * 1 =
        WithLp.equiv 2 (Fin (4 * n) → ℝ) x i0 - 1 := by push_cast; ring
    rw [this, Int.floor_sub_one]
  have hbase : ∀ x, shiftVec n (shiftVec n x (-1)) (-(k (shiftVec n x (-1)))) =
      shiftVec n x (-(k x)) := by
    intro x
    rw [hk]
    apply (WithLp.equiv 2 (Fin (4 * n) → ℝ)).injective
    funext i
    rw [shiftVec_coord, shiftVec_coord, shiftVec_coord]
    push_cast; ring
  have hrecon : ∀ x, shiftVec n (shiftVec n x (-(k x))) (k x) = x := by
    intro x
    apply (WithLp.equiv 2 (Fin (4 * n) → ℝ)).injective
    funext i
    rw [shiftVec_coord, shiftVec_coord]
    push_cast; ring
  have hinv : ∀ f : EuclideanSpace ℝ (Fin (4 * n)) → ℝ,
      os.schwingerFn n (fun x => f (shiftVec n x (-1))) = os.schwingerFn n f := by
    intro f
    rw [← transl_eq]
    exact os.euclidean_covariance n 1 (by simp) aVec f
  exact linear_invariant_zero (os.schwingerFn n) (os.schwinger_linear n)
    (fun x => shiftVec n x (-1)) hinv k hk (fun x => shiftVec n x (-(k x))) hbase
    (shiftVec n) hrecon g

theorem pt_eq_zero (x : EuclideanSpace ℝ (Fin (4 * 0))) : x = 0 := by
  apply (WithLp.equiv 2 (Fin (4 * 0) → ℝ)).injective
  funext i
  exact absurd i.2 (by simp)

theorem OSTheory_schwingerFn_eq (os : OSTheory) :
    os.schwingerFn = trivialSchwingerFunction := by
  funext n f
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hf : f = (f 0) • (fun _ => (1 : ℝ)) + (0 : ℝ) • (fun _ => (1 : ℝ)) := by
      funext x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, add_zero]
      rw [pt_eq_zero x]
    have hlin := os.schwinger_linear 0 (f 0) 0 (fun _ => 1) (fun _ => 1)
    rw [← hf, os.schwinger_zero] at hlin
    rw [hlin, trivialSchwingerFunction_zero]
    ring
  · rw [OSTheory_schwinger_eq_zero os n hn f, trivialSchwingerFunction_pos (by omega) f]

theorem OSTheory_eq_trivial (os : OSTheory) : os = trivialOSTheory := by
  have h := OSTheory_schwingerFn_eq os
  cases os with
  | mk s h0 hl hc hr hp hcl ht =>
    simp only at h
    subst h
    rfl

theorem OSTheory_subsingleton : Subsingleton OSTheory :=
  ⟨fun a b => (OSTheory_eq_trivial a).trans (OSTheory_eq_trivial b).symm⟩

theorem hasMassGap_iff (os : OSTheory) (Δ : ℝ) : os.hasMassGap Δ ↔ 0 < Δ := by
  constructor
  · exact fun h => h.1
  · intro hΔ
    refine ⟨hΔ, 1, fun _ => 0, fun f => ?_, fun x y => ?_⟩
    · rw [OSTheory_schwinger_eq_zero os 2 (by norm_num) f]; simp
    · simp only [abs_zero, one_mul]; exact (Real.exp_pos _).le

theorem exists_hasMassGap_iff (Δ : ℝ) : (∃ os : OSTheory, os.hasMassGap Δ) ↔ 0 < Δ :=
  ⟨fun ⟨_, h⟩ => h.1, fun h => ⟨trivialOSTheory, (hasMassGap_iff _ _).2 h⟩⟩

end PhysProof.OSTheoryCollapse

assert_pure_kernel PhysProof.OSTheoryCollapse.linear_invariant_zero
assert_pure_kernel PhysProof.OSTheoryCollapse.OSTheory_schwinger_eq_zero
assert_pure_kernel PhysProof.OSTheoryCollapse.OSTheory_schwingerFn_eq
assert_pure_kernel PhysProof.OSTheoryCollapse.OSTheory_eq_trivial
assert_pure_kernel PhysProof.OSTheoryCollapse.hasMassGap_iff
assert_pure_kernel PhysProof.OSTheoryCollapse.exists_hasMassGap_iff
