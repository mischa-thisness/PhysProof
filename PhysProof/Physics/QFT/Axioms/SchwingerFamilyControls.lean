import PhysProof.Physics.QFT.Axioms.SchwingerFamily

/-! Schwinger Family Controls — One scalar field as a family with one member, and the shifted free field, which has no connected four-point function. -/

noncomputable section
open MeasureTheory Filter
open scoped Topology

namespace PhysProof.OSSchwartz

section gaussian

variable {ι : Type}

theorem not_connectedFourPointAt_of_shifted_gaussian {S : Family ι} {i : ι} (v : ℝ)
    (K : Test 1 → Test 1 → ℝ)
    (h2 : ∀ (f : Fin 2 → Test 1) (h : Test 2), IsPointProduct f h →
      S 2 (fun _ => i) h = K (f 0) (f 1) + v ^ 2 * (integral 1 (f 0) * integral 1 (f 1)))
    (h4 : ∀ (f : Fin 4 → Test 1) (h : Test 4), IsPointProduct f h →
      S 4 (fun _ => i) h =
        K (f 0) (f 1) * K (f 2) (f 3) + K (f 0) (f 2) * K (f 1) (f 3) +
          K (f 0) (f 3) * K (f 1) (f 2) +
        v ^ 2 * (K (f 0) (f 1) * (integral 1 (f 2) * integral 1 (f 3)) +
          K (f 0) (f 2) * (integral 1 (f 1) * integral 1 (f 3)) +
          K (f 0) (f 3) * (integral 1 (f 1) * integral 1 (f 2)) +
          K (f 1) (f 2) * (integral 1 (f 0) * integral 1 (f 3)) +
          K (f 1) (f 3) * (integral 1 (f 0) * integral 1 (f 2)) +
          K (f 2) (f 3) * (integral 1 (f 0) * integral 1 (f 1))) +
        v ^ 4 * (integral 1 (f 0) * integral 1 (f 1) * (integral 1 (f 2) * integral 1 (f 3)))) :
    ¬ ConnectedFourPointAt S i := by
  rintro ⟨f, h, p, hf, -, hh, hp, hne⟩
  have hz : ∀ a, integral 1 (f a) = 0 := fun a => (hf a).2
  have hpair : ∀ a b, S 2 (fun _ => i) (p a b) = K (f a) (f b) := fun a b => by
    rw [h2 _ _ (hp a b)]
    simp [hz]
  refine hne ?_
  rw [h4 f h hh]
  simp only [hpair, hz, mul_zero, zero_mul, add_zero]

end gaussian

section oneField

theorem vanishesAtCoincidence_of_positiveTimeOrdered {n : ℕ} {f : Test n}
    (hf : PositiveTimeOrdered f) : VanishesAtCoincidence f := by
  have key : ∀ (x : Configuration n) (i j : Fin n), i < j → point x i = point x j →
      ∀ l : ℕ, iteratedFDeriv ℝ l f x = 0 := by
    intro x i j hij hx l
    have hne : (⟨4 * (j : ℕ), by omega⟩ : Fin (4 * n)) ≠ ⟨4 * (i : ℕ), by omega⟩ := fun h => by
      have h1 := congrArg Fin.val h
      have h2 : (i : ℕ) < j := hij
      simp only at h1
      omega
    have hopen : IsOpen {y : Configuration n | time (point y j) < time (point y i)} := by
      simp only [time_point]
      exact isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) _).continuous
        (EuclideanSpace.proj (𝕜 := ℝ) _).continuous
    have hzero : ∀ y ∈ {y : Configuration n | time (point y j) < time (point y i)},
        iteratedFDeriv ℝ l f y = 0 := by
      intro y hy
      have hev : (f : Configuration n → ℝ) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [hopen.mem_nhds hy] with z hz
        by_contra hne
        exact absurd (hf.2 z hne i j hij) (not_lt.mpr (le_of_lt hz))
      rw [(hev.iteratedFDeriv ℝ l).eq_of_nhds]
      simp
    have hclosed : IsClosed {y : Configuration n | iteratedFDeriv ℝ l f y = 0} :=
      isClosed_eq ((f.smooth ⊤).continuous_iteratedFDeriv (mod_cast le_top)) continuous_const
    have hlim : Tendsto (fun t : ℝ => x + t • EuclideanSpace.single
        (⟨4 * (i : ℕ), by omega⟩ : Fin (4 * n)) (1 : ℝ)) (𝓝[>] 0) (𝓝 x) := by
      have hc : Continuous fun t : ℝ => x + t • EuclideanSpace.single
        (⟨4 * (i : ℕ), by omega⟩ : Fin (4 * n)) (1 : ℝ) := by fun_prop
      have h0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using h0
    refine hclosed.mem_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    refine hzero _ ?_
    have ht0 : (0 : ℝ) < t := ht
    have hx0 : x ⟨4 * (j : ℕ), by omega⟩ = x ⟨4 * (i : ℕ), by omega⟩ := by
      have h := congrArg time hx
      rw [time_point, time_point] at h
      exact h.symm
    show time (point _ j) < time (point _ i)
    rw [time_point, time_point]
    simp only [WithLp.equiv_apply, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single_apply,
      if_neg hne, if_true, smul_eq_mul, mul_zero, mul_one, add_zero, hx0]
    linarith
  rintro x ⟨i, j, hij, hx⟩ l
  rcases lt_or_gt_of_ne hij with h | h
  · exact key x i j h hx l
  · exact key x j i h hx.symm l

def Hierarchy.toFamily (S : Hierarchy) : Family Unit := fun n _ => S n

def scalarType : TensorType Unit where
  rep := 1
  continuous_rep := continuous_const
  sign := fun _ => 1
  sign_eq := fun _ => Or.inl rfl
  rep_timeReflection := fun _ _ => by
    ext a b
    simp

theorem hasExponentialClustering_toFamily {S : Hierarchy} (hS : OSAxioms S) {Δ : ℝ}
    (h : HasExponentialClustering S Δ) : FamilyExponentialClustering S.toFamily Δ := by
  intro j k _ _ f g hf hg
  obtain ⟨C, hC⟩ := h j k f g hf hg
  refine ⟨C, fun t u ht hu => ?_⟩
  have hv : VanishesAtCoincidence f := vanishesAtCoincidence_of_positiveTimeOrdered hf
  show |S (j + k) u - S j (timeReflect f) * S k g| ≤ _
  rw [hS.reflection_invariant j f hv]
  exact hC t u ht hu

theorem HasReconstructedFamily.toTheory {S : Hierarchy} {Δ : ℝ}
    (h : HasReconstructedFamily scalarType S.toFamily Δ) : HasReconstructedTheory S Δ := by
  obtain ⟨H, i1, i2, i3, qft, hF, hnt, hgap, htie⟩ := h
  refine ⟨H, i1, i2, i3, qft, hF, hnt, hgap, fun n => ?_⟩
  obtain ⟨F, hc⟩ := htie n fun _ => ()
  refine ⟨F, hc.holomorphic, hc.boundary_value, fun f hf => ?_⟩
  have h := hc.euclidean_value f hf
  have hw : ∏ _i : Fin n, scalarType.wick () = 1 :=
    Finset.prod_eq_one fun _ _ => if_pos rfl
  rw [hw, one_mul] at h
  exact h

end oneField

end PhysProof.OSSchwartz

assert_pure_kernel PhysProof.OSSchwartz.not_connectedFourPointAt_of_shifted_gaussian
assert_pure_kernel PhysProof.OSSchwartz.hasExponentialClustering_toFamily
assert_pure_kernel PhysProof.OSSchwartz.HasReconstructedFamily.toTheory
