import PhysProof.Physics.QFT.Axioms.SchwingerFamily

/-! Schwinger Family Controls — A shifted free field has no connected four-point function, and reflection positivity forces the time-reflection sign of a field. -/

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
  simp only [hpair, hz, mul_zero, add_zero]

end gaussian

section sign

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem sign_eq_neg_one_of_neg {T : TensorType ι} {S : Family ι} (hS : FamilyOSAxioms T S) {i : ι}
    {f : Test 1} {h : Test (1 + 1)} (hf : PositiveTimeOrdered f) (hh : IsReflectedProduct f f h)
    (hneg : S (1 + 1) (Fin.append (fun _ : Fin 1 => i) (fun _ : Fin 1 => i)) h < 0) :
    T.sign i = -1 := by
  refine (T.sign_eq i).resolve_left fun hi => ?_
  let u : (n : ℕ) → (Fin n → ι) → Test n := fun n => match n with
    | 1 => fun α => if α = (fun _ => i) then f else 0
    | _ => fun _ => 0
  let w : (j k : ℕ) → (Fin j → ι) → (Fin k → ι) → Test (j + k) := fun j k => match j, k with
    | 1, 1 => fun α β => if α = (fun _ => i) ∧ β = (fun _ => i) then h else 0
    | _, _ => fun _ _ => 0
  have hzero : ∀ n, PositiveTimeOrdered (0 : Test n) := fun n =>
    ⟨fun _ _ => rfl, fun _ hx => absurd rfl hx⟩
  have hu : ∀ n α, PositiveTimeOrdered (u n α) := by
    intro n α
    rcases n with _ | _ | n
    · exact hzero 0
    · change PositiveTimeOrdered (if α = (fun _ => i) then f else 0)
      split_ifs
      · exact hf
      · exact hzero 1
    · exact hzero (n + 2)
  have hw : ∀ j k α β, IsReflectedProduct (u j α) (u k β) (w j k α β) := by
    intro j k α β x
    rcases j with _ | _ | j
    · exact (zero_mul _).symm
    · rcases k with _ | _ | k
      · exact (mul_zero _).symm
      · change (if α = (fun _ => i) ∧ β = (fun _ => i) then h else 0) x =
          (if α = (fun _ => i) then f else 0) (timeReflectConfig 1 (firstPoints x)) *
            (if β = (fun _ => i) then f else 0) (lastPoints x)
        by_cases hα : α = fun _ => i <;> by_cases hβ : β = fun _ => i <;> simp [hα, hβ, hh x]
      · exact (mul_zero _).symm
    · exact (zero_mul _).symm
  have h0 := hS.reflection_positive 2 u w hu hw
  have h1 : ∑ j ∈ Finset.range 2, ∑ k ∈ Finset.range 2, ∑ α : Fin j → ι, ∑ β : Fin k → ι,
      T.wordSign α * S (j + k) (Fin.append α β) (w j k α β) =
        T.sign i * S (1 + 1) (Fin.append (fun _ : Fin 1 => i) (fun _ : Fin 1 => i)) h := by
    rw [Finset.sum_eq_single 1, Finset.sum_eq_single 1,
      Finset.sum_eq_single (fun _ : Fin 1 => i), Finset.sum_eq_single (fun _ : Fin 1 => i)]
    · simp [w, TensorType.wordSign]
    · intro β _ hβ
      simp [w, hβ]
    · simp
    · intro α _ hα
      simp [w, hα]
    · simp
    · intro k hk hk1
      have hk0 : k = 0 := by
        have := Finset.mem_range.mp hk
        omega
      subst hk0
      simp [w]
    · simp
    · intro j hj hj1
      have hj0 : j = 0 := by
        have := Finset.mem_range.mp hj
        omega
      subst hj0
      simp [w]
    · simp
  rw [h1, hi, one_mul] at h0
  exact absurd hneg (not_lt.mpr h0)

end sign

end PhysProof.OSSchwartz

assert_pure_kernel PhysProof.OSSchwartz.sign_eq_neg_one_of_neg
assert_pure_kernel PhysProof.OSSchwartz.not_connectedFourPointAt_of_shifted_gaussian
