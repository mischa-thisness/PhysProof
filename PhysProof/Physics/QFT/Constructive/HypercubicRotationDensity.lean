import PhysProof.Linter
import PhysProof.Util.AssertPureKernel
import PhysProof.Physics.QFT.Constructive.SchwartzEuclideanOrbit
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Util.AssertNoSorry

/-! Hypercubic rotation density — A closed group containing the lattice point group and one irrational coordinate-plane rotation is all of O(d). -/

open Filter Topology

namespace PhysProof.Constructive.LatticeContinuum

variable {d : ℕ}

def hypercubicGroup (d : ℕ) : Subgroup (OrthogonalMatrix d) where
  carrier := {R | ∀ i j, ∃ m : ℤ, R.1 i j = m}
  mul_mem' := by
    intro R R' hR hR' i j
    choose p hp using hR
    choose q hq using hR'
    refine ⟨∑ k, p i k * q k j, ?_⟩
    rw [Matrix.UnitaryGroup.mul_val, Matrix.mul_apply]
    push_cast
    exact Finset.sum_congr rfl fun k _ => by rw [hp, hq]
  one_mem' := by
    intro i j
    refine ⟨if i = j then 1 else 0, ?_⟩
    rw [Matrix.UnitaryGroup.one_val, Matrix.one_apply]
    split_ifs <;> simp
  inv_mem' := by
    intro R hR i j
    obtain ⟨m, hm⟩ := hR j i
    refine ⟨m, ?_⟩
    rw [Matrix.UnitaryGroup.inv_val, Matrix.star_apply, hm]
    simp

theorem rotatePoint_injective {R R' : OrthogonalMatrix d}
    (h : ∀ x, rotatePoint R x = rotatePoint R' x) : R = R' := by
  apply Subtype.ext
  apply (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).injective
  exact ContinuousLinearMap.ext h

theorem rotatePoint_inner (R : OrthogonalMatrix d) (x y : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (rotatePoint R x) (rotatePoint R y) = inner ℝ x y := by
  have hm : rotatePoint R ∈
      unitary (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    Unitary.map_mem (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)) R.2
  exact ContinuousLinearMap.inner_map_map_of_mem_unitary hm x y

noncomputable def planeRotationMatrix (i j : Fin d) (θ : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  fun k l =>
    if k = i then Real.cos θ * (if i = l then 1 else 0) - Real.sin θ * (if j = l then 1 else 0)
    else if k = j then
      Real.sin θ * (if i = l then 1 else 0) + Real.cos θ * (if j = l then 1 else 0)
    else if k = l then 1 else 0

theorem planeRotationMatrix_mem {i j : Fin d} (hij : i ≠ j) (θ : ℝ) :
    planeRotationMatrix i j θ ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
  have hcs := Real.sin_sq_add_cos_sq θ
  rw [Matrix.mem_orthogonalGroup_iff]
  ext k l
  rw [Matrix.mul_apply, Matrix.one_apply]
  change ∑ x, planeRotationMatrix i j θ k x * planeRotationMatrix i j θ l x = _
  simp only [planeRotationMatrix]
  by_cases hki : k = i
  · subst hki
    by_cases hli : l = k
    · subst hli
      simp [sub_mul, mul_sub, Finset.sum_sub_distrib, hij, hij.symm]
      nlinarith
    · by_cases hlj : l = j
      · subst hlj
        simp [sub_mul, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, hij, hij.symm]
        try ring
      · simp [sub_mul, Finset.sum_sub_distrib, hli, hlj, Ne.symm hli, Ne.symm hlj]
  · by_cases hkj : k = j
    · subst hkj
      by_cases hli : l = i
      · subst hli
        simp [add_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib, hij, hij.symm]
        try ring
      · by_cases hlj : l = k
        · subst hlj
          simp [add_mul, mul_add, Finset.sum_add_distrib, hij, hij.symm]
          nlinarith
        · simp [add_mul, Finset.sum_add_distrib, hli, hlj, hki, Ne.symm hli, Ne.symm hlj]
    · by_cases hli : l = i
      · subst hli
        simp [mul_sub, Finset.sum_sub_distrib, hki, hkj, Ne.symm hki, Ne.symm hkj]
      · by_cases hlj : l = j
        · subst hlj
          simp [mul_add, Finset.sum_add_distrib, hli, hki, hkj, Ne.symm hki, Ne.symm hkj]
        · simp [hki, hkj, hli, hlj, eq_comm]

noncomputable def planeRotation {i j : Fin d} (hij : i ≠ j) (θ : ℝ) : OrthogonalMatrix d :=
  ⟨planeRotationMatrix i j θ, planeRotationMatrix_mem hij θ⟩

theorem planeRotation_apply {i j : Fin d} (hij : i ≠ j) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    rotatePoint (planeRotation hij θ) x k =
      if k = i then Real.cos θ * x i - Real.sin θ * x j
      else if k = j then Real.sin θ * x i + Real.cos θ * x j
      else x k := by
  rw [rotatePoint_apply]
  simp only [planeRotation, planeRotationMatrix]
  split_ifs <;> simp [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]

theorem planeRotation_add {i j : Fin d} (hij : i ≠ j) (θ φ : ℝ) :
    planeRotation hij (θ + φ) = planeRotation hij θ * planeRotation hij φ := by
  refine rotatePoint_injective fun x => PiLp.ext fun k => ?_
  rw [rotatePoint_mul]
  simp only [planeRotation_apply, if_true, hij.symm, if_false, Real.cos_add, Real.sin_add]
  split_ifs <;> ring

theorem planeRotation_eq_one {i j : Fin d} (hij : i ≠ j) {θ : ℝ} (hc : Real.cos θ = 1)
    (hs : Real.sin θ = 0) : planeRotation hij θ = 1 := by
  refine rotatePoint_injective fun x => PiLp.ext fun k => ?_
  rw [rotatePoint_one, planeRotation_apply, hc, hs]
  split_ifs with h1 h2
  · subst h1; ring
  · subst h2; ring
  · rfl

theorem continuous_planeRotation {i j : Fin d} (hij : i ≠ j) :
    Continuous (planeRotation hij) := by
  refine Continuous.subtype_mk (continuous_matrix fun k l => ?_) _
  unfold planeRotationMatrix
  split_ifs <;> fun_prop

theorem planeRotation_mem_of_irrational (H : Subgroup (OrthogonalMatrix d))
    (hclosed : IsClosed (H : Set (OrthogonalMatrix d))) {i j : Fin d} (hij : i ≠ j) {θ : ℝ}
    (hθ : Irrational (θ / (2 * Real.pi))) (hmem : planeRotation hij θ ∈ H) (t : ℝ) :
    planeRotation hij t ∈ H := by
  let A : AddSubgroup ℝ :=
    { carrier := {t | planeRotation hij t ∈ H}
      add_mem' := fun {s t} hs ht => by
        change planeRotation hij (s + t) ∈ H
        rw [planeRotation_add]
        exact H.mul_mem hs ht
      zero_mem' := by
        change planeRotation hij 0 ∈ H
        rw [planeRotation_eq_one hij Real.cos_zero Real.sin_zero]
        exact H.one_mem
      neg_mem' := fun {t} ht => by
        change planeRotation hij (-t) ∈ H
        have h : planeRotation hij (-t) = (planeRotation hij t)⁻¹ := by
          rw [eq_inv_iff_mul_eq_one, ← planeRotation_add, neg_add_cancel,
            planeRotation_eq_one hij Real.cos_zero Real.sin_zero]
        rw [h]
        exact H.inv_mem ht }
  have hle : AddSubgroup.closure {θ, 2 * Real.pi} ≤ A := by
    rw [AddSubgroup.closure_le]
    rintro s (rfl | hs)
    · exact hmem
    · rw [Set.mem_singleton_iff.1 hs]
      change planeRotation hij (2 * Real.pi) ∈ H
      rw [planeRotation_eq_one hij Real.cos_two_pi Real.sin_two_pi]
      exact H.one_mem
  have hdense : Dense (A : Set ℝ) := (dense_addSubgroupClosure_pair_iff.2 hθ).mono hle
  have hAclosed : IsClosed (A : Set ℝ) := hclosed.preimage (continuous_planeRotation hij)
  have huniv : (A : Set ℝ) = Set.univ := by
    rw [← hAclosed.closure_eq]
    exact hdense.closure_eq
  have : t ∈ (A : Set ℝ) := huniv ▸ Set.mem_univ t
  exact this

theorem permutationMatrix_mem (σ : Equiv.Perm (Fin d)) :
    (Matrix.of fun k l => if σ k = l then (1 : ℝ) else 0) ∈
      Matrix.orthogonalGroup (Fin d) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext k l
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp [Matrix.star_eq_conjTranspose, eq_comm]

noncomputable def permutationRotation (σ : Equiv.Perm (Fin d)) : OrthogonalMatrix d :=
  ⟨Matrix.of fun k l => if σ k = l then 1 else 0, permutationMatrix_mem σ⟩

theorem permutationRotation_apply (σ : Equiv.Perm (Fin d)) (x : EuclideanSpace ℝ (Fin d))
    (k : Fin d) : rotatePoint (permutationRotation σ) x k = x (σ k) := by
  rw [rotatePoint_apply]
  simp [permutationRotation]

theorem permutationRotation_mem_hypercubicGroup (σ : Equiv.Perm (Fin d)) :
    permutationRotation σ ∈ hypercubicGroup d := by
  intro k l
  refine ⟨if σ k = l then 1 else 0, ?_⟩
  simp only [permutationRotation, Matrix.of_apply]
  split_ifs <;> simp

theorem coordinateFlipMatrix_mem (i : Fin d) :
    (Matrix.of fun k l => if k = l then (if k = i then (-1 : ℝ) else 1) else 0) ∈
      Matrix.orthogonalGroup (Fin d) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext k l
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hkl : k = l
  · subst hkl
    by_cases hk : k = i <;> simp [Matrix.star_eq_conjTranspose, hk]
  · simp [Matrix.star_eq_conjTranspose, hkl, Ne.symm hkl]

noncomputable def coordinateFlip (i : Fin d) : OrthogonalMatrix d :=
  ⟨Matrix.of fun k l => if k = l then (if k = i then -1 else 1) else 0, coordinateFlipMatrix_mem i⟩

theorem coordinateFlip_apply (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    rotatePoint (coordinateFlip i) x k = if k = i then -x k else x k := by
  rw [rotatePoint_apply]
  simp only [coordinateFlip, Matrix.of_apply]
  split_ifs with h <;> simp [h]

theorem coordinateFlip_mem_hypercubicGroup (i : Fin d) :
    coordinateFlip i ∈ hypercubicGroup d := by
  intro k l
  refine ⟨if k = l then (if k = i then -1 else 1) else 0, ?_⟩
  simp only [coordinateFlip, Matrix.of_apply]
  split_ifs <;> simp

theorem planeRotation_conj_permutation {i j : Fin d} (hij : i ≠ j) (σ : Equiv.Perm (Fin d))
    (θ : ℝ) : permutationRotation σ⁻¹ * planeRotation hij θ * permutationRotation σ =
      planeRotation (σ.injective.ne hij) θ := by
  refine rotatePoint_injective fun x => PiLp.ext fun k => ?_
  rw [rotatePoint_mul, rotatePoint_mul, permutationRotation_apply, planeRotation_apply,
    planeRotation_apply]
  have h : σ (σ⁻¹ k) = k := σ.apply_symm_apply k
  simp only [permutationRotation_apply, Equiv.Perm.inv_eq_iff_eq, h]

theorem planeRotation_mem_of_hypercubic (H : Subgroup (OrthogonalMatrix d))
    (hcube : hypercubicGroup d ≤ H) {i j : Fin d} (hij : i ≠ j) (θ : ℝ)
    (hmem : planeRotation hij θ ∈ H) {k : Fin d} (hik : i ≠ k) : planeRotation hik θ ∈ H := by
  have h := H.mul_mem (H.mul_mem
    (hcube (permutationRotation_mem_hypercubicGroup (Equiv.swap j k)⁻¹)) hmem)
    (hcube (permutationRotation_mem_hypercubicGroup (Equiv.swap j k)))
  rw [planeRotation_conj_permutation] at h
  have h1 : Equiv.swap j k i = i := Equiv.swap_apply_of_ne_of_ne hij hik
  have h2 : Equiv.swap j k j = k := Equiv.swap_apply_left j k
  simpa only [h1, h2] using h

theorem exists_angle_cancel (u v : ℝ) : ∃ t : ℝ, Real.sin t * u + Real.cos t * v = 0 := by
  refine ⟨-Complex.arg ⟨u, v⟩, ?_⟩
  have h1 := Complex.norm_mul_cos_arg ⟨u, v⟩
  have h2 := Complex.norm_mul_sin_arg ⟨u, v⟩
  simp only at h1 h2
  rw [Real.sin_neg, Real.cos_neg]
  linear_combination Real.sin (Complex.arg ⟨u, v⟩) * h1 - Real.cos (Complex.arg ⟨u, v⟩) * h2

theorem exists_rotation_to_axis (H : Subgroup (OrthogonalMatrix d)) (i : Fin d)
    (hrot : ∀ (k : Fin d) (hik : i ≠ k) (t : ℝ), planeRotation hik t ∈ H)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∃ Q ∈ H, ∀ k, k ≠ i → rotatePoint Q x k = 0 := by
  have key : ∀ s : Finset (Fin d), i ∉ s → ∃ Q ∈ H, ∀ k ∈ s, rotatePoint Q x k = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun _ => ⟨1, H.one_mem, by simp⟩
    | insert a s ha ih =>
      intro hi
      rw [Finset.mem_insert, not_or] at hi
      obtain ⟨Q, hQ, hz⟩ := ih hi.2
      obtain ⟨t, ht⟩ := exists_angle_cancel (rotatePoint Q x i) (rotatePoint Q x a)
      refine ⟨planeRotation hi.1 t * Q, H.mul_mem (hrot a hi.1 t) hQ, ?_⟩
      intro k hk
      rw [rotatePoint_mul, planeRotation_apply]
      rcases Finset.mem_insert.1 hk with rfl | hk
      · rw [if_neg (Ne.symm hi.1), if_pos rfl, ht]
      · have h1 : k ≠ i := fun h => hi.2 (h ▸ hk)
        have h2 : k ≠ a := fun h => ha (h ▸ hk)
        rw [if_neg h1, if_neg h2, hz k hk]
  obtain ⟨Q, hQ, hz⟩ := key (Finset.univ.erase i) (by simp)
  exact ⟨Q, hQ, fun k hk => hz k (by simp [hk])⟩

theorem exists_reflection_mem (H : Subgroup (OrthogonalMatrix d)) (i : Fin d)
    (hflip : coordinateFlip i ∈ H)
    (hrot : ∀ (k : Fin d) (hik : i ≠ k) (t : ℝ), planeRotation hik t ∈ H)
    (v : EuclideanSpace ℝ (Fin d)) :
    ∃ Q ∈ H, ∀ x, rotatePoint Q x = (ℝ ∙ v)ᗮ.reflection x := by
  by_cases hv : v = 0
  · refine ⟨1, H.one_mem, fun x => ?_⟩
    rw [rotatePoint_one, Submodule.reflection_orthogonal_apply,
      Submodule.reflection_singleton_apply]
    simp [hv]
  obtain ⟨Q, hQ, hz⟩ := exists_rotation_to_axis H i hrot v
  refine ⟨Q⁻¹ * (coordinateFlip i * Q), H.mul_mem (H.inv_mem hQ) (H.mul_mem hflip hQ), ?_⟩
  intro x
  have hinv : ∀ y z, rotatePoint Q z = y → rotatePoint Q⁻¹ y = z := by
    rintro y z rfl
    rw [← rotatePoint_mul, inv_mul_cancel, rotatePoint_one]
  rw [rotatePoint_mul]
  apply hinv
  set c : ℝ := rotatePoint Q v i with hc
  have hnorm : ‖v‖ ^ 2 = c ^ 2 := by
    rw [← rotatePoint_norm Q v, EuclideanSpace.real_norm_sq_eq,
      Finset.sum_eq_single i (fun k _ hk => by rw [hz k hk]; ring) (by simp)]
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0] at hnorm
    exact hv (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by simpa using hnorm)))
  have hinner : inner ℝ v x = c * rotatePoint Q x i := by
    rw [← rotatePoint_inner Q v x, PiLp.inner_apply,
      Finset.sum_eq_single i (fun k _ hk => by rw [hz k hk]; simp) (by simp)]
    simp [hc, mul_comm]
  have hrefl : (ℝ ∙ v)ᗮ.reflection x = x - (2 * (inner ℝ v x / ‖v‖ ^ 2)) • v := by
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
    simp [two_smul, mul_smul]
  rw [hrefl, rotatePoint_mul, map_sub, map_smul]
  ext k
  rw [coordinateFlip_apply]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  rw [hinner, hnorm]
  split_ifs with hk
  · subst hk
    rw [← hc]
    field_simp
    ring
  · rw [hz k hk]
    ring

noncomputable def rotationIsometry (R : OrthogonalMatrix d) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun := rotatePoint R
  invFun := rotatePoint R⁻¹
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv x := by rw [← rotatePoint_mul, inv_mul_cancel, rotatePoint_one]
  right_inv x := by rw [← rotatePoint_mul, mul_inv_cancel, rotatePoint_one]
  norm_map' := rotatePoint_norm R

theorem subgroup_eq_top_of_coordinate_rotations (H : Subgroup (OrthogonalMatrix d)) (i : Fin d)
    (hflip : coordinateFlip i ∈ H)
    (hrot : ∀ (k : Fin d) (hik : i ≠ k) (t : ℝ), planeRotation hik t ∈ H) : H = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro R
  obtain ⟨l, -, hl⟩ := (rotationIsometry R).reflections_generate_dim
  have key : ∀ l : List (EuclideanSpace ℝ (Fin d)), ∃ Q ∈ H, ∀ x, rotatePoint Q x =
      (l.map fun v => (ℝ ∙ v)ᗮ.reflection).prod x := by
    intro l
    induction l with
    | nil => exact ⟨1, H.one_mem, fun x => by simp [rotatePoint_one]⟩
    | cons v l ih =>
      obtain ⟨Q, hQ, h⟩ := ih
      obtain ⟨Q', hQ', h'⟩ := exists_reflection_mem H i hflip hrot v
      refine ⟨Q' * Q, H.mul_mem hQ' hQ, fun x => ?_⟩
      rw [rotatePoint_mul, h, h', List.map_cons, List.prod_cons]
      rfl
  obtain ⟨Q, hQ, h⟩ := key l
  have hRQ : R = Q := rotatePoint_injective fun x => by
    rw [h, ← hl]
    rfl
  exact hRQ ▸ hQ

theorem closed_subgroup_eq_top_of_hypercubic_of_irrational_rotation
    (H : Subgroup (OrthogonalMatrix d)) (hclosed : IsClosed (H : Set (OrthogonalMatrix d)))
    (hcube : hypercubicGroup d ≤ H) {i j : Fin d} (hij : i ≠ j) {θ : ℝ}
    (hθ : Irrational (θ / (2 * Real.pi))) (hmem : planeRotation hij θ ∈ H) : H = ⊤ :=
  subgroup_eq_top_of_coordinate_rotations H i
    (hcube (coordinateFlip_mem_hypercubicGroup i)) fun _ hik t =>
      planeRotation_mem_of_hypercubic H hcube hij t
        (planeRotation_mem_of_irrational H hclosed hij hθ hmem t) hik

assert_no_sorry closed_subgroup_eq_top_of_hypercubic_of_irrational_rotation
assert_pure_kernel closed_subgroup_eq_top_of_hypercubic_of_irrational_rotation

end PhysProof.Constructive.LatticeContinuum
