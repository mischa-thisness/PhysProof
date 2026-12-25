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
    · show PositiveTimeOrdered (if α = (fun _ => i) then f else 0)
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
      · show (if α = (fun _ => i) ∧ β = (fun _ => i) then h else 0) x =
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
    simp only [WithLp.equiv_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
      ite_eq_right hne, ite_true, smul_eq_mul, mul_zero, mul_one, add_zero, hx0]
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
    Finset.prod_eq_one fun _ _ => ite_eq_left rfl
  rw [hw, one_mul] at h
  exact h

theorem vanishesAtCoincidence_timeReflect {n : ℕ} {f : Test n} (hf : VanishesAtCoincidence f) :
    VanishesAtCoincidence (timeReflect f) := by
  rintro x ⟨i, j, hij, hx⟩ l
  have h1 : point (timeReflectConfig n x) i = point (timeReflectConfig n x) j := by
    apply (WithLp.equiv 2 (Fin 4 → ℝ)).injective
    funext μ
    have h := congrFun (congrArg (WithLp.equiv 2 (Fin 4 → ℝ)) hx) μ
    rw [point_coord, point_coord] at h
    rw [point_coord, point_coord, timeReflectConfig_coord, timeReflectConfig_coord, h]
    have hi : (4 * (i : ℕ) + (μ : ℕ)) % 4 = (4 * (j : ℕ) + (μ : ℕ)) % 4 := by omega
    simp only [hi]
  have h2 := (timeReflectCLE n : Configuration n →L[ℝ] Configuration n).iteratedFDeriv_comp_right
    (f.smooth ⊤) x (i := l) (mod_cast le_top)
  have h3 : iteratedFDeriv ℝ l f ((timeReflectCLE n : Configuration n →L[ℝ] Configuration n) x) =
      0 := hf _ ⟨i, j, hij, h1⟩ l
  rw [h3] at h2
  exact h2.trans (by ext; rfl)

theorem rotate_mul (R Q : Rotation) (x : Spacetime) :
    rotate (R * Q) x = rotate R (rotate Q x) := by
  unfold rotate
  rw [Equiv.apply_symm_apply, Matrix.mulVec_mulVec]
  rfl

theorem rotate_one (x : Spacetime) : rotate 1 x = x := by
  unfold rotate
  rw [show ((1 : Rotation) : Matrix (Fin 4) (Fin 4) ℝ) = 1 from rfl, Matrix.one_mulVec,
    Equiv.symm_apply_apply]

theorem norm_rotate (R : Rotation) (x : Spacetime) : ‖rotate R x‖ = ‖x‖ := by
  have hR : (R : Matrix (Fin 4) (Fin 4) ℝ).transpose * (R : Matrix (Fin 4) (Fin 4) ℝ) = 1 :=
    Matrix.mem_orthogonalGroup_iff'.mp R.2
  have hn : ∀ y : Spacetime, ‖y‖ ^ 2 =
      dotProduct (WithLp.equiv 2 (Fin 4 → ℝ) y) (WithLp.equiv 2 (Fin 4 → ℝ) y) := fun y => by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => sq _
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [hn, hn]
  unfold rotate
  rw [Equiv.apply_symm_apply, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hR,
    Matrix.vecMul_one]

def rotateIsometry (R : Rotation) : Spacetime ≃ₗᵢ[ℝ] Spacetime where
  toFun := rotate R
  invFun := rotate R⁻¹
  map_add' x y := by
    apply (WithLp.equiv 2 (Fin 4 → ℝ)).injective
    exact Matrix.mulVec_add _ _ _
  map_smul' c x := by
    apply (WithLp.equiv 2 (Fin 4 → ℝ)).injective
    exact Matrix.mulVec_smul _ _ _
  left_inv x := by rw [← rotate_mul, inv_mul_cancel, rotate_one]
  right_inv x := by rw [← rotate_mul, mul_inv_cancel, rotate_one]
  norm_map' := norm_rotate R

theorem det_rotateIsometry (R : Rotation) :
    LinearMap.det ((rotateIsometry R).toLinearEquiv : Spacetime →ₗ[ℝ] Spacetime) =
      (R : Matrix (Fin 4) (Fin 4) ℝ).det := by
  rw [← LinearMap.det_toLin (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis]
  congr 1
  refine (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.ext fun j => ?_
  rw [Matrix.toLin_self]
  apply (WithLp.equiv 2 (Fin 4 → ℝ)).injective
  funext i
  show (R : Matrix (Fin 4) (Fin 4) ℝ).mulVec
    (WithLp.equiv 2 (Fin 4 → ℝ) ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis j)) i = _
  simp [Matrix.mulVec, dotProduct, PiLp.single_apply, Finset.sum_apply]

def timeReflection : Rotation :=
  ⟨Matrix.diagonal fun μ => if μ = 0 then -1 else 1, by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext μ
    by_cases h : μ = 0 <;> simp [h]⟩

theorem det_timeReflection : (timeReflection : Matrix (Fin 4) (Fin 4) ℝ).det = -1 := by
  show (Matrix.diagonal fun μ : Fin 4 => if μ = 0 then (-1 : ℝ) else 1).det = -1
  rw [Matrix.det_diagonal, Fin.prod_univ_four]
  norm_num

theorem assemble_rotate_timeReflection {n : ℕ} (x : Configuration n) :
    assemble (fun i => rotate timeReflection (point x i)) = timeReflectConfig n x := by
  apply (WithLp.equiv 2 (Fin (4 * n) → ℝ)).injective
  funext i
  rw [assemble_coord, timeReflectConfig_coord]
  unfold rotate
  rw [Equiv.apply_symm_apply]
  show (Matrix.diagonal fun μ : Fin 4 => if μ = 0 then (-1 : ℝ) else 1).mulVec _ _ = _
  rw [Matrix.mulVec_diagonal, point_coord]
  have hi : (⟨4 * ((i : ℕ) / 4) + (i : ℕ) % 4, by omega⟩ : Fin (4 * n)) = i := Fin.ext (by
    show 4 * ((i : ℕ) / 4) + (i : ℕ) % 4 = (i : ℕ)
    omega)
  simp only [hi, Fin.ext_iff, Fin.val_zero]
  split_ifs <;> ring

theorem OSAxioms.rotate_eq {S : Hierarchy} (hS : OSAxioms S) {n : ℕ} (R : Rotation)
    {f g : Test n} (hf : VanishesAtCoincidence f)
    (hg : ∀ x, g (assemble fun i => rotate R (point x i)) = f x) : S n g = S n f := by
  have hinv : ∀ (Q : Rotation) (x : Configuration n), assemble (fun i =>
      rotate Q (point (assemble fun k => rotate Q⁻¹ (point x k)) i)) = x := fun Q x => by
    simp only [point_assemble, ← rotate_mul, mul_inv_cancel, rotate_one, assemble_point]
  have hproper : ∀ (Q : Rotation) (u v : Test n), (Q : Matrix (Fin 4) (Fin 4) ℝ).det = 1 →
      VanishesAtCoincidence u → (∀ x, v (assemble fun i => rotate Q (point x i)) = u x) →
        S n v = S n u := by
    intro Q u v hQ hu hv
    have hQ' : ((Q⁻¹ : Rotation) : Matrix (Fin 4) (Fin 4) ℝ).det = 1 := by
      have h : ((Q * Q⁻¹ : Rotation) : Matrix (Fin 4) (Fin 4) ℝ).det = 1 := by
        rw [mul_inv_cancel]
        exact Matrix.det_one
      rw [show ((Q * Q⁻¹ : Rotation) : Matrix (Fin 4) (Fin 4) ℝ) =
        (Q : Matrix (Fin 4) (Fin 4) ℝ) * ((Q⁻¹ : Rotation) : Matrix (Fin 4) (Fin 4) ℝ) from rfl,
        Matrix.det_mul, hQ, one_mul] at h
      exact h
    refine hS.rotation_invariant n (rotateIsometry Q⁻¹)
      ((det_rotateIsometry Q⁻¹).trans hQ') u v hu fun x => ?_
    rw [← hv]
    exact congrArg v (hinv Q x).symm
  have hdet : (R : Matrix (Fin 4) (Fin 4) ℝ).det = 1 ∨
      (R : Matrix (Fin 4) (Fin 4) ℝ).det = -1 := by
    have h := congrArg Matrix.det (Matrix.mem_orthogonalGroup_iff'.mp R.2)
    rw [Matrix.star_eq_conjTranspose, Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one,
      star_trivial] at h
    exact mul_self_eq_one_iff.mp h
  rcases hdet with h | h
  · exact hproper R f g h hf hg
  · have hθ : timeReflection * timeReflection = 1 := by
      apply Subtype.ext
      show Matrix.diagonal _ * Matrix.diagonal _ = (1 : Matrix (Fin 4) (Fin 4) ℝ)
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext μ
      by_cases hμ : μ = 0 <;> simp [hμ]
    refine (hproper (R * timeReflection) (timeReflect f) g ?_
      (vanishesAtCoincidence_timeReflect hf) fun x => ?_).trans (hS.reflection_invariant n f hf)
    · rw [show ((R * timeReflection : Rotation) : Matrix (Fin 4) (Fin 4) ℝ) =
        (R : Matrix (Fin 4) (Fin 4) ℝ) * (timeReflection : Matrix (Fin 4) (Fin 4) ℝ) from rfl,
        Matrix.det_mul, h, det_timeReflection]
      norm_num
    · rw [timeReflect_apply, ← assemble_rotate_timeReflection, ← hg]
      simp only [point_assemble, rotate_mul]

theorem sum_unit_words {n : ℕ} (F : (Fin n → Unit) → ℝ) : ∑ α, F α = F fun _ => () :=
  Fintype.sum_eq_single _ fun _ hα => absurd (Subsingleton.elim _ _) hα

theorem familyOSAxioms_toFamily {S : Hierarchy} (hS : OSAxioms S) :
    FamilyOSAxioms scalarType S.toFamily where
  normalized := fun _ f => hS.normalized f
  linear_growth := by
    obtain ⟨r, a, b, h⟩ := hS.linear_growth
    exact ⟨r, a, b, fun n _ f hf => h n f hf⟩
  translation_invariant := fun n _ a f hf => hS.translation_invariant n a f hf
  rotation_covariant := by
    intro n R α f g hf hg
    rw [sum_unit_words]
    have h1 : ∏ i, scalarType.rep R (α i) () = 1 := Finset.prod_eq_one fun i _ =>
      show (1 : Matrix Unit Unit ℝ) (α i) () = 1 from Matrix.one_apply_eq _
    rw [h1, one_mul]
    exact hS.rotate_eq R hf hg
  permutation_invariant := fun n σ _ f hf => hS.permutation_invariant n σ f hf
  reflection_positive := by
    intro N f h hf hh
    have h1 := hS.reflection_positive N (fun n => f n fun _ => ())
      (fun j k => h j k (fun _ => ()) fun _ => ()) (fun n => hf n _) fun j k => hh j k _ _
    refine h1.trans_eq (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_)
    rw [sum_unit_words, sum_unit_words]
    have hw : scalarType.wordSign (fun _ : Fin j => ()) = 1 := Finset.prod_eq_one fun _ _ => rfl
    rw [hw, one_mul]
    rfl
  cluster := by
    intro j k _ _ f g a h hf hg ha0 ha hh
    show Tendsto (fun t => S (j + k) (h t)) atTop (𝓝 (S j (timeReflect f) * S k g))
    rw [hS.reflection_invariant j f (vanishesAtCoincidence_of_positiveTimeOrdered hf)]
    exact hS.cluster j k f g a h hf hg ha0 ha hh

theorem connectedTwoPointAt_toFamily {S : Hierarchy} (hS : OSAxioms S)
    (h : HasConnectedTwoPoint S) : ConnectedTwoPointAt S.toFamily () := by
  obtain ⟨f, g, hc, hpos, hg, hne⟩ := h
  refine ⟨f, g, hc, hpos, hg, ?_⟩
  show S (1 + 1) g ≠ S 1 (timeReflect f) * S 1 f
  rw [hS.reflection_invariant 1 f fun _ ⟨i, j, hij, _⟩ => absurd (Subsingleton.elim i j) hij]
  exact hne

theorem FamilyReconstruction.oneField (hrec : FamilyReconstruction) (S : Hierarchy) (Δ : ℝ)
    (hΔ : 0 < Δ) (hS : OSAxioms S) (hgap : HasExponentialClustering S Δ)
    (hconnected : HasConnectedTwoPoint S) : HasReconstructedTheory S Δ :=
  (hrec Unit scalarType S.toFamily Δ hΔ (familyOSAxioms_toFamily hS)
    (hasExponentialClustering_toFamily hS hgap)
      ⟨(), connectedTwoPointAt_toFamily hS hconnected⟩).toTheory

end oneField

end PhysProof.OSSchwartz

assert_pure_kernel PhysProof.OSSchwartz.sign_eq_neg_one_of_neg
assert_pure_kernel PhysProof.OSSchwartz.not_connectedFourPointAt_of_shifted_gaussian
assert_pure_kernel PhysProof.OSSchwartz.hasExponentialClustering_toFamily
assert_pure_kernel PhysProof.OSSchwartz.HasReconstructedFamily.toTheory
assert_pure_kernel PhysProof.OSSchwartz.OSAxioms.rotate_eq
assert_pure_kernel PhysProof.OSSchwartz.familyOSAxioms_toFamily
assert_pure_kernel PhysProof.OSSchwartz.FamilyReconstruction.oneField
