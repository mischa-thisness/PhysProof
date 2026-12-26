import PhysProof.Physics.QFT.Reconstruction.Theorem

/-! Pseudoscalar Copies of the Free Field — Several components that repeat one free field and change sign under reflections meet the hypotheses of the reconstruction, which tests its sign rules on a nontrivial tensor type. -/

noncomputable section

open MeasureTheory PhysProof.OSSchwartz Set Filter
open scoped SchwartzMap Topology

namespace PhysProof.Bridge.Pseudoscalar

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def alternation (n : ℕ) : ℝ := (-1) ^ (n / 2)

def wordWeight (v : ι → ℝ) {n : ℕ} (α : Fin n → ι) : ℝ := ∏ i, v (α i)

omit [Fintype ι] [DecidableEq ι] in
theorem wordWeight_append (v : ι → ℝ) {j k : ℕ} (α : Fin j → ι) (β : Fin k → ι) :
    wordWeight v (Fin.append α β) = wordWeight v α * wordWeight v β := by
  simp [wordWeight, Fin.prod_univ_add]

def signedFamily (S : Hierarchy) (v : ι → ℝ) : Family ι := fun n α => (wordWeight v α * alternation n) • S n

theorem abs_alternation (n : ℕ) : |alternation n| = 1 := by simp [alternation, abs_pow]

theorem alternation_add_of_even {j k : ℕ} (hj : Even j) (hk : Even k) : alternation (j + k) = alternation j * alternation k := by
  obtain ⟨a, rfl⟩ := hj; obtain ⟨b, rfl⟩ := hk
  unfold alternation
  rw [show (a + a + (b + b)) / 2 = a + b by omega, show (a + a) / 2 = a by omega,
    show (b + b) / 2 = b by omega, pow_add]

theorem neg_one_pow_mul_alternation {j k : ℕ} (h : Even (j + k)) : (-1) ^ j * alternation (j + k) = alternation j * alternation k := by
  rcases Nat.even_or_odd j with hj | hj
  · rw [hj.neg_one_pow, one_mul]
    exact alternation_add_of_even hj ((Nat.even_add.mp h).mp hj)
  · have hk : Odd k := by
      rw [← Nat.not_even_iff_odd] at hj ⊢
      exact fun hk => hj ((Nat.even_add.mp h).mpr hk)
    obtain ⟨a, rfl⟩ := hj; obtain ⟨b, rfl⟩ := hk
    unfold alternation
    rw [show (2 * a + 1 + (2 * b + 1)) / 2 = a + b + 1 by omega, show (2 * a + 1) / 2 = a by omega,
      show (2 * b + 1) / 2 = b by omega]
    have h2 : ((-1:ℝ)) ^ (2 * a + 1) = -1 := Odd.neg_one_pow ⟨a, rfl⟩
    rw [h2, pow_succ, pow_add]; ring

variable {S : Hierarchy} {v : ι → ℝ} {T : TensorType ι}

omit [DecidableEq ι] in
theorem positiveTimeOrdered_sum {n : ℕ} (c : ℝ) (w : (Fin n → ι) → ℝ) (f : (Fin n → ι) → Test n)
    (hf : ∀ α, PositiveTimeOrdered (f α)) : PositiveTimeOrdered (c • ∑ α, w α • f α) := by
  have hx : ∀ x, (c • ∑ α, w α • f α) x = c * ∑ α, w α * f α x := fun x => by
    simp
  refine ⟨fun x h => ?_, fun x h i j hij => ?_⟩
  · rw [hx]; simp [fun α => (hf α).1 x h]
  · rw [hx] at h
    obtain ⟨α, -, hα⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
    exact (hf α).2 x (right_ne_zero_of_mul hα) i j hij

theorem sign_mul_weight (hv : ∀ R i, ∑ j, T.rep R i j * v j = (R : Matrix (Fin 4) (Fin 4) ℝ).det * v i) (i : ι) :
    T.sign i * v i = - v i := by
  have h := hv timeReflection i
  rw [T.rep_timeReflection timeReflection rfl, det_timeReflection] at h
  simpa [Matrix.diagonal_apply] using h

theorem signedFamily_axioms (hS : OSAxioms S) (hodd : ∀ n, ¬ Even n → S n = 0)
    (hv : ∀ R i, ∑ j, T.rep R i j * v j = (R : Matrix (Fin 4) (Fin 4) ℝ).det * v i) :
    FamilyOSAxioms T (signedFamily S v) where
  normalized α f := by
    show (wordWeight v α * alternation 0) * S 0 f = f 0
    simp [wordWeight, alternation, hS.normalized f]
  linear_growth := by
    obtain ⟨r, a, b, h⟩ := hS.linear_growth
    let M := ∑ i, |v i|
    have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine ⟨r, |a| * Real.exp M, b + 1, fun n α f hf => ?_⟩
    have h1 : |wordWeight v α| ≤ M ^ n := by
      rw [wordWeight, Finset.abs_prod]
      refine (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ =>
        Finset.single_le_sum (f := fun i => |v i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (α i))).trans_eq ?_
      simp [M]
    have h2 : M ^ n ≤ Real.exp M * n.factorial := by
      have := Real.pow_div_factorial_le_exp M hM n
      rwa [div_le_iff₀ (by positivity)] at this
    have h3 : |S n f| ≤ |a| * (n.factorial : ℝ) ^ b * schwartzSize (n * r) f :=
      (h n f hf).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self a)
        (by positivity)) (schwartzSize_nonneg _ _))
    show |(wordWeight v α * alternation n) * S n f| ≤ _
    rw [abs_mul, abs_mul, abs_alternation, mul_one]
    calc |wordWeight v α| * |S n f| ≤ (Real.exp M * n.factorial) * (|a| * (n.factorial : ℝ) ^ b * schwartzSize (n * r) f) :=
          mul_le_mul (h1.trans h2) h3 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  translation_invariant n α a f hf := congrArg ((wordWeight v α * alternation n) * ·) (hS.translation_invariant n a f hf)
  rotation_covariant n R α f g hf hg := by
    show (wordWeight v α * alternation n) * S n g = ∑ β : Fin n → ι, (∏ i, T.rep R (α i) (β i)) * ((wordWeight v β * alternation n) * S n f)
    rw [hS.rotate_eq R hf hg]
    have h1 : ∑ β : Fin n → ι, (∏ i, T.rep R (α i) (β i)) * wordWeight v β =
        (R : Matrix (Fin 4) (Fin 4) ℝ).det ^ n * wordWeight v α := by
      simp only [wordWeight, ← Finset.prod_mul_distrib]
      rw [← Fintype.prod_sum fun (i : Fin n) (j : ι) => T.rep R (α i) j * v j]
      simp [hv, Finset.prod_mul_distrib]
    have h2 : ∑ β : Fin n → ι, (∏ i, T.rep R (α i) (β i)) * ((wordWeight v β * alternation n) * S n f) =
        (∑ β : Fin n → ι, (∏ i, T.rep R (α i) (β i)) * wordWeight v β) * (alternation n * S n f) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h2, h1]
    by_cases hn : Even n
    · have hdet : (R : Matrix (Fin 4) (Fin 4) ℝ).det ^ n = 1 := by
        have h := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff' _ _).mp R.property)
        rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
        obtain ⟨a, rfl⟩ := hn
        rw [pow_add, ← mul_pow, h, one_pow]
      rw [hdet]; ring
    · simp [hodd n hn]
  permutation_invariant n σ α f hf := by
    show (wordWeight v α * alternation n) * S n _ = (wordWeight v (fun i => α (σ.symm i)) * alternation n) * S n f
    rw [hS.permutation_invariant n σ f hf]
    congr 2
    exact (Equiv.prod_comp σ.symm fun i => v (α i)).symm
  reflection_positive N f h hf hh := by
    have h0 := hS.reflection_positive N (fun n => alternation n • ∑ α, wordWeight v α • f n α)
      (fun j k => (alternation j * alternation k) • ∑ α, ∑ β, (wordWeight v α * wordWeight v β) • h j k α β)
      (fun n => positiveTimeOrdered_sum _ _ _ (hf n)) fun j k x => ?_
    · refine h0.trans_eq (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_)
      have hw : ∀ α : Fin j → ι, T.wordSign α * wordWeight v α = (-1) ^ j * wordWeight v α := fun α => by
        simp only [TensorType.wordSign, wordWeight, ← Finset.prod_mul_distrib, sign_mul_weight hv]
        rw [Finset.prod_neg]; simp
      by_cases hn : Even (j + k)
      · rw [map_smul, map_sum, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ => ?_
        show _ = T.wordSign α * ((wordWeight v (Fin.append α β) * alternation (j + k)) * S (j + k) (h j k α β))
        rw [map_smul, smul_eq_mul, wordWeight_append, ← neg_one_pow_mul_alternation hn]
        linear_combination (-(wordWeight v β * alternation (j + k) * S (j + k) (h j k α β))) * hw α
      · have hz : signedFamily S v (j + k) = 0 := by funext α; simp [signedFamily, hodd _ hn]
        simp [hodd _ hn, hz]
    · have h3 := fun α β => hh j k α β x
      simp only [smul_apply, sum_apply, smul_eq_mul, h3]
      rw [show (alternation j * ∑ α, wordWeight v α * f j α (timeReflectConfig j (firstPoints x))) *
        (alternation k * ∑ β, wordWeight v β * f k β (lastPoints x)) = (alternation j * alternation k) *
          ((∑ α, wordWeight v α * f j α (timeReflectConfig j (firstPoints x))) *
            ∑ β, wordWeight v β * f k β (lastPoints x)) by ring, Finset.sum_mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
  cluster j k α β f g a h hf hg ha0 ha hh := by
    have h1 := hS.cluster j k f g a h hf hg ha0 ha hh
    have h2 := h1.const_mul (wordWeight v α * wordWeight v β * alternation (j + k))
    refine (h2.congr fun t => ?_).trans_eq (congrArg _ ?_)
    · show _ = (wordWeight v (Fin.append α β) * alternation (j + k)) * S (j + k) (h t)
      rw [wordWeight_append]
    · show _ = ((wordWeight v α * alternation j) * S j (timeReflect f)) * ((wordWeight v β * alternation k) * S k g)
      rw [hS.reflection_invariant j f (vanishesAtCoincidence_of_positiveTimeOrdered hf)]
      by_cases hj : Even j
      · by_cases hk : Even k
        · rw [alternation_add_of_even hj hk]; ring
        · simp [hodd k hk]
      · simp [hodd j hj]

omit [Fintype ι] [DecidableEq ι] in
theorem signedFamily_clustering (hS : OSAxioms S) (hodd : ∀ n, ¬ Even n → S n = 0) {Δ : ℝ}
    (h : HasExponentialClustering S Δ) : FamilyExponentialClustering (signedFamily S v) Δ := by
  intro j k α β f g hf hg
  obtain ⟨C, hC⟩ := h j k f g hf hg
  refine ⟨|wordWeight v α * wordWeight v β| * C, fun t u ht hu => ?_⟩
  show |(wordWeight v (Fin.append α β) * alternation (j + k)) * S (j + k) u -
    ((wordWeight v α * alternation j) * S j (timeReflect f)) * ((wordWeight v β * alternation k) * S k g)| ≤ _
  rw [wordWeight_append, hS.reflection_invariant j f (vanishesAtCoincidence_of_positiveTimeOrdered hf)]
  have h1 : (wordWeight v α * wordWeight v β * alternation (j + k)) * S (j + k) u -
    ((wordWeight v α * alternation j) * S j f) * ((wordWeight v β * alternation k) * S k g) =
      (wordWeight v α * wordWeight v β * alternation (j + k)) * (S (j + k) u - S j f * S k g) := by
    by_cases hj : Even j
    · by_cases hk : Even k
      · rw [alternation_add_of_even hj hk]; ring
      · simp [hodd k hk]
    · simp [hodd j hj]
  rw [h1, abs_mul, abs_mul, abs_alternation, mul_one, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC t u ht hu) (abs_nonneg _)

omit [Fintype ι] [DecidableEq ι] in
theorem signedFamily_connected (hodd : ∀ n, ¬ Even n → S n = 0) (hc : HasConnectedTwoPoint S) {i : ι} (hi : v i ≠ 0) :
    ConnectedTwoPointAt (signedFamily S v) i := by
  obtain ⟨f, h, h1, h2, h3, h4⟩ := hc
  refine ⟨f, h, h1, h2, h3, ?_⟩
  have ho := hodd 1 (by decide)
  show (wordWeight v (fun _ : Fin 2 => i) * alternation 2) * S (1 + 1) h ≠ ((_ * alternation 1) * S 1 _) * ((_ * alternation 1) * S 1 _)
  rw [ho] at h4 ⊢
  simp [wordWeight, alternation, hi] at h4 ⊢
  exact h4

theorem freeField_odd {m : ℝ} (hm : 0 < m) (n : ℕ) (hn : ¬ Even n) : FreeSchwinger.hierarchy m hm n = 0 := by
  have hw : ∀ (N : ℕ) (C : Fin n → Fin n → ℝ), (∀ a b, C a b = C b a) → ∀ s : Finset (Fin n), s.card = N →
      ¬ Even N → WickPairing.wick C s = 0 := by
    intro N C hC
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro s hs hN
      obtain ⟨a, ha⟩ : s.Nonempty := Finset.card_pos.mp (hs ▸ Nat.pos_of_ne_zero fun h => hN (h ▸ Even.zero))
      rw [WickPairing.wick_eq_sum hC ha]
      refine Finset.sum_eq_zero fun b hb => ?_
      have h1 := Finset.card_erase_add_one ha
      have h2 := Finset.card_erase_add_one hb
      rw [ih (N - 2) (by omega) ((s.erase a).erase b) (by omega) ?_, mul_zero]
      intro h; apply hN
      have : N = N - 2 + 2 := by omega
      rw [this]; exact h.add even_two
  ext f
  rw [FreeSchwinger.hierarchy_apply]
  simp [FreeSchwinger.density, hw n _ (FreeSchwinger.pointKernel_comm _) Finset.univ (by simp) hn]

def pseudoscalarType (ι : Type) [Fintype ι] [DecidableEq ι] : TensorType ι where
  rep := { toFun := fun R => Matrix.diagonal fun _ => (R : Matrix (Fin 4) (Fin 4) ℝ).det
           map_one' := by simp
           map_mul' := fun R Q => by simp [Matrix.diagonal_mul_diagonal] }
  continuous_rep := by
    show Continuous fun R : Rotation => Matrix.diagonal fun _ : ι => (R : Matrix (Fin 4) (Fin 4) ℝ).det
    exact Continuous.matrix_diagonal (continuous_pi fun _ => continuous_subtypeVal.matrix_det)
  sign := fun _ => -1
  sign_eq := fun _ => Or.inr rfl
  rep_timeReflection := fun R hR => by
    have : R = OSSchwartz.timeReflection := Subtype.ext hR
    subst this
    show Matrix.diagonal _ = _
    rw [det_timeReflection]

theorem pseudoscalar_hypotheses [Nonempty ι] {m : ℝ} (hm : 0 < m) :
    FamilyOSAxioms (pseudoscalarType ι) (signedFamily (FreeSchwinger.hierarchy m hm) fun _ : ι => 1) ∧
      FamilyExponentialClustering (signedFamily (FreeSchwinger.hierarchy m hm) fun _ : ι => 1) m ∧
      ∀ i, ConnectedTwoPointAt (signedFamily (FreeSchwinger.hierarchy m hm) fun _ : ι => 1) i :=
  have h := FreeSchwinger.freeField_meets_reconstruction_hypotheses m hm
  ⟨signedFamily_axioms h.1 (freeField_odd hm) fun R i => by
      simp [pseudoscalarType, Matrix.diagonal_apply],
    signedFamily_clustering h.1 (freeField_odd hm) h.2.1,
    fun _ => signedFamily_connected (freeField_odd hm) h.2.2 one_ne_zero⟩

theorem pseudoscalar_reconstruction [Nonempty ι] {m : ℝ} (hm : 0 < m) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (qft : WightmanTheory ι H), IsReconstruction (pseudoscalarType ι)
        (signedFamily (FreeSchwinger.hierarchy m hm) fun _ => 1) m qft :=
  have h := pseudoscalar_hypotheses (ι := ι) hm
  exists_reconstruction _ _ m hm h.1 h.2.1 ⟨Classical.arbitrary ι, h.2.2 _⟩

end PhysProof.Bridge.Pseudoscalar

end
