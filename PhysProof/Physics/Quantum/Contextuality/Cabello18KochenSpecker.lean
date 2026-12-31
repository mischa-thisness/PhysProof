import PhysProof.QuantumInfo.MState
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel
import PhysProof.Foundations.Metatheory.StatementCoupling

/-! Cabello-Estebaranz-Garcia-Alcaine 18-Vector Kochen-Specker Theorem — If every orthogonal tetrad of four rays must receive exactly one 1, no noncontextual 0/1 assignment exists on these 18 rays in R^4; contextual models remain open. -/

open scoped BigOperators ComplexOrder Matrix

namespace PhysProof.Quantum.Contextuality.Cabello18

def rayInt (i : Fin 18) : Fin 4 → ℤ :=
  match i.val with
  | 0 => ![0, 0, 0, 1]
  | 1 => ![0, 0, 1, 0]
  | 2 => ![1, 1, 0, 0]
  | 3 => ![1, -1, 0, 0]
  | 4 => ![0, 1, 0, 0]
  | 5 => ![1, 0, 1, 0]
  | 6 => ![1, 0, -1, 0]
  | 7 => ![1, -1, 1, -1]
  | 8 => ![1, -1, -1, 1]
  | 9 => ![0, 0, 1, 1]
  | 10 => ![1, 1, 1, 1]
  | 11 => ![0, 1, 0, -1]
  | 12 => ![1, 0, 0, 1]
  | 13 => ![1, 0, 0, -1]
  | 14 => ![0, 1, -1, 0]
  | 15 => ![1, 1, -1, 1]
  | 16 => ![1, 1, 1, -1]
  | _ => ![-1, 1, 1, 1]

def tetrad (b : Fin 9) : Fin 4 → Fin 18 :=
  match b.val with
  | 0 => ![0, 1, 2, 3]
  | 1 => ![0, 4, 5, 6]
  | 2 => ![7, 8, 2, 9]
  | 3 => ![7, 10, 6, 11]
  | 4 => ![1, 4, 12, 13]
  | 5 => ![8, 10, 13, 14]
  | 6 => ![15, 16, 3, 9]
  | 7 => ![15, 17, 5, 11]
  | _ => ![16, 17, 12, 14]

def rayReal (i : Fin 18) : Fin 4 → ℝ :=
  fun a => (rayInt i a : ℝ)

def rayComplex (i : Fin 18) : Fin 4 → ℂ :=
  fun a => (rayInt i a : ℂ)

def rayNormSq (i : Fin 18) : ℝ :=
  rayReal i ⬝ᵥ rayReal i

noncomputable def rayProjector (i : Fin 18) : Matrix (Fin 4) (Fin 4) ℂ :=
  ((rayNormSq i : ℂ)⁻¹) • Matrix.vecMulVec (rayComplex i) (star (rayComplex i))

noncomputable def bornProb (ρ : MState (Fin 4)) (i : Fin 18) : ℝ :=
  (Matrix.trace (ρ.m * rayProjector i)).re

def IsKSColoringOn (S : Finset (Fin 9)) (val : Fin 18 → Bool) : Prop :=
  ∀ b ∈ S, ∃! k : Fin 4, val (tetrad b k) = true

private lemma star_rayComplex (i : Fin 18) :
    star (rayComplex i) = rayComplex i := by
  funext a
  simp [rayComplex]

private lemma rayReal_dot_eq_int (i j : Fin 18) :
    rayReal i ⬝ᵥ rayReal j = ((rayInt i ⬝ᵥ rayInt j : ℤ) : ℝ) := by
  simp [rayReal, dotProduct]

private lemma rayComplex_dot_eq_real (i j : Fin 18) :
    rayComplex i ⬝ᵥ rayComplex j = ((rayReal i ⬝ᵥ rayReal j : ℝ) : ℂ) := by
  simp [rayComplex, rayReal, dotProduct]

private lemma rayInt_normSq_pos (i : Fin 18) : 0 < rayInt i ⬝ᵥ rayInt i := by
  revert i
  decide

private lemma rayNormSq_pos (i : Fin 18) : 0 < rayNormSq i := by
  rw [rayNormSq, rayReal_dot_eq_int]
  exact Int.cast_pos.mpr (rayInt_normSq_pos i)

private lemma rayReal_ne_zero (i : Fin 18) : rayReal i ≠ 0 := by
  intro h
  have hpos := rayNormSq_pos i
  rw [rayNormSq, h, zero_dotProduct] at hpos
  exact lt_irrefl 0 hpos

private lemma rayInt_noncollinear_minor (i j : Fin 18) (hij : i ≠ j) :
    ∃ a b : Fin 4, rayInt i a * rayInt j b ≠ rayInt i b * rayInt j a := by
  revert i j hij
  decide

private lemma rayReal_noncollinear (i j : Fin 18) (hij : i ≠ j) (c : ℝ) :
    rayReal i ≠ c • rayReal j := by
  intro h
  obtain ⟨a, b, hab⟩ := rayInt_noncollinear_minor i j hij
  have ha : rayReal i a = c * rayReal j a := congrFun h a
  have hb : rayReal i b = c * rayReal j b := congrFun h b
  have heq : ((rayInt i a * rayInt j b : ℤ) : ℝ) = ((rayInt i b * rayInt j a : ℤ) : ℝ) := by
    push_cast
    change rayReal i a * rayReal j b = rayReal i b * rayReal j a
    rw [ha, hb]
    ring
  exact hab (Int.cast_injective heq)

private lemma rayNormSq_smul_rayProjector_mulVec (i j : Fin 18) :
    (rayNormSq i : ℂ) • (rayProjector i *ᵥ rayComplex j) =
      (rayComplex i ⬝ᵥ rayComplex j) • rayComplex i := by
  have hne : (rayNormSq i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (rayNormSq_pos i).ne'
  funext a
  simp only [rayProjector, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, star_rayComplex]
  rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => by ring

private lemma rayProjector_mulVec_self (i : Fin 18) :
    rayProjector i *ᵥ rayComplex i = rayComplex i := by
  have hne : (rayNormSq i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (rayNormSq_pos i).ne'
  have h := rayNormSq_smul_rayProjector_mulVec i i
  rw [rayComplex_dot_eq_real, ← rayNormSq] at h
  funext a
  exact mul_left_cancel₀ hne (congrFun h a)

private lemma rayProjector_ne_of_ne (i j : Fin 18) (hij : i ≠ j) :
    rayProjector i ≠ rayProjector j := by
  intro h
  have h1 : (rayNormSq j : ℂ) • rayComplex i =
      (rayComplex j ⬝ᵥ rayComplex i) • rayComplex j := by
    calc (rayNormSq j : ℂ) • rayComplex i
      _ = (rayNormSq j : ℂ) • (rayProjector i *ᵥ rayComplex i) := by
        rw [rayProjector_mulVec_self i]
      _ = (rayNormSq j : ℂ) • (rayProjector j *ᵥ rayComplex i) := by rw [h]
      _ = (rayComplex j ⬝ᵥ rayComplex i) • rayComplex j :=
        rayNormSq_smul_rayProjector_mulVec j i
  have hpos : 0 < rayNormSq j := rayNormSq_pos j
  have hcol : rayReal i = ((rayReal j ⬝ᵥ rayReal i) / rayNormSq j) • rayReal j := by
    funext a
    have ha := congrArg Complex.re (congrFun h1 a)
    rw [rayComplex_dot_eq_real] at ha
    have ha' : rayNormSq j * rayReal i a = (rayReal j ⬝ᵥ rayReal i) * rayReal j a := by
      simpa [rayComplex, rayReal, Pi.smul_apply, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im] using ha
    simp only [Pi.smul_apply, smul_eq_mul]
    have hne : rayNormSq j ≠ 0 := hpos.ne'
    field_simp [hne]
    linarith
  exact rayReal_noncollinear i j hij ((rayReal j ⬝ᵥ rayReal i) / rayNormSq j) hcol

private lemma rayProjector_posSemidef (i : Fin 18) :
    (rayProjector i).PosSemidef := by
  have hnn : 0 ≤ (rayNormSq i)⁻¹ := inv_nonneg.mpr (rayNormSq_pos i).le
  have hsmul : ((rayNormSq i : ℂ)⁻¹) = (((rayNormSq i)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_inv]
  rw [rayProjector, hsmul]
  exact (Matrix.PosSemidef.outer_self_conj (rayComplex i)).smul
    (Complex.zero_le_real.mpr hnn)

private lemma rayProjector_idemp (i : Fin 18) :
    rayProjector i * rayProjector i = rayProjector i := by
  have hne : (rayNormSq i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (rayNormSq_pos i).ne'
  ext a b
  simp only [Matrix.mul_apply, rayProjector, Matrix.smul_apply, Matrix.vecMulVec_apply,
    star_rayComplex, smul_eq_mul]
  have hsum : (∑ c : Fin 4,
      (rayNormSq i : ℂ)⁻¹ * (rayComplex i a * rayComplex i c) *
        ((rayNormSq i : ℂ)⁻¹ * (rayComplex i c * rayComplex i b))) =
      (rayNormSq i : ℂ)⁻¹ * (rayNormSq i : ℂ)⁻¹ *
        (rayComplex i ⬝ᵥ rayComplex i) * (rayComplex i a * rayComplex i b) := by
    simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => by ring
  rw [hsum, rayComplex_dot_eq_real, ← rayNormSq]
  have hc : (rayNormSq i : ℂ)⁻¹ * (rayNormSq i : ℂ) = 1 := inv_mul_cancel₀ hne
  calc (rayNormSq i : ℂ)⁻¹ * (rayNormSq i : ℂ)⁻¹ * (rayNormSq i : ℂ) *
        (rayComplex i a * rayComplex i b)
    _ = (rayNormSq i : ℂ)⁻¹ * ((rayNormSq i : ℂ)⁻¹ * (rayNormSq i : ℂ)) *
        (rayComplex i a * rayComplex i b) := by ring
    _ = (rayNormSq i : ℂ)⁻¹ * (rayComplex i a * rayComplex i b) := by rw [hc, mul_one]

private lemma rayProjector_trace (i : Fin 18) :
    Matrix.trace (rayProjector i) = 1 := by
  have hne : (rayNormSq i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (rayNormSq_pos i).ne'
  simp only [Matrix.trace, Matrix.diag, rayProjector, Matrix.smul_apply,
    Matrix.vecMulVec_apply, star_rayComplex, smul_eq_mul, ← Finset.mul_sum]
  change (rayNormSq i : ℂ)⁻¹ * (rayComplex i ⬝ᵥ rayComplex i) = 1
  rw [rayComplex_dot_eq_real, ← rayNormSq, inv_mul_cancel₀ hne]

private lemma rayProjector_mul_eq_zero_of_dot_zero {i j : Fin 18}
    (hdot : rayReal i ⬝ᵥ rayReal j = 0) :
    rayProjector i * rayProjector j = 0 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.zero_apply, rayProjector, Matrix.smul_apply,
    Matrix.vecMulVec_apply, star_rayComplex, smul_eq_mul]
  have hsum : (∑ c : Fin 4,
      (rayNormSq i : ℂ)⁻¹ * (rayComplex i a * rayComplex i c) *
        ((rayNormSq j : ℂ)⁻¹ * (rayComplex j c * rayComplex j b))) =
      (rayNormSq i : ℂ)⁻¹ * (rayNormSq j : ℂ)⁻¹ *
        (rayComplex i ⬝ᵥ rayComplex j) * (rayComplex i a * rayComplex j b) := by
    simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => by ring
  rw [hsum, rayComplex_dot_eq_real, hdot]
  simp

private lemma tetrad_injective (b : Fin 9) : Function.Injective (tetrad b) := by
  intro k l h
  revert b k l h
  decide

private lemma tetrad_int_orthogonal (b : Fin 9) (k l : Fin 4) (hkl : k ≠ l) :
    rayInt (tetrad b k) ⬝ᵥ rayInt (tetrad b l) = 0 := by
  revert b k l hkl
  decide

private lemma tetrad_real_orthogonal (b : Fin 9) (k l : Fin 4) (hkl : k ≠ l) :
    rayReal (tetrad b k) ⬝ᵥ rayReal (tetrad b l) = 0 := by
  rw [rayReal_dot_eq_int, tetrad_int_orthogonal b k l hkl, Int.cast_zero]

private lemma rayInt_weight_mul (i : Fin 18) :
    (rayInt i ⬝ᵥ rayInt i) *
      (if rayInt i ⬝ᵥ rayInt i = 1 then (4 : ℤ)
       else if rayInt i ⬝ᵥ rayInt i = 2 then 2 else 1) = 4 := by
  revert i
  decide

private lemma tetrad_weighted_sum (b : Fin 9) (a c : Fin 4) :
    ∑ k : Fin 4,
      (if rayInt (tetrad b k) ⬝ᵥ rayInt (tetrad b k) = 1 then (4 : ℤ)
       else if rayInt (tetrad b k) ⬝ᵥ rayInt (tetrad b k) = 2 then 2 else 1) *
        (rayInt (tetrad b k) a * rayInt (tetrad b k) c) =
      if a = c then 4 else 0 := by
  revert b a c
  decide

private lemma tetrad_projector_sum (b : Fin 9) :
    ∑ k : Fin 4, rayProjector (tetrad b k) = 1 := by
  ext a c
  have h4 : (4 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h4
  rw [Matrix.sum_apply, Finset.mul_sum]
  have hterm : ∀ k : Fin 4,
      (4 : ℂ) * rayProjector (tetrad b k) a c =
        (((if rayInt (tetrad b k) ⬝ᵥ rayInt (tetrad b k) = 1 then (4 : ℤ)
           else if rayInt (tetrad b k) ⬝ᵥ rayInt (tetrad b k) = 2 then 2 else 1) *
          (rayInt (tetrad b k) a * rayInt (tetrad b k) c) : ℤ) : ℂ) := by
    intro k
    set i := tetrad b k
    set w : ℤ := if rayInt i ⬝ᵥ rayInt i = 1 then 4
      else if rayInt i ⬝ᵥ rayInt i = 2 then 2 else 1
    have hw : (rayNormSq i : ℂ) * (w : ℂ) = 4 := by
      have h := congrArg (fun z : ℤ => (z : ℂ)) (rayInt_weight_mul i)
      simpa [rayNormSq, rayReal_dot_eq_int, w] using h
    have hne : (rayNormSq i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (rayNormSq_pos i).ne'
    simp only [rayProjector, Matrix.smul_apply, Matrix.vecMulVec_apply,
      star_rayComplex, smul_eq_mul, rayComplex]
    have h4inv : (4 : ℂ) * (rayNormSq i : ℂ)⁻¹ = (w : ℂ) := by
      rw [← hw]
      field_simp [hne]
    push_cast
    calc (4 : ℂ) * ((rayNormSq i : ℂ)⁻¹ * ((rayInt i a : ℂ) * (rayInt i c : ℂ)))
      _ = ((4 : ℂ) * (rayNormSq i : ℂ)⁻¹) * ((rayInt i a : ℂ) * (rayInt i c : ℂ)) := by ring
      _ = (w : ℂ) * ((rayInt i a : ℂ) * (rayInt i c : ℂ)) := by rw [h4inv]
  simp_rw [hterm]
  rw [← Int.cast_sum, tetrad_weighted_sum b a c]
  by_cases hac : a = c <;> simp [hac, Matrix.one_apply]

private lemma ray_tetrad_incidence (i : Fin 18) :
    (Finset.univ.filter (fun b : Fin 9 => ∃ k : Fin 4, tetrad b k = i)).card = 2 := by
  revert i
  decide

private lemma ray_pair_incidence_sum (i : Fin 18) :
    ∑ b : Fin 9, ∑ k : Fin 4, (if tetrad b k = i then (1 : ℕ) else 0) = 2 := by
  revert i
  decide

private lemma no_ks_coloring_univ :
    ¬ ∃ val : Fin 18 → Bool, IsKSColoringOn Finset.univ val := by
  rintro ⟨val, hval⟩
  have hLHS :
      (∑ b : Fin 9, ∑ k : Fin 4, if val (tetrad b k) = true then (1 : ℕ) else 0) = 9 := by
    have hrow : ∀ b : Fin 9,
        (∑ k : Fin 4, if val (tetrad b k) = true then (1 : ℕ) else 0) = 1 := by
      intro b
      obtain ⟨k₀, hk₀, huniq⟩ := hval b (Finset.mem_univ b)
      rw [Finset.sum_eq_single k₀]
      · simp [hk₀]
      · intro k _ hkne
        have hfalse : val (tetrad b k) ≠ true := fun ht => hkne (huniq k ht)
        simp [hfalse]
      · intro hmem
        exact absurd (Finset.mem_univ k₀) hmem
    simp [hrow]
  have hRHS :
      (∑ b : Fin 9, ∑ k : Fin 4, if val (tetrad b k) = true then (1 : ℕ) else 0) =
        2 * ∑ i : Fin 18, if val i = true then (1 : ℕ) else 0 := by
    have hsplit : ∀ (b : Fin 9) (k : Fin 4),
        (if val (tetrad b k) = true then (1 : ℕ) else 0) =
          ∑ i : Fin 18, (if tetrad b k = i then (1 : ℕ) else 0) *
            (if val i = true then (1 : ℕ) else 0) := by
      intro b k
      rw [Finset.sum_eq_single (tetrad b k)]
      · simp
      · intro i _ hne
        have hne' : tetrad b k ≠ i := Ne.symm hne
        simp [hne']
      · intro hmem
        exact absurd (Finset.mem_univ (tetrad b k)) hmem
    simp_rw [hsplit]
    calc ∑ b : Fin 9, ∑ k : Fin 4, ∑ i : Fin 18,
          (if tetrad b k = i then (1 : ℕ) else 0) * (if val i = true then (1 : ℕ) else 0)
      _ = ∑ b : Fin 9, ∑ i : Fin 18, ∑ k : Fin 4,
          (if tetrad b k = i then (1 : ℕ) else 0) * (if val i = true then (1 : ℕ) else 0) := by
        refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
      _ = ∑ i : Fin 18, ∑ b : Fin 9, ∑ k : Fin 4,
          (if tetrad b k = i then (1 : ℕ) else 0) * (if val i = true then (1 : ℕ) else 0) :=
        Finset.sum_comm
      _ = ∑ i : Fin 18,
          (∑ b : Fin 9, ∑ k : Fin 4, if tetrad b k = i then (1 : ℕ) else 0) *
            (if val i = true then (1 : ℕ) else 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp_rw [← Finset.sum_mul]
      _ = 2 * ∑ i : Fin 18, if val i = true then (1 : ℕ) else 0 := by
        simp_rw [ray_pair_incidence_sum, ← Finset.mul_sum]
  omega

theorem cabello18_no_noncontextual_value_assignment :
    (∀ i : Fin 18, rayReal i ≠ 0 ∧ 0 < rayNormSq i) ∧
    (∀ i j : Fin 18, i ≠ j →
      (∀ c : ℝ, rayReal i ≠ c • rayReal j) ∧ rayProjector i ≠ rayProjector j) ∧
    (∀ i : Fin 18,
      (rayProjector i).IsHermitian ∧
      (rayProjector i).PosSemidef ∧
      rayProjector i * rayProjector i = rayProjector i ∧
      Matrix.trace (rayProjector i) = 1) ∧
    (∀ b : Fin 9,
      Function.Injective (tetrad b) ∧
      (∀ k l : Fin 4, k ≠ l → rayReal (tetrad b k) ⬝ᵥ rayReal (tetrad b l) = 0) ∧
      (∀ k l : Fin 4, k ≠ l → rayProjector (tetrad b k) * rayProjector (tetrad b l) = 0) ∧
      (∑ k : Fin 4, rayProjector (tetrad b k) = 1)) ∧
    (∀ i : Fin 18,
      (Finset.univ.filter (fun b : Fin 9 => ∃ k : Fin 4, tetrad b k = i)).card = 2) ∧
    (¬ ∃ val : Fin 18 → Bool, IsKSColoringOn Finset.univ val) := by
  refine ⟨fun i => ⟨rayReal_ne_zero i, rayNormSq_pos i⟩,
    fun i j hij => ⟨rayReal_noncollinear i j hij, rayProjector_ne_of_ne i j hij⟩,
    fun i => ⟨(rayProjector_posSemidef i).isHermitian, rayProjector_posSemidef i,
      rayProjector_idemp i, rayProjector_trace i⟩,
    fun b => ⟨tetrad_injective b, tetrad_real_orthogonal b,
      fun k l hkl => rayProjector_mul_eq_zero_of_dot_zero (tetrad_real_orthogonal b k l hkl),
      tetrad_projector_sum b⟩,
    ray_tetrad_incidence, no_ks_coloring_univ⟩

private lemma trace_mul_rayProjector_mul_normSq (ρ : MState (Fin 4)) (i : Fin 18) :
    (rayNormSq i : ℂ) * Matrix.trace (ρ.m * rayProjector i) =
      star (rayComplex i) ⬝ᵥ (ρ.m *ᵥ rayComplex i) := by
  have hne : (rayNormSq i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (rayNormSq_pos i).ne'
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, rayProjector, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, dotProduct, Matrix.mulVec, Pi.star_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
  have hc : (rayNormSq i : ℂ) * (rayNormSq i : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hne
  calc (rayNormSq i : ℂ) *
        (ρ.m c a * ((rayNormSq i : ℂ)⁻¹ * (rayComplex i a * star (rayComplex i c))))
    _ = ((rayNormSq i : ℂ) * (rayNormSq i : ℂ)⁻¹) *
        (star (rayComplex i c) * (ρ.m c a * rayComplex i a)) := by ring
    _ = star (rayComplex i c) * (ρ.m c a * rayComplex i a) := by rw [hc, one_mul]

private lemma trace_mul_rayProjector_eq_bornProb_and_nonneg (ρ : MState (Fin 4)) (i : Fin 18) :
    Matrix.trace (ρ.m * rayProjector i) = (bornProb ρ i : ℂ) ∧ 0 ≤ bornProb ρ i := by
  have hpos : 0 < rayNormSq i := rayNormSq_pos i
  have hpsd : 0 ≤ star (rayComplex i) ⬝ᵥ (ρ.m *ᵥ rayComplex i) :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp ρ.psd).2 (rayComplex i)
  have hmul : (rayNormSq i : ℂ) * Matrix.trace (ρ.m * rayProjector i) =
      star (rayComplex i) ⬝ᵥ (ρ.m *ᵥ rayComplex i) :=
    trace_mul_rayProjector_mul_normSq ρ i
  have hre : 0 ≤ (star (rayComplex i) ⬝ᵥ (ρ.m *ᵥ rayComplex i)).re :=
    (Complex.le_def.mp hpsd).1
  have him : (star (rayComplex i) ⬝ᵥ (ρ.m *ᵥ rayComplex i)).im = 0 :=
    (Complex.le_def.mp hpsd).2.symm
  have hre_eq : rayNormSq i * (Matrix.trace (ρ.m * rayProjector i)).re =
      (star (rayComplex i) ⬝ᵥ (ρ.m *ᵥ rayComplex i)).re := by
    have h := congrArg Complex.re hmul
    simpa [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using h
  have him_eq : rayNormSq i * (Matrix.trace (ρ.m * rayProjector i)).im = 0 := by
    have h := congrArg Complex.im hmul
    rw [him] at h
    simpa [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] using h
  have htr_im : (Matrix.trace (ρ.m * rayProjector i)).im = 0 :=
    (mul_eq_zero.mp him_eq).resolve_left hpos.ne'
  have htr_re : 0 ≤ (Matrix.trace (ρ.m * rayProjector i)).re := by
    nlinarith
  refine ⟨?_, htr_re⟩
  apply Complex.ext
  · simp [bornProb]
  · simp [htr_im]

private lemma sum_bornProb_tetrad (ρ : MState (Fin 4)) (b : Fin 9) :
    ∑ k : Fin 4, bornProb ρ (tetrad b k) = 1 := by
  have hsum : ∑ k : Fin 4, Matrix.trace (ρ.m * rayProjector (tetrad b k)) =
      Matrix.trace (ρ.m * ∑ k : Fin 4, rayProjector (tetrad b k)) := by
    rw [Finset.mul_sum]
    simp only [Matrix.trace, Matrix.diag, Matrix.sum_apply]
    exact Finset.sum_comm
  have h1 : ∑ k : Fin 4, Matrix.trace (ρ.m * rayProjector (tetrad b k)) = 1 := by
    rw [hsum, tetrad_projector_sum b, Matrix.mul_one, ρ.trace_m]
  have hre := congrArg Complex.re h1
  simpa [bornProb, Complex.re_sum] using hre

private lemma pure_expectation_eq_trace (ψ : Ket (Fin 4)) (i : Fin 18) :
    star ψ.vec ⬝ᵥ (rayProjector i *ᵥ ψ.vec) =
      Matrix.trace ((MState.pure ψ).m * rayProjector i) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    MState.pure_apply, Ket.apply, Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by ring

private lemma rayNormSq_mul_bornProb_pure (ψ : Ket (Fin 4)) (i : Fin 18) :
    rayNormSq i * bornProb (MState.pure ψ) i = ‖star (rayComplex i) ⬝ᵥ ψ.vec‖ ^ 2 := by
  have hmul := trace_mul_rayProjector_mul_normSq (MState.pure ψ) i
  have hquad : star (rayComplex i) ⬝ᵥ ((MState.pure ψ).m *ᵥ rayComplex i) =
      ((‖star (rayComplex i) ⬝ᵥ ψ.vec‖ ^ 2 : ℝ) : ℂ) := by
    have hfactor : star (rayComplex i) ⬝ᵥ ((MState.pure ψ).m *ᵥ rayComplex i) =
        (star (rayComplex i) ⬝ᵥ ψ.vec) * star (star (rayComplex i) ⬝ᵥ ψ.vec) := by
      simp only [dotProduct, Matrix.mulVec, MState.pure_apply, Ket.apply, Pi.star_apply,
        star_sum, star_mul', star_star]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
    rw [hfactor, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hquad] at hmul
  have hre := congrArg Complex.re hmul
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
  exact hre

private lemma existsUnique_of_filter_card_eq_one (P : Fin 4 → Bool)
    (h : (Finset.univ.filter (fun k : Fin 4 => P k = true)).card = 1) :
    ∃! k : Fin 4, P k = true := by
  obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.mp h
  refine ⟨k₀, ?_, ?_⟩
  · have hmem : k₀ ∈ Finset.univ.filter (fun k : Fin 4 => P k = true) := by
      rw [hk₀]
      exact Finset.mem_singleton_self k₀
    exact (Finset.mem_filter.mp hmem).2
  · intro k hk
    have hmem : k ∈ Finset.univ.filter (fun k : Fin 4 => P k = true) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
    rw [hk₀] at hmem
    exact Finset.mem_singleton.mp hmem

private lemma nine_tetrad_criticality (b₀ : Fin 9) :
    ∃ val : Fin 18 → Bool, IsKSColoringOn (Finset.univ.erase b₀) val := by
  fin_cases b₀
  · refine ⟨fun i => i == 4 || i == 7 || i == 14 || i == 15, fun b hb =>
      existsUnique_of_filter_card_eq_one _ ?_⟩
    revert b hb
    decide
  · refine ⟨fun i => i == 1 || i == 7 || i == 14 || i == 15, fun b hb =>
      existsUnique_of_filter_card_eq_one _ ?_⟩
    revert b hb
    decide
  · refine ⟨fun i => i == 0 || i == 10 || i == 12 || i == 15, fun b hb =>
      existsUnique_of_filter_card_eq_one _ ?_⟩
    revert b hb
    decide
  · refine ⟨fun i => i == 0 || i == 8 || i == 12 || i == 15, fun b hb =>
      existsUnique_of_filter_card_eq_one _ ?_⟩
    revert b hb
    decide
  · refine ⟨fun i => i == 0 || i == 7 || i == 14 || i == 15, fun b hb =>
      existsUnique_of_filter_card_eq_one _ ?_⟩
    revert b hb
    decide
  · refine ⟨fun i => i == 0 || i == 7 || i == 12 || i == 15, fun b hb =>
      existsUnique_of_filter_card_eq_one _ ?_⟩
    revert b hb
    decide
  · refine ⟨fun i => i == 0 || i == 7 || i == 13 || i == 17, fun b hb =>
      existsUnique_of_filter_card_eq_one _ ?_⟩
    revert b hb
    decide
  · refine ⟨fun i => i == 0 || i == 7 || i == 13 || i == 16, fun b hb =>
      existsUnique_of_filter_card_eq_one _ ?_⟩
    revert b hb
    decide
  · refine ⟨fun i => i == 0 || i == 7 || i == 13 || i == 15, fun b hb =>
      existsUnique_of_filter_card_eq_one _ ?_⟩
    revert b hb
    decide

private lemma minimal_contextual_control :
    ∃ (valCtx : Fin 9 → Fin 18 → Bool) (valBase : Fin 18 → Bool),
      (∀ b : Fin 9, ∃! k : Fin 4, valCtx b (tetrad b k) = true) ∧
      (∀ (b : Fin 9) (i : Fin 18), (b, i) ≠ (5, 8) → valCtx b i = valBase i) := by
  let valBase : Fin 18 → Bool := fun i => i == 0 || i == 7 || i == 12 || i == 15
  let valCtx : Fin 9 → Fin 18 → Bool := fun b i => if (b, i) = (5, 8) then true else valBase i
  refine ⟨valCtx, valBase, ?_, ?_⟩
  · intro b
    refine existsUnique_of_filter_card_eq_one (fun k => valCtx b (tetrad b k)) ?_
    revert b
    decide
  · intro b i h
    dsimp only [valCtx]
    split_ifs with heq
    · exact absurd heq h
    · rfl

private lemma rayNormSq_mul_bornProb_basis0 (i : Fin 18) :
    rayNormSq i * bornProb (MState.pure (Ket.basis 0)) i = ((rayInt i 0 : ℝ) ^ 2) := by
  rw [rayNormSq_mul_bornProb_pure]
  have hdot : star (rayComplex i) ⬝ᵥ (Ket.basis (0 : Fin 4)).vec = (rayInt i 0 : ℂ) := by
    simp [dotProduct, Ket.basis, rayComplex]
  rw [hdot, Complex.norm_intCast, sq_abs]

private lemma four_mul_bornProb_uniform (i : Fin 18) :
    4 * bornProb (MState.uniform : MState (Fin 4)) i = 1 := by
  have hm : (MState.uniform : MState (Fin 4)).m =
      (((4 : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    ext a c
    simp only [MState.uniform, MState.ofClassical, MState.m, HermitianMat.diagonal_mat,
      Matrix.diagonal_apply, ProbDistribution.uniform_def, Fintype.card_fin, Nat.cast_ofNat,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hac : a = c <;> simp [hac]
  rw [bornProb, hm, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, rayProjector_trace]
  norm_num

theorem cabello18_quantum_completeness_and_controls :
    (∀ (ρ : MState (Fin 4)) (b : Fin 9),
      (∀ k : Fin 4,
        Matrix.trace (ρ.m * rayProjector (tetrad b k)) = (bornProb ρ (tetrad b k) : ℂ) ∧
        0 ≤ bornProb ρ (tetrad b k)) ∧
      ∑ k : Fin 4, bornProb ρ (tetrad b k) = 1) ∧
    (∀ (ψ : Ket (Fin 4)) (b : Fin 9),
      (∀ k : Fin 4,
        star ψ.vec ⬝ᵥ (rayProjector (tetrad b k) *ᵥ ψ.vec) =
          (bornProb (MState.pure ψ) (tetrad b k) : ℂ) ∧
        rayNormSq (tetrad b k) * bornProb (MState.pure ψ) (tetrad b k) =
          ‖star (rayComplex (tetrad b k)) ⬝ᵥ ψ.vec‖ ^ 2) ∧
      ∑ k : Fin 4, star ψ.vec ⬝ᵥ (rayProjector (tetrad b k) *ᵥ ψ.vec) = 1) ∧
    (∀ b₀ : Fin 9, ∃ val : Fin 18 → Bool, IsKSColoringOn (Finset.univ.erase b₀) val) ∧
    (∃ (valCtx : Fin 9 → Fin 18 → Bool) (valBase : Fin 18 → Bool),
      (∀ b : Fin 9, ∃! k : Fin 4, valCtx b (tetrad b k) = true) ∧
      (∀ (b : Fin 9) (i : Fin 18), (b, i) ≠ (5, 8) → valCtx b i = valBase i)) ∧
    (bornProb (MState.pure (Ket.basis 0)) (tetrad 0 0) = 0 ∧
      bornProb (MState.pure (Ket.basis 0)) (tetrad 0 1) = 0 ∧
      bornProb (MState.pure (Ket.basis 0)) (tetrad 0 2) = (1 : ℝ) / 2 ∧
      bornProb (MState.pure (Ket.basis 0)) (tetrad 0 3) = (1 : ℝ) / 2 ∧
      ∑ k : Fin 4, bornProb (MState.pure (Ket.basis 0)) (tetrad 0 k) = 1) ∧
    (bornProb (MState.pure (Ket.basis 0)) (tetrad 1 0) = 0 ∧
      bornProb (MState.pure (Ket.basis 0)) (tetrad 1 1) = 0 ∧
      bornProb (MState.pure (Ket.basis 0)) (tetrad 1 2) = (1 : ℝ) / 2 ∧
      bornProb (MState.pure (Ket.basis 0)) (tetrad 1 3) = (1 : ℝ) / 2 ∧
      ∑ k : Fin 4, bornProb (MState.pure (Ket.basis 0)) (tetrad 1 k) = 1) ∧
    (∀ i : Fin 18, bornProb (MState.uniform : MState (Fin 4)) i = (1 : ℝ) / 4) := by
  refine ⟨fun ρ b => ⟨fun k => trace_mul_rayProjector_eq_bornProb_and_nonneg ρ (tetrad b k),
      sum_bornProb_tetrad ρ b⟩,
    fun ψ b => ⟨fun k => ⟨(pure_expectation_eq_trace ψ (tetrad b k)).trans
        (trace_mul_rayProjector_eq_bornProb_and_nonneg (MState.pure ψ) (tetrad b k)).1,
      rayNormSq_mul_bornProb_pure ψ (tetrad b k)⟩, ?_⟩,
    nine_tetrad_criticality, minimal_contextual_control, ?_, ?_, ?_⟩
  · have hstep : ∀ k : Fin 4,
        star ψ.vec ⬝ᵥ (rayProjector (tetrad b k) *ᵥ ψ.vec) =
          (bornProb (MState.pure ψ) (tetrad b k) : ℂ) := fun k =>
      (pure_expectation_eq_trace ψ (tetrad b k)).trans
        (trace_mul_rayProjector_eq_bornProb_and_nonneg (MState.pure ψ) (tetrad b k)).1
    simp_rw [hstep]
    rw [← Complex.ofReal_sum, sum_bornProb_tetrad (MState.pure ψ) b, Complex.ofReal_one]
  · refine ⟨?_, ?_, ?_, ?_, sum_bornProb_tetrad (MState.pure (Ket.basis 0)) 0⟩
    · have h := rayNormSq_mul_bornProb_basis0 (tetrad 0 0)
      rw [rayNormSq, rayReal_dot_eq_int] at h
      norm_num [tetrad, rayInt, dotProduct, Fin.sum_univ_four] at h ⊢
      linarith
    · have h := rayNormSq_mul_bornProb_basis0 (tetrad 0 1)
      rw [rayNormSq, rayReal_dot_eq_int] at h
      norm_num [tetrad, rayInt, dotProduct, Fin.sum_univ_four] at h ⊢
      linarith
    · have h := rayNormSq_mul_bornProb_basis0 (tetrad 0 2)
      rw [rayNormSq, rayReal_dot_eq_int] at h
      norm_num [tetrad, rayInt, dotProduct, Fin.sum_univ_four] at h ⊢
      linarith
    · have h := rayNormSq_mul_bornProb_basis0 (tetrad 0 3)
      rw [rayNormSq, rayReal_dot_eq_int] at h
      norm_num [tetrad, rayInt, dotProduct, Fin.sum_univ_four] at h ⊢
      linarith
  · refine ⟨?_, ?_, ?_, ?_, sum_bornProb_tetrad (MState.pure (Ket.basis 0)) 1⟩
    · have h := rayNormSq_mul_bornProb_basis0 (tetrad 1 0)
      rw [rayNormSq, rayReal_dot_eq_int] at h
      norm_num [tetrad, rayInt, dotProduct, Fin.sum_univ_four] at h ⊢
      linarith
    · have h := rayNormSq_mul_bornProb_basis0 (tetrad 1 1)
      rw [rayNormSq, rayReal_dot_eq_int] at h
      norm_num [tetrad, rayInt, dotProduct, Fin.sum_univ_four] at h ⊢
      linarith
    · have h := rayNormSq_mul_bornProb_basis0 (tetrad 1 2)
      rw [rayNormSq, rayReal_dot_eq_int] at h
      norm_num [tetrad, rayInt, dotProduct, Fin.sum_univ_four] at h ⊢
      linarith
    · have h := rayNormSq_mul_bornProb_basis0 (tetrad 1 3)
      rw [rayNormSq, rayReal_dot_eq_int] at h
      norm_num [tetrad, rayInt, dotProduct, Fin.sum_univ_four] at h ⊢
      linarith
  · intro i
    have h := four_mul_bornProb_uniform i
    linarith

assert_no_sorry cabello18_no_noncontextual_value_assignment
assert_no_sorry cabello18_quantum_completeness_and_controls
assert_pure_kernel cabello18_no_noncontextual_value_assignment
assert_pure_kernel cabello18_quantum_completeness_and_controls
assert_statement_coupled cabello18_no_noncontextual_value_assignment
  [rayReal, rayNormSq, rayProjector, tetrad, IsKSColoringOn]
assert_statement_coupled cabello18_quantum_completeness_and_controls
  [MState, Ket, MState.pure, MState.uniform, Ket.basis, tetrad, rayProjector, bornProb,
    rayNormSq, rayComplex, IsKSColoringOn]

end PhysProof.Quantum.Contextuality.Cabello18
