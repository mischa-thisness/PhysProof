import PhysProof.QuantumInfo.MState

/-! Quantum Channels, Choi-Jamiolkowski, and Kraus — Clean-room CPTP maps and Choi-Kraus theorem. -/

set_option linter.style.longLine false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

noncomputable section

open scoped BigOperators ComplexOrder Matrix MatrixOrder Kronecker

abbrev MatrixMap (dIn dOut 𝕜 : Type*) [Semiring 𝕜] :=
  Matrix dIn dIn 𝕜 →ₗ[𝕜] Matrix dOut dOut 𝕜

namespace MatrixMap

variable {a b c d dIn dOut : Type*}
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
  [Fintype dIn] [DecidableEq dIn] [Fintype dOut]

def id (d 𝕜 : Type*) [Semiring 𝕜] : MatrixMap d d 𝕜 := LinearMap.id

@[simp]
theorem id_apply (X : Matrix d d ℂ) : MatrixMap.id d ℂ X = X := rfl

def conj (K : Matrix dOut dIn ℂ) : MatrixMap dIn dOut ℂ where
  toFun X := K * X * Kᴴ
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' r X := by simp [Matrix.mul_smul, Matrix.smul_mul]

@[simp]
theorem conj_apply (K : Matrix dOut dIn ℂ) (X : Matrix dIn dIn ℂ) :
    conj K X = K * X * Kᴴ := rfl

def of_kraus {ι : Type*} [Fintype ι] (L R : ι → Matrix dOut dIn ℂ) :
    MatrixMap dIn dOut ℂ where
  toFun X := ∑ i : ι, L i * X * (R i)ᴴ
  map_add' X Y := by
    simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' r X := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, RingHom.id_apply]

@[simp]
theorem of_kraus_apply {ι : Type*} [Fintype ι] (L R : ι → Matrix dOut dIn ℂ)
    (X : Matrix dIn dIn ℂ) :
    of_kraus L R X = ∑ i : ι, L i * X * (R i)ᴴ := rfl

def choi_matrix (Φ : MatrixMap dIn dOut ℂ) : Matrix (dOut × dIn) (dOut × dIn) ℂ :=
  Matrix.of fun p q => Φ (Matrix.single p.2 q.2 1) p.1 q.1

def of_choi_matrix (J : Matrix (dOut × dIn) (dOut × dIn) ℂ) : MatrixMap dIn dOut ℂ where
  toFun X := Matrix.of fun i j => ∑ x : dIn, ∑ y : dIn, X x y * J (i, x) (j, y)
  map_add' X Y := by
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r X := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

theorem matrix_eq_sum_single (X : Matrix dIn dIn ℂ) :
    X = ∑ x : dIn, ∑ y : dIn, X x y • Matrix.single x y (1 : ℂ) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
  have h1 : ∀ x : dIn, (∑ y : dIn, X x y * if x = i ∧ y = j then (1 : ℂ) else 0) =
      if x = i then X i j else 0 := fun x => by
    by_cases hxi : x = i
    · subst hxi
      simp [mul_ite]
    · simp [hxi]
  simp_rw [h1]
  simp

private theorem trace_single_eq (x y : dIn) :
    (Matrix.single x y (1 : ℂ)).trace = if x = y then 1 else 0 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.single_apply]
  by_cases hxy : x = y
  · subst hxy
    have h1 : ∀ z : dIn, (if x = z ∧ x = z then (1 : ℂ) else 0) = if z = x then 1 else 0 := fun z => by
      by_cases hz : z = x
      · subst hz; simp
      · simp [hz, Ne.symm hz]
    simp_rw [h1]
    simp
  · simp only [hxy, ite_false]
    apply Finset.sum_eq_zero
    intro z _
    have hne : ¬ (x = z ∧ y = z) := fun ⟨h1, h2⟩ => hxy (h1.trans h2.symm)
    simp [hne]

theorem choi_map_inv (Φ : MatrixMap dIn dOut ℂ) :
    of_choi_matrix (choi_matrix Φ) = Φ := by
  ext X i j
  conv_rhs => rw [matrix_eq_sum_single X]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    of_choi_matrix, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, choi_matrix]

theorem map_choi_inv (J : Matrix (dOut × dIn) (dOut × dIn) ℂ) :
    choi_matrix (of_choi_matrix J) = J := by
  ext ⟨i, x⟩ ⟨j, y⟩
  change (∑ a' : dIn, ∑ b' : dIn, (if x = a' ∧ y = b' then (1 : ℂ) else 0) * J (i, a') (j, b')) =
    J (i, x) (j, y)
  have h1 : ∀ a' : dIn, (∑ b' : dIn, (if x = a' ∧ y = b' then (1 : ℂ) else 0) * J (i, a') (j, b')) =
      if x = a' then J (i, x) (j, y) else 0 := fun a' => by
    by_cases hxa : x = a'
    · subst hxa
      simp [ite_mul, eq_comm]
    · simp [hxa]
  simp_rw [h1]
  simp [eq_comm]

omit [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] in
def kron {𝕜 : Type*} [CommSemiring 𝕜] (Φ : MatrixMap a c 𝕜) (Ψ : MatrixMap b d 𝕜) :
    MatrixMap (a × b) (c × d) 𝕜 where
  toFun ρ := Matrix.of fun p q =>
    ∑ a₁ : a, ∑ a₂ : a, ∑ b₁ : b, ∑ b₂ : b,
      Φ (Matrix.single a₁ a₂ 1) p.1 q.1 * Ψ (Matrix.single b₁ b₂ 1) p.2 q.2 *
        ρ (a₁, b₁) (a₂, b₂)
  map_add' X Y := by
    ext p q
    simp only [Matrix.of_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r X := by
    ext p q
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

scoped[MatrixMap] infixl:70 " ⊗ₖₘ " => MatrixMap.kron

omit [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] in
theorem kron_def {𝕜 : Type*} [CommSemiring 𝕜] (Φ : MatrixMap a c 𝕜) (Ψ : MatrixMap b d 𝕜)
    (ρ : Matrix (a × b) (a × b) 𝕜) (p q : c × d) :
    (Φ ⊗ₖₘ Ψ) ρ p q =
      ∑ a₁ : a, ∑ a₂ : a, ∑ b₁ : b, ∑ b₂ : b,
        Φ (Matrix.single a₁ a₂ 1) p.1 q.1 * Ψ (Matrix.single b₁ b₂ 1) p.2 q.2 *
          ρ (a₁, b₁) (a₂, b₂) := rfl

theorem kron_map_of_kron_state (Φ : MatrixMap a c ℂ) (Ψ : MatrixMap b d ℂ)
    (A : Matrix a a ℂ) (B : Matrix b b ℂ) :
    (Φ ⊗ₖₘ Ψ) (A ⊗ₖ B) = Φ A ⊗ₖ Ψ B := by
  ext ⟨i, j⟩ ⟨k, l⟩
  rw [kron_def, Matrix.kronecker_apply]
  have hA : Φ A i k = ∑ a₁ : a, ∑ a₂ : a, A a₁ a₂ * Φ (Matrix.single a₁ a₂ 1) i k := by
    conv_lhs => rw [matrix_eq_sum_single A]
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hB : Ψ B j l = ∑ b₁ : b, ∑ b₂ : b, B b₁ b₂ * Ψ (Matrix.single b₁ b₂ 1) j l := by
    conv_lhs => rw [matrix_eq_sum_single B]
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hA, hB]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a₂ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b₂ _ => ?_
  simp only [Matrix.kronecker_apply]
  ring

theorem kron_id_id :
    (MatrixMap.id a ℂ) ⊗ₖₘ (MatrixMap.id b ℂ) = MatrixMap.id (a × b) ℂ := by
  ext ρ ⟨i, j⟩ ⟨k, l⟩
  rw [kron_def, id_apply]
  have h1 : ∀ a₁ a₂ : a,
      (∑ b₁ : b, ∑ b₂ : b, MatrixMap.id a ℂ (Matrix.single a₁ a₂ 1) i k *
        MatrixMap.id b ℂ (Matrix.single b₁ b₂ 1) j l * ρ (a₁, b₁) (a₂, b₂)) =
      if a₁ = i ∧ a₂ = k then ρ (i, j) (k, l) else 0 := fun a₁ a₂ => by
    simp only [id_apply, Matrix.single_apply]
    by_cases ha : a₁ = i ∧ a₂ = k
    · rcases ha with ⟨rfl, rfl⟩
      simp only [and_self, ite_true, one_mul]
      have hb : ∀ b₁ : b, (∑ b₂ : b, (if b₁ = j ∧ b₂ = l then (1 : ℂ) else 0) * ρ (a₁, b₁) (a₂, b₂)) =
          if b₁ = j then ρ (a₁, j) (a₂, l) else 0 := fun b₁ => by
        by_cases hb1 : b₁ = j
        · subst hb1; simp [ite_mul]
        · simp [hb1]
      simp_rw [hb]
      simp
    · simp [ha]
  simp_rw [h1]
  have h2 : ∀ a₁ : a, (∑ a₂ : a, if a₁ = i ∧ a₂ = k then ρ (i, j) (k, l) else 0) =
      if a₁ = i then ρ (i, j) (k, l) else 0 := fun a₁ => by
    by_cases ha1 : a₁ = i
    · subst ha1; simp
    · simp [ha1]
  simp_rw [h2]
  simp

theorem kron_comp_distrib {a' b' : Type*} [Fintype a'] [DecidableEq a']
    [Fintype b'] [DecidableEq b']
    (Φ₁ : MatrixMap c a' ℂ) (Φ₂ : MatrixMap a c ℂ)
    (Ψ₁ : MatrixMap d b' ℂ) (Ψ₂ : MatrixMap b d ℂ) :
    (Φ₁.comp Φ₂) ⊗ₖₘ (Ψ₁.comp Ψ₂) = (Φ₁ ⊗ₖₘ Ψ₁).comp (Φ₂ ⊗ₖₘ Ψ₂) := by
  ext ρ ⟨i, j⟩ ⟨k, l⟩
  have hρ : ρ = ∑ a₁ : a, ∑ a₂ : a, ∑ b₁ : b, ∑ b₂ : b,
      ρ (a₁, b₁) (a₂, b₂) • (Matrix.single a₁ a₂ (1 : ℂ) ⊗ₖ Matrix.single b₁ b₂ (1 : ℂ)) := by
    conv_lhs => rw [matrix_eq_sum_single ρ]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    have hswap : ∀ b₁ : b, ∑ a₁ : a, ∑ a₂ : a, ∑ b₂ : b,
        ρ (a₁, b₁) (a₂, b₂) • Matrix.single (a₁, b₁) (a₂, b₂) (1 : ℂ) =
        ∑ a₁ : a, ∑ a₂ : a, ∑ b₂ : b,
          ρ (a₁, b₁) (a₂, b₂) • (Matrix.single a₁ a₂ (1 : ℂ) ⊗ₖ Matrix.single b₁ b₂ (1 : ℂ)) := by
      intro b₁
      refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ =>
        Finset.sum_congr rfl fun b₂ _ => ?_
      congr 1
      ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
      simp only [Matrix.single, Matrix.kronecker_apply, Prod.mk.injEq]
      by_cases h1 : a₁ = x₁ <;> by_cases h2 : a₂ = x₂ <;> by_cases h3 : b₁ = y₁ <;> by_cases h4 : b₂ = y₂ <;>
        simp [h1, h2, h3, h4]
    simp_rw [hswap]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Finset.sum_comm]
  have hlin : ((Φ₁.comp Φ₂) ⊗ₖₘ (Ψ₁.comp Ψ₂)) ρ = ((Φ₁ ⊗ₖₘ Ψ₁).comp (Φ₂ ⊗ₖₘ Ψ₂)) ρ := by
    conv_lhs => rw [hρ]
    conv_rhs => rw [hρ]
    simp only [map_sum, map_smul, LinearMap.comp_apply, kron_map_of_kron_state]
  exact congrFun₂ hlin (i, j) (k, l)

def IsCompletelyPositive {𝕜 : Type*} [RCLike 𝕜] (Φ : MatrixMap dIn dOut 𝕜) : Prop :=
  ∀ (k : ℕ) (X : Matrix (dIn × Fin k) (dIn × Fin k) 𝕜),
    X.PosSemidef → ((Φ ⊗ₖₘ MatrixMap.id (Fin k) 𝕜) X).PosSemidef

theorem of_kraus_kron_id {ι : Type*} [Fintype ι] (K : ι → Matrix dOut dIn ℂ)
    {k : Type*} [Fintype k] [DecidableEq k] (X : Matrix (dIn × k) (dIn × k) ℂ) :
    ((of_kraus K K) ⊗ₖₘ MatrixMap.id k ℂ) X =
      ∑ r : ι, (K r ⊗ₖ (1 : Matrix k k ℂ)) * X * (K r ⊗ₖ (1 : Matrix k k ℂ))ᴴ := by
  ext ⟨i, u⟩ ⟨j, v⟩
  rw [kron_def]
  simp only [of_kraus_apply, id_apply, Matrix.sum_apply]
  have h1 : ∀ a₁ a₂ : dIn,
      (∑ b₁ : k, ∑ b₂ : k, (∑ r : ι, (K r * Matrix.single a₁ a₂ (1 : ℂ) * (K r)ᴴ) i j) *
        Matrix.single b₁ b₂ (1 : ℂ) u v * X (a₁, b₁) (a₂, b₂)) =
      ∑ r : ι, K r i a₁ * X (a₁, u) (a₂, v) * star (K r j a₂) := fun a₁ a₂ => by
    have hsingle : ∀ r : ι, (K r * Matrix.single a₁ a₂ (1 : ℂ) * (K r)ᴴ) i j =
        K r i a₁ * star (K r j a₂) := fun r => by
      simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply, mul_ite, mul_one, mul_zero]
      have hinner : ∀ c : dIn, (∑ b : dIn, if a₁ = b ∧ a₂ = c then K r i b else 0) =
          if c = a₂ then K r i a₁ else 0 := fun c => by
        by_cases hc : c = a₂
        · subst hc
          have h2 : ∀ b : dIn, (if a₁ = b ∧ c = c then K r i b else 0) =
              if b = a₁ then K r i a₁ else 0 := fun b => by
            by_cases hb : b = a₁
            · subst hb; simp
            · simp [hb, Ne.symm hb]
          exact (Finset.sum_congr rfl fun b _ => h2 b).trans (by simp)
        · have hne : a₂ ≠ c := Ne.symm hc
          simp [hc, hne]
      simp_rw [hinner]
      simp [ite_mul]
    simp_rw [hsingle]
    have hb : ∀ b₁ : k,
        (∑ b₂ : k, (∑ r : ι, K r i a₁ * star (K r j a₂)) *
          Matrix.single b₁ b₂ (1 : ℂ) u v * X (a₁, b₁) (a₂, b₂)) =
        if b₁ = u then (∑ r : ι, K r i a₁ * star (K r j a₂)) * X (a₁, u) (a₂, v) else 0 := fun b₁ => by
      simp only [Matrix.single_apply]
      by_cases hbu : b₁ = u
      · subst hbu; simp [mul_ite]
      · simp [hbu]
    simp_rw [hb]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => by ring
  have hlhs : (∑ a₁ : dIn, ∑ a₂ : dIn, ∑ b₁ : k, ∑ b₂ : k,
        (∑ r : ι, (K r * Matrix.single a₁ a₂ (1 : ℂ) * (K r)ᴴ) i j) *
          Matrix.single b₁ b₂ (1 : ℂ) u v * X (a₁, b₁) (a₂, b₂)) =
      ∑ a₁ : dIn, ∑ a₂ : dIn, ∑ r : ι, K r i a₁ * X (a₁, u) (a₂, v) * star (K r j a₂) :=
    Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => h1 a₁ a₂
  rw [hlhs]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kronecker_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  have h2 : ∀ r : ι,
      (∑ p1 : dIn, ∑ p2 : k,
        (∑ q1 : dIn, ∑ q2 : k, K r i q1 * (if u = q2 then (1 : ℂ) else 0) * X (q1, q2) (p1, p2)) *
          (star (K r j p1) * if v = p2 then (1 : ℂ) else 0)) =
      ∑ a₁ : dIn, ∑ a₂ : dIn, K r i a₁ * X (a₁, u) (a₂, v) * star (K r j a₂) := fun r => by
    have hq : ∀ p1 : dIn, ∀ p2 : k,
        (∑ q1 : dIn, ∑ q2 : k, K r i q1 * (if u = q2 then (1 : ℂ) else 0) * X (q1, q2) (p1, p2)) =
        ∑ q1 : dIn, K r i q1 * X (q1, u) (p1, p2) := fun p1 p2 => by
      refine Finset.sum_congr rfl fun q1 _ => ?_
      simp [mul_ite, eq_comm]
    simp_rw [hq]
    have hp : ∀ p1 : dIn,
        (∑ p2 : k, (∑ q1 : dIn, K r i q1 * X (q1, u) (p1, p2)) *
          (star (K r j p1) * if v = p2 then (1 : ℂ) else 0)) =
        ∑ q1 : dIn, K r i q1 * X (q1, u) (p1, v) * star (K r j p1) := fun p1 => by
      have hp2 : ∀ p2 : k,
          (∑ q1 : dIn, K r i q1 * X (q1, u) (p1, p2)) *
            (star (K r j p1) * if v = p2 then (1 : ℂ) else 0) =
          if v = p2 then (∑ q1 : dIn, K r i q1 * X (q1, u) (p1, v)) * star (K r j p1) else 0 := fun p2 => by
        by_cases hvp : v = p2
        · subst hvp; simp
        · simp [hvp]
      simp_rw [hp2]
      simp [Finset.sum_mul]
    simp_rw [hp]
    exact Finset.sum_comm
  have hrhs : (∑ r : ι, ∑ p1 : dIn, ∑ p2 : k,
        (∑ q1 : dIn, ∑ q2 : k, K r i q1 * (if u = q2 then (1 : ℂ) else 0) * X (q1, q2) (p1, p2)) *
          star (K r j p1 * if v = p2 then (1 : ℂ) else 0)) =
      ∑ r : ι, ∑ a₁ : dIn, ∑ a₂ : dIn, K r i a₁ * X (a₁, u) (a₂, v) * star (K r j a₂) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← h2 r]
    refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => ?_
    by_cases hvp : v = p2 <;> simp [hvp]
  rw [hrhs]
  symm
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a₁ _ => Finset.sum_comm

theorem of_kraus_isCompletelyPositive {ι : Type*} [Fintype ι] (K : ι → Matrix dOut dIn ℂ) :
    (of_kraus K K).IsCompletelyPositive := by
  intro k X hX
  rw [of_kraus_kron_id]
  exact Matrix.posSemidef_sum Finset.univ fun r _ => hX.mul_mul_conjTranspose_same _

theorem conj_isCompletelyPositive (K : Matrix dOut dIn ℂ) :
    (conj K).IsCompletelyPositive := by
  have heq : conj K = of_kraus (fun _ : Unit => K) (fun _ : Unit => K) := by
    ext X i j; simp
  rw [heq]
  exact of_kraus_isCompletelyPositive _

theorem isCompletelyPositive_of_choi_posSemidef {Φ : MatrixMap dIn dOut ℂ}
    (hJ : Φ.choi_matrix.PosSemidef) : Φ.IsCompletelyPositive := by
  classical
  let J := Φ.choi_matrix
  let hH := hJ.isHermitian
  let K : (dOut × dIn) → Matrix dOut dIn ℂ := fun r =>
    Matrix.of fun i a => ((Real.sqrt (hH.eigenvalues r) : ℝ) : ℂ) * (hH.eigenvectorBasis r).ofLp (i, a)
  have hΦ : Φ = of_kraus K K := by
    rw [← choi_map_inv Φ]
    have hJeq : J = ∑ r : dOut × dIn, Matrix.vecMulVec
        (fun p => ((Real.sqrt (hH.eigenvalues r) : ℝ) : ℂ) * (hH.eigenvectorBasis r).ofLp p)
        (star fun p => ((Real.sqrt (hH.eigenvalues r) : ℝ) : ℂ) * (hH.eigenvectorBasis r).ofLp p) := by
      have hspec : J = hH.eigenvectorUnitary.val *
          Matrix.diagonal (fun r => (hH.eigenvalues r : ℂ)) * hH.eigenvectorUnitary.valᴴ := by
        simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
          hH.spectral_theorem
      conv_lhs => rw [hspec]
      ext p q
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        Matrix.IsHermitian.eigenvectorUnitary_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
        Pi.star_apply, star_mul', Complex.star_def, Complex.conj_ofReal,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hsq : ((Real.sqrt (hH.eigenvalues r) : ℝ) : ℂ) *
          ((Real.sqrt (hH.eigenvalues r) : ℝ) : ℂ) = (hH.eigenvalues r : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt (hJ.eigenvalues_nonneg r)
      calc (hH.eigenvectorBasis r).ofLp p * (hH.eigenvalues r : ℂ) *
            (starRingEnd ℂ) ((hH.eigenvectorBasis r).ofLp q)
        _ = (hH.eigenvectorBasis r).ofLp p *
            (((Real.sqrt (hH.eigenvalues r) : ℝ) : ℂ) *
              ((Real.sqrt (hH.eigenvalues r) : ℝ) : ℂ)) *
            (starRingEnd ℂ) ((hH.eigenvectorBasis r).ofLp q) := by rw [hsq]
        _ = ((Real.sqrt (hH.eigenvalues r) : ℝ) : ℂ) * (hH.eigenvectorBasis r).ofLp p *
            (((Real.sqrt (hH.eigenvalues r) : ℝ) : ℂ) *
              (starRingEnd ℂ) ((hH.eigenvectorBasis r).ofLp q)) := by ring
    ext X i j
    simp only [of_choi_matrix, of_kraus_apply, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
      Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, K]
    change ∑ x : dIn, ∑ y : dIn, X x y * J (i, x) (j, y) = _
    rw [hJeq]
    simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
    have hinner : ∀ x : dIn,
        (∑ y : dIn, ∑ r : dOut × dIn,
          X x y * (((Real.sqrt (hH.eigenvalues r) : ℝ) : ℂ) * (hH.eigenvectorBasis r).ofLp (i, x) *
            star (((Real.sqrt (hH.eigenvalues r) : ℝ) : ℂ) * (hH.eigenvectorBasis r).ofLp (j, y)))) =
        ∑ r : dOut × dIn, ∑ y : dIn,
          ((Real.sqrt (hH.eigenvalues r) : ℝ) : ℂ) * (hH.eigenvectorBasis r).ofLp (i, x) *
            X x y * star (((Real.sqrt (hH.eigenvalues r) : ℝ) : ℂ) * (hH.eigenvectorBasis r).ofLp (j, y)) := fun x => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun y _ => by ring
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    exact Finset.sum_comm
  rw [hΦ]
  exact of_kraus_isCompletelyPositive K

theorem choi_posSemidef_of_isCompletelyPositive {Φ : MatrixMap dIn dOut ℂ}
    (hcp : Φ.IsCompletelyPositive) : Φ.choi_matrix.PosSemidef := by
  let e : dIn ≃ Fin (Fintype.card dIn) := Fintype.equivFin dIn
  let v : dIn × Fin (Fintype.card dIn) → ℂ := fun p => if e p.1 = p.2 then 1 else 0
  have hX : (Matrix.vecMulVec v (star v)).PosSemidef := Matrix.PosSemidef.outer_self_conj v
  have hY : ((Φ ⊗ₖₘ MatrixMap.id (Fin (Fintype.card dIn)) ℂ) (Matrix.vecMulVec v (star v))).PosSemidef :=
    hcp (Fintype.card dIn) _ hX
  let f : dOut × dIn → dOut × Fin (Fintype.card dIn) := fun p => (p.1, e p.2)
  have hsub : ((Φ ⊗ₖₘ MatrixMap.id (Fin (Fintype.card dIn)) ℂ)
      (Matrix.vecMulVec v (star v))).submatrix f f = Φ.choi_matrix := by
    ext ⟨i, x⟩ ⟨j, y⟩
    simp only [Matrix.submatrix_apply, f, kron_def, id_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, choi_matrix, Matrix.of_apply, v]
    have h1 : ∀ a₁ a₂ : dIn,
        (∑ b₁ : Fin (Fintype.card dIn), ∑ b₂ : Fin (Fintype.card dIn),
          Φ (Matrix.single a₁ a₂ 1) i j * Matrix.single b₁ b₂ 1 (e x) (e y) *
            ((if e a₁ = b₁ then (1 : ℂ) else 0) * star (if e a₂ = b₂ then (1 : ℂ) else 0))) =
        if a₁ = x ∧ a₂ = y then Φ (Matrix.single x y 1) i j else 0 := fun a₁ a₂ => by
      have hb : ∀ b₁ : Fin (Fintype.card dIn),
          (∑ b₂ : Fin (Fintype.card dIn),
            Φ (Matrix.single a₁ a₂ 1) i j * Matrix.single b₁ b₂ 1 (e x) (e y) *
              ((if e a₁ = b₁ then (1 : ℂ) else 0) * star (if e a₂ = b₂ then (1 : ℂ) else 0))) =
          if b₁ = e x ∧ e a₁ = e x ∧ e a₂ = e y then Φ (Matrix.single a₁ a₂ 1) i j else 0 := fun b₁ => by
        simp only [Matrix.single_apply]
        by_cases hbx : b₁ = e x
        · subst hbx
          have hb2 : ∀ b₂ : Fin (Fintype.card dIn),
              Φ (Matrix.single a₁ a₂ 1) i j * (if e x = e x ∧ b₂ = e y then (1 : ℂ) else 0) *
                ((if e a₁ = e x then (1 : ℂ) else 0) * star (if e a₂ = b₂ then (1 : ℂ) else 0)) =
              if b₂ = e y then
                if e a₁ = e x ∧ e a₂ = e y then Φ (Matrix.single a₁ a₂ 1) i j else 0
              else 0 := fun b₂ => by
            by_cases hby : b₂ = e y
            · subst hby
              by_cases ha1 : e a₁ = e x <;> by_cases ha2 : e a₂ = e y <;> simp [ha1, ha2]
            · simp [hby]
          exact (Finset.sum_congr rfl fun b₂ _ => hb2 b₂).trans (by simp)
        · simp [hbx]
      simp_rw [hb]
      by_cases h : a₁ = x ∧ a₂ = y
      · rcases h with ⟨rfl, rfl⟩
        simp
      · have he : ¬ (e a₁ = e x ∧ e a₂ = e y) := fun ⟨h1, h2⟩ => h ⟨e.injective h1, e.injective h2⟩
        simp [h, he]
    simp_rw [h1]
    have h2 : ∀ a₁ : dIn, (∑ a₂ : dIn, if a₁ = x ∧ a₂ = y then Φ (Matrix.single x y 1) i j else 0) =
        if a₁ = x then Φ (Matrix.single x y 1) i j else 0 := fun a₁ => by
      by_cases ha1 : a₁ = x
      · subst ha1; simp
      · simp [ha1]
    simp_rw [h2]
    simp
  rw [← hsub]
  exact hY.submatrix f

theorem isCompletelyPositive_iff_choi_posSemidef (Φ : MatrixMap dIn dOut ℂ) :
    Φ.IsCompletelyPositive ↔ Φ.choi_matrix.PosSemidef :=
  ⟨choi_posSemidef_of_isCompletelyPositive, isCompletelyPositive_of_choi_posSemidef⟩

theorem exists_kraus (Φ : MatrixMap dIn dOut ℂ) (hcp : Φ.IsCompletelyPositive) :
    ∃ K : (dOut × dIn) → Matrix dOut dIn ℂ, Φ = of_kraus K K := by
  classical
  have hJ := choi_posSemidef_of_isCompletelyPositive hcp
  let J := Φ.choi_matrix
  let hH := hJ.isHermitian
  let K : (dOut × dIn) → Matrix dOut dIn ℂ := fun r =>
    Matrix.of fun i a => ((Real.sqrt (hH.eigenvalues r) : ℝ) : ℂ) * (hH.eigenvectorBasis r).ofLp (i, a)
  refine ⟨K, ?_⟩
  rw [← choi_map_inv Φ]
  have hJeq : J = ∑ r : dOut × dIn, Matrix.vecMulVec
      (fun p => ((Real.sqrt (hH.eigenvalues r) : ℝ) : ℂ) * (hH.eigenvectorBasis r).ofLp p)
      (star fun p => ((Real.sqrt (hH.eigenvalues r) : ℝ) : ℂ) * (hH.eigenvectorBasis r).ofLp p) := by
    have hspec : J = hH.eigenvectorUnitary.val *
        Matrix.diagonal (fun r => (hH.eigenvalues r : ℂ)) * hH.eigenvectorUnitary.valᴴ := by
      simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
        hH.spectral_theorem
    conv_lhs => rw [hspec]
    ext p q
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      Matrix.IsHermitian.eigenvectorUnitary_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, star_mul', Complex.star_def, Complex.conj_ofReal,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hsq : ((Real.sqrt (hH.eigenvalues r) : ℝ) : ℂ) *
        ((Real.sqrt (hH.eigenvalues r) : ℝ) : ℂ) = (hH.eigenvalues r : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (hJ.eigenvalues_nonneg r)
    calc (hH.eigenvectorBasis r).ofLp p * (hH.eigenvalues r : ℂ) *
          (starRingEnd ℂ) ((hH.eigenvectorBasis r).ofLp q)
      _ = (hH.eigenvectorBasis r).ofLp p *
          (((Real.sqrt (hH.eigenvalues r) : ℝ) : ℂ) *
            ((Real.sqrt (hH.eigenvalues r) : ℝ) : ℂ)) *
          (starRingEnd ℂ) ((hH.eigenvectorBasis r).ofLp q) := by rw [hsq]
      _ = ((Real.sqrt (hH.eigenvalues r) : ℝ) : ℂ) * (hH.eigenvectorBasis r).ofLp p *
          (((Real.sqrt (hH.eigenvalues r) : ℝ) : ℂ) *
            (starRingEnd ℂ) ((hH.eigenvectorBasis r).ofLp q)) := by ring
  ext X i j
  simp only [of_choi_matrix, of_kraus_apply, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
    Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, K]
  change ∑ x : dIn, ∑ y : dIn, X x y * J (i, x) (j, y) = _
  rw [hJeq]
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
  have hinner : ∀ x : dIn,
      (∑ y : dIn, ∑ r : dOut × dIn,
        X x y * (((Real.sqrt (hH.eigenvalues r) : ℝ) : ℂ) * (hH.eigenvectorBasis r).ofLp (i, x) *
          star (((Real.sqrt (hH.eigenvalues r) : ℝ) : ℂ) * (hH.eigenvectorBasis r).ofLp (j, y)))) =
      ∑ r : dOut × dIn, ∑ y : dIn,
        ((Real.sqrt (hH.eigenvalues r) : ℝ) : ℂ) * (hH.eigenvectorBasis r).ofLp (i, x) *
          X x y * star (((Real.sqrt (hH.eigenvalues r) : ℝ) : ℂ) * (hH.eigenvectorBasis r).ofLp (j, y)) := fun x => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun y _ => by ring
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  exact Finset.sum_comm

theorem pos_of_isCompletelyPositive {Φ : MatrixMap dIn dOut ℂ}
    (hcp : Φ.IsCompletelyPositive) {X : Matrix dIn dIn ℂ} (hX : X.PosSemidef) :
    (Φ X).PosSemidef := by
  obtain ⟨K, rfl⟩ := exists_kraus Φ hcp
  rw [of_kraus_apply]
  exact Matrix.posSemidef_sum Finset.univ fun r _ => hX.mul_mul_conjTranspose_same (K r)

theorem isHermitian_of_isCompletelyPositive {Φ : MatrixMap dIn dOut ℂ}
    (hcp : Φ.IsCompletelyPositive) {X : Matrix dIn dIn ℂ} (hX : X.IsHermitian) :
    (Φ X).IsHermitian := by
  obtain ⟨K, rfl⟩ := exists_kraus Φ hcp
  rw [of_kraus_apply]
  have hterm : ∀ r : dOut × dIn, (K r * X * (K r)ᴴ).IsHermitian := fun r => by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hX.eq, Matrix.mul_assoc]
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun r _ => (hterm r).eq

def IsTracePreserving (Φ : MatrixMap dIn dOut ℂ) : Prop :=
  ∀ X : Matrix dIn dIn ℂ, (Φ X).trace = X.trace

theorem IsTracePreserving.of_kraus_isTracePreserving {ι : Type*} [Fintype ι]
    (L R : ι → Matrix dOut dIn ℂ) (h : ∑ i : ι, (R i)ᴴ * L i = 1) :
    (of_kraus L R).IsTracePreserving := by
  intro X
  rw [of_kraus_apply, Matrix.trace_sum]
  have hterm : ∀ i : ι, (L i * X * (R i)ᴴ).trace = ((R i)ᴴ * L i * X).trace := fun i => by
    rw [Matrix.trace_mul_cycle]
  simp_rw [hterm]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, h, Matrix.one_mul]

theorem IsTracePreserving_iff_trace_choi (Φ : MatrixMap dIn dOut ℂ) :
    Φ.IsTracePreserving ↔ Φ.choi_matrix.traceLeft = 1 := by
  constructor
  · intro htp
    ext x y
    simp only [Matrix.traceLeft_apply, choi_matrix, Matrix.of_apply, Matrix.one_apply]
    have h := htp (Matrix.single x y 1)
    change (Φ (Matrix.single x y 1)).trace = _
    rw [h, trace_single_eq]
  · intro htr X
    conv_lhs => rw [matrix_eq_sum_single X]
    simp only [map_sum, map_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
    have hsingle : ∀ x y : dIn, (Φ (Matrix.single x y 1)).trace = if x = y then 1 else 0 := fun x y => by
      have h := congrFun₂ htr x y
      simpa [Matrix.traceLeft_apply, choi_matrix, Matrix.one_apply, Matrix.trace, Matrix.diag] using h
    simp_rw [hsingle]
    simp [Matrix.trace, Matrix.diag, mul_ite]

theorem kron_isCompletelyPositive {Φ : MatrixMap a c ℂ} {Ψ : MatrixMap b d ℂ}
    (hΦ : Φ.IsCompletelyPositive) (hΨ : Ψ.IsCompletelyPositive) :
    (Φ ⊗ₖₘ Ψ).IsCompletelyPositive := by
  rw [isCompletelyPositive_iff_choi_posSemidef] at hΦ hΨ ⊢
  let f : (c × d) × (a × b) → (c × a) × (d × b) := fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))
  have hchoi : (Φ ⊗ₖₘ Ψ).choi_matrix = (Φ.choi_matrix ⊗ₖ Ψ.choi_matrix).submatrix f f := by
    ext ⟨⟨i, j⟩, ⟨a₁, b₁⟩⟩ ⟨⟨k, l⟩, ⟨a₂, b₂⟩⟩
    have hsingle : Matrix.single (a₁, b₁) (a₂, b₂) (1 : ℂ) =
        Matrix.single a₁ a₂ (1 : ℂ) ⊗ₖ Matrix.single b₁ b₂ (1 : ℂ) := by
      ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
      simp only [Matrix.single_apply, Matrix.kronecker_apply, Prod.mk.injEq]
      by_cases h1 : a₁ = x₁ <;> by_cases h2 : a₂ = x₂ <;> by_cases h3 : b₁ = y₁ <;> by_cases h4 : b₂ = y₂ <;>
        simp [h1, h2, h3, h4]
    simp only [choi_matrix, Matrix.of_apply, Matrix.submatrix_apply, Matrix.kronecker_apply, f]
    rw [hsingle, kron_map_of_kron_state, Matrix.kronecker_apply]
  rw [hchoi]
  exact (hΦ.PosSemidef_kronecker hΨ).submatrix f

theorem kron_isTracePreserving {Φ : MatrixMap a c ℂ} {Ψ : MatrixMap b d ℂ}
    (hΦ : Φ.IsTracePreserving) (hΨ : Ψ.IsTracePreserving) :
    (Φ ⊗ₖₘ Ψ).IsTracePreserving := by
  rw [IsTracePreserving_iff_trace_choi] at hΦ hΨ ⊢
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  have hsingle : Matrix.single (a₁, b₁) (a₂, b₂) (1 : ℂ) =
      Matrix.single a₁ a₂ (1 : ℂ) ⊗ₖ Matrix.single b₁ b₂ (1 : ℂ) := by
    ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
    simp only [Matrix.single_apply, Matrix.kronecker_apply, Prod.mk.injEq]
    by_cases h1 : a₁ = x₁ <;> by_cases h2 : a₂ = x₂ <;> by_cases h3 : b₁ = y₁ <;> by_cases h4 : b₂ = y₂ <;>
      simp [h1, h2, h3, h4]
  simp only [Matrix.traceLeft_apply, choi_matrix, Matrix.of_apply, Fintype.sum_prod_type,
    Matrix.one_apply, Prod.mk.injEq]
  rw [hsingle, kron_map_of_kron_state]
  simp only [Matrix.kronecker_apply, ← Finset.mul_sum, ← Finset.sum_mul]
  have hΦ1 := congrFun₂ hΦ a₁ a₂
  have hΨ1 := congrFun₂ hΨ b₁ b₂
  simp only [Matrix.traceLeft_apply, choi_matrix, Matrix.of_apply, Matrix.one_apply] at hΦ1 hΨ1
  rw [hΦ1, hΨ1]
  by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [ha, hb]

end MatrixMap

structure CPMap (dIn dOut 𝕜 : Type*) [Fintype dIn] [DecidableEq dIn]
    [Fintype dOut] [DecidableEq dOut] [RCLike 𝕜] where
  toLinearMap : MatrixMap dIn dOut 𝕜
  cp : toLinearMap.IsCompletelyPositive

namespace CPMap

variable {dIn dOut 𝕜 : Type*} [Fintype dIn] [DecidableEq dIn]
  [Fintype dOut] [DecidableEq dOut] [RCLike 𝕜]

def map (Φ : CPMap dIn dOut 𝕜) : MatrixMap dIn dOut 𝕜 := Φ.toLinearMap

end CPMap

structure HPMap (dIn dOut : Type*) [Fintype dIn] [DecidableEq dIn]
    [Fintype dOut] [DecidableEq dOut] where
  map : MatrixMap dIn dOut ℂ
  herm : ∀ {X : Matrix dIn dIn ℂ}, X.IsHermitian → (map X).IsHermitian

namespace HPMap

variable {dIn dOut : Type*} [Fintype dIn] [DecidableEq dIn] [Fintype dOut] [DecidableEq dOut]

def toLinearMap (T : HPMap dIn dOut) : HermitianMat dIn ℂ →ₗ[ℝ] HermitianMat dOut ℂ where
  toFun A := ⟨T.map A.mat, T.herm A.H⟩
  map_add' A B := HermitianMat.ext (T.map.map_add A.mat B.mat)
  map_smul' r A := HermitianMat.ext (by
    change T.map ((r : ℂ) • A.mat) = (r : ℂ) • T.map A.mat
    exact T.map.map_smul (r : ℂ) A.mat)

theorem ext {T₁ T₂ : HPMap dIn dOut} (h : T₁.map = T₂.map) : T₁ = T₂ := by
  cases T₁; cases T₂; congr

instance : FunLike (HPMap dIn dOut) (HermitianMat dIn ℂ) (HermitianMat dOut ℂ) where
  coe T := T.toLinearMap
  coe_injective T₁ T₂ h := by
    have hlin : ∀ A : HermitianMat dIn ℂ, T₁.map A.mat = T₂.map A.mat := fun A =>
      congrArg HermitianMat.mat (congrFun h A)
    have hmap : T₁.map = T₂.map := by
      ext X i j
      let H₁ : HermitianMat dIn ℂ :=
        ⟨(2 : ℂ)⁻¹ • (X + Xᴴ), by
          rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
            Matrix.conjTranspose_conjTranspose, add_comm]
          simp⟩
      let H₂ : HermitianMat dIn ℂ :=
        ⟨(-(Complex.I / 2)) • (X - Xᴴ), by
          rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
            Matrix.conjTranspose_conjTranspose]
          ext p q
          simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, star_neg, star_div₀,
            Complex.star_def, Complex.conj_I, star_ofNat]
          ring⟩
      have hX : X = H₁.mat + Complex.I • H₂.mat := by
        ext p q
        simp only [H₁, H₂, HermitianMat.mat_mk, Matrix.add_apply, Matrix.sub_apply,
          Matrix.smul_apply, smul_eq_mul]
        have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination (X p q - Xᴴ p q) / 2 * hI
      have heq : T₁.map X = T₂.map X := by
        rw [hX, map_add, map_add, map_smul, map_smul, hlin H₁, hlin H₂]
      exact congrFun₂ heq i j
    cases T₁; cases T₂; congr

instance : LinearMapClass (HPMap dIn dOut) ℝ (HermitianMat dIn ℂ) (HermitianMat dOut ℂ) where
  map_add T A B := T.toLinearMap.map_add A B
  map_smulₛₗ T r A := T.toLinearMap.map_smul r A

end HPMap

structure PTPMap (dIn dOut : Type*) [Fintype dIn] [DecidableEq dIn]
    [Fintype dOut] [DecidableEq dOut] where
  toHPMap : HPMap dIn dOut
  pos : ∀ {X : Matrix dIn dIn ℂ}, X.PosSemidef → (toHPMap.map X).PosSemidef
  TP : toHPMap.map.IsTracePreserving

namespace PTPMap

variable {dIn dOut : Type*} [Fintype dIn] [DecidableEq dIn] [Fintype dOut] [DecidableEq dOut]

def applyMState (T : PTPMap dIn dOut) (ρ : MState dIn) : MState dOut where
  M := T.toHPMap ρ.M
  nonneg := HermitianMat.zero_le_iff.mpr (T.pos ρ.psd)
  tr := by
    change (T.toHPMap.map ρ.m).trace.re = 1
    rw [T.TP ρ.m]
    exact ρ.tr

instance : FunLike (PTPMap dIn dOut) (MState dIn) (MState dOut) where
  coe := applyMState
  coe_injective T₁ T₂ h := by
    have hhp : T₁.toHPMap = T₂.toHPMap := by
      have hstate : ∀ ρ : MState dIn, T₁.toHPMap.map ρ.m = T₂.toHPMap.map ρ.m := fun ρ =>
        congrArg MState.m (congrFun h ρ)
      have hpsd : ∀ A : Matrix dIn dIn ℂ, A.PosSemidef → T₁.toHPMap.map A = T₂.toHPMap.map A := by
        intro A hA
        by_cases htr : A.trace.re = 0
        · have h0 : A = 0 := by
            let H : HermitianMat dIn ℂ := ⟨A, hA.isHermitian⟩
            have hsum : ∑ i, H.H.eigenvalues i = 0 := by
              rw [HermitianMat.sum_eigenvalues_eq_trace]; exact htr
            have hev0 : ∀ i, H.H.eigenvalues i = 0 := fun i =>
              (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hA.eigenvalues_nonneg j).mp hsum i
                (Finset.mem_univ i)
            have hd : Matrix.diagonal (RCLike.ofReal ∘ H.H.eigenvalues : dIn → ℂ) = 0 := by
              ext i j; simp [Matrix.diagonal_apply, hev0]
            change H.mat = 0
            rw [H.H.spectral_theorem, hd, map_zero]
          rw [h0, map_zero, map_zero]
        · have hpos : 0 < A.trace.re :=
            lt_of_le_of_ne (HermitianMat.trace_nonneg (A := ⟨A, hA.isHermitian⟩)
              (HermitianMat.zero_le_iff.mpr hA)) (Ne.symm htr)
          let H : HermitianMat dIn ℂ := ⟨A, hA.isHermitian⟩
          let ρ : MState dIn :=
            { M := (A.trace.re)⁻¹ • H
              nonneg := smul_nonneg (inv_nonneg.mpr hpos.le) (HermitianMat.zero_le_iff.mpr hA)
              tr := by
                rw [HermitianMat.trace_smul]
                exact inv_mul_cancel₀ hpos.ne' }
          have h1 := hstate ρ
          have hρm : ρ.m = ((A.trace.re⁻¹ : ℝ) : ℂ) • A := rfl
          rw [hρm, map_smul, map_smul] at h1
          have hne : ((A.trace.re⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hpos.ne')
          exact smul_right_injective _ hne h1
      have hmap : T₁.toHPMap.map = T₂.toHPMap.map := by
        ext X i j
        have hHerm : ∀ A : HermitianMat dIn ℂ, T₁.toHPMap.map A.mat = T₂.toHPMap.map A.mat := fun A => by
          have hdecomp : A = A⁺ - (A⁺ - A) := by abel
          have h1 : T₁.toHPMap.map A⁺.mat = T₂.toHPMap.map A⁺.mat :=
            hpsd _ (HermitianMat.zero_le_iff.mp A.posPart_nonneg)
          have h2 : T₁.toHPMap.map (A⁺ - A).mat = T₂.toHPMap.map (A⁺ - A).mat :=
            hpsd _ (HermitianMat.zero_le_iff.mp (sub_nonneg.mpr A.posPart_le))
          have hA : A.mat = A⁺.mat - (A⁺ - A).mat := congrArg HermitianMat.mat hdecomp
          rw [hA, map_sub, map_sub, h1, h2]
        let H₁ : HermitianMat dIn ℂ :=
          ⟨(2 : ℂ)⁻¹ • (X + Xᴴ), by
            rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
              Matrix.conjTranspose_conjTranspose, add_comm]
            simp⟩
        let H₂ : HermitianMat dIn ℂ :=
          ⟨(-(Complex.I / 2)) • (X - Xᴴ), by
            rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
              Matrix.conjTranspose_conjTranspose]
            ext p q
            simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, star_neg, star_div₀,
              Complex.star_def, Complex.conj_I, star_ofNat]
            ring⟩
        have hX : X = H₁.mat + Complex.I • H₂.mat := by
          ext p q
          simp only [H₁, H₂, HermitianMat.mat_mk, Matrix.add_apply, Matrix.sub_apply,
            Matrix.smul_apply, smul_eq_mul]
          have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
          linear_combination (X p q - Xᴴ p q) / 2 * hI
        have heq : T₁.toHPMap.map X = T₂.toHPMap.map X := by
          rw [hX, map_add, map_add, map_smul, map_smul, hHerm H₁, hHerm H₂]
        exact congrFun₂ heq i j
      exact HPMap.ext hmap
    cases T₁; cases T₂; congr

private instance instFiniteDimensionalHermitianMat (n : Type*) [Fintype n] [DecidableEq n] :
    FiniteDimensional ℝ (HermitianMat n ℂ) := by
  let f : HermitianMat n ℂ →ₗ[ℝ] Matrix n n ℂ :=
    { toFun := HermitianMat.mat
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_injective f (fun _ _ h => HermitianMat.ext h)

instance : ContinuousMapClass (PTPMap dIn dOut) (MState dIn) (MState dOut) where
  map_continuous T := by
    refine continuous_induced_rng.mpr ?_
    have hlin : Continuous (T.toHPMap.toLinearMap) :=
      LinearMap.continuous_of_finiteDimensional T.toHPMap.toLinearMap
    exact hlin.comp continuous_induced_dom

end PTPMap

structure CPTPMap (dIn dOut : Type*) [Fintype dIn] [DecidableEq dIn]
    [Fintype dOut] where
  map : MatrixMap dIn dOut ℂ
  cp : map.IsCompletelyPositive
  TP : map.IsTracePreserving

namespace CPTPMap

variable {a b c d dIn dOut : Type*}
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
  [Fintype dIn] [DecidableEq dIn] [Fintype dOut]

theorem pos [DecidableEq dOut] (T : CPTPMap dIn dOut) {X : Matrix dIn dIn ℂ} (hX : X.PosSemidef) :
    (T.map X).PosSemidef :=
  MatrixMap.pos_of_isCompletelyPositive T.cp hX

def toHPMap [DecidableEq dOut] (T : CPTPMap dIn dOut) : HPMap dIn dOut where
  map := T.map
  herm hX := MatrixMap.isHermitian_of_isCompletelyPositive T.cp hX

def toPTPMap [DecidableEq dOut] (T : CPTPMap dIn dOut) : PTPMap dIn dOut where
  toHPMap := T.toHPMap
  pos hX := T.pos hX
  TP := T.TP

instance [DecidableEq dOut] : FunLike (CPTPMap dIn dOut) (MState dIn) (MState dOut) where
  coe T := T.toPTPMap
  coe_injective T₁ T₂ h := by
    have hptp : T₁.toPTPMap = T₂.toPTPMap := DFunLike.coe_injective h
    have hmap : T₁.map = T₂.map := congrArg (fun p : PTPMap dIn dOut => p.toHPMap.map) hptp
    cases T₁; cases T₂; congr

@[ext]
theorem ext {T₁ T₂ : CPTPMap dIn dOut} (h : T₁.map = T₂.map) : T₁ = T₂ := by
  cases T₁; cases T₂; congr

theorem funext [DecidableEq dOut] {T₁ T₂ : CPTPMap dIn dOut} (h : ∀ ρ : MState dIn, T₁ ρ = T₂ ρ) : T₁ = T₂ :=
  DFunLike.ext T₁ T₂ h

theorem mat_coe_eq_apply_mat [DecidableEq dOut] (T : CPTPMap dIn dOut) (ρ : MState dIn) :
    (T ρ).m = T.map ρ.m := rfl

def id {dIn : Type*} [Fintype dIn] [DecidableEq dIn] : CPTPMap dIn dIn where
  map := MatrixMap.id dIn ℂ
  cp := by
    have heq : MatrixMap.id dIn ℂ = MatrixMap.conj (1 : Matrix dIn dIn ℂ) := by
      ext X i j; simp
    rw [heq]
    exact MatrixMap.conj_isCompletelyPositive 1
  TP _ := rfl

@[simp]
theorem id_map : (CPTPMap.id (dIn := dIn)).map = MatrixMap.id dIn ℂ := rfl

@[simp]
theorem id_MState (ρ : MState dIn) : (CPTPMap.id (dIn := dIn)) ρ = ρ := by
  apply MState.ext_m
  rfl

def compose (T : CPTPMap b c) (U : CPTPMap a b) : CPTPMap a c where
  map := T.map.comp U.map
  cp := by
    intro k X hX
    have h1 : MatrixMap.kron (T.map.comp U.map) (MatrixMap.id (Fin k) ℂ) =
        (MatrixMap.kron T.map (MatrixMap.id (Fin k) ℂ)).comp
          (MatrixMap.kron U.map (MatrixMap.id (Fin k) ℂ)) := by
      have hid : MatrixMap.id (Fin k) ℂ = (MatrixMap.id (Fin k) ℂ).comp (MatrixMap.id (Fin k) ℂ) := rfl
      conv_lhs => rw [hid]
      exact MatrixMap.kron_comp_distrib T.map U.map (MatrixMap.id (Fin k) ℂ) (MatrixMap.id (Fin k) ℂ)
    rw [h1, LinearMap.comp_apply]
    exact T.cp k _ (U.cp k X hX)
  TP X := (T.TP (U.map X)).trans (U.TP X)

infixr:90 " ∘ₘ " => CPTPMap.compose

theorem compose_eq (T : CPTPMap b c) (U : CPTPMap a b) (ρ : MState a) :
    (T ∘ₘ U) ρ = T (U ρ) := by
  apply MState.ext_m
  rfl

theorem compose_assoc (T : CPTPMap c d) (U : CPTPMap b c) (V : CPTPMap a b) :
    (T ∘ₘ U) ∘ₘ V = T ∘ₘ (U ∘ₘ V) := by
  apply ext
  rfl

@[simp]
theorem id_compose (T : CPTPMap a b) : CPTPMap.id ∘ₘ T = T := by
  apply ext
  rfl

@[simp]
theorem compose_id (T : CPTPMap a b) : T ∘ₘ CPTPMap.id = T := by
  apply ext
  rfl

def prod (T : CPTPMap a c) (U : CPTPMap b d) : CPTPMap (a × b) (c × d) where
  map := MatrixMap.kron T.map U.map
  cp := MatrixMap.kron_isCompletelyPositive T.cp U.cp
  TP := MatrixMap.kron_isTracePreserving T.TP U.TP

def ofUnitary (U : 𝐔[d]) : CPTPMap d d where
  map := MatrixMap.conj U.val
  cp := MatrixMap.conj_isCompletelyPositive U.val
  TP X := by
    simp only [MatrixMap.conj_apply]
    rw [Matrix.trace_mul_cycle]
    have hU : U.valᴴ * U.val = 1 := Unitary.coe_star_mul_self U
    rw [hU, Matrix.one_mul]

def ofEquiv (e : a ≃ b) : CPTPMap a b where
  map := MatrixMap.conj (Matrix.of fun i j => if e j = i then 1 else 0)
  cp := MatrixMap.conj_isCompletelyPositive _
  TP X := by
    let P : Matrix b a ℂ := Matrix.of fun i j => if e j = i then 1 else 0
    have hP : Pᴴ * P = 1 := by
      ext i j
      simp only [P, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.one_apply]
      have h1 : ∀ k : b, star (if e i = k then (1 : ℂ) else 0) * (if e j = k then 1 else 0) =
          if k = e i then (if i = j then 1 else 0) else 0 := fun k => by
        by_cases hki : k = e i
        · subst hki
          by_cases hij : i = j
          · subst hij; simp
          · have hne : e j ≠ e i := fun h => hij (e.injective h.symm)
            simp [hij, hne]
        · have hne : e i ≠ k := Ne.symm hki
          simp [hki, hne]
      simp_rw [h1]
      simp
    simp only [MatrixMap.conj_apply]
    rw [Matrix.trace_mul_cycle]
    change (Pᴴ * P * X).trace = X.trace
    rw [hP, Matrix.one_mul]

def of_kraus_CPTPMap {ι : Type*} [Fintype ι] (K : ι → Matrix dOut dIn ℂ)
    (hK : ∑ i : ι, (K i)ᴴ * K i = 1) : CPTPMap dIn dOut where
  map := MatrixMap.of_kraus K K
  cp := MatrixMap.of_kraus_isCompletelyPositive K
  TP := MatrixMap.IsTracePreserving.of_kraus_isTracePreserving K K hK

def traceLeft {d₁ d₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂] :
    CPTPMap (d₁ × d₂) d₂ :=
  of_kraus_CPTPMap
    (fun k : d₁ => Matrix.of fun (j : d₂) (p : d₁ × d₂) => if p.1 = k ∧ p.2 = j then 1 else 0)
    (by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.one_apply, Prod.mk.injEq]
      have h1 : ∀ k : d₁,
          (∑ x : d₂, star (if a₁ = k ∧ b₁ = x then (1 : ℂ) else 0) *
            (if a₂ = k ∧ b₂ = x then 1 else 0)) =
          if k = a₁ ∧ a₁ = a₂ ∧ b₁ = b₂ then 1 else 0 := fun k => by
        by_cases h1k : k = a₁
        · subst h1k
          have hx : ∀ x : d₂,
              star (if k = k ∧ b₁ = x then (1 : ℂ) else 0) * (if a₂ = k ∧ b₂ = x then 1 else 0) =
              if x = b₁ then (if k = a₂ ∧ b₁ = b₂ then 1 else 0) else 0 := fun x => by
            by_cases hxb : x = b₁
            · subst hxb
              by_cases ha : k = a₂ <;> by_cases hb : x = b₂
              · subst ha; subst hb; simp
              · subst ha; simp [hb, Ne.symm hb]
              · subst hb; simp [ha, Ne.symm ha]
              · simp [ha, hb, Ne.symm ha, Ne.symm hb]
            · simp [hxb, Ne.symm hxb]
          exact (Finset.sum_congr rfl fun x _ => hx x).trans (by simp)
        · simp [h1k, Ne.symm h1k]
      simp_rw [h1]
      by_cases h : a₁ = a₂ ∧ b₁ = b₂
      · simp [h]
      · simp [h])

def traceRight {d₁ d₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂] :
    CPTPMap (d₁ × d₂) d₁ :=
  of_kraus_CPTPMap
    (fun k : d₂ => Matrix.of fun (i : d₁) (p : d₁ × d₂) => if p.1 = i ∧ p.2 = k then 1 else 0)
    (by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.one_apply, Prod.mk.injEq]
      have h1 : ∀ k : d₂,
          (∑ x : d₁, star (if a₁ = x ∧ b₁ = k then (1 : ℂ) else 0) *
            (if a₂ = x ∧ b₂ = k then 1 else 0)) =
          if k = b₁ ∧ a₁ = a₂ ∧ b₁ = b₂ then 1 else 0 := fun k => by
        by_cases h1k : k = b₁
        · subst h1k
          have hx : ∀ x : d₁,
              star (if a₁ = x ∧ k = k then (1 : ℂ) else 0) * (if a₂ = x ∧ b₂ = k then 1 else 0) =
              if x = a₁ then (if a₁ = a₂ ∧ k = b₂ then 1 else 0) else 0 := fun x => by
            by_cases hxa : x = a₁
            · subst hxa
              by_cases ha : x = a₂ <;> by_cases hb : k = b₂
              · subst ha; subst hb; simp
              · subst ha; simp [hb, Ne.symm hb]
              · subst hb; simp [ha, Ne.symm ha]
              · simp [ha, hb, Ne.symm ha, Ne.symm hb]
            · simp [hxa, Ne.symm hxa]
          exact (Finset.sum_congr rfl fun x _ => hx x).trans (by simp)
        · simp [h1k, Ne.symm h1k]
      simp_rw [h1]
      by_cases h : a₁ = a₂ ∧ b₁ = b₂
      · simp [h]
      · simp [h])

def replacement [DecidableEq dOut] (σ : MState dOut) : CPTPMap dIn dOut where
  map :=
    { toFun := fun X => X.trace • σ.m
      map_add' := fun X Y => by rw [Matrix.trace_add, add_smul]
      map_smul' := fun r X => by simp [Matrix.trace_smul, mul_smul] }
  cp := by
    rw [MatrixMap.isCompletelyPositive_iff_choi_posSemidef]
    have hchoi : (MatrixMap.choi_matrix
        { toFun := fun X : Matrix dIn dIn ℂ => X.trace • σ.m
          map_add' := fun X Y => by rw [Matrix.trace_add, add_smul]
          map_smul' := fun r X => by simp [Matrix.trace_smul, mul_smul] }) =
        σ.m ⊗ₖ (1 : Matrix dIn dIn ℂ) := by
      ext ⟨i, x⟩ ⟨j, y⟩
      simp only [MatrixMap.choi_matrix, Matrix.of_apply, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.smul_apply, smul_eq_mul, Matrix.kronecker_apply, Matrix.one_apply]
      rw [MatrixMap.trace_single_eq]
      by_cases hxy : x = y <;> simp [hxy]
    rw [hchoi]
    exact σ.psd.PosSemidef_kronecker Matrix.PosSemidef.one
  TP X := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace_smul, smul_eq_mul]
    have htr : σ.m.trace = 1 := (HermitianMat.trace_eq_one_iff σ.M).mp σ.tr
    rw [htr, mul_one]

@[simp]
theorem replacement_apply [DecidableEq dOut] (σ : MState dOut) (ρ : MState dIn) :
    replacement σ ρ = σ := by
  apply MState.ext_m
  change ρ.m.trace • σ.m = σ.m
  have htr : ρ.m.trace = 1 := (HermitianMat.trace_eq_one_iff ρ.M).mp ρ.tr
  rw [htr, one_smul]

abbrev choi [DecidableEq dOut] (T : CPTPMap dIn dOut) : Matrix (dOut × dIn) (dOut × dIn) ℂ :=
  T.map.choi_matrix

theorem choi_PSD_of_CPTP [DecidableEq dOut] (T : CPTPMap dIn dOut) : T.choi.PosSemidef :=
  MatrixMap.choi_posSemidef_of_isCompletelyPositive T.cp

theorem choi_traceLeft [DecidableEq dOut] (T : CPTPMap dIn dOut) : T.choi.traceLeft = 1 :=
  (MatrixMap.IsTracePreserving_iff_trace_choi T.map).mp T.TP

theorem Tr_of_choi_of_CPTP [DecidableEq dOut] (T : CPTPMap dIn dOut) : T.choi.trace = Fintype.card dIn := by
  rw [choi, ← Matrix.traceLeft_trace, ← choi, T.choi_traceLeft, Matrix.trace_one]

def CPTP_of_choi_PSD_Tr [DecidableEq dOut] {J : Matrix (dOut × dIn) (dOut × dIn) ℂ}
    (hpos : J.PosSemidef) (htr : J.traceLeft = 1) : CPTPMap dIn dOut where
  map := MatrixMap.of_choi_matrix J
  cp := by
    rw [MatrixMap.isCompletelyPositive_iff_choi_posSemidef, MatrixMap.map_choi_inv]
    exact hpos
  TP := by
    rw [MatrixMap.IsTracePreserving_iff_trace_choi, MatrixMap.map_choi_inv]
    exact htr

end CPTPMap
